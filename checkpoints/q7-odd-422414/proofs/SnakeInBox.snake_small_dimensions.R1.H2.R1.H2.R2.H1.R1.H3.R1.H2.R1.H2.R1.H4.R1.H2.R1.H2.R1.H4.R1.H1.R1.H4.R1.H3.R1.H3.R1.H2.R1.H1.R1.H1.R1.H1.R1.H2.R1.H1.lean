import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3342701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 13490512009) (lf 1117024664621220008)) (node (node (lf 43432789794823) (lf 86871887822876) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510351) (lf 53331750412361) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828630) (lf 1761367) (lf 8658067577)) (node (node (lf 10478020867438799962124) (lf 128658296356966) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 7084401006900703232156) (lf 6510338127) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 120410416455883) (lf 129207784521898)) (node (node (lf 6420178585566483398790) (lf 100066161770526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 132506252353743) (lf 68727329415221)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (lf 11511025036863824265240) (lf 14430027926) (lf 3482023)) (node (lf 10805829775) (lf 12953460897) (lf 1859683) (lf 3490127))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 7315529805) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 1425571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 63227757764691) (lf 1135041812513849524)) (node (node (lf 828746454143238280) (lf 117661569302606) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405433495704) (lf 1794139) (lf 3178789)) (node (lf 88521357598865) (lf 1630279) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 13624369291) (lf 123154966773776) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 12322848423588720623686) (lf 13577380161132188991536)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 133605092909203) (lf 16712007864)) (node (node (lf 87421711769747) (lf 136353804124246) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 14698520733) (lf 3359031)) (node (lf 8265006124671624773776) (lf 127007083520135) (lf 66527500754985) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 1044949476249747592) (lf 1630362445917470794)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 11745452175) (lf 53331750412305) (lf 134706483716307)) (node (node (lf 47830836371475) (lf 119858981978166) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957927) (lf 52232775720983) (lf 8658034785)) (node (node (lf 12684861589) (lf 136355548954736) (lf 12684861589) (lf 12684861589)) (lf 1581215) (lf 6376087583) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 120410282221707) (lf 62129722712109)) (node (node (lf 7600842271574514024582) (lf 113260301500446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 123709085556881) (lf 112434676543674628493180980)) (node (node (lf 6715326495144419672198) (lf 13825998926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 53332287348809) (lf 3244303)) (node (lf 1318945) (lf 581699) (lf 106994141370980030466244642) (lf 3277139))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 15906480331) (lf 139104396091597)) (node (node (lf 1204243) (lf 1572899) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 63227757748243) (lf 66528306077753)) (node (node (lf 17044376608787) (lf 128656685744206) (lf 17044376608787) (lf 17044376608787)) (lf 33539064422427) (lf 1558297154224209946) (lf 3309861)) (node (lf 88521223381137) (lf 56630687948871) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 114912858300615) (lf 132507057856689)) (node (node (lf 12013756563) (lf 1425475) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 1089990970819895442) (lf 1711438235534524524)) (node (node (lf 102814874558603) (lf 128657491050586) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860061) (lf 16980385997) (lf 3506487)) (node (lf 811043) (lf 127008023044231) (lf 108807751488355205353373736) (lf 3539303)))) (node (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 58829979623499) (lf 130307900334283)) (node (node (lf 113811198713999) (lf 119857237147676) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 62128917192721) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 12617996333166656897046) (lf 3195139)) (node (lf 18144022454287) (lf 1499311) (lf 1843297) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 129206509461643) (lf 68727060930637)) (node (node (lf 44533509398543) (lf 10604027934) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607889) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 48932092846103) (lf 1572965) (lf 48932092846103) (lf 48932092846103)) (lf 136901614280857) (lf 66526426882073) (lf 3490077)) (node (lf 18144022437905) (lf 630857) (lf 133056612294818) (lf 3408215))) (node (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 1941709) (lf 1080994218401956012)) (node (node (lf 3422740499) (lf 14631067738) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 13872528070710125199416)) (node (node (lf 32437673615379) (lf 138552290541646) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272302936090) (lf 120410617757850) (lf 3309863)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 918820095555379338) (lf 12886147096) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 114363102478534) (lf 132506990739632)) (node (node (lf 99516071190675) (lf 15033811040) (lf 99516071190675) (lf 99516071190675)) (lf 16443187381) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 16980222109) (lf 3359035)) (node (lf 1859747) (lf 1646665) (lf 136904835915977) (lf 3342697)))) (node (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 8486322021408760414342) (lf 58829979607051) (lf 129758144512170)) (node (node (lf 96217938911367) (lf 136349911810076) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 114912858316945) (lf 68727597867123)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 14430126278) (lf 3326211)) (node (lf 10551960966121102950414) (lf 12953559217) (lf 12987084341976450596896) (lf 3359055))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 1053962173263995018) (lf 110016824868412175078228012)) (node (node (lf 97317584773263) (lf 133051511095326) (lf 97317584773263) (lf 97317584773263)) (lf 8855301943827497287824) (lf 8855378520966094717072) (lf 139104933028053)) (node (node (lf 101715631349897) (lf 16241918066) (lf 101715631349897) (lf 101715631349897)) (lf 136901614182553) (lf 66526963769417) (lf 3440927)) (node (lf 53328528777241) (lf 1679561) (lf 958565) (lf 3359067))) (node (node (node (lf 10403045515) (lf 11678122000) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 44535523139655) (lf 70926084186217)) (node (node (lf 5570453523) (lf 15436374118) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 133605361361107) (lf 16712106216)) (node (node (lf 50031738740763) (lf 126458199326806) (lf 50031738740763) (lf 50031738740763)) (lf 12550824107) (lf 15101288605) (lf 3326251)) (node (lf 123708011454617) (lf 127007486189767) (lf 66528037642343) (lf 3260771))) (node (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 113813011087502) (lf 1990771)) (node (node (lf 954862087519248530) (lf 16107552880) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 16443416787) (lf 16980484285)) (node (node (lf 8043618172539944263826) (lf 136354475212896) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 139101174472877) (lf 1135026967093543068) (lf 3522875)) (node (lf 1417385) (lf 7047094345) (lf 132506789159081) (lf 3506539))))) (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 15638077641) (lf 1925227)) (node (node (lf 9961593089371192508422) (lf 10940022812) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879702695) (lf 62127843434569) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 12886392886) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 52232775721043) (lf 8658067569)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 1581243) (lf 6510338079) (lf 3195205))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 129206509478091) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 102265185058846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849681) (lf 123709085573265) (lf 68727597867093)) (node (node (lf 118208171532423) (lf 136351925076026) (lf 118208171532423) (lf 118208171532423)) (lf 11511308765289616048152) (lf 118211594469526) (lf 3514795)) (node (lf 10671579279) (lf 106115557105825) (lf 63229100089443) (lf 3539279))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (lf 10994520700901422022666) (lf 5436448781) (lf 139104127639757)) (node (node (lf 7674638256168252850316) (lf 12214255651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878437907) (lf 63228026200147) (lf 1135043461982617780)) (node (node (lf 828750302635278472) (lf 119860592590926) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 50033349713947) (lf 3195173)) (node (lf 123705863954585) (lf 47834058006599) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 13624500363) (lf 128652524994576) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 12322848423588720623630) (lf 13577380161132188794928)) (node (node (lf 10403111059) (lf 12215238710) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 133605361344659) (lf 136905574121656)) (node (node (lf 87421711769739) (lf 138552827412566) (lf 87421711769739) (lf 87421711769739)) (lf 1548349) (lf 16980336797) (lf 3408183)) (node (lf 319523) (lf 127008023109831) (lf 66528037642281) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 1663051) (lf 1630362445917470762)) (node (node (lf 96216999387271) (lf 12886179868) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 62127843434513) (lf 134706483716275)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 52232641470487) (lf 8657969249)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1532087) (lf 6376054863) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 129206375243915) (lf 68726792478797)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 7896026205551422750854) (lf 14362869846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297241) (lf 66526963769431) (lf 3326223)) (node (lf 18144022470681) (lf 614467) (lf 133606435250403) (lf 3293523))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 1712333) (lf 139104396091565)) (node (node (lf 1543675923) (lf 1573027) (lf 1543675923) (lf 1543675923)) (lf 133602810945683) (lf 63228026183699) (lf 66528305946681)) (node (node (lf 32437673631771) (lf 131955220676686) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3326245)) (node (lf 106113677893785) (lf 47834057990151) (lf 127008828350631) (lf 3440993))) (node (node (node (lf 112709673787531) (lf 11678187544) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 114912858300559) (lf 132507057660081)) (node (node (lf 14161240211) (lf 13825851470) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 120407060603019) (lf 131956025983066) (lf 120407060603019) (lf 120407060603019)) (lf 11658900734476825231388) (lf 15101173917) (lf 3522871)) (node (lf 1368227) (lf 963883583378350214) (lf 136905372803303) (lf 3211625)))) (node (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 96217938911371) (lf 123155772080156) (lf 96217938911371) (lf 96217938911371)) (lf 62125695639569) (lf 101553310987325458780586000) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 138550679928886) (lf 47832446984199) (lf 47832446984199)) (lf 12282388631) (lf 12617996333166656798742) (lf 3227907)) (node (lf 18144022421519) (lf 1499295) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 129207314768011) (lf 68727060930605)) (node (node (lf 44533509529617) (lf 126454441230366) (lf 44533509529617) (lf 44533509529617)) (lf 7084346957107568115856) (lf 132506252353681) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 15436611686) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288604825) (lf 66526963769429) (lf 3522845)) (node (lf 53328528793625) (lf 696393) (lf 827491) (lf 3424599))) (node (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 1679501) (lf 1135037413930401964)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 120410953392339) (lf 13872528070710125068344)) (node (node (lf 50029859659795) (lf 119861129461846) (lf 50029859659795) (lf 50029859659795)) (lf 1414162721943142426) (lf 15101288661) (lf 3326247)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3539297))) (node (node (node (lf 918828891648401546) (lf 113259898847256) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 117108257235091) (lf 1425509) (lf 117108257235091) (lf 117108257235091)) (lf 12685058197) (lf 5973385237) (lf 16980549869)) (node (node (lf 120409073868939) (lf 128657893703776) (lf 120409073868939) (lf 120409073868939)) (lf 106115557138589) (lf 1135030266031145164) (lf 3391803)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 136904835915945) (lf 3359083)))) (node (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 99739700883462732043010058) (lf 1062978719843958954)) (node (node (lf 113810124955783) (lf 10603487262) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 123709085573321) (lf 66528306159701)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136309) (lf 118211594469526) (lf 3350935)) (node (lf 10551960965571011592206) (lf 12953559201) (lf 106390194929471083827036192) (lf 3408207))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123400) (lf 1679437) (lf 110016824881924623227781164)) (node (node (lf 114909770817679) (lf 136350046027806) (lf 114909770817679) (lf 114909770817679)) (lf 1466419) (lf 8855446076609772716176) (lf 139104933028021)) (node (node (lf 6789122479188201341064) (lf 16644571256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084382990303170461848) (lf 53332287234073) (lf 3473695)) (node (lf 53328528777233) (lf 1745097) (lf 1892455) (lf 3391835))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 44535523139599) (lf 62129722695761)) (node (node (lf 10134659219) (lf 15704342563) (lf 10134659219) (lf 10134659219)) (lf 3557187605) (lf 133604958691475) (lf 136905574121656)) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (lf 12550824091) (lf 16980336853) (lf 3211569)) (node (lf 123708011454609) (lf 113812943986823) (lf 62129454243913) (lf 3309923))) (node (node (node (lf 43431850270727) (lf 128653061865496) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 1712209) (lf 64329148555347)) (node (node (lf 1237015) (lf 16241770610) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 14295916693) (lf 139104597409980)) (node (node (lf 8043618172539944263818) (lf 138553498501216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139101174472861) (lf 1135030265628426396) (lf 3178813)) (node (lf 1482921) (lf 7047159881) (lf 136904835670185) (lf 3178861))))) (node (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 14027399305) (lf 59930565173323)) (node (node (lf 87420906365067) (lf 11678220316) (lf 87420906365067) (lf 87420906365067)) (lf 11879702671) (lf 44535523123217) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 113261912113206) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 48934106587207) (lf 8658067553)) (node (node (lf 103914386137229) (lf 131957099724906) (lf 103914386137229) (lf 103914386137229)) (lf 1581239) (lf 6376087639) (lf 3227973))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 113813212455051) (lf 68727060930667)) (node (node (lf 7600842271574581174410) (lf 12886196254) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751766673) (lf 132505178595473) (lf 68727597867061)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 53332287348821) (lf 3547567)) (node (lf 10671546511) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3244369))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 10994736873683535806474) (lf 14027432139) (lf 139104127639725)) (node (node (lf 7674638256168252850312) (lf 12215148598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031301390908245950482) (lf 63228026216531) (lf 2039929)) (node (node (lf 828750302635262088) (lf 123159127523406) (lf 828750302635262088) (lf 828750302635262088)) (lf 33539064487979) (lf 1558297154224275530) (lf 3227941)) (node (lf 123705863954577) (lf 56630151028807) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 12322848423588720590862) (lf 13577380161131920359472)) (node (node (lf 12013723795) (lf 12483674170) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 981902380739747986) (lf 2072701)) (node (node (lf 102814874558611) (lf 123159932829786) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 16980386005) (lf 3424567)) (node (lf 352291) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 50033081294923) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 113260167282716) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 62128917192781) (lf 134706483585203)) (node (node (lf 30238650327047) (lf 12214640694) (lf 30238650327047) (lf 30238650327047)) (lf 12416639143) (lf 47834326425623) (lf 3162371)) (node (lf 1302559) (lf 1532079) (lf 6376054815) (lf 3162439))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 26940249612303) (lf 119857371365406) (lf 26940249612303) (lf 26940249612303)) (lf 132504104607913) (lf 132506252353737) (lf 139104933028083)) (node (node (lf 1253401) (lf 14631305306) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 53332287348761) (lf 3522841)) (node (lf 18144022470673) (lf 680003) (lf 128658297348258) (lf 3342675))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 15906513101) (lf 132507057627309)) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 70926621024345)) (node (node (lf 50029859676187) (lf 133054732320846) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272303001642) (lf 14698569931) (lf 3211559)) (node (lf 123705863938201) (lf 56630151012359) (lf 127558852821190) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 114912858267791) (lf 132506789224625)) (node (node (lf 14161436819) (lf 14362722390) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 5973385299) (lf 1711438235534524476)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 16980385949) (lf 3211577)) (node (lf 1400995) (lf 1035941177416278150) (lf 132506789404873) (lf 3228009)))) (node (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 50033081278475) (lf 129207851638955)) (node (node (lf 113810124955787) (lf 128653330300956) (lf 113810124955787) (lf 113810124955787)) (lf 1369121227708629008) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 87421443301523) (lf 12886425658) (lf 87421443301523) (lf 87421443301523)) (lf 12282290327) (lf 12617996332616565440534) (lf 3260675)) (node (lf 10551960966121102983190) (lf 1433759) (lf 12987084341976450662480) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 1053962173398221003) (lf 68726792233005)) (node (node (lf 97316511015053) (lf 128653464518686) (lf 97316511015053) (lf 97316511015053)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 139104664576181)) (node (node (lf 101715631349911) (lf 15705047146) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 53332287332377) (lf 3359007)) (node (lf 53328528793617) (lf 696397) (lf 860261) (lf 3490135))) (node (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 3422773267) (lf 15033720928) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 133605092925651) (lf 13872528070709319761976)) (node (node (lf 32437673615371) (lf 123159664394326) (lf 32437673615371) (lf 32437673615371)) (lf 12685107379) (lf 15101288653) (lf 3244331)) (node (lf 106113677861009) (lf 98531217821732469624815622) (lf 127008761233574) (lf 3162467))) (node (node (node (lf 918828892453707914) (lf 117657945423896) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 99516339658901) (lf 15436464230) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 7852433429) (lf 139104664527037)) (node (node (lf 6862900449933387776138) (lf 131956428636256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139101174472885) (lf 1008926177527169180) (lf 3473723)) (node (lf 1417379) (lf 7047028807) (lf 136905372803273) (lf 3391851)))) (node (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 99740291179273090748661770) (lf 129758144315562)) (node (node (lf 113811198697607) (lf 10940039198) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 132505178595529) (lf 66528306159669)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 14430126230) (lf 3416479)) (node (lf 88521357582479) (lf 12953526449) (lf 15101206689) (lf 3440975))) (node (node (node (lf 900803498022609030) (lf 3473789) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 5436448843) (lf 139104396091627)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878454323) (lf 1728595) (lf 136905641074869)) (node (node (lf 720660063086346376) (lf 16913006716) (lf 720660063086346376) (lf 720660063086346376)) (lf 9150449853405433594024) (lf 66526963769369) (lf 3490079)) (node (lf 53328528744465) (lf 1745101) (lf 57731273482311) (lf 3440987))) (node (node (node (lf 13624270987) (lf 12886081552) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 44535523106831) (lf 70926084153425)) (node (node (lf 10403094675) (lf 15704809578) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 133605361377491) (lf 16712106168)) (node (node (lf 50031738707979) (lf 131955757547606) (lf 50031738707979) (lf 50031738707979)) (lf 12550758555) (lf 14698586269) (lf 3326257)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 43432789811215) (lf 131951596797976) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 53331750412365) (lf 64329148424243)) (node (node (lf 17044108140563) (lf 16644423800) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 2007253) (lf 1056863)) (node (node (lf 33537051025429) (lf 16107044965) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971869) (lf 6510338139) (lf 3350935)) (node (lf 1482925) (lf 14027399367) (lf 1080992019110232232) (lf 3244397))))) (node (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 10846928731713944436742) (lf 15638012041) (lf 59930564976683)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 11745452199) (lf 62128917192783) (lf 1666395090623021106)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 12416639155) (lf 48934106587159) (lf 8658034801)) (node (node (lf 10537312397) (lf 136355146301546) (lf 10537312397) (lf 10537312397)) (lf 1581231) (lf 6376087631) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 129207314784459) (lf 62129722712141)) (node (node (lf 7600842271574581174406) (lf 10603749406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607917) (lf 132506252353741) (lf 112434528969722038816768052)) (node (node (lf 118209782145159) (lf 1572931) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 66526426882133) (lf 3383707)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 106994141352965631956762658) (lf 3162451))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 1679563) (lf 130307900154029)) (node (node (lf 7674638256168252833928) (lf 12483584058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 50033618214931) (lf 66528306077785)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 1558297154224275482) (lf 3260709)) (node (lf 123708011454623) (lf 56630687899719) (lf 128108608643271) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 12322848423038629232654) (lf 132507057856721)) (node (node (lf 14161207443) (lf 1573038) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 120407060603027) (lf 14630559834) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 15101239453) (lf 3473719)) (node (lf 417827) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3506535)))) (node (node (node (node (lf 89070240874630) (lf 3359091) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 58829174317131) (lf 1630361895557480490)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 62128917192777) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 128655075131446) (lf 47830836371463) (lf 47830836371463)) (lf 12416639127) (lf 12617996333166656897094) (lf 3187075)) (node (lf 18144022454295) (lf 1532063) (lf 6375989279) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 120410416439435) (lf 59930564993069)) (node (node (lf 44532435656719) (lf 123155906297886) (lf 44532435656719) (lf 44532435656719)) (lf 132503030800529) (lf 123709085524113) (lf 136905641320661)) (node (node (lf 48929945346069) (lf 15033958496) (lf 48929945346069) (lf 48929945346069)) (lf 136902151184565) (lf 66526426882121) (lf 3293467)) (node (lf 53328528793629) (lf 811075) (lf 133056343859362) (lf 3359063))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 14027432077) (lf 1135039063399416012)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 102158438002440724053245970) (lf 13872528070710125199448)) (node (node (lf 50031738724379) (lf 136353267253326) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 14698569883) (lf 3227943)) (node (lf 106113677893777) (lf 56630687883271) (lf 127558852821158) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 113813078204559) (lf 132506990739664)) (node (node (lf 86321931657363) (lf 14631157850) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 7852433491) (lf 1711438235534458940)) (node (node (lf 120407194820747) (lf 15033213024) (lf 120407194820747) (lf 120407194820747)) (lf 139100906021037) (lf 16980287645) (lf 3277113)) (node (lf 1466531) (lf 1035945575462789254) (lf 132506789404841) (lf 3309929)))) (node (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 58829174300683) (lf 129758144512202)) (node (node (lf 113811198697611) (lf 131951865233436) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783085) (lf 132505178595533) (lf 2007157)) (node (node (lf 118207768879251) (lf 113262180548666) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 118211661586583) (lf 3293443)) (node (lf 10551960966121102983182) (lf 864793395251757214) (lf 12987084341976450662432) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 981897982156300426) (lf 110016382146554406048989228)) (node (node (lf 114908697059465) (lf 131951999451166) (lf 114908697059465) (lf 114908697059465)) (lf 8855301943827497320592) (lf 8265082710607389065360) (lf 134706483601589)) (node (node (lf 101715094446217) (lf 16107700336) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184537) (lf 66526426865689) (lf 3408159)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 893029) (lf 3178841))) (node (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 1695823) (lf 1974385)) (node (node (lf 5570256915) (lf 15435874339) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 118211795902611) (lf 136905641238713)) (node (node (lf 50029859659787) (lf 14362124374) (lf 50029859659787) (lf 50029859659787)) (lf 12685107371) (lf 16980386011) (lf 3309867)) (node (lf 123705863905425) (lf 118211393167559) (lf 1908841) (lf 3228003))) (node (node (node (lf 918828892453732493) (lf 119856968712216) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 15704899690) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 1745107) (lf 16980549821)) (node (node (lf 8043492070650799079562) (lf 133055940280416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557073053) (lf 1135030266031079580) (lf 3506491)) (node (lf 1482915) (lf 5973352521) (lf 136905372803241) (lf 3457387)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 99740291233316286277107722) (lf 1062978719843958954)) (node (node (lf 113811198828687) (lf 11678236702) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 114912858284177) (lf 68727329415253)) (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136281) (lf 118211594469526) (lf 3449251)) (node (lf 10805829783) (lf 12953526433) (lf 15101198496) (lf 3457359))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 7315497035) (lf 132507057873101)) (node (node (lf 7674566190327676371080) (lf 1425443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878470707) (lf 50033618231379) (lf 1117027414004367540)) (node (node (lf 828750302635278484) (lf 16107044931) (lf 828750302635278484) (lf 828750302635278484)) (lf 9150449853405433594008) (lf 103972048106303450790821912) (lf 3522847)) (node (lf 123705863954589) (lf 14228750536) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 11476885643) (lf 119856431841296) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 43435743043599) (lf 13577380161132188991568)) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 120410953375891) (lf 136905574121656)) (node (node (lf 85231410240267290920763402) (lf 133055269191766) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 102816351084699) (lf 16980336845) (lf 3309875)) (node (lf 8265006124671624773784) (lf 118210990497927) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 43432789794827) (lf 136349643374616) (lf 43432789794827) (lf 43432789794827)) (lf 11879702699) (lf 62127843434573) (lf 63228563054643)) (node (node (lf 17044108140551) (lf 16912859260) (lf 17044108140551) (lf 17044108140551)) (lf 1396146674501828646) (lf 1745045) (lf 25636634718)) (node (node (lf 10478020867438799962132) (lf 16241279077) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100905906333) (lf 6510338135) (lf 3547567)) (node (lf 98967590600866) (lf 15638012103) (lf 1117020816129196200) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e24c6c4dd0a31 0x1604230498f8b6e 0x7a42e04991890e 0xff423a499383c6) (w 0xf0428c499588f2 0x266642287de932f 0x21f24cdc8450e69 0x26764c489750a7a)) (q (w 0x2824cfc1590329 0x126423a49a180b6 0x20a24d2c0911347 0x56448e49a79056) (w 0x26ae2d585cc9353 0x1f1a4d6c5d90d9d 0x26c60cc89af9336 0x26ce39388430dfd))) (q (q (w 0x210a4dac8451049 0x26e63e389b7908a 0x26f62cd89bb8dfe 0x1f923b8c8450ee1) (w 0x27062e289bf8e42 0x1bfc4dbc9b71049 0x1d864da87609387 0x11da4dac22d0c01)) (q (w 0x109400749c5804a 0x271e1eb83e5077e 0xefa4e4c8451009 0x1cfa4e5c499093e) (w 0x208c3fe49cd8e4a 0x18e61db86390f0a 0x213a4e7c84d0dfd 0x1cfe39f86ff0e4a)))) (q (q (q (w 0x11da4e8c3c108f1 0x46c29049d3893e 0x275e0ac819693ab 0x27662be85831159) (w 0x27644b28589115d 0x7bc168800e93b3 0x2776251847693b7 0x1baa4efc2f10d85)) (q (w 0x278638086a506ca 0x1f7a4f1c3fd0a41 0xefa4e4c65f1392 0x27961fe83ed092e) (w 0x1bea4f3c2e505a5 0x24ba4f4c26f04e2 0x24f20e5c1cb039a 0x27ae496892f0aae))) (q (q (w 0x1e124f6c63d0cdd 0x1ab434949ef9046 0x27ce31e861693e3 0x27d641b88390f91) (w 0x227a4fbc4a10b3d 0x3a4fcc389070e 0x1c9c41a48cf919e 0x27f63e887ce93f7)) (q (w 0x167a4ffc80b0f3d 0x1f443d04a01895a 0x1c7e38f87648f43 0x166239ac9fb0e69) (w 0x16144564a03935e 0x59c0b5800e940b 0x282642287b8940f 0x1c8c3bb4a0b8f8e))))) (q (q (q (q (w 0x1dce41c8772941b 0x28343e04a0f8e6e 0x2346468800e941b 0x3a508c8cb001d) (w 0x231c0074a1391aa 0xedc38d878a918f 0x126c1df4a158e96 0x28662b48565142f)) (q (w 0xf8c2384a1b8b3e 0x285e2aa8a16943b 0xefa50fc8490dfd 0x24a2510c5690aca) (w 0x15fc4954a23885e 0x240bc4a25925e 0x12541df417982f6 0x258a513c92902f7))) (q (q (w 0x2502514c8bd0b1a 0x24aa4a0c8a90b1a 0x22aa515c8a50b1a 0x25064a0858f0b16) (w 0x28b60b6816f001d 0x1ce4517c82b0f65 0x1eba519c5131463 0x28de4128a35908a)) (q (w 0x3a51cc71f0e71 0x28bc3ce48c5918a 0x28f62af83be9477 0x20da51fca350f8d) (w 0x1c8c39e4a419072 0x1db441987428e47 0x1e041db473d83e6 0x7cc38d874a9487)))) (q (q (q (w 0x1d2e35686dc8e37 0x22ba522c38f1229 0x11e2523c58d0afe 0x2545084a498a2e) (w 0x25404988ea9497 0x292e52589288127 0x1862526c6ad0d21 0x1eec2a34a4f8b56)) (q (w 0x15fc2cc4a518e3a 0x2956422879894a7 0x12b45104a578f8e 0x296e41c87ba94b3) (w 0x297e2a38a5d8f62 0x2882530c7011275 0x29963708a638bea 0x24ea533c6ad0db1))) (q (q (w 0x27fc39d4a698e0e 0x22ea536c46514d7 0x19ca537c8af0e12 0x1c2449d4a718c92) (w 0x45c0a04a73925e 0x13fc0c480f894eb 0x163447642f385e6 0x1740504a77913e)) (q (w 0x66253cc47708e2 0x29ee44f88ed1466 0x29f6475858f113d 0x254a502ca051155) (w 0x2816502858d0b12 0x253a53fc5d90b85 0x2582540c8bb0b1e 0x3a4b0c8bb0b1a)))))) (q (q (q (q (q (w 0x23340074a839182 0x25542c188aa919b 0x160c4594955948e 0x168c45a497192e2) (w 0x25ca543c8b9150b 0x2a1c2c189770b46 0x23542c1889c9513 0x27964f2867491ab)) (q (w 0x108c12386470c35 0x2a2e26b851c8c8f 0x19d210bc1eb042d 0x17fa546c229045a) (w 0x2a3e33986710806 0x662426c7d11099 0x1c844044a918e7e 0x23b429588fc9527))) (q (q (w 0x12742f68408952b 0x9bc13b861c952f 0x2a6e22686549533 0x2a761dd83bd0975) (w 0xcfa3f9c8450fe5 0x204a19fc34103f6 0x16c05e43419056 0x2114407481380aa)) (q (w 0x2a8611782b2953f 0x2a8e30487f31069 0x2044552c8390ec5 0x27ee4fd880e954f) (w 0x8dc2044aa98dda 0x48c08f800e9557 0x2abe23d8476955b 0x1b443748a41104d)))) (q (q (q (w 0x2ace418870c9563 0x2ad60f980010e82 0x204255bc6991175 0x14241804ab99072) (w 0x1c7441287630da6 0x1bf440788110e4e 0xc043b086d28a13 0x1424342850b0a06)) (q (w 0x20e43f045038dfa 0x2adc45e45099022 0x1c3c38680008a17 0x1c3e1fe83ee8e1b) (w 0x1a1238eca41100d 0x1c3c23a47618d32 0x12741df470f88f2 0x94071800e8ec7))) (q (q (w 0x1c963928778900f 0x20d22d7c1f10b5d 0x2ade1a788118ee2 0x1bb2390c7210ecd) (w 0x10b423c4ab7956e 0x16c02e86209577 0x140e34c8502957b 0x22a255fc63d0c31)) (q (w 0x22ba560c5810b06 0x2b0656089450b1e 0x2282561c9d9085a 0x28f2562c90b0b06) (w 0x23540074a3d8ab6 0x2b1e08b851a91ab 0x7cc3d388310e81 0x23c42c1889e9593))))) (q (q (q (q (w 0x25cc2c188b49597 0x2b3e40587f6959b 0xd3a390c7210fc9 0x20e43fa4ad1857e) (w 0x139e27c84e68feb 0x1742569c5ed0cdd 0x188c33745d18402 0x1e9e41887a695ab)) (q (w 0x20c43c94ad78f02 0x285e2a98a168f27 0x2b6604d809f1505 0x1bba56dc42d0aa1) (w 0x6842cf4add8c4a 0x2b8618f893a95bf 0x28ac571c39511cd 0x2b9e1ec847695cb))) (q (q (w 0xefa574c3d70a41 0x2bb628e8aeb89ee 0x13742a84aef95d2 0x2bce312866295e3) (w 0x11e257ac82b0fc5 0x126c5134af787c6 0x16423a4a279252 0x2bee1eb83be95f3)) (q (w 0x222a57ec555077d 0x27c23a4aff86d2 0x2c0e57489289603 0x289c582c3d708e1) (w 0x26c5254b079252 0x2b8c452409b9252 0x1472584c58f1497 0x1b6449d4b0b81c6)))) (q (q (q (w 0x24b2586c6970d32 0x288e2be85811446 0x17fa587c52115c9 0x2c4633786730466) (w 0x1482589c3e50a45 0x232c26984df138e 0x2b9458489290a3a 0x24b42c48a4a938f)) (q (w 0x1eea4e3c9c71613 0x137c04d4aa5954a 0x15f42c1892d114a 0x2c5e2a6851a962b) (w 0x1b6437082f10d81 0x28ac2c78b029633 0x3ac28e4b03914a 0x1645168a111456))) (q (q (w 0x271c46584750052 0x2bf258dc92d161e 0x28b41ef8afd8aa6 0x163c2c588a51256) (w 0x2c3c4658b1b1252 0xe4c4814b1b925a 0x203c34282bf163b 0xda437688350e4e)) (q (w 0x12f45868a450dfa 0x271c578851d1272 0x2c3c1ff85591116 0x154c2aa83bf1606) (w 0x24a456f84748e4f 0x2c0c393892b0b16 0x27ac2a98555077e 0x2c6c4968591138e))))))) (q (q (q (q (q (q (w 0x229458088e68e4f 0x1c9c2c385891252 0x7e415b4727938e 0x134c28e42b78572) (w 0x16242c7892d144e 0x1c9c57188a51456 0xf5c2258aec8573 0x11d458a85508e4f)) (q (w 0x22941f28a2d0e4e 0x24b44e388cb0b06 0x24bc2c089290afa 0xae615c8a25161e) (w 0x2ab451180951491 0x24a42c188a51196 0x154415c892f0b02 0x22945568a2302de))) (q (q (w 0xae4465892f0b06 0x14642a68b068e4f 0x154c1df845707ae 0x24d2407c7270aaa) (w 0x1a12465c9330b46 0x1bf415f83691552 0x271c2018b0c938f 0xe3c0cf89150b3e)) (q (w 0x27ac25e84dd1272 0x156444585910a82 0x1c9c2aa8553077e 0x163c45281251206) (w 0x271e15c880f1252 0xae4511c19f0b3d 0x22944e3851907fa 0xefc40789290b1e)))) (q (q (q (w 0xae639385530aaa 0xcea393c6970db1 0x8dc2fe480f85ca 0x2c224e3c6d90dba) (w 0x2a8c37742b98572 0xae45724a258dfa 0x5ee24d817a8573 0x1e02513c4a108e1)) (q (w 0x1e061db80011566 0xefa515c4f70a39 0x112c2cf4a45895a 0x285650a81f29493) (w 0x2a8e475858b11d9 0x2aa6476858511dd 0x2032559c7051279 0x137428e4adf8fa2))) (q (q (w 0x2bb627e868e95cb 0x10b42384b0389b2 0xf24475817b160f 0x2c261e085ab11ea) (w 0x2c3636c82370db9 0x165a1abc3570df5 0x111c2a84b0f935e 0x16340818194962b)) (q (w 0x172e2e585ae9637 0x65258fc8390e6d 0x2c8637e81590362 0x26de37f89b70da5) (w 0x26ec2cb4b238d32 0x2c9e52d8846964b 0x1c14594c6ff0a8a 0x2a941804b2b8afa))))) (q (q (q (q (w 0x2a9626282bf0a8e 0x2cb620684150f01 0x2cbe20183fd0ba5 0x662598c5ab0d1d) (w 0x194a599c3011472 0xab43384b3588a2 0x295e52b8594966f 0x10259cc6250c11)) (q (w 0x8d459dc0230802 0x2cfe2f58674967b 0x2d062898a3f0b35 0x267c58fcb1f0f75) (w 0x1e925a1c1590a92 0x124e24983b713de 0x4243d2c4bf0f01 0x1e924f7c5130a1e))) (q (q (w 0x212c37f47a5898e 0x1f945a3c80b168b 0x29162538a449693 0x2d2e209814d0a91) (w 0x19d433782751669 0x1f043e889ce966b 0x1fdc40587be969b 0x166a3fbc60f0a8a)) (q (w 0x52c0ca4b4f935e 0xefc269843696a3 0x21440d6886696a7 0x30c00f804096ab) (w 0xf8c2914041818e 0x2be60308af896af 0x1f0434087d1102d 0x2d6e11a803e96b3)))) (q (q (q (w 0x107438c877d0f2d 0x190c30b4b5d8002 0x1f3a5b0c42316bf 0x123c32f4adf95be) (w 0x13744774b638bb6 0x2d9e51c830096cb 0x18f447f4b69832a 0x2db632081fe96d7)) (q (w 0x1b7458689c705ca 0x1c045b588f896df 0x2d3c0ca4b6b8e0e 0x2dc6243865e969f) (w 0x444519ca330329 0x2dd6033806496e7 0x166a5bbc5ef0b9d 0x6bc442459b8902))) (q (q (w 0x2dee0d9886a96f3 0x213637f884d0f69 0x1cfc4cf4b7d8a26 0x2e0642386fe96ff) (w 0x2e0e44f8b7f11c9 0x21621b8c3711109 0x20e44234b858182 0x2e1e37f8837906e)) (q (w 0x1acc47f8b898dd2 0x1e2c1db4b8b8d2e 0x11843be847d0f17 0x177c1038b2d0ea6) (w 0x16fc2e284c70bc2 0x1ecc3f1879f0a1e 0x212c2d0882b1016 0x2e2c37f868f1092)))))) (q (q (q (q (q (w 0x13ac47988bf11d2 0x20d437547538792 0x19541078b76971b 0xc4c28e420f83fe) (w 0x6cc5c14b778d26 0x6525c7c89f0b12 0x2d242df4b918e7e 0x2e5647c85d91727)) (q (w 0x271a5bbc4fd16ed 0xb245b6cb0d16da 0x2e664f386dc972f 0x14740728b97972e) (w 0x239a5cdc6af0d26 0xe0c4734b9d93f2 0x11d42528654973f 0x216444280890ade))) (q (q (w 0xb4c0da81af03fa 0x230444f8b9f1706 0x239a5c1c57d077a 0x3ec5c18ba18712) (w 0x16625c1c51d01ca 0x2e0c0074ba388f6 0x13f4349851d01ca 0x2e0e4778b771182)) (q (w 0x239a5cacb9511e9 0x2e54250859f03b2 0x2e9644f81290b12 0x17644e4c9c90b7d) (w 0x11ec25088f9174f 0x3c5d2809508ea 0x147428c80e50782 0x1a4c2d08b8311e2)))) (q (q (q (w 0x2e6c47e84fd0d1e 0x23d431188c116ee 0x199c36c4b7791de 0x11c435789c71707) (w 0x27d43744b9b87de 0x1a5c35988ff0b2a 0x202c3b3830093eb 0x4ec40481110632)) (q (w 0x2ec05b865f113e 0x23e425d85d9011e 0x2c9205bc47b11ea 0x21645ce80bb836a) (w 0x188c05b813b894a 0x4aa05bc2bb0b22 0x2304072800f0126 0x2e3c05b886a8ecf))) (q (q (w 0x230400789db01be 0x26f25c7c89f0222 0x2e3c0448859036a 0xcfa5c7c47b113e) (w 0x7fc01e823b0712 0x1904333866b016e 0x3c25d80df0596 0x1d9c5c78095011e)) (q (w 0x115c46088e30436 0x2a542c888fd11da 0x227c05d8858807b 0xb3c00780930112) (w 0xef44608693007a 0x11ec54a89f508ae 0xfbc23884790c46 0xe0c472403d9736))))) (q (q (q (q (w 0x2de5a388088127 0x23e42ec80bb8cbe 0x23f401e88f1144e 0xfbc238847b1736) (w 0x23d43118b771552 0x175c36c403d91de 0x20ac3f180df8b7e 0x1a4a10dc6ff1092)) (q (w 0x8ee46086af16de 0x2df219fc7d10f69 0x1ed65ce87678222 0x20261e4858711c6) (w 0x1cfc08780810335 0x161c44f81590ea6 0x1bba3a9c8e50c46 0x1d4a41bc6ff106e))) (q (q (w 0x202417c82cd0726 0x188c2c38b8b0d26 0x276e12889da8ea7 0x23f44768a950ea5) (w 0x202640488ea93eb 0xe144734b4791ea 0x14644768b4716ef 0x2df6477803d07da)) (q (w 0x21645c5c1d70b3d 0x201432f847b0916 0x17642df87df108a 0x16fc36386e88fbf) (w 0x211441588350fc6 0x2e3e37f88431092 0x1f7c47c863d11fe 0x21ac27e868f0b42)))) (q (q (q (w 0x161c3118b7d0a62 0x27d447888fd0792 0xfb428c88ed0476 0x23d4477803d11d6) (w 0x8ee23d8460807b 0xd4c3efc725109d 0x204437749f58dfe 0x23945bec369069e)) (q (w 0xaec074800f02e6 0x23045038885028e 0x156c27e88ff0d26 0xf6311803d0aa2) (w 0xfb40728431001d 0x26b2503c5190a3a 0x2e9647c8b9b9386 0x2bb25d4c38f113d))) (q (q (w 0x1daa01ec03d0c22 0xc04427876b8efe 0xda44424bab8dfe 0x1464016851c975b) (w 0x2ec623d8470975f 0xa42384bb38782 0x26ec2ca4bb588ea 0x2ed45dcc47b176f)) (q (w 0x23ac1e487b49777 0xb4a3dac8e31776 0x19540fe8bbb973e 0x144608bb50942) (w 0x13f43498b47177b 0xef45bb87b511e2 0x2ebc4768aa90dca 0x1ed647a803d11de)))))))) (q (q (q (q (q (q (q (w 0x2d1e35788c1172d 0x2d1c5dfc32b0db9 0x14b4357886b0d26 0x2ebc4768005152a) (w 0x2e3c47e4b47807a 0x2ef447583c9172e 0x13f434786930b42 0x141de86231182)) (q (w 0xf45d788ed0dca 0x2d1e5a388f111ea 0x2d1a5c7c3190da1 0x2ebc55487b516ee) (w 0x9423c47b5807a 0x271a5a3cb1307ca 0x2e9c47e4b978c7a 0x23423c83c1172e))) (q (q (w 0x188c5da847b0976 0x18f447c88f5077a 0x2db2404c8f51012 0xf044e44b6d9182) (w 0x11ec25d808d08f2 0x23aa4e4c5d9176a 0x2db447e89c90ea6 0xef44788809058e)) (q (w 0x16845d788ed0d26 0x18f447c86b30d1e 0x1d4e31188f5007a 0x23c43a989c71529) (w 0x18f43598baf1442 0x23bc3da88ff007a 0x2ddc4608bba8ea7 0x184434786950d6e)))) (q (q (q (w 0x1d4e01e80050ea6 0xc1ad8ba102e9 0xda41a747b5800a 0x13f43da86929013) (w 0x1d4c01e85510aba 0xf43088b02807b 0x2b7c2ca403d8ea6 0x20ac3de47538cbe)) (q (w 0x46444f47b59052 0x27263b583049053 0xf601e85ab15d9 0x1a3c34985ab16dd) (w 0xf45b588fd0d5e 0xfb428c403d9182 0x23c44f4adf975e 0x11c45da83ee96db))) (q (q (w 0x16644d7819696df 0x21640ac8491036a 0x3c04a8089113e 0x230423a8bb500f2) (w 0x1b825cbc8e50afa 0x276c1294ba18652 0x14744764ba780b6 0x2ef622883be9777)) (q (w 0x13e44e3403d807a 0x6d444f4bc1877e 0x2f1608881949787 0x2baa5e3c84d0a1d) (w 0x16fa01ec03d08a2 0x28bc2884bc98bb2 0xc1c36e4bcb8f96 0x173c11586e0979b))))) (q (q (q (q (w 0xc1c3484bcf8be6 0x17cc10685ce97a3 0x2f5627b84e497a7 0x2eda3c2c785076d) (w 0x1c743744bb7890e 0xfaa5ebc65f0e3b 0x17345ecc5cf005e 0x2f761f385d497b7)) (q (w 0x26d62e689b50ba9 0x21aa5efc5eb0db1 0x238c473831f03b2 0xd4c0ac8b9c97c3) (w 0x185c2118ade86a7 0x112c23a4be3807a 0x2f96211861d00b6 0x196c393c7270dd1))) (q (q (w 0x11c41e085bf0bae 0x20d43f1859508f6 0x2124422882b0f8e 0x23e447a86ff1086) (w 0x27a41294be78afa 0x2f9c47f86ad06ae 0x108c30e88c117ca 0x2f96548889e86af)) (q (w 0x11d442c8079011e 0x2f9e23d84910b26 0x45c5bdcb7b113d 0x2fa6460800f155a) (w 0x21645f5c1b51739 0x9445cb849917db 0x2f9c2cc8be90012 0x1bfc42188450f8e)))) (q (q (q (w 0x147407d84230afa 0x108c30e8b4706ae 0x2f8c2d088f9007a 0x2e5e205861c86af) (w 0xd5e1df835715bd 0x11d457c88070a39 0x109c2258adf1182 0xefc1ab88ef162a)) (q (w 0x201e2c48a9086af 0x15540d4889f11de 0x11d42cf80790342 0x2b7c07d817b0846) (w 0xefc1ab88f10a3a 0x147e1e0851e86af 0x23fc5f1ca2111e1 0x14525f3c7030e16))) (q (q (w 0x8143d28b2d0216 0x1f143ed85a90b8a 0x149420a83b70f12 0x1e7c2ca89910a52) (w 0x202c3e387b30fc6 0x212442588451056 0x121c1e4857f1086 0x12645f68a5297df)) (q (w 0x1f1c2118b6f08f6 0x210c5f7884511d6 0x23cc45f88e90dfe 0x23e41df843b0c06) (w 0x23b42bf88e311ea 0x2fce01880be97e3 0x21ac44f8859145a 0x6a40d781bb00f2)))))) (q (q (q (q (q (w 0x165452984650a5a 0x211440587c70f3e 0x15fc46088431096 0x23ac1e484870dfe) (w 0x114c225888516de 0x23bc58a84270ac2 0x23e41df857f17e2 0x2dba516c8f511da)) (q (w 0xefc0bd8a538846 0x2fd60e388e697e3 0x2fe62258bf78b3e 0x196c3748697138d) (w 0x111c30b85a10b7e 0x210c42288350792 0x1bfc424882b0fc6 0xf447c8be711ea))) (q (q (w 0xd4c1c788e497f7 0x145408882fd113e 0x17142ed82050f4a 0x18742d0823d0b7e) (w 0x118420584150c2e 0x1ecc3f1879f17f6 0x1dfc415880b0ef2 0x1bfc42788491096)) (q (w 0x10ec47988bf11d2 0xf2455188e3077e 0x28b44788bf111d6 0x2f9c1ab88ed0cf2) (w 0xbf647a803d11f2 0xbf42edc55511dd 0xefc33c8a2d11e2 0xbf647c8be706ae)))) (q (q (q (w 0x23c44758bef0dfd 0x15a45b788ef1552 0x23fc223844b147a 0x22fc47488e305fa) (w 0x10ec301867911e6 0x2f9c1ab88ed077e 0xbf65bb88f511f2 0x27bc59681570a91)) (q (w 0x144c26384bf021e 0x211c41c87bb0a1e 0xd5e424882b0f66 0x16fa3d9c6970dd1) (w 0x5642a449ef8b42 0x144c51f8594945b 0x1f8c4cb85be947f 0x168437f88491056))) (q (q (w 0xf41df84230c2e 0x176438389978afa 0x1b0a5f7c8f111fa 0x3a4129869303fa) (w 0x2c5402f800f02e2 0x2d1c30e8bef11de 0xefc01e88c10846 0x1e241db4bef8dca)) (q (w 0x16fc3e283c517f7 0x1a3c0f985a10e92 0x1a5c35186a50446 0x20344d686d50cca) (w 0x1f3c3e8882d0fce 0x1c1c3a985950c66 0x2b7a406c4870bb2 0xbf447c88f517de))))) (q (q (q (q (w 0x227c556851c905b 0x162437f4aad9182 0x212c55685db17df 0x16c2df87e51016) (w 0x11c423a85a10782 0x108c24a86170c3a 0x23d447c85d90e0e 0x2ff62d0868e8fcb)) (q (w 0x26b42df8bff8d2e 0x211441588250fc6 0x176438388431092 0x1a5417586c29803) (w 0x300437f4c038d1e 0x270c36a4c018e0e 0x20b43f28ade9387 0xbf447e83bf007a))) (q (q (w 0x108c5dc8b6e8fcb 0x23a454a880d11d6 0x1c1c21d88f3117e 0x23b42c288f511fa) (w 0x30160e38a48905b 0x2e4e47583c91725 0x161441688f117e2 0x23f42ec8707077e)) (q (w 0x300c2d088f511f2 0x1f9447682fd0dca 0x2a8c54a880c905b 0x15545b788f111d6) (w 0x20b447784270896 0x23cc45f88e90fca 0x23e41df843b11ea 0x23c23f2c2fd11fa)))) (q (q (q (w 0x300447a480d932e 0x2b7a416c8f90afa 0x23f42ec8707101a 0x288447a88f905fa) (w 0x2dba406c7e511fe 0x20b24cbc4230896 0x2a544cb88eb0792 0x23b447788fd11ea)) (q (w 0x20345f188ff147a 0x1f9447f8a3d11de 0x1a4a17ec2fd077e 0x9b40ff8ba70d62) (w 0x2ed433786730bee 0x108c24b861d08ea 0x203625586728fcb 0x2e72416c1b31739))) (q (q (w 0x23a42ca848106ae 0x1c142c388f3117e 0xd5e42188450f8e 0x16fc2e282210bd1) (w 0x1f6c3f785a90bd3 0x14941db87890f8a 0x20ac3f183570a52 0x23b41e486ff1092)) (q (w 0x22fc474870515be 0x10ec301867911e6 0x161c47a86c50cae 0xefc17e87e511d6) (w 0x167a1abc8c1007a 0x19cc3c4c8e70742 0xd5c47887e5894e 0xd5e17e83bf007a))))))) (q (q (q (q (q (q (w 0x14f428e811710d5 0xf424b8b10932f 0x2e9e1ab82fd077e 0x2b7c54a8bb91621) (w 0xf4478857d174e 0xd5c47e870105fa 0x2f8e2538b10974f 0xefc01e8357174e)) (q (w 0x17dc0ff435785fa 0x112c1738a990cde 0x1ab434986fb088e 0x30062258b10974f) (w 0x23041ab88ff174e 0xd5e17e83bf007a 0x5640a6837111c9 0x131c25f8b2c86e3))) (q (q (w 0x118428785df0032 0x1e643d785bf0b8a 0x1f1c3e888450fce 0x1c242ca8a3f0f9e) (w 0x9b433947998792 0xd7402f844b04a6 0x109c30e88c1162a 0x28fe56b83b68f5f)) (q (w 0xbf41ab87af11dd 0x2e6217ec03d077e 0x3c30e82510626 0x14745d780e5140e) (w 0x1abc4e343579182 0x239c15888588f5f 0x2e745d3c1b515af 0x30261ce88e6980f)))) (q (q (q (w 0x1ebc35786730dba 0xd4c4724c0b807a 0xd4e15d823d06b2 0xc64183830111c5) (w 0x151459285070dba 0x1ee41a9861d0816 0x1f4442287690eee 0x2fac2cc87cf0f8e)) (q (w 0x302c23d84a510b2 0x23b43d782bb0d5e 0x1da601e85411552 0x175c205823b0cdd) (w 0x1e7c1a985bf0c3a 0x20ac40587790fc6 0x213c424884b0efe 0x1da447583c90dfe))) (q (q (w 0x2aa447a88ed0f5e 0x1f023b4c03d0a82 0x28342a447b98fa2 0x2a640a7840b069e) (w 0x2c3444281ff11ca 0x15bc1b182e706aa 0xaec35788c10df6 0x23fc38287688f83)) (q (w 0x1504554803d0f82 0x3024339476991e2 0x2c823e0cb930942 0x1d9442c882b0e72) (w 0x19cc43583010966 0xe7419b811111ca 0x1f0447389f90706 0x175c18c830711c6))))) (q (q (q (q (w 0x1da436c89c70dba 0x15041ab88ed1552 0x1a3c2d088f5007a 0xbf435786930576) (w 0x1d960b9855086af 0xc3c503800f1732 0x14745d786dd01ca 0x3a45e68b988ed3)) (q (w 0x1f0630e855106b2 0x23c23e7cba911c9 0x2a8c10d87050aa6 0x1f0421688eb0792) (w 0x23d4460876911da 0x1da63ef86fe8437 0x51c1af89f511c9 0xaec30e8551047a))) (q (q (w 0x156c10d88fe86bf 0x1a4c01e835711de 0xbf4357868f0b42 0xd5e08883008437) (w 0xbf23e0cba511e9 0x55c3d247df89fa 0x23c5958549113e 0x2dbc23b88590816)) (q (w 0x165423d8491091a 0x211441c87c70f76 0xf1c1e78843108e 0x23e45ca86ff0782) (w 0x23d447988bf11d2 0x4ec58847e391da 0x4ee47e803d0fc6 0x1e7c2308353172d)))) (q (q (q (w 0x1dfc405847b0ef2 0x2e54427884b1622 0x23d447e83c90dfe 0x5340a787ce8fc7) (w 0x1f3c2b388848f9f 0xd4c30e840b0a92 0x1dfc41c87790f76 0x1a4c37f884f108e)) (q (w 0xd4e01e87df05fa 0xd4c4788a950275 0x86c01e87e311d6 0x1f7c34785a10d26) (w 0x1da41a7413b91da 0x221447287cf06a7 0x1bec2b7836306aa 0xbf401e813b11fe))) (q (q (w 0x4ee3ef86930576 0x15dc15983a10315 0x2a3c37d84a1094a 0x7ec17482e7172a) (w 0x15412582d308ea 0x1874128805f00b6 0xc4c1e08a07001e 0x14645d78adf01ca)) (q (w 0x23042a0813b0a3a 0x23f417e83bd007a 0x1a3c2d086930436 0x295c23040558fbe) (w 0x102c5ca8b1108f6 0x23d447e83c906be 0x154c4788a9511da 0xe4c0fe82d28277)))))) (q (q (q (q (q (w 0x17c074817504a6 0x157430e855106b2 0x2b7c09d42e9885a 0x15447782e911d6) (w 0x86c17e803d1182 0x1f7c34785a10d26 0x4ee56f8aa280ab 0xba447785891739)) (q (w 0x1f7c34980550276 0x15617e803d1182 0x186430b8063086d 0x23d45e488f88277) (w 0x23fc2b288f085d3 0x1e621aac7010e12 0xd7e47988bf11d2 0x185a2bbc11111c5))) (q (q (w 0x16623b4c5a10816 0x1523bccbef1372 0xbf410d88fd06aa 0x1bfc593854680ab) (w 0xbf61e484608437 0x185c5768447077d 0x15601e80550b56 0x2f6c54a85d70d9d)) (q (w 0xf8c28c435591fa 0x1eee2f5866e8f33 0x1f7e47381db10b1 0x5343f1c07d032d) (w 0x1e7c1e084649057 0x212c07d880b0a42 0x1e7e03e86ff1522 0x202e03e8a6d032d)))) (q (q (q (w 0x20e62a387cf1109 0xb522d6c1f10b59 0x7ac10a42d583de 0x16c60f885b0842b) (w 0x952129c1ed04a5 0x7b412c425583da 0x95e0f6825684b3 0xb4a10cc1eb0431)) (q (w 0x7b412d42d383de 0x210e0f789e684b7 0x912422c09515b1 0x1c1c4d6424583ca) (w 0x17962da85e4908f 0xf52354c5b90d51 0xeac20f43d58752 0x10761d5841c883f))) (q (q (w 0x179a20dc3ab0835 0x16e435545e78b6a 0x1a9e2dc86a68d57 0x81a162c1e70589) (w 0x16dc31d420783c6 0x18de2db86368c77 0x1332268c3ad09a1 0xeb426744cd875a)) (q (w 0x90e0f28242899f 0xf4a104c1e30411 0xea41e843d38752 0xf460f485a68753) (w 0x16a22d2c1e90b49 0x45c54545a783d2 0x21261ec8a968b53 0x1522425c589133d))))) (q (q (q (q (w 0xeac5ae48c18afa 0x26b62bf8b40933f 0x2c924dcc3ab1659 0xeb43d249e78afa) (w 0x1e962c18b4e875b 0x202a3a9c70b0ea5 0x160c3bc480b8b1e 0x281e53b8a7a8ef3)) (q (w 0x2107c007041d 0x1c6400047178e2e 0x1c4638880008e33 0x2389c7130001) (w 0x1d040f940018e2a 0x1d063a181f28e2b 0x7ca3a1c74503e5 0x1d240f947458e8e))) (q (q (w 0x1d1e3c183b683e7 0x1bfa1dbc787076d 0x1f4439846ff909e 0x1cb63bf872c8e63) (w 0x1f52399c77f0e65 0x20c43c647499062 0x1c4641987108eff 0x1d1a3a0c8330e81)) (q (w 0x208c3eb47479066 0x1d3e411874e8f07 0x1c4a3c3c8230fd9 0x208c3a147139046) (w 0x1e1641187848e87 0x23c6c8030fb1 0x200c3a240019006 0xede40183b68e8b)))) (q (q (q (w 0x1eaa397c7c50e5d 0x1f1438b47ab8f8a 0x1f163e28bfa8e2f 0x1d62395c77d0e55) (w 0x1df43ae47598efa 0x1c663be87188ebb 0x3a0f5c1eb001d 0x7c400741f783ee)) (q (w 0x7b60f6800e83e3 0x3a0f7c1ef001d 0x227400741f583ea 0x1f4646c800e8efb) (w 0x3a3eac883001d 0x215c00747d791ba 0x1e00381fe801f 0x7fa005c00b03fd))) (q (q (w 0xebc1e8400d801a 0xf461d785a483ff 0x7fa1d7c3af0b4d 0x16cc1e841ff8b66) (w 0xebe2d983ae87a3 0x2d0a2d2c58d1789 0x1c144f345a78b12 0x1d9e2c687668fb3)) (q (w 0x1de23f6c5851549 0x2bac02a47798e0a 0x23f45f182e89007 0x2bd42df85d70db2) (w 0xf434885a1143e 0x185a411c8f51006 0x20ce3448831888e 0x154401803d1046))))))))) (q (q (q (q (q (q (q (q (w 0x14bc29387c49047 0xa9c17b800c909f 0x23e44738399073a 0x19cc119883317ce) (w 0x2f9c47c84a70cde 0x3b447583c91046 0x23b42728bf101c2 0x23d402a803d1552)) (q (w 0x86a17bc803077a 0x15ac44283998f9e 0x15440184bd073b 0x11d402d8a829047) (w 0x215e42284749067 0x23ac44f84950846 0x11c2441c5870b12 0x220c411489d8782))) (q (q (w 0x208e401805509c2 0x208c5f387e511f1 0x23bc401803d05ee 0x2baa17bc8030aaa) (w 0x185c02a87e5888e 0xbde17b803d0b56 0x23fa17ec41305f9 0x296c3cd48039442)) (q (w 0x128417e88ea9047 0x17fc33a488388f6 0x2366329827503f2 0x210a404c14f1011) (w 0x16b434748dd8616 0xefc27e89e785ee 0x7ba506c3bf09ee 0x227a52bc00b000e)))) (q (q (q (w 0x11d403c819d100e 0x2a0c24a81a9084a 0x2b7c52480fb01ca 0x11d2403c51d175e) (w 0x227c24a8845088e 0xe742c3858911d6 0x16b434880ed097a 0x279c4778a0d05ee)) (q (w 0x151c0a7888493cf 0x215c44f4a6d8ad6 0x1394076869090af 0x2a5e228867294f7) (w 0x129c52486dd074a 0x200e3808802874b 0x200c47e83a511cd 0x279c40188fd138e))) (q (q (w 0x15a460143a5941a 0xfdc50a4803877a 0x1b3c27982630446 0xd4432f86610da2) (w 0x2a4c4d3817f0302 0x20f441d87330e4a 0x176431286ed1082 0x221447c8369029e)) (q (w 0x23cc2b5844b166a 0x23dc21d88bf11d2 0x16b4401426391fe 0x2c42279c2f7141a) (w 0x201c55448038c92 0x1a5447788351366 0x201e17b8a0d0b5a 0xda441ec09311cd))))) (q (q (q (q (w 0x221440386ed13cf 0x1ab447f86970ad6 0x13ce50683a509e6 0x201e2b58bad0dd9) (w 0x17fc5cf826311c9 0x288436181fb05ae 0x1a5c17b88ef077a 0x6a41d288f511fa)) (q (w 0x23ba131ca0d1492 0x2ea21cec4bd073a 0xe76477839d0b12 0x162447584e110ad) (w 0x282453685871552 0xe744728807106a 0x12f447784470896 0x2dc331439d91fe))) (q (q (w 0x201e1a4860c816f 0x283413186ad0739 0x98e1d284f30d2e 0x2f8a1cec39311c5) (w 0x1c1c47f88f90c92 0x2834279c8fd0e02 0x2c6c07d8bba90af 0x1bc2551c6fd16a2)) (q (w 0x29041a885490c0e 0x21aa552c77314b6 0x6a40ec889f1546 0x2a9439b8a49180a) (w 0x15ac442814f06d2 0x239c37e869711ee 0x239c1c188e511fe 0x283417b88570d5a)))) (q (q (q (w 0xb1438b875e90af 0x33416d810101fe 0x227c0bf886b0b4e 0x292460281a903b2) (w 0x181c0a788bf11d2 0x20241a886f10482 0xda43998725106a 0x22143e18a09029e)) (q (w 0x23dc477856b14da 0x239447f84bd0d2e 0x13cc35688e70706 0xe9413186fd10ae) (w 0x23bc50682f70cf2 0x1b4c51b8510819b 0xb160a5834e84c7 0x33216dc42116dd))) (q (q (w 0x23e2066ca0d0aaa 0xc021d2c4a717ce 0x5342d244f38ed6 0x1d7e27b8aec8de3) (w 0x215e34884f90d29 0x119c506ca6b032d 0x1ee43e78548946f 0x238a536c413139e)) (q (w 0x16944738aa3870a 0x273c5ce8723035a 0x23ac25188590f9e 0x227a552c8f714da) (w 0xe3c03c8ad9832e 0x202420588e508ea 0x1c8c3dc87730a92 0x2bb63e789cf1702)))))) (q (q (q (q (q (w 0x11dc238805d0871 0x29b457688ea9643 0x23fc552859f0352 0x2a9615d88f711de) (w 0x14641f18a6d11d5 0x23bc47b8aa511da 0x1e644754aa58d26 0x2a94576c5871552)) (q (w 0x13dc27e88ef110a 0x2a962a985650ace 0x19bc33a82750ca5 0x2ce45678b44964f) (w 0x2a92596c8f711f2 0x2a961df80cd05ee 0x66408781090e31 0x2d0e1e089b49683))) (q (q (w 0x1e625a7c6af17bd 0x12f45fe4b5d89aa 0x65c03e87de9727 0x5345a587c3139a) (w 0x29240d48bf9113e 0x23dc552856b110a 0x1cfc0cb4b9985ee 0x1e40d087cf113e)) (q (w 0x111c2b58475110a 0x2e9624a8a490352 0x23aa5abc4bd16ad 0x2e665528b99174a) (w 0x23aa5d2c05b04ad 0x2ea62058413143a 0x2a0a5d6c7190f59 0x2eee005800d000e)))) (q (q (q (w 0x174a5e2c4bd0d25 0x118a5f1c5d70402 0xc7c4db4a0d941a 0x1f42458a0c97df) (w 0x2fc60a68b1a941b 0x7640e9886b110a 0x189441b4bf98352 0xd4241bc8f711f2)) (q (w 0x6c450648119022 0x2fee2f58b34941b 0x15da5fec62511f1 0x2da2bbc9f9070a) (w 0x14420d40b78c4a 0x2e642ed441b8c16 0x138429145db954a 0xf8c23b8845023e))) (q (q (w 0x1624475889f092a 0x15544778aa90b0e 0x176e0668aa50bb6 0x1c0447c8b4f11f9) (w 0xefc2b288ff0e06 0x23f2552c0cd0bb6 0x23fc47c870117f6 0x33417b8a2117ce)) (q (w 0xbde2ed8aa5074a 0x2e421ccc4c50731 0x27e442c87cf035a 0x2b7c28e84a301f6) (w 0x221427b839911da 0xefc2a988ef0ace 0x27e21d2c2f711f6 0x154c47783a50b12))))) (q (q (q (q (w 0x202a1d2c8e7077e 0xf3423245db835a 0x132c4dc407b80f6 0x161c2a385491733) (w 0x220c411854497cf 0x23ac2098587098a 0xf0423048838942 0x302e5c386ec9813)) (q (w 0x14c42a387b5108d 0x3ec5c847b5898a 0x5343da88ed0a3a 0x71c0ec889f10d6) (w 0x23bc2b3888509ee 0xbdc47d86990aa6 0x23d41df856511fe 0x167c47381a911f2))) (q (q (w 0x303631186e88f6b 0x2fde2c48bf7113d 0xefc2a988ef0f6a 0x151c52e85108f6b) (w 0x303e26285310206 0x188c0ca87350dd1 0x23b428e80fb1622 0x227c435814d181e)) (q (w 0x1a6427b81c703b2 0x167c0d482f711f6 0x159447f8567110a 0x23f43da855311de) (w 0x1cd647383a5077e 0x1cd23dacbf5113d 0x154c47783a517ee 0x20d437643a5877e)))) (q (q (q (w 0xe0c4d988e506d2 0x221447f873591ce 0x23f434c856717ef 0x159447f82f711f6) (w 0x2bb44774c0f877e 0x98e082826295db 0x13dc1d28aed181d 0x22121d2c3bf0aa6)) (q (w 0x19f45284c0f8732 0x238c5d58bf71702 0x147407d87cf061e 0xc644428c0f11da) (w 0x13f427b85650dba 0xefc2a988ef0ace 0x29461d282f711f6 0x154c5288aed138d))) (q (q (w 0xe941df84fd09ee 0x23b444188f695db 0x2e0c441cadf0276 0x23bc27b88fb0942) (w 0x2f7c2d788f50aa6 0x2fde1df84fd05ee 0x16fc2a287b90fcd 0x2eea607c4130792)) (q (w 0x151a608c32f066a 0x21ac0a68b1b163e 0x6a40e381d9113e 0x227c5fb8a229827) (w 0x294455485890a3a 0x23bc27b83a515da 0x11da1d2c3bf0aa6 0x288e02e800307de))))))) (q (q (q (q (q (q (w 0x151a528cb6f0872 0x19f637688090cfa 0x185a554c62317ad 0xafc5b44aed8c46) (w 0x238c5f088e50202 0x27e41c2838310d6 0x227a5b4c1a903b2 0x302428c4bf7832a)) (q (w 0x305e1388654982b 0x306e30b8c198c42 0x14643cc84690b5e 0x71c5fc889e983b) (w 0x307e07d852097f3 0x98a610c1050a21 0x1a5c3404263863e 0x1f143f74c238b42))) (q (q (w 0x309e38c87f0984b 0x1ffa614c63d0275 0x5345b44c2b8f8a 0x74c0e38885113e) (w 0x1d043f585e496d3 0x30be02e8a82985b 0x14745d780e31505 0x1a645f78aa29863)) (q (w 0x2b1c08d8a829547 0x52c3f14bef8a36 0x71c42c8885113e 0x30ce0d481db03a6) (w 0x285631986311429 0xf4a61ac6250cbd 0x306a61bc7190f22 0x12f428e4c1b885a)))) (q (q (q (w 0x30ee34b86dc9873 0x2f5a188c3110a39 0x283c4044c3d8d2e 0x53408082bf032a) (w 0x19f60a7867c9013 0x151a507c3c90b7d 0x29241d24c3f829a 0x227c41588589883)) (q (w 0x1bfc60281db139a 0x15ac44281a911ce 0x20ae47788eb074a 0x3102621c1d311cd) (w 0x2d642a2482b9056 0x3106014852296b3 0x1b3c622c5d70cdd 0x15143de89a7188f))) (q (q (w 0x23e45db88ea9893 0x313625e85189897 0x31462a28c4f8782 0x11ec3374c539322) (w 0x273c4fe86490b2a 0x16b42dd85e498ab 0x12f43a3868f0fd6 0x16542a283f908fa)) (q (w 0x31541df84eb0d66 0x27f436785d7044e 0x273c4db89a714b6 0x23dc2098a1f1702) (w 0x23bc47588e911e6 0x312262ac65711f6 0xd7a624c40b088a 0x16ac47a8b1108f6))))) (q (q (q (q (w 0xd7e01e88fd0b42 0x4ec624cc490c2d 0xf402a84bd06be 0x23bc47588fd18aa) (w 0x18ea62ac8ed11f6 0x315e307860904ca 0x1a3c3c285a10ffa 0x12f425f848108fa)) (q (w 0x1fd44fe85450b2a 0x104c5c089cf14b6 0x1a5c32b88e911e6 0x316e418813a98b3) (w 0x316447b803d06be 0x23bc47588ed18aa 0x1a3a1afc8fb11fe 0x18241df85a10d66))) (q (q (w 0x11ec33786230c92 0x175c2a28595097a 0x296c3fa89fd0d9e 0x287c5c089cf134e) (w 0xdd44734c558826 0x19cc2f782731776 0x192437d844b0cde 0x2824628846098b3)) (q (w 0x31462ca87c714aa 0x19cc2f782731775 0x1bec628847b0cde 0x317651f84ce98a3) (w 0x165406b848108fa 0x1ee44fe85450a92 0x1fe631186090ff2 0x300262acc5511f5)))) (q (q (q (w 0x13541df8c490b56 0x23dc01e8055097a 0x312647d88fd18aa 0x300262ac4130a89) (w 0x3142600c64918b2 0x104c3fc86fb05ce 0x1a4c47b85a10b5a 0x13ac26a80550d1e)) (q (w 0x312434b8c01077e 0x23cc625835f0a02 0x23fc47788eb11d2 0x1ad45dd435f91f6) (w 0x2ca62098b288ff3 0x143c2a284590b29 0x273c5178a5b13fa 0x1314600ca1f1702))) (q (q (w 0xf5600b83d49893 0x312e24384631322 0x1792628c0810f01 0x17964db86cf044e) (w 0x287c4d385a30cf6 0x1e143f587fd18ae 0x104c59484c30e8e 0x19ca3f5cb810fea)) (q (w 0x1fac47b863d180e 0x165423d848108fa 0x23cc4e78b2513fa 0x2edc47c88ff11d2) (w 0xafc4714c0791fa 0x23c262bc39311ca 0x23c41af88eb180e 0x1c643c8435f91de)))))) (q (q (q (q (q (w 0x132c0268c07802e 0x15244c884631896 0x296c2098b290c1a 0x273c3d08b810fea) (w 0x11c6034c5f890e 0x26442318c4b0996 0x301e24385450a92 0x66a625c1190a39)) (q (w 0x227c04084650036 0x132c2a189b91896 0x1f6c1e88681097a 0x317c603840d0f8a) (w 0x23cc32f86c70bb2 0x14ac29c88bf11d2 0x273429e886b0a66 0x296c50f83410dfe))) (q (q (w 0x20144e787a11702 0xefa62fc4871366 0x2214630c56f0ae2 0x69a632c1af18c7) (w 0x151c232814700f2 0x312c29084bd0782 0x69e632889f0232 0x14f443584870b32)) (q (w 0x27f43d08b8114b6 0x15bc4424c67939e 0x312c44f8b4b18d3 0xefc47b8b29097a) (w 0x239a635c6490c7a 0x2b5c3394c6d8562 0x1664637c47b0912 0x69e2c981a698e3)))) (q (q (q (w 0x319c47c8c6b18e2 0x296c29e886b11d6 0x273c4fe87a11702 0x31ae2b8813a98cf) (w 0x23ba631c14d18c5 0x319e47e8a9518ce 0x31ce6258191113d 0x12f42a484630b32)) (q (w 0x2ca452d87a113fa 0x31d62098b81139e 0x23da63bc4bd0a89 0x14f4435803d18ea) (w 0x69c2cc4c79890e 0x273c52d87a113fa 0x102c2a241a79702 0x16ac25e8c7b8c2e))) (q (q (w 0x319c47f4c7d80aa 0x148a1afc8f106be 0x1c6c4004c67897a 0x3206636867298ff) (w 0x273c4fe8c6f0b29 0x321641685969907 0x2eea643cc7d1621 0x11f43f54c898552)) (q (w 0x1ba23f5c5950902 0x1a645c44c8b9482 0x3236311803d11f6 0x178c33282230da1) (w 0x1b442ec83d08bc7 0x7cc16c82df0d06 0x18c43e287db0bc6 0x14cc37486ed0c66))))) (q (q (q (q (w 0x269c5208a930a72 0x2e045a28bb70682 0x323e2438699143e 0x33c06a831b0601) (w 0x87410389b903e6 0x2e542e08633079a 0x17641d7865f0cca 0x1f1447a874d0fb6)) (q (w 0x103463e85470e8e 0x296c54985390a66 0x2edc595876b15ea 0x1bfc50f8b81168a) (w 0x15425e8c8d090e 0x22fc47c8c8f11f6 0x23f447b88f311d2 0x324e31286e89923))) (q (q (w 0x2e045208699191e 0x164422b835e992b 0x22fc47e8c950a82 0x166264bc8f311d2) (w 0x31343404c998352 0x1b1c47a83d107ba 0x263c13486650bb2 0x1e143e287fd0fb6)) (q (w 0x326e1f888e911e6 0x121c64d840d18a5 0x31d447e8a950a66 0x287c1a087b90f42) (w 0x23cc47488bf192a 0x273c4fe8c99192e 0x317c29e886b090e 0x2d145498bb7152a)))) (q (q (q (w 0x39c2744c5f91fa 0xf7464ac5210a32 0xeec09d85af192f 0x23fc1af863d0772) (w 0x2e3a64dca950b22 0x239c33883a70bae 0xd8c5ce8b8f974e 0x1a6437486ed0c46)) (q (w 0x287c4d386791936 0x326e47e8b811482 0x18da64ec63d18e1 0x18de37486ed04d6) (w 0x1ff464e88ff0d32 0x326c2cc847d0f0a 0x23e422b88e911e6 0x14cc29c8b811482))) (q (q (w 0x2f9a64dc8f711fa 0x5345c881970026 0x7240e08885113e 0x6a42cc848910b2) (w 0x17320e0c8bf11e6 0x1c625f3c3dd0bda 0xf040ab84670102 0x23a46258519113e)) (q (w 0x104c2a487a1117e 0x132c25e89cf0f72 0x31d423e878b1652 0x14f443581c11936) (w 0x23cc54a85390a66 0x1c8c62f854111d2 0x23f44e789fd0f72 0x23fc31e8c828383)))))))) (q (q (q (q (q (q (q (w 0x1ba42eb8ad49907 0x320c34c8c9b8d9e 0x2e045208a1f134e 0x273c4fe859508f6) (w 0x89c31681f29907 0x1b3c37486ed05be 0x130c34c8b230f8a 0x320c47b8b290fd6)) (q (w 0x7042ca848108fa 0x2e044fe89a71482 0x23a447989cf143e 0x317c47c88fd117e) (w 0x1fae1dd8c968383 0x1a0a62fc2bf0125 0x3ec28e4c838b42 0x327608e8214992f))) (q (q (w 0x67c28e4c9f8056 0x328e1ee85cc9943 0x175c2ec88f50b56 0x31d454988f70cbe) (w 0x1482652c487168a 0x329463c4ca7823a 0x31e629e886b0c46 0x151c37d8371113d)) (q (w 0x148425e86890232 0x16ac5ca83c10a32 0x2e0452d88ff0b42 0x23e42438c7511ee) (w 0x23dc1af83b90276 0x273c63a89fd1932 0x21ac2a0859108ae 0x23e463c84870a7a)))) (q (q (q (w 0x23f40e088fb152a 0x31e61ee852086bf 0x1a9464cc31b0da1 0x199410e820703e6) (w 0x2e542ec83cd0b82 0x2bd445f88f311ea 0x2d145498a1f134e 0x16ac09d4ca991f2)) (q (w 0x1d343ed83af1952 0x18cc31887470f8a 0x32441dc8ca50c46 0x23a44798c7511ee) (w 0x14cc29c854108ae 0x21ac0e088fb152a 0x23e424388fd0a7a 0xee409d435f86be))) (q (q (w 0x54c3d484ce9923 0x312c2a483b7113e 0x31d425e8a5b08fa 0x23cc2098b291702) (w 0x16ac5f34c7591d2 0xccc1968bba994b 0x2e745d388e7074e 0x35c2674ca98352)) (q (w 0x116459588c1099f 0x1ea43ed83af0b7e 0x166423e83b70f8a 0x1bbc36383631952) (w 0x296c52089fd0dd2 0x287c5c089cf15ea 0x190431188e911e6 0x329447a863d11fe))))) (q (q (q (q (w 0x21ac63a88f7007a 0x14e429585330a7a 0xff43374ca991f6 0x12ac5f64cab87fe) (w 0x15464384d5077e 0x19cc2018670995b 0x32c608c8520995f 0x32ac6578ba7113e)) (q (w 0x296c4fe8c71195a 0x23dc47d8b81139e 0x14cc29e886b18ea 0xd7c65485390a56) (w 0xd7e47e81c1152a 0x1512638cca50079 0x1182267c8c1099e 0x31f21eac46307aa))) (q (q (w 0x31d62a085ab1922 0x19d2654c35f176d 0x32ce4738cad8562 0x11642df8cb58bae) (w 0x1ea43ed84cf075e 0x12241db87c510b2 0x1654351847b08fa 0x296c52089fd0dd2)) (q (w 0x287c5c089cf15ea 0xf447f88f507e2 0x23cc301863d18e2 0x188c28088fb11d2) (w 0x1ba432488fe899f 0x188c27584ef077e 0x21ac639846698e3 0x2f9c47a882d0b7a)))) (q (q (q (w 0x31742778c710d9e 0x35c2d0848108fa 0x27f42a486090b2a 0x296c3fa8a410f42) (w 0x273c59284bd134e 0x104c5948a1f1702 0x23cc31184cf11ee 0x321a267c50111d2)) (q (w 0x296c4fe859508f6 0xd7c2678b81139e 0x23e40e088fb11fa 0x31b465745bd9952) (w 0x27f42ca848910b2 0x23e426785bd139e 0x23f40e0835f1952 0x31742778c468b7b))) (q (q (w 0x35c23d848108fa 0x296c4fe85490b2a 0x287c5c089cf134e 0x16f447b84131652) (w 0x23a44798501099e 0x23e41af81c111fa 0x16ac60144cf9952 0x152402384668b7b)) (q (w 0x171400c89b90e1a 0x290c3ed83af0a26 0x27f42ca847d0f8a 0x28bc57a8a5b0f42) (w 0x131c50f8b81139e 0x311e1e48c01097e 0xeec1f885bd11ea 0x23cc301863d007a)))))) (q (q (q (q (q (w 0x70447d88bf11d2 0x300425e8ca911f2 0x31c61af84cf11da 0xf2c289801308cd) (w 0x120423e83ad18e7 0x15243068595009a 0x296c3fa87a113fa 0x287c5c089cf145e)) (q (w 0x188c63888f70826 0x23b460088bf11e6 0x23d2638c35f099e 0xfc409d8c470b56) (w 0x23cc30180550772 0x150422b88bf11d2 0x311e60084bd11f6 0x119c30783c903fd))) (q (q (w 0x31cc3868047009a 0x11f43e28a430fb6 0x27f42a485950902 0x28bc52d87f50f42) (w 0x104c50f8b81139e 0x12fc6388c4711ee 0x133c4768c01098e 0x70445f88e911e6)) (q (w 0x16ac30b41c186be 0x1b5417086a886bf 0x1acc26a868e899f 0x133e26786ce8d53) (w 0x1c62600c6b50d21 0x1194230804b0026 0x144c06984d0988f 0x6bc5ce4c718a1e)))) (q (q (q (w 0x134462387ac990f 0x32a6287851301a6 0x32de01e85ed1355 0x116465b860911ed) (w 0x1e9c0ff8c710782 0x12043e28a430fb6 0x188c47a88e911e6 0x269c2f24cb991f6)) (q (w 0x28fc63845e5943e 0x1541f883b69977 0x143c63884bd0f52 0x31c647d88e911e6) (w 0x32f61df84d900a9 0x1a3a65fc1671505 0x3642664cc1897a 0x152661c6830d02))) (q (q (w 0x185a662c4dd194a 0x107a663c63f084e 0x332623284610096 0x2fa4091811b16f5) (w 0x2fa626f8a8296f7 0x2fde07d811917ed 0x1ff2665c3c10a41 0x17bc64447878f0e)) (q (w 0x239c15883a68ffb 0x3336376831906c6 0x2212591cb230d32 0x333e47f8563190e) (w 0x165424488591646 0x2c9452089fd0352 0x23bc47e8b81139e 0x2c8e5db88f90382))))) (q (q (q (q (w 0x30b2668c71b0fe1 0x9ac16f822707e2 0x1bb436786d306aa 0x23f445f88f30dd2) (w 0x109c65e435591ea 0x32dc2f6835f185b 0x1a8c6384cb79356 0x16ac65b83550782)) (q (w 0x23ec47688ef11fa 0x1c6a1aac8f911ea 0x89c3f8862d05be 0x179437486ed0d9e) (w 0x290450f89a7136e 0x32e464045e59702 0xd5447b85e50d46 0x23f422b88bf11e6))) (q (q (w 0x2edc47c88ed0382 0x287c4d38a2f1646 0x11ec5c08a410fea 0x122442c847d0902) (w 0xd564e789fd0b2a 0x2e045208ccd136d 0x1a8c65d45e58352 0x23cc1aa83c90bca)) (q (w 0x23b40e088fd11d2 0x2c945918bb711f2 0x11f42408a1f145e 0x27f42ca848910b2) (w 0x23bc5928ccf139e 0x32d436743558382 0x320601582149647 0x331459a85c70a31)))) (q (q (q (w 0x5ac2bd4cb589ba 0x2dec2198cb795e2 0x1541dc83bb0a3a 0x13743478cb50b5a) (w 0x179434b869911f6 0x11ec59285910dca 0x17964e789fd0b2a 0x20a265acbe71479)) (q (w 0xf7428c4829835e 0x21642f28cce9973 0x2c944fe85950912 0x23f45db88f9139e) (w 0xd560e088ef06aa 0x17962de83bb00a9 0x2ada65dccb900a9 0x22144728369057e))) (q (q (w 0x15440a3816b02e6 0x2a0c08e843311c6 0x21ac4cb851d175e 0x330a55bc6990a7a) (w 0x1e9c1e8863713f6 0x1f1452187db0ffe 0x12c40da88588c6f 0x4642048599113e)) (q (w 0x85440b803913fa 0x14842e98681023a 0xf742f685a113aa 0x10ec23e83bf17ce) (w 0x2adc25e84d30c6e 0x14e447488f30c06 0x21ac47785330a56 0x16ec34c86570a7a))))))) (q (q (q (q (w 0x15740a488848073 0x2c5404083bf0e1a 0x227c0a384670086 0x312c5fb83c11506) (w 0x265c28e8519175e 0x14f443588bf11d2 0x181463783d48293 0x290c3c787a71986)) (q (w 0x1ba4311862b0e8e 0x273c1a08a410f42 0xe447b8a1f1702 0x14e447488f30b76) (w 0x23ec34c85330a56 0x185c2a68ab68073 0xf5634c86e90c46 0x168c3158a3f1985))) (q (q (w 0x290437483d511ee 0x16bc50f8b810682 0x23ec34c803911ea 0x14e447788e911e6) (w 0x32da01cc5330a56 0x15421983b90776 0x116c0a443d589ba 0x147407d85990332)) (q (w 0x14f44358c4b113e 0x5240d48b8e8293 0x188c31583631486 0x23a447986e90dda) (w 0x312c44f85330a72 0x1bfc4e6853d10d6 0x2e045208a1f134e 0xf744e789fd0f42)))) (q (q (q (w 0xaec5d541498a32 0x18de34b86cb0d26 0x5242d6875f1805 0x238c1ea88f70c6e) (w 0x2ebc07d811d1506 0xe426e89970a3a 0x23bc54a85910dca 0xd5429e886b0382)) (q (w 0x8a464e403991fa 0x32bc4ea85210ba6 0x18f451e83dd0bda 0x28f46558bee8293) (w 0x16bc30b84330a9a 0x2eb20a4c63d0292 0x1a043418cc301b2 0x171402186c7040a))) (w 0xf0454188e30b7e 0x147428c8baf023a 0x14ac45f88e9132e 0x18de29e886b0a66))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(28,614091103686223864886956113999),(30,1094505017351143598),(32,515043509127709532471063355532),(42,1094503916161794222),(61,100949106390483070995275783),(73,12953436218),(77,864778549428609102),(91,38690238422652149052342320),(93,4722875449008146071632),(102,1094501168389357742),(111,13208990287230585815110),(157,8707921672962785788108),(164,626470808782878214015415599257),(188,981886983952629915),(189,123709286916303),(211,23112392242658551927306959123469792298658299510863),(224,74959820859558744682094671),(229,88521223381088),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194621209362531),(259,1324087979945549830),(260,1324114368224616454),(263,623993417178057513059625566343),(266,819750800968704134),(267,1035923583082487942),(268,1035927981128999046),(269,576512435457507354),(285,12323366345242449625158),(289,1342104577746755594),(290,1342130966025822218),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,1053944579064422538),(305,2596448045819238029366478682644505),(347,1080969475564880016),(348,1572959),(354,11584825526706189361181),(361,837769598330101906),(362,1089973376486105234),(365,69521315265630145689002184),(372,108207716328588271648784454),(377,12684796050),(379,133605763907758),(382,826976288808761382545797021775),(392,968389381022212263),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,74959820859558744682070095),(427,11437373169657520209951),(431,1094504467595583690),(440,9334903777290224918555),(460,52592996037684879046664221),(462,11678244918),(466,1013422079767593088),(468,12027664488512367419398),(470,2028466291749516060052333485178886),(471,194621209395299),(475,14794739153262386675778),(488,194620672491619),(489,12027736546106405347334),(490,623995230714351888642495332491),(525,7343049349592778218679346689310795),(526,12175328513094859710474),(527,12175328519691929477130),(585,2028478670243140771177216585777168),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(627,1103514963975757970),(633,1950089428668399638),(641,309521584070567438007627341874),(644,3039591),(645,9298275992726473170974),(655,118211594076231),(699,106114549735447),(717,871548476862227118711013711904),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(734,76171477315286115515269330),(741,133056142303399),(744,1044962122311188519),(749,24181431293125247895814161),(753,931042135440921994812029796393),(754,76171477315286115515252910),(755,13282196222757367775272),(756,7302553858654636807934968194465862),(795,4126125181804858188639876288527372633315688537),(796,2515288693821595292415957181939756),(797,13429788193594314162220),(803,8670987641972487217325),(830,517286693199637728055689100903967571271709),(851,13724918087124272185396),(852,1139544311555875029),(853,13724936103172250435636),(888,86441553801710807428620317),(895,28992077918),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(910,1661898639633449068),(911,3449143),(912,2941239),(913,3514655),(914,3547451),(915,14020647019878414262380),(917,3350799),(918,3547417),(919,3318043),(920,3514653),(921,3547421),(922,6420043467130489520157),(926,11548112178695171801122),(927,19261292638),(928,14499591230488700059682),(929,14647165183078376472610),(930,14794739135668052885538),(931,14499591248083033849922),(932,3187043),(933,139104933011640),(935,3252519),(937,34156139369260889318031440),(940,3350827),(942,3350833),(943,16309305557),(944,13651153631026661179442),(945,1085484072456282316),(946,986403780672577675),(947,4722762847470307696671),(948,129758143471691),(949,3547447),(952,3383611),(953,3416379),(956,4612122917624390877215),(958,711649014735487006),(959,3187015),(960,2028448957264014187361744988487686),(961,3252579),(962,14647165200672710262850),(963,2990441),(964,123709018218670),(965,15052993570294320398402),(966,3285347),(969,3187019),(972,127008023134415),(975,532352905987289403600656392209),(976,3514703),(978,316941969755170267668999782422),(981,3318099),(983,9187573055373639852232),(985,1711502557166149740),(986,123706736386078),(988,3514715),(989,1121528814205984976),(992,594280738511653838060591497304),(994,14942313105852063088706),(999,95663618760731),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,563003285842886688),(1007,123706736386064),(1009,86441664446133808216096785),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1017,3383659),(1018,3416427),(1019,32342381659918175750930474),(1020,9335156016808080015528),(1022,72846377854950238275879057),(1025,76473708761179823231574216),(1027,109411771653769707727052827),(1028,20771520144003963081231980017037320217),(1029,24181431293125797785845777),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,1715904447336759322),(1033,6494024117452704669832),(1041,2842959),(1044,64986182960357731689832477),(1045,68010121061590514520817758),(1046,95664021446681),(1048,129758144512205),(1049,62871780481830026556358790),(1051,72544183036800958848548924),(1052,12765930611110388129874),(1054,1425466),(1057,837771247731761298),(1058,113810124980367),(1059,13872496542763753201752),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,23019389022),(1063,122408203798455938494070850),(1067,133605831123122),(1089,1477502318572165154248378282964861878432409217711563661403),(1102,114363102478407),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927821796849270862),(1127,963850593868234838),(1128,981864992377716826),(1130,8264852994036614611039),(1132,5111781311226231937892173995409608),(1134,837771247530205330),(1184,117661569892447),(1194,123159664902239),(1200,1117010365936238687),(1208,1035951070201561183),(1222,133605361377478),(1223,13429788191944845393964),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1227,64987511220504433540210777),(1228,3383655),(1229,3383583),(1230,9150666047626010296409),(1231,262466865186225991416331452422),(1232,6420237140058287759494),(1233,932357836364718222),(1234,932357836364963985),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1240,13023824671998182866958),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1245,23690477662),(1246,4722803383716452892704),(1247,3481959),(1248,1914086473058533414),(1249,4722911475605470642232),(1250,936862535235330183),(1251,1121530463741853896),(1252,1950088878576943126),(1253,116562259992721),(1254,3547423),(1255,28723642462),(1256,113813010628679),(1257,932355637073027214),(1258,118210788794503),(1259,86441664500191847218667534),(1260,123159933337695),(1261,8966176068551625236614),(1262,1013423728900579470),(1263,1135043461982617785),(1264,14020088512500382261301),(1265,118211527385238),(1266,72846340956976084891861126),(1267,95665900724253),(1268,139104596893867),(1269,105561438552154),(1270,1139543212648366288),(1271,1612413468148555846),(1272,1139547611231568050),(1273,1139543212648317130),(1274,4722789853673566847002),(1275,132506252337312),(1276,1581086),(1277,3121523),(1278,3514721),(1279,3481935),(1280,132506252288160),(1281,10589007612394208886816),(1282,119861130018911),(1283,529890930916863476570406436878),(1284,3383643),(1285,2892123),(1286,279802861550175732975517507601),(1287,13208337187768711700559),(1288,105562915291270),(1289,1008886590141939808),(1290,20771479616325677961960456857401491490),(1291,123709756678351),(1292,139103322120399),(1293,139103322103968),(1294,1040449725382910154),(1295,28186771550),(1296,16980385992),(1297,69521130771167260804972683),(1298,37782916841616125547069500),(1299,1085491219147604166),(1300,1135024764445753439),(1301,14430150806),(1302,12765570287404728147999),(1303,3449175),(1304,2810143),(1305,232759326963731751916523438102),(1306,3383639),(1307,232756606401022273084432007182),(1308,2547999),(1309,2810191),(1310,16980336840),(1312,3416445),(1313,14315123807345938333762),(1314,132506252378321),(1315,123155906289751),(1316,15101173920),(1317,1572894),(1318,1139547611231699122),(1319,1094504467595583658),(1320,579425459663930110651060027592),(1321,71032878368518053767520456),(1322,3383631),(1323,810746350761476242),(1324,139104395993297),(1325,3416411),(1326,2842967),(1327,1544786355342163994),(1328,136352327803005),(1329,1139547611097538785),(1330,1139547611097473208),(1331,139104933011688),(1332,136352327802993),(1333,2744607),(1334,52592996001656082027634717),(1335,1117015863494451230),(1336,1139543210836205744),(1337,136354475802753),(1338,7932928698149116207240),(1339,117659422408799),(1340,62871780463815627174445190),(1341,73753441132045579415355603),(1342,113261375897695),(1343,13208413754460270542886),(1344,1117005967889727583),(1345,95667310641286),(1346,8633787858466026315806),(1347,8929278060856559296542),(1348,73148646171804746002489439),(1349,118211795402899),(1350,132505111175335),(1351,9150670557827942449320),(1352,4722789838828884639758),(1353,3481969),(1354,1117010367009792089),(1355,132505111470256),(1356,129206173802669),(1357,1135039063399211180),(1358,1080987070167130256),(1359,3383667),(1360,7084382987553988771984),(1361,3914935895328682162842828511313945),(1362,1094498418201002158),(1363,3039543),(1364,71633577741663380926431312),(1365,7674750867052342616200),(1366,968389380283645982),(1367,113812742193233),(1368,38690238458685894813351992),(1369,138551351058529),(1370,2028404384168011861222355525255174),(1372,3416435),(1373,1058466322848465038),(1374,129207784038539),(1375,1139543212648317098),(1376,123159128031327),(1377,1058469071358771295),(1378,1008906382693097526),(1379,968389381894381715),(1380,12507342870528068485154),(1381,123156980547679),(1382,1053965468711075935),(1383,3481963),(1384,11585073225236054728730),(1385,1085497268072218825),(1386,132506722107501),(1387,132503030841360),(1388,86444616281004057234194446),(1389,1058466323049865370),(1390,14020102025498623565884),(1391,1035946125889749192),(1392,1116998264529805337),(1393,1573023),(1394,133605361377430),(1395,1040445877025054862),(1396,118211393167510),(1397,14161641672),(1398,129207784521837),(1399,118211393192086),(1400,1094495120404332698),(1401,111225898334040836727767088),(1402,3449191),(1403,1040449725315760270),(1404,114363102093451),(1405,968390482010407111),(1406,15101288648),(1407,864776898751209531),(1408,936862535503962271),(1409,133605831172309),(1410,968388282987135177),(1411,1058466322915647686),(1412,4929207434120662326116637918027847),(1413,118211594117267),(1414,16712106153),(1415,10589007612394208952352),(1416,9150670557827942711496),(1417,968389382498336903),(1418,120410617782426),(1419,986406529518846102),(1420,1135044011537268948),(1421,10551929440923711389721),(1422,12886204470),(1423,2842911),(1424,8634058125577939419334),(1425,7626782760942526372687358704123992),(1426,576514084926324768),(1427,9298244509318241714380),(1428,4722848419712927940687),(1429,563003285842837578),(1430,594281947437473454887581499466),(1431,127007620407462),(1432,1099011915513651410),(1433,232749654376493142173167042574),(1434,1135039612953886928),(1435,1085497268139204777),(1436,13356005721448725102666),(1437,109412682498185),(1438,109413823348873),(1439,1121528813870252208),(1440,67962582286409492337299852447543574538),(1441,9150666051479267770439),(1442,28455207006),(1443,968389382498762887),(1444,24093130846),(1445,104576031423285595509874717),(1446,23287824478),(1447,1121529914053157077),(1448,86441664356061815668711446),(1449,64987548258139110620332170),(1450,5756068777307792465944),(1451,1040449725315334227),(1452,35063091961365645899743306),(1453,900821639964467334),(1454,1094501717474189519),(1455,1139539913509281994),(1456,1139539913509298381),(1457,111225898279994892151955529),(1458,1094492921112412250),(1459,1292563883072307222),(1460,557131354769409613281387855963),(1461,1067482315981070457),(1462,932340790109265950),(1463,8486466158589753508040),(1464,111225898279994892219064399),(1465,232759326963731764560974307354),(1466,61057026490673648194666635),(1467,1499310),(1468,783712103579263007),(1469,7932883661052659376161),(1470,38690238400107759683215386),(1471,38689094625413994817773590),(1472,27918336094),(1473,1121530463809020113),(1474,62870636657579072731283472),(1475,25569525854),(1476,576529479565672542),(1477,123709018022033),(1478,15200693646216236204092),(1480,4722789838828884672534),(1481,134156726853715),(1482,594280738511653838059383537734),(1483,129758144053323),(1484,19109680905699008494701080303833989126),(1485,38690090862213657397018712),(1486,1425438),(1487,1532078),(1488,136904768413865),(1489,12987449150588899278880),(1490,1053937981860438159),(1491,8892127876326069903391),(1492,69823399119540917132550219),(1493,4722789852024635015190),(1494,12507189738243388162054),(1495,14430126215),(1496,113813011087441),(1497,113813010128967),(1498,114363102478471),(1499,4722875442960160981071),(1500,941322697374941272),(1501,98967724851368),(1502,15906537672),(1503,136905573720217),(1504,9187559539075924459720),(1505,783713203090890769),(1506,134156727500883),(1507,4722789869618968805446),(1508,13208413754460270772294),(1509,13023824702788267032598),(1510,136905573720243),(1511,136904701657257),(1512,1099011914909294775),(1513,1121523315976364201),(1514,119861130453138),(1515,38690238436166247409057872),(1516,70126220951341723301773511),(1517,8560329705974331457736),(1518,1040455772629418119),(1519,136905574195431),(1520,8301854583969796792377),(1521,127006881423399),(1522,52594102900876092815622158),(1523,1085494518957662409),(1524,8080642294214823067782),(1525,95664021446673),(1526,95667176087585),(1528,86441553801698162977775641),(1529,62870046267194771252543623),(1530,123706736386207),(1531,708166688654197874973787553818),(1532,86446498006569551689113687),(1533,9298280541963685781712),(1534,1080959576470036587),(1535,133604756594787),(1536,1139544311555596466),(1537,9298276039463033012434),(1538,123708817023135),(1539,258938448185570069859020344979492380704156157347381282),(1540,12323321309246243070026),(1541,576529479565557820),(1542,1711498159119638644),(1543,2170475350252355934763081817276495),(1544,1121502422503899308),(1545,4564020058271003430390744767676445),(1546,100953238983580835358826570),(1547,1135039063399170219),(1548,76171182140359338062610634),(1549,76171182131347190535807180),(1550,5111766455643455185869535104852172),(1551,14430027799),(1552,103366625961301253300871193),(1553,1666466567536140370),(1554,13318999627365622546498),(1555,13318846477486608433158),(1556,76473450479738995181469900),(1557,13466573579955298959426),(1558,8966176086145422131374),(1559,914326391666892934),(1560,968389380283785354),(1561,708169711669817767437420585019),(1562,111225898334040836727963728),(1563,2068998919981883390543564107759622),(1564,14429634643),(1565,16711614581),(1566,74051429380890989672857680),(1567,12765570287405264789533),(1568,968389378673074311),(1569,123706736386205),(1570,132506990542953),(1571,67963555842068352477073370509482319890),(1572,316947410253463009661259800655),(1573,118211594150041),(1574,14430027859),(1575,14429085767),(1576,136126905264829674339568550660943521112074),(1577,7018540731793652806057205068062794),(1578,12765628835850292445263),(1579,837765198873780275),(1580,9335151512112766492846),(1581,1062978719844090062),(1582,2312442308819152052944432278290450),(1583,869290393312092211),(1584,16980181149),(1585,9334953316886125994011),(1586,9334953316886528663583),(1587,118210788769875),(1588,139102516527132),(1589,76473266012298258085953693),(1590,132503030841489),(1592,465545327549641549699088304010208299548742),(1593,846851935645522180025751257095),(1594,7018315433057865028921890014216283),(1595,1558361475855900746),(1596,127008023060630),(1597,104580791318338378075430994),(1598,7018315433057865028918591479332955),(1599,13466573562360965169186),(1600,819750800968704151),(1601,1666456664482406450),(1602,106391892169539103224430617),(1603,95664021446685),(1604,8892141388779387945105),(1605,1878071421747232876),(1606,586854610392653935962315759710),(1607,1427417853996326543447779279023492129572274210),(1608,8707921672962785788105),(1609,14020102025498824941675),(1610,1089990971021230278),(1611,14430126103),(1612,113643749955257345633607733),(1613,7708246653142632420912230480904280),(1614,64986183027920525952475270),(1615,7932883670400454828183),(1616,118211594166431),(1617,1044962122311327945),(1618,8966203116541158547657),(1619,118210789040281),(1620,31243321877580584061201579937868077580969868541986),(1621,132506990485703),(1622,1085495067505336465),(1623,132506990485680),(1624,118210788843673),(1625,1085495067505180817),(1626,9335137995815990812887),(1628,127008023134409),(1629,8966176092743297286318),(1630,8966176086145489240238),(1631,8080457616942011859078),(1632,134156727894099),(1633,916177787583101432530488442964),(1635,1085496717980950733),(1636,6775141880085588885621298107613254),(1637,14429634631),(1640,13318999609771288756258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c54207862f0c11 0x10c38c870d0f16 0x238c54182c10406 0xf34290811d0236) (w 0x1a742df85c10782 0x137c34086870d8e 0x23a44798637097a 0x23bc2998539117e)) (q (w 0x23d42d1853d10d6 0xd043fa8cb50c5f 0x16c450f8b8115ea 0x2a5447d814911ee) (w 0x23f41aa853d10d6 0xe447f81c111de 0x1f456b86768293 0x6bc3478a910de6))) (q (q (w 0xf7444289ed0b5a 0x3ec1fe83ff113e 0x14646258a3d0ac6 0x23fc0a484dd0a3a) (w 0x7044778a950072 0x23f41aa853d10d6 0x221441485208073 0x52651e856307ba)) (q (w 0x2a5447e853d10d6 0x26445bd8cca8f4f 0x188c30b840b0866 0x23d42d785d90cbe) (w 0x180c64788ff0f4e 0x2a5445f88e911e6 0x23f41aa81c111de 0x16645a28a930f42)))) (q (q (q (w 0x23e424389cf13fa 0x324a3d3c8fb0072 0x158c44248298d32 0x2ade44f8a3f835e) (w 0x70447781491529 0x16641aa853d10d6 0x23fc24389cf13fa 0x23ec3d388f71052)) (q (w 0xe447c8b811482 0x1e9c47b862f11fa 0xd540e08a9511f6 0x287c1a08af511fa) (w 0x2bc20a4cb810fea 0x6bc205888502d6 0x2dec1e0889f1322 0x137428e85191896))) (q (q (w 0x1e844fe85990292 0xe447c8487139e 0x21ac0e088ef152a 0xe647e83550a7a) (w 0xf413883b90ca9 0x5262d5835f0c42 0x7062ea83ff0b9d 0x16fa1aacbcb0b2d)) (q (w 0x1fc3c0462f988a 0xd7c223813a8f4f 0xfa42904ad78b56 0x2f2e6558518971f) (w 0x20844c783b5099d 0x88c170871b1002 0x199442386d504d2 0x1f343e58a93134e))))) (q (q (q (q (w 0xed62ec85950ea6 0x2f2a3e6ca030329 0x1a2409d48018c7a 0x2f2e34486fa9407) (w 0x2fbe08d81171505 0x302a5e5cbcb0275 0x1a642ac888506d2 0x23ec01c88f111fa)) (q (w 0x115c4154c0b91fe 0x167a415c03911e2 0xd1c3764c45948a 0x296c52086850a8e) (w 0x131450f8b810682 0x1a644768c0b11de 0x239447e88ff11f6 0x167c61988e69817))) (q (q (w 0x1bfc4e683bb148a 0xe44788c0b05ee 0x1fc1224c6f91ca 0x15dc0a5819b06a2) (w 0xf245ca4c8f93f2 0x323c4734c9391ea 0x18c4351878b0eb2 0x290437786ed0c66)) (q (w 0x1bfc5c089cd0e4a 0x31bc47c88370c06 0x23cc2ac888506d2 0x23b447f88fd11d2) (w 0x302c17b83f111ca 0x31da647c03911e2 0x5242f28c778816 0x97410e871a996b)))) (q (q (q (w 0x188c32a89e10cc2 0xebc2e187dd0276 0x324c1e485d90b42 0x23cc3018cb511ea) (w 0x23fc47e8457117e 0xee433c88e511da 0xe44788c0b05ee 0x287c57a8c8f11de)) (q (w 0x2a4c5c08a4114b6 0x97663788f9168a 0x104c31288070a91 0x23fc12e88f7106e) (w 0x296c64788ef11ca 0x31bc47c8b810fea 0x10dc00484e484bb 0xe942aa882a900f))) (q (q (w 0x972415c03911e2 0x43c4dc425d973e 0x302e1e4850e93c3 0xbda637c4bd0a1d) (w 0x54c4f04c8f9402 0x27862a385150a8a 0x76443585311545 0x2a8e47f859f11ce)) (q (w 0x23dc65ac9ab11e9 0x118c23284130792 0x100c1fe885900fa 0x16f265bc47b095e) (w 0x197a662c1490a9a 0x11fe23f8ccb8c62 0x33361dd83fd1929 0x333e1dc85ed164d)))))) (q (q (q (q (q (w 0x1a12669c0fb1871 0x269c64d4cd5897a 0xda40494c9b9482 0x23c44738559110a) (w 0x2e0452086ed0072 0x23fc47d88fd0d32 0x3366666859e99af 0xeec66b85791886)) (q (w 0x23c412e882b0772 0x5644fc482b8072 0x2e0452d85470126 0x12f426e809391de) (w 0x239c2cf83fd0a32 0x23c412e882b05ee 0x3ec5484cd78072 0x1f42bc84dd0a3a))) (q (q (w 0x71c0ed889f10b2 0xeec66b81a903a6 0x239c41582f70772 0x97601c88f104ba) (w 0x23bc1cc8cd911d9 0x28842b68557110a 0x23ec01c88f104ba 0x20ae3cf889e8733)) (q (w 0x27b409d85ed0b5d 0x3fc4dc4cd78c7a 0x15240ca84c30996 0x227c435814d0a8e) (w 0x22fc47981c503ae 0x2da44734cd98352 0x9741cc855711de 0x23f447d803911e2)))) (q (q (q (w 0xe44788c8f0733 0x10343fd898e96d3 0xf241d784610e92 0x97437288fd1926) (w 0x1fee47a83990cf2 0x1fec4768c4d0125 0x239c32f866504d2 0x23dc4d588f50bb2)) (q (w 0x11ec20183fd14da 0x15b444288fd0b3e 0xe6417b855711de 0x27fc12e803911e2) (w 0x2da447c8b451526 0xe663fc86fa8127 0x3e23fcccb705ed 0x36e0a1814501b6))) (q (q (w 0x1c8c3fdcbf911cd 0x9742ab88ef139e 0x29b601c88f10126 0xe44788bf50125) (w 0x323e669854696d3 0x2da444f814d1722 0x22140d48b8114b6 0x24c2ab88ef0ada)) (q (w 0x23b412e803911e2 0xeec58c403994da 0x15741df40938bea 0x17c458c425d8ac2) (w 0x22142ae825d14db 0x18842288c1696d3 0x324e2058c178c2e 0x91265bc6970db5))))) (q (q (q (q (w 0x2e3a3aac7430eaa 0x26ec2cc41238246 0x337611786e099b7 0x337e66487931485) (w 0x852612cc250bcd 0xe3c62b4ce1805e 0x173c67085cc98af 0x121c5fd88f899c3)) (q (w 0x2f3c6704ce388f6 0x239c19b886a99cb 0x16640dc86e119cf 0x121c01c89cf13fa) (w 0x1bcc636867699d3 0x23e442c85f50db2 0x166423d84870912 0x31b64e789fd0072))) (q (q (w 0x2f3c370830d19c1 0x322425b4ceb8b9e 0x33b6338866f045e 0x1452677c33711cd) (w 0xc5a678c4c90212 0x17dc1758005042e 0x1b8427c86c109ce 0x21ac471832b0dba)) (q (w 0x145429680fb0222 0x23d447683c90a1e 0x18fc30b4217897a 0x33ce2fa83be89cf) (w 0x1304240847d0f4d 0x33c4287846108ce 0x94a3d3c3c918e6 0x17c42e64c7380be)))) (q (q (q (w 0x328e2f88ca299eb 0x165267bc127171d 0x317c4714cf98a4a 0x1fc6284c5f864e) (w 0x33c43d384670a4a 0x1e9e23e84810792 0x2f7c628c4fd1631 0x33f601c8cfb8bd6)) (q (w 0x1544320835d18e5 0x1e9c20586170c42 0x23a447988ed042e 0x16bc47a88fb117e) (w 0x31ce2fa8b18842f 0x85c0498aeb15bd 0xe42d78cc708ae 0x2d144ff8a1f145e))) (q (q (w 0x6240a2421799fa 0x97401b8337074e 0x221442c886b11ce 0x6bc0da81b3174e) (w 0xe410b85990352 0x19ba10bc9cf13fa 0x6bc5b44cfd8c7e 0x102c2a68c1496d3)) (q (w 0x33fe36086dc982b 0xdc19b814501ea 0x21ac473855d04ba 0x6d40d9888510b2) (w 0x27f42cc81a9035e 0x85c47c8487139e 0x23bc5ce88f10072 0x34061178bba842f))))))) (q (q (q (q (q (q (w 0xefa611cc230db1 0xcdc3704d038c86 0x2eec15388e69a0b 0x34266578d07845e) (w 0x158c44281af18d9 0x23bc10b8c6d947a 0xc4210bcb9d11e2 0x1b842e78ce109a6)) (q (w 0x24c5e78b1917b6 0x175c68243118bd6 0x197c4358d0b91ce 0x26cc66d88050366) (w 0x2fa65f485189a1b 0xfec612c2251849 0x1c321fdc65f0cc6 0x2a445c880d500fe))) (q (q (w 0x1a8415e86829a1f 0x23cc3ac871b0486 0x1a7c3744759917e 0x97c2ee87590f16) (w 0x2d8c305865f0cc6 0x121c3128417081e 0x23a447988f9165a 0x26cc41a88050b46)) (q (w 0x2e043fa8a1f0682 0x17ac675475991ee 0x1e843d384609a23 0x1d423d3c3c9067e) (w 0x88400c82070e2e 0x33c43b38513082e 0xf243d385bf0b8a 0x168c45f88e911e6)))) (q (q (q (w 0x18946864d13867e 0x115c671831111f2 0x23fc47b85b10072 0x1f143f785e88623) (w 0x344c20785290a4a 0x23a447983c90f4e 0x343a207c5a3117e 0xf041e6852101f6)) (q (w 0x10ec24085bf1486 0xefc2cc869f0bae 0x6bc34086871632 0x2b7c44284bd09ee) (w 0x103c476809304ba 0x195c3e38af50682 0x1d644d989cf143e 0x23cc18888f50b46))) (q (q (w 0x1b1422b88bf11d2 0x23fc47b88fb0072 0x23c4477821718da 0x109c5af4217973a) (w 0x17d432f88f88623 0x1d45c2440f8bae 0x924128807900fa 0x3ec30f828f0332)) (q (w 0x23e429086230cca 0xffc2038403081e 0x1d6601c85d70bea 0x1e9e1dd84031631) (w 0x1f7a3f7c1db11cd 0x1c643cb47df8916 0x1194664807f0102 0x23925c2c3c919e2))))) (q (q (q (q (w 0x305407d875916a2 0x1f7c5c288ed0a42 0xffc47c81a908fe 0x2c64049859f0bae) (w 0x23fc45f88e90f4e 0x20142d78559110a 0xcfc3d087231366 0x29b447a88fb139e)) (q (w 0x23bc2a98555074a 0x2e743018039042e 0x2e162eb8b188eb3 0x23e43ef8625081d) (w 0x1e9c58c80930b3e 0x26cc40288ff11ee 0x23bc2a98555074a 0x103e3ac8039042e))) (q (q (w 0x1d6650f83410d01 0x23bc10b8557081d 0xf2c0a989b8842f 0xcfc3dc89e10a8e) (w 0x23cc4e78b2b173a 0x149429484c5117e 0x23ec10b88ff1892 0x3034676440f91e2)) (q (w 0x1b8434b86bd077a 0x23fc2f58bdf1632 0x23043b486828fbf 0x1b740ac82bf0d2e) (w 0x238c1c1833711ca 0x2ddc311886b11ce 0x121c2cc8d0d0366 0x115c3f587df11f2)))) (q (q (q (w 0x26cc41a87c7173a 0x287c1a089cf0f72 0x23ec478840f11da 0x1da601c82170a82) (w 0x151c3efc1591079 0x24c56f84bd13c3 0x273c3dc803908ae 0x102c5764c0d842e)) (q (w 0x5642eb88c10cbe 0xe0c19b88e50dc2 0x16640d9886b11ce 0x16bc60688f9090e) (w 0x1f1c40287b90ed2 0x23b45ce89b3139e 0xe410b88f1081e 0x1da66478194881f))) (q (q (w 0xf2c2438c470a29 0x3545ef89b911f2 0xf4434086870d2e 0x1e2c26288bf0b76) (w 0x23cc20687c50fb6 0x2f3c5dd43d191d2 0x31b61368b96981b 0x8bc2d08bbb16b2)) (q (w 0x1b8467586970d76 0x18f42f58bdf0ce2 0x14941e84c8f898a 0x31242a385450a52) (w 0x1e8419f87b90682 0xe426289cf143e 0x23c430188fb042e 0x1b8435d8d0687a3)))))) (q (q (q (q (q (w 0x18f42f58bdf0ce2 0x1ae436c4cf18072 0x20b40d3886a9a0f 0x6a45db85410fd6) (w 0x23b44d987c70b32 0x23e4243821707a2 0xf46478840f19e2 0x18f42fb8cdd0ce1)) (q (w 0x23e42eb89ec99bb 0x6423d84870b86 0x10343c589b9188e 0x14542948525019e) (w 0xf2462485470a8a 0x22fc47488f3098a 0x273c3dc833f0f42 0x23ec10b8a1f15ea))) (q (q (w 0x312635d8bba988f 0x239a62dc63d18b5 0x34363708cf19822 0x188c322865f0bae) (w 0x14d429d8c2a9a27 0x9a4435843b131e 0x199432f81a7077e 0x23a447985d70bf6)) (q (w 0x2edc01c88050dca 0x1f1c24385990352 0x2eec68682171366 0x69e01c86bb0d72) (w 0x14ee2d78c910bf9 0x14ec6748c6b1109 0x344c30181a703f2 0x16bc62d88f9090e)))) (q (q (q (w 0x311c47684570a82 0x23d410b89b3100a 0xe4478840f07a2 0x1b64586853a834f) (w 0x23e42438d13034e 0x16bc4d9880518b6 0x115c478840f07a2 0x69e10b85410072)) (q (w 0x31ea1e8c26d0565 0x17ac2d789cf0f72 0xe941de863f1632 0x131401c81a70126) (w 0xe92207c21711f6 0x239a29dc3bb077a 0x1a1c34b86dd18be 0x102c30b85a10d02))) (q (q (w 0xe9422884c50a8a 0x287c1a087b914da 0x69c01c853b139e 0x26e24c7c8fb042e) (w 0x1ba432f869f0906 0x170c067801915da 0x23d42d783c90a2a 0x151c2a2840b131e)) (q (w 0x20d419f87b915ea 0x26cc4e78a1f100a 0x103c58c88f90bae 0x14ec01c88bf11e6) (w 0x23ec26288ff034e 0x16bc30b440f842e 0x17ac31f84470907 0x185a4c7c3ff074a))))) (q (q (q (q (w 0xe9422884470b8e 0x85c2a08c9507fe 0x103c476853b1632 0x1b02576c1a70072) (w 0x30ae4e385fd03f6 0x32541ff898f15da 0x150420788ed1632 0x69c29d8039042e)) (q (w 0x13142b68838881f 0x23ec10b89cf0f72 0x288241cc40f034e 0x3254207898f87fe) (w 0x69c29d82170a82 0x27b2576c83911da 0x1e7c3da4c47948a 0x221466c88590916))) (q (q (w 0x33342cf856d0352 0x1c8c3dc8a2107e2 0x23ec10b8541139e 0x311c47c883911da) (w 0x69c29d840f15da 0x189433d8bd6834f 0x104c47c8b2d090e 0x23dc47d82171652)) (q (w 0x1343158780881f 0x183c30483cd078a 0x17ac47a85a30b7e 0x2bd43fa88c1081e) (w 0x2e0426184cb0f72 0x23cc59489cf143e 0x23ec01c88bf11d2 0x175c10b88f70826)))) (q (q (q (w 0x189467688f8881f 0x1a5c35e86e90c46 0x1b6437083bb077a 0x115c4d988351632) (w 0x23fc20788f70072 0x301a207c1a711e2 0x2ca45db84c507e6 0x16ec2f588f91322)) (q (w 0x104c01c88bf11d2 0x273c3dc87a111e2 0x23ec10b81a711ee 0x23b46268b288f3f) (w 0x168c2df83c10792 0x287c57a879f11ea 0x85c0d388f711f6 0x318c44f479f8bae))) (q (q (w 0x20e6632889e8f6b 0x3092576c64b1819 0x2644331865f07ea 0x188c57688f9090e) (w 0x16ec36288e911e6 0x173423d8c0887eb 0xfd462988f90cde 0x23b43f583bf0876)) (q (w 0x1e843dc84c50986 0x26cc4e78b29100a 0x104c2d888fb0a82 0x23c410b81a711ee) (w 0x1e7c36c86bb0d72 0x57a1fac40f0072 0xd8439783710f9e 0xd2c47282430eae)))))))) (q (q (q (q (q (q (q (w 0x1b6434b86830576 0x51c11e8265009a 0x132c2a486090c1e 0x2ca43dc83410fea) (w 0x168c4e78a1f1702 0x103c3cf83f511ea 0x23dc20988fb0072 0x1ba20afc217034e)) (q (w 0x2cb441a8b290cf6 0x85c20988fb1366 0x69c47b88f90c4a 0x14ec01c8b190bd6) (w 0x23b2121c8ff02be 0xdc61e083c9192a 0x291430486230c5e 0x2e045968af50fea))) (q (q (w 0x90c47a85a3143e 0x104c47d854111fe 0x14ec10b81a711ee 0x57c510824382be) (w 0x16c467580390be2 0x18ea1fac039034e 0x196c13285e90f0e 0x182430783f90882)) (q (w 0x2bd43fa84610b7e 0x273c50f8b810f42 0xfd447a85a306e2 0x57c29d82430dca) (w 0x23cc0d388f70826 0x85c2a080390d8a 0x130c5cc415f91f6 0x85e2628c0a834f)))) (q (q (q (w 0x85a121ca4519f9 0x11ec33943f5909a 0x103e2cb8595174e 0x18be02a83ff0a31) (w 0x122433982a910b1 0xc9c473467b88f6 0x1cbe26e862e864f 0x1e1e2f88c2d0291)) (q (w 0x33aa3cfc4e30d29 0xaa433b484d8b56 0x2e663268bba95db 0x239a5ebc6230df5) (w 0x301e1768bbb06f2 0xece35383b30bcd 0x3a4183835b05a5 0x4040ca435b85ca))) (q (q (w 0x1a3c3128c3c9813 0x338c2f585c711f2 0x115c2eb83ff15be 0x302e28c88ff11ee) (w 0xefa606c1af113d 0xf745fd8c258896 0x30b62438c3497f7 0x30f635882c90d25)) (q (w 0x1654374847b15a9 0x26cc56ac7c7106a 0x23e42f58bdf0d2e 0x31364788039176e) (w 0x197c47b862318e9 0x20143dc8487185a 0x17ac4d989cf11f2 0x57c01c84570bae))))) (q (q (q (q (w 0xfcc2304c5391e2 0x13b406b8c5d0902 0x104c594862b1182 0x1ba43118c7511ee) (w 0x1e843dc86d90d2e 0x23cc4d989cf106a 0x57c33c845711d2 0x314c62688f10072)) (q (w 0x16b46608b28989b 0x2eac4714c5b91ee 0xeec2b94c5f8616 0x15042fe8c658772) (w 0xe458688ff189a 0x9b4225867298d7 0xefc205861d19e2 0xf425e84d50a8a))) (q (q (w 0x31ac2fa8c5b00aa 0x23b401c815f0dba 0x23fc62689cf0f72 0x6a41d388e698b7) (w 0x121c3328599051e 0x1a2463d4c6b86c6 0x31ee02a8c75897a 0x2ca466cc4bd15bd)) (q (w 0x23e42fa8c7b11ee 0x1ba4376862318d6 0x115c62d86970dae 0x23b4478803902be) (w 0x26cc41a88050f8e 0x175c62689cf0f72 0x1ee463a4c4d91fe 0x189447b8623139e)))) (q (q (q (w 0x26cc41a86970dd2 0xee42b94c5b82be 0x189447b8c5b00aa 0x1a5c37486af0a82) (w 0xe40af8c4d0db2 0x316e47f89b3106a 0xe43588d0918f5 0xfcc62e4c7582be)) (q (w 0x338e2ca846109da 0x19dc42c822f1911 0x338c644c47b0912 0x2ca431588c101ae) (w 0x23e463a88f70826 0x1ac4374862318b6 0x313436c86e10d2e 0x1f1c41a87a10f72))) (q (q (w 0x23a447989b3139e 0x23fc01c815f0cf2 0x10343e2462b91e2 0x143c2a285290a4a) (w 0xebc34787db097a 0x31362d086790c06 0x11f402380150f01 0x119c25f84c70902)) (q (w 0x104c59482fd1182 0xf244e787b90f42 0x316e2fa8c7a85fb 0x188c62d8c6b11f1) (w 0x1a5c36b86e90dda 0x170c17e88f7189a 0x1ee457a83c90b7e 0x1f1c4028835067e)))))) (q (q (q (q (q (w 0x26cc4e78a1f11ea 0x23a447985d718a6 0x23c401c815f117e 0x313636c803885fb) (w 0x2edc629c52d19cd 0xe43708c7511f2 0x313434b86e90c46 0x23c44d9883505fa)) (q (w 0x8ea62dc9cf0f72 0x188c56a866f0a0a 0x189447c88350dd2 0x316c47b84131652) (w 0x1e8462686970dd2 0x23c44d989cf106a 0x8ee47f862b05fa 0xbf626e872f1815))) (q (q (w 0x14d41028d0f1485 0xc04181847d113e 0x165c2cc811f10d6 0x2fbc1f888f511c6) (w 0x32ec1938b7b1506 0x23a447983d500aa 0x2ebc50f871f117e 0xc6426e851d01f6)) (q (w 0x8ec47782fd0dc2 0x57c47889b30f8e 0xaec62f43278072 0x23e45fd85ad0d2a) (w 0x1ba419388f70c4a 0x1b8434b86af0632 0x147407d82fd0db2 0x23c401c84dd0a32)))) (q (q (q (w 0x57c11d88ef11fe 0x331a17ec9b3106a 0x23d465e83c913de 0xc9e2eb85eb0bea) (w 0x33241e4878711e9 0x33e429487850f2a 0x23e42438bb708fe 0x23a44798603064e)) (q (w 0x23bc47f88f10072 0x20143e3815f0476 0x2bd44e787a11366 0x175c17e88ed143e) (w 0x12f4629850e864f 0x23c401c86dd0d1e 0x118229ac3c902be 0x2eec31186050cf6))) (q (q (w 0x14d434b86b10dd2 0x23d42d683c90b7e 0x30b447c85eb0bee 0xe42eb832711ee) (w 0x201447f88f102be 0xcfc3d089b3106a 0x23b450f8af5139e 0xf2465a432785fa)) (q (w 0x18c466f45358782 0x14a436c86970dd2 0x23cc2438bb719f2 0x23fc478803911d2) (w 0x26cc41a87c70476 0x14d430189cf0f42 0x57c17e88ed064e 0x11846368cf08477))))) (q (q (q (q (w 0x188c337867108f6 0x1b6437086970dd2 0xe429a823b11f2 0x26cc41a815f11fe) (w 0xbf447689cf0f42 0x1894393423b864e 0x26cc41a88ff0072 0x8ee11d88f7064e)) (q (w 0x188c6448c530b29 0x1b8434b86b10dd2 0xc9c11d88f90db2 0x1f1c41a82fd11da) (w 0x23c401c815f1366 0x1b405e423b91fe 0x19d43208d0085fb 0x301c5eb43278cde))) (q (q (w 0x26cc315c8050cbe 0x1b7458688f1090e 0x57c35686d90bae 0x1bea33dc0390476) (w 0x33c460387278c96 0x2c3433d88f90e5f 0x57c11d86ad0dba 0x310c2bc423b8072)) (q (w 0x29ec347467b8b3e 0x14ec2a0867a8f0f 0x8ec17b84030772 0x924472467b82be) (w 0x30cc60888f70c3e 0x188c312840b0b42 0x197c23085bf11ce 0x201439187a115ea)))) (q (q (q (w 0xf244d989cf143e 0x23bc2cf898d11da 0xffc2eb88ff0cf6 0x1b742f888f50806) (w 0xe40af823b05ee 0x167c0e885788c3f 0x21643f7859e94f7 0x100c30f87ef8916)) (q (w 0x187e0af823b05ee 0xee422b8a030a31 0x156439a88849407 0x187c34b867b11de) (w 0x328a30fc23b11fe 0x280c17b467b8b56 0x26cc41a86e90c46 0x1cd611d815f0d2e))) (q (q (w 0x21640d481bf1055 0xff453d859f0af2 0x23dc1dc853b0e6a 0x26cc41a86e90c4a) (w 0xbdc30f86d90d2e 0x23fc01c823b02be 0x167c3fc8b9c8e6b 0x1e8439a88ed0ff6)) (q (w 0x8ec47789cf0e46 0xda4472473582be 0x15646188173110a 0x1fe626e8c150aa2) (w 0x1c6416c810b1755 0x177400a8743040e 0x23d41d785bf0b8a 0x1e5c0a487830e9e))))))) (q (q (q (q (q (q (w 0x3324205804b0f2a 0x23b429a846108ca 0x18cc31288f70ff2 0x2bd437486ed0c62) (w 0x273c50f88350f42 0x23cc39a85411366 0x23fc33c88bf11d2 0xc6436c86970cae)) (q (w 0x57c11d861f0dc2 0x11ec3f7410b8072 0x2c9a085c23b0216 0x1b6437086b1064e) (w 0x42c47c8a450bea 0x57c17b83b90a76 0x239a085c0390476 0x100c2cf86dd073e))) (q (q (w 0x57c17b86ad0db2 0xe6085823b0072 0x19f2085c40b1139 0x171c60b415f86d2) (w 0x10b45b784710bd6 0x51c0d18ad8840f 0x28d428784bd0aa2 0x165c3e987c7139a)) (q (w 0xf8c2e6423b80f2 0x151423d810a85b3 0xcfc3dc85950a1e 0x23ac4d989cf0f8e) (w 0x211456c45358072 0x131429a461f80f2 0x1cd621183be8cfb 0x267c3c883b107a5)))) (q (q (q (w 0x6c02780cf0e32 0x144428785450a8e 0x16543e38a351412 0x211408f8a8a8763) (w 0x1e41df89d7113e 0x1d0e238847507ae 0x15140ac84bd1559 0x1d0c20584311182)) (q (w 0x1f4c3e389cd1412 0x1d0e01c88eb0b2e 0x16c3a7c27104a5 0x239c31086170706) (w 0x1e0e23a8a1d0b5e 0x10c45958b7b1871 0x16fa3f7c7830816 0x1fe61e088f50b46))) (q (q (w 0x14623fdc471143a 0x1fe625e87990ff2 0x20ae3fd840b1656 0x1da23a1c7431079) (w 0x23dc3f78b9d0fbe 0x175c01c88eb1056 0x2bd44e787b90e46 0x1b723efc8fb143e)) (q (w 0x30445dd882b8d7a 0x1d043ad489d854e 0xf944e285208eb7 0x1f7e3ef88fe933f) (w 0x2cac5d5867f0b7d 0x1de420588e30cb6 0x2e7430b87ef061e 0x19bc47c862511ee))))) (q (q (q (q (w 0x16bc47a86e10632 0xf0401c88eb0f32 0x13e428e80fb0a32 0x188c50f8af51632) (w 0x23ec4d988350dd2 0x23fc3ef86d90d2e 0x1de635c89c689f3 0x185c321863d077e)) (q (w 0x11c450e83d70b5e 0xf5c2b783be8fbf 0x12f43e78519110a 0x102c21185450a92) (w 0x1fe42a247df8fbe 0x20f23f7c7fb0816 0x147418788e3057e 0x168c3408683097a))) (q (q (w 0x1b8416c869711ea 0x16c43f785d70db2 0xe447587df11ee 0x2bd44e787b909f2) (w 0x13e647d8a1f0682 0x239a3bcc3bb0ef1 0x22423c47df9a0a 0x2a745958bef0816)) (q (w 0x17ac25e8c950a42 0x1504478879907c6 0x12645e08c1c8ff3 0x2e740da8859094a) (w 0x1f1c2cc803911d6 0x1f7a41ec47b1366 0x21ac666883d0ff2 0x26cc3e38599105a)))) (q (q (q (w 0x23c42a084f908f6 0x20f647f803911d6 0x13ac3bf87b70a7d 0xf041f98c950752) (w 0x14fe2e085bf003a 0x175c3fc88f50b46 0x150436288fb11d6 0x20f447b886b0a02)) (q (w 0x1f7c2ca8a1f15ea 0x1664416886b11fe 0x26cc27c847b0f8e 0x32523bfc8f10072) (w 0x1ede3cc83e309ee 0x32541df846916bd 0x2c3439747f9999a 0x1ae43bc872f8dba))) (q (q (w 0x1fe63db85af0ff2 0x17cc2908c9f0ba9 0x14fa41ec3e305b2 0x23d42d18d0b0a02) (w 0x1fe447b85b1107a 0x20b443586c511f6 0x16542cc877f11d6 0x26cc50f87c715ea)) (q (w 0xe42a084f908f6 0x22454144f991e2 0x21144d0453f811a 0x102c23c861b004a) (w 0x148425e84d70a8a 0x11a430b477f8a32 0x1f1c504877f8efe 0x11ec01c88eb0b32)))))) (q (q (q (q (q (w 0x1f243118c8a8ff3 0x1fe623d85990ff2 0x107652187930839 0xf0428a818f1739) (w 0x33bc36e418f88e2 0x1ba4501c697138b 0x308a54ec8ff14f7 0x344c32f86170bae)) (q (w 0x323c31e8482955b 0x10f454e8aad11f2 0x23cc301841d087e 0x102c47d84c511d2) (w 0x44c1ce4a9d809e 0x2d04067889f0e1a 0x63c1e080790a2a 0x22fc474847108ea))) (q (q (w 0x23e2067c03911d6 0x33ac2eb85eb186a 0x175c1e785be8227 0x1a5c06a86d90e1a) (w 0x3562d186810d0e 0x1a0434382dd0d55 0x127435c83be831f 0xfec47c849717be)) (q (w 0x44c47f818f0c0a 0x33c23d80d511ea 0x290c3c583b7103a 0x2a7447b85b10822) (w 0x23ac45f88e911e6 0x149429486c50072 0x1c8c4d98835100a 0x287c1a08af5067e)))) (q (q (q (w 0x102c33e852d10d6 0x1ee42a28547009e 0x33e47d84c5139e 0x321206aca030d01) (w 0x191437d41138a5a 0x23b20c7ccf1180e 0x33e47884f9019e 0x227c0da89b10b31)) (q (w 0x1e429f81a510b2 0x10b4238847908f6 0xb7607d803911d6 0x20b42108ba30ff5) (w 0xefc2eb87c715ea 0xb644d98a1f10d6 0x23dc2d8883d1946 0x137c269852105ba))) (q (q (w 0x23ec476879907c6 0x1b621cec03911d6 0x28f410383fb98a2 0x81e216847107b2) (w 0x15440a385a51739 0x14b461044f9885a 0x145403c89d0907b 0x12f45ce81110332)) (q (w 0x10b45bb88e309f2 0x1f4c4e6803911d6 0x2e7227cc7c7146a 0xe7427c89b196d2) (w 0x13e606788ef11e2 0x9c115830d0429 0x2cbc2f884790dc2 0x26c42cc430d87b2))))) (q (q (q (q (w 0x11ec1868a3d09f2 0xe4475842d040e 0x33c477839d0a02 0xcac672420791e2) (w 0x189453d430d8dc2 0x21ac18685eb11f2 0x26cc41a852d061b 0x20b418644f991ee)) (q (w 0x26cc41a84f9164a 0x17c451e430d91ee 0x26c62d88ceb09f3 0x16c44d8830d11fd) (w 0x23bc478839d040e 0xd742a84207819e 0x16c541825309be 0xefa186c99f08ea))) (q (q (w 0x1e9c5c1835d89fa 0x1b621cec44d1536 0x28f437989b18806 0x9c4186839d873a) (w 0x274621686170c42 0xef43748b2717f9 0x23dc36c8b190d2e 0xf045f44a0391fe)) (q (w 0x168c3fd85bf085e 0xf5c51e4a7b933e 0x12f454ec5191537 0x1b6450186970d02) (w 0x23dc2d18a7b0bae 0xb0438c4aad91f6 0x1e4434388e30086 0xea425e811d16f6)))) (q (q (q (w 0xfcc00e85190a42 0x23a42df85c10782 0x342c160c8ed117e 0x16642ca882d10d6) (w 0x1e465bd8b2487e7 0xd041f9847b1559 0x287c3e3883515ea 0x274447b85a31366)) (q (w 0x23bc01c88eb11da 0x1bcc58c43f391f6 0x11c41dd83ff0db2 0x16bc216861716de) (w 0x185c3108271073a 0x239a1cec5af085a 0x22761df8673113a 0x182404985f70c46))) (q (q (w 0x11c42058421165a 0x280c2eb85bf0782 0x168c01c88eb11fe 0x287c57a89b3106a) (w 0x23ec47b8b810fea 0x227c026819a93a3 0x143462b878b0e32 0x1a0434184c10992)) (q (w 0x23e431389c50d2e 0x18243078a3d0bea 0x11c423b840b00f2 0x16fc1e083cf078e) (w 0x22fc47488f30bae 0x1c8c2d1803911d6 0x287c1a08af5139e 0x44c4358b810fea))))))))) (q (q (q (q (q (q (q (q (w 0x21ac3ef89b30f8e 0x26cc3e389d10226 0x14041ce88fb11ee 0x23bc47a85af07e6) (w 0x16fa026c03911d6 0x21ac06a85051a16 0x11ec2cc8595105a 0x1f1c57a8341009a)) (q (w 0x23dc2d189b3143e 0x16bc1f98501073a 0x33c477820711ea 0x23ec478803911d6) (w 0x267c6178476809b 0x1072067c3e3143a 0x137c067404f809e 0x66444f40d58f32))) (q (q (w 0xe762168c16840f 0xfbc01680230281 0x33c0738520879f 0x19f2067c79907c6) (w 0x33c1f9c8ed152a 0xe4475804d11e2 0x69410347df91f6 0xec20d2c07901f6)) (q (w 0x1edc4768a95098a 0x23a42dd87df08f6 0x23c401c88eb117e 0x23ec4778603009a) (w 0xe43c188ea840f 0x14744cb87908763 0x10c42a28a83097a 0x23ac4cf83b10816)))) (q (q (q (w 0xec64e787b90072 0x10c43c1cb7b0a41 0x197c311861708d2 0x23ac1d8847b0b32) (w 0x2a4c4e789fd0072 0x16bc2ec83f3168a 0x23c447c820711ea 0x23bc47d804d11fa)) (q (w 0xe43db88ea840f 0x1f2464d87ca8763 0xeec1eb8c948f23 0x1f7e02d84748f93) (w 0x1d0a4e8c4310c42 0x135c28e899716f6 0x18fc1df89d11506 0x23ac47e899f1622))) (q (q (w 0x1fe226bc5af0072 0x18f43bf47438d32 0x1f1c504874311fe 0x21641df8beb0b32) (w 0x135c23d84a5092e 0x23f41d885af0f92 0x23ec477803911d6 0x23c4477820707e6)) (q (w 0x185a103c8fb009a 0x11c42d783d7191a 0xe4475842d01aa 0x148426f82dc81ab) (w 0xe447583e30f32 0x176455486168763 0x11ec1d888f50b5e 0x23f447d869901aa))))) (q (q (q (q (w 0x23e401c88eb085a 0x10b454d847081ab 0x146407382dc87e7 0xfcc51e83d713c6) (w 0xe447580d511fe 0xb761ec847081ab 0x239c4fc825d16f1 0x11d41e083d90476)) (q (w 0x23b401c88eb08e2 0x1f0426bcbb907e7 0x227a3a1c8fb0d32 0x14342a881990346) (w 0x239a0d1c079097a 0x68c3bfc5110aee 0x11e442c8beb0476 0x28d451e83d9093e))) (q (q (w 0x16543e987c7139a 0x23fc47683f308f6 0x23ac2168a950e86 0x23c402688fd0072) (w 0x23c606823a8347 0x11c423a88590782 0x1d4c442847b0922 0x176430b86230ac6)) (q (w 0x23fc0d188f50b5e 0x3544768a950e86 0x13447e88f111f2 0xe44758207085a) (w 0x68e1d888f081ab 0x166211dc42d0619 0x8ec23d84a517da 0x1a64374883f13fa)))) (q (q (q (w 0x188c320863d11fe 0x68c2d786170c42 0x23ec02688fd11e2 0xe44758207085a) (w 0x10b426b41a381aa 0x216211dc03911d6 0x165c23d8beb1646 0x20ec4fe89a70b2a)) (q (w 0x23fc34c86e9107e 0x16bc30b86230c7a 0x3540d18a950476 0x23f44788207085a) (w 0xe447588fb009a 0xe406788ea81ab 0x14845f7886a8347 0x108c27342078a7a))) (q (q (w 0x2fac63187688477 0x1b3c34c88ff173a 0xe447582d90bae 0x1f2c4e68a09134e) (w 0x23c42ca87d30f8e 0x11ec47788fb11fa 0xf8c4da84a510b2 0xb640d18403009a)) (q (w 0xe447580d50b62 0x21ac0018c9c8347 0xc3629e82070a42 0x125c1df84d30f31) (w 0x68c0678403136a 0xb642ea822d061a 0x13447e88f107c6 0xe447580d50b62)))))) (q (q (q (q (q (w 0xc3633e88ee8347 0xec647d88ed07e6 0x8b40138b770429 0xfce2ea85cd08ee) (w 0xfcc26bc3d91479 0x26cc41a882911fe 0xe447588f711f2 0xfcc47544e7861a)) (q (w 0x103c5ce467d8072 0x1ba43b4c6230e87 0x1e4436788271482 0x23fc59386990bae) (w 0x139c33e83d9147a 0xe447583b10842 0x23ec2d888ed061a 0xec634c86ec861b))) (q (q (w 0x68c54a8bb90619 0x35402688fd11e2 0x743c783a88347 0x123434d85c10e8e) (w 0x2e543e085d9091e 0xe447488f311f2 0xc3650f8af511ea 0x1742a28b7b18cd)) (q (w 0x139e23884770816 0x227c23a808f17d9 0x19d43048ba70816 0x16fc58885d70c46) (w 0x139c33ec3c107ae 0x1654186879191ea 0x168c01c88eb164a 0x273c3dc89b30f8e)))) (q (q (q (w 0x2e043fa8a1f15ea 0x1fe628088fd11ea 0x23ac47c85d90fdd 0x2bd44e787b90072) (w 0x23bc47d88f5143e 0x150c5fb851c907f 0x188c3408609097a 0x1e443f78b110d8e)) (q (w 0x14f43e4886b107e 0xe447588ef0ff2 0x273c3dc87230b46 0x1fd450f834115ea) (w 0x23ec47e88f51702 0x11c421787828a87 0x1654186867d0f07 0x168c01c88eb164a))) (q (q (w 0x287c57a89b30f8e 0x23f447a8b810fea 0x1b1c53d430d8a02 0xc3431b84bd0d02) (w 0xe447585430a82 0x287c1a08af50b46 0xc3647d88fd11ea 0x12f442c8c4b1785)) (q (w 0x1b1c47c8681094a 0x14f443582c10bb2 0xc3423d85950b32 0x168c01c88eb0a02) (w 0xd0457a89b30f8e 0x23ec47e88f5143e 0x198412f860a8583 0x1f1410f81f30c52))))) (q (q (q (q (w 0x1a6c34e86d50b82 0x1f042ec848f091a 0x22fc47488f311f2 0x26cc41288050b46) (w 0x2e043fa8a1f15ea 0x1da4304425f91ea 0x11ec47b84710816 0x1443c0430d8b2a)) (q (w 0x188c304860b087a 0x642eb85df0cde 0x144c2df84c10992 0xc341e085c50a1e) (w 0x2a542ca847b04be 0x23a447982c111da 0x168c01c88eb117e 0x273c19f89b30f8e))) (q (q (w 0x2e043fa8a1f15ea 0x23ec47b88fd11ea 0x13447880d50346 0xde41ba8bba809b) (w 0x68e1dd857481ab 0x97e2f082030b81 0x31f2160c1110331 0x102c23a430d807a)) (q (w 0x2cac2efc53f0a87 0xf5c02a84bd09c2 0xf5c02a463789ce 0x23bc3c184dd0cfb) (w 0x1344e787b90c6e 0x165c01c88eb11fe 0x1654248885908f6 0x1b1e47c88f11376)))) (q (q (q (w 0x1da602a84db077d 0x1e461f383d91506 0x11dc2f887690a7d 0x274421187911356) (w 0x11da3b4c5ab0292 0xffc44280ef0a7e 0xcdc68281af028a 0x239c01b81a913f2)) (q (w 0x44c3fcc86b0fdf 0x154248885908f6 0xe44758535097a 0x2dba089c5950b2e) (w 0x23bc216882d0ff2 0x165c36388ed0226 0x23e424888590ed2 0x23c44dd859508f6))) (q (q (w 0x44e01c88eb009a 0x1b1e59c8b930a89 0x1c6c3f888210765 0x197c331822504ce) (w 0x207c35343b385c6 0x150c36347698f8a 0x137427088ef0a7e 0x1fd437486970d1e)) (q (w 0x273c5c088350f72 0x23ac06785ad1366 0x23e447b86250072 0x4445b684768a87) (w 0x13bc28785110782 0xcfc37482e30ed2 0x20dc4d989cf106a 0x23a44798b7711c6))))))) (q (q (q (q (q (q (w 0x23dc312803911d6 0x21642a188ed11f2 0x11ec248848d091e 0x23fc08989bb0b2a) (w 0x23e4026867911e2 0x2c340c7411391fa 0x15120c7c6ad0dba 0x11dc5d481a516ae)) (q (w 0x1f1c50487d3139a 0x278c3da454387c6 0x102c23c81a5108a 0x27342a185450a8e) (w 0xf8c3e38a090fa6 0x1e6425e84e116ca 0x127c5ae83be8a87 0x2fac06788590932))) (q (q (w 0x150e47885430fe3 0x1bec29f8279017d 0x33c4603840709c2 0x1b6458689c70d1e) (w 0x33c42c85ad0dba 0x16540d4847b0922 0xe447589bb0b2e 0x44c0c786ad11f2)) (q (w 0x1fe6478804d11fa 0x5640cd801707a5 0x273c39181110ece 0x207e2e386d887a7) (w 0xf4c44f808f08ee 0x12fc34787470f1e 0x23a44798535097a 0x123c246847b0d5a)))) (q (q (q (w 0x21645bb88e30b76 0x239447c85950922 0x26ec01c88eb173e 0x23c26b847687a7) (w 0x23bc26bca3f113e 0x165c01c88eb07a6 0x1654248885908f6 0x2f1a1e9c8f91376)) (q (w 0xe447584770782 0x1a4425e80ed0a7e 0x21641e985ad0d1e 0x26ec2ca847b0922) (w 0x1ab40c787f911da 0xe447588fd0226 0x44e47c804d11e2 0x26ec2ca847b019d))) (q (q (w 0xf4e478803911d6 0x23b42f284bd0a69 0x144c087889e8bcb 0x1c643fcc3c1011e) (w 0x102c20c847108ea 0x1a5c42c878b0d8e 0x11ec248848d091e 0x1ee43fa85950dd2)) (q (w 0x131c3e38835067e 0x26cc4e78b81097e 0x179447b86250a6a 0x23e445f88e911e6) (w 0x23b401c88eb11fe 0x1b1e21681488bcb 0x1e4c0ff841b1659 0x123c3518a430e92))))) (q (q (q (q (w 0x1fd42ca86e9091a 0x26cc5c087c7106a 0x23bc36388f70c4a 0x23cc2dd83d30bca) (w 0x19e401c88eb11d2 0x44c47f86c511f2 0xa5220dc8f1009a 0x189433082670446)) (q (w 0x18dc3ae88f7106e 0x123424788590f16 0x165436a847b0922 0x1f1c40288250f72) (w 0x1f044d989cf0d46 0x23ac47488f30fb2 0x23e447a85d90072 0xf5465f857a8bcb))) (q (q (w 0x2d1c2a883b90776 0xf5626e842d00aa 0x16b434786970f81 0x179447784dd07aa) (w 0x44c47f803911d6 0x179620d88f1009a 0x7cc37782670cc1 0x17043e2821f142a)) (q (w 0x1b542d0848d091e 0x20d457a868f0b2a 0x1a943e38805104a 0x287c25e84bf0d2e) (w 0x23cc29a87c11366 0x23d42ec88bf11d2 0xf04638475d91f2 0x165423d848d08e2)))) (q (q (q (w 0x273c35187c7067e 0x10b447c87c11366 0x1e4e01c88eb11de 0x1e4a3ecc4e30a7d) (w 0x88c38d47938cf2 0x1e2c33086d504ce 0x2014412848d091e 0x20dc3a986a50d46)) (q (w 0x23dc31287c11366 0x1794476875d0f26 0x23fc20d88f50bb2 0x23c445f88e911e6) (w 0x88e08988f9009a 0x12f41dd8b430a1d 0xc3220dc68f0f0e 0x1b3c2eb89ab07b2))) (q (q (w 0x28244d3841b0d2e 0x23ac3e387cb146a 0x150436288ed0072 0x108c30b430d8b56) (w 0xfcc1ec8791007a 0xc342ca847b13a2 0xc3601c88eb0b56 0x11c423a87f90759)) (q (w 0x196c304840b0832 0x1d2440e81ff099e 0x123c42c8a43076e 0x165423d8491091a) (w 0x1f1c412833f0fea 0x26cc4e78b81097e 0x23cc18688f70a6a 0x23e433c88bf11d2)))))) (q (q (q (q (q (w 0xe447585bb0dca 0x23c55b430d91da 0x124426b885887e7 0x26ec2cb859508f6) (w 0x23ac1e9830d11de 0x44c47c88f10072 0x151a186c04d0446 0x2e540ac85a11982)) (q (w 0x139c47383c113f2 0x1f044e786970f72 0x165423d8b9f11ca 0xe447589bb0b2e) (w 0xf045d883b487a7 0x16b41748603085a 0x211c34b868f0b42 0x1f1c3e58999134e))) (q (q (w 0x23e433c88bf11e6 0x2a6c3c142e991ea 0xba42cb859508f6 0xf4c47784dd0dca) (w 0x1522174c03911d6 0x23940ac89cf0f72 0x23c473889f0706 0x23ac23884770816)) (q (w 0x2ffc5ca43b58072 0x14d425e83d38f82 0x124442c83b50782 0x23e44dd859508f6) (w 0x31ba1dac2e911da 0xf044e783d3067e 0x124442c83f308ee 0x26ec2cb859508f6)))) (q (q (q (w 0x23b447c803911d6 0xc341da88ef05d2 0x13447881130446 0xb8c24687688227) (w 0x1662111c6e90766 0xba6067847b0fe2 0x17c402a84bd1655 0x10c447787911356)) (q (w 0x524363840b0846 0x20d4111414991fe 0x189441b89b3100a 0x23a4479814911ee) (w 0x16ec47c8679117e 0xba447685250a52 0x23ac47e88ff1376 0x30e42a341498072))) (q (q (w 0xb8c27887688447 0xece1ff8470861b 0x2a0c1dac43108e9 0x267c42c83d38a7e) (w 0x1a3a20dc47b0922 0x139e26a84d78d5e 0xc36377830d0dd1 0x18da2f2c67d0a31)) (q (w 0x106c2cc8bed1396 0x1ee42f284e109aa 0x23b41ea88ef139e 0x134478803911d6) (w 0x23ba31bc8ff11f2 0x102c216867d9656 0x16fc1e0850508e2 0x1f1432d87db075e))))) (q (q (q (q (w 0x23cc23d848d061a 0x1494294860311d2 0x11dc1ed83d28cb7 0x13921e9c53f093e) (w 0x23ac1e980550f5e 0x4f2363c5410072 0x127c3f74753822a 0x2dba3aecbeb10b2)) (q (w 0x2cac1df840b0932 0x1d7402a84bd09b6 0x23ac5f588590d8e 0x126465e46c78072) (w 0x10b429f83d308ea 0x138c3ae80548933 0x216436388ef0932 0x2bd432d859917d6))) (q (q (w 0x19e44d98a1f106a 0x23ac47a88fd11f2 0x14b443585010072 0x138c0b885508933) (w 0x26ec24c86368cb7 0x13408988ff0292 0x99c3a2449991e2 0x197c331881d0bba)) (q (w 0x13c4171848d0d4e 0x20d45b186e9061a 0x18944d98837100a 0x52447a849911ee) (w 0x22fc47488f311fe 0x23e4026867911e2 0x1340c781498226 0x150c174418f91fa)))) (q (q (q (w 0x524478803911d6 0xba60c788f7009a 0xba44768c530db9 0x524356811311e2) (w 0x23ba174c8fd009a 0x11cc205854d0a8a 0x1ee424888590a7e 0x23ac4d989cf0c56)) (q (w 0x12f435688f90072 0x100c347869101da 0xba44e385ad07fe 0x1b6458685d7031e) (w 0x23f40a486ad0dba 0x27820a4c04d11e2 0x46444f89cf0f72 0x263429084bd11de))) (q (q (w 0x14f443583e30f32 0xe447586c5152a 0x14ac4dd8636831f 0xba647881130292) (w 0x6c00b81991739 0x1e3c10e85c30752 0x1a943e2874703e6 0x1ba42c9848d04ce)) (q (w 0x1c8c57a865f0cc2 0x287c41b8805106a 0x23dc31289b3139e 0x23a447988ff05d2) (w 0x14cc2958539117e 0x63c47a85d90072 0x23e4478804d0226 0x10fc027401b8292)))))))) (q (q (w 0x1ee432f85470a8a 0x13e4d989cf100a 0xefc10ec4231345 0x13a174c3d30a7e) (w 0x137427088ef0836 0x23cc30185e5097a 0x176401c88eb11d2 0x312c1eb8838809f)) (q (w 0x741d4441b8a32 0x15143028b950b82 0x1d1c3c7841b097a 0x23cc2cc865f0c4e) (w 0x23e447a85d911d2 0x1ee44d988050f8e 0x23ac50f8af5139e 0x1d8072)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,9298240000217163235422),(14,12706325280267946800019529812169865761047775014072314046840904),(28,95666102321231),(30,1094505017351143598),(32,515043509127709532471063355532),(38,1089994266803961950),(39,2709860442772908236792119049730121011164774472),(42,1094503916161794222),(61,100949106390483070995275783),(73,1135044011537342665),(77,864778549428609102),(91,38690238422652149052342320),(93,4722875449008146071632),(102,1094501168389357742),(103,1040449725382910126),(106,1139516821281816744),(109,64079857652130375701569672),(111,13208990287230585815110),(133,114363101438023),(137,8855446057363218088024),(145,127008022716551),(157,8707921672962785788108),(164,8855446057363218301022),(175,63145348290971402350547985950191345693),(188,981886983952629915),(189,123709286916303),(199,601708680978821023366004850777),(209,1008926176990273692),(210,10552321319519751225376),(211,2332724719933924086383570313297926),(224,127008761258150),(229,88521223381088),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194621209362531),(259,64987068498641716708647001),(260,1324114368224616454),(263,623993417178057513059625566343),(266,819750800968704134),(267,846785747288966696202599587919),(268,1035927981128999046),(269,576512435457507354),(270,1058459725644046478),(273,12766115255396575436826),(285,1085496717980852429),(289,8892389116998885998797),(290,1342130966025822218),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,1053944579064422538),(302,14698479773),(303,13208413748962376736809),(305,2596448045819238029366478682644505),(347,1080969475564880016),(348,1572959),(352,86441664482175249685929998),(354,11584825526706189361181),(361,837769598330101906),(362,1089973376486105234),(364,1044962122311327951),(365,69521315265630145689002184),(366,1040445877025063113),(372,8670924591575623418001),(377,12684796050),(379,133605763907758),(382,53199119357155448965939336),(390,517250467903357363642553964614383215116354),(392,1139539913509396685),(403,72846451646445526441164974),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,316941969976567255590525730838),(427,11437373169657520209951),(429,12416606363),(430,16443343048),(431,1094504467595583690),(440,73148055821959987861250119),(460,76473524271197995973050536),(462,9298240006267967594703),(466,1013422079767593088),(470,2028466291749516060052333485178886),(471,194621209395299),(472,14020102025499160502332),(473,1049453076279804105),(474,1058460275534053515),(475,14794739153262386675778),(487,69521130735134064464044180),(488,7084346957107501006992),(489,8670902070278951682193),(490,623995230714351888642495602862),(505,626463856204762072621379231777),(506,316947410474823938545774420047),(509,138555177189608),(519,7140004938917366943236790988505119),(526,2150183031385254387290908018622474),(527,12175328519691929477130),(575,111225898334040836526432333),(577,1090000867968205002),(585,2028478670243140771177216585777168),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(619,1121529913046376658),(627,1121529913046393045),(633,1950089428668399638),(636,1139547610560651483),(641,309521584070567438007627341874),(644,3039591),(645,9298275992726473170974),(655,118211594076231),(666,430841822876631742496797024338),(669,123709353738368),(671,932340790176391311),(699,106114549735447),(717,871548476862227118711013711904),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(734,76171477315286115515269330),(741,133056142303399),(744,1044962122311188519),(749,24181431293125247895814161),(751,7674777875453349863499),(753,931042135440921994812029796393),(754,8966176083946868695214),(755,13282196222757367775272),(756,7302553858654636807934968194465862),(783,708164270802527116120000036890),(791,8966176093842808914094),(796,2515288693821595292415957181939756),(797,13429788193594314162220),(803,8670987641972487217325),(813,1094495119531794579),(829,9187573052624927908041),(830,8043564111198513938506),(852,1139544311555875029),(853,13724936103172250435636),(888,86441553801710807428620317),(895,28992077918),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(910,1661898639633449068),(911,3449143),(912,2941239),(913,3514655),(914,3547451),(915,1139544862318100653),(917,3350799),(918,3547417),(919,1139547611298930862),(920,3514653),(921,3547421),(922,1058462474557808840),(926,11548112178695171801122),(927,19261292638),(928,14499591230488700059682),(929,871582634145186394438084837464),(930,14794739135668052885538),(932,3187043),(933,139104933011640),(935,1067455377946534026),(937,5903674260050381267080),(938,262473513392650549699564290058),(940,4722888963654916227154),(941,11252964273515818975266),(943,16309305557),(944,13651153631026661179442),(945,1085484072456282316),(946,986403780672577675),(947,4722762847470307696671),(948,2434178864865468816033824912195636),(949,3547447),(952,3383611),(953,3416379),(956,1139547611030405333),(958,711649014735487006),(959,12618356624435448569938),(960,2028448957264014187361744988487686),(962,14647165200672710262850),(963,9003105606939157643476),(964,123709018218670),(965,15052993570294320398402),(966,3285347),(968,601709892007925292405209022602),(972,127008023134415),(975,1094498968963268755),(976,3514703),(978,316941969755170267668999782422),(979,1135044011537080521),(981,3318099),(985,1711502557166149740),(986,9334953316890622779419),(987,1089998118048161999),(988,3514715),(989,1121528814205984976),(994,14942313105852063088706),(996,1089990971021189321),(998,316941969976531196553514401814),(999,95663618760731),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,73450324165866339653787791),(1007,936862535503929483),(1009,86441664446133808216096785),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1017,3383659),(1018,3416427),(1019,32342381659918175750930474),(1021,7261635015195971207121345381752936),(1022,72846377854950238275879057),(1024,9335137998014275797193),(1025,76473708761179823231574216),(1027,65894353330339971014951115),(1028,20771520144003963081231980017037320217),(1029,24181431293125797785845777),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,1715904447336759322),(1033,6494024117452704669832),(1039,1121530463137849543),(1041,2842959),(1044,114852675792889122835538027),(1045,136903493353653),(1046,95664021446681),(1048,129758144512205),(1049,62871780481830026556358790),(1051,72544183036800958848548924),(1054,103366736668787293322403865),(1057,837771247731761298),(1058,113810124980367),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,9187573052624995147950),(1063,122408203798455938494070850),(1067,133605831123122),(1089,1477502318572165154248378282964861878432409217711563661403),(1102,616566986052551221984550568104),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927821796849270862),(1127,963850593868234838),(1128,981864992377716826),(1130,8264852994036614611039),(1132,5111781311226231937892173995409608),(1134,837771247530205330),(1184,117661569892447),(1194,123159664902239),(1200,1117010365936238687),(1208,1035951070201561183),(1222,133605361377478),(1223,139103859122375),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1228,3383655),(1229,3383583),(1230,9150666047626010296409),(1231,118211460325511),(1232,6420237140058287759494),(1234,932357836364963985),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1240,136905573933257),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1246,4722803383716452892704),(1247,3481959),(1248,1914086473058533414),(1249,4722911475605470642232),(1250,136905573646489),(1251,1121530463741853896),(1252,1950088878576943126),(1253,116562259992721),(1254,3547423),(1255,28723642462),(1256,1058470171206344843),(1257,932355637073027214),(1258,118210788794503),(1259,86441664500191847218667534),(1260,123159933337695),(1261,8966176068551625236614),(1262,1013423728900579470),(1263,1135043461982617785),(1265,118211527385238),(1266,72846340956976084891861126),(1267,95665900724253),(1268,139104596893867),(1269,105561438552154),(1270,1139543212648366288),(1271,1612413468148555846),(1272,1139547611231568050),(1273,1139543212648317130),(1274,4722789853673566847002),(1275,132506252337312),(1276,1581086),(1277,3121523),(1278,3514721),(1279,3481935),(1280,132506252288160),(1282,119861130018911),(1283,529890930916863476570406436878),(1284,3383643),(1285,2892123),(1286,279802861550175732975517507601),(1287,13208337187768711700559),(1288,105562915291270),(1289,1008886590141939808),(1290,20771479616325677961960456857401491490),(1291,123709756678351),(1292,139103322120399),(1293,139103322103968),(1294,1040449725382910154),(1295,28186771550),(1296,16980385992),(1297,69521130771167260804972683),(1298,37782916841616125547069500),(1299,1085491219147604166),(1300,1135024764445753439),(1301,14430150806),(1302,12765570287404728147999),(1303,3449175),(1304,2810143),(1305,232759326963731751916523438102),(1306,3383639),(1307,232756606401022273084432007182),(1308,2547999),(1309,2810191),(1310,16980336840),(1312,3416445),(1313,14315123807345938333762),(1314,132506252378321),(1315,123155906289751),(1316,15101173920),(1317,1572894),(1318,1139547611231699122),(1319,1094504467595583658),(1320,579425459663930110651060027592),(1321,71032878368518053767520456),(1322,3383631),(1323,810746350761476242),(1324,139104395993297),(1325,3416411),(1326,2842967),(1327,1544786355342163994),(1328,136352327803005),(1329,1139547611097538785),(1330,1139547611097473208),(1331,139104933011688),(1332,136352327802993),(1333,2744607),(1334,9298280542513240113353),(1335,1117015863494451230),(1336,1139543210836205744),(1337,136354475802753),(1338,7932928698149116207240),(1339,117659422408799),(1340,62871780463815627174445190),(1342,113261375897695),(1343,13208413754460270542886),(1344,1117005967889727583),(1345,95667310641286),(1346,8633787858466026315806),(1347,8929278060856559296542),(1348,73148646171804746002489439),(1349,118211795402899),(1350,132505111175335),(1351,9150670557827942449320),(1352,4722789838828884639758),(1353,3481969),(1354,1117010367009792089),(1355,132505111470256),(1356,129206173802669),(1357,1139531116678078663),(1358,1139531116678103247),(1359,3383667),(1360,7084382987553988771984),(1361,5111724356008462031384060413853783),(1362,1094498418201002158),(1363,3039543),(1365,7674750867052342616200),(1367,113812742193233),(1368,38690238458685894813351992),(1369,138551351058529),(1370,2028404384168011861222355525255174),(1372,3416435),(1373,1058466322848465038),(1374,129207784038539),(1375,1139543212648317098),(1376,123159128031327),(1377,1058469071358771295),(1378,1008906382693097526),(1379,968389381894381715),(1380,12507342870528068485154),(1381,123156980547679),(1382,1053965468711075935),(1383,3481963),(1384,11585073225236054728730),(1385,1085497268072218825),(1387,8966180598543021719758),(1388,86444616281004057234194446),(1389,1058466323049865370),(1390,14020102025498623565884),(1391,1035946125889749192),(1392,1116998264529805337),(1393,1573023),(1394,133605361377430),(1395,1040445877025054862),(1396,118211393167510),(1397,14161641672),(1398,8892393620597372199057),(1399,118211393192086),(1400,1094495120404332698),(1401,111225898334040836727767088),(1402,3449191),(1403,1040449725315760270),(1404,114363102093451),(1405,968390482010407111),(1406,15101288648),(1407,864776898751209531),(1408,936862535503962271),(1409,133605831172309),(1410,968388282987135177),(1411,1058466322915647686),(1412,4929207434120662326116637918027847),(1413,118211594117267),(1414,16712106153),(1415,10589007612394208952352),(1416,9150670557827942711496),(1417,968389382498336903),(1418,120410617782426),(1419,986406529518846102),(1420,1135044011537268948),(1421,10551929440923711389721),(1422,12886204470),(1423,2842911),(1424,8634058125577939419334),(1426,576514084926324768),(1427,9298244509318241714380),(1428,4722848419712927940687),(1429,563003285842837578),(1432,1099011915513651410),(1433,232749654376493142173167042574),(1434,1135039612953886928),(1435,1085497268139204777),(1436,13356005721448725102666),(1437,109412682498185),(1438,109413823348873),(1439,1121528813870252208),(1442,28455207006),(1444,24093130846),(1445,104576031423285595509874717),(1446,23287824478),(1447,1121529914053157077),(1448,86441664356061815668711446),(1449,64987548258139110620332170),(1450,5756068777307792465944),(1452,35063091961365645899743306),(1453,900821639964467334),(1456,1139539913509298381),(1459,1292563883072307222),(1461,1067482315981070457),(1463,8486466158589753508040),(1464,111225898279994892219064399),(1465,232759326963731764560974307354),(1466,61057026490673648194666635),(1467,1499310),(1469,7932883661052659376161),(1470,38690238400107759683215386),(1471,38689094625413994817773590),(1472,27918336094),(1473,1121530463809020113),(1474,1135044011537105001),(1475,25569525854),(1476,576529479565672542),(1477,123709018022033),(1478,15200693646216236204092),(1479,127008022642823),(1480,4722789838828884672534),(1482,594280738511653838059383537734),(1483,129758144053323),(1484,8892398109351713554600),(1485,38690090862213657397018712),(1486,1425438),(1488,136904768413865),(1490,1053937981860438159),(1491,8892127876326069903391),(1493,4722789852024635015190),(1494,12507189738243388162054),(1495,14430126215),(1497,113813010128967),(1498,114363102478471),(1499,4722875442960160981071),(1500,941322697374941272),(1501,98967724851368),(1502,15906537672),(1503,136905573720217),(1506,134156727500883),(1508,13208413754460270772294),(1509,5132051339918259620950751416254652),(1510,136905573720243),(1511,136904701657257),(1512,1099011914909294775),(1513,1121523315976364201),(1514,119861130453138),(1516,70126220951341723301773511),(1517,8560329705974331457736),(1518,1040455772629418119),(1519,136905574195431),(1520,8301854583969796792377),(1521,127006881423399),(1522,52594102900876092815622158),(1523,1085494518957662409),(1525,95664021446673),(1527,968369587665166474),(1528,86441553801698162977775641),(1529,62870046267194771252543623),(1530,123706736386207),(1532,86446498006569551689113687),(1536,1139544311555596466),(1537,9298276039463033012434),(1538,123708817023135),(1540,86441664338047417159204889),(1543,2170475350252355934763081817276495),(1544,1121502422503899308),(1545,4564020058271003430390744767676445),(1547,1135039063265132746),(1548,76171182140359338062610634),(1549,76171182131347190535807180),(1551,14430027799),(1554,14228791496),(1555,13318846477486608433158),(1556,76473450479738995181469900),(1557,623997044361407792909817381064),(1558,911162559152462534475478999119),(1559,914326391666892934),(1563,2068998919981883390543564107759622),(1564,14429634643),(1565,16711614581),(1566,1121529911972421813),(1567,12765570287405264789533),(1568,968389378673074311),(1569,123706736386205),(1570,132506252378272),(1571,9335137998015416770772),(1572,9335174032306101125288),(1573,118211594150041),(1575,14429085767),(1578,12765628835850292445263),(1580,9335151512112766492846),(1582,2312442308819152052944432278290450),(1584,16980181149),(1586,138553499271369),(1588,139102516527132),(1593,9298280542513911201993),(1595,1558361483170791515),(1596,127008023060630),(1599,13466573562360965169186),(1600,819750800968704151),(1601,1666456664482406450),(1603,95664021446685),(1605,1878071421747232876),(1608,8707921672962785788105),(1609,1135039063265132619),(1610,1089990971021230278),(1611,14430126103),(1612,113643749955257345633607733),(1616,118211594166431),(1617,1121523315976626377),(1618,8966203116541158547657),(1619,118210789040281),(1620,31243321877580584061201579937868077580969868541986),(1621,132506990485703),(1622,1085495067505336465),(1623,132506990485680),(1624,118210788843673),(1625,1085495067505180817),(1627,136904768422005),(1628,127008023134409),(1630,8966176086145489240238),(1633,916177787583101432530488442964),(1634,5111781311830805532668080961519790),(1635,1085496717980950733),(1636,6775141880085588885621298107613254),(1637,111225898334040836526440525),(1638,1089990971021205705),(1639,9298244509318174605513),(1640,13318999609771288756258),(1641,14429085719),(1642,1666447868389384242),(1643,5132048865549338324706838818947273),(1644,1035946125621264467),(1645,576514084926259232),(1646,1139547611097555113),(1647,3724368744495445259213762556098501381221564482),(1648,8560329705972183711912),(1650,9187523510829667762350),(1657,1121528814004502732),(1658,1121523315976511686),(1659,127008022913159),(1660,106390194929471083759968336),(1661,1135044011537342695),(1663,9298280542511964815540),(1665,1139541013624946888),(1666,136904768495769),(1667,139104932921557),(1672,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c0cc82050105 0xf0444f88e30086 0x312c07d811d17de 0x15121d4c51d0a32) (w 0xea425e84e10bbe 0x123442c878b0e56 0x7423d85930922 0x176429588e911e6)) (q (w 0x14cc47a804f11ee 0x1ee439188f90a72 0x21ac50f8af5139e 0x23ac3628a950a7a) (w 0x263200ec18f0072 0x74477404f9536 0x1b1454a801b009e 0xe447581130292))) (q (q (w 0x1d8a00dc04d11e2 0x1a2416c401d892e 0x13e2f58bdf0f32 0xefc24e85f5164d) (w 0x125c4cf88328227 0x135401e83bf0c3a 0x2c120a4c5e509c2 0x102c0a4818f893a)) (q (w 0x165c3e38a090a8a 0x1384174885917d6 0x179447784bd09aa 0x1472174c8f107aa) (w 0x14fc5bd83a989c2 0xea454143d58112 0xf5423a842516f6 0x139c42c81130837)))) (q (q (q (w 0x165423d899f17d6 0x16b459289b30f8e 0x134478804f05d2 0xba601c88eb0036) (w 0x294a24cc5eb1099 0x1ac419345438772 0x2272193c6d90dc2 0xc9c2fa85f7007a)) (q (w 0x1dfa24cc4990a86 0x1543e384bd146a 0x126423d849d0b2a 0x177e476803911d6) (w 0x2c9c358822f1731 0x2f7c370866f0cea 0x11243a1462b8bd6 0x1a3a31bc3b916de))) (q (q (w 0x2dbc511843909b2 0x198e08983bb0d5e 0x16b44d987c70c6e 0xe447585df0c56) (w 0x13447882e91772 0x10c40a442e98036 0x267c1938a830bea 0x135400e85e509c2)) (q (w 0x137433e45df8bca 0x16fc28e8605097a 0x11c423a83c1034a 0x3242768c5c8c0b) (w 0x10944778a830a8a 0x175c302840b0842 0xfdc18686230cde 0x19e447488f30b32))))) (q (q (q (q (w 0x20d43e3899f0a02 0x273c3dc87231366 0x13c47a8a1f15ea 0x23ac47e85df11ee) (w 0x2162302c43b0072 0x267c3028beb0836 0x44a20dc03911d6 0x23fc20d84e789ce)) (q (w 0x23f402785df0b5a 0x139a20dc03911d6 0x177c2d6841b092e 0x23f401c88eb009e) (w 0xe424c88ea809f 0x55c10287188837 0x170c5bb8b9d11c6 0x19bc26385050bae))) (q (q (w 0x102c22485450a92 0xb6c5b7878b11de 0x23a447983b90876 0x23b42928529117e) (w 0x1ee457a866311ea 0x18ac2d689cf143e 0x23ac47e804f0836 0x1abc4e2441b8072)) (q (w 0x106c24b849d077e 0x13c476852d10d6 0x23ac02688f105d2 0x13e00d88fd0072) (w 0x150c16d85ad0f0d 0xb6e1dc83bd18b2 0x1d7a174c22f0ce9 0x1ab4397441b8b5a)))) (q (q (q (w 0x19cc13986fa8933 0x23f424c804e89cf 0x1752027c01b009a 0x15224cca83004e) (w 0x212a2efc3bf09aa 0x135400e46058222 0x177a067c799019e 0x11c20a4c1490846)) (q (w 0xf5c4cf8477185e 0x17942708149093a 0x10c21d87808293 0x2a0c1df8019020e) (w 0x3b426a82ff0602 0x1a4434788e30576 0x1ba434b86cb16ee 0x23cc5888623173a))) (q (q (w 0x1c7c36288bf11d2 0x267c5c08a41143e 0x166429c853308f6 0x26cc3e385ad0b2e) (w 0xe447580cf0292 0x18ae22488d88bcb 0x12941ea8b1108ea 0x1b142f28beb10b2)) (q (w 0xe44758149019e 0x263459040cf91fe 0x33c1dc849d07ae 0x33e01c88eb0292) (w 0x1e4426d849908ed 0x16ac11d89d1077e 0xf40a4cb1100aa 0x32f429a88ee87ab)))))) (q (q (q (q (q (w 0x15425e83d5092e 0x2a54476803911d6 0x97459040558d8a 0x6bc33988850892) (w 0x23c473889f0562 0x2e721eac47708e2 0x1f1c51a85130222 0x29043d944998782)) (q (w 0x171c31187b10d1e 0x15dc656840f0a26 0x126447383c113f2 0x238c5f5885911fe) (w 0xd8c1d3449996ee 0x188c36a86ef0632 0x32b4158840f0bae 0x1f2c41288e713f2))) (q (q (w 0x1ec45178a351482 0xf0424c84bd0a1e 0x6a45f5885907aa 0x23b401c88eb164a) (w 0x23fc02a86c5152a 0x2dbc3158b1087ab 0x1b1401c88eb07aa 0x1b1454a8bb900aa)) (q (w 0xf5654a8b2480ab 0x1266067840f8d8a 0x5642a48b1f0335 0x23bc1c1857711ca) (w 0x102c21688e7113e 0x11dc2388079011e 0x1d4a29acbeb10b2 0xabc5dd889f01e2)))) (q (q (q (w 0x32ac4f28641174e 0xf4c002853507fe 0x21240d4849d0776 0x2164416886b006e) (w 0x1f6459040f197d6 0x16b41ff8c0308ee 0xdc42480f1164e 0x2fac416885910d6)) (q (w 0x126424e83bb0772 0x23c406788ed00aa 0xe4475801b009a 0x187a02ac04f0d8a) (w 0x138447788450f6a 0x27340d2852309ba 0x17410385970fa6 0xe4475847708e2))) (q (q (w 0x16b435483be819f 0x2c4401e80f18c92 0xe447580cf07c6 0x1e642d640cf8d8a) (w 0xefc2ef84d50d52 0xe447580cf092e 0x52631e8148819f 0x33e36280cf07a9)) (q (w 0x11dc29f84e1158d 0xf8c0788b1087a7 0x3c6252814907a6 0x19cc58886b50ff9) (w 0x129432482db0cde 0xefc6438c688293 0x21ac42c80f10292 0x1b14067882d17d6))))) (q (q (q (q (w 0x1482067c03911d6 0x165c3e989cd034a 0x11dc238805d040e 0x23ac067849d07ae) (w 0x32ba078c40f0072 0x2c8415881498c7a 0xee423b83f311ce 0xffc65941a5893a)) (q (w 0x3c45f58859034a 0x13c02a80cf093a 0x23c401c88eb0036 0x175c593401b809a) (w 0xf0421085bf009b 0x11e2027c47708ea 0x904307405587ce 0x3c619f8816819f))) (q (q (w 0x6962f983390dc1 0x227a103c3d919e9 0x51c30f819702da 0xcac1cb416d80f2) (w 0xf4e22683be85b7 0x143a1eac4c50a21 0x5ec2cf43f3898a 0x103e01c88eb0a76)) (q (w 0x12661eb84e10a31 0x1452207c40f0035 0x29e2291c54514ba 0x103a29ac3d7133e) (w 0x23f22bbc01b1886 0x23dc41487fb170a 0x2e0457a8a410c2e 0x114447f88f9143e)))) (q (q (q (w 0x111c50e86790b5e 0x14ec0bd85770af2 0x177e01c88eb0036 0x5ec50e86790905) (w 0xe4475801b0a76 0x23dc5a487fa8907 0x177c33785d70906 0x15dc2bc844708a2)) (q (w 0xe4475853b02f6 0x304c47344838036 0x103c24188ed098a 0x15dc442801b11de) (w 0x120e55188fc881f 0x11c42efc54d0a31 0x14ec0bd85e587ae 0x15541d2803911d6))) (q (q (w 0x279c41b461f8036 0x22142d7839d0c57 0xe447586790aee 0x120a31bc8ff081e) (w 0x187c476863714da 0x5ec2aa83a50cf2 0x103c01c88eb0a76 0x6745f244838036)) (q (w 0x11c458b807901f6 0x14ec0bd83d708ee 0xe940d4803911d6 0x24a0cec01b0aaa) (w 0x2fd44d046378cf2 0x16bc33a86210172 0x11c423a83d907fe 0x14ec0bd842d176a))))))) (q (q (q (q (q (q (w 0x141436746638cf2 0xd044d385bf0d02 0x175c2d18a1f15ea 0x23dc6678b3511ea) (w 0x18dc47e86990cc6 0xe94241819d11da 0x5ec207859f0aaa 0xe4475801b0a76)) (q (w 0x14ec2bc419d91fe 0x23ec17b83b90aee 0x187c1d2c01b033a 0x1a240b68550881f) (w 0xffc37f86d9139a 0x10b460d847108ea 0x5ec2cf81a90772 0x6c17b83a50a76))) (q (q (w 0x67447d803911d6 0x15dc44288ff0c56 0x16845848b9482db 0xbdc1dc8cc51836) (w 0x14ec0ce88fb074a 0x23b400d803911d6 0x120e0b688fd081e 0x40c58d817d0265)) (q (w 0x21ac44f8be10a62 0x23940ec81c70716 0xda44e6872d11ce 0x23f424188370dfe) (w 0x15dc44288ff02da 0x14ec0bd859f0352 0x23ac00d840f11da 0xc9c08941338072)))) (q (q (q (w 0x281a0b6c3b90bea 0x21ac44f85310206 0x23b40d481d9038e 0x11d41e0807911ce) (w 0x5f629d817b08e2 0x153466785ad1805 0x5b447e817d085a 0xe9417b840f0266)) (q (w 0x5ec2cf819d11f6 0x6c01c88eb0a76 0x13741eb85188267 0x67637986d882fb) (w 0xe962fa83278cde 0x68456c440f9442 0x1524205847500f2 0x22142cf81a90f9e))) (q (q (w 0x23ac29d817b0ada 0x1ee4099801b0072 0x23bc37f89cf139a 0x6e00d81330aae) (w 0x1b8a01cc6bb0db9 0xab46088bbb0d76 0x4ce33786750c96 0x19cc37d82a71891)) (q (w 0x304436e448381aa 0x17dc24186f30c96 0x23f447381338266 0x23fc38588f90e12) (w 0xd7437d44838e0a 0x17dc06a85778896 0x1bea30fc4030cce 0xa9c06a8bbb0d76))))) (q (q (q (q (w 0x1b8206ac671166e 0x187c06a864b1822 0x1c2447e88e70906 0x1c1447f870b11f2) (w 0x1314609462b91e2 0x131456f88ec8cc7 0x1f8c39b8a5b0a8e 0x221442c84f7029a)) (q (w 0x74c0ed83bf113e 0x167c22881a9038e 0x33447d87890ce6 0x23e447585eb0bea) (w 0x239c38088fd0e06 0x1af42bc40cd8036 0x167c371845103a6 0xa9c1568c111776))) (q (q (w 0x23bc066866f0cea 0x23f438188f90c56 0x6c47f88e70e02 0x16bc27b8882819b) (w 0x23bc33385eb11ea 0x23ec38088fd148a 0x33425684a7154a 0x23fc38188f90c56)) (q (w 0x13f436c467d8036 0x19f400d870111fa 0x1c0c47c80cd148a 0x33600d862b11fe) (w 0x221442c814d1419 0x74c0ed886b113e 0x19f647381d9038e 0xf241b8862f11d9)))) (q (q (q (w 0x151c2f884bd11ea 0x23ac47785651442 0xe7c37043718c56 0x1cdc52d83710c5f) (w 0x122c47b87e31016 0x221442c8413029a 0x74c0ed867d113e 0x23bc2cf81a9038e)) (q (w 0x23f4066862b11d6 0xdc600d88e70e0e 0x23ec15f81011665 0xc6443586ad11c6) (w 0xe1403e81ad11ca 0xe0c3708d050db2 0x15b4442867d93f2 0x288420184af10b2))) (q (q (w 0x1c1c47e88e706e2 0x6c31588eb11f2 0x103c3154371819a 0x9b41d18398881f) (w 0x187466b86730bf2 0x102c47b8b6b188e 0x1cdc52d85491696 0x221442c814d0fc6)) (q (w 0x15945108569113e 0x6a40e381d303b6 0x103c47e88e70b3e 0x6c31588eb11de) (w 0xdc452c8371019a 0x33600d862b019a 0x16fa1b8c72506a1 0x192c60843998e42)))))) (q (q (q (q (q (w 0x1ae430f80d50dc6 0x4cc24b849d077e 0x239c47e88f911fe 0x6c384870b0e0a) (w 0x198c44240d5819a 0x2024471413383a6 0x23bc1c1838511ca 0x227c0ec886b0352)) (q (w 0x167c0e98885038e 0x33438188f90942 0x23c400d88ff11ce 0xeec0b643a381aa) (w 0x12841d188fb05ee 0x1c0c38088f911fa 0x23c4066801b11fe 0x4cc47642f781aa))) (q (q (w 0x23bc47d87c90267 0xbdc51080cd1436 0x1b721d1c0d511e2 0x286c1d186ad073e) (w 0xbdc06a88f1019a 0x42c28943a391ce 0x1ce452d8a2f0a92 0x14c45fc81030e6e)) (q (w 0x227c0a6853511da 0x7640e381db10d6 0x22141d188fd11ce 0x286c4778a210ada) (w 0x35447880cd05ee 0x4cc3db87788217 0x126c24a8aa511f6 0x23bc0bd870711fa)))) (q (q (q (w 0x42c25088f911ce 0x33417b8a1b0036 0x18ba066c0d511e2 0x23e447e88e70bea) (w 0x23fc1df87030e02 0x167c2ab85530aaa 0x33400d848311e2 0x42e2a98a4481ab)) (q (w 0x1c1438188f111f2 0x354066801b11fe 0x187c33e88ea8267 0x12c442c8563110a) (w 0x33409988e7147a 0x6c38588f901aa 0x155c09940d591e2 0x23fa06ac0d5019a))) (q (q (w 0x1c2438088f10aae 0x6c06a813391fa 0x127451e40d5819a 0x1c1424188f911fe) (w 0x5b463942f78e16 0x23fc1df870311f2 0x23c42ab85530aaa 0xbdc4788a1705ee)) (q (w 0x6c06680d50266 0x33613a86fa8037 0x35635286a31429 0x26d2099c14f0a8d) (w 0x39c0f5416d8b56 0x16ac31042f78056 0x103e1b486ee8747 0x1c62241c3e50a41))))) (q (q (q (q (w 0xefa29ac15102aa 0x18ea30fc56b0ace 0x12ac538462b8882 0x19f621189a48cc7) (w 0x2cec59e82390dc1 0x1a9e07486928d4b 0x297a363c09708f1 0x172a1f9c3f3098a)) (q (w 0x82c2e745cb8cf2 0x1c8622284388dab 0x188430c8449086d 0x8e420380408e57) (w 0x8b410c4041818e 0xd7c2d58c188e5b 0xb2435886908e5f 0x1d1e13986728e87))) (q (q (w 0x1d4e0a68589032d 0x2c2a3aec3d9077d 0x1d8e4aa89d909be 0x1874376823d1021) (w 0xae23bfc5ad0d2e 0xe34565478393f2 0x1e3e04e8aca8f13 0x2c1c30b89e307a5)) (q (w 0x1e460dd888087a7 0x25541f2878f08f1 0x38c46a478f9582 0x1ebe10085d48f27) (w 0x2554090812711a9 0x1ed628c89548f67 0x2c623dbc2bf0d05 0x142434047c19856)))) (q (q (q (w 0x1f3e04b8aca8a13 0x23541df844d13a1 0x185c4aa83e507ae 0x23523eccac31582) (w 0xf4c23c802500b6 0x134c2d786210fb2 0x2b0c54e84df09ba 0x16e4ec8ac112aa)) (q (w 0x1e3c1e9c7cf11a9 0x2a9c181478f88f2 0x1e644aa47cf8d02 0xda43bf47d99582) (w 0x3a448e86950d26 0x2be444988d502e2 0x51c4bd844b04ba 0x108458a8451147a))) (q (q (w 0x1f643c185830dfa 0x2b043da83d707ca 0x2df23bfc9d912aa 0x5cc30e891d0c46) (w 0x38c15d88d500be 0x147434981471126 0x13f4578897b0aba 0x1f6437e8ac300b6)) (q (w 0x1dfc1df89d907ca 0x255456087b507ae 0xefc20d87830b06 0x1ed41eb87d90efe) (w 0x25d202dc9551582 0x1dd431289bf009e 0xafc1b4834f144a 0x2764560891d0296)))))))) (q (q (q (q (q (q (q (w 0x25c45448acd12ee 0x2b143c1858312f6 0x102c23784690f12 0x224c07187b30aa2) (w 0xf5c51e855d0a3a 0x1f6402d87830b06 0x2b043da83e511aa 0x2a3a027c95513b2)) (q (w 0x224a237c1f90536 0x1dd62ae86ed06d2 0xf5c51e897b0dfa 0x160c4ec89551582) (w 0x16fc3f08a410f06 0xf0402d8a890bae 0x30ec3ec89710f6a 0xe4410c477f8dc2))) (q (q (w 0x1e2611e8acb051a 0x1ece0a5855d1125 0x1c9430586e706a1 0x1fbe3f087f50fd2) (w 0x25c23a866d0f11 0x16fc4e387ef1596 0x10bc4b885d7046e 0x1e2634b8ac113b2)) (q (w 0xf5c51e805b07f5 0x27644aa8ac10f6a 0x1f8452087748fdf 0x1fbc2eb87890b7e) (w 0xf0437e877f0f66 0x16c5448acd07ca 0x28f44bd87d912e2 0x2b043da83d7009e)))) (q (q (q (w 0x25543c1858313b2 0xaf42f08ac88eff 0xd3c2df8cc3047e 0x1c944cc8a9f06a2) (w 0x224c420883506d2 0x291c37e855d0eea 0x234c4b789d90a82 0x1a6427587830b06)) (q (w 0x24743d9877f12f2 0x10bc51e897b0eca 0x27645668a89009e 0xf5c1e087d912e2) (w 0x25dc4aa8ac10f6a 0x13e3c1858300b6 0x154428e805f0f25 0x27640278ac30c42))) (q (q (w 0x2b044aa87b507ca 0x13e3ec805b0b5e 0x112c57c876311a9 0xefc210855107ca) (w 0x2b043da83d7009e 0x11d2027c95513b2 0x2b0426f8bb507a6 0x25544ec804f0a9a)) (q (w 0xefc1eb878e80b7 0x134c2a6805b0896 0x2b044ec804f09be 0x111425b404f92aa) (w 0xf4e07281ee80b7 0x12de2a884f71849 0x1a3c2f0c2eb05a5 0x1c8423b47638d2a))))) (q (q (q (q (w 0x1d9626e86948e43 0x137434782eb0d29 0x1dd416986948eeb 0x8b410a477589ba) (w 0x4fa3bfc5cd0baa 0xf743bf478381de 0x18843a786168f13 0x1e3e15f88c68e9f)) (q (w 0xae23c9c3e30ba9 0x100409e47b38712 0x13e3d9804e8f6b 0x11e423a83fd096d) (w 0x1fbe1ee83be8fb3 0x15d23f8c4bd0d0d 0x1a023fcc6fb08a2 0xafc34247fb8b46))) (q (q (w 0x202622584ba8ffb 0xbfa405cab90d09 0xf8c29042ff857e 0x20861ff85209023) (w 0x20b601380290ba9 0x173a281c2bf0a05 0x159c0bd48338bd6 0xf6451048378b3e)) (q (w 0x20fe1ff83ee9073 0x1bea422c5f50cdd 0xb9452b864506de 0x3b436e8b0d1086) (w 0x211e35686910d1e 0x213630c84490c41 0x144242cca7d0035 0x6d442e48838222)))) (q (q (q (w 0x2232442c92f114a 0x227648b88a90296 0xf245fc6410c31 0x210c1248619071a) (w 0x2c3436e82e514ae 0xf6348868f01da 0x234e0d480c71109 0x216246ac1111665)) (q (w 0x1e1c60d838f071a 0x1a4434780ed1086 0x167c027801a91b3 0xe0c410833b026a) (w 0xeec46c8403071a 0x22fc423884d007a 0xb9452b88430492 0x3b436c8b0d0dba))) (q (q (w 0x197a01ec6910d1e 0x1c2c5b848d98e06 0x1c005877c91cb 0x1d241d748e7801a) (w 0x2c0068a1091d3 0x113432948f1800e 0x4f2329c6710cea 0xc2419e48f3807e)) (q (w 0xfaa19ec22b05ca 0x16ac2ea48f58382 0x24cc1e4892a91ef 0x23f62d585ce91f3) (w 0x1afa47fc3c10ba9 0xcc09e46bf89fa 0x2556325846e8067 0x25be12386450c31)))))) (q (q (q (q (q (w 0x19c24b8ca450ce9 0x104c23049778c7a 0x2686586833a932f 0x1bea4d1ca490af1) (w 0x113c03a49a58d5a 0xeb24ddc0bd018a 0x19424e2c415081a 0x934395465188a2)) (q (w 0x1cae34b8bc4849b 0x27461dc83bb0af1 0x4a2328c6510df5 0x1df24ecc51d175e) (w 0xefa4f0c08b010e 0x239a254c4a9095e 0x190430e49e784e2 0x281e12388be9407))) (q (q (w 0x1df2504c22f0ce1 0x1662046c089011a 0x17643304a0d890e 0x1a2e34585ae947f) (w 0x333a523c0370279 0x227a529c3bb148a 0x29663258caf0536 0x1d1a52fc5eb0ce1)) (q (w 0xde445247478c96 0x29663258a590aee 0xdb635d836d0df5 0x29b636e832f1149) (w 0x29b2538c3410d0d 0x1bcc5044a6d8d76 0x28262fb8b0d0dc2 0x239a53dc5f705d1)))) (q (q (q (w 0x1bea504ca6d1412 0x104c2a44a6d8c7a 0x2a2625883be9507 0xfb2284c5090b7d) (w 0x2a562748c95000a 0x2ee38186250175 0x184401e8bcd0d21 0x16ac5e8803c8c23)) (q (w 0xb4c004874e9537 0x239c551c20d0416 0x1a3c34a86b113b6 0x82c44f4aa58b56) (w 0x2f3c4734aa791ce 0x2ab62f985ce9553 0x2ade211845106bd 0x1884560c24f113d))) (q (q (w 0x17bc55185ce9587 0x1cbc13889db11ce 0x2a8e2d5835f0c42 0x2adc562c75f077d) (w 0xfaa55bc5ab07b2 0x82c0e08ac78a3a 0x2adc2d588e704a6 0xffc5634ac980c6)) (q (w 0x2b240fc824719c2 0x3b416582cf01ca 0x2b1e55b85ab000a 0x2b260fc839104a5) (w 0x2b2e55b861315ad 0x2b364738247113d 0x1a3c35b82d31592 0x2b2c21383bf09b2))))) (q (q (q (q (w 0x16ac563877d07c2 0x1392563c35900c6 0x1df2564c3eb000a 0x2b22565c3e909c2) (w 0x1df256ac3bf084e 0xee41f0813b09c6 0x1a5442b8acb15aa 0x16ac3098063158e)) (q (w 0x10cc3be4ac7956e 0x201e4038ad989c6 0x300c1758645154d 0x704403868f0d2a) (w 0x2adc1dd83dd07c2 0x16ac563884d0c32 0x16ac4268ac4954f 0x2a8a553cac7154e))) (q (q (w 0x1354354868f0d6e 0x2a8e2d583bd10ae 0x2b0e2d58aa71585 0x2b2c5518d031805) (w 0x2a9c1af85ab07d2 0x2b243218c029547 0x1d7a562c5ab077e 0x2b0c5518ac50b56)) (q (w 0x2b16553835f156e 0x1a3c35b86b3041d 0x1e12107c3bd09b2 0x143c3ca85270a5e) (w 0x201452a8a351992 0x30442a848b0cbe 0x300c3838233097a 0x113432188b70c02)))) (q (q (q (w 0xefc21d8cc708aa 0x175c4168023041e 0x22ac4a08bdb07d6 0xf0430188b1114e) (w 0x188c45d8ab71152 0x2a9c310835f04e2 0x83e56285410b56 0x83c578805f1545)) (q (w 0x16ac5538621158a 0x1a3c3798c02841f 0x14c413143eb89c6 0x3840a088690877) (w 0xb4434a84bd05ee 0x83410588a10e9e 0x22dc47387070456 0xd7c138863d0d6a))) (q (q (w 0x8ae34b85ab0c42 0x2284108838b0e9d 0x504434853104c6 0x1c0425e82f701c2) (w 0x8ac45e8c0313be 0x1df41f587870d2e 0x70445589411586 0xeec1ee83e10802)) (q (w 0x22ec553835f041e 0x2aa2107cab70b56 0x201c1af862104e2 0x2adc2d583b907c2) (w 0x8ae10786b10d5e 0x21341af85f313cd 0x8ac1df8ad517b6 0x1abc55b85ab1596))))))) (q (q (q (q (q (q (w 0x2a92115c20f0d62 0x239c2f985cf005e 0x83c2d5835f04e2 0xbc167877c84c7) (w 0x98a1f5c5cf19c2 0x1abc1df884d088e 0x98e2d5820f0d62 0x26cc31188350dd1)) (q (w 0x91c45b86190e06 0x16ac0fc83eb140e 0x17c41ee89411552 0x1ac4115869504c6) (w 0x83c55b85ab0d2e 0xb1c01e422b917a 0xfae2d582638d22 0x1a440768bcd05a5))) (q (q (w 0xf22f9c5ab0d1e 0x1a441f585f3059a 0x8ae10785ab0456 0x239c32289e9149d) (w 0x211c34882c717a6 0x18821f5c5ab0d5a 0x8ac12586190c22 0x17ce2d5820f07d6)) (q (w 0xefc0e08211113d 0x92c42685f30d5e 0x8ac1638bd311ce 0x17ce2d5820f07d6) (w 0x17c4308c38d19c9 0xb4c4ed884d077e 0xc2d586af0d62 0x83c1f5822b0012)))) (q (q (q (w 0x16ac2f9803d0be6 0xf7440345f3841e 0x2adc310884d077e 0x83c1f5822b0006) (w 0x16ac2f988570d2a 0x83c1f5822b1582 0x18fc2f683be841f 0x18041dc872e8457)) (q (w 0x1ac42f9c6b50456 0x239c163869110ae 0x93c125835f0efe 0x1754116800300c6) (w 0x92e10789ab0b56 0x94c07682130ef9 0x1ac43a1868f0d22 0x1df41098252858f))) (q (q (w 0x1a3c34880ed0592 0xb2435b85f28593 0x9c430988e7058e 0x26ac2d585d5045a) (w 0x94a2f9c24b041e 0x22923a1c2110716 0x14ac09f88af03b2 0x15143de89a70d9e)) (q (w 0x22ac502843b10d2 0x1df456c84e1115a 0x1d0c450889f0426 0x22f425e82f70e02) (w 0xbc417a86b51806 0xb2445d86970d6e 0x16ac2ea81fd058e 0x92c10789ab0bae))))) (q (q (q (q (w 0x92e2f9835f0816 0x2b32163ca590ce5 0x16ac2ea822d0496 0x2152125c20f1356) (w 0x197c147848b0182 0x161c4d988050cc2 0x10c402b88ad1152 0x84c3be8ad9157a)) (q (w 0x101c35a868f113e 0x180447387070806 0x18f432288bb116e 0x175411685d707d6) (w 0x188c310820f1356 0xb262d5824b0c32 0x7f4108838d05a5 0x1b0c3488211913e))) (q (q (w 0x175411686010776 0x19540fe820f1356 0x92c30c82c9109a 0x84442b43eb8b56) (w 0x19541f585f1077e 0x186410785d51356 0xb242d5824b109a 0x8443af822a8423)) (q (w 0x92c30c820f1356 0xb2c42b42118b56 0x8b445f822b11ce 0x186410789ab0baa) (w 0xb2610885ab0496 0xfae1dd86af02d9 0x300c21dc5f1077d 0x1a3c473864507d6)))) (q (q (q (w 0x175411680ed0596 0x213430c820f1356 0xb2410885ab0496 0x239c32286c28423) (w 0x7f435a865487d7 0x215c1df85f107d6 0x213416482110d22 0x1754116824b0c32)) (q (w 0x83e2d5820f1356 0x11d2108c3150a41 0x24423a424b885a 0x2acc49742c98946) (w 0x168c4e08b44862b 0x148e262852287d7 0x17ce491853110dd 0x18023a1c4c50265))) (q (q (w 0x14c443c47858806 0x14b44bc47958a56 0xb52296c79510fe 0xb56175868d01da) (w 0x12e61dd83bd0971 0x1a3628c83ff15bd 0x1a3c07283130bc1 0xc4e42b84d50a3a)) (q (w 0x30222f0c5f70ca5 0xffc37047958356 0x12a415a48078a32 0x3d40a242b5948a) (w 0x21fe1c388e2905b 0x512471c3311059 0x14fa473c5ff080e 0x23c046453f8122)))))) (q (q (q (q (q (w 0x248e2c48a2c811b 0x295a4e0c70315e5 0x127442249db801a 0xec638083b093bf) (w 0x220a4f3c70315b9 0x16141ea48838b1a 0x280e1238a0287ab 0x30fa502c5871695)) (q (w 0x163c3f14a2d8b12 0x295e2bf8cf88fc7 0x85a4ebc58913ad 0x6ac5f842178b0e) (w 0xb062c682c094b3 0x1da2506c70b1419 0x1c2c61647698b72 0xeae1d5841c9547))) (q (q (w 0x234a1fac58707e9 0x7e42f0441d831a 0x234e3838b9a8bc3 0x178a552c70b176d) (w 0x16dc50a45e38e0e 0x3562db80d4942b 0x29a553c58b181d 0x295a052c0a50006)) (q (w 0x1c0c23f40a78e0a 0x15fe2bf883c88ff 0x20a241ec5811419 0x160455248298e0e) (w 0x295e2c38b28941b 0xfca552c3b919ad 0x161429143f38b0a 0x1c4c39480828a47)))) (q (q (q (w 0x215c36186909553 0x2ade0128c409567 0x5d6001800502e9 0x2f62560c2a312e1) (w 0x1f62561c9ab0b56 0x17243964ac5885a 0x1f741d7402f805e 0x2b1e1f685208e5b)) (q (w 0x1802564c0630e1d 0xc82300c5cf0382 0x94a190c7410eda 0x1d0630c861700c6) (w 0x1df22f3ccd10bcd 0x19823b6c09d012e 0x213432a471d8e3a 0x1d0c4f54acb8c32))) (q (q (w 0x23d647a85d48e87 0x2b3600184310e1d 0x258a56ac4130a95 0x183a4afc95f0d32) (w 0x192c1634ad98826 0x2b760718176858f 0x30222ac45500e9 0x13143404af38122)) (q (w 0x2c2635f8726960b 0x7c2038c07104f5 0x2c2e003800b001a 0x1f0258ac00d03d5) (w 0x100c1d947c189fa 0x176436843b38bfa 0x15604e8054962f 0x1a3a14ac75b0529))))) (q (q (q (q (w 0x1afc37d475b89ba 0x2c8e35c86dc8d7f 0x1a12594c4030dc1 0x131455340f181e2) (w 0x1c045c383b08d0b 0x151c39586ec965b 0x273c4d987b9106a 0x2cbe1e48ca88e57)) (q (w 0x22d2599c42d16dd 0xc0259bc8b9041e 0xe544354b3b857e 0x71c438486b90d2) (w 0x1634434804f0b3e 0x154c1df85e510ea 0x21aa0e3c04f0aaa 0x71c43bc8770b12))) (q (q (w 0x71c50b8876838f 0x163c43541c7809e 0x1f5a0e3c1c710e6 0x21ae006800b000e) (w 0x1cfe03e873f13ad 0x21de006800703d9 0x3400580071199 0x1b6c37a8670919b)) (q (w 0x2d062fb86e08deb 0xefc32485770ce5 0x1b842fa86dd0d72 0x1bec33486da9687) (w 0x2d260a58890968f 0x1a125a5c19713ae 0x2d1c5a146858b46 0x2d5e2f58ce0968f)))) (q (q (q (w 0x2d041c38c49168d 0x2eea5a1cb43054e 0xdd41bc8b47870e 0x104c4b24b5d9686) (w 0x5645a44945928a 0xab42fb86f49693 0x1bea156cb4316ba 0x104c2d346f58dae)) (q (w 0xcbc3258b469687 0x2d1a5aec2ad066a 0xcbe1568335065e 0xab433886d70e4d) (w 0x2d741978379054e 0x1c612d8070855b 0x96e088810110e9 0x284a197c70919b5))) (q (q (w 0xcd6005800d000e 0x2d1e0a781591101 0x241a5aec14d1111 0x96e12d886d0206) (w 0x21b60d881b310c1 0x26325afc4a50ce9 0x163c51b4b6387fa 0x2d963818b44946f)) (q (w 0x7ca5b4c14b0f29 0x2dae2dc821f05c2 0x2db608b811b03d9 0xc19883250251) (w 0x1aec5394b718012 0x13143fe4b77862a 0xf2420989808ffb 0xb4a4c0c46508c6))))))))) (q (q (q (q (q (q (q (q (w 0xb343494b798012 0x2dee1e48464859b 0x332a5bec1c30b3d 0x10cc3104b85891a) (w 0x166e29c859a970f 0x1c6a5c9c21317b9 0x11da5cac31d0636 0x2b3c3054b9980f2)) (q (w 0x2e7621782f69737 0x2e7e044842f08e9 0x1b6a5d1c1550e19 0x82c55646db8bd6) (w 0xcc436e420b8b56 0x18945cd8b64955b 0xdc61b886fe974f 0x2ea631f84230c39))) (q (q (w 0x2ec631f84270c39 0x167a5dbc5eb0dc1 0x159c2544bb98946 0x1a5c5ef4bbb8b3e) (w 0x2f0e0d4859e9783 0x13925bec4a116f9 0x15225e2c69510ae 0x29125e3c6ef0c0e)) (q (w 0x4343864bcd969e 0x2f4e11e828c97a3 0x32c00983f70f01 0x1bb4221804509ea) (w 0x65c0ca85970b32 0x27f441a818102fe 0x1ddc3b887310e46 0x160c1b4814b069e)))) (q (q (q (w 0x5643e640458e0a 0x25da065c7050b06 0x32bc63041818bde 0x2c7c50244438c96) (w 0x1cc66578a3c89eb 0x2c323b8c3471755 0x13bc35547cd8d5a 0x2d0619c8b408d57)) (q (w 0x25c25ebc69719a9 0x202423a4bd98bea 0x1c1c58b4809932a 0x2f761c3892a962f) (w 0x2e8a5f0c5f10dc1 0x41c5e84ba382a2 0x2f960ed8bb897a3 0x23b25f4c5390b29))) (q (q (w 0x19241df48ed97ba 0x1a0c355868697bb 0x2fae2d588468d57 0x19ca076c0ed05a5) (w 0x96c4554bed8c7a 0x2af402f87d89157 0x9d430e4bef8c42 0x19346794bf184da)) (q (w 0x2a22326c6730cea 0x193632684ab8956 0x1bea544c06d0185 0x1a1a5fac2f105da) (w 0x12c45694bf78b46 0x18ee63f863a97f3 0x2fee2f684b10ce9 0x31825fec40b08e5))))) (q (q (q (q (w 0xcac5f04bff97f2 0x1e7e167879e980f 0x1692604c4050279 0x1b825b3c11116ce) (w 0x30361df8c0b8bf6 0x9de13b827314bd 0x12942fb82af0ce9 0x2b865708870981f)) (q (w 0x140412d810510d1 0x21de00588769823 0x1e1a556c6bb1559 0x2c3c3784c138d5a) (w 0x1ee42838546961f 0x305659289cf1722 0x305227ac4f50ea5 0xaec1a94c1582b2))) (q (q (w 0x250c0a7888c9833 0x254c0888908911b 0x30761988b0a92a7 0x1522544c2a91511) (w 0x2e0466d8a5b087a 0xc00281769843 0xbae17589da82ef 0x2402544c4a51511)) (q (w 0x17bc33a4c2382b2 0x19141bf89a49857 0xabc2fc8b5e985b 0x30c603380be985f) (w 0x2fa2619c2bf06a5 0x69c2a344818902 0x1ac436e4be98a92 0x13fc09e4c358662)))) (q (q (q (w 0x31061e485c4987f 0x310e15f84c50d0d 0x1f5a13dc06d04f5 0x1de46064c4982c6) (w 0x1cf639e8322981b 0x222a626c33911e1 0x10040a14c51835e 0x314e13688768803)) (q (w 0xde458442338466 0x276c0068bc498af 0x6bc0da885298b3 0x31764ed8bc498b7) (w 0x1e4662d879110a9 0x224a62dc1af16a1 0x52c4294c5f835a 0x6bc587485b90b6))) (q (q (w 0x318e0d98870961f 0x3172633c37d11e1 0x219a62ec00d1616 0x2202433c1b3035e) (w 0x6e643388690372 0x219e439853d129d 0x166443384871339 0x21a2433c5910b2e)) (q (w 0x21424a7c1b5037a 0x21464a788550366 0x73e0e782a5074d 0x29324a7c42d0e9d) (w 0x7f462b499d93b6 0x1d0631e874098af 0x31a61ea8a311095 0x3020e7c377039d)))))) (q (q (q (q (q (w 0x2e7450e406980d2 0x26d43c287990fd6 0x180630083e305b2 0x2c52128c2510c41) (w 0x194250ec00b000e 0x17644e140cd819a 0x2d444258890962b 0x2e763128b8896a3)) (q (w 0x1152635c427182d 0x27c3b6427984f2 0x1db60f18b6a88ab 0x2dea5b5c2f91821) (w 0x161c4cb4b7b8b16 0x30462be8132932f 0x315a2c1c58318b5 0x1c0c5c24c57855a))) (q (q (w 0x166e2c0859a970b 0x1202383c707147d 0x16d42f344818e12 0x179e0fe8b088b6b) (w 0x2f6246ac58d11a9 0x16345b94a3f8776 0x15f62be8b0e9613 0x260231dc5b70c75)) (q (w 0x6bc02245858b0a 0x26065f2804e808b 0x166a3a1c2b90e85 0x1604240459b8e12) (w 0x16062c38a828903 0x193205bc703016d 0x331c635464d8552 0x2c3e2c38be89507)))) (q (q (q (w 0x2cba2c3c5870e7d 0x9c443b458b8b16 0x214e0d888528e7f 0x214a597cb5510d1) (w 0x2dea429cb2f0356 0x14ac48e4b558916 0x317c4574b739232 0x258a3c8c79110c2)) (q (w 0x224a430c97b0a56 0xf0460f49638356 0x1874140847492f7 0x2044116860097b3) (w 0xb1216cc2d90f26 0x31e41df42c586d2 0x2f9665c83be8c03 0x29262908a490fdd))) (q (q (w 0x2cbc44081b710a9 0x14ac4ba41b790a6 0x1602429c98912ba 0x25d60a7883d1416) (w 0x282e5a38b491159 0x2dea597c1ed1595 0x318c4524be9890e 0x6f60de885c983f)) (q (w 0x2b3262dc3910035 0x2dfc4a14acd8112 0x12f41aa4c5f922e 0x2241da43558aa2) (w 0x6f60de8870876b 0x2292635c03718c1 0xd40054c5198a2 0x2e1e1278b8698db))))) (q (q (q (q (w 0x62a637c4d50d25 0x2b544944c718392 0x2fa56ac935125a 0x1ee41114c73806e) (w 0x2e44111c0fb139e 0x208e411899698eb 0x2b1e27483bb158d 0x79e0f381e90d0d)) (q (w 0x2fda031c0630fbd 0x2dfc45247df898a 0x2b1c28e4bf7922a 0x200e40183be958f) (w 0x1d0455f826f0bcd 0x7bc55f8ab28e83 0x7de0f881ed03ee 0x11c41dc84491621))) (q (q (w 0x190423744499642 0x1cc637c873088df 0x6a559c8f91251 0x1643874c79872a) (w 0x3ac34a406180c2 0x1d7c2b94c7b81d2 0x222c0dd885c98fb 0x2e7e2528b9e8377)) (q (w 0x10bc04b8af10e1d 0x22d42c6895a98ff 0x22cc2c78946990b 0x22dc2c7894a928f) (w 0x21a42c78872990f 0x13c0bd8bb490e7 0x1860308c7e9913 0x254645e858f12a1)))) (q (q (q (w 0x16264778589113d 0x147244fc6b318dd 0x31be0bd88ef89aa 0xb3e16784e10d29) (w 0x233e467858d0ef9 0x25664ac858d1165 0x31fe4ae858d116d 0x2a7c5e48c4f0ff5)) (q (w 0x313e2d188351332 0x20a2646c3850571 0x163c4a64c4f989e 0x22d42c78948929b) (w 0x25364a688b8991f 0x313a64dc4d315bd 0x27ec3fd4c4f8d32 0x1c724fdc6fd0dd2))) (q (q (w 0x13ec09e471d8dfa 0x327621881f689f7 0x22400582a900d1 0x327e1ff83ec80d3) (w 0x32a648b858f1145 0x228a659c4d302f5 0x241248cc9190b1a 0x163e64688a10b1e)) (q (w 0x2416654838d14f9 0x21622e8c5d70ba1 0xac2ea4a7d870e 0xae2015cb8f07d2) (w 0x76415c4ca98706 0x13c18f8873196b 0x32d443448738b1e 0x22840278503063e))))))) (q (q (q (q (q (q (w 0x241a281cc8d0b1a 0x241e64688a10b1a 0x22e265ac58d1171 0x23b448c858d0a06) (w 0x257c34c8cb48a07 0xe3453b48b99452 0x21a42c6887492bf 0x13c18f82b903b2)) (q (w 0xa1453b41d9920e 0x22ae5b588aa90eb 0x17c431289fb128d 0x1b8464384bd0d2e) (w 0x2a0404988070dba 0x2534027859f10e6 0x1b42483c31912a2 0x1dac4d383030ba2))) (q (q (w 0x20a407d88411076 0x294c1ee8c870a42 0x323c2c7804f0dfa 0x2c9a2e8c9510d32) (w 0x13c2aa85570d1a 0x209402686d09053 0x20a425e87fb153e 0x155437e8c4f190e)) (q (w 0x13c2ab89510d32 0x155c2e88c8f128e 0x13c2aa8553077e 0x1b741cf82b8809b) (w 0x251c25e89fb0d2e 0x321c2f8868d0c4a 0x13454080931632 0x16c44a8894d0b3e)))) (q (q (q (w 0x154c1df8c8f120e 0x13602785570aaa 0x15342f885af182d 0x2a0404988070dc2) (w 0xefc2ab859f10e6 0x13402785530aaa 0x8410a439f8632 0x174c2048a8d0506)) (q (w 0x1b42010c5ed0cea 0x1dac412830317c6 0x16843408819153e 0x153407d8021182e) (w 0xf7428c8521097a 0x13c2ab8c8d0dfa 0x27941d082b88ff7 0x206628c8baf0d1a))) (q (q (w 0x2a7c3b082bf1209 0x185c31186e9106a 0x1bf440c84bd0a9a 0x254434c87fb0b3e) (w 0x15542a983bf0aae 0x24123b0c58f009e 0x153428e80fb1676 0x13c2c78557182e)) (q (w 0x1764368882f0ed6 0x251c2d78761190e 0xefc2c786fd0ff6 0xe7c02685530aaa) (w 0x13c2ab89510d32 0x153460b439f929a 0x2c642f8868d0b5e 0x155c1cf8a810126))))) (q (q (q (q (w 0x13c2a98555077e 0x17941df404d809a 0x13c02685530aaa 0xe7e1c382b8809b) (w 0x5f41df45e590b2 0x154c2aa804d0bca 0xad41d3404d809e 0xe1c0fd81fd05e6)) (q (w 0x71c15c80db028a 0x16742ac8319063e 0x154c2aa83bf080a 0x16c42e840db809e) (w 0x16843e7417d929a 0x5f42e98c170402 0x1a6428c84bd0b1e 0x323a0bec94d12a2))) (q (q (w 0x251c2d78c4f182e 0x137c2a680db02fa 0x1e9c28c80fb1502 0x25442c7894d13c6) (w 0x100c5228c870aae 0x154c2aa83bf07fa 0x13a06dc04d009e 0x36e02680db142e)) (q (w 0x13406d8b63077d 0x13602785530aaa 0x1564447858d1101 0x140a06dc04d009e) (w 0x28a44a089f71952 0x5f6026804f0aae 0x250450b81d90b3d 0x322a0e3c04f009a)))) (q (q (q (w 0x1b4464288270c4a 0x25642d785d9073a 0x22e451489410dfa 0x13463f804f0aae) (w 0x18942eb8ab083b3 0x2c1c2d88c850b9a 0x31fc0e381d907b2 0x28a437e88b902fa)) (q (w 0xefc4a08a170aae 0x13402785530aaa 0x2a1c2c688ec82fb 0x28a41d9840b1672) (w 0x25640498c7f0bf6 0xffc5838c850be2 0x5f44b085571632 0x285c2a98555077e))) (q (q (w 0x766026804f1282 0x257c41a840f1231 0x36c37e81d90fe6 0xffc5838c850c4a) (w 0x31fc4a08a171632 0xefc0be89610126 0x13451485530aaa 0x289a0bec04f0aae)) (q (w 0x16b41ff8c030a9a 0x15542ab8a53164e 0x21d44f241d98aa6 0x92c64483d907fe) (w 0x285c0ec842d160e 0x154c2aa83bf1282 0x766026817d009e 0x28941b48ca91231)))))) (q (q (q (q (q (w 0x102c2a68c030b42 0x250450b83d908e2 0x36c2a98555077e 0x76463f862502fa) (w 0x13c2ab804d1452 0x233c0308a76856b 0x15541df894107b6 0x1340be804f0aa6)) (q (w 0x1534271847100c3 0x321415a85ad1806 0x250450b85570aa6 0xad6026817d009e) (w 0x184207865b1231 0x155c0268a290dfa 0x1860be80db009e 0x233c27186a70aa1))) (q (q (w 0x184311861d00c6 0x290441286d10d2e 0x2f242ec87e11332 0x1cbc2d083c112b2) (w 0x10b460d8b071912 0x1bf40ec8c7f056a 0x285c2a985550aae 0x71c0be804f1282)) (q (w 0xcea030c04d12c2 0x1b641788139046a 0x17c431784090dc2 0x13c2cf8c8d07b2) (w 0x4e631782b881b7 0x13c50b80610b3e 0x1c20e3c04d1282 0x26041c383830736)))) (q (q (q (w 0x276c38e828f0572 0x1a3c34a86970d62 0x1564238854d085e 0x36c2d6864f0b3e) (w 0xffc2eb8a1702fa 0x31fc31281c70bf6 0x28a464289410226 0x15541df80610aae)) (q (w 0x1c6026804f0aa6 0x1c458383ff0271 0x285c1df80610b3e 0x15542a9804d1282) (w 0xf5c510404d809e 0x300c3f28c16809f 0xe7c2c440618ebe 0x1f044e3404d809a))) (q (q (w 0x4d43a589d080e3 0x1e644e340db839a 0xea209cc4f709fa 0x7d4597411f823e) (w 0x71e1ef851a82fb 0xea0bec1f102f9 0xee33a84090462 0x1a420ecc7ef1319)) (q (w 0xad636e8b0d101e 0x2d3c15cc4d515bd 0x1363d9804c8737 0x4f40a182ef01f1) (w 0xf6e4118580873f 0x10d2281cae11205 0x2d342c04435888e 0x24f4380814f0a37))))) (q (q (q (q (w 0x24b444589351252 0x1626026893b122a 0xa42c6c0250a41 0x1c0438189888b1f) (w 0x2a4403e885e8ba3 0x22d22f2c04d16fe 0x18be45688a914ae 0x179602685e518bd)) (q (w 0x193e02681590a8d 0x18ba32dc84b163e 0x3ec53084bd0bca 0xffc41085f50a32) (w 0x74c0e88b350c3e 0x196a353c1a90b3a 0x146437ec0fb097a 0xffc41088bd12da))) (q (q (w 0x2cd40d486a70c3e 0x1a9e2b38a450b3e 0x22ba38ec15918e9 0x1d86428887910da) (w 0x21721edc15907b5 0x22943f1801b0546 0x22923d9c04d168e 0x6ae44588710356)) (q (w 0x18342c0834913cd 0x26cc56787b9106a 0x18943818b65139e 0x134592460d809a) (w 0x13460c872a8f83 0x11443af85788e57 0x31e23e7cad70b56 0x29f449447e1809a)))) (q (q (q (w 0x11443d986728fdf 0x29144d185790352 0x1f0c4e685890736 0xd0c5a389350b02) (w 0x24b43f089d10fde 0xe5a2c4c7e114fa 0x9fc36e8b0b064a 0x17dc344826d0742)) (q (w 0x2c4430b861d0ce6 0x167422884470486 0x2b7c27b89a30af2 0xd0c4e885890f9e) (w 0x2c7c49142438fc2 0xd0c35343a193ae 0x8bc358833a8b13 0x1a344038a3f0db2))) (q (q (w 0x196c54884bd14c2 0x2174481810100fa 0x6a465288a510e2 0x187c50081d1039a) (w 0x2164496804d0722 0x1f842c48929127a 0x187c50081d30486 0x1ac45ef42438486)) (q (w 0x1a9e58f85808b13 0x146a3d9c04d18b5 0x24a4452893502b2 0x90c18a87e1125a) (w 0x1934329451b809a 0x31f23f7c5eb169e 0x1fce56b85ab08a2 0x193a3fdc4f715bd)))))))) (q (q (q (q (q (q (q (w 0x31945c08a5b19b2 0x229402682430fe6 0x90c28d83150fc2 0x146e2258a968487) (w 0x6a121c2431259 0x20660268807870e 0x208e22584511621 0x90e12187e114f9)) (q (w 0x209e2238bf10a35 0x24d2414c5f71741 0x104c306482f8b02 0x24a449b89350c1b) (w 0x2106496883b8486 0x21461b4814f0e55 0x2102317c64f0c5d 0x24da420c04d100e))) (q (q (w 0x214444548598486 0x97a436c2430ba2 0x354521887391d2 0x240c499861f07e2) (w 0x1a8c56b88c9124e 0x1bb431185b70c62 0x290430186790dde 0x13450f8af51702)) (q (w 0x16f463b872e8c63 0x10046584875809a 0x100618c85030232 0x1e2c52188730e35) (w 0x100458a86d109e2 0x21d449985d908fe 0x249c481861f07e2 0xd941b389311192)))) (q (q (q (w 0x24a430186790c62 0x20145c08a5b1082 0x287c57a89b3104a 0x159c42c82430ba2) (w 0x13443681bf0ad6 0x56445244018726 0xf042d08bc889e3 0x24cc25e85191806)) (q (w 0x100445288750c9e 0x216443685670ad6 0x2bd45c08a5b1082 0x13412185d1143e) (w 0x18c6257859e8803 0x29fa200c4011275 0x31e445246d1840a 0x1cae026872b02b2))) (q (q (w 0x14cc50a86e70bc5 0x121c506848111ca 0x24dc499892f0bb2 0xd944648929124e) (w 0x27f440288250e56 0x174402689cf1366 0x90c20087f31276 0x193c44044019082)) (q (w 0x21442bc8a5b180a 0x2b7c25e84f71702 0x90c2e889d10f9e 0x178e02684011082) (w 0xe1c52481f91901 0x16ac32a80610382 0x74c2b5856715ae 0xc7c29b89b680c3))))) (q (q (q (q (w 0x4644dc887d0d46 0x151c2a288b702b6 0x146403d84bd0c9e 0xfc44f183fd10ca) (w 0x260c48883bf0952 0x11ec4a588df12fa 0x273c3d08b8114b6 0x32640f9431f809a)) (q (w 0x26e431982930d46 0x1ec32f86650e2e 0x21540ae815b0bb2 0x22a4453889b1142) (w 0x151c2a288b11166 0xff428c84bd0c9e 0xe2430f83f1095e 0x1e844028825063e))) (q (q (w 0x2e044e789b314b6 0x74c2cf847b00c2 0x21042f185670ad6 0x90c2e88401070a) (w 0xe2445d4061809a 0x146403dc4bd0c9e 0x74c30f859f07fa 0x2e042f1806114b6)) (q (w 0x13420082430ba2 0x26e41e686d080c3 0x228450684810a66 0x22c445988a91136) (w 0x56c1c488af116e 0x12f432785470a8a 0x3194200838515be 0x273c4fe8b8114b6)))) (q (q (q (w 0x1843f98a1f15ea 0x13412185d11082 0x56c03d8ade82b7 0x10042e88b8114b6) (w 0x210403087f318ca 0x24b2030c04d0486 0x1f5a030c0611032 0x187c3f9407b810a)) (q (w 0x18441d867b0f9e 0x6fc4d8859e810b 0x1dc42a3415b938e 0x3ec09284bd1206) (w 0x278c37683190a32 0x167c34b8b2907fa 0x290452d81bf02b6 0x2fda092c04d1702))) (q (q (w 0x146407d83fd1786 0x229432784bd0a3a 0x2144445861f024a 0x1341a18b8114b6) (w 0x271c3448c16824b 0x2b7c25e85450816 0x319441d8b8114b6 0x90c0308085024a)) (q (w 0x39446e4061809a 0x2960528064810b 0x184092c703126d 0x18602688070486) (w 0x10622584530081 0x56e36c85c70d1d 0x6fe27e815d8a32 0x2fca030c0611259)))))) (q (q (q (q (q (w 0x201c03042438b1e 0x4ca030c93d009a 0x20640304293969a 0xc7e62a88b480c3) (w 0x22521e6c4131671 0x296c0268a570266 0x6a200c04d1702 0x1004496401b809a)) (q (w 0x174c10880208a6f 0x17922b3c5ed07ba 0x250c44688a90446 0x22a2111c04d0686) (w 0x2d422b5c9430cb6 0x12f445a851d01f6 0x296c5a384010b02 0x1344e787231702))) (q (q (w 0x1746494892d0803 0x17440d48631036d 0x217c5a487e28ba3 0x273c2008723115a) (w 0x2e2a111c223009a 0x14dc49445e3895e 0x167c1fe8519097a 0x17442f182230352)) (q (w 0x1842b68a210fc2 0x14de53489368447 0x174641086fd0d19 0x7bc2f2c3df13a9) (w 0x1a3c348806509c2 0x774379827f050a 0x2b04337897100ee 0x16b42e8801b12aa)))) (q (q (q (w 0x159c0d48179114a 0x14dc5228a010fc2 0x15b45108223125a 0xd0c03085690aca) (w 0x28144574077886a 0x314452d89731126 0x29cc02684011702 0x1f8403b892d1252)) (q (w 0x1006628892e8447 0x25cc4a28923115d 0x159e2b38c608da3 0x14743b180e50d29) (w 0x18bc25e8c5b0dcf 0x336c23d85670b5a 0xd0c5c08a5b0da2 0x88c3f0807714e6))) (q (q (w 0x1b9a37ec04d00c2 0x1cae25e851d023a 0x12c42b385ad0c5e 0xd0c3688c1f18c2) (w 0x22141118a7300c2 0x1bf45a687e100ee 0x24b4026807714e6 0x4742d686e68acf)) (q (w 0x18bc25e851d17ca 0x296c4fe86d110ce 0x1341a18b81139e 0x134327831e8dfb) (w 0x15bc2b886fc863f 0x2d3418f46fd80c2 0x15c45398be5097a 0x307a18fc04d0ade))))) (q (q (q (q (w 0x296c368862f0e56 0x16b402683431702 0x18437e8929063e 0x88c3f0807714e6) (w 0x2fea03bc92d0ace 0x45c09e42238546 0xe4c3c4431f81de 0x11443548395077e)) (q (w 0x48e56b85ab0246 0x12f429080fb0cb5 0x83e1078be507ba 0x12f428e80fb17ed) (w 0xd0c5c08a5b0a8e 0x159e3f0804d168e 0x311c51085ed0ba1 0x29cc29b88a50aca))) (q (q (w 0x1dc03087e10ace 0x1aa410783be8acf 0x18456b85ab08a2 0x18be2b6892e841f) (w 0x15d22b3c56700c2 0x2b5c2d584510d52 0x159e2b3892c8da3 0x4cc41e8803112d)) (q (w 0x273c52d89fd1252 0x13dc2ba844b1702 0x16445398adf097a 0xee40d146fd809a) (w 0x68c37e892c8347 0x164403080770da2 0x272448446fd8ace 0x80410887d301f6)))) (q (q (q (w 0x70441e82bb0a42 0x31844b5869107ba 0x83c31e86f31286 0x83e0308ad70b56) (w 0x8464f685d11149 0x22da2e8c04d0e39 0x8442e888a9090e 0x8460268cdb08f6)) (q (w 0x16445398c61125a 0x1bf43f0820f00c2 0x15d2107c0770ace 0x288456f882309ee) (w 0x159c50081a28acf 0x26aa2b3c63d15ae 0x167c510840307fa 0xa4c44945d18da2))) (q (q (w 0x2b7c25e8a21009a 0x1f845a3821a8527 0x167c1fe8519097a 0x1842e882930346) (w 0x13410781a900ee 0x159a149c0610c5e 0x159e53985370ada 0x6a42b382931259)) (q (w 0xa4e0308077041e 0xa4c10787e118a1 0xabc0a281bc8ba3 0xdfc585822f0462) (w 0x5245e5837d0312 0x18f409d83bf1002 0x6262b785710352 0xcf44ed80371059))))))) (q (q (w 0x221460f89ab045a 0x175432286f30d22 0x2b5c2d5812307ba 0x18e2091c5910352) (w 0x19944918269081a 0x20143dc853311ca 0x273c2438a0d0bb2 0x229449d89371366)) (q (w 0x24cc0268931124e 0x180c37287e11252 0x48c1f881a90ace 0xa4c2e8818918c2) (w 0x24b40308077041e 0xef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,174),(14,132505379938511),(16,8892371089404626256054),(21,127008761372807),(23,128106460790951),(25,7416311777694326096007),(28,139104932528309),(29,596757224307841808043638653062),(30,9187577560622870315190),(32,8597106073040023912593),(34,2535548817783202240660741470543901),(38,95),(39,1139534415212961991),(42,1040445326933483655),(45,8265082710607321956496),(48,9298253507720262565947),(49,114363102224523),(52,596749970715936040035852312712),(56,9298280542513844240584),(59,74962366915629761766621243),(61,70728027169676516144496746),(66,102266997989527),(70,932325396946477086),(73,1135044011537342665),(77,864778549428609102),(82,4178676558722661158839036543074443),(83,12987070831177098764368),(91,4612194984015461744688),(93,4612194984016132948048),(101,309514329630138465305336471574),(102,9335151511563211866289),(103,13355924648406880313355),(106,2535600817311215543840439949131810),(109,616567590109677694021916631191),(111,13208990287230585815110),(118,950361788171845811),(120,1544798451580682290),(133,132506252435665),(137,76171514199766512648708300),(143,133605092483219),(146,131954281291901),(153,12765570287405265018909),(156,9187559530829721493704),(157,8707921672962785788108),(164,1139543212648112304),(173,9187577560622601748679),(174,9187577560622601789650),(175,63145348290971402350547985950191345693),(182,74962367014719950362837190),(186,837756402579759239),(187,981871590655615111),(188,981886983952629915),(189,123709286916303),(190,9298240006262598221958),(192,9335137998015349260457),(199,1085485721589465289),(206,139104932962536),(209,123159933690012),(210,136904701190297),(211,2332724719933924086383570313297926),(213,864778000343957537),(219,711654513233231905),(220,711654513232846881),(221,864776900026572833),(223,9187573050424830894290),(224,127008761258150),(227,968389382095683719),(229,88521223381088),(231,869295894763380881),(236,8966158071747718054092),(243,203417369329699),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,74962367019223544285446278),(255,194621209362531),(259,1121523315976560841),(260,1324114368224616454),(261,9187573052624927580329),(264,23112615290951234490639091146918109429978716659744),(266,819750800968704134),(267,103367400792108542938767439),(268,1035927981128999046),(269,576512435457507354),(270,1058459725644046478),(273,1085494517279613073),(277,8892398125847945208020),(281,128105185681579),(285,1085496717980852429),(289,64987437370481044064665735),(290,1342130966025822218),(293,1058466322915647630),(294,71032730812578761746538634),(296,1058470170803527819),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,963870386016215063),(302,14698479773),(303,13208413748962376736809),(305,9187577560622870315189),(315,1121528813870096557),(316,130302598029450),(317,71333560125763489681875089),(330,30225064172449968842620944),(342,139104932995265),(346,75264635376617603538010264),(347,1080969475564880016),(348,8966153565948933161160),(352,10551929453568162258958),(354,11585118260681968443421),(355,9335137965575863779358),(356,1013423729169260689),(358,1099011913835569335),(359,1094498968694874259),(361,837769598330101906),(362,134704335896755),(364,74962330121229603585056975),(365,75262716658506217787998361),(366,1040445877025063113),(372,1085495067505270953),(373,134702188298408),(377,12684796050),(379,116009685147786),(382,53199119357155448965939336),(383,11437499272096421175334),(390,517250467903357363642553964614383215116354),(392,1139539913509396685),(393,1094498968695120058),(394,138553499058305),(399,7932820613957418115208),(400,247605237042488134778759692312),(403,1139547611097530576),(407,544988887534665760),(410,1008905284121591904),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,36391713812676230963383885471431262230),(427,11437373169657520209951),(429,12416606363),(430,16443343048),(431,1094504467595583690),(438,1139547610761617589),(440,4722789854223926640666),(460,1400676665629884486),(461,75264598474116210959696072),(462,9298240006267967594703),(463,64078972100324597892792456),(464,3357640720225304567822),(465,1094503917571096746),(466,1139547611097333961),(468,133605092409491),(469,262473514573395310948597170186),(470,2028466291749516060052333485178886),(471,194621209395299),(472,1711436585998639164),(473,8855486620551492485288),(474,1058460275534078091),(475,14794739153262386675778),(486,109412398870107956041179215),(487,69521130735134064464044180),(488,7084346957107501006992),(489,98416425255046),(490,12618090910408166268950),(493,32342123342444151158824991),(501,38689869460746878073749542),(505,4243161012903638253594),(506,38689869442725882091987023),(509,138555177189608),(512,1008911880251736097),(519,14020102025498287628317),(525,133606368133333),(526,554660008826812758685718421535),(527,12175328519691929477130),(538,128657491869899),(541,1121524415823773900),(545,1139543208688459933),(548,614091105900292572028834799814),(554,932341339932188702),(567,9150670557278186627245),(575,13577366650333038239821),(576,1585333595798102089),(577,118211392749703),(585,2028478670243140771177216585777168),(588,1094492920844198035),(596,123709286916241),(597,132505379938449),(603,986403230916870298),(604,1080981022584717456),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(619,1121529913046376658),(627,9335151512113102061741),(632,864777995981119515),(633,1950089428668399638),(634,32342123337914710390710286),(636,1139547610560651483),(637,7859263322892843270280),(641,1116998272919207993),(644,35063091988392191936053318),(645,9298275992726473170974),(653,16174915760),(655,118211594076231),(657,4243161012353010024470),(662,1117015863091470423),(666,123615100291544634567647238),(667,136355549544577),(669,123709353738368),(671,113809252556943),(673,8671005660219488985293),(693,539804122637676418605091389462),(699,1139540462124204220),(702,316941969865886791146456473629),(703,12618009843415447429145),(704,1558304301049831450),(705,10551974491763392094230),(706,827014676888993628745944915982),(707,38688983890906357032017937),(708,1121529914053157045),(709,3813882065134531181969828853543102339344777250),(710,118210788712583),(711,14429577351),(717,12987052816778052313120),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(730,297137347494716228791800496162),(734,76171477315286115515269330),(741,124807925784691),(749,24181431293125247895814161),(751,120410953310406),(752,9298280541963685331113),(753,123708548259985),(754,118210990121095),(755,9335169527061702738093),(756,7302553858654636807934968194465862),(761,9150422813659485626426),(768,1040449725651320982),(770,86441553801713007995387935),(774,4612194984015260409915),(776,9187523510829667803318),(783,15101132957),(789,13429788193594314203180),(792,123708548317329),(795,1135044011469906035),(797,307042983687456028022492430370),(803,8670987641972487217325),(806,1121528812594897041),(807,1558295504352665631),(808,9335151511563211866284),(809,9298244509318241452204),(813,3357676749022323531798),(817,1139543210634641553),(829,9187573052624927908041),(830,1058459725644292241),(834,34760565385583354819829839),(837,134705611301043),(838,1049465171444646094),(850,136902553567369),(851,1292591923034972186),(852,1139544311555875029),(853,921139219441970303187357696050),(863,9335169527061367193780),(867,932356186829086859),(874,1044962122311000233),(877,1121530463808970936),(883,8966135551550222188726),(888,86441553801710807428620317),(890,9335174027362258354361),(895,28992077918),(899,13577348635934797389872),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(911,3449143),(912,70730204160228680669446282),(913,3514655),(914,3547451),(915,1139544862318100653),(918,224308023345251),(919,76171292834334579537576138),(920,1139543211574272176),(921,3547421),(922,1058462474557808840),(926,297135834677144667480610062360),(927,130304208887976),(928,626472622208528154501192302766),(929,856712540200135149450093355037),(930,14794739135668052885538),(931,1139543210836074669),(932,3187043),(933,139104933011640),(935,8670987639222433071242),(937,10551947455322220896270),(938,262473513392650549699564290058),(940,4722888963654916227154),(941,1099011914909573335),(942,1040448076048335047),(943,16309305557),(944,1008893188151312417),(945,8966135548799832473746),(946,1094498968963571890),(947,4722762847470307696671),(948,297140974714950986839901093940),(949,3547447),(950,1819518574713471015),(953,3416379),(954,73450582456316567458594962),(956,1139547611030405333),(958,711649014735487006),(959,8523413684433464967302),(960,2028448957264014187361744988487686),(961,6789122481387425939603),(962,1117024664621293736),(963,9003105606939157643476),(965,15052993570294320398402),(966,3285347),(967,56220437682920203387068467),(968,1008893188419747873),(969,1040455773166624934),(970,86441664338046867269173273),(972,127008023134415),(975,1094498968963309715),(976,3514703),(978,316941969755170267668999782422),(979,1135044011537080521),(981,3318099),(983,127008761233447),(985,183),(986,7416487421928285585556),(987,13651113095330338922551),(988,3514715),(989,1121528814205984976),(992,70375254458400),(994,14942313105852063088706),(996,1089990971021189321),(998,139104933011625),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,986402131404865678),(1007,111829881547431942942285874),(1008,159),(1009,10551893412126692425745),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1015,623997044398305785206686482577),(1016,1666447868322136114),(1018,3416427),(1019,32342381659918175750930474),(1020,76473561110659443088392348),(1021,1035946126091075784),(1022,111829918476942290041921591),(1027,1581150),(1028,8855446075510126411918),(1029,1878064824006098994),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,127008023109782),(1033,6494024117452704669832),(1036,193),(1039,1121530463137849543),(1040,128107534688406),(1043,132506923409581),(1044,136905372393641),(1045,136903493353653),(1046,6789217058629136621704),(1047,12766200846879038234650),(1048,129758144512205),(1049,1121528813870399654),(1051,123708950970525),(1052,1139537714418933959),(1054,1585329197751590944),(1055,1049465171377447046),(1057,837771247731761298),(1058,1121528814205796553),(1059,9335174031210683580598),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,129207784546474),(1063,122408203798455938494070850),(1064,8965694149300729634845),(1065,9150666047630171045977),(1067,133605831123122),(1069,6862891436128740794384),(1072,9298167937122211668057),(1077,1053941280395296874),(1083,98967590625448),(1087,12953501750),(1089,12617969311018801094687),(1090,1008911880251637793),(1102,7600896314770914394139),(1103,1139544310817661106),(1109,7896026205551489114135),(1119,1085496717980573866),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927840490828922958),(1128,981864992377716826),(1129,4464634545523806421080),(1130,26296202859679909463449614),(1132,13577366650333306880080),(1134,837771247530205330),(1137,9187293788211378331784),(1138,13577312604388730871887),(1139,614088687900872197106937569428),(1142,1753174),(1143,133605092925590),(1144,105565197271208),(1145,495226796502223161188336926854),(1146,8523413693231168536710),(1147,1094503917571063974),(1148,1035945574924935239),(1150,1094503917638443174),(1151,127008760971335),(1169,1558295503815794719),(1191,71032730817082911062605962),(1193,8043744286519219970071),(1194,9335169526511208620205),(1201,8264843959342521901081),(1207,1139539913509036205),(1208,1085495068646342832),(1210,279806791223248854758038175773),(1211,1139543212648366256),(1213,14428987415),(1222,133605361377478),(1223,139103859122375),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1227,12322906976431257542726),(1229,3383583),(1230,76473745663672969002844328),(1231,118211460325511),(1232,75264635146911481882640536),(1234,1139547611231781052),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1245,435806883542358030672054009992),(1246,4722803383716452892704),(1247,3481959),(1248,13577366650333239574576),(1249,4722911475605470642232),(1250,2028466291749516073564784185065478),(1251,1121530463741853896),(1253,116562259992721),(1254,3547423),(1255,28723642462),(1256,138553096478876),(1257,932355637073027214),(1259,10551947470165694996494),(1260,7933045807683017572498),(1261,98968060395688),(1262,1013423728900579470),(1263,1121528814205788361),(1264,6457072074813548388382),(1265,118211527385238),(1267,1711436585461702716),(1268,139104596893867),(1269,105561438552154),(1270,1139543212648366288),(1271,1612413468148555846),(1272,1139547611231568050),(1273,1139543212648317130),(1274,4722789853673566847002),(1275,132506252337312),(1276,1581086),(1278,3514721),(1279,3481935),(1280,132506252288160),(1281,1085496716369977517),(1283,1085496717980590253),(1284,9335174030106943537182),(1285,981871590654828571),(1286,62128917250127),(1287,13208337187768711700559),(1288,105562915291270),(1289,1008886590141939808),(1291,123709756678351),(1292,139103322120399),(1293,139103322103968),(1294,98967590600871),(1295,28186771550),(1296,16980385992),(1297,69521130771167260804972683),(1299,1085491219147604166),(1301,14430150806),(1302,1558295504352436253),(1303,3449175),(1304,2810143),(1305,232759326963731751916523438102),(1306,3383639),(1307,23879015370781403396653070),(1308,2547999),(1309,2810191),(1310,16980336840),(1311,1121528813467541680),(1312,3416445),(1313,14315123807345938333762),(1314,132506252378321),(1315,7416311777694326096017),(1317,1572894),(1318,1139547611231699122),(1319,1094504467595583658),(1320,579425459663930110651060027592),(1321,9298244509318174744777),(1322,3383631),(1323,576519582283087951),(1324,10551947485558790660121),(1325,3416411),(1326,2842967),(1327,1121528814205984944),(1328,136352327803005),(1329,1139547611097538785),(1330,1139547611097473208),(1331,139104933011688),(1333,2744607),(1334,1139544862318485692),(1335,1117015863494451230),(1336,1896078671618916402),(1337,136354475802753),(1338,7932928698149116207240),(1340,62871780463815627174445190),(1341,1121528812326559913),(1343,13208413754460270542886),(1345,1135036313882026189),(1346,8633787858466026315806),(1348,72845418363038630533013646),(1349,118211795402899),(1351,9150670557827942449320),(1352,4722789838828884639758),(1353,3481969),(1354,599232500292500700848365093064),(1356,129206173802669),(1357,9187577560622870356153),(1358,1139531116678103247),(1360,7084382987553988771984),(1361,111225787599529900205940815),(1362,626470808782878213465190285513),(1363,264950604278852041168223092815),(1364,193138594659002634868287946758),(1365,7674750867052342616200),(1366,139104932503705),(1367,113812742193233),(1369,1035945575865385031),(1370,2028404384168011861222355525255174),(1371,118211594018951),(1372,3416435),(1373,1058466322848465038),(1374,129207784038539),(1375,1139543212648317098),(1376,8892375602350840471697),(1377,73450914556265487358607560),(1378,1058466322848104590),(1379,599232500292500697545736077446),(1380,69521130766643865874161798),(1381,9298240006267967209642),(1382,8671005660219421368459),(1383,3481963),(1384,11585073225236054728730),(1385,1085497268072218825),(1386,856725237389638869256942272538),(1387,8966180598543021719758),(1388,13355924648408021327914),(1389,1058466323049865370),(1390,8043492070650799120522),(1391,1035946125889749192),(1393,1573023),(1394,133605361377430),(1395,1040445877025054862),(1396,118211393167510),(1397,14161641672),(1398,8892393620597372199057),(1399,118211393192086),(1400,1094495120404332698),(1401,62871780364736984255660168),(1402,3449191),(1403,1040449725315760270),(1404,114363102093451),(1405,968390482010407111),(1406,15101288648),(1407,864776898751209531),(1408,936862535503962271),(1409,133605831172309),(1410,13651113095330339184727),(1411,1058466322915647686),(1412,26599578080272879938953242),(1413,124806650757288),(1414,16712106153),(1415,7017998479299016757760075512365062),(1416,9150670557827942711496),(1417,968389382498336903),(1419,13872496542763753201720),(1420,1135044011537268948),(1421,10551929440923711389721),(1422,12886204470),(1423,2842911),(1424,8634058125577939419334),(1425,139104932765880),(1427,9298244509318241714380),(1429,563003285842837578),(1430,563016481593081916),(1432,1099011915513651410),(1433,71032878391039350506381512),(1434,1135039612953886928),(1435,1040418382992457758),(1436,13356005721448725102666),(1437,11437499272096421175318),(1438,109413823348873),(1439,1121528813870252208),(1440,136905372278937),(1441,32342123337929553864810518),(1442,28455207006),(1443,711654509138894875),(1444,981870484633411611),(1445,708167594684214036332414230542),(1447,1121529914053157077),(1448,708167594684214036332414230550),(1449,64987548258139110620332170),(1450,100949475365900790123339790),(1451,75264524642109965081100456),(1452,35063091961365645899743306),(1453,900821639964467334),(1454,6862891406993494630427),(1455,1085495067438088337),(1456,1139539913509298381),(1458,233104854622302),(1459,26296202859679909463449626),(1460,86441664356074460052430873),(1462,968367938397724810),(1463,8486466158589753508040),(1464,9187311814154826997899),(1465,8265105217604838694970),(1466,61057026490673648194666635),(1467,1103505066894467201),(1468,837769598330101899),(1469,12322888959833724805134),(1470,1085491219147251865),(1471,38689094625413994817773590),(1472,27918336094),(1473,1121530463809020113),(1474,13577366650333038387277),(1475,1058470171944280203),(1476,576529479565672542),(1478,15200693646216236204092),(1479,127008022642823),(1480,4722789838828884672534),(1481,1040455772629491847),(1482,123617129618052973334986786),(1483,129758144053323),(1484,114363102445583),(1485,1914089222441812010),(1486,4722929496602325114974),(1487,1085487920612253835),(1489,117570471193471488694116358),(1490,1053937981860438159),(1491,4612194984015730294826),(1492,1085496716705767594),(1493,4722789852024635015190),(1494,12507189738243388162054),(1495,14430126215),(1496,1085496717511073962),(1497,113813010128967),(1498,114363102478471),(1499,136905372786872),(1500,123708950970513),(1501,123705796829329),(1502,15906537672),(1503,136905573720217),(1504,136905372786805),(1505,15101198369),(1506,8966135553199758000274),(1507,63145347830456800377844448818769518618),(1508,13208413754460270772294),(1510,9187573055923462873297),(1511,136904701657257),(1512,117570471175457090184601610),(1513,792729752825872427),(1514,119861130453138),(1515,1666466566462398514),(1516,71335294263840300300902575),(1517,8560329705974331457736),(1518,1139543212782420168),(1519,136905574195431),(1520,136904701452472),(1523,1085494518957662409),(1524,100949475365906288218857486),(1525,9335174031210683621558),(1526,1139543212648169648),(1527,8670987648569691422859),(1528,129206173704365),(1530,139104060121269),(1532,1085497268072161425),(1533,1085494517279621265),(1534,936862535235256395),(1535,9335137998565104918673),(1536,1139544311555596466),(1537,9298276039463033012434),(1539,1121523314298642585),(1540,7711644334306893152404),(1541,136902688047273),(1542,76473745650164370754699433),(1543,1121528812259319953),(1544,12765583798204147130397),(1545,76473745663672971553325268),(1546,316941969976580766387864338463),(1547,1135039063265132746),(1549,76171182131347190535807180),(1550,9187500967539139477657),(1551,864778000075071521),(1552,38689205319406831163146266),(1553,6863008500583537827867),(1554,14228791496),(1555,13318846477486608433158),(1556,76473450479738995181469900),(1557,1085494517749383337),(1558,9335174031210683146397),(1559,1085481323140030609),(1560,62870046285209169762017416),(1561,38689869402176441069002778),(1562,136905506594969),(1563,2068998919981883390543564107759622),(1564,14429634643),(1565,16711614581),(1566,1121529911972421813),(1567,959354691829022856),(1568,13208332681419566997542),(1569,111829881506892948957519927),(1570,132506252378272),(1571,9335137998015416770772),(1572,70728027219221609805037674),(1573,118211594150041),(1574,9187343341552718413977),(1577,98967926169768),(1579,1139543762806513837),(1580,73450582451812417672675496),(1581,1499230),(1582,8966099522201434030248),(1584,16980181149),(1585,864774697848676383),(1587,9334917296340881178781),(1588,284753715345052498618726211606),(1589,1139497027656360073),(1590,6641602569793717756041),(1591,8966131047950527881366),(1592,56825306493165181198278796),(1593,62871558931738411075223692),(1597,133605830647955),(1601,1666456664482406450),(1608,8707921672962785788105),(1609,1135039063265132619),(1610,1089990971021230278),(1611,14430126103),(1613,8486488680436583743688),(1614,614091710621479308325842731142),(1615,1049465170840576134),(1616,118211594166431),(1617,1121523315976626377),(1618,8966203116541158547657),(1619,118210789040281),(1621,132506990485703),(1622,1085495067505336465),(1623,132506990485680),(1625,8302021239699354034383),(1627,136904768422005),(1635,1085496717980950733),(1638,1089990971021205705),(1641,14429085719),(1645,576514084926259232),(1646,1139547611097555113),(1647,3724368744495445259213762556098501381221564482),(1648,8560329705972183711912),(1659,127008022913159),(1661,1135044011537342695),(1663,9298280542511964815540),(1667,139104932921557),(1672,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c348830b0569 0x100c41085ad0b3e 0x1b643a58a210be2 0x46419d40db8d5a) (w 0x171c3fc852105da 0xe4c4218a4d113e 0x1ab458686d90e96 0x210c3484119823e)) (q (w 0x47c08c85ad0726 0x7d208cc74b0d5a 0x33dc1c88041014a 0x10622981df0676) (w 0x220445a8975116d 0x3ec2b5892d0cb6 0x210c52685c70a42 0x9cc4f480410656))) (q (q (w 0x15d43fc82ed0702 0x57425e84e109ee 0x24bc21a8b0d0bd6 0x5e435686d90e96) (w 0x18403b80db0232 0x316c42140418686 0x16b456f869109c2 0x68c356874b0082)) (q (w 0xd0c030807701b6 0xd0c08c8401009a 0x106030807701b6 0x1a3434884e111b9) (w 0x31842f888210b5a 0x1b643a583430082 0x10603080770d5a 0x2292052c6ad1535)))) (q (q (q (w 0x6a40cf892d0cb6 0x100c410859f01f6 0x36e35686d91442 0x1f941768a990701) (w 0xd0c06d81a30ff2 0x13dc25e874b0d5a 0x466385893681b7 0x48e4b2865b115d)) (q (w 0x48c49681190421 0x30b4585412381f6 0x307c198832b108e 0x20843f08123125e) (w 0x36c2b68c610bea 0x104052868d097a 0x1ab436c8b0d0e96 0x134403806100ee))) (q (q (w 0x1860ed86308083 0x245203bca611279 0x10448a40db871a 0x65a020c01b071a) (w 0x147a091c04d0d4e 0x201c020415d897a 0xe3400d4041809a 0x496092893c82f3)) (q (w 0x24520c4c5a10e9d 0x13d449a41bd9032 0x7142cf41db9116 0x13410d41df895e) (w 0x18f42bb8b10841f 0x86e585899c8423 0x10456f87fb1529 0x65602681948463))))) (q (q (q (q (w 0x143a0ccc04d0331 0x1342cb4269809a 0x65e02681968527 0x15220cdc04d0335) (w 0x1342a342b5809a 0xcf602685448617 0x16521a1c04d0b31 0x134289437d809a)) (q (w 0x100e02685148703 0x152a21ac04d0a21 0x1342314453809a 0x1196026846488c7) (w 0x119a230c04d08c1 0x1345484467809a 0x13d60268baa895f 0x26da287c04d1365))) (q (q (w 0x13437f4511809a 0x14560268a1e8a27 0x273a28fc04d1701 0x1345a24545809a) (w 0x15260268b588a8f 0x2e422a5c04d13e9 0x1340af4567809a 0x15ae0268cde82bf)) (q (w 0x26f22cac04d0fed 0x1340994597809a 0x2ee02680ba8267 0x1d621f5c04d07d5) (w 0x13466d4599809a 0x18be02688d28ba3 0x2e22318c04d0f29 0x1345a54639809a)))) (q (q (q (w 0x1a460268b2c8ccb 0x2da21a9c04d06a5 0x13419746a7809a 0x1b460268b64865f) (w 0x2f1a37ec04d174d 0x13405b46ff809a 0x1c760268c14816f 0xdc2395c04d1841)) (q (w 0x1346194371809a 0x1d660268b9c8e9f 0x270a3b8c04d16a1 0x13456a4789809a) (w 0x1f3e0268a328f2b 0xd523f9c04d16fd 0x27340ca404d809a 0x2bbc15a80fb0f86))) (q (q (w 0x6721aac40b088e 0x40c3e7419d8bea 0x1fe657e82308fef 0x200649c838711f5) (w 0x2282401c33f0701 0x77212dc25b1156 0xc1c4214807871e 0x20ee4fc88a49047)) (q (w 0x21063c386b118b1 0x1b84358822f18b9 0x21142fa82750db2 0x2fc43394847947e) (w 0xcac43848558c82 0x216608881031206 0x210442fc29b0035 0x1abc5de48658b5a)))))) (q (q (q (q (q (w 0x240a433c6d90cde 0xaec18387e909e6 0x1a4c2df831910b2 0x1abc27b85a10dba) (w 0x9fc00d44f38ebe 0x146c432861d0fd3 0x13cc1df8451088e 0x200449589290792)) (q (w 0x2352432c8a51266 0xc1c23b890300f2 0x1a4c1e083190576 0x15e435784f30dba) (w 0x21945b784470fca 0x167c0d4892b114a 0x24cc2fb85d70c3e 0x219640088670bd6))) (q (q (w 0x13dc36e880f0d25 0x1f84432480f8d5e 0xea423c801108e 0x7440e685f507ae) (w 0x1f9428c403b8c3e 0x5341aa4865944e 0x45c5084355914a 0x6c164809703ba)) (q (w 0x296c18584bd0a3a 0x22940a687530e6e 0xb2603c888b0352 0x11d4164811f0135) (w 0x26e4cf84570b3e 0x111c577819f06a9 0x6a401d888b0136 0x211c020859f133e)))) (q (q (q (w 0x27ba01dc92d1002 0x11843ce875f15ea 0x454479409b8816 0x22944078843000a) (w 0x1a4c279830706b2 0x2c3427f84f70c3a 0x1b642eb89330dba 0xf2404d841b0d5e)) (q (w 0x1b645c189330bae 0x24a43578b4f1256 0x12842ce8a450736 0xec23d84ad0966) (w 0x28c4201403b9002 0x8bc13a88f0822b 0x47e2568a3f108a 0x67e014801f0811))) (q (q (w 0x1b6437086b1023d 0x200401d8afd0bea 0x1ab453186d88077 0xb2600489d8823f) (w 0xd5625386670275 0x1cdc1acca5b0615 0x104c2c2895a8737 0xfbc16484388837)) (q (w 0x2d72164c47708ea 0x15e2279c1951096 0x1f40cc45798a36 0x1e76146801a8b0b) (w 0xcea407c97b08c9 0x484545484585e2 0xc5c1c582d48243 0x11f41a142d58dba))))) (q (q (q (q (w 0x211e5358464862f 0x65a2fec8210bf9 0x1ae45ef48218296 0x1eec13a8b3e90cf) (w 0x21b63208a5e84eb 0x14ac2a289fd06f9 0x273428947098e12 0x30c243ac19b10e7)) (q (w 0x14f4149487d8112 0x224e0d88870911b 0x11e244bca3b08cd 0x1a6449e47218e42) (w 0x2dec51d82169137 0x227e262820e842f 0x2882450c1150335 0x26c2d748a78292))) (q (q (w 0x22a62588a3c8137 0x22ae15f814b16cd 0x114a458c2bf16cd 0x2fd436e48b7898a) (w 0x176e24585da9173 0x6a45eca091175 0x2c7c22948cf853e 0x23562d18aa691a7)) (q (w 0x188405c828107a1 0xfea46ec42d0496 0x49401d88e98cf2 0x148a479c31500ee) (w 0x11dc43883c10206 0x71405c81d7114a 0x24b425089f70076 0x1dc47985f515fa)))) (q (q (q (w 0xf3a0e2c125062a 0x27dc45281dd10b2 0x111c1df84ff0c3e 0x2bf449683c10a46) (w 0x23cc2fa8b6f0816 0x19e467d84a11256 0x49403b83150076 0x21c40828b1c879f)) (q (w 0xf0429183cf16fa 0x2dbc57e840b125a 0x128401d867919f6 0x24ac47985f5062a) (w 0x22fa1e7c12500ee 0x16bc04f82b307a2 0x49401d867919f6 0x222242cc31500ee))) (q (q (w 0x19943a989030716 0x216445286658582 0x7141e7847700f2 0x187c2fb89f70352) (w 0x27342238a230872 0x2dbc205833d0f86 0x131433c8cfb0942 0x17d457e892d0076)) (q (w 0xc5403b892b11e6 0x199449641c5824a 0x19940d088a48ccb 0x187c4fb81a900f2) (w 0x1dc47985f515fa 0x302332c125062a 0x11dc41f83cf0046 0x71433982790cca))))))) (q (q (q (q (q (q (w 0x131419e87c3139a 0x2dbc496840b1446 0x23cc2fa861f15fa 0xec33c84a119f6) (w 0x24ac18a8077024a 0x71622384368047 0x44443881c31149 0x185a1e7c315020a)) (q (w 0x19e467d85af08a2 0xc5403b81250076 0x240c5df88708ccb 0x5fc5688403025e) (w 0x1ef43998725145e 0x4cc1b483f30f86 0x131449e888b029e 0xc5403b81250076))) (q (q (w 0x93400d412f925a 0xefc27e812f122a 0x167c0d481c50cca 0x33ec49983c90b5e) (w 0x274401189290cf2 0x1dc092803b1256 0x1a5c3fe417f862a 0x2ae41288915025e)) (q (w 0x148c201840b0f62 0x24b426281a9079e 0xc5403b81250076 0xefc2288830849b) (w 0xe2c48a812f09fa 0x27440bf824d1206 0xf242d7859f0352 0xec33c8cfb1266)))) (q (q (q (w 0x24a403b8125062a 0x2bf2097c92b0046 0xec33c812f0126 0x4be03b8125062a) (w 0x19e409780930c3d 0x1dc09283150076 0x131446a8934825f 0x175c2fa8afd125a)) (q (w 0x8c494892b166a 0xec33c8cfb1266 0x4bc03b8125062a 0x16bc5c1813a825f) (w 0x19e467d8afd09fa 0x129c01180770076 0x4940978a45095a 0x2bf4496417f862a))) (q (q (w 0x16fc3f387a1132e 0x17ac49983c90b46 0x24ac03b803b0bae 0x12b423d80231252) (w 0x24d418a8125025e 0x42c097424d82fe 0xcf2085c315024a 0x265c128c79b14b6)) (q (w 0x42c49684c50826 0xc5403b81250076 0x11ec01189291256 0x42e0bf8935025e) (w 0x42c1e48bdb1265 0x12b40bf85b1049a 0x49401d8679025e 0x24a4495831500ee))))) (q (q (q (q (w 0x211c2c240238046 0x33ec3fd410b80fa 0x8c04984a1148a 0x1dc18a803b0cf2) (w 0x13dc650412f824a 0x8c18a812f0b3e 0x30402b827882ff 0x267c50840c188ea)) (q (w 0x19e40498cfb0ff2 0x1dc18a81250076 0x1a4126c12f0046 0xfec2fb8121064a) (w 0x33ec3fc8865167a 0x147409a817f03ba 0x13f436e859f09ee 0x8c049812f0c3e))) (q (q (w 0x49403b803b0cf2 0xa8c5794069862a 0x7f45b8801b00ea 0x5fc0ee80690676) (w 0x147436e8135167a 0x167c1de84f709fa 0x21941fd85f70c3e 0x8c0498cfb0ff2)) (q (w 0x49403b803b0cf2 0x772034c315025e 0x7f41988aa1013e 0xa6c05041218172) (w 0x48419d800d16fa 0x29d40ee41218172 0xbd40fe82b3013e 0x27e05c86dd0d82)))) (q (q (q (w 0x5fe195839303b9 0xfc126809f0242 0xefc22384750172 0x187c57e80690af2) (w 0x33ec3fc899f0b3e 0x24c09783fb0bee 0xc5401d86790046 0x33fa01fc12500ee)) (q (w 0xacc28e81fd026a 0x25404b84e903ba 0x11d405c803f0012 0x1a41df8579088e) (w 0x2bf41fd87f90bee 0x4bc2cf861f19f6 0xec33c80230126 0x8e18a812500ee))) (q (q (w 0x2ddc01dc85f11e1 0x299437086dd0bee 0x3274590403f8046 0x1f2424c818f07ae) (w 0x267c2ab85691442 0x1a60118a730942 0x155c08f87c91441 0x1b645bb88f080ef)) (q (w 0x277c2fa80938c96 0x2fd447840958046 0x8bc04a83bf0c92 0x1a401f802300ee) (w 0x192433786d709ce 0x1dc1178095077e 0x1a401f801d0046 0x19cc2fa8bdc807f)))))) (q (q (q (q (q (w 0x1a400e803f0cea 0x174508403f8046 0x39c4cf847708e2 0x24ba03bc5190a42) (w 0x5ec03b409f8232 0x27c027c04f013e 0x14da01fc023007e 0x2a6203bc3bb0272)) (q (w 0x23c428c874708d2 0x18f45fa84f70df6 0x8c35c86dd161a 0xe5a090c07700d2) (w 0xbc19d828d1896 0x147428c830f08da 0xdbc3a386d909ee 0xbb4478826f04e6))) (q (q (w 0x1a435c8b0d0dba 0x49601f802300ee 0x240c2d183991675 0x4be49989351272) (w 0x2dc455680a10591 0x199c1c78a3d11e2 0x245437d8727071a 0x175c5868023025e)) (q (w 0x3ec36e83190db2 0x14645d783c1061e 0x1aa409284f70a3a 0x219c36e81210b5a) (w 0xef403b80690d72 0xfe011803f0776 0xdb437d836f11e1 0xe8448a40698046)))) (q (q (q (w 0x1d1c37d868b06c2 0xf441598177157e 0x68414288a50142 0x17e4205807900ba) (w 0x19bc51384770892 0x15b46558ad3195e 0x27dc0d484a11442 0x29cc29b8557125a)) (q (w 0x1e1c49c40778046 0x1b342df85a30243 0x1ef44df8a2f04d2 0x24cc44581330f7e) (w 0x15942b689351276 0xf642d683c1125a 0x28842b485571642 0x14dc53984a10046))) (q (q (w 0x1314090412591da 0x49449685ad11da 0x155c59083d90aca 0x12840118a210ad2) (w 0x2452090c53714e6 0xfc090812582f2 0x8c03b863d0de6 0x341c00e40778a6e)) (q (w 0xe3412b41218cda 0x4be136806304b2 0xada090c1210045 0x1dc097812104fe) (w 0x8c50c809e8243 0x8c35c89e8825f 0xc04b8ac8826b 0x1a209cc25504b2))))) (q (q (q (q (w 0x2e0c0bbc6710bee 0x1ae401f81350272 0x8c090801d10ce 0x2dba097c077025e) (w 0x18c32485f50872 0x4d659f86730cea 0x1da09cc33903b9 0x13144f5418f8db2)) (q (w 0x8c372824d9256 0x6461342558232 0xcfc2e285e90806 0x205440b8419137e) (w 0x260c2d186810b2a 0x24fc4be896b130a 0x2e6a00cc95d11be 0x1a0428488150cb2))) (q (q (w 0x6449a89330b46 0x24e40c7869704aa 0x7b41f880c914ce 0xf045da8b6f107e) (w 0x1b140318b210872 0x4d404f8569047a 0xfc03b8121025e 0xbb443b40198046)) (q (w 0x20e459040c98dba 0x27c2b48019031f 0x8c090812f026a 0x27a200cc077007e) (w 0x17ec43b81410dae 0x9400f8aad01f2 0x29e40ee8005033e 0x8c23b82890342)))) (q (q (q (w 0xb6c0ee40f980ee 0x70c1c9833a8243 0x4860fc82490242 0x21dc1298339100d) (w 0x4e443b41218242 0x1aec0908247072a 0x3e41ff86d90dc2 0x167c03180771442)) (q (w 0x3e601185650ada 0x48619c833110ed 0x3e604f80f90031 0x3e2064cb0d0191) (w 0x3e6011809f1432 0x27a4097c0c90df5 0xefc3dd8542826b 0x4d209cc9df003a))) (q (q (w 0xfc03b81390d72 0x6401180f90c7a 0x3e633686d88033 0x4d649c88b11205) (w 0x2d1c09a82c71179 0x6c1ca8391110a 0x3184591875f0632 0x24b401f892b0d8a)) (q (w 0x1ae40bb89150b5a 0x1ae407c88670046 0x12740118497077e 0x1ae45c184a100ee) (w 0x1dc24e8497077e 0x8643ce40f98046 0x19b41838823000a 0x1b64349846b00d2)))))))) (q (q (q (q (q (q (q (w 0x187427b8b2319ba 0x3e455f863d0b5e 0x125c1df86b910ce 0x6403b8023093a) (w 0x19242fa8a5080d3 0x2fb43398b3f0cea 0x1d1c17688f081f3 0x19a437a41358046)) (q (w 0x24c337413981f2 0x8c01f81350272 0x24e03b806914f6 0x288409ac19d13bd) (w 0x24e01180770126 0x10e20a0c6690dc1 0x16bc5118abf088e 0x5044ef87bb16de))) (q (q (w 0x1a407c80930e96 0x6403b803f0046 0x1b844c78b2080d3 0x1a404f856900ee) (w 0x2f842d740938046 0x24c32286191442 0x1d2c034809f0032 0x288200cc02300ee)) (q (w 0x1dc00c88f11816 0xe4034809f0046 0x6a00cc02300ee 0x24e4291840b1602) (w 0x102453381050782 0x8d411b81dd10e2 0x15b42cf80770672 0x24b401f892b0032)))) (q (q (q (w 0x1a404f80231442 0xcc43f081dc8127 0x1dc481809311e2 0x8c00c856d0b3e) (w 0x23c2049c069013e 0x1dc04983250652 0x5fc03b40938032 0x8c2b680190b3e)) (q (w 0x24e20a0c069013e 0xc2c25e824d13e2 0x1cdc5b38a5b0576 0x70c45286f1029a) (w 0x222c0a089030676 0xfc372892b125a 0x8c2b6811900ee 0x1a404f859f0352))) (q (q (w 0x7e40fe80190632 0x159401140198126 0x6424d8495077e 0x28f200cc069013e) (w 0x29ec370403f826a 0x24e01f802280d3 0x8c0498557013d 0x2ddc19886e2826b)) (q (w 0x1dc09a80188283 0x1de142801a8033 0x6425284a3013d 0x27c0498a72826b) (w 0x5de151801a8127 0x8c09a809301f2 0x24e539809f0032 0xaa44788b771171))))) (q (q (q (q (w 0x303c09a80230ce6 0x5fe5398019013e 0x2e9456e8361072d 0x14740488089011e) (w 0x19a419282e50182 0x1b7455686a509ee 0x23c459083bf0db2 0x192431e86f90de6)) (q (w 0xfc630817f0c96 0x4d40118093012a 0x29cc00c809f181e 0x32ac05c8476811f) (w 0x2b0400d40938ce6 0x2c841ff8565012b 0x280404985690c7a 0x4d40478a210aae))) (q (q (w 0x2682049c0230032 0x1ab43a58c3d059a 0xc2c25e82551272 0x24ac58d873714b6) (w 0x21c449685370046 0x23c2b2804e8173 0xeca027c0930046 0x1ab45338b0d0be2)) (q (w 0x169c12a840b1272 0x2e408189150cb6 0x22940a6804f1256 0x178c0ef81a910e2) (w 0xefc445892d0b3e 0x15a42b680930a6e 0x8c04785570aca 0x24a400cc1350032)))) (q (q (q (w 0x23e15488f0809f 0x24e135826506a1 0x1ec2060c3951149 0x53426283d506b2) (w 0x6ac55987f6826b 0x642f185f110e2 0x15b4280818d0a6e 0x299c5108023013e)) (q (w 0x222c0a681351272 0x27c29b80230ada 0x10d44e28462826b 0xf2c1e18a2f13fe) (w 0x66408587390e76 0x15b4445410b80fa 0x2174245810b035a 0x24c404f8023026a))) (q (q (w 0x2882085c9371192 0x1f410b8933180e 0x24e449b809f0916 0x40c438832b0e96) (w 0x8c08581111206 0x178c51041358a6e 0x21c409a885d02ff 0x27c011810b0206)) (q (w 0x16842df89328217 0x1d2c609865d014a 0x24d449c808108ca 0x2d0c3a189c50a0a) (w 0x2bd44ff89230c9e 0x1ce439d891514b6 0x40c52c80b90e6e 0xfc42f188710356)))))) (q (q (q (q (q (w 0x4643728a210aca 0x24dc46489310a6e 0x42c2808541031a 0x27c2b6888b029a) (w 0x14141cd40a58046 0x6b40a685db0ea6 0x217403e856d1116 0x27c011810b014a)) (q (w 0x1ecc48140a5926e 0x1f0c4e686310173 0x24d2085c14d0616 0x1cdc52d85810276) (w 0x12f428e80fb032a 0x1bcc2f188710216 0x6a42ed86d910ba 0x167c1e083ff029a))) (q (q (w 0x1fac64a888b0b5e 0x15a42b68041199a 0x640118a210aca 0x24ac2a08937013e) (w 0x27aa04fc537014a 0x8c04f86e50232 0x118204fc01b0182 0x2961e484c504a2)) (q (w 0x2882060c68d0db1 0x2fd4371410b9402 0x27a08cc02316ee 0x52408c803b119e) (w 0x217c657403b8c7a 0x19bc6558576826b 0x27c2fa8aea833b 0x2914337419f94e6)))) (q (q (q (w 0x28842ce8aa48343 0x2a940ed41c38aae 0x28842ce89eb0082 0x229400c86e50aae) (w 0x42c0d485910fc2 0x1f4011809f14e6 0x7343f088a510ba 0x8c04f810b03ae)) (q (w 0xffc04a41df94e6 0x288402081dd192a 0x642ab85650ada 0x27c539810b0fc2) (w 0x222a04ac1df0046 0x40c43881df839a 0x6a453981990ea6 0x16845078932842f))) (q (q (w 0x311c6148ad70bae 0x159400c863d0386 0x85c39c8af50ad2 0x2544958557125a) (w 0x8c04f8a730216 0x24b40ed87e1114a 0x1f8445285570ada 0x27c539810b0352)) (q (w 0x2d0c06d41c38046 0x155c0818935125a 0x75c151887117da 0x1f400d885d0966) (w 0x6a404a892b0386 0x8c53988a50216 0x4ba04ac7e1013e 0x4be31e861d1406))))) (q (q (q (q (w 0x4bc61485d70135 0x26e43386b912ee 0x104c34780a51271 0xf2404d89350b5a) (w 0x1ae443384f71266 0x8c23d844b0956 0xa8c49680950032 0x1a1449c409b813e)) (q (w 0x16b41df84f70d1e 0x175c2fa86f3126a 0x146c3398bed1266 0x8c04d8b3f0cea) (w 0x27c151892d012a 0x229403e801b10ba 0x19240cf409b8fc2 0x2cfc33a86730d1a))) (q (q (w 0x25404f80190046 0x12ac43387fa814b 0x217415180a50962 0x2294495807d0036) (w 0x1f8404f80190046 0x68204dc09b012a 0x28842fa86d90de6 0x8c04d80a58aca)) (q (w 0x19d204dc095013e 0x28f4255812f8bea 0x6c42e82a30ab6 0x8c04d88a500fa) (w 0x26e04a87e1013e 0x157c2ad83a5077d 0x67e0118095013e 0xa7c14d811911e1)))) (q (q (q (w 0x46604a809f0cd6 0x25404f85f50ce1 0x68408c801a8343 0x17d40cf86d90de6) (w 0x155c2af855b077e 0x4660118095013e 0x16c20cfcc1f125d 0x17dc5338bcf19ba)) (q (w 0x1b8466682e88343 0x6842fb8a670462 0x118c20d892c8387 0x11ec0cc873b13fe) (w 0x8bc19c867704b6 0x337458686e10de6 0x282441485f70136 0x70c0d087e103f2))) (q (q (w 0x6404f80950232 0x2d040cf40198046 0x6404a87e1013e 0x8c00c81a90216) (w 0x42c0114019813e 0x19d20e1c1a9013e 0x17d42588141011e 0x25404f802318c2)) (q (w 0x67c20088850032 0x222a047c7e10386 0x2520a0c92d029a 0x2a6406441c38db2) (w 0xad437d840b0c3a 0x1cdc49a8a5b0c7a 0x31840a081970246 0x27c01181c30bea))))))) (q (q (q (q (q (q (w 0x2294047809b012a 0x32608c892d0fc2 0x50441381231269 0x26c04f8c61077e) (w 0x24b43f088a5011e 0x1aec47886b90232 0x6401180950192 0x17d401d80228033)) (q (w 0xee04f80950032 0x1314495819d1929 0x344449985a30a92 0x1bcc35c8697071a) (w 0x642fa89390dee 0x32435685b1013e 0x245420980950046 0xec49a812302b2))) (q (q (w 0x1f84452809b011e 0x275a00cc119125a 0x6201dc15911a6 0x8c04f8095014a) (w 0xa6c4754019809e 0x684466864b14be 0xefa011cbdf0d76 0x1eec5858649040e)) (q (w 0x1aec011801d04ea 0x8e5ef88670342 0xc9c2fb864b11e1 0xc9c2fb88f0809f) (w 0x13e027867310be 0x12ba047c85f0ce5 0x28240d582c900f2 0x147407d87e10032)))) (q (q (q (w 0xfc63084f701f2 0x1aec36e832503fa 0x17d432483bf0cd2 0xc9c0278aad0c7a) (w 0x28f409c899f17ea 0x13c35d86dd05da 0x100a01fc3270bea 0x8c01f404f898a)) (q (w 0x642e8892e8047 0x1294250847b110a 0x13cc48d40238046 0x18f42bb403f8ee2) (w 0x26e3f08022812b 0x27e30b84450275 0x29634183410a29 0x173204dc09b1251))) (q (q (w 0x16fa064cbdb07fa 0xcfc20140f9878e 0x66c28684668233 0x202c28f41238f42) (w 0x66c22f84028273 0x1294339414188a6 0x70e500861e833b 0x60c0edc0250279)) (q (w 0x60e01880c7018a 0x85e36c88450dc1 0x2e3211acacf0a8d 0x8de31287030a1e) (w 0x11d423b84210eb9 0x12441a142499396 0x94633f8452849b 0x9560fe86bb0ca1))))) (q (q (q (q (w 0x28842b285ed12e1 0x9960e681c284af 0x1392136c7a10a89 0x3ae27b854f01d6) (w 0x220c59d86cb0ff9 0x28bc3e1876b0222 0x9be26287bd0682 0x34c276804b0f01)) (q (w 0x1ee439581331246 0x151439181970026 0x1f041fb814b0ace 0x2f2449942798ba2) (w 0x4c11f8ab4850b 0x159c0cb83510092 0x147c3b985450e46 0x1494294878a8567))) (q (q (w 0xb1e38285d0856f 0xf24164c8030a89 0xb6e34c8638859b 0x147a174c3af0b7d) (w 0x8d430742ed8032 0xbd6631892e846b 0xc1e0fc864b151d 0x1512185c2bf0a95)) (q (w 0x184c12c430f8e06 0x966146806304e2 0xe0420184ed09a1 0x11dc0178258862b) (w 0x2445af819d08ea 0xbe25283910546 0x966218824f0c41 0x2fba029c05300e9)))) (q (q (q (w 0x1d5c1224325885a 0xc9e08087f2848b 0x2652194c1c9148d 0x5940c54339885a) (w 0xcee4e58ae682cb 0xb021acc1d5018d 0x276a08ac111022a 0x168c05243618536)) (q (w 0xdb624380b6814b 0x13a078c0f10869 0x21cc4eb404f8792 0x91e123801a871f) (w 0x11921c9cbcd04e9 0x4141c043958916 0x11e42228476820b 0xe6e51785148733))) (q (q (w 0x24b21d0c09108ed 0x24cc49589390fbe 0x29449c43a5926a 0x29600c89351266) (w 0xa4a1d9c2130381 0x22c00d43c78a56 0xf4604e801a879f 0xe9a1f9c5630801)) (q (w 0x21721fdc2ab0666 0x106644588a5035a 0x26a20dc6ad0d1d 0x206400c409b855a) (w 0x10d609682f48843 0x9320eac1d507f5 0x75c5dc424d8e16 0xc461888a8287f7)))))) (q (q (q (q (q (w 0x1d52223c3bb0ff5 0x7240c1445f83ca 0x7261dd833a8307 0xb6a19dc7030eb1) (w 0x12841aa42db8e02 0x118e2d288ec86ab 0x1196199832d000d 0x196a234c6890a31)) (q (w 0x214349446d898a 0x56e357815a810b 0x12660dc896310f1 0x22bc537888d1175) (w 0x139e2f786d4894f 0x27c33982330cdd 0x247204fc84d0c7e 0x25944858879064e))) (q (q (w 0x2de41294233915e 0x1384168869489e7 0x21742c3891485a3 0x229400c892d1252) (w 0xd8614f83608a13 0x2c1a134c3c904d1 0x1cfc310450d942e 0x25bc00d451b8c2e)) (q (w 0x14de3f0819e8a47 0x23b20ddc1bb125d 0x121c49445438222 0x2a644d24549926e) (w 0x1ac4131454f8c8a 0x5922afc51b04c7 0x172416a416581de 0x47419585210a3a)))) (q (q (q (w 0xe1c0bf81aa85ab 0xe1c20c432b8ada 0xcae00d856d0656 0x15e62a389ff08cd) (w 0x4f22c3c62511b1 0x2222177c14305de 0x2d2448d814d168e 0x14e02980c4829b)) (q (w 0x48a2cac5f11441 0x308c48441238e46 0x86e3e6821a8b3b 0x2aca0c0c29f0301) (w 0x18220b6c3c102da 0x24d42098547159e 0x4ca2d3c019125a 0x4ce26283d514ba))) (q (q (w 0x18222e4caf10081 0x1702220c43d0882 0x2cfa113c227043e 0x4ba2e6ca5f089a) (w 0x1b72097c3bf003a 0x1abc26c869306b6 0x10b424e801d096e 0x12762d58c7a86b7)) (q (w 0x165a04fccc7013d 0x2cec06d44b78a56 0xa4a06dc1010ed6 0x14f400c80db0fa6) (w 0x10d428189031276 0x36e00d88710b22 0x10d608b811b1421 0x119a144c2890035))))) (q (q (q (q (w 0x23e42bc45038f42 0x26400d453d8032 0x27141cd84028133 0x9b45bd8467090a) (w 0x2acc1c889030222 0x22c04e885d1252 0x6403c892b0036 0x24cc00888c91262)) (q (w 0x2294013802911ee 0xa42c6892d0132 0x2dec4c6892a8117 0x2760cb873b13fe) (w 0x2172242c4dd156d 0x1e404e8489079e 0x24a44998099114a 0x9c01488f70116))) (q (q (w 0x225c134409d87a2 0x15e63cb82b7083e 0x15e423e826d16f5 0xe2c48a853502aa) (w 0x24c400c81151206 0xa4a2bcc8c9124e 0x27343e381990a0e 0x102c23387a314aa)) (q (w 0x51c2bc84bd0aa2 0x643018079013a 0x150404c88a50022 0x2acc49489331256) (w 0xa447b808b090a 0x14f204ec3d1004e 0x1e42a884678816 0xe6c1344579890a)))) (q (q (q (w 0x15640ba439b8032 0x51c58489030716 0x24cc1cd84bd0af2 0x24bc242892b114a) (w 0x175c3a482e88737 0xfdc57e84091486 0x27fc5bd847b087a 0x1ce439d8a3715ea)) (q (w 0x13b42bc8199028e 0x19e403c84bd0a0e 0x7c49389310c06 0x24bc499892b114a) (w 0x1214559809d0736 0x26404583d11252 0xba6013802911ee 0xe6e28989cd1041))) (q (q (w 0xe2c48a85591116 0x24bc17481151206 0x1e41e88ab3013a 0x24ac04c88a50032) (w 0xa447b808b090a 0xe7c0d54027804e 0xa60d485530ab2 0x9c01483cf1109)) (q (w 0x9400f80990116 0x59c508401f800a 0x1e429e402780b2 0x15442058adb1252) (w 0x6a013c01f004e 0x454442808b810e 0x229455980b900f2 0x6a04cc5bb0a02))))))))) (q (q (q (q (q (q (q (q (w 0x156404c809d812e 0x9c25e84e31422 0x16ec2808ae3003e 0x27fc21e8b7a804f) (w 0x208451b873b083e 0xdc57e40998296 0x1064200802905d3 0x21c438c87970132)) (q (w 0x3ec0818109021e 0x2324493814b1142 0xa644588a50a82 0x6ac04cc5e315f9) (w 0x4541e7c4190802 0xa448a838b1206 0x12f404e89291566 0x24021805d0aa2))) (q (q (w 0x2b8c452860300f2 0xa601385bb0a02 0x2b6c2a884671251 0x1e40148a1109c6) (w 0xa62dd8501003e 0xf4648a80190735 0x10040d582e90279 0x1e405183d10352)) (q (w 0x2bf2051c88b114a 0x10040d5850d0f6a 0x2454051839b0352 0x28440b880dd01c6) (w 0x9c445802900b2 0x229400f801900f2 0x1dac289402795c6 0xaec0888201060a)))) (q (q (q (w 0x2b6c34a890311ea 0x2844271849d0f3e 0x9c49985ab157a 0x229400f80190a02) (w 0x15640d5402795c6 0x17421a84af033e 0x1e45728af101f6 0x24ac57188a50032)) (q (w 0x38c5724019804e 0x7c00c80591422 0x6a00cc0271256 0x994449401f8122) (w 0x9bc327402790ba 0x10c43634029898a 0x37604a89ec8147 0xeec562825d02e9))) (q (q (w 0x13140ac845282e3 0x25fc582895682eb 0x9be2dc85b312ce 0x2c4a174c01d0891) (w 0x1b1c00d4127824e 0xf4612c801a8737 0x102621880630c39 0x107e07380e315b5)) (q (w 0x1094035806300c9 0x452032c08915f2 0x1002035c3c100f2 0x4560d484191772) (w 0xefc1fe846917cd 0x299c1df867b164e 0x17ac2e68b4f17be 0x287458588328893))))) (q (q (q (q (w 0x147404286dc88cf 0xefc042c4d50d5e 0x19cc5ec825288d3 0x2ea4211863f10aa) (w 0x17dc0344485892e 0xae61dd82b880d3 0x146224ec1011095 0x6fc1df4501903e)) (q (w 0x14642e386e6837f 0x14342e382d08a1b 0x7445dd450d8a32 0x14f6192894e83a3) (w 0x412163c487058d 0x52404a41058a62 0x131c0848140812b 0x25604a8bec8283))) (q (q (w 0x1a4218ac7ad0629 0x13dc349453186d2 0x9b44cb457989fa 0x16362ca8a6684db) (w 0x176e03e880f0b09 0x2d7a2f1c81910e1 0x23dc40045e98546 0x164c4e284608bdf)) (q (w 0xf2416684030a52 0x17de2a2833f0f42 0x200223ec47d06f9 0x1f1c25345fb8eca) (w 0xe045848a3510d2 0x63e2ab818e8703 0x11d2253c1010bc5 0x1a5440045e38942)))) (q (q (q (w 0xeec1ff82e88c1f 0x32bc2bb42e98bfe 0x2b5c40045778ce6 0x18c603e8b548bff) (w 0x63a1d4c3a91001 0x26420c418f8ad2 0x214449646398356 0x10640bf893d079e)) (q (w 0x108444584010356 0x1926259859e879f 0x296c0af80991259 0x143c28f88350ee6) (w 0x10640bf893d1002 0x108444584010356 0x162423343cf879e 0xf3c092458984ea))) (q (q (w 0xa6414e88f08ca3 0x196e198882a8cb3 0x5021e7c3cf1229 0xa1449b414182a6) (w 0x16f435b8b30850b 0x21e0438b748cbb 0x98a332ca4f1001 0x137440042638b56)) (q (w 0xb2e165880089bb 0x2002333c6b51001 0x16ac40046698d26 0x16c633c85b08b57) (w 0xa4a274c67909d1 0x1acc40042938842 0x19de21086d28cdb 0x200233dc4210d9d)))))) (q (q (q (q (q (w 0x136440044d589aa 0x136e26d880089b3 0x2002271c4e31001 0x108432f44e189c2) (w 0x19fe21086e88cbf 0x1982340c4210ddd 0x108437546618842 0xd0e21083428d0b)) (q (w 0x1bb21bec42106f9 0x1abc40046898842 0x12be21084ae8d17 0x26b22d7c6790b5d) (w 0x19e458c468f8842 0x1a5621087c08d27 0x2002352cb031001 0x108427a46a99806))) (q (q (w 0x1ab621087a489eb 0x2002357c4210ecd 0x19e464a45bd8b7a 0x1ace65288008d63) (w 0x143a35ac9ab1001 0x1084288450f8842 0x144e21085128a23 0x147a28ac4210a29)) (q (w 0x10842a2451f8842 0x151e21085468a8b 0x133a35bc42114ad 0x10842a544cf8842) (w 0x1b063af88008a97 0x159a366c8571001 0x10840af45678842 0x14ee210853a82bf)))) (q (q (q (w 0x2002367c67919f5 0x19e43f5435f86be 0xc36210830c8da7 0x333236bc6790f4d) (w 0x1e1c40046e38cf2 0x1bae33c87c88dd3 0x20021fac42107e9 0xf440046ed8eea)) (q (w 0x165e2108596807b 0xfaa377c72f1001 0x10842cc43eb8842 0x1bc652688008b33) (w 0x200237acac31001 0x10842e846f78eb6 0x179e33c85e68ba3 0x2002189c3131001))) (q (q (w 0x19e435f47019802 0x1c0e3b188008d7f 0x20021a9c42106a5 0x108437f470595ca) (w 0x1c2e3a588008dff 0x2002393cbc51001 0xe8c400472f97d6 0x82e10588008747)) (q (w 0x15f238ec4210e39 0x1084395457d8842 0xdc621083708e57 0xb62399c4210e9d) (w 0x2cc440042d98cf2 0x1cee33c8c568e73 0x103a39fc4210f11 0xb3c400440f8842))))) (q (q (q (q (w 0x1d0e3cf8800859f 0x1fca3a0c6790e81 0x108402647498842 0x7de0fb8800809b) (w 0x2b1a3a5cc6f1001 0x104400474f8cf2 0x1b9e37388008083 0x20023a9cc2d1001)) (q (w 0x108410741d983b2 0x20042108850841f 0x1c633c80708eab 0x227a18bc421062d) (w 0x317440047578842 0x1d6e42088008eb3 0x200220dc41b1001 0x47c400475d94ce))) (q (q (w 0xc2e210830a823f 0xc9a159c4210565 0x23f440043278842 0xb3621082cc8ebf) (w 0x9e211ac4210469 0x10841e342798842 0x1d8e2108874878f 0x2002164c4210591)) (q (w 0x19e41d247658fde 0x29633c80a4874b 0x4e21c9c3931001 0x56c40041398842) (w 0x135e26b880082b7 0x20022a7c54f1001 0x1724400421b8436 0xe3e210838e8b93)))) (q (q (q (w 0x8ca3b3c7cd1001 0xd6c40042338842 0xb46168880086b7 0x20020b6c16d1001) (w 0x64400455f8abe 0x6fe0df88008033 0x2002137c67904dd 0x23bc4004085810a)) (q (w 0x112622488008cf3 0x200215cc2b91001 0x108425b450d8a1a 0x15e62bc8800896f) (w 0x2002136c42104d9 0x10842fb458d8b1a 0x1086210847c8bef 0x2002234c4691001))) (q (q (w 0x30d4400447d8b12 0x197632e88008b13 0x2b62131c2631001 0x24cc49689290b46) (w 0xda437f83508ee3 0xa640054351829e 0x168c5cd429d853a 0x1e455743698a8e)) (q (w 0x240c15f80a48a8f 0x1dd615f84f48dff 0x1e0644a81af1169 0x2c3a3c3c0810335) (w 0x15143dc89fd0902 0x1e2643f89028903 0xf561ea8a2f0a29 0x19a23cbc04b116d))))))) (q (q (q (q (q (q (w 0x6a45dd479b81d2 0x1e8e01b861e8f3f 0x20da3d2c2bb0cd1 0x156402041d383a6) (w 0x1eb60e688368f4f 0x4d651e864b0269 0x68a258c4b115d9 0x1ec609a85e706fe)) (q (w 0x31843dac7e10801 0x6a4085873b0f62 0x7f41b786be8e77 0x192c153857686df) (w 0x15de3f08884854f 0x20342ba46bf854e 0x2ffc4aa801a8aeb 0x4d435f82a90aea))) (q (q (w 0x1cec32586fb0cda 0x192c37d866d188a 0x19422bac73b0352 0xdfc1bc86bf8fc2) (w 0x6a408545758aea 0x15d415687b48217 0x31842fa84b08e77 0xab439d85770c96)) (q (w 0x2d5a085c10b0aea 0x12c60fc8a5f0536 0xa9a221c85f0885 0x15f445142a786f2) (w 0x222448d891d16e6 0xa9c092437991da 0x1bec34b86fe824b 0x1ccc11e8363157e)))) (q (q (q (w 0xbe4496814f0616 0x16bc09a82a70c96 0xa9c221888b024a 0x1a5c64184b0824b) (w 0x53e32586fb0bce 0x11ec2e88a21125d 0x53c1398747195e 0x42c32582f9057e)) (q (w 0xa9c28a8341024a 0x37425681a2829f 0x17ac3dd82770b62 0x245206ec64b0962) (w 0x192c153836f029e 0x4d4221812501ba 0x11ec2e840dd85f2 0x11ec08585d0824b))) (q (q (w 0xa9c497864b0ce6 0x1f1c1a1410b90be 0x47c12b8306826b 0x37642f80dd0216) (w 0x13fc09f8b5b187d 0x53e31a86808217 0xdc0d48bf51059 0x24a435b89348347)) (q (w 0x1314165866884af 0x18f43798257097a 0x23b42b1892d0346 0x22146308037063e) (w 0x19d20d1c19f0352 0x62c38782e9016a 0x238c177884901c6 0x192c37c8439001a))))) (q (q (q (q (w 0x158c00480050c7a 0xc7c077856f0956 0x31846178571006e 0x239c5fa800c816b) (w 0x67433789df0552 0x6a461780b517f2 0x15bc44284ab18c2 0x2d60d1819f01de)) (q (w 0x676154806d018d 0x3415785f90ce9 0x12ac01b80b5033a 0x6a4442819f18c2) (w 0x2a406240b58ade 0x32b42fc840705d2 0x25463084ab17f6 0x2400282b1070e))) (q (q (w 0x320cec37b055a 0x68e09f832d0666 0x1cc077818b01c6 0xdec2ba819d0ec2) (w 0x158c2b880b5055a 0x1ce00481a90ade 0x12ac1df803706b1 0xa433440b58562)) (q (w 0x223c1c188890053 0x141e9811701ce 0x62e15688990012 0x22440c580f30345) (w 0x1d405a84fd0ab6 0xac4331418b8012 0xe0c0148378833b 0x68c1e9811711da)))) (q (q (q (w 0x13f42ad896512f2 0x2d40d780f309ee 0x1d400284990316 0x240d48791033a) (w 0xe143c482ad0aea 0x19a2014c0730802 0xe0c1bc852b0266 0x3ec1e9811711da)) (q (w 0x13f42ad81a3115a 0x6e405a80f309ee 0xa445e88af1102 0x1e242ba819d00ea) (w 0x10043c88385055a 0x6a4002800900e6 0x119401881448053 0xcb4199800a80e7))) (q (q (w 0x5141ba8c6c81e7 0x1cc3be80f3074e 0xdc029413389fe 0x4cc25583bf016a) (w 0xac401488af0372 0x15d40d48791033a 0x512029c401055a 0xdd4338800b0472)) (q (w 0x3cc1d386f905e6 0x284c0d787d481e7 0x30fc01289ba8267 0x1d40998031016a) (w 0x15d4029849901e6 0x1e4415682b1033a 0x14e01481a90802 0x1d650981b5001d)))))) (q (q (q (q (q (w 0x19c50880250651 0x6a420e80c5030e 0x67c01b80530052 0x12ac4428177110a) (w 0x15bc2b883bf110a 0x2a205ac81900a6 0x19c04689e103b6 0x5dc06380c5030e)) (q (w 0x22140cf84ab006e 0x2d41df80290352 0x2064029856f0ae2 0x126403081b68053) (w 0x1264510818d0356 0x20640cf4053831a 0x27e40c680530ada 0x15b440c853680a7))) (q (q (w 0x1843f081aa80c3 0xe243c8405380a6 0x1863f0832b0376 0x14e030817f00a5) (w 0x14e02988190801 0x1c12030c55707e5 0x23637685fb01ca 0x37a054c6970f49)) (q (w 0xfe407c40b58b42 0x3961a0851481bf 0x119a079ca5b0a3d 0xa6c5db8bdf05e2) (w 0x68410b40f9853e 0x62e57f893c8267 0x6764f38a410a3d 0x68604489cb08e5)))) (q (q (q (w 0x2474425815911a5 0x4642a241a392ca 0x6de430898a8233 0x6e649784b71275) (w 0x11e20c5c18b1229 0x4ac012802d0a9a 0x39c5ea87b301ce 0x272c29f8476805b)) (q (w 0xb426a851701ce 0xe343a488c68377 0x115404b88d100ea 0x6ec00d80e701f6) (w 0x231a11cc02d0236 0x234403a874902f2 0x8e423c84310efa 0x145c07380fb0236))) (q (q (w 0x8ca11cc1bb005a 0x11ec0dd87610ba2 0x6c1c6802d133e 0x39c3d982390252) (w 0x28e051801a8377 0x6ec119c4f70d61 0x22920ddc02d0a2e 0x7c431040db81b6)) (q (w 0x10b401280a303da 0x145c07381bb1576 0xe0c3c740a3805a 0x1f442d18a110d0e) (w 0x12f401287d7118a 0x14541a0847901ce 0x16c43d982f70f26 0xb428b80a309ba))))) (q (q (q (q (w 0x153401685170736 0x1df401287208377 0xb40dd851701ce 0x102c23c42398146) (w 0x145c25e833d04af 0x6ec2a287b9115a 0x27611c809d005a 0x6ec01685170465)) (q (w 0x145415f8a708467 0x1f5c3e888c70b46 0x11ec1a181a28473 0x6c36384770816) (w 0x143c25787c700f2 0x6ec07d8179097a 0x68e0168517013a 0x272c139c8191109))) (q (q (w 0x68c016823309aa 0x15c63983be84ef 0x9cc04481a1084a 0x145c11984d504ee) (w 0x39c0018129005a 0x15e3d981a30352 0x1d603a811b0ec1 0x1d425780790e41)) (q (w 0x6ec28b80e701f6 0xb402b809d0146 0x6c048872080eb 0x28c0dd805700ea) (w 0x1f5202bc02d0a2e 0x12bc0d68a1103a6 0x940488455001e 0x15c07380fb00f2)))) (q (q (q (w 0x1c846598476801f 0x15c0168517001e 0xe34463400f8036 0x6a40eb803b0142) (w 0x11c4468840b0b3e 0xb428b84bd160e 0x1df43d9812900f2 0x39c02b800f004a)) (q (w 0xec23586208077 0x39c01281ed03e2 0x126c3f2400f801e 0x15c23b84790077) (w 0x3e0168517001e 0x25c363803b08ed 0x145c02b800f0036 0x102007c7e1005a))) (q (q (w 0x8ec04f402d89d2 0x15e2258b348077 0x13b406b8bad09a1 0x2041e482cd0232) (w 0x1d62578567008e 0x2763cc800f1021 0x249a04fc34706ad 0xd7437b40a19032)) (q (w 0x28e2d586b3198e 0x35e2d5838d0119 0x1b02073c4d909ad 0x84c00d41298b56) (w 0x27402041a18bde 0x6b626d84d68347 0x11dc0bd83550f0a 0x6ee11681eb086e)))))))) (q (q (q (q (q (q (q (w 0x24381812909c9 0xa2c1d1884d0376 0x1ad42f7838d050e 0x68c0d085ab0efe) (w 0x19142de41a18f66 0x83418482eb0dc2 0x21341df81c10cca 0x18442de41a38b56)) (q (w 0x13940d187030de6 0x10dc37480090e4e 0xefc1ec83ff07ba 0x16ac42683a30cca) (w 0x68e2d586c10342 0x1b0437980410dd1 0x7b4127853a8377 0xefc336873909b6))) (q (q (w 0x16ac0dd83e707b2 0x6ee0d086430346 0x74e2ff83d90e69 0x6840dd856506be) (w 0xd7c0e981a08377 0x2ef40e9c5ab0d82 0x2412941eb8252 0xbac67087270716)) (q (w 0x25c4374822904fa 0x7041ff83dd0dde 0x6ec0d085ab0772 0x68c0e982710c26) (w 0x65a094c1eb0252 0x8d20abc07f02ae 0x1a1a0d0c6031196 0x174a0aec5bf02ba)))) (q (q (q (w 0x2e3c17b8b530bda 0x15ca0d1cbaf07d2 0x6c445241bb9456 0xcea0d8c87110ba) (w 0x24ec49e89350d32 0xf8c35788ec83a7 0x16ac01541eb8782 0x7c633c86008057)) (q (w 0x7c4426824f0035 0x7e4279420d8b56 0x1d7c1658287042a 0xb44167850d0c1e) (w 0xac10681ed09c2 0xae2d581f1109a 0x7b615a847b17f9 0x11c0a98017186d))) (q (q (w 0x12bc2b381190a52 0x5e05084c507aa 0x54e32e86670e71 0x14bc29389b90679) (w 0xdfc13d41f1898a 0x7a462088d683f3 0x28e40ca420d83c6 0xa8449b41958602)) (q (w 0x85640c89368427 0x8a61d382a10035 0x165a116c9af078d 0x1c5a119c2c908ba) (w 0xd5c182876d040a 0x2c1a129c0a10222 0xea2035cac500d6 0x2ae43fe4271822e))))) (q (q (q (q (w 0x13f463086c284e7 0x9ee050884e84ef 0x213ec0a10e25 0x28438b40018142) (w 0xa8605087188537 0x1f12153c0a1076d 0x28452142ad8142 0xac6050878a855f)) (q (w 0x1c42164c0a10e19 0x28418642cf8142 0xba6050876885a3 0x352175c0a10ad5) (w 0x28429a40d58142 0xc06050858a85e7 0x2f42022c0a10089 0x2845d143078142))) (q (q (w 0xace05082b28613 0xada186c0a10925 0x28413c42b78142 0xcf60508aa884f3) (w 0x13d203ac0a100e9 0xba050c5110152 0x6340a6402f871a 0xb60168bd48153)) (q (w 0x10620a6c1af04f1 0x28f2013c885004e 0x6be04b842f132a 0x9e648a87331205) (w 0x6bc1aac18b028e 0x5ac3d98387071a 0x1954335828c86b3 0xb4c0fd81fd0432)))) (q (q (q (w 0x16b42bd861d0af2 0xd640468afd0896 0xc02f816b035e 0xe3423a89950012) (w 0x1ecc04b842f15ee 0x7ee04b842f0fb2 0x10bc04b899515f9 0x5cc0b5835483fb)) (q (w 0x86426c815a8433 0x11d43638995184a 0x25c0fd870f0f66 0x28f41c3842f0006) (w 0x56e2178097132a 0x242a10cc7cf115d 0x96c296868f0702 0x2e7c00e81e10216))) (q (q (w 0x11ec36383c1132a 0x51c217809708ea 0x45400180090256 0x23b40ad81fd02de) (w 0xe1c0b587b303f6 0x42e34782188013 0x214c0db819d1269 0x244a085c8ed0216)) (q (w 0x24dc088890f033a 0x24476810b114a 0x7f40ad81af0316 0x11d423d86c70782) (w 0x1ecc0fd842f012e 0xe1c08a8173028e 0x1952004c16b02de 0xa343358bf1147a)))))) (q (q (q (q (q (w 0x18741d185cb089a 0x1b1c4ca8009064a 0x10bc04b870f08ea 0x1f640fd800300be) (w 0x4d2001c42f012e 0x1ac160847b1336 0xe001801a8013 0x121202fc2c9055d)) (q (w 0x1ae24b863f0812 0x217204bc233095d 0x24cc49b88a50c62 0x33e20b80ce8217) (w 0x45614e80f518e1 0x4d61b380930d01 0x56e3ae87670bf9 0x84a0b7c2c90e29))) (q (q (w 0xf6401041738546 0x6be3d987888043 0x2f7c5a086bd08cd 0x786585851a836f) (w 0x7ee1e485030a89 0x12c261853900bd 0x30441498343087a 0x1ee44fe81971246)) (q (w 0x3f414d405f8e46 0x24b40ac891481fb 0x1a5429982ae83fb 0x15143918157060e) (w 0xa6414b888482af 0x46c01882ee8427 0xbc417286688433 0x187c37187a68467)))) (q (q (q (w 0xe7c27d851c84b7 0xce08d8032852f 0x1e6a109c2130035 0x113c05e429989c2) (w 0xf7c55540c5818a 0x1bc03683bf000e 0x90e0d48242853b 0x90c164c59f1109)) (q (w 0x90e3f088190352 0x90c177c59f033d 0x90e3f088190352 0x1f8440c81a905dd) (w 0x187c0c3803285df 0x4f407b829c8067 0x221401882190286 0x90c177811b0066))) (q (q (w 0xce3f088190352 0x6a4019859f0801 0x6c2019c7e11032 0x67c0c3c1ab03a2) (w 0x221430f84188487 0xcc20287e11032 0x67c0e881aa853b 0x206414e80310357)) (q (w 0x20640c3429d8fc2 0xb40e341878fc2 0x3dc0bd85590c3e 0x46c09e8033000a) (w 0xa5c14e81a9030e 0x140d481870236 0x84c0034005853a 0x31410c8143045e))))) (q (q (q (q (w 0x3dc2c785e5077e 0x67c14e811b027a 0x6a440c88850802 0x452002c7e1000a) (w 0x8f4409834d06c6 0x144c392801b010e 0x19c48a81a9057e 0xdc20080051422)) (q (w 0x1e40c8885033e 0x4744f1808b017d 0x19c0d480070f12 0x22140cf825d006e) (w 0x28440b580030b92 0x1e40c8401000a 0x45c077832904b9 0x2214200819f000e))) (q (q (w 0x158c49e40079032 0x177a019c401005b 0xefc01b80bf07fa 0x19c02e84290aba) (w 0x2214200819f0352 0xdc18f405d9032 0x6a402e8a1104ba 0x2214200819f000a)) (q (w 0x1564003c0071032 0x17440c863880bb 0x96a003c7e1000e 0x2064328405d906e) (w 0x172033c79f0fc2 0x19c20c80070352 0xc7a033c8190fc2 0x9b449a408798d6)))) (q (q (q (w 0x45c1948c248117 0x1ecc13c40bf81de 0x100405f819e818b 0x1f8440c8067110a) (w 0x22e1af808a817f 0x1dac22f821f0609 0x984289826d05be 0x9e415f830b0eea)) (q (w 0x147407d811d0f12 0x1c0fe893109d2 0x22c40c87e1114a 0xfb41df8445089a) (w 0x67c23d83c107fa 0x1c494892d122a 0x19c05f8a110086 0x22e40c80050fc2))) (q (q (w 0x22c35880070081 0x1c118408b800e 0x1e1c4dc40bf8776 0x24ec07d84cb0a72) (w 0x6ec32782b506fa 0x206449680290d9e 0x24542a289fd0e46 0x7f449888c9125e)) (q (w 0x1f8440c88a5000e 0xef449480bf01e6 0x12d4020881909d6 0x19c04583bb077a) (w 0xeaa033c47b000e 0x176429c80bb170a 0x2fe10f873c8117 0xb4c27a830505ae))))))) (q (q (q (w 0x24ec34586690576 0x23041be81350116 0x1dcc52088050ed6 0x143c28987b913fa) (w 0x10c3c4854505da 0x24f407d8435023a 0x15bc26a86790b52 0x2454200845708f6)) (q (w 0x272c275812d125a 0x24c4464892f1266 0x24dc452800703fa 0x2214252819f013a) (w 0x10e40c80670fc2 0x2302045c77900e1 0x24bc49681d3172e 0xc2c311823d18c2))) (q (q (w 0x1ecc2ec87890cbe 0x20143dc808b1276 0x24dc021850f0a8a 0x11ec00388a503fa) (w 0x272c24f84a5122a 0x221404e89330802 0x10e40c87e100ce 0x128c0d887ad0831)) (q (w 0x1f8440c80670086 0x19e00785188087 0x22e40c81a90591 0x6a079c0431785) (w 0x1bc1df4115805e 0x9fc50880c30b52 0x100400281a900c6 0x18e04580911032)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,14429511713),(3,120410953170977),(4,319901816720906870535249776034878350155790),(5,98967590600843),(6,98967590600851),(7,14161666199),(11,19109721485375612037220243545558081558),(12,1058466321841381490),(13,174),(14,132505379938511),(15,13892722831),(16,8892371089405028933814),(17,76473745654655325192831054),(19,8892195421527541555231),(20,1139543211909562401),(21,1058472920454709362),(22,120409409429628),(23,132505044115601),(25,8265127738903993745441),(28,139104932528309),(29,1085496717980836020),(30,9187577556224219463794),(31,86446239720617418101612566),(32,119861197521010),(33,118211527262241),(34,309515236545769524621889232925),(38,542278793642921171429886263318),(39,103367400792108542871592982),(41,139098825392161),(42,1040445326933483655),(43,1135039612953886925),(45,8265082710607321956496),(46,8302016736099592044701),(47,321026965525019457111936381779941646952060755439140870),(48,1139531115134173217),(49,37222745115088055183816851202161975329),(50,936862535705043083),(51,118211393142935),(52,136905372598441),(53,1085496716705767610),(56,9298280541413661278323),(57,58337017197027276717432967),(58,2312449737668424247267662166745110),(59,1450127),(61,70728027169676516144496746),(66,1121514519010951282),(67,76472490911239252718280849),(69,114359813668897),(70,8338914727845095194738),(71,132506990543021),(73,1414190210337841178),(74,1139543212648005808),(75,29319698144468330805977110),(76,123709756219537),(77,139104932995150),(78,15503909071),(79,767549120744280908782603853851),(80,63473070155292609173970966),(81,8892389116448727556210),(82,8634112159971267207218),(83,12987070831177098764368),(84,981886983817388059),(90,13208990287238907355206),(91,563012083009585200),(92,1572918),(93,563012083009781840),(95,297135834677144667480542953496),(96,9187577553474702426318),(98,864793390754529306),(100,8560329705974331482318),(101,309514329630138465305336471574),(102,9335151511563211866289),(103,13355924648407215857675),(106,309521584144435491191459741730),(107,71032915284528045936205938),(109,74960485185573317101117537),(110,139104395567159),(111,13208332681419567013961),(114,371),(115,1121520566727778418),(117,14363025563),(118,950361788171845811),(120,35063091916325800731099158),(121,123709488054305),(124,1121528813869998255),(126,122404993754203550075928582),(130,12618117929805699014681),(133,827016490278177953289029214287),(137,76171514199766512648708300),(138,16174932113),(140,47834259308566),(143,1139547611097473138),(144,1121498023584948377),(145,1062178850905948235338357096462),(146,14026547232),(147,968389382498607239),(148,1058472921126355058),(151,9187564032779678744752),(153,626472924403049035413115551896),(156,63779392602162),(157,8707921672962785788108),(160,856757880895007686586643243027),(164,1139543212648112304),(166,30226724568576032986357789),(167,1711436583045398573),(169,9150643533480057020530),(171,1349331213576606419231832020547063060069867543),(173,76473745650164371492618354),(174,7505377983404543734616880419979314),(175,940939013525403965817992208413),(178,56826413324833400894414988),(182,5030631863956759284345368887574599),(183,247603725516224686323537100806),(184,581898015011997952938223976583),(185,97318524297328),(186,104576326557677776622018591),(187,16174686353),(188,187),(190,9298240006262598221958),(191,139103321661585),(192,9335137998015349252265),(193,62870636581025026764054663),(196,8670879544034477555811),(197,1135012671697158205),(199,9335106470618532020431),(202,16926990841650492131721238),(203,1288047087694594062),(204,1288047087694561294),(205,1288046537603203086),(206,68727060914236),(207,1008911880251703329),(208,8486367028263948730410),(209,596756922334663842718372937863),(210,136904701190297),(211,2332724719933924086383570313297926),(213,864778000075464737),(214,1121520566324584562),(215,54),(216,864778000075456545),(219,9187564043225441599641),(220,9150593972435423985696),(222,1523770),(223,75264155635162102235725938),(224,127008761258150),(225,132506251952285),(226,119860593516682),(228,1040445326866129038),(229,88521223381088),(231,869295894763380881),(232,15100780689),(234,869298093518168209),(236,8523382168583935721586),(237,5903647235703502340231),(239,1013415480080408604),(240,1058456975187476648),(243,203417369329699),(245,8523328116583991533599),(246,104579721240502737018953754),(247,98416089710726),(248,470970902724739800220033610110802264735750),(249,14905419600110310195234),(250,95117554827398),(251,74962293205176722878677106),(252,76473265746556739791331473),(253,463918595677175822),(254,981890284365537307),(255,194621209362531),(259,1121523315976560841),(260,1324114368224616454),(261,9187537021625127215218),(262,1612415116274950179),(263,6107578394),(264,76473708761182573486997692),(265,1008903634921177121),(266,1966192),(267,9187523489386238115992),(269,1139547607003398258),(270,1058459725644046478),(273,1085494517279613073),(275,1612345298024603689),(276,869298094524858513),(277,8892398125847945208020),(278,1292599620019085344),(280,1035947775492735176),(281,115461137539186),(282,58830449360938),(283,563013732679901244),(284,4746653355892999837050313785360439),(285,1085496717980852429),(289,105563720712225),(290,1819512526527094794),(291,15772000427),(292,8523382166934332252302),(293,1058466322915647630),(294,1585329197751205905),(296,104576326593708772664172570),(297,421969577030705656456758333513648002187274),(298,9335174029561348718773),(299,113812742193227),(300,1058470171138973835),(302,14698479773),(303,13208413748962376736809),(305,1121525515335147634),(306,132506251927705),(308,12618036865563303231567),(311,1666451723256750181),(312,118207768846450),(313,126034796857414182844719159),(314,1121528813870252205),(315,1117027411185533085),(316,7084387493898434871322),(317,14942407690241203429452),(318,1787947744971800582),(322,108207716328598167253434438),(324,1400975),(329,193520556769312),(330,30225064172449968842620944),(332,1098996516981465202),(333,1823976541990764550),(336,1841990940500246534),(339,1805998431794724936),(342,1824012830304206920),(343,1747451636638908488),(344,1837523629186318408),(345,145657469609199642671983077534381105168402),(346,190221619118106),(347,15052993577442018517068),(348,1035946126091075698),(352,10551929453568162258958),(354,11585118260681968443421),(355,563012082338488352),(357,99517816004722),(358,463919145969901590),(359,1769933346462318598),(360,7707625170669437038700102599409736),(362,9187528014428556943513),(364,74962256293718162583183475),(365,68727597850732),(366,1040445877025063113),(372,36272091640008665385730100),(373,55497419007053436558229603100800909382),(374,3408064),(377,15089702383366206349318),(378,1008911879848075295),(379,116009685147786),(382,53199119357155448965939336),(383,11437499272096421175334),(384,465561775529117575924051373723523234783266),(387,14351814606019314769930),(388,14351832620417824284678),(389,517946396431958042),(390,247617025176164644919093821456),(391,28723617905),(392,129207784661197),(393,1017931727581429874),(394,1010262439420710375717817466898),(395,1585320400450592800),(399,7932820613957418115208),(400,247605237042488134778759692312),(403,3357573164031870754841),(404,7416298266895443984529),(405,139103321702433),(407,66526963695648),(410,1008905284121591904),(412,1058466322848489614),(413,68727262290027),(414,23575307942155871548686342),(415,3514711),(416,3449203),(424,940939013525403961419945697309),(425,32989308665882),(427,11437373169657520209951),(429,75264524660120517112094834),(431,1062978720179503218),(432,1085466478256726191),(436,517973337956999210),(438,4612194984015663063088),(440,32989308600346),(446,193520556769360),(455,409860003831472142),(457,9187564043226246914162),(458,12322933991431280402446),(460,113813212414094),(462,9298240006267967594703),(464,936862535235526801),(466,916146359718113035517862764594),(469,262473514573395310948597170186),(470,2028466291749516060052333485178886),(471,194621209395299),(472,1711436585998639164),(473,1040455772226838663),(474,1058460275534078091),(483,1585333595798167584),(486,109412398870107956041179215),(487,864793393640996897),(488,129207784562827),(489,98416425255046),(493,32342123342444151158824991),(501,517972787932479526),(506,4243215057748501389391),(509,123708950913169),(512,1008911880251736097),(513,1540278906820018198),(519,1711436585125765149),(525,1139547610090717298),(527,1058466322848080019),(528,1585320401054589005),(538,968379483269816458),(541,1121524415823773900),(544,1630361895557537869),(547,126458267345102),(548,9187564043225575850098),(553,1558295504352788506),(560,1504246261309063238),(561,10552501410720838311962),(563,9187564043223227007144),(564,9187446934790850691186),(566,34759975013187609233186838),(567,9150670557278186627245),(574,9187564043225106022514),(575,13577366650333038239821),(576,2454456318477612327347872306774022),(577,118211392749703),(590,86441553675610017862246425),(595,83566574952471),(596,123709286916241),(597,132505379938449),(599,17594266599438),(604,1080981022584717456),(614,12470404365078758055954),(615,931043344219167655751412547668),(619,1121520566325100658),(621,117112149532786),(622,120410953375858),(624,118211661160562),(625,120410684416114),(627,1085494518957334697),(632,864777995981119515),(634,30790016974870),(636,1139547610560651483),(640,9187577554025263587538),(644,65894058092349051997650976),(645,9298275992726473170974),(647,413),(649,432),(650,420),(655,416),(657,139103993348269),(664,563016481592795165),(670,8670987648569691291822),(673,117651435413527),(674,428),(675,113812741693455),(676,1080977173152276561),(677,32438948806682),(679,9335174026810422042738),(687,9187537018878160076914),(691,17594266632214),(699,123158188392481),(703,12618009843415447429145),(704,1558304301049831450),(705,10551974491763392094230),(706,10551893412126692392977),(707,13577366650333239771216),(708,136901345615986),(710,1139547610426384498),(714,1139547610560651489),(715,53332220182560),(716,63779392733266),(717,12987052816778052313120),(718,8043618185727237677083),(722,10551929453568162258970),(723,8634058116775201751119),(724,118211795427475),(725,129208120270962),(726,15705358563),(727,15436898419),(728,15705333875),(730,297137347494716228791800496162),(734,76171477279255118197964914),(742,1121528813870227632),(744,6510215200),(749,827030392371196752716760342545),(752,9298280541963685331113),(753,1085491219147604110),(756,1085495067438080145),(759,1058472919313989746),(761,9150422813659485626426),(763,17115838926879030924528188660329398278),(765,1017933926738837618),(770,86441553801713007995387935),(774,4612194984015260409915),(775,124258908258418),(783,15101132957),(789,13429788193594314203180),(791,544999334170386520),(795,1135044011469906035),(796,8302021227051413110817),(797,307042983687456028022492430370),(803,8670987641972487217325),(804,132506251952273),(806,1121528812594897041),(807,1558295504352665631),(808,105563720744993),(809,9298244509318241452204),(812,864790096381337745),(813,136903493329049),(815,1657386792527921232),(816,1657386792527921200),(820,134154512908402),(827,1693419988130136120),(829,1693419988130267224),(830,1058459725644292241),(831,208915598835820),(832,208915598770236),(834,1711436585663037500),(836,208915598835772),(837,136905641074802),(838,1049465171444646094),(840,68727597850684),(841,1135044010866016371),(842,6510280736),(850,124259512524914),(851,10551803352778528759833),(852,9298276030116244635762),(853,921139219441970303187357696050),(854,29319698112917294823981078),(855,396364600662482975),(856,981902930495455347),(858,1058473471284658290),(863,12886179873),(870,124259109585010),(871,1135044011470151795),(872,28455182449),(873,1040451375120064627),(874,1044962122311000233),(875,1135044009322422387),(877,1121530463808970936),(883,8338896710697806643314),(885,981902930159935603),(888,1139547610090455154),(890,71032952232058840738758770),(894,563012083009732650),(895,70730646814520904912887867),(896,1139534962686836850),(898,120410952876146),(899,13577348635934797389872),(900,66526963753040),(901,139104932528242),(903,8486466158039661658246),(906,14315123789751604543522),(909,15089887040847405711394),(910,3579078225698459222047),(911,3449143),(913,3514655),(914,3547451),(917,436899196801646618),(918,224308023345251),(919,9335174026812368273522),(920,1139543211574272176),(921,517946946456313882),(926,297135834677144667480610062360),(927,66527433523256),(928,626472622171607639805522198643),(929,1017933924591100018),(930,14794739135668052885538),(932,409860003831472150),(933,8302003222002040750194),(935,569518312461471699435135221875),(937,9335174026808475754610),(938,563012631691485213),(939,63228026216474),(940,8043744285425212391538),(941,616562451916671906465533198450),(942,139104932921458),(944,1008893188151312417),(945,17044175241230),(946,623997044324487282061497999474),(947,139104932405362),(949,3547447),(952,896338109720951423425949032490),(953,3416379),(954,517946396499173398),(956,1139547611030405333),(960,8633787881006215995425),(961,6789122481387425939603),(963,10551893411576601034759),(964,1490998),(966,3285347),(970,104580717454789901032243226),(971,104576326557677773400432651),(974,96768433111182),(976,3514703),(977,1013396238089986185),(981,3318099),(982,123708950945945),(983,127008761233447),(985,183),(987,13651113095330338922551),(988,3514715),(1003,1053922586415644778),(1007,111829881547431942942285874),(1008,159),(1009,10551893412126692425745),(1012,1450155),(1014,284753715308032908034016755734),(1016,1666447868322136114),(1018,3416427),(1028,8855446075510126411918),(1036,193),(1047,12766200846879038234650),(1049,1121528813870399654),(1051,123708950970525),(1053,1294366),(1054,1585329197751590944),(1057,837771247731761298),(1061,10551947470165694996502),(1069,6862891436128740794384),(1071,16174686381),(1077,1053941280395296874),(1078,9187564045425672847533),(1086,62871780292669494613074056),(1089,12617969311018801094687),(1090,1008911880251637793),(1101,1135012667334762611),(1102,7600896314770914394139),(1107,1139543212648308912),(1108,1139543211574435985),(1109,284752505349182113926925770781),(1120,1558298803491651610),(1125,1053968769527734371),(1127,16174686377),(1134,4766925871952262943298156806602913),(1138,13577312604388730871887),(1140,138555177107571),(1142,1753174),(1144,105565197271208),(1151,127008760971335),(1169,1558295503815794719),(1193,8043744286519219970071),(1208,1085495068646342832),(1224,12322934001327489499206),(1225,196819561537571),(1235,3449209),(1236,8264979067335235330075),(1242,9150666051479267770566),(1248,13577366650333239574576),(1250,2028466291749516073564784185065478),(1251,1121530463741853896),(1253,116562259992721),(1254,3547423),(1257,932355637073027214),(1262,1013423728900579470),(1269,105561438552154),(1273,1139543212648317130),(1279,3481935),(1283,1085496717980590253),(1284,9335174030106943537182),(1285,981871590654828571),(1286,62128917250127),(1288,105562915291270),(1291,123709756678351),(1293,139103322103968),(1294,98967590600871),(1296,16980385992),(1302,1558295504352436253),(1310,16980336840),(1311,1121528813467541680),(1312,3416445),(1317,1572894),(1321,9298244509318174744777),(1325,3416411),(1327,1121528814205984944),(1330,1139547611097473208),(1334,1139544862318485692),(1343,13208413754460270542886),(1346,8633787858466026315806),(1348,72845418363038630533013646),(1353,3481969),(1358,1139531116678103247),(1361,111225787599529900205940815),(1366,139104932503705),(1369,1035945575865385031),(1372,3416435),(1373,1058466322848465038),(1375,1139543212648317098),(1378,1058466322848104590),(1381,9298240006267967209642),(1382,8671005660219421368459),(1384,11585073225236054728730),(1389,1058466323049865370),(1393,1573023),(1396,118211393167510),(1399,118211393192086),(1402,3449191),(1405,968390482010407111),(1406,15101288648),(1411,1058466322915647686),(1412,26599578080272879938953242),(1413,124806650757288),(1416,9150670557827942711496),(1419,13872496542763753201720),(1421,10551929440923711389721),(1429,563003285842837578),(1433,71032878391039350506381512),(1434,1135039612953886928),(1435,1040418382992457758),(1436,13356005721448725102666),(1437,11437499272096421175318),(1439,1121528813870252208),(1440,136905372278937),(1456,1139539913509298381),(1459,26296202859679909463449626),(1462,968367938397724810),(1469,12322888959833724805134),(1474,13577366650333038387277),(1475,1058470171944280203),(1481,1040455772629491847),(1482,123617129618052973334986786),(1484,114363102445583),(1496,1085496717511073962),(1497,113813010128967),(1499,136905372786872),(1501,123705796829329),(1504,136905372786805),(1508,13208413754460270772294),(1511,136904701657257),(1513,792729752825872427),(1515,1666466566462398514),(1516,71335294263840300300902575),(1519,136905574195431),(1523,1085494518957662409),(1524,100949475365906288218857486),(1526,1139543212648169648),(1528,129206173704365),(1540,7711644334306893152404),(1542,76473745650164370754699433),(1543,1121528812259319953),(1547,1135039063265132746),(1549,76171182131347190535807180),(1550,9187500967539139477657),(1557,1085494517749383337),(1564,14429634643),(1565,16711614581),(1569,111829881506892948957519927),(1572,70728027219221609805037674),(1574,9187343341552718413977),(1577,98967926169768),(1584,16980181149),(1587,9334917296340881178781),(1588,284753715345052498618726211606),(1592,56825306493165181198278796),(1608,8707921672962785788105),(1609,1135039063265132619),(1611,14430126103),(1613,8486488680436583743688),(1615,1049465170840576134),(1617,1121523315976626377),(1619,118210789040281),(1621,132506990485703),(1623,132506990485680),(1627,136904768422005),(1635,1085496717980950733),(1641,14429085719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc27080651421 0x24d42d183130dce 0xa3c33086230c32 0x16841c88063051a) (w 0x176453f8bc90402 0x11dc1e0802f126e 0x143c40280050122 0x10c045851515ea)) (q (w 0x1f8407989331276 0x2842017c01b1032 0xbc01b887d063e 0x20640d480f30802) (w 0x1f84021808b000a 0x1f8440c808b0356 0x2064121402f8086 0x2db43c140638fc2))) (q (q (w 0x4ec30c842b1422 0xc6416d86230c2e 0x18c00281a9162e 0x143c41284010b5e) (w 0x1a640178933000e 0x1f8440c80f31276 0x24dc6488b1080df 0x188c2d7804300de)) (q (w 0x24ec017893d05b6 0x6ba037c819000e 0x24d42d18683057e 0x24ec34c82ed1572) (w 0x24cc49e806f1032 0xac2037c819122a 0x1a7434d808b8e36 0x1e2415f825f0d06)))) (q (q (q (w 0x2f241e083c5194e 0x264c2d186270c52 0x16dc28a8af50bb2 0x10ac0438a108237) (w 0x140d486170276 0x21e40c88850802 0x168c209811b0c11 0x188c472892e8237)) (q (w 0x176408d8935010e 0x201449d892d0b5e 0xbb455c87f50a1e 0x245403789291266) (w 0xbc03180f31032 0x206449b80070fc2 0x1f84079806f0052 0xbe003802f0082))) (q (q (w 0x271c49b86970675 0x2c6308a89127a 0x21f449a8035006e 0x67c0d48089076a) (w 0x2842005c8850802 0x1042c4800b04e2 0x6a42cf819f000a 0xcc400640639032)) (q (w 0x3bc2d4813f0c9a 0x196c089400d822e 0x28441da800b00ca 0x31840388c0f001a) (w 0x221420080050dd6 0x20640d4859f033e 0x1dd43c4400b80c6 0x1b8407d811d0632))))) (q (q (q (q (w 0x1ac418f8c9f0e9e 0x2c1188447006e 0x2214200800500c6 0x20640d4859f033e) (w 0x1f840218915000e 0x66a002c02f1032 0x20439184bd192e 0x24ec2408545041e)) (q (w 0x24c4464892f114a 0x171c30d400b9032 0x197c28c840b0c46 0x201425e8935056a) (w 0x83c306823d0f72 0x1e2418585450a1e 0x152447485d705aa 0x7f400586cf126e))) (q (q (w 0x318449e88a5125e 0x245420080410da6 0x3cc4948007125a 0x1f84002809d1032) (w 0x1e32c801a800b 0x20643f080050485 0x1742cf400582f2 0x7cc13386808017)) (q (w 0x2e1406a82ad0cc2 0x123c384400d8d46 0xc7418d867b001a 0x1cfc5208805104a) (w 0x36295851f0a1e 0x4aa017c0ef0289 0xbc0a1802500f6 0xd40028385017a)))) (q (q (q (w 0xdcc43583330556 0x960d4893506ee 0xd401281850289 0xdcc1bb886b0666) (w 0x8a2012c9350352 0x6a4036886b065a 0xbe49a802503aa 0x1cc09f8c490255)) (q (w 0x3d463881cf070a 0x140d481cf10d6 0xbc49a802503aa 0x60c02c87d6806b) (w 0x2cec33440438186 0x22d448f88430222 0xc64487816302d2 0xc40ed82fc80b3))) (q (q (w 0x19dc34b80590fae 0x1f4c3e5876b134e 0x3ac021847b06fa 0xbc1c281a918e2) (w 0xcdc4c3852b0632 0x21ac152800511da 0x940ea8035065a 0x28344c24031926a)) (q (w 0x31c4e584ab1292 0xa9401880f7026e 0xcb44c3886b0a56 0x23b40d48035066e) (w 0x24d401281d5000a 0xca413b4031805e 0xcdc19687ed0cd2 0x3ac1c2890f0632)))))) (q (q (q (q (q (w 0x44409f8c71028e 0x3a407188b512d2 0x31c448f816102ce 0xbc01880ef02ca) (w 0x1447681a9004a 0x9649a8385121e 0x6cc017c3891169 0x9649a802510f6)) (q (w 0x9443181b5005d 0xe243c04025926a 0x83a012c935004a 0x912017c56719a6) (w 0xc5c0ab40318536 0xd628787c70e92 0x1dbc1b3814f054d 0x1a22021c3230e7a))) (q (q (w 0x10e02182df05c2 0x130434f852501e1 0x17600a830480b3 0x762031c08105e5) (w 0x1b60df80658776 0x1d72037c2bf0609 0x1d5c496407189f2 0x36c497407383fa)) (q (w 0xa8439680de80f7 0x5cc59f4087938a 0xa6c3a84089926e 0x131448d40bd8412) (w 0x26a44b240c3857e 0x1fc0aa8762818f 0xc74104874d059e 0x1dac15f8b3b060a)))) (q (q (q (w 0x17ac2f440d58a26 0x1be088806e81b7 0xa8206fc11118d1 0x1cac15b8109021e) (w 0xe3a071c695002e 0x24042ce80e30f2e 0x79c2a287b91216 0x38e262851f1572)) (q (w 0x4442d28017018d 0x2ae413781e701c6 0x13142a2851f0e46 0x534443401791da) (w 0x2434461890b1202 0x23b42b3811112a6 0x14ac34a40c78152 0x3a6116860481c7))) (q (q (w 0x232449885d90019 0x4443c440eb926e 0x3c62fa861e81df 0x3ce2e8845b0569) (w 0x24bc2a28723032e 0x3d61768a5b03fa 0x24bc460845b0e11 0x5643c481110ec6)) (q (w 0x23b449d82ed14b6 0x245400d8391000a 0xec207ac92d01ea 0x5fc25340f78316) (w 0x6c1c889030a12 0x3d422b818d0e92 0x72c2cf4109922a 0x9e425384b30316))))) (q (q (q (q (w 0x6c1c889030a12 0x24540ac81090e92 0x3d42c88457031a 0x6a432480268213) (w 0x3d40c68109022f 0x24540ac882e8213 0x42409482ed14b6 0x23b207ac92d01ea)) (q (w 0x42607d81110056 0x17ca08dc09d11d9 0x220c30288890f5a 0x5c2628789145a) (w 0xcfc494809d11da 0xbb42a28a5b0e46 0x5e07a85bb0f66 0x8208ec0f51251))) (q (q (w 0x862b78c61003a 0x1d640fb82cb0e01 0x60450382591726 0x31a095c09d0b56) (w 0x4ac04e8021031e 0x4743d9818d072e 0x84063412b802e 0x1ecc04e812b0942)) (q (w 0x27408e4021823a 0x17bc1458476818f 0x1d641b08c2a8257 0xefc26d86cd02a6) (w 0x8ec503812b07b2 0x16ac5c9825903ee 0x54c27387588257 0x7dc095801d09b6)))) (q (q (q (w 0x16ac50382591726 0x24ec074892e8257 0x187c44540e99206 0x1dcc52d8a4106a2) (w 0x24f449a86050e6e 0x840748a531206 0x4ac48a87b311da 0x6c00b811d018e)) (q (w 0x4544944017925a 0x5c0c6802701ea 0x861838714802f 0x9e01a85390d29) (w 0x6c201ac4870ba1 0x187c0c540c78f5a 0x23b4497817f0da6 0x1274088802710e2))) (q (q (w 0x14244e6890304f2 0x24a428987490f66 0x24b449888c9031a 0x46a013c91503fa) (w 0x9ca074c7490222 0x18145b387370d96 0xafc04e88ed01be 0x24b401387b31206)) (q (w 0x23b2013c91503fa 0x24ec01380050eae 0x20ba013c92d03fa 0x15143a487b90212) (w 0x9c49487b31206 0x37e48a81fd125a 0x37c3d980e91205 0xdf206fc92d122a))))))) (q (q (q (q (q (q (w 0x143c3e384870a56 0xf32074c00511da 0x15b43ee893d03fe 0x48c040807f0542) (w 0x4a449a87950826 0x1fd40a080e9125e 0xbb44e6833f0f72 0x16ec49485130a8a)) (q (w 0x2324013818d0ca2 0x5c49b81fd125a 0x37c00288ed1276 0x1e44e989b481d3) (w 0x1e24088876303d6 0x2214497852b0f66 0x9c0c681290b56 0x23b449d801703fa))) (q (q (w 0x9e07480df000a 0x1e423b847b06f9 0x1e24088876303d6 0x1f1c497852b0f66) (w 0x3d600288ed0a1e 0x2bc05680b71279 0x2b60d4885d1436 0xfec1e0810510e1)) (q (w 0x1d8c03c80ad13ba 0x3d43d987890222 0x9c49a8545067e 0x7f449d893701d2) (w 0x5c06f800511da 0x9e3988094802f 0x15144e687a10bb5 0xc5c15b40ad8a26)))) (q (q (q (w 0x159c04087c705e6 0x2be25780970a1e 0x2603c84bd0011 0x27406fc0e311d9) (w 0x15602a801a81d3 0x28f430e827f195d 0x12f409c40f58c7a 0x222c12e83dd0a32)) (q (w 0x3d449e8699008a 0x240c15f89311192 0x37c49d8017122a 0x24bc49d801b0f66) (w 0x147426f8a1081eb 0x1ec06f84350346 0x3d421384330f66 0x24bc49d8017031a))) (q (q (w 0x1ecc077809680f7 0x1ec05188ed0a56 0x24a4497893b002e 0x1524197893a80f7) (w 0x2c2203dc07b125e 0x1340a386ad1766 0x274476852b0222 0x24bc49d87b31206)) (q (w 0x13600b807b085a 0x17b40e0828312e1 0x1a9203dcafd0aa6 0x1ec1cb40a38b56) (w 0x285c16e407b8b56 0x27aa07ac42d15fa 0x15042ac855701ee 0x143c41a80f78b22))))) (q (q (q (q (w 0x41649d8017009a 0x5b45c383b31421 0x12f427181190036 0x42447685570b7a) (w 0x240c04680a300f6 0x13408285ab0f66 0x13407a818d002e 0x127c238404d802e)) (q (w 0x10b412e807b87b2 0x6c5c38a10820b 0x305c11586b507c2 0x16f4271854d06be) (w 0x100412e855d0ac6 0x1340c680170b56 0x46e2ac86388233 0x220c1e584c901a9))) (q (q (w 0x1e2406ac1110d5e 0x24a42a2833f0f66 0x14ac48a88c90b76 0x24ec00288ed125e) (w 0xf3c00b8105009a 0x4640c6804d110a 0x6342ac83ce820b 0x1360828017009a)) (q (w 0x2b2082c111015d 0x14c449e40ad8912 0x2f9c12e8a3d1116 0x46648a83c711da) (w 0x166c15885330525 0x46400b411d862e 0x24ec28787c70b62 0x20f449b4119809a)))) (q (q (q (w 0x1f1c494892f0232 0xcfc06a41198a1e 0x6bc00288ed0a8a 0x46400288ed0a56) (w 0x245449d892f1252 0x2e6206ac5bb1192 0x14ac160847b03d6 0x273404e88ed0372)) (q (w 0x24bc49d80d50a26 0x221208cc7b31206 0x3540c68119022a 0x7ac3d7806e8233) (w 0x14ac3b587b31206 0x46416c88ed0a26 0x35448a893b125e 0x28f206ac04d0b62))) (q (q (w 0x1c1447641198446 0x4d608681988257 0x159a08cc119072d 0xa82031c4af00c6) (w 0x18e031810d020e 0x16840678137823a 0x245449888c9011a 0xbb43fa8903126a)) (q (w 0x4ee28787c71252 0x23b42958111012d 0x25e49489030276 0x8d4100834b0609) (w 0x11742e985a10246 0xdf42f686a908b2 0x143c3e3825d0aba 0x12f408885150e3e)))))) (q (q (q (q (q (w 0xf042a2833f1106 0x24d448a81190d5e 0x240c44284011252 0x25c00288ed0a56) (w 0x13406a818d0f66 0x46649d892f002e 0x14ac08c8a0d126d 0x24a404b800511da)) (q (w 0x13449d801701aa 0x24ea04bc7b3125e 0x3a604b892f01d2 0x6340748061002d) (w 0x34364867e80c3 0x24dc030893d0c4a 0x220c25e80a1022a 0x143c2a28835067e))) (q (q (w 0x24d449888c901aa 0x6344428097009a 0x44449d892f0a56 0x240c074800511da) (w 0x294c57e400d8f66 0x13400680170aae 0x21c40eb885c80c3 0x77c0a586a70fc6)) (q (w 0x2454207888a812f 0x1564050c93d0c4a 0x20d403089370aae 0x13400b89350a1e) (w 0x244124400d801a 0x1d8c1e58308802f 0xa4403e83950e2a 0x2ec4e0885d044a)))) (q (q (q (w 0x2324088847b0952 0x1b444ff8a931262 0x1f623d832e80c3 0x2b1206acbd30035) (w 0xe8400d40e9828e 0x48e18487148233 0x4ee11f862d0c15 0x12b465584770389)) (q (w 0x229c10882810aae 0x2cea09ec24f0c7a 0x108c577413f894e 0x2afc13f8094828b) (w 0x222c14f8c66812b 0xdc40fe814b004e 0x11bc11e809506c6 0x24542d78741157e))) (q (q (w 0x841904027801a 0x1441a482610ace 0x2bd4113860906d2 0x1bfa010c2df0a2a) (w 0x1a5436580958f66 0x24f449d8027122a 0x155c0fe414d801a 0x4f41b18371029f)) (q (w 0x1d0455f89f3047a 0x4f648a800d0b5e 0x159c0f980ff01f9 0x84028834904c2) (w 0x2bd4113860906d2 0x27aa010c2df0a2a 0x9ac31d843f1246 0x24c446482df0042))))) (q (q (q (q (w 0xbb43fa85450f72 0x8628a8af5044e 0xd4c06882bd0565 0x89c010814f0ace) (w 0x24bc09e88cb126a 0x245449888c9029a 0x2bd432b893d1266 0x222a010c00d0a2a)) (q (w 0x7f40a580d18ac6 0x1ffa07fc91501fb 0xfdc3158533055a 0x4f62e886950882) (w 0x1ecc48183071675 0x11041fb8533055e 0x24c446485d10d2a 0x14448a85150e3e))) (q (q (w 0xda417687f50c12 0x14649a88cb1266 0x4f448a80fd0125 0x195c49d893100a2) (w 0xbb43fa85130e4a 0x24d400688cb0042 0x24a2010c93d004e 0x1e42f185570b4e)) (q (w 0xda42058349032e 0x151439189330c12 0x24d446582ed0fea 0x181c2f1877080a3) (w 0x27ac2a089230816 0x14407f819700f2 0x15143dc8723122a 0x24d400682ed0fea)))) (q (q (q (w 0x84497893d004e 0x9c0a780c4804f 0x8649e8021125e 0x2c1c03c838f1259) (w 0xa141e0807d08ee 0x24bc28a8af51276 0x24429e40279252 0x1460a381fd158a)) (q (w 0x92c20589231259 0x1440cb807908ea 0x197c23d849110ba 0x152a028c5d9122a) (w 0x8f449681fd04a2 0x185c30c840b085a 0x1f62a287b9122a 0x9c03e862300a1))) (q (q (w 0x16bc497883d1252 0x24cc49d8937122a 0x1c8c28788050f8e 0x3401085450f72) (w 0xe442538902804f 0x2c400d885d02fe 0x15143918567032e 0x24e2ac888a80a3)) (q (w 0x1c1c32f814f00a1 0x24cc49d89370bb2 0x34010850f100a 0xeaa028c93d004e) (w 0x130c025843f034e 0x2884107892307e2 0x24f449888c913d6 0x4c2c885450f72)))))))) (q (q (q (q (q (q (q (w 0x1440a78567032e 0x24f448a8603004e 0x24a2013c5450e46 0x1a5c0664051907a) (w 0xd1400d80a5051a 0x3361b18915047a 0x3f603c82570341 0x14407e80cd0189)) (q (w 0xa141e0850f0f8e 0x24dc2ec85c10402 0x1e428a8af51266 0x232c49a80ff032e) (w 0x3162a28723127a 0x1c1c1b4828f01a9 0x3562c08928819b 0x24d407f85450f72))) (q (q (w 0x2bbc476413d925a 0x3f430381750732 0xf043dc892d027a 0x1e4066856701f6) (w 0x151439180ff032e 0x2bd42ec85c10402 0x143c40288cb0a2a 0x155c49a89151266)) (q (w 0x232c14280c5125e 0x24dc28a8af5004e 0x3449d893d0042 0x1a0c1a386908043) (w 0x9e28a83410d32 0x18e08e80630171 0xb6c311807d1252 0x23242d78155004e)))) (q (q (q (w 0x8449d89151262 0x9e006850f0f8e 0x245434182bf0171 0x31628a83410d32) (w 0x47403f82c30541 0x1f411e89290a96 0x31416d86230c32 0x9c2b381970026)) (q (w 0x245449888c90b5e 0x143c3e3893b0042 0x9e00685450e46 0x24ec03ec0f703f9) (w 0x187a062c50f106a 0x23b40e8850915d2 0x222c13288711636 0x24540c6892d02be))) (q (q (w 0x1c943dc850f106a 0x1c8c2b380fb0a26 0x24bc06280f70a8a 0x20d449d8021004e) (w 0x2e5405c40278a1e 0x14cc29c86330562 0x24c446482db170a 0x209458b85d9100a)) (q (w 0x24cc49b862f0a1e 0x24ec0108699001a 0x143c41a807c818b 0x20dc284407d925e) (w 0x222c0e581430f46 0x24540c6892d02be 0x1c943dc850f106a 0x3ec2a2892f0a26))))) (q (q (q (q (w 0x26442e40cd8ace 0x3f649480f78fc6 0x3f460d84950495 0x4c403c8871019a) (w 0x24bc03e8567032e 0x18bc58b8319018a 0x24cc2d78027126e 0x24ec01086990dca)) (q (w 0x1514391850f104a 0x8434c8095001a 0x8600689151276 0x17ea013cafb0a41) (w 0xc26e812703de 0x51423a407d8e86 0x27c2d240958e96 0x31603c8ac4813f))) (q (q (w 0x3ca066c5431205 0x24a41c785450f72 0x167c04b84a681e7 0x6c39183911206) (w 0x14243a485450966 0x24b448a818d1252 0x3f620582b4812f 0xbc476411d8bc6)) (q (w 0x24b449d80e3024f 0x4f6497813183fa 0x240c088804111d9 0x24b43a4801b0722) (w 0x23b2020c021122a 0x1ecc4818111012a 0x3ec03c813d0082 0x24540108749071e)))) (q (q (q (w 0x1ecc0664041925a 0x24d40fe80d4812b 0x3362a287b9125a 0x25407d8ae91441) (w 0x2c40e8885c812b 0x189405d888b0e0e 0x176404a893d06a2 0x24bc066811d126e)) (q (w 0x20d43dc87250262 0x15142898079100a 0x24d43a4838f0a1e 0x245449681fd0082) (w 0x10600689331276 0x24c4464815500c5 0x18e28787c7122a 0x1fc1c881371205))) (q (q (w 0x1c8c03181970036 0x232428785450f8e 0x18e49d89151262 0x24a204ac929125e) (w 0x284201ac937006a 0x5c427e870f0532 0x64562842d0006 0x744e588088163)) (q (w 0x634216824b0162 0x8404a80198032 0x24a00ec041001a 0x2c648a80958296) (w 0x21744818099094d 0x159c00d87e30722 0x151439189290162 0x23b43d980ee81ab)))))) (q (q (q (q (q (w 0x2c42b380fb0e0a 0x7600e80410042 0x37c03ec07d0119 0x10449d80631252) (w 0x7400685ad0042 0x37e3d9808c80c7 0x40c438809501ed 0x24a406f88ed00ea)) (q (w 0x150449989151192 0x24ba06fc5450e46 0x169405c40f7812a 0x37c03e88ed01ee) (w 0x15143918063125e 0x2454020801d0b5a 0x7c200ec00d0042 0xfd40a0804f021e))) (q (q (w 0x15143dc833f0e46 0xb3429783ac8043 0x7ec0c9808100fe 0x10600288ed08a6) (w 0x12fc206827b099d 0x143c412820f056a 0x20743ed85450f72 0x13e00288ed0f1a)) (q (w 0xf045e480910311 0x29fa031c47108ea 0x14140cd83ad002a 0x2dea03ec5070a5e) (w 0x10540c9810f010e 0x1e841068581059a 0x145457a85450f72 0x21e00288ed098e)))) (q (q (q (w 0xeba048c18d022d 0x15143dc8581009e 0x105403e8086809f 0x201400288ed08fe) (w 0x17644c987230a1e 0xad4107851515ea 0xc5203ec5450f72 0x100c03f80d90542)) (q (w 0xcfc391819b0f0e 0x9a4043804080ff 0x23b429580210842 0xcfc28787c7000a) (w 0x1c22020c5450f72 0x1abc03c83c103da 0x1ecc48181110ec6 0x15143dc80411252))) (q (q (w 0x24c4464892d03fa 0x24bc295800d1266 0x7400288ed1276 0x14ac35781ae8083) (w 0x2acc476893b125e 0x21e00e800d000a 0xb205cc4a50231 0x1abc1e080b901d6)) (q (w 0x6344428933079e 0x23b449d892f0a56 0x1ecc4818041000a 0xb6006801d010e) (w 0xa142ec807d009d 0x14540488af5126e 0x23b449681fd0042 0x24cc49d89311192))))) (q (q (q (q (w 0x145598929005a 0xf3c2ac800d003a 0x86016818d003a 0x840c680c7079d) (w 0x18a020c01d005a 0x1042518acd01fa 0x2bd42a287b90042 0x24449b80050a2a)) (q (w 0xb449981fd1276 0x106006801d125a 0x161c31280b30cc1 0x6a442e8a1b127a) (w 0x12fc208830c809f 0x187c10782b507e2 0x161c2a287b90b22 0x13c055856d127a))) (q (q (w 0x24dc2ec8041126a 0x7f428788050122 0x24c400288ed125a 0x63400e83cf1276) (w 0x115c016800d1266 0xf3c01685590042 0x1d7200ec18d003a 0x1a423e40218bd6)) (q (w 0x10607c801a805b 0x11a2027c0810269 0x19cc33a863f0bea 0x2eda031c2a30956) (w 0xee4032407d8632 0x21e4548bec80cb 0x1402048cca31479 0x1a0c3438697097a)))) (q (q (q (w 0x13f428040b38b42 0x10ec34940b989a6 0x1bf447040b98172 0x31e0f281e911b6) (w 0x13742f58057037d 0x2342d5806500e2 0x88c37a876480af 0x2f2032c5eb0546)) (q (w 0x1b2038c21f03c6 0xc12036c4dd0aaa 0xafc59d815100e2 0x2f6023801500e3) (w 0x7ac25785470b2d 0x3c1e9860e81b3 0x1c60aa8070801f 0x14a06fc76b00dd))) (q (q (w 0x38460440538ac6 0x1ec56d8b070ec2 0x6a412e816707b2 0x25ca03dc41f085a) (w 0xbdc0a14025804a 0xc0c15d83190c1e 0x70401b8201060a 0x16ac2198427077e)) (q (w 0xb8c2ee816e806f 0x1a1c341815d01a6 0x14541a08af5069e 0x34e07d85130e4a) (w 0x1a1c34184ef0999 0x174424682d081c3 0x143c41a86fd0b66 0x94c11b40eb8c4a))))))) (q (q (q (q (q (q (w 0x3ac1a58349047e 0x5440aa85150e3e 0x38e34a852901c6 0x90434185b901a5) (w 0xafc18585a304c2 0x43428a83410e66 0x93404140d38ace 0x20e13e8729107a)) (q (w 0x1aac1b5805f01c1 0xb8c3bd881b0f52 0x1a0c18380010b72 0x168c13081e50482) (w 0xd0439982bf0616 0x151439185a50a2a 0x62b3810d020e 0x79402482610061))) (q (q (w 0x4c399830b020e 0xefc0b883ee8027 0x9a018c3391576 0x9e1df83d700ce) (w 0x12607d80ef0255 0xe3a02fc07511d9 0x23402f40138026 0x22742c2885a80bf)) (q (w 0x1514391818d0ace 0x3862628b2a80eb 0x106a077c625081d 0x1eda076c6f101da) (w 0x228c4598a850a16 0x2bf42fa8b3481ef 0xa1c00d40f98942 0x40e323801a81fb)))) (q (q (q (w 0x6a083c67d0035 0x2f6400d410d8416 0x45e36a801a821f 0x6a08ccb930035) (w 0x36c00d40d781ae 0x226044801a81b7 0x6a032c0650035 0x18c00d4017802e)) (q (w 0x18e00288ec8037 0x229208ec21d0061 0x4c63f08819003a 0xd5c4958779004d) (w 0x4d62d782bf16c2 0x181407d815b1255 0x4d400c892d1096 0x144c3b589cd122a))) (q (q (w 0x24bc01a81311032 0x3140fe41359032 0x20642d282c1028e 0xe460688f0818b) (w 0x1c2a09bc52316c2 0x4c440c81370b5e 0x1b745eb868c826f 0x4dc01a413d8dc2)) (q (w 0x24bc45281350632 0x162410d41359032 0x14c03941378ea6 0x18c17a8401026e) (w 0x4c440c88a5026a 0xce41448620826b 0x1de41df86eb085a 0x4d209bc5af16c2))))) (q (q (q (q (w 0x31445241358fc2 0x16cc34140c59032 0x1f8406241418b72 0x23b40a1c513139a) (w 0x313209bc131026e 0x229418c813f155a 0x16bc29187e1027a 0x2540fe413d857e)) (q (w 0x245428989cd0b4a 0x4f44768a4b1032 0x1dac09a8819122a 0x4c428a83410a26) (w 0x122c2ed4095826e 0x540f18122826f 0x56160806f0b4a 0x254091c7e10655))) (q (q (w 0x153c0f04095826a 0xad425e840b0466 0x24b40de8a0b041e 0x15b42ab85450f72) (w 0x2543f0870b0ece 0x25609a81311032 0x170c09c85d7196d 0x148428e83c1097a)) (q (w 0x144c3b5830501f6 0x271a09ac51515ea 0x4e434b852107ae 0xd5c476851d097a) (w 0x144c3b58b3b01f6 0xd409cc2bf0262 0x3a4496413d9032 0x12bc3a4856700f2)))) (q (q (q (w 0x1e417d813480f3 0x273415f80c511da 0x229449981310a26 0x14403cc3191032) (w 0x24bc49b88a5027a 0x6f428787c71032 0x13c43ab40e98fc2 0x264209ac063125a)) (q (w 0x1e8449789371926 0x24a41e4813d8a8a 0x24540318135073a 0x16bc04a88191266) (w 0x4e2074c7e101d2 0x2064452891500f2 0x74409b885c80f3 0x23b40e8810a826f))) (q (q (w 0x222c03c8929026e 0xafc07488a5058a 0xc3c3d08723122a 0x1c9404a893d126e) (w 0x24a203cc8190a26 0x2eec0d8810b0f5a 0x1e40d48063079e 0x24f418787a10fc2)) (q (w 0x3a404a8819126e 0x3a60d4883680f3 0x49a09cc8190235 0x64062892d03fa) (w 0x144c4e68819114a 0x143c3e380510033 0x1e440c892f126e 0x3ec088812a824f)))))) (q (q (q (q (q (w 0x2b140048ada8257 0x159c40c80b08013 0x49c03c82f90092 0x2a024c819114a) (w 0x21c444588ed0396 0x24b419387550c0a 0x2e2c88819127a 0x27340938079012a)) (q (w 0x229402481bd0a26 0x472024c7e11032 0x1440c8885003e 0x4438740b18fc2) (w 0x131c205804b067a 0x7f432789230ec6 0x1446488a50222 0x115c2a287b900c6))) (q (q (w 0x7c055892d122a 0x1240588819110a 0x10c27a404b8fc2 0x14a42e2807f0406) (w 0xc0408885a10322 0x229409e8be9014e 0x24c449789370a92 0x1e8428788350f8e)) (q (w 0x145457a8545067e 0xf240cf812d127a 0x1fe2a080631252 0x1fa055c0b50079) (w 0x24a410689330d8a 0x1fe031851515ea 0x2fa408880810bed 0x24c44978937114a)))) (q (q (q (w 0x24b42a287a100c6 0x2454494820d00fe 0x1e404a88191266 0x145457a804900c6) (w 0x12e3f0804b0262 0x1f8403cc0e90ca1 0x1fe40c804b0092 0x1f840858bbb0ca1)) (q (w 0x18c0d488191252 0x15143d0804b0092 0x7f4017404980fe 0x222c12e802f925a) (w 0x8c31b893d008a 0x12406288a511da 0x4c428989cd08ae 0x245415f89311192))) (q (q (w 0x206449787e11032 0x21401340198032 0x663f080188047 0x125c211810f0ce5) (w 0x190404740278c7e 0x444236892c8097 0xeec097407f914a 0xd6c0188b3300ee)) (q (w 0x15da018c7e100d6 0x12440c8019022a 0x2bf446e8a3e8033 0x1ae250859f00d2) (w 0x1ddc0888723007d 0xfe5058ad11076 0x65403bcc9711d9 0xc640de82bf007e))))) (q (q (q (q (w 0x2a427e84f70dba 0x20ec30f83bf0316 0x167c0d4809b0c6e 0x1ac2508457004e) (w 0x4c402480190b5e 0x85a01fc7e11032 0x1d62035c1dd01e2 0xc403585890096)) (q (w 0xfc3f08023022a 0x206401380690b3e 0x64250813105f2 0x1aec53640198092) (w 0xd344678c5306c6 0x2afc51e823d0292 0x18dc64d83be8047 0x24a408288a4804f))) (q (q (w 0x23b4018c8c9125e 0xd040a08023004e 0x331c28985150e4a 0x20640de82bf0b5e) (w 0x8e02480190262 0x14a4013c21f0085 0x1abc037835700b2 0x18c49788a50222)) (q (w 0x143c41a819f025a 0xd040a085130ed6 0x83401fc2bf0a2a 0x21c28a893d15ea) (w 0x221449483c902ee 0x8c0318933122a 0x12409886c51032 0x7f407940238032)))) (q (q (q (w 0x206449788a5125a 0x10e00c8023037a 0x8c02181351229 0x2172011c7e11032) (w 0x23b415c80ad0036 0x24bc49488a50062 0x6440c89151262 0x4c402480230fc2)) (q (w 0x1a5c21f867e8037 0x14a4055846105d6 0x229435785930a4a 0x180c17c8931125e) (w 0x143c41a80630792 0x145457a85450f42 0x1a2c32683348087 0xbe405585891682))) (q (q (w 0x1e1a025c51515ea 0x44402185f702b2 0xa449888a5127a 0x273457a820d0096) (w 0x24a41e485130a2a 0x24cc48a8885033e 0x8c3f0801b00c6 0x6409880491032)) (q (w 0x229406a80968037 0x1f8400d80191032 0x70c35f40198092 0x6c00c81a90047) (w 0x292a00cc8190092 0x6e40c8019009a 0xa647688ab01a1 0x206448a80190122))))))))) (q (q (q (q (q (q (q (w 0x2ab443840438036 0x10c0fe81950202 0x206448a82bf0036 0x10c18c80388087) (w 0x20645e7852311e2 0xa201cc0190036 0x6400d80e50166 0xa640c8915057e)) (q (w 0x24b40fe80130329 0x245415f86030052 0x30ec34140139032 0x245415f801b01ca) (w 0x4c18c85a11032 0x4e40c88a50072 0xefc35c84f70a01 0x1f8400940298da6))) (q (q (w 0x67c55688f08027 0x20643f08bcf0a46 0xe600980190036 0x2c2c322824703f1) (w 0x10045568007034a 0x20643f08885033e 0x1e00980190036 0xd0434180c30b31)) (q (w 0x1c01c40438a2a 0x4c3f08052800f 0x28740e08a208027 0x1aec2ca86d88073) (w 0xe62918bcf0072 0x17c436c86970085 0x168401488ed1442 0x6400d80070072)))) (q (q (q (w 0x1e00385690026 0x6f415f81410061 0x4e28a83411032 0x85449789911251) (w 0xf04003839d1032 0x102c2ea85450f42 0x2b2c32a861701fa 0x6c3678019000e)) (q (w 0xa61888019000e 0x1a1c0a384bd0aa1 0x14541a082bf0616 0x187411e81bd0073) (w 0x185401c4049885a 0x1b7201cc5a1047a 0x1a0c34b81a5183a 0x6f400982bf033e))) (q (q (w 0x168440c80490fc2 0xa405c88ed0caa 0x14541a08019000e 0x1c00d86cf0036) (w 0xa2440440498032 0x124213861d020e 0x249416389168097 0x1c01c8921123a)) (q (w 0x10040094039800a 0xe447685610fc2 0xa440c861d0096 0x1242288049084e) (w 0x2ec43f485cc8027 0x6400d80490026 0x2494070891a8027 0x27340624029923a))))) (q (q (q (q (w 0x1f8409a40398a26 0x12e40c81430093 0x11c423c801f0975 0x1a5c36f85f10b8e) (w 0x21bc2d081210086 0x102c2bf86170c3a 0x247448d8029098a 0x4c2a2833f0096)) (q (w 0x27447680070caa 0x24ba014c01b0032 0x12e40c8043806a 0x206402440298052) (w 0xa40de80130093 0x23b401788a48053 0x13600988190286 0x132029c09d0031))) (q (q (w 0x206408385770fc2 0x1240de40298052 0xa600980290096 0x6404e803911d9) (w 0x206406d85770fc2 0xe600d80290032 0x24bc28481250111 0x4c00d80191032)) (q (w 0x4e01c80290cae 0xe62f581b70d25 0x67a009c7e10025 0x206400987e10072) (w 0x6c00c8029000e 0x69419884668027 0x59c4454029976e 0x292c15f8009008a)))) (q (q (q (w 0x2324498892f127a 0x7d40038819122a 0x64009842d00aa 0x6404e88ed0006) (w 0x23b43f0807e8013 0x2440c891500a6 0x21b2004c8190086 0x6400d800910be)) (q (w 0x1ec50840098026 0x20643f080550802 0x6421680030012 0xd5c1e180268073) (w 0x229401f812d00de 0x232403187e1033e 0x20d415f893d1262 0x29c289876b0a1e))) (q (q (w 0x24a42a4850f0f8e 0x206448a892f127a 0x18c003801b0d8a 0x10e01c80278012) (w 0x1b5c154805b17e1 0x10c024c27510da 0x1c00c801b0072 0x80406f40398026)) (q (w 0x7c327879d0f86 0x13144428213114a 0x206448a892d0fc2 0x91c01c800900c6) (w 0x12401380098026 0x6400d80130012 0x206403f4009800e 0x2407a809d11da)))))) (q (q (q (q (q (w 0x4e3f081bd0032 0x9e3f0881900f1 0x1692009c0090026 0x4dc476811100e2) (w 0x1e8402782c51116 0x15144e6876b0e4a 0x24a445282bf0a26 0x206448a893d126e)) (q (w 0x2400380190b76 0x23a2009c7e10026 0x6c00985eb000e 0x1cc45240078032) (w 0x18c00481391032 0xefa003c7e1000e 0xac0d6875b0206 0x4641e8817d001e))) (q (q (w 0x16ac103839d021a 0xbe400d80098e5e 0x23b2007c019000e 0x32c49680d7015e) (w 0x24bc49e89290a92 0x3c0de88c91262 0x1cbc3018b370212 0xbe400c80070036)) (q (w 0x1d2007c7e11032 0x26459b81cd0212 0x32410b87e10b3e 0x157c21383bf0be2) (w 0x28c036839d179e 0x180c40c800f0252 0x6400d85ab0e5e 0x305a007c00705f2)))) (q (q (q (w 0x16ac39780a3006e 0x4240cf88850352 0x144c3b58603166e 0x206417c8019000e) (w 0x2712009c01b001e 0x1e1c4608a0d0a52 0x4c49681fd0c9e 0x144c2a289cd0f72)) (q (w 0x2324498892f126e 0x2449481bd00c6 0x206417c801b001e 0x643018b370212) (w 0x46a004c7e1000e 0x206400481290fc2 0x2600c8007001e 0x1a2c1df83fd0059))) (q (q (w 0x98c01e86b50076 0x1c2d580090bd6 0x1e17c80190036 0x206445280ff0b49) (w 0x19a004c513139a 0x8e2007c48307ca 0x4e00384bd09be 0x222c20581670aa1)) (q (w 0x24d446580451672 0x66497893d1496 0x2a745088215018e 0x6f415f81410026) (w 0x14541a08819001e 0xc003851f0fea 0x3c00488ec801f 0x232c3f880188027))))) (q (q (q (q (w 0x284410a80c70282 0xafc001851f0fea 0x1c52001c5150682 0xd5c18486a1043e) (w 0x1bfc09d85a500de 0x24f452589351196 0x1dac4e682f91192 0x50428f87f50a26)) (q (w 0x6628a8341057e 0x4c00c80110005 0x206400788ed037a 0x3fc0004003800e) (w 0x2064499892f126a 0x12a000c6e5000e 0x34c1d240038006 0x24cc49b81fd126a))) (q (q (w 0x14541a088191192 0x6f400182bf000e 0x2fa001c819114a 0x1dac037835703c6) (w 0xafc0a080630a26 0x1a8445285150682 0x147c3fa86990276 0x14541a085a30d06)) (q (w 0x310c4968033057e 0x6f40cf85a3025a 0xc03189351266 0x1c28a83411032) (w 0x3e2ab80038fc2 0x24f452582c50125 0xc28987251032 0xe00781bd057e)))) (q (q (q (w 0x1a5c47686eb138d 0x232c00e86830fbe 0x24cc452892d126a 0x1c28a83411032) (w 0x6f415f80030fc2 0x1a741e2808a801f 0x30449d8bc904be 0x18a431384bd09de)) (q (w 0x169c1d286870d2e 0x24a449a88cb0dfe 0xbe44648933126e 0xd0415f814115ea) (w 0xc00388190a2a 0x5ba001c00f037a 0x16fc2648221040a 0x33c34386a107d6))) (q (q (w 0x232c37f8ab30276 0x24cc49e8929126a 0x1fd457a82f91192 0xd0415f81410a3e) (w 0x1f8407b400f8a2a 0x345254011803a 0x1692006c8190006 0x1bc08882c1017a)) (q (w 0x664768a4b0027 0x1dac4e685bb013a 0x1f1c49780510a26 0x288200dc9370a1e) (w 0x3400c801b1946 0x245400185bb0b62 0x2064289876b139a 0x704630400d800e))))))) (q (q (q (q (q (q (w 0x2294200806f0402 0x18c289876b0b62 0x245400681230fc2 0x3600180071032) (w 0x1f1c497809d00a1 0x24a200cc9370a1e 0x23b400c809d026e 0x229416280131116)) (q (w 0x16ec40c893d126e 0x1dac4e6800d0006 0x15143d085130e4a 0x4e3f081bd057e) (w 0x1b1410088ff007d 0x2324452801d00de 0x1dac03185b11032 0x24f400cc0070a26))) (q (q (w 0x6f400680031032 0x175c05d401b8026 0x3a42cf847b0192 0x24f449b8935079e) (w 0x6c00281a91032 0x4c00680030b62 0x952001c7e1000e 0xbe437880ed05ce)) (q (w 0x16b2006c003000e 0x1d72009c00d0b1a 0x318200dcc610be2 0x2172015c01f0392) (w 0x118a016c92f049a 0xac445814b013a 0x1f1c4e6802d006a 0x2064497850f0a26)))) (q (q (q (w 0x1c00685ad037a 0x85440c8a4b0262 0xac00d84008057 0x16b400188190fc2) (w 0x360038131001a 0x6e40c808d005d 0x6c47680e30b49 0x232400181bd05f2)) (q (w 0x24bc49e8935126e 0x144c4e689330b5a 0xae40c8007001a 0xae01588191495) (w 0x3ac041834b00b9 0x3640a880470a52 0x23b408885a50582 0x1b140de8003013a))) (q (q (w 0x24d449b88c90262 0x1f1c015892f127a 0x144c3b589cd0a1e 0x14440c8007001a) (w 0x143c3e3892f126e 0xae40c8a4b1032 0x17741b283670529 0x164c05d80b7033a)) (q (w 0x11dc26b89ca805b 0x221400385ad003e 0xf0425e8ab31032 0x6d401686af1106) (w 0x4c40de8003031a 0x24d449b89311192 0xcfc031892f127a 0x3401580050a8a))))) (q (q (q (q (w 0x292c40c8933000e 0x157400b402d9032 0xba429481ea802f 0x102c208836508f2) (w 0x23040ce833b097e 0x5c49681fd0c9e 0x4c43628003003e 0x222c2a287b900c6)) (q (w 0x6f4287883501de 0x3449e8007126a 0x2214497802d126e 0x5e0158819031a) (w 0x6741b283670b69 0x8941be80630a52 0x24a42a4836d1546 0x4c436281bd002e))) (q (q (w 0x24f449a89371192 0x143c40287c7125e 0x2064003800d0056 0x2064525802d0b76) (w 0x1c0098130801b 0x24da001c00d0006 0x143c41a89350142 0x1422009c819000e)) (q (w 0x4c0e887ad0ab2 0x206400680030fc2 0xc9c2ac892c802f 0x340de88a50026) (w 0x5c571881910e2 0x1a02009c8190006 0x189425c806106ca 0x2294494859f1776)))) (q (q (q (w 0x18c0d48935127a 0xbb45208079126e 0x340de88190ca2 0x1f8400380030026) (w 0x3b4172870a8007 0x1f84504400d8de2 0x4c406e80010027 0x16b40068003037a)) (q (w 0x6098800705f2 0x1aec17f83190db5 0x2f3c2e784670402 0x842f580dd0b62) (w 0x144c3b580070002 0x60988003037a 0x45c23386bb17bd 0x17ac06e80070b62))) (q (q (w 0x17ac3ae80030262 0x1a1c61c88ec802f 0x206446587e10012 0xafc28a8341000e) (w 0x144c3b58b3b01f6 0x9ac1a64009837a 0x20743a2823f06d2 0x232c17086ab044e)) (q (w 0x232449a80a51266 0x50457a85130e4a 0xa00fc5150682 0x2418c800114ca) (w 0x4c4001811f0262 0xa409940018002 0xbe440c80010bd6 0x6098800301ba)))))) (q (q (q (q (q (w 0x6f415f83570025 0x403185130ed6 0x7c001813101ba 0x1b9440c81bd057e) (w 0x3400381310d8a 0x4c400382f90b5a 0x60018131002e 0x2649d889b0149)) (q (w 0x14541a088190021 0x1da006c0070002 0x4615f8b3b06ae 0x1eac2b381510999) (w 0x540f98101064e 0x12f400882270e7a 0x1a7c350813b0d0e 0x24cc465893d114a))) (q (q (w 0x27344648935014a 0x1fd457a85130ed6 0xafc0a086c50a3e 0x463f085150682) (w 0x1c0008819037a 0x454007400d801a 0xc40c87e1110a 0x40068063000a)) (q (w 0x23b2006c1bd000e 0x1bfc34b80c1001e 0x9c008400f85f2 0x1a1c00484bd001e) (w 0x206448a88cb057e 0x428a8341001a 0x15840894009800e 0x24b42c186a51116)))) (q (q (q (w 0x23b4018871d0222 0x24bc452801d0036 0xc17c88191262 0x144c4e680090b5a) (w 0x360de80070002 0x144c4e680f90015 0x40038003037a 0x2e0048819003a)) (q (w 0x3342a0812b00bd 0x24cc452800b1252 0x16b417c88191192 0x1f840068009000e) (w 0x24b4073864c8017 0x164c2c483db11e2 0x17844948ab3059a 0x22940bb81150222))) (q (q (w 0x142d68885033e 0x24bc499802500c6 0x2c00380010fc2 0x4c40018819122a) (w 0x206401140098012 0x2400581a90006 0x80403e82fe8013 0x1dac005c5b11066)) (q (w 0x2f04342400d8a26 0x143c41a8a5f0c46 0x1422007c93d0082 0x11243f0805702ee) (w 0x245400682f9013a 0x1c00180090262 0x1f404f400d9032 0x3447687e1114a))))) (q (q (w 0x27340048131001e 0xc48a85130ed6 0x62006c8190002 0x24f448a80090fc2) (w 0x3e00680011032 0x3c2bb80db00c9 0xc40c800d000a 0x1609880090002)) (q (w 0x2c1c980410ca5 0x2409885eb000a 0x206448a85130ed6 0x6bc00380010006) (w 0x2f2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h95 h97 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3817,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1829 98),(R Z2699 u114 114)⟩,⟨⟨Z318,Z3940,Z318,Z318⟩,Z1158,Z2016,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,(R (R Z1364 u31 31) u59 59),Z2170,(R u63 Z3265 63)⟩,⟨⟨(R Z695 u46 46),Z4153,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1547,(R u63 Z2390 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),Z1880,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z347,Z3964,Z347,Z347⟩,Z1216,Z2045,Z2972⟩,⟨⟨Z554,Z4061,Z554,Z554⟩,(R Z1415 u32 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3335⟩,⟨(R u95 Z758 95),(R u95 Z1640 95),Z2488,Z3686⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u34 Z1917 34),Z2783⟩,⟨⟨Z402,(R Z3982 u23 23),Z402,Z402⟩,Z1251,Z2067,(R Z3016 u114 114)⟩,⟨⟨(R Z615 u108 108),Z4103,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1445,Z2276,Z3488⟩,⟨Z808,Z1746,(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3909,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2106,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,(R Z1498 u125 125),(R u110 Z2364 110),Z3572⟩,⟨Z827,Z1782,Z2656,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),(R Z1850 u108 108),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,(R u95 Z1169 95),Z2020,Z2946⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1369,Z2177,(R u63 Z3270 63)⟩,⟨⟨(R u110 Z716 110),Z4163,(R u110 Z716 110),(R u110 Z716 110)⟩,(R u127 (R u95 Z1589 95) 127),(R u63 Z2398 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z1887,Z2757⟩,⟨⟨Z352,Z3969,Z352,Z352⟩,Z1224,Z2052,Z2990⟩,⟨⟨Z559,(R Z4067 u32 32),Z559,Z559⟩,Z1429,Z2228,Z3385⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2513,Z3703⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R u98 Z1937 98),Z2793⟩,⟨⟨Z406,(R Z3987 u32 32),Z406,Z406⟩,Z1268,Z2080,Z3086⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,Z1455,(R (R Z2300 u46 46) u61 61),Z3495⟩,⟨Z814,Z1763,Z2630,Z3759⟩⟩,⟨⟨⟨Z276,Z3919,Z276,Z276⟩,(R u18 Z1089 18),Z1985,Z2898⟩,⟨⟨(R u65 Z449 65),(R Z4020 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R Z2115 u97 97),(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1510,(R u110 Z2369 110),Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2673,Z3792⟩⟩⟩,⟨⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z961,Z1860,Z2732⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,Z1198,Z2031,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,Z1375,(R Z2193 u59 59),Z3319⟩,⟨Z726,(R u127 (R u95 Z1597 95) 127),Z2435,Z3651⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,(R u82 Z1008 82),Z1894,Z2767⟩,⟨⟨Z363,Z3973,Z363,Z363⟩,Z1228,Z2056,Z2995⟩,⟨⟨Z575,(R Z4071 u32 32),Z575,Z575⟩,Z1436,Z2233,Z3456⟩,⟨Z782,(R u34 Z1719 34),(R (R Z2539 u97 97) u114 114),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3895,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,(R u110 (R u98 Z1948 98) 110),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z420 1),Z3998,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2089,(R Z3093 u59 59)⟩,⟨⟨Z630,Z4113,Z630,Z630⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z818,Z1768,(R Z2643 u119 119),Z3763⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3925 u32 32),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z488,(R Z4025 u23 23),Z488,Z488⟩,(R u82 Z1329 82),(R u34 Z2131 34),(R (R Z3202 u46 46) u61 61)⟩,⟨⟨Z663,Z4135,Z663,Z663⟩,Z1536,(R u110 Z2375 110),Z3589⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2681,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,Z1872,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,Z1211,Z2041,Z2966⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1394,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3327⟩,⟨(R Z749 u31 31),(R u95 Z1634 95),(R Z2459 u46 46),Z3680⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,(R u82 Z1012 82),(R Z1903 u97 97),Z2778⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,Z1233,Z2060,Z3003⟩,⟨⟨Z608,(R Z4076 u32 32),Z608,Z608⟩,Z1440,Z2240,Z3463⟩,⟨Z790,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3733⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3900 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z1959,Z2870⟩,⟨⟨(R u1 Z426 1),Z4006,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2096,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z634,Z4118,Z634,Z634⟩,(R u95 Z1484 95),(R u110 Z2359 110),Z3525⟩,⟨Z822,Z1778,Z2652,Z3771⟩⟩,⟨⟨⟨Z300,Z3931,Z300,Z300⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z2912⟩,⟨⟨(R Z510 u66 66),(R Z4030 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,(R u98 Z2151 98),(R u110 Z3223 110)⟩,⟨⟨Z667,Z4139,Z667,Z667⟩,Z1541,(R u110 Z2380 110),Z3596⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2692,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u98 Z1837 98),Z2700⟩,⟨⟨(R Z323 u23 23),Z3942,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u95 Z1160 95),Z2017,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,(R Z4035 u32 32),Z519,Z519⟩,(R (R Z1366 u31 31) u59 59),Z2171,(R u63 Z3266 63)⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,(R u127 (R u95 Z1583 95) 127),(R u63 Z2392 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1881,Z2753⟩,⟨⟨Z348,Z3965,Z348,Z348⟩,Z1218,Z2046,Z2977⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R Z1420 u32 32),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨(R u95 Z764 95),Z1646,Z2499,Z3688⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,(R Z1044 u23 23),(R u34 Z1918 34),Z2787⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,Z1254,Z2070,(R Z3017 u114 114)⟩,⟨⟨(R Z616 u108 108),Z4104,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1447,Z2294,Z3489⟩,⟨Z810,Z1751,(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3913,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),(R Z1982 u55 55),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z443 65),(R Z4017 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2109,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z646,Z4123,Z646,Z646⟩,Z1500,(R u110 Z2365 110),Z3574⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2665,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,Z1852,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z332,(R Z3946 u32 32),Z332,Z332⟩,(R u95 Z1172 95),Z2021,Z2947⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,Z1370,Z2183,(R u63 Z3272 63)⟩,⟨⟨Z718,Z4167,Z718,Z718⟩,(R u127 (R u95 Z1592 95) 127),(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1888,Z2761⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,Z1225,Z2053,Z2991⟩,⟨⟨Z564,(R Z4068 u32 32),Z564,Z564⟩,Z1430,Z2229,Z3390⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2525,Z3704⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,(R u110 (R u98 Z1942 98) 110),Z2794⟩,⟨⟨(R u1 Z408 1),(R Z3988 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1271,Z2083,Z3087⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,Z1464,(R Z2302 u61 61),Z3496⟩,⟨Z815,Z1764,Z2636,Z3760⟩⟩,⟨⟨⟨Z277,(R Z3922 u23 23),Z277,Z277⟩,(R u18 Z1094 18),Z1988,Z2901⟩,⟨⟨(R u65 Z450 65),(R Z4022 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2117,(R Z3199 u61 61)⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,(R Z1526 u32 32),(R u110 Z2370 110),Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2678,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,Z1866,Z2736⟩,⟨⟨Z340,Z3952,Z340,Z340⟩,Z1201,Z2033,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R u95 Z1379 95),(R Z2195 u59 59),Z3321⟩,⟨Z729,(R u127 (R u95 Z1598 95) 127),Z2453,Z3661⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,(R u82 Z1009 82),Z1898,Z2768⟩,⟨⟨Z373,Z3975,Z373,Z373⟩,Z1229,Z2057,Z2997⟩,⟨⟨Z588,(R Z4073 u32 32),Z588,Z588⟩,Z1437,Z2235,Z3458⟩,⟨Z784,(R u34 Z1720 34),(R u34 (R u18 Z2551 18) 34),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3896,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,(R u110 (R u98 Z1949 98) 110),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,Z2091,(R Z3094 u59 59)⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,(R (R Z1473 u31 31) u61 61),(R u110 Z2356 110),Z3506⟩,⟨Z819,Z1769,(R (R Z2645 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3928,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z489,(R Z4026 u23 23),Z489,Z489⟩,(R u82 Z1331 82),(R u34 Z2132 34),(R u110 Z3220 110)⟩,⟨⟨Z664,Z4136,Z664,Z664⟩,Z1538,(R u110 Z2376 110),Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2682,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,Z1874,(R Z2749 u119 119)⟩,⟨⟨Z344,Z3961,Z344,Z344⟩,Z1212,Z2042,Z2968⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1398,(R (R Z2218 u108 108) u111 111),Z3328⟩,⟨(R Z750 u31 31),(R u95 Z1635 95),Z2460,Z3682⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1021,Z1905,Z2779⟩,⟨⟨Z388,Z3979,Z388,Z388⟩,Z1235,Z2063,Z3004⟩,⟨⟨Z612,(R Z4077 u32 32),Z612,Z612⟩,Z1441,Z2241,Z3464⟩,⟨Z792,(R u98 Z1736 98),Z2594,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z1962,Z2871⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1296 18),Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z637,Z4119,Z637,Z637⟩,(R u95 Z1485 95),(R u110 Z2361 110),Z3546⟩,⟨Z823,Z1779,Z2653,Z3773⟩⟩,⟨⟨⟨Z307,Z3935,Z307,Z307⟩,Z1126,Z2011,Z2920⟩,⟨⟨Z512,(R Z4031 u23 23),Z512,Z512⟩,Z1349,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z668,Z4140,Z668,Z668⟩,Z1542,(R u110 Z2381 110),Z3598⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2693,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u98 Z1838 98),Z2706⟩,⟨⟨Z328,(R Z3943 u23 23),Z328,Z328⟩,(R u95 Z1163 95),Z2018,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2172,(R u63 Z3267 63)⟩,⟨⟨Z714,Z4158,Z714,Z714⟩,(R u127 (R u95 Z1586 95) 127),(R u63 Z2394 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),Z1882,Z2755⟩,⟨⟨Z350,(R Z3966 u32 32),Z350,Z350⟩,Z1222,Z2047,Z2978⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,Z1424,Z2224,Z3339⟩,⟨(R u95 Z767 95),Z1649,Z2511,Z3691⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1046 u23 23),(R u98 Z1932 98),Z2788⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,Z1259,Z2076,Z3071⟩,⟨⟨(R Z617 u108 108),Z4105,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1452,(R (R Z2297 u46 46) u61 61),Z3491⟩,⟨Z812,Z1752,(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z244,Z3914,Z244,Z244⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z446 65),(R Z4018 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R Z2112 u97 97),Z3177⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,Z1507,(R u110 Z2367 110),Z3575⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,Z2670,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1854,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,(R Z1178 u119 119),Z2025,Z2948⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R u95 Z1372 95),Z2185,Z3317⟩,⟨Z724,(R u127 (R u95 Z1594 95) 127),(R u63 Z2401 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1892,Z2762⟩,⟨⟨Z361,Z3971,Z361,Z361⟩,Z1226,Z2054,Z2992⟩,⟨⟨Z565,(R Z4069 u32 32),Z565,Z565⟩,Z1432,Z2230,Z3439⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R (R Z2537 u97 97) u114 114),Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,(R u98 Z1943 98),Z2795⟩,⟨⟨(R u1 Z414 1),Z3994,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,Z2086,Z3088⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R (R Z1469 u31 31) u61 61),(R u110 Z2307 110),Z3500⟩,⟨Z816,Z1765,(R (R Z2641 u119 119) u123 123),Z3761⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,(R u82 Z1103 82),Z1991,Z2904⟩,⟨⟨(R u65 Z452 65),(R Z4023 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),(R u34 Z2119 34),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,Z1533,(R u110 Z2371 110),Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2679,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,Z964,Z1867,Z2745⟩,⟨⟨Z341,Z3956,Z341,Z341⟩,(R (R Z1203 u23 23) u32 32),Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z539,(R Z4050 u32 32),Z539,Z539⟩,(R u95 Z1384 95),(R Z2196 u59 59),Z3323⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),(R Z2456 u46 46),Z3665⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,(R u82 Z1010 82),(R Z1899 u97 97),Z2773⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,Z1231,Z2058,Z2998⟩,⟨⟨Z597,(R Z4074 u32 32),Z597,Z597⟩,Z1438,Z2236,Z3460⟩,⟨Z786,(R u34 Z1723 34),(R u34 (R u18 Z2557 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3897,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u98 Z1950 98),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4000,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,Z2093,(R Z3096 u59 59)⟩,⟨⟨Z632,Z4115,Z632,Z632⟩,(R u95 Z1474 95),(R u110 Z2357 110),Z3521⟩,⟨Z820,Z1770,(R (R Z2646 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3929,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z497,(R Z4028 u23 23),Z497,Z497⟩,(R u82 Z1334 82),(R u34 Z2137 34),Z3221⟩,⟨⟨Z665,Z4137,Z665,Z665⟩,Z1539,(R u110 Z2377 110),Z3594⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2690,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),Z1875,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z345,Z3962,Z345,Z345⟩,Z1214,Z2043,Z2969⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1403,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3331⟩,⟨Z755,(R u95 Z1637 95),(R u110 Z2476 110),Z3683⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3877,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,(R u34 Z1906 34),Z2781⟩,⟨⟨Z400,Z3980,Z400,Z400⟩,Z1242,Z2064,Z3007⟩,⟨⟨(R Z613 u108 108),(R Z4078 u32 32),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1442,Z2242,Z3465⟩,⟨Z795,(R u98 Z1739 98),Z2597,Z3737⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3903 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z1965,Z2876⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2102,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z638,Z4120,Z638,Z638⟩,(R u95 Z1487 95),(R u110 Z2362 110),Z3551⟩,⟨Z824,Z1780,Z2654,Z3774⟩⟩,⟨⟨⟨Z309,Z3936,Z309,Z309⟩,Z1156,Z2013,Z2922⟩,⟨⟨Z513,(R Z4032 u23 23),Z513,Z513⟩,Z1355,(R u110 (R u98 Z2160 98) 110),(R u63 Z3235 63)⟩,⟨⟨Z677,Z4145,Z677,Z677⟩,Z1545,(R u63 Z2385 63),Z3613⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2696 u114 114),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u23 23),(R u98 Z1841 98),Z2710⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,(R u95 Z1166 95),Z2019,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,(R u95 Z1368 95),Z2174,(R u63 Z3269 63)⟩,⟨⟨(R u110 Z715 110),Z4160,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u127 (R u95 Z1588 95) 127),(R u63 Z2396 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),Z1886,Z2756⟩,⟨⟨Z351,Z3967,Z351,Z351⟩,Z1223,Z2051,Z2989⟩,⟨⟨Z558,(R Z4065 u32 32),Z558,Z558⟩,Z1427,Z2226,Z3341⟩,⟨(R Z772 u111 111),(R Z1658 u128 128),Z2512,Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R u110 (R u98 Z1936 98) 110),Z2789⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,Z1265,Z2077,Z3085⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1453,(R (R Z2299 u46 46) u61 61),Z3493⟩,⟨Z813,Z1754,Z2623,Z3758⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u18 Z1087 18),(R Z1984 u55 55),Z2897⟩,⟨⟨(R u65 Z447 65),(R (R Z4019 u23 23) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R Z2114 u97 97),Z3195⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,Z1509,(R u110 Z2368 110),Z3577⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2671,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3833,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,Z1855,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z335,Z3950,Z335,Z335⟩,Z1182,Z2028,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,(R u95 Z1373 95),(R Z2191 u59 59),Z3318⟩,⟨Z725,(R u127 (R u95 Z1595 95) 127),(R u63 Z2402 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z1893,Z2763⟩,⟨⟨Z362,Z3972,Z362,Z362⟩,Z1227,Z2055,Z2994⟩,⟨⟨Z569,(R Z4070 u32 32),Z569,Z569⟩,Z1433,Z2231,Z3447⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u97 97) u114 114),Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,(R u98 Z1944 98),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z417 1),Z3996,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2088,(R Z3092 u59 59)⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),(R u110 Z2309 110),Z3501⟩,⟨Z817,Z1766,(R (R Z2642 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z288,Z3924,Z288,Z288⟩,(R u82 Z1107 82),Z1997,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z486,(R Z4024 u23 23),Z486,Z486⟩,(R u82 Z1328 82),(R u34 Z2125 34),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,Z1535,(R u110 Z2374 110),Z3585⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2680,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,Z1868,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z342,Z3957,Z342,Z342⟩,Z1210,Z2040,Z2965⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,(R Z1391 u123 123),Z2211,Z3325⟩,⟨(R Z748 u31 31),(R u95 Z1600 95),(R Z2458 u46 46),Z3670⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,(R u82 Z1011 82),(R Z1900 u97 97),Z2776⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,Z1232,Z2059,Z3001⟩,⟨⟨Z605,(R Z4075 u32 32),Z605,Z605⟩,Z1439,Z2239,Z3462⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3725⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3899,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,Z1958,Z2859⟩,⟨⟨(R u1 Z424 1),Z4005,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2094,Z3112⟩,⟨⟨Z633,Z4116,Z633,Z633⟩,(R u95 Z1475 95),(R u110 Z2358 110),Z3524⟩,⟨Z821,Z1777,Z2647,Z3769⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3930,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z498,(R Z4029 u23 23),Z498,Z498⟩,Z1337,(R u110 (R u98 Z2148 98) 110),(R u110 Z3222 110)⟩,⟨⟨Z666,Z4138,Z666,Z666⟩,Z1540,(R u110 Z2379 110),Z3595⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2691,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z1877,(R Z2751 u125 125)⟩,⟨⟨Z346,(R Z3963 u23 23),Z346,Z346⟩,Z1215,Z2044,Z2971⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,Z1404,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨(R u95 Z756 95),(R u95 Z1638 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3684⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R u34 Z1911 34),Z2782⟩,⟨⟨Z401,(R Z3981 u23 23),Z401,Z401⟩,Z1248,Z2065,(R Z3015 u114 114)⟩,⟨⟨(R Z614 u108 108),Z4095,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1443,Z2247,Z3467⟩,⟨Z807,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3908,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z1971,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4009,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2103,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z639,Z4121,Z639,Z639⟩,Z1490,(R u110 Z2363 110),Z3560⟩,⟨Z826,Z1781,Z2655,Z3784⟩⟩,⟨⟨⟨Z315,Z3938,Z315,Z315⟩,(R u95 Z1157 95),Z2014,Z2932⟩,⟨⟨Z517,(R Z4033 u23 23),Z517,Z517⟩,(R (R Z1363 u31 31) u59 59),(R u110 (R u98 Z2161 98) 110),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z694 u46 46),Z4147,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1546,(R u63 Z2388 63),Z3620⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1828 98),(R Z2697 u114 114),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
