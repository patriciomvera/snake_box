import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12148170901) (lf 6510338139) (lf 123157785346106)) (node (lf 14161436819) (lf 139100906021037) (lf 62129722499121) (lf 14161436819)) (node (lf 2214830105) (lf 6241787981) (lf 3514795) (lf 2214830105)) (node (lf 1053944578930204810) (lf 1777863) (lf 3441003) (lf 1053944578930204810))) (node (node (lf 11208417415) (lf 466997) (lf 123709823844512) (lf 128657491050586)) (node (lf 101715094462613) (lf 869298094524989600) (lf 203417436438578) (lf 101715094462613)) (node (lf 12081004712) (lf 114912858300559) (lf 3162411) (lf 12081004712)) (node (lf 1433647) (lf 123709622493337) (lf 3408249) (lf 1433647))) (node (node (lf 10403045515) (lf 1414163272303001626) (lf 1630362445917470794) (lf 10403045515)) (node (lf 3959644171) (lf 13490512007) (lf 14020102025498824900700) (lf 3959644171)) (node (lf 7046832169) (lf 132505178595529) (lf 3178813) (lf 7046832169)) (node (lf 1450033) (lf 1810525) (lf 3539327) (lf 1450033))) (node (node (lf 9961593105863866925062) (lf 68723570860085) (lf 13429788191944845393964) (lf 9961593105863866925062)) (node (lf 103914654638235) (lf 8560262142083443769480) (lf 8658067553) (lf 103914654638235)) (node (lf 58827831894059) (lf 5973385299) (lf 3277139) (lf 58827831894059)) (node (lf 434227) (lf 123709890977949) (lf 119856968712216) (lf 434227)))) (node (node (node (lf 9799024774) (lf 16443187381) (lf 778331) (lf 113262583201856)) (node (lf 86321931657363) (lf 106115557073053) (lf 13577380161132188794928) (lf 86321931657363)) (node (lf 6509830169) (lf 14832738507) (lf 3178773) (lf 6509830169)) (node (lf 7315234859) (lf 1728663) (lf 3178861) (lf 7315234859))) (node (node (lf 92919001325703) (lf 466985) (lf 196819561496646) (lf 131956428636256)) (node (lf 7969822190145161576596) (lf 106115221553312) (lf 958549) (lf 7969822190145161576596)) (node (lf 335911) (lf 114363102478478) (lf 3457327) (lf 335911)) (node (lf 1360113478899417126) (lf 12765570287955625000986) (lf 3219847) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 103916399648923) (lf 130307900137643) (lf 13624369291)) (node (lf 102814874558611) (lf 5973286983) (lf 139104664527037) (lf 102814874558611)) (node (lf 15637749927) (lf 1008921229322191048) (lf 3408193) (lf 15637749927)) (node (lf 62126769446953) (lf 68725718605909) (lf 1523770) (lf 62126769446953))) (node (node (lf 113259295359110) (lf 68723839311925) (lf 132507057873069) (lf 113259295359110)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 8657969249) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 6241820693) (lf 3473755) (lf 10994736874783114616842)) (node (lf 417811) (lf 121510733389981) (lf 138548666662936) (lf 417811)))) (node (node (node (lf 2617434119) (lf 3825524759) (lf 106390194929471084095537184) (lf 131954281152576)) (node (lf 1237015) (lf 9298010295745849426076) (lf 132506990739664) (lf 1237015)) (node (lf 123708011454621) (lf 14027432077) (lf 3408159) (lf 123708011454621)) (node (lf 11879686315) (lf 6510288981) (lf 3285391) (lf 11879686315))) (node (node (lf 109962438189190) (lf 106115288703129) (lf 1908841) (lf 138554572243056)) (node (lf 1269787) (lf 1745097) (lf 16443408564) (lf 1269787)) (node (lf 319495) (lf 53331750412365) (lf 3359031) (lf 319495)) (node (lf 97318524510375) (lf 121510733439131) (lf 3441021) (lf 97318524510375))) (node (node (lf 1171471) (lf 103366643826858) (lf 15772237994) (lf 1171471)) (node (lf 120409073885339) (lf 15638012103) (lf 139104597278908) (lf 120409073885339)) (node (lf 12416524425) (lf 6107603027) (lf 3178821) (lf 12416524425)) (node (lf 132503030849705) (lf 53332555767837) (lf 1835104) (lf 132503030849705))) (node (node (lf 3422773267) (lf 95509714816837451367415836) (lf 139104396091565) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 120410416439435) (lf 3187075) (lf 8117414157133615890572)) (node (lf 129204361732267) (lf 14295916693) (lf 3375457) (lf 129204361732267)) (node (lf 1482805) (lf 139103322218701) (lf 119857237147676) (lf 1482805)))) (node (node (node (lf 13355786375) (lf 170428060712982) (lf 123709890961569) (lf 128656685744206)) (node (lf 10268893331) (lf 11806492703664571351072) (lf 1085497268139327664) (lf 10268893331)) (node (lf 160532187676712) (lf 43435743043599) (lf 3178789) (lf 160532187676712)) (node (lf 11879686285) (lf 14564368537) (lf 3391859) (lf 11879686285))) (node (node (lf 5033385995) (lf 33539064487979) (lf 132506789159081) (lf 5033385995)) (node (lf 6107144219) (lf 5302181895) (lf 1693423835615526968) (lf 6107144219)) (node (lf 1384489) (lf 62128917192777) (lf 3522871) (lf 1384489)) (node (lf 96768768688294) (lf 990912328639266970) (lf 3408255) (lf 96768768688294))) (node (node (lf 3154239495) (lf 102816283967642) (lf 62129722712109) (lf 3154239495)) (node (lf 981870491076804746) (lf 14027399305) (lf 1056863) (lf 981870491076804746)) (node (lf 32438747504683) (lf 14698586323) (lf 3342661) (lf 32438747504683)) (node (lf 1080961229026328744) (lf 105181121517887267174711324) (lf 85772107743256) (lf 1080961229026328744))) (node (node (lf 10403111059) (lf 106115557187741) (lf 1135039063399170220) (lf 10403111059)) (node (lf 1288081172622163982) (lf 1053955576194228362) (lf 3326211) (lf 1288081172622163982)) (node (lf 129204361715851) (lf 14832803989) (lf 3424615) (lf 129204361715851)) (node (lf 7852236853) (lf 139103053652125) (lf 138548935098396) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 6510338127) (lf 128655343566906)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 62129454063665) (lf 7748434236364146507923)) (node (lf 4362346525) (lf 7315529805) (lf 3547567) (lf 4362346525)) (node (lf 3288703019) (lf 14564253847) (lf 3457387) (lf 3288703019))) (node (node (lf 13355901063) (lf 4362543145) (lf 123709823778976) (lf 131956025983066)) (node (lf 101715094462601) (lf 106115490054320) (lf 203416228479026) (lf 101715094462601)) (node (lf 1368103) (lf 113813078204559) (lf 3244331) (lf 1368103)) (node (lf 26941189349391) (lf 123709622395033) (lf 3424633) (lf 26941189349391))) (node (node (lf 11476787339) (lf 1414163272302936090) (lf 1630362445917470762) (lf 11476787339)) (node (lf 6107127819) (lf 13893165191) (lf 14020102025498824900668) (lf 6107127819)) (node (lf 11879653543) (lf 132506252353743) (lf 3277117) (lf 11879653543)) (node (lf 35737416622125) (lf 53332555817037) (lf 1245208) (lf 35737416622125))) (node (node (lf 113811198697611) (lf 68723570860077) (lf 13429788193594314162220) (lf 113811198697611)) (node (lf 121506840682651) (lf 1663051) (lf 1056881) (lf 121506840682651)) (node (lf 58827026554891) (lf 6241820755) (lf 3342675) (lf 58827026554891)) (node (lf 3557187603) (lf 139103053766869) (lf 123155503644696) (lf 3557187603)))) (node (node (node (lf 1543626759) (lf 12685058197) (lf 778319) (lf 119859653066816)) (node (lf 99516339658901) (lf 139101174472877) (lf 13577380161131920359472) (lf 99516339658901)) (node (lf 6510092321) (lf 15906480331) (lf 3244315) (lf 6510092321)) (node (lf 4094042157) (lf 1630359) (lf 3244397) (lf 4094042157))) (node (node (lf 110511187370119) (lf 466969) (lf 196819561496614) (lf 138553498501216)) (node (lf 7969822186296669536392) (lf 630857) (lf 8389566517) (lf 7969822186296669536392)) (node (lf 3154436103) (lf 114363102445710) (lf 3506479) (lf 3154436103)) (node (lf 1360113478899417102) (lf 12765570287955624935450) (lf 3375485) (lf 1360113478899417102))) (node (node (lf 13624500363) (lf 103916399583387) (lf 15839617226) (lf 13624500363)) (node (lf 120407060603027) (lf 7047028807) (lf 139104127525053) (lf 120407060603027)) (node (lf 12416589993) (lf 1080978823360118984) (lf 3440961) (lf 12416589993)) (node (lf 106114751783085) (lf 68725718605901) (lf 1572928) (lf 106114751783085))) (node (node (lf 1204243) (lf 35738221912093) (lf 139104127639757) (lf 1204243)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 8657969217) (lf 8117288054694580748428)) (node (lf 10994736881380184383498) (lf 14564368595) (lf 3490139) (lf 10994736881380184383498)) (node (lf 102816485367955) (lf 139103053766813) (lf 102265050841116) (lf 102816485367955)))) (node (node (node (lf 4765048839) (lf 3422871575) (lf 106390194929471084095471648) (lf 138551351017536)) (node (lf 204823) (lf 9298023808193998979228) (lf 132506990739632) (lf 204823)) (node (lf 123708011454617) (lf 15906611405) (lf 3440927) (lf 123708011454617)) (node (lf 12684992683) (lf 6510288969) (lf 3375473) (lf 12684992683))) (node (node (lf 2885804043) (lf 106115288604825) (lf 925801) (lf 2885804043)) (node (lf 1946378259) (lf 1745101) (lf 1693423836420964440) (lf 1946378259)) (node (lf 96218610196615) (lf 53331750412361) (lf 3408183) (lf 96218610196615)) (node (lf 97318524510351) (lf 121510733373595) (lf 3539325) (lf 97318524510351))) (node (node (lf 3154239499) (lf 103366643826842) (lf 1941613) (lf 3154239499)) (node (lf 120409073868947) (lf 13490512009) (lf 139104060407996) (lf 120409073868947)) (node (lf 15637881001) (lf 5704933395) (lf 3195205) (lf 15637881001)) (node (lf 132504104607919) (lf 68725987057741) (lf 1917034) (lf 132504104607919))) (node (node (lf 10134659219) (lf 95509714830349899516968988) (lf 1135039063399416012) (lf 10134659219)) (node (lf 1812127759) (lf 129206509461643) (lf 3227907) (lf 1812127759)) (node (lf 129205167038635) (lf 14832836821) (lf 3408225) (lf 129205167038635)) (node (lf 4094074931) (lf 123709890863261) (lf 123155772080156) (lf 4094074931)))) (node (node (node (lf 10134610055) (lf 170427658059798) (lf 123709890896033) (lf 131955220676686)) (node (lf 10268893319) (lf 11806492703664571285536) (lf 6644457523) (lf 10268893319)) (node (lf 1417385) (lf 12322848423588720623630) (lf 3260709) (lf 1417385)) (node (lf 15906250925) (lf 15101272265) (lf 3424627) (lf 15906250925))) (node (node (lf 9597722763) (lf 33539064487963) (lf 16108036264) (lf 9597722763)) (node (lf 50031738724379) (lf 1468216364308684806) (lf 2072701) (lf 50031738724379)) (node (lf 3288670247) (lf 123709085573325) (lf 3391803) (lf 3288670247)) (node (lf 96768768688270) (lf 120960977617050) (lf 3441023) (lf 96768768688270))) (node (node (lf 5301723143) (lf 1548349) (lf 68726792478797) (lf 5301723143)) (node (lf 981886983751221386) (lf 15638143177) (lf 25636634718) (lf 981886983751221386)) (node (lf 58827026571307) (lf 14295916691) (lf 3211591) (lf 58827026571307)) (node (lf 1080969475564863656) (lf 123709890978005) (lf 102264782405656) (lf 1080969475564863656))) (node (node (lf 12013723795) (lf 139101174472891) (lf 1974385) (lf 12013723795)) (node (lf 1288081172622131214) (lf 1053962173263995018) (lf 3350935) (lf 1288081172622131214)) (node (lf 129205167022219) (lf 16443416725) (lf 3457383) (lf 129205167022219)) (node (lf 93091568025198314593337364) (lf 9298167940976811344076) (lf 105565599039546) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 794719) (lf 131953878499386)) (node (lf 1220629) (lf 106115557138589) (lf 13577380161132188991568) (lf 1220629)) (node (lf 6509830173) (lf 7315628109) (lf 3383707) (lf 6509830173)) (node (lf 4094009387) (lf 1777815) (lf 3506539) (lf 4094009387))) (node (node (lf 13356032135) (lf 4362543129) (lf 123709555343520) (lf 138553095848026)) (node (lf 6789122479188201341064) (lf 106115490054304) (lf 2007157) (lf 6789122479188201341064)) (node (lf 3154452519) (lf 114363102478534) (lf 3309867) (lf 3154452519)) (node (lf 26941189316623) (lf 1794139) (lf 3449251) (lf 26941189316623))) (node (node (lf 13624270987) (lf 1414162721943142426) (lf 1630362445917274154) (lf 13624270987)) (node (lf 6107389979) (lf 113263121064070) (lf 14020102025498824769596) (lf 6107389979)) (node (lf 12416524455) (lf 132506252353741) (lf 3350935) (lf 12416524455)) (node (lf 35737416622121) (lf 68725987057755) (lf 1277980) (lf 35737416622121))) (node (node (lf 113811198697607) (lf 68723570860061) (lf 139104396091627) (lf 113811198697607)) (node (lf 103914386186389) (lf 58829979639883) (lf 1056865) (lf 103914386186389)) (node (lf 58827831861259) (lf 7852433491) (lf 3359067) (lf 58827831861259)) (node (lf 3959840787) (lf 121510733455517) (lf 128653061865496) (lf 3959840787)))) (node (node (node (lf 2617368583) (lf 16443220149) (lf 1843297) (lf 123158187999296)) (node (lf 117108525703317) (lf 139101174472861) (lf 132507057856689) (lf 117108525703317)) (node (lf 106113677893785) (lf 14832771277) (lf 3375389) (lf 106113677893785)) (node (lf 7315267629) (lf 118761350283414) (lf 3309933) (lf 7315267629))) (node (node (lf 110512261243017) (lf 4362543157) (lf 196819561267238) (lf 131957099724906)) (node (lf 7969822190145161576584) (lf 178126521466952) (lf 139104664330421) (lf 7969822190145161576584)) (node (lf 385063) (lf 113813011087502) (lf 3522863) (lf 385063)) (node (lf 1360113478899384334) (lf 12765570287405265141786) (lf 3391869) (lf 1360113478899384334))) (node (node (lf 95118293049483) (lf 102816351084699) (lf 15839617194) (lf 95118293049483)) (node (lf 102814874558603) (lf 14027399367) (lf 139104597410012) (lf 102814874558603)) (node (lf 11879653513) (lf 1080987069898653896) (lf 3522881) (lf 11879653513)) (node (lf 132503030849709) (lf 68725718605853) (lf 1687630) (lf 132503030849709))) (node (node (lf 3422740499) (lf 68723839311917) (lf 139104127639725) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 8657838145) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 14832804051) (lf 3244381) (lf 102816082665643)) (node (lf 12483723443) (lf 139103322218709) (lf 105563585773596) (lf 12483723443)))) (node (node (node (lf 9597689991) (lf 170428060811302) (lf 106390194929471083827036192) (lf 119860592590926)) (node (lf 188435) (lf 1581121) (lf 132506990543024) (lf 188435)) (node (lf 105563922071704) (lf 1695823) (lf 3490079) (lf 105563922071704)) (node (lf 15906218155) (lf 6510288921) (lf 3457393) (lf 15906218155))) (node (node (lf 5033287691) (lf 101716906541208) (lf 860233) (lf 5033287691)) (node (lf 1946378251) (lf 14228750536) (lf 1693423836420964408) (lf 1946378251)) (node (lf 11275657350) (lf 62128917192783) (lf 3424567) (lf 11275657350)) (node (lf 97318524477583) (lf 120410684874907) (lf 3359103) (lf 97318524477583))) (node (node (lf 5301723147) (lf 103366643761306) (lf 68727060930667) (lf 5301723147)) (node (lf 120409073868939) (lf 14564335817) (lf 1139544861982818492) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 3227973) (lf 8560118009301034123400)) (node (lf 132504104607917) (lf 53332555702301) (lf 1966192) (lf 132504104607917))) (node (node (lf 10403094675) (lf 106115557187765) (lf 1080994218401956012) (lf 10403094675)) (node (lf 1288047087359016974) (lf 129207314768011) (lf 3260675) (lf 1288047087359016974)) (node (lf 102816082649227) (lf 16443449557) (lf 3490145) (lf 102816082649227)) (node (lf 4094107701) (lf 139103322218653) (lf 128653330300956) (lf 4094107701)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 123709622460577) (lf 138552290541646)) (node (lf 83573018345606) (lf 11806492703664302850080) (lf 203417436569682) (lf 83573018345606)) (node (lf 1482921) (lf 12322848423038629232654) (lf 3309861) (lf 1482921)) (node (lf 15906349229) (lf 15101272217) (lf 3252619) (lf 15906349229))) (node (node (lf 10403029131) (lf 32439015923739) (lf 15638003880) (lf 10403029131)) (node (lf 3959644179) (lf 13893181639) (lf 68727329366109) (lf 3959644179)) (node (lf 3825541159) (lf 132505178595533) (lf 3506491) (lf 3825541159)) (node (lf 96768768655502) (lf 120960977551514) (lf 3473791) (lf 96768768655502))) (node (node (lf 43433863536647) (lf 35738222026805) (lf 68726792478765) (lf 43433863536647)) (node (lf 85835946946058649289785356) (lf 14564270217) (lf 1056893) (lf 85835946946058649289785356)) (node (lf 58827831877675) (lf 14698569875) (lf 3342663) (lf 58827831877675)) (node (lf 1466419) (lf 123709890977997) (lf 105563317338136) (lf 1466419))) (node (node (lf 12013756563) (lf 103916399665309) (lf 62129722695761) (lf 12013756563)) (node (lf 1288081172219478030) (lf 5436448843) (lf 3449251) (lf 1288081172219478030)) (node (lf 837765199746654346) (lf 14564352199) (lf 3359083) (lf 837765199746654346)) (node (lf 12416622771) (lf 8265136760400524181660) (lf 113262180548666) (lf 12416622771))))) (node (node (node (node (lf 1204363) (lf 12416622741) (lf 6376087631) (lf 138550948364346)) (node (lf 10182981059645284720658) (lf 139101174472885) (lf 13577380161132188991536) (lf 10182981059645284720658)) (node (lf 4362346521) (lf 14027432139) (lf 3244303) (lf 4362346521)) (node (lf 3020251149) (lf 1728711) (lf 3539307) (lf 3020251149))) (node (node (lf 7305658333200028598407) (lf 532537) (lf 876643) (lf 128657893703776)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 1024117) (lf 7969714099905612644488)) (node (lf 3154452519) (lf 936862535504150670) (lf 3408175) (lf 3154452519)) (node (lf 25841409253391) (lf 12765570287955625001034) (lf 3187075) (lf 25841409253391))) (node (node (lf 11476885643) (lf 103916399648939) (lf 1630361895557480490) (lf 11476885643)) (node (lf 85232590957988797898440714) (lf 1646665) (lf 139104664527069) (lf 85232590957988797898440714)) (node (lf 11342766217) (lf 132506252353737) (lf 3375425) (lf 11342766217)) (node (lf 62126769446959) (lf 53332555816989) (lf 1425454) (lf 62126769446959))) (node (node (lf 95667109314694) (lf 35738221977629) (lf 132507057873101) (lf 95667109314694)) (node (lf 121508719730837) (lf 58829979607051) (lf 1056833) (lf 121508719730837)) (node (lf 10994520702001000833034) (lf 7852466261) (lf 3391835) (lf 10994520702001000833034)) (node (lf 483379) (lf 139103053766861) (lf 131951596797976) (lf 483379)))) (node (node (node (lf 4764852231) (lf 16443154581) (lf 53332287299617) (lf 128655746220096)) (node (lf 954862087519248530) (lf 139100905971869) (lf 132507057660081) (lf 954862087519248530)) (node (lf 123705863938201) (lf 15906513101) (lf 3359007) (lf 123705863938201)) (node (lf 7315365933) (lf 1777753) (lf 3342701) (lf 7315365933))) (node (node (lf 92369178402950) (lf 4362543145) (lf 196819158614054) (lf 138554169589866)) (node (lf 7969822190145161560200) (lf 1679561) (lf 16913440948) (lf 7969822190145161560200)) (node (lf 3154436103) (lf 1712209) (lf 3424565) (lf 3154436103)) (node (lf 1360112928808026126) (lf 121510733439179) (lf 3416479) (lf 1360112928808026126))) (node (node (lf 112711552966797) (lf 846779546229620890) (lf 129758144315562) (lf 112711552966797)) (node (lf 120407060603019) (lf 14564270279) (lf 139104597409980) (lf 120407060603019)) (node (lf 15637815465) (lf 1728595) (lf 3547567) (lf 15637815465)) (node (lf 106114751783081) (lf 68725987057749) (lf 1785946) (lf 106114751783081))) (node (node (lf 5570224147) (lf 68723839311901) (lf 139104396091597) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 3162371) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 16443416787) (lf 3318163) (lf 96218878664843)) (node (lf 12081062034) (lf 123709890928797) (lf 113260167282716) (lf 12081062034)))) (node (node (node (lf 11208302727) (lf 170428060811286) (lf 123709890961617) (lf 123159127523406)) (node (lf 188423) (lf 35738222010401) (lf 132506722107568) (lf 188423)) (node (lf 123156108116120) (lf 44535523139599) (lf 3522847) (lf 123156108116120)) (node (lf 12685025453) (lf 15101272277) (lf 3482023) (lf 12685025453))) (node (node (lf 2885902347) (lf 1531963) (lf 860201) (lf 2885902347)) (node (lf 3959660571) (lf 1630279) (lf 1693423836420833336) (lf 3959660571)) (node (lf 11678310534) (lf 62128917192781) (lf 3506487) (lf 11678310534)) (node (lf 792729753094504590) (lf 120960977617098) (lf 3383707) (lf 792729753094504590))) (node (node (lf 43433863536651) (lf 846779546229620890) (lf 62129722712141) (lf 43433863536651)) (node (lf 837755303000948874) (lf 15638077641) (lf 1139544861982818492) (lf 837755303000948874)) (node (lf 1400875) (lf 1522266157712302098) (lf 3293509) (lf 1400875)) (node (lf 132504104607913) (lf 68725987057693) (lf 2064508) (lf 132504104607913))) (node (node (lf 12013707411) (lf 106115557187757) (lf 1135037413930401964) (lf 12013707411)) (node (lf 1288081172622163990) (lf 981897982156300426) (lf 3293443) (lf 1288081172622163990)) (node (lf 129205167055019) (lf 16443482325) (lf 3514795) (lf 129205167055019)) (node (lf 7852204085) (lf 139103053717661) (lf 131951865233436) (lf 7852204085)))) (node (node (node (lf 13355835527) (lf 4362543157) (lf 123709823844560) (lf 123159932829786)) (node (lf 84122774184073) (lf 106115288670369) (lf 203417436569650) (lf 84122774184073)) (node (lf 1482925) (lf 114912858300615) (lf 3326245) (lf 1482925)) (node (lf 15906218125) (lf 14564270233) (lf 3375481) (lf 15906218125))) (node (node (lf 11476770955) (lf 1414163272303001642) (lf 1925227) (lf 11476770955)) (node (lf 6107127827) (lf 113812943986823) (lf 68727329235005) (lf 6107127827)) (node (lf 3825606697) (lf 123709085573321) (lf 3522875) (lf 3825606697)) (node (lf 96218677297294) (lf 120410617757850) (lf 3506559) (lf 96218677297294))) (node (node (lf 5301985295) (lf 35738222026797) (lf 13429734148749316948012) (lf 5301985295)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 8658067569) (lf 85837127663781805736280076)) (node (lf 32438747488267) (lf 119860996235410) (lf 3490127) (lf 32438747488267)) (node (lf 3959857203) (lf 139103322218715) (lf 113259898847256) (lf 3959857203))) (node (node (lf 14161240211) (lf 139100906021045) (lf 62129722695729) (lf 14161240211)) (node (lf 1318945) (lf 7315497035) (lf 3482023) (lf 1318945)) (node (lf 1053937981860438154) (lf 1777875) (lf 3391851) (lf 1053937981860438154)) (node (lf 12685058227) (lf 9298154428528259072156) (lf 119859250413626) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ce2e381c70b95 0xca231ac2d50569 0x2231bc32d059a 0x16dc28746398136) (w 0x18ee07b85470a1f 0x179a31ec5b70a8d 0x19a31fc629072a 0x140c2a646418086)) (q (w 0x190e1ca85c28a9b 0xad22d1c5a50b45 0x101420a4645873e 0x14142da84da8c8f) (w 0x167a324c59f0a0b 0x16dc2da464b8b6e 0x1054326c4db0ae2 0x15ee27f857a8c9f))) (q (q (w 0x192c2984651885e 0x194e17783b68c97 0xcac32ac3070c69 0x19662db85928caf) (w 0x140c28b465b8b6a 0x15542ce858a8a2f 0x6fa230c2ad08c2 0x4b40d4465d82ee)) (q (w 0x192632484b68cbf 0x14042dfc5bf09b5 0x50c09a46618a2a 0x3e2331c1bb037e) (w 0x195c1964665818a 0x199e08585d08caf 0x1242334c2270429 0xa34077466b88ca)))) (q (q (q (w 0x108c1b586548cdb 0x19561de83bb0842 0x181a337c4650895 0x482303c61304f2) (w 0xa0c2fd46718462 0x15ca2fdc607051a 0x15d22b9c5ad0b5e 0x75c15446078aee)) (q (w 0x19d61a384248ce7 0x4822afc5770abd 0x13f429a4677850e 0x32c067800889fb) (w 0x32406680088197 0x15962db85648a6b 0x14ea33cc5010a79 0x19ee288853b8b5e))) (q (q (w 0x156233cc6790ad5 0x19f628f82ad09f6 0xfb433fc33f0569 0x1a06210842507e2) (w 0x136a33fc3dd0cfd 0xcec21145bb8b76 0xe8c1d082b507e2 0xfb415a46838d02)) (q (w 0x66c153468587e2 0x19c2343c28b09a6 0xba41de46898466 0xe64322468b87ce) (w 0x1a3627f85288c8b 0x14c2347c33b0569 0x14c610c85470b6e 0x16f2348c4fd0a25))))) (q (q (q (q (w 0x14a626d85290b2e 0x140c2964693835a 0x1a560e582a68a5b 0xf9c15a46978516) (w 0x1a6e2d785ac8d33 0x183228ac5010a29 0x15d4209469d844e 0x73c09045018a02)) (q (w 0x1a7e13b86888aeb 0xab2350c1cb0241 0x8cc09046a38aa2 0x46427d851e8d4b) (w 0x147e17883bc89f7 0x94a350c1cf0d41 0x5d400446a784f6 0x1aae0bb81b88d53))) (q (q (w 0xa8a356c177089d 0x14ec29946af83a6 0x1a12358c21b0482 0x16bc2b346b3868e) (w 0x1ad60ea82a68acf 0x39c04746b78516 0x19a35cc20b06f2 0x1aee1958325008a)) (q (w 0xeda35cc0730d71 0x18f42da46bd85e2 0x10b22dac4db0536 0x109c313463d8866) (w 0x17cc05c861e8d7f 0x124c16b843c8d83 0x198407d46c3892a 0x138c27286288cc3)))) (q (q (q (w 0xb5416d84968d8b 0x13fe27f85948d8f 0x17cc31583cd0c3d 0xac4159834c8b2b) (w 0x16de2db857c8d93 0x1b2e08d811f0469 0x94412a807d03dd 0x166e2d2859a8d9b)) (q (w 0xcac196830705f5 0x15f632c857c8d9f 0x125c249830f08ed 0x125a368c1530cb3) (w 0xabc18786d3887a 0x1b4436ac6c308ee 0x1b5e161832a8da3 0xbe236cc3590719))) (q (q (w 0x1b6e1dd83bf0612 0xba419186450719 0x1b761ae8099077e 0xa4236fc4050ba1) (w 0x167c25c46e1840a 0x1b96197832a8dc7 0x1b9e0fe820504a5 0x4822d0c69b0b41)) (q (w 0x52c09046e98322 0x1bae0de81bf02da 0x94c12c819302fd 0x1bbe2d384ee8ddb) (w 0x1bc608c80010a32 0x12da379c15b02c6 0x16bc2cc44b7872a 0x1bd61ae86da8b33)))))) (q (q (q (q (q (w 0xc237bc0630011 0x89c30746f985ba 0x13c427780008df7 0x13c6011832a89df) (w 0x149a37ec1910301 0x1bf40de46ff8b5e 0xa4415146fd837e 0x46c08e81d70523)) (q (w 0x1c0e0ff81ee8e03 0xad2382c2c30d9d 0xc9423c87078682 0xef41c383590626) (w 0x140c29f4709877e 0x14fe25384c48a07 0x114225bc22b096d 0x1c22385c0470092))) (q (q (w 0xbbc228844b032a 0x125416b83488e13 0x11422843498926 0x89c14e470d8086) (w 0x1c46232844c8e1f 0x1332389c1770375 0xf8c34c471588ca 0xefa34cc3b707c7)) (q (w 0x12c238bc0d306ba 0x2641c6471986ea 0x1294268471b8c8a 0x34c1dd471d8782) (w 0x160e2cb85828e3f 0x165e0c981970375 0x12c2390c1430375 0x1c8e26984cd041a)))) (q (q (q (w 0x1112392c1e70481 0x16bc2bf472782c2 0xcaa299c5330e53 0x80c0f7472b8682) (w 0x1cbe24784748e5b 0x134a2bfc6ff0afd 0x129c30e46ff86ee 0x19fe1ed867e8e63)) (q (w 0x107a399c421084a 0x9ec26847358686 0x12260e084888e6f 0x175239cc1c70ba9) (w 0x16942bc473b8c66 0x1cf61ee82b48af3 0xc9239fc3730569 0x47c0ed4741857a))) (q (q (w 0x12540a7843c8e87 0xe6c15a47458922 0xd0c24a4747872e 0x1d2e16782b48e93) (w 0x1cf23a6c36d0569 0x109c307474f87b6 0x13440ce84748ea3 0xcfc3474753899a)) (q (w 0xcfc19d874c8d1f 0xaa410282a68e9b 0x47408f81d90eab 0x437785508eaf) (w 0x7943784551855a 0xa2407446ef83be 0x52c11a404d809a 0xad23acc2a7054a))))) (q (q (q (q (w 0xc34210475b868e 0x19f408c475d884a 0xaa40cb82a48cfb 0x108c16a8420832f) (w 0xdd61ba84cc8ebf 0x223b0c1450241 0xc923b1c041003a 0xf7c268476585de)) (q (w 0xefc18483ba8ecf 0x1dae25386488ed3 0x16e23b6c64d0821 0x136c1d3876f8ace) (w 0xedc02482f88ee3 0x1a4407d47738776 0x80c2584775842e 0x1de61a5841e8eef))) (q (q (w 0x11023bdc31308ed 0x31407b477d88aa 0x1e0608682a48eff 0xe8e1d183a10569) (w 0x1dea3adc3450eb5 0x1e0e24b84910336 0x1e16101820d04a1 0x6fa3c3c0b701ed)) (q (w 0x10419447218e42 0x54401847898092 0x1e36235844a8f17 0x1052348c691042d) (w 0x16e426d478f8666 0x1e4e0ca817c8f23 0x1e023cac3c50ed9 0x16bc2dc479784f2)))) (q (q (q (w 0xab22d6c4db0b5a 0x16ac26145598ab2 0x16e608986828b5f 0x1a0e23c819508a1) (w 0x9143ccc5030b81 0x153c29c479b89b6 0x136c10b85c10a73 0xca400f83248a9f)) (q (w 0xa923cec343003f 0xc3c20f479f8226 0x196c26d47a18626 0x1e8e21984288cb7) (w 0xab23d2c1fd0241 0xf741db45558aaa 0x3141d547a785da 0x155e2ab82ac8f53))) (q (q (w 0x15aa230c18d08c1 0x3541df456b8aee 0x15de3cc84da81ab 0xbda3ccc2b30695) (w 0x1eae226844b0096 0x482120c5770481 0x96c151457783aa 0x136c3b783a88f5b)) (q (w 0x1ebe1ed86528edf 0x223d8c27904a5 0xdb43bc47b380f6 0x1cee14a873a8ef3) (w 0x1dfa25bc4e5096d 0x10043ca477f8812 0x13de27b80008f2b 0x227cc4f90001))))))) (q (q (q (q (q (q (w 0x13d400044f389e6 0x13d628c81188003 0x46228cc51b0231 0x14bc0fd41198a3a) (w 0xab62a982ac83f7 0x136a28dc5c109b5 0x16940fd44db8b7a 0x14762d3852083f7)) (q (w 0x13ca156c5a90559 0x16742aa44f38b3a 0x62c880008a43 0x13da28cc5910a31) (w 0x15bc2ab44f78ade 0x13e62a284f88a5f 0x1cba2a2c36f0eed 0x13843ca4553861e))) (q (q (w 0x66c08d86d28aab 0x15be3a2855788ee 0x19f22c8c3130929 0xf242cec435086e) (w 0x1696023817e8793 0x169e129804701b1 0x16a6003807f0dd9 0x4822dec5050a8d)) (q (w 0x1b4e0ea85c183ae 0x482397c46f0e89 0x11417d477788e2 0x11da3cac32b064a) (w 0x1ed624884970336 0xa723dbc26d09f5 0x9ec26947b98b7a 0x1eb610e87ac8f77)))) (q (q (q (w 0x1ef6058834f0775 0x1efe2df851501ed 0x12222dec5bd0531 0x65423c448988a6) (w 0x1a0e341844a8f83 0x1eaa3e1c21d0545 0x14bc2c647c588ca 0x220c7c18f08be)) (q (w 0x117e1da8789003e 0xa9a2c6c2850241 0x1a0a3c4c1d504ee 0x834269468385de) (w 0x1f1e184844a841b 0x15723b8c2e50ee1 0xfe415a47c989f2 0x1a9415443f787ee))) (q (q (w 0x163e27d858e87f3 0x1c8c1bac37306e9 0x1f3622a84c08f97 0x1f3e16882cd0921) (w 0x1f4624a82d70925 0xf623e9c30b05f1 0x112a1ecc5210ada 0x11822b6c46705da)) (q (w 0x10cc242848b060a 0x1f3625387cc88c3 0x1e023eac2030241 0x9ec12a47d78d12) (w 0x1f6e06882528fb3 0x1f7612c870304a9 0xb6e16a82db0cd5 0x223efc5470539))))) (q (q (q (q (w 0x108a3f0c09b0132 0x2042d447e38eb6 0x2b435c80ae8b53 0xe5c21046b9854a) (w 0x1cc04747e58fc6 0x482039c0ad015e 0xf9415a47e78502 0xc4c3e043e587d2)) (q (w 0x5a23e0c44b08a2 0x14042df41698a46 0xdcc18686348a03 0x18d623384908a47) (w 0x1e323f4c28d09a5 0x14740b342ed85da 0x166c24e478d89ea 0x10c421647eb8b76))) (q (q (w 0x18d63ad86348fdb 0x16323f7c09301ed 0x1fc63c0858d8512 0x133a3f9c30d0569) (w 0x9dc15147f588e2 0x1fe623684ce8fef 0x1fee1bb836f0ca5 0x1c8a3fec3e50779)) (q (w 0xca2235c2b508d6 0x151426a47ff8086 0xef403f845e89ab 0xaea22fc2ef0ca6) (w 0x10ac15680130ab6 0xab6156855a8027 0x10aa2adc28b0ced 0x1242094c4370252)))) (q (q (q (w 0xcf438344378616 0x1c1e1a087408cef 0x119416d83750569 0x155e18585569003) (w 0x1d1221bc4370f69 0x13cc0b445578aae 0x141c0304169830a 0x11bc391406189e6)) (q (w 0xb9c27c45078566 0x200e159847485cf 0x105425c84830539 0x141430385a30a8e) (w 0x90a20ac5bf0b76 0x1a1423544838cf2 0xb3c16d879488d7 0x24c3ba42db855e))) (q (q (w 0x16162af85848973 0xa8a33cc19b099d 0x9d409047758382 0x47408f81d8900b) (w 0x2ee05d83a8900f 0x9621d4c69d0969 0xe4433e480982ee 0x2f406084f89017)) (q (w 0x8b41348298901b 0x70c0e284f4901f 0xfcc1f782b49023 0x70c0e281189027) (w 0x9540ff8258902b 0x20661f684d2902f 0x95240dc4a70939 0x5dc12a481d81a2)))))) (q (q (q (q (q (w 0x20860ff84d0903f 0xeda39ec3730e79 0xbda411c3bd00fe 0x2096228844d0616) (w 0xa1614282310549 0xca419583090e95 0x209e0a481348e97 0x942402c2771009)) (q (w 0x3e2414c25500fa 0x12c2415c0b90812 0xf8c1dd482d86de 0x14c6298829c905f) (w 0xefc1de836d0fe5 0x4d408d81808fe7 0x198c02386fd0cc6 0x20ce0ba87dc9063))) (q (q (w 0x95412c827503dd 0x11443c9844a906b 0xca416687f28f27 0x49c37847f3865a) (w 0x147427a4127825e 0xab615682ba825f 0x128228ec30d0699 0x14b40d444a18b32)) (q (w 0x20e60f38214906f 0x12d241dc1d50fed 0x1686253853f0b42 0xad241ec19d08f1) (w 0x6b42e3483f8d16 0x5640af86f09083 0xafe15f872a9087 0xd043da82d10655)))) (q (q (q (w 0x77c130823e8e57 0x10941f7868e83bf 0x109c24f43ef8842 0x113418584508f6b) (w 0x211e02f85cc908b 0x1982294c529035d 0x2dc2f7484980be 0x2dc2fb45ef8bfa)) (q (w 0xf5c208484b8c0a 0x213e234844c909b 0xc6a333c6670b95 0x20f412a4851866a) (w 0x182241ec845089a 0x13dc292485380be 0x6e20b3c16710ab 0x20a43b1c1bb0ec6))) (q (q (w 0x21660b6885784aa 0xec61d8836d06bd 0xefa42dc35d0719 0xb4c018485d8102) (w 0x2186102825090bf 0x218e0a581450371 0x12c2432c2810d99 0xac05346ff8dfe)) (q (w 0x5b42cb825490cf 0x7f443048698242 0x12be37f84ae90c3 0x1bfe1e283c70bf1) (w 0x171a435c4690d85 0xe542ec486d82da 0x21c63ad849690df 0x4d2439c4650925))))) (q (q (q (q (w 0xc440784875828a 0x94a188c3f30846 0x189243bc6e703de 0x1bfe37f85f107ae) (w 0xffa43cc4a70bad 0x1ba243dc4210eba 0xc4c23a487d8296 0x1344267817710ff)) (q (w 0x93a440c20910c2 0x73c090827503d6 0x2092127c1b30396 0x5dc228482582ee) (w 0x9d43b082a89107 0xabc15883fe8ec3 0x165637f8594910b 0x6e23afc8850ebd))) (q (q (w 0x13423b0c2770ec2 0x82443fc4cf10fe 0x9d444082a4910b 0x6c01081bc9103) (w 0x7440e68120910f 0x1a141f183fc9113 0xff61bb83f7061a 0x21660ce819b10b1)) (q (w 0x222e17a80cf0779 0x602446c3350825 0x218c447c1bd0086 0x52e0a581450236) (w 0x2072243c433090d 0x9ec151481d8506 0x119410687149123 0x133c1fe84d2841b)))) (q (q (q (w 0x224e02480d687fb 0x133a44ac75b083d 0xb941d5489788ca 0x226e06883ba9133) (w 0x2244ec1610885 0xbbc194489f85ea 0x1374272862a9143 0x109c32884da9147)) (q (w 0x22960ce86c28ca3 0x18ba3ccc2b10f31 0x10c0dc48a785ca 0x22ae16c80309153) (w 0x19d2454c8a90379 0x6f2456c2af0746 0x1caa457c14f0292 0xbec31b472b855e))) (q (q (w 0x4043f748b1855e 0xf041dd85948fdf 0x22d61f086549167 0x22de21183970d1d) (w 0x2ba45cc7470849 0x12b415a48bb8116 0x1cf61cd873c917b 0xec22a9c19b0aa5)) (q (w 0x43414243b180fe 0x1ea620487a8850b 0x199229fc4dd0a7d 0xb5416d46658812) (w 0xb6e26e880e85ab 0x1d2a407c4e91119 0x47c440474b86e6 0x21ae08d886a9103)))))))) (q (q (q (q (q (q (q (w 0x21423b5c4dd0ed5 0x100c40748518806 0x1f3627187cc901f 0x20ca446c5230e95) (w 0x101c3b84833800e 0x22fe15787c48ee3 0x11d2230c4e308c1 0xecc17d48c1832a)) (q (w 0x109c21542fb8092 0x230e17787f28857 0x209a462c6cb0545 0x6540c048c7804a) (w 0x232e224804b1193 0x23260dc88a91191 0x233602881230379 0x1de2467c1bb0b8d))) (q (q (w 0x5f23bcc2b10566 0x2346226844b0096 0x234e226884508f1 0xb1246ac2e5088d) (w 0x5dc42b48d78562 0x236e03c80d891b3 0x1fd623884af0fe9 0x18c246ec3f30e8d)) (q (w 0xf342e748df894e 0x146628c854291c3 0x20a412a804901b1 0x238e21984b48a87) (w 0x2176069885d04a5 0x2ce05a80b309f1 0x2212472c0d10779 0x12bc2674885823e)))) (q (q (q (w 0x15141d884d091cf 0x239c40184b091d3 0x23ae104880390fe 0x1132476c3b30a85) (w 0xefa477c8d30336 0x16b429f48f185c6 0x75c3a445ad89ba 0x23ce06987628e93)) (q (w 0xaa4210814d0d71 0x44c15448f58226 0x79c10b48f78466 0x23ee13f825291f3) (w 0x20a2298c4d90a61 0x2dc2f848fd82da 0x199607c866511ff 0x23fa480c1610ba5))) (q (q (w 0x14cc10a48ff818a 0x79c213812d113a 0x227613d82508a67 0x193a481c4e50a01) (w 0x6040dd490589ca 0x17aa0c0c003003a 0x60409a49078172 0x242e08485d09213)) (q (w 0x243622982e30889 0xa6a41bc8370a35 0x41c14c490f838e 0x7dc08c4911844a) (w 0x18cc308413d827a 0xfcc1d149138e72 0x1ee611387b8922b 0x6f2241c4830755))))) (q (q (q (q (w 0x9a43db41338266 0x245e019816a8f6f 0x24661e983cf0ab1 0x6b217ac2f508a1) (w 0x1e3a0d4c1a9122e 0x160c221478f8726 0x246e1778822922f 0x13ba00fc2ef003d)) (q (w 0xbbc3ce491d8182 0x101408585bc8f3b 0x119c175844e880b 0x1a9614486a48b7b) (w 0x195248fc0510379 0x1cca32ac3e10222 0x3f2490c1130746 0x13ba491c2430cf6))) (q (q (w 0xcec1d14925812e 0x7fc0fe86ae924f 0x24ae0cc80e89253 0x209a496c7d107c5) (w 0x1a3c20f4827803a 0x2ee1e380ba925f 0xca2043c369010d 0x1e7a1b4c6370a3a)) (q (w 0x21cc0a5451d8462 0x138c471479f82a6 0x1b1c18982b49263 0x8a43784313892a) (w 0x8a409282149267 0x2f40f2879a8453 0x6bc079821a83cb 0x3041318127126b)))) (q (q (q (w 0x77c0f2879b047e 0x146c28185390a5a 0x25404b86f0824f 0x79605e891c83bf) (w 0x254492426389ea 0x4ac09286ee923b 0x1312377c15902be 0x14c27b4925878a)) (q (w 0x119424a493780b2 0xc4e1b983129273 0x125a49dc9370231 0x1a14210493d8686) (w 0x1c3402387f2927f 0x66c227494188a2 0x81426749438322 0x1e7e0e8879e928b))) (q (q (w 0xff24a2c2091289 0x118a4a3c4950fa2 0x1ca4223458f8b1e 0xad24a4c4270f22) (w 0xb94393494b8872 0x9640c982928e4f 0x142c063494d84a6 0x1940de40c789e6)) (q (w 0x142e0bb85c689e7 0x173a4a7c1bd0b8d 0x6e42e34951878a 0x9c628c827092a7) (w 0x31a28cc38f0155 0x6fa063c05500b6 0xf5c2eb495580ca 0xcd42ea49578b8a)))))) (q (q (q (q (q (w 0x1a842e349598b9a 0x1aa635485c692b7 0x2576113822b0bb9 0x122a4afc05f01f5) (w 0x4b4349465b8cb6 0x175423285d28d27 0x1c0bf882892c3 0x11243e9496383de)) (q (w 0xdec04747d38096 0x25442eb407580ea 0x17dc137863092a3 0xf541e8855884df) (w 0x259606287be87ab 0x63a4b3c5151055 0x63e26084c50606 0x14042b382fd0755))) (q (q (w 0x3621e1c3c30f22 0x36a262c003000a 0x204206dc003000a 0x71c3dc4567923a) (w 0x79c120496989ce 0x25ae42381aa8483 0xdce1b98379014d 0x25b630c84550c35)) (q (w 0x25be249819d0cb1 0x94a2fdc5fb0bd9 0x4142f6497180fe 0x25d61e385ec92e7) (w 0x10aa4bbc14f0dd1 0xa2c3fa4979825a 0x1a7e34f82a892f7 0x1722471c8e30c59)))) (q (q (q (w 0x4142e249019202 0xfe62e083f892fb 0x17f22e0c69f054d 0x8c435245fd80be) (w 0x17be2f787be8d3f 0x1762352c1090b85 0x177a082c109020a 0x190c2084109872a)) (q (w 0x190e1ca85e88bbf 0x104c08483350c7d 0x426326840d0822 0x1e4a206c96d0c39) (w 0x21242f7463f85de 0x193608f897a8bdf 0x193a3c9c46511a1 0xa7c495464f866a))) (q (q (w 0xc341fd48498512 0x24ae06285ce91a3 0x18c24bdc0cf0771 0x1414371497f8ed6) (w 0x19e633c887e8dc7 0x1b8a3fcc28b0ff1 0x12bc3fc49818866 0x762236c28b08da)) (q (w 0x163415044af8336 0x2e42ff47f9821a 0x10cc32d45eb8bd6 0x175422a84868cb7) (w 0x1ed24c1c5d70ba6 0x17c24c2c62d11be 0x21ba2f8c7870efe 0x1ad23c3c64307ae))))) (q (q (q (q (w 0xc2417d46b58512 0x1d6107807485f7 0x2212437c1a11225 0x100405d4885840a) (w 0x100608f846c8177 0x1e3a236c23311e9 0x138c24344038806 0x1e3e08f87f4890f)) (q (w 0x10123bcc36b0ef1 0x23b412a440589da 0x100e27284028feb 0x2262476c4e11249) (w 0x139c3dc4407880e 0x134428388bc8f73 0x6440bf43e387c6 0x226622a86268323))) (q (q (w 0x171245ec0b70b91 0xe8c21243cd879a 0x170c08085c491eb 0x10841d087e29227) (w 0x249625886788743 0x108a4c3c19d11a5 0x73c2e3498987be 0x263635785c69317)) (q (w 0x17424c7c4a70985 0x26044bf499192fa 0x1a5614486949327 0x1abc38088a50da9) (w 0x4042f9470183a6 0x12a625482ac8203 0xca2452c4270c5d 0x6e24cac44f0366)))) (q (q (q (w 0x1f2415d488f911e 0x265e0e782a88f93 0x134a4ccc1230df9 0xa3421182a70aa6) (w 0xadc3d1499b87ea 0xbbc3e08822933b 0x1ff606787fc933f 0xbd241fc2bd107d)) (q (w 0x25d4305417982f2 0x25ce085897285eb 0xeea4bac10b0c11 0x1be405249a187d6) (w 0x12c3ff46f98152 0x1cbe39782b48fff 0x1e4c38881930f1d 0xabc18587448f1f))) (q (q (w 0x24b23c9c795064a 0x80c410492d8996 0xb3c16980aa9043 0x184c1eb85ec859f) (w 0x269619082f69347 0x1d9a4cdc1111335 0x102c2e640e181c2 0x102620485ce8817)) (q (w 0xbe21d802f05c1 0x121221dc1231151 0x15f626c84410afa 0xd0c1cb839b0e5d) (w 0x26a616882c4934f 0x1f2a4d5c35d0e3d 0x1a3a3e5c747061e 0xdfc3d349ad86b2))))))) (q (q (q (q (q (q (w 0xba43a347a78e8e 0x89c0968530935f 0x26c64d786de8a63 0x26c41db837d0649) (w 0xdf636f841f0816 0x1bf42e3873b0a61 0x43c2e5809d0042 0x3fc36f80d70222)) (q (w 0x15f2298c0790122 0x10cc2e98455084e 0x1b7c1a1832f0baa 0xdf41db82e30bae) (w 0x1b7c1be89ad0816 0x26b4329457d8816 0x1b7c205837d0afa 0x154c46284748afb))) (q (q (w 0x18e408a827b0f76 0x1af421085311136 0xc8419d83430f5e 0xedc18f838d00f2) (w 0x1a3c1ac83bb0f96 0x102c36f837d0afa 0xcee175874680f3 0xe6c3a284670e8d)) (q (w 0x1e4204437d8e6a 0x1abc402870080f3 0x1c6c004453180ce 0x170c49085ca8afb) (w 0x1b7c1ee822b044e 0x14c2329c40b00f2 0xf841ef87830872 0x1b7c39e80788a63)))) (q (q (q (w 0x1b2c14f86d48d7b 0x1e436f83df0a62 0xf7415a83e1022a 0x15f436f807907b6) (w 0x1d9421b8439084a 0xe34195801b07be 0xbc435e82bd075e 0xf6c1ee82b50e0e)) (q (w 0xa7e20586df00f2 0x168c4718427088d 0x129c2d585b10b6e 0x6e412d81570a7e) (w 0x13640a881470546 0x96c2d04147839e 0xb8421881530546 0x51e0e784d9028e))) (q (q (w 0x1e8c05a81310f91 0x14e42bc80f50432 0x2d62c385810a2e 0x55c12c88630521) (w 0x17e421380b5088e 0x73c0a3862f0c62 0x19c017811d0236 0x1e41f083df0782)) (q (w 0xb1c36f842501fe 0x274035811500a2 0xad4212831507c2 0xb8c36f83db07ba) (w 0x1ecc04880790766 0xc94178832b0036 0xcac1c6801b0afa 0xaf419283af05e2))))) (q (q (q (q (w 0x194c34183db056a 0x1af4205829f07be 0xbe03c86df07ba 0x1e4205867f0dbd) (w 0x192c47c402f805e 0x1e615e868480d7 0x102205ac54308a1 0xe5c235402f805e)) (q (w 0x94c47d87e681eb 0x456335878f0872 0x107a0a3c2c10719 0x204c2104291875e) (w 0xb860ba8662853f 0xaa415386cb0dc1 0x2b4103808e872f 0xc3c22543af814e))) (q (q (w 0xf6e0178504861f 0x102627184dd0c61 0x178a205c1030b89 0x185a235c6a51216) (w 0x42c30544d992ea 0x2444049863a8217 0xac41fd4505805e 0x4b429443fb855e)) (q (w 0x42c30f4529805e 0xc3618685908217 0x265a298c8990c51 0x1a5409085438466) (w 0x1df22bec10d050a 0x40c2f9458185ca 0x29a081c9730c1a 0x1f422c3c0890132)))) (q (q (q (w 0x138c311459188ca 0x16c627185d48b43 0x171c0b084e50c4d 0x17ce1cd86848b6f) (w 0x17622dac02f0b69 0x214c29445d98126 0x185e0e881328bf3 0x187430c896d0885)) (q (w 0x14c6298862a8c77 0x215a325c0930b85 0x194e14c81c104b6 0x172a2ddc02f0b75) (w 0x194c14e44e789ce 0x42601781088ca7 0x2272352c7570eb1 0x1dba2d3c27b0b4e))) (q (q (w 0xbc07b46bd805e 0x3ee01780fa81ef 0x3e2208c02f0821 0xbc07e40f9805e) (w 0xeae01783aa81fb 0x104a1d3c02f074d 0xbc1d64413805e 0xc6e017831a875b)) (q (w 0x198218ec02f0639 0xbc3b64661805e 0x1b86017876a8dbf 0x19222a7c02f0a9d) (w 0xbc28d4649805e 0x1bf601787908a37 0x136a2dfc02f0b7d 0xbc3cd44db805e)))))) (q (q (q (q (q (w 0x1c1e01787be8e03 0x1faa328c02f0ca1 0xbc280473b805e 0x1cf601787ee8a03) (w 0x16b2332c02f0cc9 0xbc24145ad805e 0x1d1601787b88907 0x240a3abc02f1209)) (q (w 0xbc0934759805e 0x1dae0178922824f 0x20da3b6c02f1291 0xbc349476f805e) (w 0xf0e01783c28d27 0x25a22efc02f0bbd 0xbc25c477d805e 0x90601782408973))) (q (q (w 0x26023c8c02f1325 0xbc4bf479b805e 0x17c601785f08f5f 0x1b8a3dcc02f1099) (w 0xbc2f746e3805e 0x193e017864e8bdf 0x196a20ac02f0829 0xbc4b2465b805e)) (q (w 0xbe017895e8f7f 0x171a3e5c9670b7d 0x250c24a47e783a6 0x7409a446988d2) (w 0x1fbe03481bc8fd7 0x209e0dc88270375 0x1dfe07b877f120d 0x109205ac1770169)))) (q (q (q (w 0x54c09048378626 0x226628b851a909b 0x584380489b81fa 0x238e18389a4918b) (w 0x1cba37bc9550ded 0x1cbe15782b3068a 0x17ee06280b90bf5 0x171a102c20509a1)) (q (w 0xc2417b490383a2 0x241643086cc85ef 0x171a3b1c7630b8d 0xb443ca4907837e) (w 0x24463a285ca9217 0x1dca490c675127d 0x171a491c46f08ca 0xf6c3ef48899112))) (q (q (w 0x24fe26288768fbf 0x90a4a1c8ff0b91 0x1dfc2ff42438cf6 0x1b0428245f18be2) (w 0x1416273860d0bc6 0x19ee14c83db0a8d 0x1eaa360c46507f9 0x1a23bfc44b060e)) (q (w 0x89c304401d803a 0x71e0e387de9293 0x1cf2250c4a10df9 0x1d8442b49558172) (w 0xefa3b0c17703a6 0x204c1d0495f85de 0xf142084965915a 0x4ce09985c692cf))))) (q (q (q (q (w 0x9524b4c379011d 0x72c42b496d84f2 0x136a4b9c16d04ee 0xf6c2d749758b06) (w 0x21fa26fc45509be 0x6e22d7c25b094a 0x7ba3f5c1bb0fd6 0x654473497f8102)) (q (w 0x5dc3294981920a 0x265e11982a29327 0x5b443f82031005 0x1d0e08e8742934b) (w 0x133a37bc6f7037d 0x1c423c2c27f0f0a 0x43c4b249b182ee 0x3ec04b80b292cb))) (q (q (w 0x169412840b381f2 0x131408a45a584a6 0xabc48541158d76 0x26ce1c087929217) (w 0xa924dac901035d 0x1cd243ec2a710fa 0xf5c28049b78e8e 0x119435643d789c2)) (q (w 0x3d61cd80f48d5b 0xe6e1db88930775 0x1dea223c975088d 0x171a0cec19d0996) (w 0x79c38048938fd6 0x26e611585c292eb 0x1efa4a0c2ef1281 0xac05549bb8126)))) (q (q (q (w 0x24e40a7866a937b 0x6ec0a1865c829f 0x41c25c414382ee 0xb7439f4225844a) (w 0x238a16ec0a50152 0x148c1894045808a 0x12e64ac85d08627 0x182a291c86f12d5)) (q (w 0x139c2df466b8bf6 0x238e1b7835e8e7f 0x9be308826f0535 0x18024acc1770899) (w 0x1b3a2dbc5b709ca 0x38c3fa4601804a 0x9ec44e87d91042 0xca42a983fc8feb))) (q (q (w 0xc2c46043fd8c6e 0x94c1fe82fb0f76 0x21fc0de86a10406 0x80e13d897302ee) (w 0xbee19683070655 0x1742183c4dd0bad 0xb54342430b89ca 0xd0c34089890846)) (q (w 0xff612588f285ab 0x21c2432c11f10c9 0x1d1c44a494b9296 0x219423a496b87be) (w 0xba419648c19182 0x20ba4b9c0650586 0x1f6a4dfc2b106b2 0x102c2e547db8506))))))))) (q (q (q (q (q (q (q (q (w 0x18d615986348817 0x1ee2427c173109d 0xf9c28347b989c2 0x13ae275890e8a0f) (w 0x242a487c4e112cd 0x21644ac42d785ae 0xdf61a1837c90b3 0x196a239c8c108e5)) (q (w 0x139c137465b89c6 0x137626e898e84df 0x260220ac4ed0829 0x13944c144ed8502) (w 0x102620487909183 0xa6a3c8c1771349 0x1e6a14dc29509ce 0x13a4327479b89c6))) (q (q (w 0x17e627385f889d3 0x21f2276c11f09d9 0x70448f464f8226 0xa14086887c9217) (w 0x11142bf81ae923f 0x2606088842092cf 0x1dca4b5c35912d5 0x1f8c1a2836b1002)) (q (w 0x126c46a43459312 0x4442e2449b875a 0xfb449282a69003 0x17da343c6870516) (w 0x138c302492589c6 0x255e4ab86de9307 0x178a4c4c2e50b9d 0x482080c1050202)))) (q (q (q (w 0x11e43d541059042 0x178e47781ba88f3 0x1dfc24a89770921 0x1782248c84508ce) (w 0x8ac32447ab8126 0x23fc12186648c93 0x5c60b887ea8487 0x17ae33285eb01f1)) (q (w 0x1996002800700d1 0x189244cc89901f1 0x10cc1d448a7914e 0x18421d4c6c50c52) (w 0x122415148ef844e 0x12443e2448989a6 0xc6e2c2831a8923 0x20a2c2c6450b0d))) (q (q (w 0x70448849778132 0x263e14289909223 0x1ca3fec2f10ff9 0xccc48c402d805a) (w 0x171a039c4110c8e 0xa1c28e40b5816a 0x1a5c2a183338242 0x191e1fa89130816)) (q (w 0x246614382310541 0x8cc1d1802d0d09 0xfc41f683f5023a 0x76448c8120805b) (w 0x1a1a0ecc40b1226 0xb40ec811f0802 0x191c1fa89130816 0xe8e25884ce83b3))))) (q (q (q (q (w 0x10060568207014d 0x170c2e489bb0b9d 0x1eb439246478b62 0x13f4288853b11f2) (w 0x22bc2e345118a26 0x1a1e46c85c68a77 0x23ba291c5230b8d 0x13ae273829909d6)) (q (w 0x11023d6c1430b8d 0x183c17284db0b06 0x1d1a46cc4e70c16 0x4c21446358c6a) (w 0x41e08385c28027 0x1102102c2090409 0x171a48cc2fd0606 0x14940b541b38366))) (q (q (w 0x19603285c68a4b 0x1f1e23287c70f89 0x29a4d2c43312f1 0x8c367436b86d6) (w 0x6c27849bb8036 0xdae1b8836a89e3 0xbce17987ff089d 0xb86001806305c1)) (q (w 0x11321b8c8870b8d 0x2164469444f930e 0x108c49384208fff 0x9ec4b885a690b3) (w 0x12544ca817c8b4f 0x16f4175846708d2 0x74c2f1417d867a 0x2132234c1770e26)))) (q (q (q (w 0x178e15487550f12 0x138627083c50a01 0x1a42280c1770ffd 0x1a46049873d0456) (w 0xe823c4c0d10f61 0x18fa3ffc8ad0e9e 0x24c017463f9282 0x21361f588e4805f)) (q (w 0xeb241bc8370845 0x15ac05f870700de 0x6c32e406f8b7e 0x1b442a40bf8042) (w 0x19764968714875b 0x109242ac11310b1 0x1644360474b8e96 0x46c0a4888e8d83))) (q (q (w 0x22b60b68864911f 0x2396196804b0d9d 0xcaa493c10d0a85 0x24e2463c1bd118e) (w 0x231c24b46c18d82 0x19ec11d854e918f 0x8ee14a84e70e0e 0x209a47ac11311e9)) (q (w 0x31407e448d891a 0x78c1a984a281fb 0x16242c584ef0a42 0x50423f84630b1e) (w 0xb2c01a800f031a 0x14b421581af0ede 0x166426d857b0a36 0x109c22382ff0dfa)))))) (q (q (q (q (q (w 0x6d60da85c683c7 0x16b21a9c1110551 0x129c26f426584ca 0x139c4ae867a88c7) (w 0x2fc2e344df8bba 0x14862138580817f 0xfea2c0c4530e4d 0x1604267428f851e)) (q (w 0x120c2b4825b0b06 0x101e0b082e5080e 0x49a241c3eb0cd9 0x1282093c1e702c2) (w 0x15a60f389750f7a 0x1a422c0c8eb10fd 0x173c2e185c50172 0x171445e87068b13))) (q (q (w 0x17d406286908b17 0x139431384e70222 0x24842f987e48b33 0x139431385990be7) (w 0xd1449044e583ce 0x16da16ac3df05aa 0x241415243458342 0x55c273890104f6)) (q (w 0x7843794599860e 0x44c2e145b783d2 0x26e4089830a8beb 0x3dc28984fd042e) (w 0x22743ec81dd0162 0x240418380ff09ce 0xc2336c59902ae 0xe3405582cf0032)))) (q (q (q (w 0x11bc08b8645059f 0x23a43c2820101c6 0x22440eb8121020a 0x9ec3ec889d1076) (w 0x228c13d890509ce 0x19b404980910bea 0x139c0ab85990b62 0xd1408985da8beb)) (q (w 0x139c33680930bea 0xd162e981610b32 0x1666028832b108d 0x139c08881130b11) (w 0xa922c4c1dd0ece 0x1f5418585890f4a 0xc1c27381d703aa 0x13b44b145898b62))) (q (q (w 0x139c15181fd03da 0x13b618385890342 0x139c183827b03d9 0xca20f6c4ed03fe) (w 0xaf43ca41ff8686 0xc1c1f8868507be 0x13b618386b30b9a 0x13b42e689a70e69)) (q (w 0x3da276c30b060e 0xd043c945118a22 0x139a2c4c43d05a2 0x19342d245db8ab6) (w 0xc6e18d84448beb 0x109c0d7857f0885 0x44c11a4443825a 0x139c15382a3088b))))) (q (q (q (q (w 0x19b63bb83068aff 0x139c26882090545 0x13942f24691860e 0x13b418380c5080e) (w 0x17841158532880f 0x101e22984070c42 0x169430185fd0885 0x131c3ad88f5080e)) (q (w 0x1a441e083df07da 0x7b41a281a109ce 0x11c422984ed062a 0x19b4185830708de) (w 0x174c39385ce880f 0x211c0d585270e52 0x114c2768315068a 0x107a221c4070382))) (q (q (w 0x1722263c3df0e8e 0x154c2d284c70886 0x684238846f080e 0x101e185830703da) (w 0x110e29585150bd5 0x3fc0e088470356 0x12c44a282a50546 0x2064267899b07be)) (q (w 0x13b418a834509a6 0x7b418385f50616 0x156c20384e70342 0x12620f6c4e7060e) (w 0x674342875b0872 0x7b40eb830b07da 0x259a0cec4e7060e 0x17fc2fe82e5025a)))) (q (q (q (w 0x13b418a83450c06 0x108c07f8242880f 0x174c4c4831a8487 0x101c02f8243065e) (w 0x96c18584ed068a 0x114c273828d04f6 0x90e183819d099a 0x110c18dc12d035d)) (q (w 0xd143f1840781fe 0x139c13d828d00be 0x13b41858307033a 0xdd42038920833b) (w 0x90c264805f033a 0x9ec18584ed068a 0x6762738307051a 0x14ac28a802f0b85))) (q (q (w 0x139c08980ff035e 0xb5402f802f825a 0xc2c2768345033a 0x75c153419d860e) (w 0xd14017424389ce 0x7b40ce824300be 0xbe2d884ed0616 0xa1c01786c10b61)) (q (w 0x138c2f3419d89ce 0x22fc3e7811483db 0xfd434287d50eb6 0x83444b881907be) (w 0xbc08f81a108ca 0x201c18384e7050e 0x456183819d0342 0x4840ea828b0d81))))))) (q (q (q (q (q (q (w 0x45401784e70b62 0x9ec3c74115860e 0xc1c2d881d70d82 0xbc0d084e7022a) (w 0x45608983a0805f 0xc2a0cec1d711ed 0x2424464402f805e 0xe320eac02f0b8e)) (q (w 0x74c09a8887004a 0x9601785c709ce 0x1dcc0348665127d 0xacc20f84730686) (w 0x12c438c86ab105a 0xa9c08886eb1152 0x8242bf81450f76 0x171c151830b0e6e))) (q (q (w 0x191a0ebc4e7005e 0x1344224882d076e 0x1e7c0a5886309a6 0x44c07f82a30afe) (w 0x139c01785c7054e 0x13420ebc1d70616 0x139c15181d70412 0x131416b87ee83af)) (q (w 0x218421e8025008e 0x171c0a985a70dce 0x7540fe84e7005e 0x125c24a81530242) (w 0x44c36581110d82 0xa9c20d84190546 0xc2c0eb83df09ce 0x85c0f38982804b)))) (q (q (q (w 0x16844aa851309fa 0x44449281d707be 0x7b404982a3043a 0xc2c27382a70226) (w 0x11d41d141d5804a 0x75444e8177110a 0x144c27e821703ba 0x24942d0809312aa)) (q (w 0xfc41ef802503da 0x44436581d707da 0xa8c153821d0226 0xc2c273802f0b8e) (w 0x940e985b0804b 0x96273802f0b8e 0x7561f8830d0d89 0x75e01284cb0895))) (q (q (w 0x1140f6c9390b61 0xbbc1a486c483fb 0x9426581fd07be 0x21ca0eac1d503ae) (w 0xa2c09086c5115e 0x171c2738025050e 0x106c0f641d7805e 0x1b0a0eac1d503ae)) (q (w 0x9ec01785c70f3e 0x16c401284cb09ce 0x75627381d50552 0x22bc3e286650735) (w 0x11944398749105a 0x9ec146872f0e2a 0xa1c14581d50242 0xbc2e3830b004a))))) (q (q (q (q (w 0x176a0eac5b109ce 0xbc2e381d5039e 0x171a0eac4e7004a 0xa1c145802f0aea) (w 0x920ebc4e7004a 0x52a0f6c4e70ab6 0xbc2e3802504f6 0xe320fec1d509ce)) (q (w 0x1ac416282098122 0x248c091818111fe 0xd1c20e841b1192 0x223c49e84970926) (w 0xa2c12d802f0b8e 0x754012827b051a 0x139c0f381d703da 0x192c05b85108303))) (q (q (w 0x3fc0c08217924a 0x7b447b8025051a 0xaa20c0c1d709ce 0x9413d81810296) (w 0xbc2e381ed03aa 0x7b20a5c1d709ce 0x85c273418183fa 0x23fc32586b083fb)) (q (w 0x21c4464812306b2 0x3fc0fe888f0926 0x79c0a581810552 0xbc2e381ed11ee) (w 0x9413d828d04b6 0xc2c0eb81d509ce 0x139c012827b0b92 0x178c4b74025860e)))) (q (q (q (w 0x12f439d402f854e 0x136c2c184410ee2 0x21a20a5c02505ca 0x50e0bb88170286) (w 0x184c30784630c21 0x60640485c682ef 0x756012805f1131 0x18420ebc4330c59)) (q (w 0xf944bd41ed8f46 0x1c7436f41fd85e2 0x85e01283950c92 0x1042121c0250539) (w 0x94259428b804a 0xb5e01284b4853b 0x1302183c0250909 0x94261430b804a))) (q (q (w 0xd1e0128412868b 0x122a14cc0250531 0x943304375804a 0xe8601286de8737) (w 0xf6a1dbc0250a9d 0x9428d43db804a 0x104601285ba880f 0x16fa209c0250df9)) (q (w 0x9426d4419804a 0x107601287008837 0x194221ec0250e0d 0x9439d4443804a) (w 0x11c601285b488df 0x1dba23ac0250ed9 0x943494485804a 0x63e012818e8917)))))) (q (q (q (q (q (w 0x177a1e1c0250785 0x941204493804a 0x126601286e28483 0x1efa259c0250bdd) (w 0x9429444b5804a 0x1306012870e897b 0x1af2261c0250ca5 0x943ef44c7804a)) (q (w 0x133601289748993 0x111a26dc0250f95 0x944c94447804a 0x1396012889a89c7) (w 0x1282273c02512ad 0x9408444a1804a 0x13b6012867a8213 0x1922289c0251189))) (q (q (w 0x94039451b804a 0x1226012848880e7 0x1ba0e3c025038d 0x940f1406f804a) (w 0x49e012812683c7 0x162a293c0250ad1 0x18cc4204025804a 0x14ae11385ca8a53)) (q (w 0x2352299c77906bd 0x182c304854f884e 0x126e172849a8aa7 0x18aa017c1d3005d) (w 0x129c16b455b8c86 0x106c21389168ad3 0x180a2bfc6190aeb 0x44c325458b8886)))) (q (q (q (w 0x10ae219842a8b43 0x144a2d2c1e7076d 0xec41c645a783ce 0xacc1bc82dc8b63) (w 0x44445b89808b6b 0xfcc19f88b88b77 0xcfe08885bb1026 0xfce2a4869b0689)) (q (w 0x1faa2ddc7590ba1 0x13b20b6c11b02da 0x176e12d85bf844e 0xde4054878b06e5) (w 0x13fc1e0848886f3 0xb72244c41b0eb2 0xfd423544ff8d12 0x144c2e945df9226))) (q (q (w 0x762289c5c903ce 0x102c4c880ff0d6e 0xb6433886b883b3 0x102c2ef80ff005a) (w 0x23d44c8841703b2 0x26441f8840b0d0a 0x1dc0f7402d8bbe 0x1de12980ed0402)) (q (w 0x2920ecc3c10925 0xa3c01840298052 0x22c45d80e901d6 0x3ae01f816f0242) (w 0x15d2147c2270531 0xf0426b43f188aa 0x177e13c82a6882f 0x178e20588f51225))))) (q (q (q (q (w 0x174a2f2c1070b95 0x25441a345eb92f2 0x3f42e445ef8ba2 0x12d42e740fd8b9e) (w 0x59a2fac5c9096b 0x175a2fec4410312 0x49e2e485d3024e 0x17fe07480a10f01)) (q (w 0xd643478291064d 0x21543a684248523 0xbc43f943278226 0x18ce33185c68c07) (w 0x174a321c12d0909 0x952323c12d0886 0x33404e8279123e 0x22c41a646498006))) (q (q (w 0x8c00d84f105f6 0x4342ff40238012 0x1754219837485f7 0xa2434482a90382) (w 0x2344078434d821a 0x19e405086890332 0x12c41a68781054e 0x1aec19786c9050a)) (q (w 0x274323810d056e 0xf6c2c980230006 0x26ec00440238342 0x162c0f3823e869b) (w 0x96c0e788a90246 0x1a2415b80ef01d6 0x12c0b788e506d2 0x20c40868157007e)))) (q (q (q (w 0x18c324809d0cc6 0x8c2e3834d0006 0x3aa011c4070a06 0x11c0b786890a86) (w 0xcfc08680030cc6 0xe6432b403f80c6 0x1a243fc40eb8706 0x43435a81d3124e)) (q (w 0x18dc0fe803e81df 0x18c07586630096 0xefa01fc3890006 0xfe2067c2f1019e) (w 0xec17d80230512 0xa14196870d0082 0xe24067833f021a 0x86c0f385c88047))) (q (q (w 0x33e20884fd025a 0xc04e838b0045 0x2444b680ce8047 0xfc2e3804b0092) (w 0xe140018023013a 0xfe0a682a88047 0x43401f4049815e 0x1fc4001809d0146)) (q (w 0x12e001809d0146 0x12c057804d0d11 0xe14001809d021a 0x13608681968097) (w 0x6ac0ab8255019d 0x211c04884070a5a 0x13409081cf0b8e 0x8c08682a10382)))))))) (q (q (q (q (q (q (q (w 0x274025808b0142 0x704245408b8006 0x15e444585ea8147 0x106428a80fd0822) (w 0x4dc05181550862 0x211c2c680030122 0x4342a182790b8e 0x27404f80a10046)) (q (w 0x22c073858d0006 0x1a24024404b8096 0x434144858d01ca 0x2c404884e48093) (w 0x72c3eb408b8096 0x211c045409f8376 0x8c024809f0b8e 0xe140258041008e))) (q (q (w 0x19ca011c003013a 0x18e2023c10d0466 0x9ec01740498046 0x3ea017c1d3054e) (w 0x153428b82431216 0x15406180f88097 0xadc1a7838c8117 0x7a04ec4290946)) (q (w 0x7e34182ef061e 0x35a04fc331068d 0x7ba050c3bd1046 0x46c0b840a39042) (w 0x243c2b9830a815f 0x151c27540c3878a 0x25240e340cf87b6 0x15c27740d78c36)))) (q (q (q (w 0x944302405780ba 0x15c0d781570472 0x77403681f31022 0x23bc10c82150e8a) (w 0x13f406b877d025a 0x96c20d868d0822 0x1d1202bc295019e 0xb2414e405d8e72)) (q (w 0x832036c4350852 0x5ec38840d78f8e 0x39e3e9872281cb 0x125a06bc0d70921) (w 0xe7433340eb83a2 0x161c0a880a881fb 0x226044839d021e 0x18b2054c8ef0f5d))) (q (q (w 0x245442c410d884e 0x1672087c10f07de 0x1c011413784da 0x40608085048047) (w 0x23020a8c27b0f21 0x11c42e5415588f6 0x1444da416f8382 0x1fcc4a0883082e3)) (q (w 0x18c178800305c2 0x19fc1ee88f48007 0x18fc093406390aa 0x199c4c88483106a) (w 0x10c00185c7000e 0xee07f86030076 0xf8433f83dd0bc5 0xee44d6842282f7))))) (q (q (q (q (w 0xbc407f803b02f6 0x1d3c33f87408077 0x16ea0bdc2f10a3e 0xef41e08325065e) (w 0x5ee01d817b05e2 0x21bc137812d0a51 0x171c203852d0a9a 0x65c41a8126832f)) (q (w 0x180c0218051000e 0xc2e389410076 0x122c0e0830c8077 0xaf43fe82b50076) (w 0x171c1de817b107e 0xbc430180510006 0x4b40b8403b86b2 0x3544af84070a5a))) (q (q (w 0xc2e382f10076 0xadc323403b8c06 0xec02082f1065a 0xe00185c71282) (w 0x86a01dc5130b8d 0x246c004404183d2 0x17f446a40438006 0xbcc0be40d585ca)) (q (w 0x13d20b8c33d08ce 0x11c4264826d045e 0x5ee1ed854705b6 0x1dfa0bec4a71261) (w 0x8d20cbc343091e 0xaa43aa849702a6 0x78c2ba41af83a6 0x7462298574838f)))) (q (q (q (w 0xd41a883930aa1 0x2ec145834705fa 0x15ac30380f90f52 0x85205dc3c70a2a) (w 0xa8c0dc821d0246 0x1c94122825b02ae 0x78e0f385370a7a 0x2c1aa82e70ab1)) (q (w 0x10f426383c30756 0x10642b580b909b6 0x16c15c831c8173 0x83643e86cc83fb) (w 0x1262117c57d12f9 0x16b211ac9b9072a 0x22d42e74239879a 0x1443b580b1018a))) (q (q (w 0x96c0dc81bd02ae 0xaa40a282790b92 0x196a122c58d039e 0x81c18888b9065e) (w 0x73c0e981210baa 0x91415382a50382 0x170c07f86950126 0x16b20e7c46b1226)) (q (w 0x19d42eb86a504b6 0xf0440988dd07ea 0x73c235891301fe 0x81e3cd85d4839f) (w 0x10843f2838f0456 0x3fc2e1846b039e 0x8e0118008839f 0x161c29980490719)))))) (q (q (q (q (q (w 0x259440982cd05b2 0x10841f08425067e 0x14741064049873a 0x9942d685c904b6) (w 0xf042e280ff0bae 0x1241ce8421005a 0x1392016c0ff039e 0x4ac27a81e5123a)) (q (w 0x6b40af8159024a 0x496203852d0356 0x8a095c02d0ba1 0xb44c740238132) (w 0xa409041e5839e 0x73a014c09b0d12 0x8e01689910046 0x177a106c69f1321))) (q (q (w 0x91601480db0332 0x8cc052814d0541 0x161442f871a84cb 0x1fc1328121009e) (w 0xf412280230012 0x73c07f80ed01e2 0xf60f2802d1322 0x1634122c233007d)) (q (w 0x73c0168991007a 0x834052426581fe 0xa24014802304ca 0x26440e780ff007a) (w 0x264201ec1e5005a 0xfc05240cb8196 0xa4011820d0df2 0x26440e780ff0512)))) (q (q (q (w 0xad201fc1e5005a 0x29c01580190db2 0x26c014804f0c8a 0xfc07680f10196) (w 0x26440e780ff007a 0x219a015c1e5005a 0x1a2201ec39f0136 0xb7410682a71092)) (q (w 0xfa401e80230196 0x26440e780ff07ca 0x13fa01ec02b005a 0x16c407483a3033e) (w 0xe7c1fd82d3051a 0xc201fc2af0562 0x73c07f803f048a 0xac0f2802d1322))) (q (q (w 0xa9a015c023007a 0x8c01580a5041a 0xc607f81cf005a 0xe3c0188577040d) (w 0x294053821d0466 0x73c07f80230056 0x1b3406d402b83ca 0xf40cc86e901d2)) (q (w 0x79401482890236 0xac016899101fe 0xa414482a7039e 0x3fc4c881e50056) (w 0x1632014c02d039e 0x73c07f82a7008e 0x794369802d1322 0x73c04d80228057))))) (q (q (q (q (w 0xa940a6858c8047 0x2b401689910552 0x8e0e780ff0046 0x7ea018c04d0241) (w 0xc201ec4ab04c2 0x73c016899103ca 0xbac1c0832c8063 0xf201fc051108e)) (q (w 0x172409286ef0442 0x14b40d581ad0822 0x704093803f080e 0x8c32282a90976) (w 0x26443cb8029010a 0xc42a185c7005a 0x196a011c0ff039e 0xa9c37081c1081e))) (q (q (w 0x87401580ff0baa 0xb40e78023041a 0xe8a011c02d0ba2 0x4ac11782a7095e) (w 0x2340f2802b0466 0x175c4c8828d054a 0xa407f802d0046 0xdac1af4023839e)) (q (w 0xae01186668053 0x8c07f84250ccd 0xc601185e4805b 0x1794016802301f9) (w 0xe7414f402d8046 0x3fc2f286670816 0xf601682d90046 0xf84409835f028d)))) (q (q (q (w 0x29c002808d0842 0x3fc018839d0136 0x25a4210403f807a 0xe7420080a7007e) (w 0x1407f80310136 0xc60118667007a 0xf8407f839d0841 0xf601185e50056)) (q (w 0x102a01fc0230815 0x172a01ec023007a 0x22445540478046 0xc407f80990b0e) (w 0x1d741a5404d873a 0xe32027c39d01fe 0x13c16682d90052 0x1692014c39d01fe))) (q (q (w 0xa40488241052e 0xf42e785c9018a 0x1794205804d12ca 0x153420340298046) (w 0x8c01485ca807b 0x102a014c0230cce 0x8c2f2804f821e 0xa6016802b0052)) (q (w 0xb6028848b0b8d 0x102c004804d0849 0xc401180ff073a 0xc601185e50056) (w 0xac011804f020d 0x55c291404d808e 0x101c3ee88330a5a 0x41c01f80cd12ca))))))) (q (q (q (q (q (q (w 0x1c01580290046 0x8e02680470062 0x14e402889990435 0x171a014c4070736) (w 0x50c2e3402b8986 0xfe27185c68063 0x171a023c1cb015d 0x7340b6404d9106)) (q (w 0x21619c8756809f 0xd1a044c52b0531 0x20ba046c33107a6 0x164415a865d06de) (w 0x173204cc5070d82 0x1fec070409b83aa 0x1a0449783bd0142 0x28600182ef07be))) (q (q (w 0x100c2ac839100e5 0x25c07d4073811a 0x14bc1ea809e811b 0x27e133811909f6) (w 0x6da052c25b051d 0x1440d285c702ae 0x4ec13180f9099a 0x97412f81230022)) (q (w 0xa3c33481c10476 0x151c0f38745044e 0x13f420c851507b6 0x1182008c5c90822) (w 0x13a440784030722 0x109c04e40a7866a 0xe441c9818e813b 0x16ac1e284e10aaa)))) (q (q (q (w 0x115c18340ad87b6 0xfcc14c40af9232 0x4600885ca8197 0xcaa066c3cf0b39) (w 0x1a1449740db8cee 0x1cac2ab81fe81c3 0x20540bd40e98686 0xb6c029893709de)) (q (w 0x31a076c3db0a8e 0x1c61db839b00e2 0x42063c05101f1 0xc0423040118046) (w 0x1d440f640f18556 0x88c0e4824281fb 0x16e02d808c820f 0x10f2046c7c10779))) (q (q (w 0x16842f8407180e2 0x1952092c4211302 0x49e21e84b30162 0x12da095c1130ffd) (w 0x1894253822b00d6 0x250a035c7ab0bc2 0xfac3f440ef81de 0x169c09689348277)) (q (w 0x104427e816103ce 0xef20a1c4070a5a 0x51e1f5813b121a 0x128c24f836506ad) (w 0x20342b18427029b 0x10442cd8161812e 0x5b60f380bd018a 0x4f422c815d0ae9))))) (q (q (q (q (w 0x3427b8427093e 0x5b41cd88f90436 0x304208859b09fa 0x79c4c281e7017a) (w 0x362e984110b36 0x24740fc812909e9 0x109c0c28165093e 0x15e412081e7099a)) (q (w 0x174c21e84110b36 0x11f4009400d801a 0x11043ac880f0606 0xeec16382e30782) (w 0xd3c1b2882f077e 0x79c21384a3093e 0x166c2bc83db0ae2 0x2c420987290822))) (q (q (w 0x134425284a08027 0xa341f5823d069e 0x4c42581471342 0x173c05884130e52) (w 0x2ec0a64013818a 0x7e42a0856104e6 0x59424f891d0002 0x79c2668427030a)) (q (w 0x1064208859b0482 0x4c21e8097012a 0x174c14a800d0976 0x156a000c0230ba2) (w 0xf043ab8527097e 0x96c48f81090972 0x140c0f38157047e 0x234c05b85c5080e)))) (q (q (q (w 0x2c404682ef008e 0x96c48f400d8002 0x234c0ab806b047e 0x101c2818001008e) (w 0x314006894303ce 0xe6c007863c801b 0x10442bc80970262 0xcdc0788758801f)) (q (w 0x24c43cd83670d46 0x157415d863d0422 0x25c053891d101a 0x164c2b884bb0182) (w 0x10442bc83db0b3e 0x12e414384888027 0x48c46181bd0d42 0x23e410d8051043a))) (q (q (w 0x13f421f80130736 0x4e0f380b10822 0x4c42589610275 0x10fc4df82b5058e) (w 0x400682ed0162 0x362e880c50b9e 0x133404a803302d1 0x145407c800b0482)) (q (w 0x3421e84190027 0x36000843f0342 0x1bc2035c12d0435 0x20e40ac813f0442) (w 0x3cc09684bd0916 0x1ac04b80c1017a 0x171c20884fd03ce 0x431f809b001a)))))) (q (q (q (q (q (w 0x13d2000c00d0b8e 0x8a4421408d8452 0x25c0d3883903ea 0x3e412084cd012a) (w 0x79c000892b087a 0x13f420c85150b8e 0x212000c00d0822 0x8c000400d8726)) (q (w 0x3140f381608003 0x10ec10d4085817a 0x13f42cd80850052 0x174c0f381d30822) (w 0x55c20e40858002 0x145407c80510376 0x74c0f3808503c6 0x3bc3d540858002))) (q (q (w 0x2140a185c68177 0x7641de40858ba6 0x48c0dc88cb0d12 0x6e2077c21d1072) (w 0x8fc0ab81bb003a 0xd2407786af04b6 0x15b40bc80990e12 0x405d81e703a6)) (q (w 0x3140588085008e 0x104427e83db0ae2 0x86a00ec4070a06 0x104427e839b119a) (w 0x40e981e7003a 0x144400981e2803b 0x74c0d08085087e 0xe82000c01d0002)))) (q (q (q (w 0x12841ab836106c6 0x56409f811903ee 0x4b425e848b1072 0x3cc40684f70ac6) (w 0x30406281e7012e 0x4e20884fd017a 0x13f4009806b0b8d 0x4e0f385c70822)) (q (w 0x69c41c81f50119 0x57c0ac80f9123a 0x1334120851509fa 0x171c0f384190822) (w 0x4c21e80010026 0x172401185d10002 0x25c04a87c88003 0x86c02c85b68027))) (q (q (w 0x7620884fd0736 0xdc0c184f70a49 0x25c07984bd0916 0xe44284037812a) (w 0xde201cc05501f2 0xc9c1c6875f0586 0x21541ce873310f6 0x192c2d085b9021e)) (q (w 0x1a0a02ac0010122 0xbbc22580a10f42 0x250a035c0010f4e 0x15421e8001067e) (w 0x192a035c06b010b 0xeba031c00100c6 0xd2c16c82cd10b6 0x124212875d0f32))))) (q (q (q (q (w 0x432585a1073a 0xccc23c408d8122 0xe743ae8543008e 0x26a023c5a10c96) (w 0x402385c71256 0x11e035808d0b92 0x8fc12d88010549 0x87409181bf02ae)) (q (w 0x13f40f388f90436 0x2dc20385030822 0x2661cd8051087a 0x26e00081270b8e) (w 0x17240358047096a 0x19c0e9893c808f 0x1d9422f874f05a2 0xd0c001879d1142))) (q (q (w 0x26c095864a80cf 0x402380670b92 0x704016874a80cf 0x44441b8423035e) (w 0xb600089430686 0x23d4016864b0879 0x19c000834302e2 0x21ac344402d808e)) (q (w 0x109443d81970b6a 0x16844b28115073a 0x425a80910c96 0x11c016806701ae) (w 0xa2016c0230b92 0xc016805503ce 0x23404c40298b92 0x8c01485c90002)))) (q (q (q (w 0x11e19f80008053 0x8c02380630049 0x40468126808f 0x8c02380290b8e) (w 0x4441f087e48053 0xe5a02ac0010052 0x192c259406383a6 0x4ac16a80630b8e)) (q (w 0x15400080470052 0x11c2d08024808f 0x15448980550002 0x9600080290256) (w 0x192a014c9b90431 0x940424047873a 0x12432540558046 0x942fa80010222))) (q (q (w 0x1a5c19940498046 0x1d742a1879907fe 0x11c01d8125084a 0x106421e85150c96) (w 0x250c02a802d0002 0x10f2016c0250092 0xb401dc0010b42 0x8c01280491286)) (q (w 0xde400c838c805b 0x248443d836d06e6 0x192c28a81250cea 0x10f420c8091008e) (w 0x9401680491286 0xea000c0230002 0x3fc01280491286 0xf043ac40018002)))))))))) (q (q (q (q (q (q (w 0x9639887b48033 0xb627387870925 0x128c1a788f1088d 0x190201dc4110b36) (w 0x6840bf40478342 0x1560ba85c68093 0x171a031c1b10b8d 0x1c842e340678b2e)) (q (w 0x2160d085a880d7 0x171a046c8330b8d 0x215c2e340999102 0x28643185c68137) (w 0x171a05bc8250b8d 0x23f42e340bb849e 0x30647985c6817b 0x171a062c9290b8d))) (q (q (w 0x68437640d782f2 0x3c641385c681df 0x171a079c81f0b8d 0x25642e3410f8ec2) (w 0x4964d885c6822b 0x171a093c6ad0b8d 0x6840c8412b82a2 0x4ee30b85c68263)) (q (w 0x171a09ec3fd0b8d 0x80c2e3413f8e26 0x51e4b985c68287 0x171a0a6c6f70b8d) (w 0x14042e3415185c2 0x57623485c682b3 0x171a0afc4f30b8d 0x12342e34161915a)))) (q (q (q (w 0x5a646385c682cb 0x171a027c04f0b8d 0x12c2e3402f805e 0x3ae07585c68097) (w 0x253a000c0010021 0x1d2c21140118382 0x5c6032800882db 0x2c0c283ad02d5)) (q (w 0x20e410a82190066 0x5ae096848b0cbe 0xbbc00f87c10085 0x18b40538618803f) (w 0xf6c2c985710c4e 0x182c290860e8087 0x29e30986110c12 0xf7c283896b0ee5))) (q (q (w 0xadc3f6843682eb 0x36e33b80db0652 0x20b6c34302d9 0x132c4d54179846e) (w 0x35c08a80091052 0x18420bdc0010a16 0x28c44e417f890e 0x3041d981c102fe)) (q (w 0x5640bd80050fba 0x454229850b08a2 0x5ee1ed85930002 0x227403e83b30145) (w 0xfa03ec0010fb2 0x41ed8547044e 0x142c0ac881d0206 0x5ee000817b052a))))) (q (q (q (q (w 0x13600082ef0099 0x50c25c84890ba9 0x160444881b300c6 0x8c13d85d110da) (w 0x1cb443f41438002 0x219444e8829031f 0x646000827b0286 0x1f6c1f588211005)) (q (w 0x174a0cbc0010506 0xcbc19282e308ea 0x20fc39183c10eb2 0x434589bf08e6) (w 0x11cc1d987228333 0xb0c0328147065a 0x21fc4018009095a 0x154436824b01a6))) (q (q (w 0x99c2c7419f8002 0xa3c135844705fe 0x18b408681290aea 0x15ec1ed85470bee) (w 0x2bc25441a18836 0x1afc1d4800f0852 0x6840cc86270866 0x1a2c4df82b5058e)) (q (w 0x167c2c98197033e 0x106c2c1857b07b6 0x172c18a886d0976 0x40bd819102ae) (w 0x151423984d6815f 0x1f6c1f589a10d16 0x66600080d10506 0x203c18c80b307a9)))) (q (q (q (w 0x203c4a484ec833f 0x1c8c12983c104b6 0x15d401d845303ba 0x41ed8571084e) (w 0x19144de41a5937e 0xf041f381090fc2 0xb8c1a787230d32 0x15d4223849d08a6)) (q (w 0x55c208859b084e 0x2425284ad00ea 0x34c2c0887f1006 0x65c0d081a50496) (w 0x1d600084bb02ae 0x151c1d485af051d 0xf6c2e580750b3e 0x135203ac4bb0086))) (q (q (w 0x1f6c1f589a10fa6 0x40688283109a 0x64405780748213 0x402a886d02f6) (w 0x40c0cc810880eb 0x1d60bd819100ea 0x151c2e582270055 0x40c8810307b6)) (q (w 0x5ec03a881d015f 0x109c01d40758002 0x1e240cbc1dd0213 0x5c20ccc00101a2) (w 0xb8c15b832d0e2e 0x15ec21384470f46 0x402a81570836 0x1174036880a82e3)))))) (q (q (w 0x1ee409481e108b6 0x4344c2857511be 0x6642e281710c62 0x167c2b885d30ba2) (w 0x166c20d857b07b6 0x15a20d2c1570822 0x167c31781d70df6 0x116c33e41a787b6)) (q (w 0x15d416d812904da 0x43414783910726 0x5c405486290c62 0x151c0d285cb034e) (w 0x55c20d857b07b6 0x1718046 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,14698537099),(6,62128917127200),(7,7583563783),(8,91268994965550),(9,351320358118416394),(12,121502545084448),(14,32340499862311035881127958),(15,1135039063265075407),(17,33),(18,13651725634908044509234),(20,170434503163926),(21,96720965417101575888158752),(22,12987642820769730011168),(23,8892384591956231323694),(24,1058448727105191982),(27,477413449492815895),(28,100955857984391787460165643),(29,8080367517457847828522),(30,321),(31,96722736381093845670412320),(32,170426852622355),(33,72544183262023821103546400),(34,119860794843279),(35,94017841840175),(36,1053936882281431087),(37,130872344585080844925009942),(38,129207314800686),(39,132503701921838),(42,102815813951534),(43,1080977164629041184),(45,157235464634375),(46,131945757794336),(48,2877899250978160459782),(49,97318256042030),(50,113809051148334),(51,103915459821614),(53,93469830922286),(54,1693550280258109513),(55,50032745381907),(56,27203745788132369400823830),(57,15054128499941815476256),(58,1139542662154248238),(59,8117414171977224265882),(60,1139534415615615175),(62,1139531115872657578),(66,1053958323831988271),(67,10183021592041931055122),(68,1441257438237392928),(69,1288079526508888075),(70,102814673100846),(76,76473413397078220452659246),(77,846779546095403054),(78,111838847155969964764889138),(79,479133691218048271657400916156215307010077),(80,101716235460654),(81,139102986330258),(82,175934544551968),(83,896344759624742158218955325504),(84,1135039060378517592),(86,37783212012043701217615904),(87,76473413581746145401733166),(89,1842129479905026062),(90,8670951602728899674158),(91,8670951612624504176686),(92,264948488252807816898867888157),(93,58337570675911231357968430),(94,846779545893888046),(95,1058448726903808046),(96,8080516174183534911534),(97,37783211994024354503131168),(98,1085473625216540718),(99,157239759601690),(101,37783211994006760236449824),(102,37782806116112936961736748),(103,8855301882247194730528),(106,60149737269758787654810196241998233606),(107,129207314243630),(109,886441239347352600868713250854),(112,9335065929974676054216),(114,1139543212647997579),(115,9335043409777113260203),(116,9298244509317771944078),(117,1085495067505139758),(118,37781330151373519831818246),(119,8633918497493259206703),(120,128104917188654),(121,1058449279075696686),(122,139103993340121),(123,157232310468630),(124,157232310468622),(125,157232310435854),(126,13208949749342353801280),(128,67707889543612271711486012),(129,123158188490785),(130,1139531664017686696),(131,1441214007527940128),(132,986372987970535466),(133,1008926176184057889),(134,131957099724899),(135,8892389095555858694190),(138,129758144192558),(140,222104838832168),(146,1139543212647997486),(147,9335137998013403193390),(148,24025776169),(149,76473413397078220318531630),(151,164380478373928),(152,1053939631060500527),(153,792726452680319022),(155,37782806057556795218960436),(157,1085460428459401262),(158,8080525187430506258478),(159,1058448728581586990),(161,76473413581746146945359918),(163,986402131606036526),(165,4612167957469693886543),(166,932338592495321134),(167,1139543212648169641),(168,113812003971118),(170,13577938674006771900464),(172,1135039063264813102),(174,9298217465177468682286),(175,932341891030114350),(176,139100771688494),(178,1085497817961938990),(179,17531121683048928624328710),(180,8892267506061762740270),(181,93702893330969380973314095),(182,1085491219147260046),(183,105564995026976),(184,623994323983093689522658304046),(186,9335137997465191145678),(187,9298240005715928809532),(188,59),(189,1080993118219362350),(190,206716575555640),(191,13577884607721163456560),(192,1058448728715903022),(199,76473413581726354796544146),(200,9335133493865496453166),(203,986386735020466218),(204,986394431803187242),(206,1085491218207809689),(207,58491832863486711030053729656237195293),(208,594281946773372646686487560224),(211,1135039063197745258),(212,747805852612901954708832616486),(217,97318255845422),(218,97317987409966),(227,4575274454475914690598),(232,15905677354),(234,43433863675930),(239,234211372563619850),(254,183623744045063),(258,139102986379445),(260,118761350283287),(267,1139514066327568409),(274,35737483550734),(282,83569863827481),(284,85770296320060),(312,37478951172067865624117276),(327,175926223011872),(328,68010158000120707742744718),(332,1441187618913452064),(333,1441187618913386528),(342,3099404326940413845510),(351,1085481323139809415),(359,65289742720455634127601812),(363,206715971502136),(378,8043645193034236928064),(379,995415378242396298),(387,1657386792527921232),(389,1711436585663037532),(390,132505983885488),(393,132505983983792),(397,166029410254862),(413,1058469622054510795),(415,123708951240861),(418,1711436585663037500),(425,1013416031379914909),(440,96767157788718),(446,1085496717913850063),(461,2147663886),(464,53332488683552),(467,1558296054712647754),(469,1558296054712582170),(472,14832787611),(475,3758506006),(481,436899196801646618),(484,37782806098097438940626988),(491,563003285104230429),(492,37480131907821365445066780),(493,413),(497,9335137989217175961781),(498,121510733349021),(504,68727060914218),(507,139103053611165),(514,53330676514872),(515,432),(516,138554571948088),(518,9298240005716868702286),(520,420),(522,4169401058205087760416),(523,1139544861982556253),(524,428),(525,424),(533,196820165550118),(542,2147696662),(545,7181221926),(546,8301904129614287274145),(547,58830449360938),(551,1135039063264829610),(561,68727060914236),(566,1013428676367556761),(567,7785431122),(568,35738154827808),(569,1080994218401956027),(578,26391433527334),(581,3221610510),(585,1585350638228439072),(589,896373164474025087224644976666),(592,7785300018),(606,3154460686),(608,175926222913568),(610,119857237680263),(612,35737886392352),(620,1008919579114192929),(621,50029926785038),(622,208915598770236),(623,864774695365640216),(624,563003285842821152),(627,1134992874514612256),(628,508960090113040416),(631,213856219643910),(635,222652312666118),(636,224851335921670),(638,3449143),(643,139104395944141),(645,129205167022126),(647,3383583),(650,3514655),(651,3547423),(652,6789090952341407989849),(653,7785349145),(654,1013416031648391321),(656,13356005721448725045327),(661,1572921),(664,9298240005718076661856),(666,102814874558598),(668,3547447),(669,128104447197230),(671,208915598639164),(678,3547457),(679,1630361895087759402),(681,109415830383387161211174954),(682,563003285842886688),(687,3514703),(690,3383643),(691,2398310943704054161418),(693,3514715),(695,9298244509316631068872),(698,7248633898),(701,3481959),(703,1053955569750753322),(704,9335133493863080468652),(705,3481963),(708,8892384613948544639144),(714,1135030266030686301),(716,114362497228815),(717,3449203),(720,123708011454487),(721,3449209),(726,8389361724),(728,995414278193504406),(732,1139534414675976345),(734,1085496716705767594),(735,4362567712),(736,869297544232173721),(748,85772107743255),(749,12684107808),(759,12987642858157554401312),(761,139104395993248),(764,927847080649941034),(765,7084400972809869197339),(768,70730204160208885702017159),(771,3514721),(793,93468018917422),(794,1085496718383653081),(797,896344759624742151614636867626),(798,196820165247014),(801,3221610538),(802,14564294809),(805,1245207),(806,139104395731117),(807,8301904131263554740377),(812,9298244509318241452204),(815,166029477404714),(818,13825630351),(819,15033958433),(820,170428664791078),(821,8043645211177990488091),(823,139104396075210),(827,132505379938511),(831,1013431426891784399),(834,139103322218696),(835,1058449279075876910),(836,106115288629401),(838,3481903),(845,3416445),(846,123158187999289),(851,1139516821147631770),(852,842267148361449518),(863,128657893646432),(864,1139543212648005808),(867,132505715417264),(870,103366643843242),(871,8634058125027579117706),(872,9298244509315087335596),(873,132504104632497),(874,9298244509314483323048),(875,114363101986951),(877,8634062630277010899082),(878,8080606234080313499791),(880,8389328952),(882,113812742193233),(883,102816753819802),(888,1918659564040838266886),(889,32340684347767820887670790),(890,8634062628074497925258),(893,128655746220089),(895,1135026963334570077),(897,12685041810),(898,8634058125023820988551),(901,15771852939),(904,139104396075178),(907,120410080764051),(909,945868085222645907),(911,990912328639144083),(917,9298244509316563935374),(918,16443138194),(919,139104395993293),(922,1085491220020134095),(926,157232109142041),(927,3506368),(929,131954281717937),(930,4362469408),(931,15101272268),(935,123709890977992),(936,128655746162752),(937,9335151511563212128460),(939,53332220182560),(940,53332488618016),(941,132506252378321),(945,792727003308638254),(948,120410617782426),(954,106115490054193),(957,1135037413930541228),(961,9298244509318241820880),(962,1139540460647653546),(966,17531343052985563827470346),(969,8892384605701536342214),(970,8634058125577939419334),(976,130307229155533),(977,196820165476422),(981,119856968712215),(982,1058448728111824942),(984,869297544366366874),(985,98416425255046),(987,1842040971433844776),(993,106115489988665),(998,1711436585461702748),(999,132506990485703),(1000,132506990485680),(1004,1139516821147566234),(1006,102815746965650),(1008,10268893322),(1011,132504104607790),(1017,986402131404865678),(1018,76472048338016765945921697),(1019,869297544769175725),(1025,9335133493863080427692),(1026,106115557187752),(1031,12987016787981905813536),(1034,1819489987075645487),(1035,102816485294234),(1037,203418040549458),(1044,103366643761299),(1045,1288079523354746894),(1054,9298240006265349947546),(1058,15772262570),(1059,13824811023),(1063,132506923262125),(1065,927847080649941007),(1070,986399381686542483),(1072,102816753819818),(1074,139100771688618),(1078,102815948431406),(1079,131954280636463),(1080,1085495068646342832),(1082,12416508038),(1083,846779546699251858),(1084,2064501),(1086,869298094256513184),(1087,9335151511563211866284),(1092,132503232192558),(1094,121510599188622),(1097,96768433127470),(1098,1085491220020134100),(1102,1139516821147631786),(1103,1058466322579603590),(1106,138554169589859),(1107,9298212975317508284491),(1112,8634058125027780444298),(1113,9298167934925336166493),(1116,123709018439840),(1121,1058466322848104590),(1127,96768432914478),(1129,1135039063264690346),(1131,117111814414470),(1132,70730204092622452745166912),(1133,981870491076845706),(1135,138554572185712),(1136,119855156797469),(1137,134704805863570),(1138,8634058125027579355278),(1139,139104060145844),(1140,1139526716819398811),(1142,14020088509750865256508),(1143,131954281152569),(1146,1013424279059439769),(1147,1013416030842986649),(1149,1139513522210095258),(1153,132503030800430),(1154,103366643884202),(1155,93469629595694),(1160,12886351904),(1164,1630361895557537869),(1174,9335137990317962666160),(1175,1013430876934668495),(1176,206715971575864),(1177,2103163035773976002566),(1179,222654258888719),(1181,1918673077040220094479),(1182,1085495068646301872),(1187,1139543212715114672),(1188,113262583201849),(1189,8892344070006086434985),(1190,76169411027718040785748122),(1191,96768164479022),(1192,138553095626845),(1193,96768433111086),(1197,106114953125934),(1198,12886147129),(1202,132506251927705),(1206,869297543829495962),(1211,7748434236364347834515),(1212,196819762872367),(1214,10469777441),(1215,14161445043),(1218,13651725653608265285682),(1221,106114751733806),(1222,1085473625686343726),(1227,869298093988061337),(1230,196825936961634),(1231,9298240006267497734291),(1233,9298023790046486437952),(1234,196820165550127),(1236,128106930692230),(1237,120960977428627),(1239,1013430327245922507),(1241,8892384605702140330191),(1243,1085491220020060364),(1244,1245241),(1246,65289410679054060817121415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18ec223819f0f45 0x145c1ed8571084e 0x106c2c1857b080e 0xc5c059419f801a) (w 0x43403983d7088e 0x15c40cf861b0c62 0x2ce203851707b6 0x17440cc85c512fa)) (q (w 0x6660b881570ba6 0x10ac03882130075 0x18743098227084e 0x5e420d857b074a) (w 0x237c237407187e2 0x1b6c1a78071021a 0x69c05985c501a2 0x14c42ba40718002))) (q (q (w 0x67c0118070833f 0x1540b88199034e 0x552038c00102ae 0x10ac09189530382) (w 0xf6c2c985d502ab 0x174c2e8841b0af6 0x1c60bd807500e2 0x1b6a03ac28f02ed)) (q (w 0x205c12c808d12fe 0x67c31341718002 0x6660f5800082f7 0x20cfc2750001) (w 0x9f400041a584fe 0x5ce0b98000835b 0x20d7c50b0001 0x34400040d381a6)))) (q (q (q (w 0x6c6126800081a3 0x20dbc2490001 0x32400041b984f2 0x6ee12880008193) (w 0x20dec2550001 0x94c00041bf84ae 0x72e14180008393 0x20e6c2590001)) (q (w 0x15400041cf90da 0x74e13d800080ab 0x20ebc2770001 0xa0400041d9848e) (w 0x796125800083c7 0x20f3c6e70001 0x1fdc0004085810a 0x7b638f800083d7))) (q (q (w 0x20fac8290001 0x201400041f7907a 0x236046800083f7 0x59a0ffc7d90001) (w 0x264000416782f2 0x26e04d80008133 0x2101c8770001 0x218400040b7816e)) (q (w 0x2ee05d8000840f 0x2106c1790f19 0x5e40d4421190ba 0x86e47d80008353) (w 0x205ec0bd0001 0x3040004229913a 0x8be0bc82708183 0x211bc5350001))))) (q (q (q (q (w 0x2534000402b8056 0x3be07780008477 0x211ec9050001 0x2d4000423f8d9a) (w 0x3ce0798000816b 0x20c0c1810001 0x25b400042418f0a 0x9163d880008487)) (q (w 0x2087c10f0001 0x4940004115822a 0x91e3438000824b 0x2093c1270001) (w 0xfc00042498f5a 0x4ae0958000807f 0x2125c4730001 0x4f4000424d9356))) (q (q (w 0x4fe09f8000827b 0x2127c7dd0001 0x1fd40004251909e 0x956432800084a7) (w 0x212bc5c10001 0x54400042598d4e 0x5660ac800082a3 0x20aec15d0001)) (q (w 0x58400040bf817e 0x97640b800082c3 0x212fc6a90001 0x13c000407780ee) (w 0xbe0178000809f 0x2130c7170001 0x39400040318062 0x3560bc80d48003)))) (q (q (q (w 0x48201bc179006d 0x1b7429d40e580d6 0x9140fd8659022e 0x13c3f3802f03a6) (w 0x240c49641178392 0x13c0d28121049a 0xd0421c80ea82f3 0x6b4090824d07ca)) (q (w 0x137a0d6c25f009e 0x22cc4bb83a1072a 0x6b411d820b06ba 0x72412f817904b6) (w 0x6bc038825f022e 0xeec1978018822f 0xad416183590656 0x19415f87f305d2))) (q (q (w 0x45e03881170033 0xbe4481892d0779 0x6bc0d285070242 0x1d4440d417980aa) (w 0x96c122828f0bae 0x166c1ed8547069e 0x1540d786db0822 0x6b602781c902f2)) (q (w 0xa3c30989a30b59 0x151c12d8121033e 0x5428c41fb87b6 0xdc4273802d0d12) (w 0x240c149808f0266 0x5e40d681fb023a 0x15c41ae83590012 0x174408b86db07b6)))))) (q (q (q (q (q (w 0x154038804f0392 0x82421e4015835e 0xd641978757071e 0x51c16182b50656) (w 0x1c403282bf00ca 0x45e3f386d4811f 0x812047c08f0ba1 0x26341b886c70b62)) (q (w 0x170a0a3c2c10fce 0xf4404f8141046a 0x13040c585c50926 0x1344102820f0156) (w 0x114c2d880170afe 0x251c1b886c7129e 0xf6c2b8854702ae 0x172c2df82c1058e))) (q (q (w 0x79404783e3028e 0x1540698009035e 0x5e03880b101a2 0x5a04fc1c10e89) (w 0x51c2e5809f018e 0x24203851707c6 0x2c40f2805501a6 0x31c09d401780e2)) (q (w 0x13c00b81210157 0x24203851700e2 0x5e058805501a6 0x2ae20385170155) (w 0x111c07c83170eb1 0x1d4430786091346 0x1b5209dc4070a2e 0x2ac08b813b013e)))) (q (q (q (w 0x55c038804f002e 0x1540698009011e 0x17440d780b101a2 0xc7c0b44015802a) (w 0x2224189838d0646 0x66410881ed0db6 0x1c412f87b30102 0x540ec81b100aa)) (q (w 0x6c400c8017835e 0xea00cc071002a 0x124a01dc6270d7e 0xdfc1c483c1137a) (w 0x764101810507c6 0x1b6c0f78201023a 0x15c40d88055000a 0x2292047c1af07b6))) (q (q (w 0x166c251808f094e 0x1b6c1a784110942 0x13c00b803b0032 0x1540d7815700e2) (w 0x5600a81b103ba 0x96c09e87e702dd 0x93a00bc1bb039a 0xb200cc0310cca)) (q (w 0xf6c1c78571059e 0x2fc10085d109ce 0x240f7823d1206 0x34c0db80c1076a) (w 0x114400b801901a2 0x54038812501ae 0xc840754017809a 0x48407283bf01e2))))) (q (q (q (q (w 0x9740e680811112 0x66027824f02e2 0x304016c7e71221 0x5c00a80710032) (w 0x5e0878666802b 0x199a00cc0ff00e2 0x3fc00c803b805e 0x179a00ac071002a)) (q (w 0x25741128101082a 0xe3438d838f0b96 0xc8c4bf807b0cce 0x14412d81cb03ba) (w 0x114412e824f03fe 0x211401880f30302 0x96c0444019835e 0x1c6203854d0392))) (q (q (w 0x764047c1991005 0x172c0e780710157 0x97c00a80190322 0x194300815e817f) (w 0x35c33380be81af 0x5400c8191011a 0x153426085ca817f 0x2fc0e084070322)) (q (w 0x1da080c0150032 0x3fc08181cb07ee 0x2fc0d988b10202 0x5400c8191011a) (w 0x6f40e580ae80ef 0x6600a801900ee 0x12ec02185db0aa5 0x97a03bc41b0b06)))) (q (q (q (w 0x1dc0e481cf011e 0x23405b819102ae 0x63a047c0150032 0x7240e7808f000a) (w 0x2dc0c8815700ee 0x23e00a8019011a 0x174c26c854f0215 0x106c2c18157011e)) (q (w 0x23400c80b70322 0xe4106408f802a 0x60c4778949045a 0x17442e5829b0532) (w 0x72c09c810300ee 0x6f412a812104b6 0x157c0c8808f04ba 0x101c20c854d0a2e))) (q (q (w 0x540468019016e 0xe4c1c880b88033 0x171429f83a10c4a 0x1f342eb40398dfe) (w 0x174c03bc5d512a2 0x23e0bd83db0b56 0x4da057c15902ae 0x78416b83911232)) (q (w 0x2a4086863109c2 0x188c46f88ef130a 0x106c2c183db0b3e 0x69c14784110b36) (w 0x2ba054c4070a9a 0xf6205cc019002a 0xe4418284550a9e 0x13a4407800d0aea))))))) (q (q (q (q (q (q (w 0xf6c2b88985004a 0x10442cd841b0b06 0x1164083822e817f 0x2a405f81f308aa) (w 0x101c2a680b3051e 0x15d420d8583014e 0x96c0df4101834e 0x261431888ed03ba)) (q (w 0x17440aa862311be 0x10442cd81590ba6 0x164c2d5841b0af6 0x96c0de410387b6) (w 0x6405c8102820f 0x2540304019802a 0x20ac1d5843d006a 0xbd42f6800f0bf6))) (q (q (w 0x15ac20385170c16 0x96c0e5828f0832 0x3e203854d0976 0x3c407828f05e9) (w 0x101c2a6825b0396 0x1842007c3db0ae2 0x101c007854d051e 0x1294498400f84b6)) (q (w 0x7940e7822710fe 0xd60d783db0b3e 0x1d1411b81c101ad 0x55c0a880350342) (w 0x6442e584bb035e 0xd60d78019002a 0x144213899d0d9d 0x15ec203851701f2)))) (q (q (q (w 0x2ba030c1510836 0xd60118015006a 0x74c11f82530131 0x91c3a1823e8133) (w 0x5642288099001e 0x25c1b082ac815f 0x1274109842f0aaa 0x18c421e83c300da)) (q (w 0x188c46f8985021a 0x2c42e9819102aa 0xf6c2cf8593062a 0x10442cd841b0af6) (w 0x5400c8035015e 0x240da860080db 0x3c0fa809b029a 0x2a430840b982a2))) (q (q (w 0x1b405c81a700c2 0x640588015015e 0x31c0724035806a 0xd6011803480c3) (w 0x84c24d842b0c45 0x10f4059840d017e 0x2c40a185d30aea 0x15ec20c856b0032)) (q (w 0xd400a841b0b06 0x105a036c1af02ae 0x120416b8759094a 0x114c1ed859f08fe) (w 0x188c2a7861a8153 0x1d1411380a8815f 0x10c2ba8553015e 0x79403681010976))))) (q (q (q (q (w 0x160c00c8157035e 0x10e01a80150836 0x1da036c70b016d 0x174c0c883db0b56) (w 0x5400c803500da 0x7d40c781ba80ef 0x10c12a800f0153 0x5400c803500da)) (q (w 0x61414d400f80ee 0xcc04a81670306 0x29c21e80f9012e 0x1b403b800f0202) (w 0x106c2a685170b06 0x640588015080e 0x3e2e88023006a 0x66036808d016d))) (q (q (w 0x15fa01ac06f01a9 0x1440184043881a 0x1b607b80fb0162 0x4840728045029d) (w 0x6bc23281270482 0x574022849680ef 0xf4c06640b38fce 0x1a6c2d1830b05ae)) (q (w 0x15242a5826d04d2 0x129c113803f0196 0xc205bc6250c16 0xd3c058838d0646) (w 0x2e617183a70756 0x93c191897f0e35 0x6bc018818104ba 0xb0c247832a817f)))) (q (q (q (w 0x3e4004876300a2 0x165405f80b10192 0x24c2f486450172 0x143c2b2806d0122) (w 0x184c113803f0a8e 0x2e205fc1af0b7a 0x145c2b2806d0122 0xc2c1c785b30b56)) (q (w 0x2fc25383c50186 0x114c0b280b3016e 0x1dc0a8844d08a2 0x5400781af009e) (w 0xb5c1e583c880db 0x9a434d85a30616 0x32c2a4854b04da 0x2cc34e860d007e))) (q (q (w 0x129c228845302ca 0x13c03b862b089a 0x3c03681af0c3e 0x3fc00b403f802a) (w 0x5400c800f007e 0x114c0ab8574802f 0x74c2e989470136 0x3c00b87e7007f)) (q (w 0x1de0e8894680db 0x704015825b02ae 0x89c3a2854d080a 0x2ce310860b080e) (w 0x96c03bc0770ba5 0x89c3a284050382 0x18205bc1570b96 0x18625d81a50bf6)))))) (q (q (q (q (q (w 0x6d444687e1059d 0x53408282010bba 0x7d411e890311d2 0x6f40dd823f042e) (w 0x101c28b80610136 0xaa04dc04f02a2 0x2dc04d8227007a 0x5c03680150166)) (q (w 0xe201ec5d1001e 0x1b444c6825b0372 0xf6c2d587e70ba6 0x7e426d822e8073) (w 0x4e416b8051094e 0x196436a84310a76 0x1d1414781c10316 0x15342e5809b844e))) (q (q (w 0x173c1ed859f080e 0x2ce0278039009e 0x2de02780f10cb1 0x5c01e80b3001d) (w 0xea01ec5d1002a 0x3c01e803b81fe 0x1b4305403d802e 0x6240b3406d802a)) (q (w 0x153c045805b00de 0x183c3a882e511b2 0x101c28b806d0c12 0xf400a841b0b06) (w 0x55c03b406d802e 0x1534202802b04b6 0xfc0368227080e 0x1b201fc017001e)))) (q (q (q (w 0xfc0e087e70e8a 0x4a43db403f801e 0x1894147842700e6 0x101c2a686150c42) (w 0x106c2bd83db0ae2 0x1534027809a80db 0x1ce1ed859f080e 0x1b203bc35501a9)) (q (w 0x13c01c85cb00e6 0xf400a803f001e 0x52a00ac5d1002e 0x183c045805b00ee) (w 0x145c30986090ea2 0xe620d8583080e 0x18bc45384270069 0x145c045841b0b06))) (q (q (w 0xec00a4035880e 0x2f2007c00f002e 0x35200ac12103c6 0x5e172842703fa) (w 0xe3402880910735 0x19fc3a782bd0656 0xd74130824d135e 0xe6a01dc25f001e)) (q (w 0xc8447a803d8c96 0x16fc1df87690b96 0x73412d805112fe 0xec12e823f0c66) (w 0x19fc1dd403b801e 0x26bc161832b0522 0x3c01d80650fe6 0x6bc37a825e8077))))) (q (q (q (q (w 0x5c40348030807f 0xfe01d808d007e 0x1b61ef80e70779 0x1ce090895b0265) (w 0x192c0ee89b9076d 0x1de0cf851d0392 0x1cc23680510079 0xf600780770242)) (q (w 0x1d412d81970391 0x73c0ab803d034e 0xd6403683db0a8e 0x6bc36d837f001e) (w 0x1401d808d049e 0x18c013403d807e 0x1e0c3e882df0366 0x1d6c44a874f0ef6))) (q (q (w 0xe241bf8387007a 0x1b6c1ac806d039e 0x14127808d035e 0x9e007803b007e) (w 0x107a01dc11304ad 0x24f201ec4cb0676 0xf40ac888901e2 0x114408a825d008a)) (q (w 0x6bc00c803101e6 0x26340a980ea8063 0x66409581210686 0xfe0e781d304b2) (w 0x134c1bd81d90105 0x24bc159824b0ea6 0x1a141c3838b0702 0x18e02a88b111ca)))) (q (q (q (w 0x12ec0e480710cd5 0x18c028803f01f2 0x3c01884190a2a 0x9c01880ab004e) (w 0x1e5201fc00f039e 0xd0c39789b700f2 0x19416188e480c7 0x18c01f825f00db)) (q (w 0xfe00780270062 0x224038c5530c1d 0x1ce0e4825904b6 0x106c2c183db0a8e) (w 0x1e60ab80ab00ef 0xd6c4ae82c50e35 0x240c4a582990562 0x96412d812100e2))) (q (q (w 0x151c0ab81c90436 0x1cbc20d858307b6 0xc40e7825f00f2 0x235c4a54083801e) (w 0x484444808b871a 0x20c0cc80810f66 0x97c03c872f0e8e 0x1540e7800f0062)) (q (w 0x1dc381818e80f3 0x151c0ab807280ef 0x1ce20d858307b6 0x24401086fb0095) (w 0xb041af8575071a 0x1a141f6807108a6 0x1cb405180c5099e 0x1d1c039870303de)))))))) (q (q (q (q (q (q (q (w 0x1e400280770e5e 0xfc203841b0b06 0x55c00780270062 0x8ac10c4021839e) (w 0x48c0a282a90b42 0x1eaa01fc98b129e 0x106428a80fb09b6 0x12c028803e8097)) (q (w 0x17144c588f70b86 0x73c0cf81b90242 0x96c03a84070a72 0xc41ed85470392) (w 0xa8c43a894e807f 0x18941f8862080e7 0x106c2bd842a80ef 0x48c008874480f3))) (q (q (w 0x239415b807901fa 0x460d3841b0af6 0x1714039805109b5 0x1ce007833f1316) (w 0x10241c784330139 0x1cc0d385cb044e 0x6640ec87b30242 0x175403b803f03ba)) (q (w 0x1540e7815704be 0x166c20d857b0042 0x9c00780310822 0x3c013803100da) (w 0x11dc4d987a0807f 0xd0c07481b3092a 0x3c0138031007e 0xd201fc021039e)))) (q (q (q (w 0x145402d85d30a42 0xd620d85830832 0x175403b803f0086 0x3c01881570042) (w 0x1a429d405b804e 0x1a63f381170cb2 0x196436a8149129d 0x1302039c66500db)) (q (w 0x1c403980798382 0x55c12f805b00d2 0x151c0108055039e 0xfc20d858307b6) (w 0x16e013800f0062 0x2ba034c0770c45 0x106c2c185d3006a 0xc40ab80690086))) (q (q (w 0x3ec02585d8806b 0x144021c4190a2a 0x1f9c089811100da 0x1d14038402f805e) (w 0x722025c41b0b06 0x1b5408e81ef014a 0xbc038804b0382 0x160c02d8005006a)) (q (w 0xfc1ed841b0a8e 0xc40ab81cf0042 0x241a010c00f004e 0xbe467898b026a) (w 0xec05083530085 0x2ec12740359126 0xbe0178051006a 0x840178005049d))))) (q (q (q (q (w 0x182a017c027001e 0x6f412d808900c2 0x1e44a9403582c2 0x26142e5842b0246) (w 0x1d412d81bf03ba 0x15ec1ed8547034e 0xd4208859b0836 0x14541ed85470042)) (q (w 0x9c00780310832 0x1f9c05b402f805e 0x18c045403583fe 0x20403d80151112) (w 0x9740e68747000a 0x3c018872f049e 0x1b843a28612802b 0x1cd41c7839d12ba))) (q (q (w 0xee1a185890f06 0xec3a280390c15 0x5405b81c11206 0xc4010802f006a) (w 0x172a00ac027001e 0xa441c640218b7e 0x244325839d0586 0x34c12f8065087a)) (q (w 0x9e00a80b1001e 0x1b3c458838101c1 0x12b40638055035e 0x2c4007887f1006) (w 0x145400a81e5039e 0xbe01381af0832 0x1754008851d0c9d 0x3e421e80510c96)))) (q (q (q (w 0x14540f280b1001e 0x9c01781af0832 0x19436b4011802a 0x6cc186856e804f) (w 0x26cc07482bd0e6a 0x97c06980630f26 0x3c0088343004e 0x170a008c015035e)) (q (w 0x1e841c7839d0a36 0x21fc26984a50496 0xfc42e9402f87be 0xbc018c5d70baa) (w 0x144016806c805f 0xb620c851501f2 0x2c4007802f02ea 0x540f281cf02ae))) (q (q (w 0x238a01ac1af0022 0x474167403980fe 0x1604401820f0072 0x244018839d10fe) (w 0xc6058843d0c96 0x1c4158809f10e1 0x1c6c2d089a9058a 0x36439785f300fe)) (q (w 0xc44b2802d098a 0x160c01a843d0c96 0x1540f280110836 0x3c0ab81af039e) (w 0xe32008c0150162 0xb34124889f0036 0x3d420f834b03b6 0x134007812500fa)))))) (q (q (q (q (q (w 0x4540cd884508a2 0x123c31a841e8037 0xed400d815902ca 0x114408a80c10766) (w 0x8200dc0d3001e 0x28c11481bb04b6 0x44069800f07be 0x67c0904021802a)) (q (w 0x96c147817708da 0x19c325839d0063 0x21a01ac0f900a2 0x61c06f80dd0e7a) (w 0x13bc0b38509030a 0x47c0f8802f0066 0x2540058035047e 0x2c400780f9087a))) (q (q (w 0x14541ed850d0a8e 0x1714008801b0832 0xbe00a80d10042 0x84017804f0059) (w 0x4400a80b10036 0x1ac0ed813e8037 0x107c1fa80b48043 0xcec0108045007a)) (q (w 0x11440ac809902c2 0x236c1c64021822a 0x18cc1d880e30646 0x22e4013863506fa) (w 0x454010834302ca 0x5440078451108a 0x54438286328043 0x8420c8515018e)))) (q (q (q (w 0x6c00880150162 0x182401980168043 0xa3c038860b0c1e 0xf6c2a3825b03a6) (w 0x106c2c184190abe 0x10f407c80950032 0x58405484190a2a 0x6400880150162)) (q (w 0x5da00bc01b0042 0x96c018828f03ae 0x192c28e823e804f 0x29c113802a805b) (w 0x192c1ce8027005a 0x54058800f087a 0x160c1ed85470022 0x6c01080190836))) (q (q (w 0x25942624017802e 0x233c481864b026a 0x10f407c8051120e 0x106428a80b1001e) (w 0x54008801b002e 0x2c21e400f8046 0x2e20c851501f2 0xca41978433060d)) (q (w 0x164c00285d5008e 0xc6a002c00f07b6 0x4620d868d108e 0x6540248449000a) (w 0x55c00788e708a6 0x9640f7800703a6 0x56470853e800b 0xf6c2d580178bae))))) (q (q (q (q (w 0x9140e485c504b6 0x660f78005003e 0x3bc2e28003002d 0xf6c2d5825b0372) (w 0x3c0f780190392 0x542e24017800a 0xf6c2d581b90bae 0x7043e1401584b6)) (q (w 0x13f40968485042a 0x540e481dd0822 0x174a00ac157133e 0x23c07781dd0212) (w 0x11140f54019800e 0x46c0c9801910fa 0x1c00a81310092 0x140ab800f002e))) (q (q (w 0x1600781570022 0x4600281ff03ed 0x5623182390c41 0x7b200bc9a50c5d) (w 0x5c00a85ad0782 0x96c04281dd130a 0x90c11f824f039a 0x106c2bd800503fe)) (q (w 0x3c00884110b36 0x4602e8610800b 0x14007886f0c85 0x15c2fc401582ae) (w 0x6601b80f8802f 0x10b418382b70dc9 0x12f4219812d00a2 0x106c2bd83db0b26)))) (q (q (q (w 0x5c22684530022 0x6600c839a802f 0x68c226845302fd 0x1cfc28a843f0032) (w 0x33a00dc3db0b26 0x5c00d801f820e 0x5e0078015000a 0x15ec00f89a50c1d)) (q (w 0x3c00b80110836 0x160118015000a 0x852008c12f0351 0x12200ac1e1043e) (w 0x1b4c0f786c1000e 0x7fc12c81d30c9a 0x5e096800e800f 0x205433481e9126d))) (q (q (w 0x106c34684bd0cbe 0x6e20884fd002a 0x25404b81c50de5 0x14541cd848b0032) (w 0x104427e80150832 0x7c0d18744803f 0x3c00b801b8036 0x3c00280070b96)) (q (w 0x6742d08028800f 0x173c05685d102da 0x10fc23d88c30242 0x211c43c841109fa) (w 0x4b425e80510bae 0x13742eb4017801e 0x6f4229825b003f 0x94400b8157089a))))))) (q (q (q (q (q (w 0x1400383db0b56 0x8640298566802f 0x89c3a28019002a 0x13f420c85150c26) (w 0x6200ac12d0822 0x172a00cc4190a2a 0x86404a802181da 0x10fc00c80590a56)) (q (w 0x3c20884fd025a 0x10fc0038017002a 0x88410a4017801e 0x77c00e402783c2) (w 0x4a40e3816302b6 0x15ec31784270886 0x13f409680270836 0x4a408c401d8822))) (q (q (w 0x58c0ad842709ee 0x12f400c8095012e 0x9c20d857b0736 0xa620884fd025a) (w 0x127c00181dd01dd 0x174c19784270bde 0x1cac07482b30ade 0x15ec20c860701b6)) (q (w 0x3c208859b0836 0x12140c6893a8007 0x7a409486f30aea 0xc30c8025084e) (w 0xa4028805900be 0x15ec013801d094e 0x10442cd84fd0836 0x5c001c00f025a)))) (q (q (q (w 0x160118007000a 0x106c34687750cbd 0x79c0ab819f000f 0x5e007800504ba) (w 0x97200ec86f001d 0x5c00e848502ae 0x76007812d000a 0x172a009c2cb0025)) (q (w 0x1a340d5402580ba 0x1bc49940278836 0xd14305818502d6 0x16ac42984a71186) (w 0x13f420d868d07b6 0x14c02c80510822 0x190c21f80150032 0x9b40084029801e))) (q (q (w 0xa426484710446 0x1134228845305c6 0x1a34096864302ae 0x3c21f80150836) (w 0xa600b85ca8023 0x70c37880950081 0x14c0088029038a 0x140f8801900b2)) (q (w 0x13f40968017087e 0x190a008c00f0822 0x1c4436081570382 0x140078011034a) (w 0x79c1514011803a 0xc00e4017833e 0x6c2e540038022 0x190c0ab81ff0023))))) (q (q (q (q (w 0x5c008401b825a 0x4b4001801b0382 0xe011800f000a 0x211c24782c30b31) (w 0x81c0fa80090546 0x190c2458157089a 0x3c0cf80030e16 0x8c43258218800b)) (q (w 0x140e082a3043a 0x3c096841109fa 0x265c3254005833e 0x7a004c6d30242) (w 0x96c0f2844d08a6 0x16ac00282510012 0xc058843d07b6 0x179c0be85e8800b))) (q (q (w 0x1a004c21d0462 0x67c08f88d302ae 0xf6c2cf80930012 0xc0588005087a) (w 0x5f42f34007801e 0x8cc2f4821d0466 0x48432181c10546 0x167c11f815702e6)) (q (w 0x794227400987b6 0x10f400380930012 0x3c00180b1000a 0x2c0108014800b) (w 0x10f404a843f0032 0x1400180b1001e 0xcac0288026800b 0x70415a86770f9e)))) (q (q (q (w 0xecc18482f706ee 0x79426984cf0d82 0x1194000866f02ae 0x1742000c00f0e22) (w 0x18f42dc82bb001a 0x106c2bd85d50b86 0x25400584f90aba 0x145407c812d00a6)) (q (w 0x421e80930832 0x1400180b103aa 0x140008025001e 0x7542e68003001e) (w 0x600180b1001e 0x174c4bc80130885 0x3c20d857b025a 0x3e4029843d03aa))) (w 0x405884190a2a 0x11800f0006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h8 h43 h55 h59 h61 h72 h79 h95 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u107 := (R (R (R Z3907 u8 8) u43 43) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u51 := (R (R (R Z3912 u8 8) u72 72) u115 115)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1322 82),(R u63 Z2385 63),Z4056⟩,⟨(R u65 Z452 65),Z1535,Z2875,(R u65 Z452 65)⟩,⟨(R u15 Z778 15),(R u34 Z1916 34),Z3337,(R u15 Z778 15)⟩,⟨(R Z1074 u81 81),(R u123 (R u107 Z2204 107) 123),Z3805,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u60 (R u27 Z1398 27) 60),(R (R Z2484 u111 111) u128 128),Z4128⟩,⟨Z594,(R Z1653 u95 95),(R (R (R u57 Z2935 57) u59 59) u61 61),Z594⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1988,Z3517,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,Z2262,Z3859,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R u65 Z231 65)⟩,⟨(R u15 Z632 15),(R u107 Z1781 107),(R Z3198 u61 61),(R u15 Z632 15)⟩,⟨(R u18 Z983 18),Z2043,Z3598,(R u18 Z983 18)⟩,⟨Z1182,Z2329,Z3886,Z1182⟩⟩,⟨⟨(R Z323 u8 8),Z1507,(R Z2778 u50 50),(R Z323 u8 8)⟩,⟨Z700,Z1850,(R u63 Z3267 63),Z700⟩,⟨Z1038,(R u34 Z2119 34),Z3703,Z1038⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2359,Z3930,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1329 82),(R u63 (R u15 Z2398 15) 63),Z4067⟩,⟨Z486,Z1540,(R Z2883 u55 55),Z486⟩,⟨(R u15 Z784 15),(R u98 Z1936 98),Z3412,(R u15 Z784 15)⟩,⟨(R u18 Z1083 18),(R u123 (R u107 Z2212 107) 123),Z3810,(R u18 Z1083 18)⟩⟩,⟨⟨Z175,(R u60 (R u27 Z1403 27) 60),(R (R (R u51 Z2615 51) u55 55) u59 59),Z4137⟩,⟨Z614,(R (R Z1657 u95 95) u128 128),(R u60 (R u57 Z2968 57) 60),Z614⟩,⟨(R u51 (R u27 Z926 27) 51),(R (R Z2008 u111 111) u119 119),Z3540,(R u51 (R u27 Z926 27) 51)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2299 u61 61),Z3868,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1479,Z2736,(R u65 Z238 65)⟩,⟨Z650,(R u34 Z1801 34),Z3221,Z650⟩,⟨(R u82 Z1000 82),(R Z2059 u72 72),Z3615,(R u82 Z1000 82)⟩,⟨Z1200,Z2335,(R (R Z3902 u8 8) u72 72),Z1200⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1513,Z2783,(R (R Z348 u72 72) u79 79)⟩,⟨Z718,Z1880,(R u63 Z3272 63),Z718⟩,⟨(R Z1046 u17 17),(R u34 Z2135 34),Z3738,(R Z1046 u17 17)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2364,Z3939,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u27 Z1349 27),Z2458,Z4075⟩,⟨Z512,Z1551,(R (R Z2906 u119 119) u128 128),Z512⟩,⟨Z819,(R u98 Z1944 98),Z3462,Z819⟩,⟨(R u82 Z1103 82),(R u60 Z2235 60),Z3823,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1432,Z2647,Z4164⟩,⟨Z618,(R u98 Z1736 98),(R (R (R Z3015 u114 114) u121 121) u124 124),Z618⟩,⟨(R u51 (R u27 Z937 27) 51),Z2013,Z3572,(R u51 (R u27 Z937 27) 51)⟩,⟨Z1156,Z2309,Z3876,Z1156⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),(R (R (R Z2752 u113 113) u119 119) u125 125),Z300⟩,⟨Z654,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),Z654⟩,⟨(R u82 Z1010 82),(R u57 Z2070 57),Z3632,(R u82 Z1010 82)⟩,⟨Z1215,Z2342,(R (R Z3909 u8 8) u72 72),Z1215⟩⟩,⟨⟨(R u1 Z423 1),Z1525,Z2794,(R u1 Z423 1)⟩,⟨Z723,Z1893,Z3318,Z723⟩,⟨Z1053,(R u98 Z2152 98),Z3758,Z1053⟩,⟨Z1288,Z2369,Z3951,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2474,Z4109⟩,⟨(R u107 Z542 107),(R Z1629 u31 31),(R Z2911 u128 128),(R u107 Z542 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1971,Z3488,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),(R u107 Z2253 107),Z3835,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1452,Z2692,(R u1 Z212 1)⟩,⟨(R u15 Z622 15),(R u51 Z1765 51),(R u60 (R Z3096 u59 59) 60),(R u15 Z622 15)⟩,⟨Z970,Z2028,Z3579,Z970⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2324 u111 111),Z3882,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),Z2757,(R u15 Z317 15)⟩,⟨(R Z666 u79 79),(R u98 Z1838 98),(R u63 Z3235 63),(R Z666 u79 79)⟩,⟨Z1025,(R u107 Z2091 107),Z3641,Z1025⟩,⟨(R Z1231 u72 72),Z2354,Z3918,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z443 65),Z1529,(R Z2805 u114 114),(R u65 Z443 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1901 u97 97),Z3327,(R (R u15 Z748 15) u31 31)⟩,⟨Z1065,(R u98 Z2161 98),Z3787,Z1065⟩,⟨(R u18 Z1306 18),Z2375,Z3960,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R u63 Z2390 63),Z4060⟩,⟨Z455,Z1536,Z2878,Z455⟩,⟨(R u15 Z780 15),(R u34 Z1917 34),Z3339,(R u15 Z780 15)⟩,⟨(R u18 Z1077 18),(R u107 Z2205 107),Z3806,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1399 27),(R (R Z2485 u111 111) u128 128),Z4129⟩,⟨Z599,(R (R Z1654 u95 95) u128 128),(R (R (R u57 Z2938 57) u59 59) u61 61),Z599⟩,⟨Z917,Z1997,Z3521,Z917⟩,⟨Z1132,Z2267,Z3860,Z1132⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R u65 Z232 65)⟩,⟨(R u15 Z633 15),(R u107 Z1790 107),(R Z3199 u61 61),(R u15 Z633 15)⟩,⟨(R u82 Z997 82),Z2045,Z3602,(R u82 Z997 82)⟩,⟨Z1184,Z2331,(R (R Z3895 u8 8) u72 72),Z1184⟩⟩,⟨⟨Z342,Z1509,(R Z2779 u50 50),Z342⟩,⟨Z701,Z1852,(R u63 (R u60 Z3269 60) 63),Z701⟩,⟨Z1039,(R u34 Z2122 34),Z3706,Z1039⟩,⟨(R u57 Z1245 57),Z2361,Z3931,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1331 82),(R u63 (R u15 Z2402 15) 63),Z4069⟩,⟨Z497,Z1541,(R Z2884 u55 55),Z497⟩,⟨(R u15 Z787 15),(R u98 Z1937 98),Z3445,(R u15 Z787 15)⟩,⟨(R u18 Z1087 18),(R u123 (R u107 Z2216 107) 123),Z3813,(R u18 Z1087 18)⟩⟩,⟨⟨Z176,(R u60 (R u27 Z1404 27) 60),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4140⟩,⟨Z615,(R u34 Z1719 34),(R u60 Z2978 60),Z615⟩,⟨(R u27 Z934 27),(R (R Z2009 u111 111) u119 119),Z3542,(R u27 Z934 27)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2300 u61 61),Z3873,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R (R (R Z2747 u113 113) u119 119) u125 125),(R u65 Z239 65)⟩,⟨Z651,(R u34 Z1802 34),Z3223,Z651⟩,⟨(R u82 Z1007 82),(R Z2060 u72 72),Z3616,(R u82 Z1007 82)⟩,⟨Z1210,Z2337,(R (R Z3903 u8 8) u72 72),Z1210⟩⟩,⟨⟨Z406,Z1514,Z2787,Z406⟩,⟨Z719,Z1881,(R u63 Z3273 63),Z719⟩,⟨(R Z1048 u17 17),(R u98 Z2145 98),Z3739,(R Z1048 u17 17)⟩,⟨Z1267,Z2365,Z3945,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u27 Z1355 27),Z2459,Z4078⟩,⟨(R u27 (R u15 Z518 15) 27),Z1552,(R (R Z2907 u119 119) u128 128),(R u27 (R u15 Z518 15) 27)⟩,⟨Z822,(R u98 Z1948 98),Z3463,Z822⟩,⟨(R u82 Z1107 82),(R u60 Z2240 60),Z3826,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1437,(R u60 (R u51 Z2652 51) 60),(R u1 Z206 1)⟩,⟨(R u15 Z619 15),(R u98 Z1739 98),(R u60 (R Z3092 u59 59) 60),(R u15 Z619 15)⟩,⟨Z949,Z2016,Z3574,Z949⟩,⟨Z1158,Z2311,Z3879,Z1158⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1496 u95 95) u125 125),Z2753,(R u15 Z314 15)⟩,⟨Z663,(R u98 Z1829 98),(R (R Z3227 u125 125) u128 128),Z663⟩,⟨(R u82 Z1011 82),(R u57 Z2074 57),Z3633,(R u82 Z1011 82)⟩,⟨Z1217,Z2343,(R (R Z3913 u8 8) u72 72),Z1217⟩⟩,⟨⟨(R u65 Z434 65),Z1526,(R Z2800 u114 114),(R u65 Z434 65)⟩,⟨(R u15 Z735 15),Z1894,Z3321,(R u15 Z735 15)⟩,⟨Z1058,(R u98 Z2154 98),Z3759,Z1058⟩,⟨(R u18 Z1293 18),Z2370,Z3952,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2476,Z4110⟩,⟨(R u107 Z547 107),(R Z1630 u31 31),(R u57 Z2932 57),(R u107 Z547 107)⟩,⟨(R u82 Z906 82),(R Z1982 u55 55),Z3493,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R u107 Z2254 107),Z3837,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1453,(R (R (R Z2695 u114 114) u115 115) u124 124),(R u65 Z221 65)⟩,⟨Z628,(R (R Z1768 u33 33) u43 43),Z3177,Z628⟩,⟨(R u18 Z971 18),Z2039,Z3591,(R u18 Z971 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3883,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z318 15),Z1500,Z2761,(R u15 Z318 15)⟩,⟨(R Z670 u79 79),(R u98 Z1839 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z670 u79 79)⟩,⟨Z1027,(R u107 Z2094 107),Z3644,Z1027⟩,⟨(R Z1234 u72 72),Z2356,Z3924,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z446 65),Z1530,Z2859,(R u65 Z446 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1903 u97 97),Z3328,(R (R u15 Z749 15) u31 31)⟩,⟨Z1069,(R u98 Z2163 98),Z3789,Z1069⟩,⟨Z1311,Z2376,Z4050,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R u63 (R u15 Z2392 15) 63),Z4061⟩,⟨Z459,Z1538,(R Z2880 u55 55),Z459⟩,⟨(R u15 Z781 15),(R u34 Z1922 34),Z3341,(R u15 Z781 15)⟩,⟨(R u18 Z1081 18),(R u123 (R u107 Z2206 107) 123),Z3808,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1400 27),(R (R Z2486 u111 111) u128 128),Z4132⟩,⟨Z612,(R (R Z1655 u95 95) u128 128),Z2965,Z612⟩,⟨(R u27 Z922 27),(R (R Z2005 u111 111) u119 119),Z3524,(R u27 Z922 27)⟩,⟨Z1135,Z2276,Z3861,Z1135⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R u65 Z233 65)⟩,⟨(R u15 Z634 15),(R (R Z1795 u97 97) u115 115),(R Z3200 u61 61),(R u15 Z634 15)⟩,⟨(R u82 Z998 82),Z2051,Z3613,(R u82 Z998 82)⟩,⟨Z1187,Z2332,(R (R Z3896 u8 8) u72 72),Z1187⟩⟩,⟨⟨Z345,Z1510,Z2781,Z345⟩,⟨Z703,Z1866,(R u63 (R u60 Z3270 60) 63),Z703⟩,⟨Z1043,(R u34 Z2125 34),Z3733,Z1043⟩,⟨(R u27 Z1247 27),Z2362,Z3935,(R u27 Z1247 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),Z2435,Z4070⟩,⟨Z498,Z1542,Z2898,Z498⟩,⟨Z815,(R u98 Z1942 98),Z3451,Z815⟩,⟨(R u18 Z1089 18),(R (R u107 Z2218 107) u111 111),Z3816,(R u18 Z1089 18)⟩⟩,⟨⟨Z187,(R u60 Z1407 60),(R (R (R u51 Z2619 51) u55 55) u59 59),Z4158⟩,⟨Z616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3010,Z616⟩,⟨(R u51 (R u27 Z935 27) 51),(R (R Z2010 u111 111) u119 119),Z3543,(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2302 u61 61),Z3874,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z281,Z1490,(R (R (R Z2748 u113 113) u119 119) u125 125),Z281⟩,⟨Z652,(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),Z652⟩,⟨(R u82 Z1008 82),(R Z2063 u72 72),Z3619,(R u82 Z1008 82)⟩,⟨Z1212,Z2339,(R (R Z3906 u8 8) u72 72),Z1212⟩⟩,⟨⟨(R u1 Z420 1),Z1515,Z2788,(R u1 Z420 1)⟩,⟨Z720,Z1886,(R u63 Z3274 63),Z720⟩,⟨Z1051,(R u98 Z2148 98),Z3745,Z1051⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z2367,Z3946,(R (R (R Z1283 u81 81) u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2460,Z4104⟩,⟨(R u27 (R u15 Z524 15) 27),Z1606,(R (R Z2909 u119 119) u128 128),(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R Z824 u72 72) u79 79),Z1958,Z3465,(R (R Z824 u72 72) u79 79)⟩,⟨(R u82 Z1109 82),(R u60 Z2242 60),Z3829,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1444 u91 91) u124 124),(R u60 (R u51 Z2655 51) 60),(R u1 Z207 1)⟩,⟨(R u15 Z620 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 (R Z3093 u59 59) 60),(R u15 Z620 15)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2019,Z3575,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1161,Z2320,Z3880,Z1161⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1497 u95 95) u125 125),Z2755,(R u15 Z315 15)⟩,⟨Z664,(R u98 Z1836 98),(R Z3228 u125 125),Z664⟩,⟨Z1021,(R u57 Z2083 57),Z3635,Z1021⟩,⟨Z1223,Z2344,(R (R Z3914 u8 8) u72 72),Z1223⟩⟩,⟨⟨(R u65 Z437 65),Z1527,(R Z2802 u114 114),(R u65 Z437 65)⟩,⟨(R (R u15 Z745 15) u31 31),Z1898,Z3323,(R (R u15 Z745 15) u31 31)⟩,⟨Z1063,(R u98 Z2157 98),Z3762,Z1063⟩,⟨(R u18 Z1299 18),Z2371,Z3956,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z2479,Z4113⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1631 u31 31),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z559 u79 79) u91 91)⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z3495,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u107 Z2256 107),Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1464,(R (R (R Z2697 u114 114) u115 115) u124 124),(R u65 Z225 65)⟩,⟨(R u15 Z630 15),(R u107 Z1777 107),Z3194,(R u15 Z630 15)⟩,⟨(R u18 Z972 18),Z2040,Z3595,(R u18 Z972 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3884,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1501,Z2762,Z319⟩,⟨Z692,(R u98 Z1840 98),(R u63 (R u60 Z3265 60) 63),Z692⟩,⟨Z1032,(R u107 Z2103 107),Z3651,Z1032⟩,⟨Z1235,Z2357,Z3925,Z1235⟩⟩,⟨⟨(R u65 Z449 65),Z1532,Z2871,(R u65 Z449 65)⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1906 34),Z3333,(R (R u15 Z750 15) u31 31)⟩,⟨(R Z1070 u81 81),(R u107 Z2198 107),Z3801,(R Z1070 u81 81)⟩,⟨(R u82 Z1316 82),Z2377,Z4053,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),(R u63 Z2396 63),Z4064⟩,⟨(R Z483 u2 2),Z1539,(R Z2881 u55 55),(R Z483 u2 2)⟩,⟨(R u15 Z783 15),(R u98 Z1932 98),Z3385,(R u15 Z783 15)⟩,⟨(R u18 Z1082 18),(R u123 (R u107 Z2210 107) 123),Z3809,(R u18 Z1082 18)⟩⟩,⟨⟨Z139,(R u60 (R u27 Z1401 27) 60),(R u57 (R u51 Z2499 51) 57),Z4136⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),(R u60 (R u57 Z2966 57) 60),Z613⟩,⟨(R u51 Z924 51),(R Z2006 u111 111),Z3538,(R u51 Z924 51)⟩,⟨Z1141,(R Z2297 u61 61),Z3866,Z1141⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R (R Z2726 u55 55) u61 61),(R u65 Z237 65)⟩,⟨Z643,Z1799,Z3220,Z643⟩,⟨(R u82 Z999 82),Z2054,Z3614,(R u82 Z999 82)⟩,⟨Z1191,Z2333,(R (R Z3900 u8 8) u72 72),Z1191⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1512,Z2782,(R (R Z347 u72 72) u79 79)⟩,⟨Z716,Z1872,(R u63 (R u60 Z3271 60) 63),Z716⟩,⟨(R Z1044 u17 17),(R u34 Z2131 34),Z3735,(R Z1044 u17 17)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2363,Z3936,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1334 82),Z2453,Z4074⟩,⟨(R Z510 u66 66),Z1545,Z2901,(R Z510 u66 66)⟩,⟨Z816,(R u98 Z1943 98),Z3460,Z816⟩,⟨(R u18 Z1094 18),Z2223,Z3817,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R u60 Z1412 60),(R (R (R u51 Z2620 51) u55 55) u59 59),Z4161⟩,⟨Z617,(R u98 Z1735 98),(R (R (R Z3013 u114 114) u121 121) u124 124),Z617⟩,⟨(R u51 Z936 51),Z2011,Z3566,(R u51 Z936 51)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2307,Z3875,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z293,(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),Z293⟩,⟨Z653,(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),Z653⟩,⟨(R u82 Z1009 82),Z2064,Z3620,(R u82 Z1009 82)⟩,⟨Z1213,Z2341,(R (R Z3908 u8 8) u72 72),Z1213⟩⟩,⟨⟨(R u1 Z421 1),Z1516,Z2793,(R u1 Z421 1)⟩,⟨Z721,Z1892,Z3317,Z721⟩,⟨Z1052,(R u98 Z2151 98),Z3756,Z1052⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2368,Z3949,(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2472,Z4105⟩,⟨(R u27 (R u15 Z529 15) 27),Z1618,(R (R Z2910 u119 119) u128 128),(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z825 u72 72) u79 79),Z1962,Z3467,(R (R Z825 u72 72) u79 79)⟩,⟨(R u82 Z1113 82),(R u107 Z2250 107),Z3830,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1447,(R u60 (R u51 Z2656 51) 60),(R u1 Z211 1)⟩,⟨(R u15 Z621 15),Z1746,(R u60 (R Z3094 u59 59) 60),(R u15 Z621 15)⟩,⟨(R (R (R Z969 u81 81) u91 91) u115 115),Z2025,Z3578,(R (R (R Z969 u81 81) u91 91) u115 115)⟩,⟨(R Z1176 u95 95),(R (R Z2323 u111 111) u125 125),Z3881,(R Z1176 u95 95)⟩⟩,⟨⟨Z316,(R Z1498 u125 125),Z2756,Z316⟩,⟨(R Z665 u79 79),(R u98 Z1837 98),(R Z3229 u128 128),(R Z665 u79 79)⟩,⟨Z1023,(R (R Z2086 u33 33) u43 43),Z3639,Z1023⟩,⟨Z1226,Z2345,(R (R Z3917 u8 8) u72 72),Z1226⟩⟩,⟨⟨(R u65 Z440 65),Z1528,(R Z2804 u114 114),(R u65 Z440 65)⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1900 u97 97),Z3325,(R (R u15 Z747 15) u31 31)⟩,⟨Z1064,(R u98 Z2160 98),Z3763,Z1064⟩,⟨(R u18 Z1303 18),Z2374,Z3957,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u27 Z1395 27),(R (R Z2482 u111 111) u128 128),Z4124⟩,⟨Z593,Z1649,(R (R (R u57 Z2934 57) u59 59) u61 61),Z593⟩,⟨(R u82 Z910 82),Z1985,Z3496,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u107 Z2258 107),Z3858,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1469 u31 31) u61 61),Z2700,(R u65 Z226 65)⟩,⟨(R u15 Z631 15),Z1779,Z3196,(R u15 Z631 15)⟩,⟨(R u18 Z981 18),Z2042,Z3596,(R u18 Z981 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3885,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1502,(R Z2776 u50 50),(R u15 Z320 15)⟩,⟨Z695,(R u98 Z1841 98),(R u63 Z3266 63),Z695⟩,⟨Z1037,(R (R Z2115 u97 97) u121 121),Z3686,Z1037⟩,⟨(R u27 Z1236 27),Z2358,Z3928,(R u27 Z1236 27)⟩⟩,⟨⟨(R u65 Z450 65),Z1533,Z2872,(R u65 Z450 65)⟩,⟨Z777,(R u34 Z1911 34),Z3335,Z777⟩,⟨(R Z1072 u81 81),(R u123 (R u107 Z2199 107) 123),Z3803,(R Z1072 u81 81)⟩,⟨(R u82 Z1319 82),Z2380,Z4055,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
