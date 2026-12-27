import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404526 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3506535) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524425) (lf 7315497035) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 136349106503696) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 5973385299) (lf 112434676557187076642734132)) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (lf 1107986675685179542) (lf 8265118743802991411352) (lf 139104664527069)) (node (node (lf 10805780625) (lf 133054732320846) (lf 10805780625) (lf 10805780625)) (lf 11806492702015303843872) (lf 8929278099347788546210) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 114912858267791) (lf 132507057627309)) (node (node (lf 114908697059465) (lf 133051108442136) (lf 114908697059465) (lf 114908697059465)) (lf 11289920812058490978322) (lf 48934106488855) (lf 16712130743)) (node (node (lf 10537361547) (lf 123157516910646) (lf 10537361547) (lf 10537361547)) (lf 136901614297269) (lf 15101305045) (lf 8658067569)) (node (node (lf 1859747) (lf 133055940280416) (lf 1859747) (lf 1859747)) (lf 1876169) (lf 128108608413863) (lf 3473729))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 62128917192781) (lf 132506990739664)) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 1777753) (lf 13872528070709319761976)) (node (node (lf 121506572230805) (lf 15436562534) (lf 121506572230805) (lf 121506572230805)) (lf 1126003273486385306) (lf 9298167940976408625308) (lf 3293443)) (node (node (lf 56628540153895) (lf 138553901154406) (lf 56628540153895) (lf 56628540153895)) (lf 118211393151111) (lf 108807751456828358694338600) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 132506252353741) (lf 138005018599603)) (node (node (lf 100615582834835) (lf 1876131) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 136903762043093) (lf 16980598971)) (node (node (lf 10738647182) (lf 15704342595) (lf 10738647182) (lf 10738647182)) (lf 139100905971869) (lf 123709890961569) (lf 3375385)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 58830516477995) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (lf 58827026554891) (lf 7315628109) (lf 68727060930637)) (node (node (lf 11745222795) (lf 95667712540696) (lf 11745222795) (lf 11745222795)) (lf 132503030849681) (lf 7852466261) (lf 139104664576213)) (node (node (lf 84628054252200188107194376) (lf 11677769774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136309) (lf 2048220) (lf 1139548161054703836)) (node (node (lf 123705863938201) (lf 15369683030) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 893029) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (lf 8633913991695749628042) (lf 114363102445710) (lf 9298240007367613317292)) (node (node (lf 6493974569610265067656) (lf 95667980976156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 52232641372183) (lf 16577781975)) (node (node (lf 10537361555) (lf 128655075131446) (lf 10537361555) (lf 10537361555)) (lf 136901614280857) (lf 16980353237) (lf 8658034785)) (node (node (lf 1417379) (lf 15436914790) (lf 1417379) (lf 1417379)) (lf 1026937276964864194) (lf 9076843046387410583718) (lf 3178821))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 12215148598) (lf 46731190542357) (lf 46731190542357)) (lf 16443154611) (lf 66526963769431) (lf 136905641238713)) (node (node (lf 8117288054694580748428) (lf 16644522104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107765) (lf 1843297) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 133057014022256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8486430125394151096454) (lf 132506789404841) (lf 3457359))) (node (node (node (lf 918828892453732493) (lf 95667175669776) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 123709085524113) (lf 1126034063570518194)) (node (node (lf 14429659287) (lf 15704809578) (lf 14429659287) (lf 14429659287)) (lf 11437260579116744491030) (lf 123709622509721) (lf 2056427)) (node (node (lf 2214830105) (lf 16241279043) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 123709823844512) (lf 3227941)) (node (lf 7046766631) (lf 14027399305) (lf 138004616012003) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 15906611405) (lf 110016824881924623227781164)) (node (node (lf 13892706439) (lf 113259898847256) (lf 13892706439) (lf 13892706439)) (lf 1080961229026328720) (lf 14564368533) (lf 136905641074869)) (node (node (lf 101715631349897) (lf 131953073193006) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 2048154) (lf 1139544861982818492)) (node (node (lf 1335331) (lf 133055269191766) (lf 1335331) (lf 1335331)) (lf 1630403) (lf 1941733) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (lf 3020251149) (lf 62127843434573) (lf 13577380161132188991568)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (lf 1116994424628740248) (lf 16980353181) (lf 1056865)) (node (node (lf 1876137) (lf 16242221170) (lf 1876137) (lf 1876137)) (lf 56630151012359) (lf 66528037642343) (lf 3293509))) (node (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (lf 11142112670088899641358) (lf 132505178595533) (lf 1666395641519816786)) (node (node (lf 1237015) (lf 1335363) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 66526963769429) (lf 1121531563521933496)) (node (node (lf 10805797015) (lf 14362001475) (lf 10805797015) (lf 10805797015)) (lf 68723570810909) (lf 53332555735073) (lf 3293449)) (node (node (lf 127005875314855) (lf 138554706460786) (lf 127005875314855) (lf 127005875314855)) (lf 7047028807) (lf 136905372803241) (lf 3293523))) (node (node (node (lf 43433863553039) (lf 113259361976336) (lf 43433863553039) (lf 43433863553039)) (lf 3288719377) (lf 8855378520966094717072) (lf 66528306159701)) (node (node (lf 12282159251) (lf 16241680498) (lf 12282159251) (lf 12282159251)) (lf 101717107859607) (lf 136904298930389) (lf 68727329366077)) (node (node (lf 6509830173) (lf 16913031292) (lf 6509830173) (lf 6509830173)) (lf 4228309039) (lf 1859683) (lf 3162407)) (node (lf 7046766601) (lf 8560262142083443769480) (lf 137454793089250) (lf 3162467)))) (node (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 12322848423588720623686) (lf 139104127639757)) (node (node (lf 1187857) (lf 15369175064) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 52232775721043) (lf 9298276040562678857908)) (node (node (lf 7969822190145161576596) (lf 12483739702) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639529) (lf 68725987057741) (lf 210015311609918)) (node (node (lf 811043) (lf 15369764960) (lf 811043) (lf 811043)) (lf 1679555) (lf 1612345848116297766) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 44535523123217) (lf 132507057856721)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 118761685827734) (lf 66527500640313)) (node (node (lf 1532059) (lf 14362820694) (lf 1532059) (lf 1532059)) (lf 138001260044443) (lf 123709890863261) (lf 3219847)) (node (node (lf 1026919682631073954) (lf 128658296356966) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 127007486189767) (lf 66527500754985) (lf 3260743))) (node (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (lf 97318524477583) (lf 114912858284177) (lf 135806129692899)) (node (node (lf 47832446984199) (lf 14362001443) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 53332287234073) (lf 1121530463204868280)) (node (node (lf 87971266216078) (lf 1597541) (lf 87971266216078) (lf 87971266216078)) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3375377)) (node (lf 127005875298439) (lf 5973286921) (lf 9150666052578913616040) (lf 3424599))) (node (node (node (lf 96216999387275) (lf 126453501706256) (lf 96216999387275) (lf 96216999387275)) (lf 7583703085) (lf 63227757748243) (lf 68727597867093)) (node (node (lf 14429642887) (lf 16912769148) (lf 14429642887) (lf 14429642887)) (lf 135801968320663) (lf 123709622395033) (lf 14020102025498824900668)) (node (node (lf 6509830161) (lf 15369617486) (lf 6509830161) (lf 6509830161)) (lf 4094042145) (lf 106994141370980030466244642) (lf 3309867)) (node (lf 15637749927) (lf 12175328511995280900106) (lf 1126029664987136170) (lf 3359079))))) (node (node (node (node (node (lf 1138823) (lf 3539303) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 5167996941) (lf 68726792478797)) (node (node (lf 11745239183) (lf 138548129792016) (lf 11745239183) (lf 11745239183)) (lf 132503030849709) (lf 7852433491) (lf 139104933028083)) (node (node (lf 48932092846089) (lf 113261375242286) (lf 48932092846089) (lf 48932092846089)) (lf 1107986125593821334) (lf 9150562459341049888920) (lf 139104664527037)) (node (node (lf 15100813465) (lf 136353267253326) (lf 15100813465) (lf 15100813465)) (lf 11806492702015035408416) (lf 1876069) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (lf 8633913991695816810658) (lf 13960339654) (lf 9298240007368016167116)) (node (node (lf 97317584773263) (lf 136349643374616) (lf 97317584773263) (lf 97317584773263)) (lf 102816619602099) (lf 52232641470535) (lf 16577880295)) (node (node (lf 12550643867) (lf 12214640694) (lf 12550643867) (lf 12550643867)) (lf 101717107875993) (lf 15101305037) (lf 8658067553)) (node (node (lf 368681) (lf 136354475212896) (lf 368681) (lf 368681)) (lf 1745101) (lf 135805189808295) (lf 3506497))) (node (node (node (lf 756688309946753158) (lf 3506553) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686285) (lf 53331750395921) (lf 132506990739632)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 53332287348821) (lf 136905775554793)) (node (node (lf 121506840682637) (lf 15704997994) (lf 121506840682637) (lf 121506840682637)) (lf 1126002723126591642) (lf 6510338135) (lf 3326211)) (node (node (lf 56628540203047) (lf 133056611369066) (lf 56628540203047) (lf 56628540203047)) (lf 127007486173319) (lf 108807751488355205353373736) (lf 3342667))) (node (node (node (lf 918820095555379338) (lf 83572547584016) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768688270) (lf 123709085556881) (lf 1126035163149394146)) (node (node (lf 118207768879251) (lf 15435874339) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835947558) (lf 119311441764505) (lf 16846315755)) (node (node (lf 10335993998) (lf 15705071722) (lf 10335993998) (lf 10335993998)) (lf 139100905906333) (lf 123709890896033) (lf 3522841)) (node (lf 8486322024707295297670) (lf 13490512009) (lf 1630362445917470794) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (lf 10994466657705893576714) (lf 14832771277) (lf 68727060930605)) (node (node (lf 13892706443) (lf 100065759117336) (lf 13892706443) (lf 13892706443)) (lf 132503030833297) (lf 7852499029) (lf 139104664576181)) (node (node (lf 119307280507029) (lf 15369355310) (lf 119307280507029) (lf 119307280507029)) (lf 3825655849) (lf 1802394) (lf 1139548161054703804)) (node (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 614467) (lf 958565) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 13893157006) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 12617996333166656897094) (lf 16577781943)) (node (node (lf 102814874558603) (lf 131953610063926) (lf 102814874558603) (lf 102814874558603)) (lf 136901614182553) (lf 14832803997) (lf 1056889)) (node (node (lf 1482915) (lf 15705350250) (lf 1482915) (lf 1482915)) (lf 1630279) (lf 1108013067185733798) (lf 3195205))) (node (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 62127843385361) (lf 1990771)) (node (node (lf 99516071190675) (lf 1523747) (lf 99516071190675) (lf 99516071190675)) (lf 12685090997) (lf 53332287348761) (lf 136905641107641)) (node (node (lf 8117414157133615939724) (lf 16912957564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094009373) (lf 53332690051161) (lf 3482023)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 8486466154191170060422) (lf 136904835915977) (lf 3490127))) (node (node (node (lf 1171471) (lf 100065222246416) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 132505178546321) (lf 1126035163082145970)) (node (node (lf 100615582834823) (lf 16107044899) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957927) (lf 136903762043081) (lf 16846250171)) (node (node (lf 53328528777241) (lf 16241942642) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022027194524) (lf 123709823778976) (lf 3260709)) (node (lf 3825606697) (lf 15638143177) (lf 130307900334251) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1695823) (lf 139104396091627)) (node (node (lf 113811198697607) (lf 117657945423896) (lf 113811198697607) (lf 113811198697607)) (lf 1080961229026295952) (lf 16443482325) (lf 9298276040563618513076)) (node (node (lf 119309428072601) (lf 133052584837166) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 1810525) (lf 1056863)) (node (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (lf 1859779) (lf 2007269) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 44535523155985) (lf 13577380161132188991536)) (node (node (lf 3422740499) (lf 117658213859356) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 119311441649815) (lf 66528306077785)) (node (node (lf 1269907) (lf 1523779) (lf 1269907) (lf 1269907)) (lf 1116994424628641944) (lf 139103322218709) (lf 3162371)) (node (node (lf 1482925) (lf 16643981413) (lf 1482925) (lf 1482925)) (lf 56630687883271) (lf 62129454243913) (lf 3342661))) (node (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (lf 11142112669538808283150) (lf 114912858316945) (lf 1666395641519816754)) (node (node (lf 30238247673863) (lf 1597603) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 53332287332377) (lf 1121531563521802424)) (node (node (lf 10805797007) (lf 14362894422) (lf 10805797007) (lf 10805797007)) (lf 68723570745373) (lf 53332287299617) (lf 3326217)) (node (node (lf 100617059360903) (lf 138555109113976) (lf 100617059360903) (lf 100617059360903)) (lf 5973352521) (lf 136904835670185) (lf 3342675))) (node (node (node (lf 9961448974183116652550) (lf 117657408552976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7583703087) (lf 8855446076609772716176) (lf 66528306159669)) (node (node (lf 14429642899) (lf 16643981347) (lf 14429642899) (lf 14429642899)) (lf 135802102669479) (lf 123709622493337) (lf 68727329235005)) (node (node (lf 2214797329) (lf 117661569302606) (lf 2214797329) (lf 2214797329)) (lf 4228358201) (lf 63229100089443) (lf 3227943)) (node (lf 11879653543) (lf 58829174317131) (lf 1126029664987136170) (lf 3228003)))) (node (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 12322848423588720623630) (lf 139104127639725)) (node (node (lf 82209907429028706310520840) (lf 126454038577176) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 63225475784723) (lf 48934106587207) (lf 16712130803)) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 53332555702301) (lf 2056439)) (node (node (lf 1368227) (lf 126458870415456) (lf 1368227) (lf 1368227)) (lf 1745091) (lf 1612345848116068390) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 62128917192783) (lf 132507057856689)) (node (node (lf 10403094675) (lf 128653330300956) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 135254427492502) (lf 13872528070710125199448)) (node (node (lf 12550627475) (lf 15033909344) (lf 12550627475) (lf 12550627475)) (lf 846779546229620890) (lf 139103322218653) (lf 3227907)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 66528037642313) (lf 3342663))) (node (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 132506252353743) (lf 138005152948451)) (node (node (lf 10256632912558071889926) (lf 14362632278) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 34638441930803) (lf 66526963769369) (lf 16980599027)) (node (node (lf 87971266216078) (lf 1876163) (lf 87971266216078) (lf 87971266216078)) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3490065)) (node (lf 6715398561535624495238) (lf 99135754527527676485877768) (lf 1925227) (lf 3473751))) (node (node (node (lf 113809185431691) (lf 128652524994576) (lf 113809185431691) (lf 113809185431691)) (lf 3288670225) (lf 12470386349580669698066) (lf 68727597867061)) (node (node (lf 14429905047) (lf 100067235512366) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 136904298930329) (lf 14020102025498824769596)) (node (node (lf 10805813401) (lf 126457662455886) (lf 10805813401) (lf 10805813401)) (lf 3825606689) (lf 133606435250403) (lf 3359023)) (node (lf 12416589993) (lf 1679437) (lf 137454725906602) (lf 3408231))))) (node (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 6241787981) (lf 68726792478765)) (node (node (lf 13892722831) (lf 85772107743256) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 5704933397) (lf 136905641320661)) (node (node (lf 84628054252200188107210772) (lf 117659421818926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 9150593986187708924056) (lf 139104664395965)) (node (node (lf 15100813457) (lf 138552290541646) (lf 15100813457) (lf 15100813457)) (lf 11806492700915523780640) (lf 827491) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 114363102445710) (lf 8855504637150434525356)) (node (node (lf 114910844559501) (lf 138548666662936) (lf 114910844559501) (lf 114910844559501)) (lf 100617462112403) (lf 52232641470487) (lf 16577880279)) (node (node (lf 1286299) (lf 15369420854) (lf 1286299) (lf 1286299)) (lf 136901614297257) (lf 16980386013) (lf 1056893)) (node (node (lf 10773348927599370633250) (lf 138553498501216) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1876173) (lf 1108013067185963206) (lf 3522881))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 62127843418129) (lf 132506990543024)) (node (node (lf 801725406134829203) (lf 11677319203) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685058227) (lf 66526426882133) (lf 136905775554745)) (node (node (lf 121508719730837) (lf 16107651184) (lf 121508719730837) (lf 121508719730837)) (lf 1548349) (lf 6510338127) (lf 3350935)) (node (node (lf 56628003266567) (lf 136355146301546) (lf 56628003266567) (lf 56628003266567)) (lf 127008023044231) (lf 136905372803303) (lf 3359055))) (node (node (node (lf 918828891648401546) (lf 85771570872336) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 132505178579089) (lf 9224480056519836844210)) (node (node (lf 10268893319) (lf 15436374118) (lf 10268893319) (lf 10268893319)) (lf 11437260579666835947542) (lf 123709622509769) (lf 2056435)) (node (node (lf 1318945) (lf 16107044931) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 123709622460577) (lf 3178789)) (node (lf 1384489) (lf 14564335817) (lf 1630362445917470762) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (lf 10994736873683535806474) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 113811198697611) (lf 12483493912) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 14832836821) (lf 139104933028053)) (node (node (lf 101715631349911) (lf 126455514972206) (lf 101715631349911) (lf 101715631349911)) (lf 3825655833) (lf 16779018394) (lf 1139548161054572732)) (node (node (lf 123705863905425) (lf 128657222615126) (lf 123705863905425) (lf 123705863905425)) (lf 680003) (lf 1876195) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 1712209) (lf 62129722695729)) (node (node (lf 7674638256168252850316) (lf 12483526684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945163411) (lf 12617996333166656897046) (lf 16577650871)) (node (node (lf 10537361547) (lf 133053121708086) (lf 10537361547) (lf 10537361547)) (lf 833265998702641304) (lf 16980353229) (lf 8657969249)) (node (node (lf 1417385) (lf 16107044965) (lf 1417385) (lf 1417385)) (lf 47834058006599) (lf 1108012517094375590) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3416479) (lf 5033287691) (lf 5033287691)) (lf 11142112670088899674150) (lf 62128917192721) (lf 64329148555347)) (node (node (lf 954862087250813074) (lf 1523875) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 66526426882121) (lf 136904835801273)) (node (node (lf 8117414155484147122316) (lf 13825065027) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389107757) (lf 53332555800657) (lf 3547567)) (node (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3162451))) (node (node (node (lf 43431850270731) (lf 12483428368) (lf 43431850270731) (lf 43431850270731)) (lf 3288719401) (lf 132506252353681) (lf 2007157)) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957911) (lf 119311441666201) (lf 2056379)) (node (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (lf 516151) (lf 123709555343520) (lf 3309861)) (node (lf 7046832169) (lf 14564270217) (lf 138004616011947) (lf 3514795)))) (node (node (node (node (lf 873787397950750854) (lf 3244397) (lf 873787397950750854) (lf 873787397950750854)) (lf 102815948431499) (lf 44535523139655) (lf 132507057873101)) (node (node (lf 13892968591) (lf 123155503644696) (lf 13892968591) (lf 13892968591)) (lf 1080961228892078224) (lf 14832803989) (lf 9150688575524852891828)) (node (node (lf 6789122479188201341064) (lf 136351119769646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 68725987057749) (lf 1056831)) (node (node (lf 352291) (lf 138552827412566) (lf 352291) (lf 352291)) (lf 11953940565911115726914) (lf 1892455) (lf 3326265))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 53331750412361) (lf 13577380161132188794928)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 135804116066455) (lf 66528306077753)) (node (node (lf 12550627467) (lf 1597626) (lf 12550627467) (lf 12550627467)) (lf 1116994424494424216) (lf 123709890928797) (lf 3187075)) (node (node (lf 1876141) (lf 16644874360) (lf 1876141) (lf 1876141)) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3162439))) (node (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (lf 97318524510375) (lf 123709085573321) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 13825064995) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 66526426865689) (lf 9187586568371679461560)) (node (node (lf 10805764239) (lf 15033172035) (lf 10805764239) (lf 10805764239)) (lf 11658900734476825231388) (lf 106390194929471084095537232) (lf 3211535)) (node (lf 127005875364007) (lf 7047094345) (lf 8855486620552901755048) (lf 3359063))) (node (node (node (lf 9961593089371192508422) (lf 123154966773776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 62125695688721) (lf 63227757764691) (lf 68727329415253)) (node (node (lf 118209782145171) (lf 16644333688) (lf 118209782145171) (lf 118209782145171)) (lf 135802102669463) (lf 136903762026649) (lf 68726792364093)) (node (node (lf 53328528744465) (lf 123159127523406) (lf 53328528744465) (lf 53328528744465)) (lf 4094107697) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 12416524455) (lf 58829040082955) (lf 129758144512170) (lf 3309923)))) (node (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 12322848423588720590862) (lf 139104396091597)) (node (node (lf 82209907429036952849072140) (lf 128653061865496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225610002451) (lf 52232775721031) (lf 16712130791)) (node (node (lf 7969822190145161576584) (lf 113261912113206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94300641405253634983526424) (lf 68725987057693) (lf 2048246)) (node (node (lf 1400995) (lf 128657893703776) (lf 1400995) (lf 1400995)) (lf 1679561) (lf 1612345298024710182) (lf 3408193))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 53331750412305) (lf 132507057660081)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 1108004270018969750) (lf 13872528070710125199416)) (node (node (lf 12550627467) (lf 1523813) (lf 12550627467) (lf 12550627467)) (lf 1126003273486450858) (lf 139103053717661) (lf 3260675)) (node (node (lf 30239724216359) (lf 133056342933606) (lf 30239724216359) (lf 30239724216359)) (lf 118210990497927) (lf 66528037642281) (lf 3490121))) (node (node (node (lf 765696608578928779) (lf 3473791) (lf 765696608578928779) (lf 765696608578928779)) (lf 792729753094504590) (lf 123709085573265) (lf 134706483716275)) (node (node (lf 10256777027746147745798) (lf 15033720928) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 31339772796967) (lf 103971162662587912732344344) (lf 16980599019)) (node (node (lf 10738679958) (lf 15435874371) (lf 10738679958) (lf 10738679958)) (lf 139100906021037) (lf 106390194929469984315408416) (lf 3522833)) (node (lf 8486322024707362447522) (lf 14027399367) (lf 59930565173323) (lf 3490135))) (node (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (lf 7583703081) (lf 12470512450370236071954) (lf 112434528969722038816768052)) (node (node (lf 118209782145159) (lf 12483674158) (lf 118209782145159) (lf 118209782145159)) (lf 1107986675685277862) (lf 136903761928345) (lf 14020102025498287898684)) (node (node (lf 10805813393) (lf 128656685744206) (lf 10805813393) (lf 10805813393)) (lf 11806492702015303909424) (lf 8634112179769926238370) (lf 3408175)) (node (lf 11879653513) (lf 5436448843) (lf 1941613) (lf 3424615))))) (node (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 7315529805) (lf 59930564993069)) (node (node (lf 113811198713999) (lf 10939990040) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 6241853525) (lf 136905641320629)) (node (node (lf 84628054252200188107210760) (lf 123156980039726) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655861) (lf 16846135451) (lf 139104127525053)) (node (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 860261) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 13960339598) (lf 9298226494919463764140)) (node (node (lf 114910844690577) (lf 10940022812) (lf 114910844690577) (lf 114910844690577)) (lf 133602945179827) (lf 47834326425623) (lf 16577880247)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 15101304989) (lf 8658034801)) (node (node (lf 1384611) (lf 15435874405) (lf 1384611) (lf 1384611)) (lf 1876181) (lf 1108013067185963174) (lf 3547567))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 62128917192777) (lf 132506722107568)) (node (node (lf 15944596496403) (lf 11678277678) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 53332287348809) (lf 136905641238745)) (node (node (lf 6936696433977169445004) (lf 16241868914) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094074909) (lf 6376054863) (lf 3416479)) (node (node (lf 56628540137479) (lf 138554169589866) (lf 56628540137479) (lf 56628540137479)) (lf 7896134315035445444742) (lf 132506789404873) (lf 3440975))) (node (node (node (lf 918828892453707914) (lf 10939924496) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 132506252353737) (lf 1126035163149394098)) (node (node (lf 12282175639) (lf 15704342563) (lf 12282175639) (lf 12282175639)) (lf 11437260579666835849238) (lf 136904298930391) (lf 16846315707)) (node (node (lf 18143888220177) (lf 16107724912) (lf 18143888220177) (lf 18143888220177)) (lf 1135011022429913244) (lf 123709823844560) (lf 3195173)) (node (lf 3825541159) (lf 15638077641) (lf 1630361895557480490) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (lf 102816082665643) (lf 14027432077) (lf 110016824868412175078228012)) (node (node (lf 11745222791) (lf 13087473688) (lf 11745222791) (lf 11745222791)) (lf 797232803100295312) (lf 16443449557) (lf 139104933028021)) (node (node (lf 101715631349909) (lf 128654538260526) (lf 101715631349909) (lf 101715631349909)) (lf 8120639543) (lf 16779018394) (lf 1139548160517701820)) (node (node (lf 1008894837687255184) (lf 131955757547606) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 811075) (lf 1908965) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3424627) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 53331750412365) (lf 62129454063665)) (node (node (lf 7674638256168252850312) (lf 13087506460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213598867) (lf 12617996333166656798742) (lf 9150697582724241866934)) (node (node (lf 12550643867) (lf 136351656640566) (lf 12550643867) (lf 12550643867)) (lf 1116994424628740264) (lf 14832738461) (lf 1056881)) (node (node (lf 1482921) (lf 16108003440) (lf 1482921) (lf 1482921)) (lf 56630687948871) (lf 1908841) (lf 3260741))) (node (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (lf 11142112670088899674126) (lf 123709085573325) (lf 64329148424243)) (node (node (lf 954862087519248530) (lf 1597475) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 66526426882073) (lf 1121531563521933528)) (node (node (lf 8117414157133615890572) (lf 13826023502) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8389107741) (lf 53332555800609) (lf 3383707)) (node (node (lf 127005338443943) (lf 136355683172466) (lf 127005338443943) (lf 127005338443943)) (lf 1646665) (lf 136905372803273) (lf 3277139))) (node (node (node (lf 43431850270727) (lf 13087408144) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688745) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 118209782161559) (lf 16241279011) (lf 118209782161559) (lf 118209782161559)) (lf 135802102669491) (lf 136903762043033) (lf 2072701)) (node (node (lf 53328528777233) (lf 16912449603) (lf 53328528777233) (lf 53328528777233)) (lf 516143) (lf 1013430876934635680) (lf 3326245)) (node (lf 7046897705) (lf 15638012041) (lf 138004481728683) (lf 3539297)))) (node (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (lf 129205167038635) (lf 43435743043599) (lf 132507057873069)) (node (node (lf 7600842263877932630150) (lf 10201374744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1466419) (lf 1761367) (lf 9298262528114529304756)) (node (node (lf 7969714099905612644488) (lf 138550143057966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639541) (lf 53332555767837) (lf 778303)) (node (node (lf 417827) (lf 15033213024) (lf 417827) (lf 417827)) (lf 1646787) (lf 1612345848116297798) (lf 3277117))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 62127843434569) (lf 13577380161131920359472)) (node (node (lf 5570453523) (lf 15369207836) (lf 5570453523) (lf 5570453523)) (lf 8929061901273685835922) (lf 135254427492550) (lf 66528305946681)) (node (node (lf 1269899) (lf 13825949774) (lf 1269899) (lf 1269899)) (lf 102816351084699) (lf 139103322218701) (lf 3195139)) (node (node (lf 1876149) (lf 16913309820) (lf 1876149) (lf 1876149)) (lf 118211393167559) (lf 66527500755017) (lf 3211591))) (node (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (lf 97318524510351) (lf 132505178595529) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 13825761358) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424759956) (lf 66526963769417) (lf 1121531562716496056)) (node (node (lf 10403111055) (lf 15033983072) (lf 10403111055) (lf 10403111055)) (lf 103916399665309) (lf 106390194929471084095537184) (lf 3244303)) (node (lf 127005338427527) (lf 7047159881) (lf 9150634525732254580904) (lf 3408215))) (node (node (node (lf 9731956875) (lf 15369109520) (lf 9731956875) (lf 9731956875)) (lf 3288702993) (lf 63227623530515) (lf 68727329415221)) (node (node (lf 12282159239) (lf 16912449571) (lf 12282159239) (lf 12282159239)) (lf 100617327796375) (lf 136904298930377) (lf 14020102025498824900700)) (node (node (lf 6509830169) (lf 13825253454) (lf 6509830169) (lf 6509830169)) (lf 4094107681) (lf 106994141352965631956762658) (lf 3260715)) (node (lf 11342766217) (lf 58829174300683) (lf 137454793089194) (lf 3342691)))) (node (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 12322848423038629232654) (lf 139104396091565)) (node (node (lf 82209907429036952849072136) (lf 131951596797976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11289650596080848748562) (lf 52232775720983) (lf 16712130775)) (node (node (lf 10537361555) (lf 117659958689846) (lf 10537361555) (lf 10537361555)) (lf 101717107974297) (lf 68725718556701) (lf 8658067577)) (node (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (lf 1745097) (lf 128108608643271) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 62127843434513) (lf 132506789224625)) (node (node (lf 10403111059) (lf 133051376877596) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 135254360244374) (lf 13872528070710125068344)) (node (node (lf 1286173) (lf 1876154) (lf 1286173) (lf 1286173)) (lf 1126003273486450842) (lf 139103053652125) (lf 3285391)) (node (node (lf 56628003282983) (lf 136354877866086) (lf 56628003282983) (lf 56628003282983)) (lf 127008023109831) (lf 108807456308923179341512744) (lf 3162443))) (node (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 132505178595473) (lf 135805995344051)) (node (node (lf 10268893331) (lf 1335397) (lf 10268893331) (lf 10268893331)) (lf 30239992635415) (lf 123709622509781) (lf 2072827)) (node (node (lf 10738679950) (lf 15436636262) (lf 10738679950) (lf 10738679950)) (lf 139100906021021) (lf 123709890961617) (lf 3277079)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 59930564976683) (lf 3539287))) (node (node (node (lf 96216999387271) (lf 133050571571216) (lf 96216999387271) (lf 96216999387271)) (lf 7583703057) (lf 1744981) (lf 112434676543674628493180980)) (node (node (lf 7896026202252887867526) (lf 11677491246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1107986675685277846) (lf 9150593986187843240136) (lf 139105067245805)) (node (node (lf 15100813469) (lf 131955220676686) (lf 15100813469) (lf 15100813469)) (lf 11806492702015303909408) (lf 8929260084949279064226) (lf 3440943)) (node (lf 15637815465) (lf 6241755211) (lf 68727060930667) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275613f827310d1 0x275e21d85450831 0x27661c4838f0b2d 0x276e0c981990b31) (w 0x109a4eec3e50751 0x1fe24efc42b07ba 0x20fc3bf49e190ae 0x266c2d889a293c7)) (q (w 0x279e26d889a93cb 0x227a4f4c8570f35 0x27ae4e5899f09b6 0x1e924f6c453084d) (w 0x27be1c187a58e9a 0x279e4df89e71335 0x1e7c4f8c83f1079 0x20f441f882093e7))) (q (q (w 0xe0a4fbc63713eb 0x15ec2d249f984fe 0x13b627683a893f7 0x23ea4fec8570ef5) (w 0x1fa24ffc36f06da 0x156c500c83d107e 0x28162d886ba9407 0x281e3a788550e31)) (q (w 0x1afa504c8571071 0x1f92505c749107a 0x215c42a4a0d90ae 0x284638c87e5141f) (w 0x278441c4a138ab6 0x28562d88a050b2e 0x285e4dd844d10f1 0x167450cc74b0ffd)))) (q (q (q (w 0x283e50788389437 0x27a43bd4a1d8e32 0x2826504878a943f 0x1762510c3930be1) (w 0x215c40e4a2383f2 0xea2513c855144b 0x2052229c45308b2 0xe5430787ad106e)) (q (w 0x1d6e3f6875a8c1f 0x932514c21b04cd 0x27dc5024a2b8386 0x27de2d8827f089a) (w 0x1c62516c2730705 0xeac2154a2f90be 0x58405f815e9463 0x28d607281609467))) (q (q (w 0x28de22681750ab5 0x12f251cc0e90975 0xdb448c4a3b81da 0x28fe099850c947b) (w 0x284a520c36f11f9 0x24e449d89490992 0x291635c86369487 0x1f9440e83830ab6)) (q (w 0x6140b04a478f36 0x1e1e42287869493 0xb8a525c0fb02c5 0x10343214a4d861e) (w 0x16f43194a4f8c8e 0x28943fc426f84de 0x166c529c63114a3 0x295638f85ff0b62))))) (q (q (q (q (w 0xf741e484510751 0x296616182b094af 0x169a52dc6130c81 0x13bc36b4a5d83aa) (w 0x2986341866694bf 0x15b2531c6130be1 0x21343f34a6589f2 0x116c2b64a679096)) (q (w 0x29ae354871c94d3 0x572536c0e902c1 0x29c64828a6f81d2 0x52539c09502bd) (w 0x45a53ac95311b6 0x247253bc4e901d2 0x5253cc8fb012a 0x246c4648a7b8112))) (q (q (w 0x29ec48b4a7d91f6 0x1faa53dc8f912e2 0x2a063d18a7f8fda 0x20943e44a838ab2) (w 0x2a16233856c8f93 0x1e0c3e5c7ed0f95 0x2a263a4878e950f 0x2a2e425884d0f39)) (q (w 0x4b400a4a8d8702 0x1cc449d41298252 0x2a4639289a4951f 0x4a649a88cd0251) (w 0x25c400a4a93825e 0x255c00a48f991f2 0x233400a4a9591ba 0x1eca54cc935152f)))) (q (q (q (w 0x2a6e3b783950e8a 0x14cc54ec4550751 0x2a7e2b4856d0a6e 0x2a72550c3bf0845) (w 0x216c38c4a9d8a46 0x14dc227856a90b7 0x2a7c27c84f30752 0x14dc29983a89547)) (q (w 0x138e27184ec8a67 0x1e02276c6a5096d 0x1e841288aa58e96 0x29de0c18a76954f) (w 0x2aa654a808b12e9 0x236c4b9808b0029 0x2aae554854312a6 0x2ab62a28547130d))) (q (q (w 0x2544834aab9556 0x2544824aaf92ea 0x2abe557854312e6 0x52558c44f0751) (w 0x2ace1d488e191c2 0x4cc55ac1370029 0x2ae642b878a956f 0x1e6a55dc9f30d7d)) (q (w 0x2afe1738abd9572 0x1eaa560c6ad05fd 0x13741ca87e1108e 0x16442c9870889bb) (w 0x2b0e29285088fc3 0x20fc3ec4ac58dbe 0x1f5642b87d48fb3 0x2b1e48d88c90029)))))) (q (q (q (q (q (w 0x1e04564c82510b9 0x2b2e12887818e32 0xc0a3a6c74d0f09 0x14b41d4478583aa) (w 0x247c264892e959b 0x1f543f24acf9242 0x2b4e426884a95a3 0x2b56490830f1345)) (q (w 0x57a56bc5210751 0x2541314ad98116 0xa8439f878895b7 0x236c0dc42a18ed6) (w 0x1ea41ca47899312 0x16442c9870a95bb 0x6943a2876e95bf 0x1dbe353871c8e8b))) (q (q (w 0x572570c08902bd 0x2b960988ae381be 0xe02573c6830da5 0x4e40b14ae99502) (w 0x24ec2a1893895d7 0x22c044890295db 0x66c0cf830295df 0x2bce044816295e3)) (q (w 0xe4425f4af5826a 0xdbc1b68a7895ef 0x4d4098801494f3 0x2bee04a816295f3) (w 0x1c7257ec6830cc9 0x2a9c1c04aff8dbe 0x2c0e099815c9603 0x1562582c1330029)))) (q (q (q (w 0x215c3e24b078a86 0x1074585c7e51613 0x2c3e3fe859a961b 0x2c4634d86830d9d) (w 0x268a587c749161d 0x1e3a589c7270e5a 0x51406749e393c6 0xf2a0a2c2d1092a)) (q (w 0x29544864b158722 0x24544888917121e 0x2c660ea85aa962f 0x215258dc08d084d) (w 0x27a638c838113d2 0x8641334b1d869e 0x22a41a78916963f 0xe441c985ac9643))) (q (q (w 0x2c962d8859a9647 0x52528ca510c6d 0x52593c8c71202 0x2bc63568af715e2) (w 0x2ec24a8141019d 0x253c46b8014819f 0x2ca62b9899c8283 0x2cae2c685930cc5)) (q (w 0x234596c21904c5 0x2cc652b8646965f 0x175a0efc19b03bd 0x2cce322864307ce) (w 0x272a42fc7ed10bd 0x2c4e589899f0e52 0x2cd62c785930da1 0x2cde07082a905fd))))) (q (q (q (q (w 0x2ce61f283eb0c8d 0x245259dc74b1045 0x18a259ec9050992 0x11ca59fc591081a) (w 0x20325a0c39f0746 0x2ad25a1c83910ae 0x5840af80e501be 0x2d1e1e18428968b)) (q (w 0x10aa5a4c12502c5 0x4e449d4b4b806a 0x4345a7c163169b 0xcfc165833096a3) (w 0x248417282971276 0x2d340b180d105ea 0xc1438b871b0f16 0xccc0d7833096a7))) (q (q (w 0x19bc4d086a70663 0x2d4c3a788390d7e 0x1c4c5a88895099e 0x150c4d289a3060a) (w 0x3fc019842a8667 0x57c5a282f5017e 0x255c24b833302c2 0x150c46e854712ea)) (q (w 0x2d4613883828667 0x1c4c1388aa70705 0x1c6c2884aa78e2e 0x2aac5aac13316a7) (w 0x150c4ba83330122 0x22d2199c4970a8e 0x20ba5abc34f02f6 0x8fc313482f907e)))) (q (q (q (w 0x190c12f8b59881a 0x70c4cf89070c8e 0xb8c2d789e50376 0x1d1c41c878d0d7a) (w 0x194c415882d0e9e 0x15cc4cc87170e26 0x2694337899d1336 0x190c4cf4b5b9346)) (q (w 0x1af25aec5fd0bfe 0x17fc4f285e51686 0x22d25a1c9a30e26 0x1c4c1be834f0246) (w 0xf5c26e4b5f8e2e 0x1afc35e86030902 0x20ac41e85e50ca2 0x1e7c3a78749101a))) (q (q (w 0xcf41028b5f0f36 0x2554389871b067e 0x1aa44cd8573132e 0x1a944d0866f133a) (w 0x137613489a3130e 0x24ea41ec8571055 0xcbc16182cb09ba 0xcc4080830503f6)) (q (w 0x2cca26ec9870d5a 0x267c2fe8b5d0406 0x26641828b430bca 0x6b4091836a90af) (w 0xcf41a182cb065e 0x2d6432149558e36 0x20e435e85af0c8e 0x215c4cf880d0e9e))))))) (q (q (q (q (q (q (w 0x24ec4aa82051686 0x19bc26e8b5b052e 0x24844cd89a10ae6 0x267435686a90d4a) (w 0x261c4d18999134a 0x137619983050e26 0x16bc37b85fd0c85 0x1c4c35f86bd0a96)) (q (w 0xdaa2a5c8491072 0xcfc0ae82cb02f6 0xcc438d80e90272 0x1034313480d8d5a) (w 0x6c410186470c86 0x10342eb864690af 0x6dc5998627073a 0x1aa43568857065e))) (q (q (w 0x2d0e0bd815c90af 0x6cc1974b5981d2 0xcdc5a94b5d835a 0x20363568b5d101a) (w 0x16c02c80e902c5 0xcc45ae880d044e 0x3fa406c19d0d5a 0x58c0af82f5021a)) (q (w 0x2d7e001800b00b2 0x57c17a810d0661 0xaa419f42f582c6 0x894114823d16ba) (w 0xbd4048809514ea 0xbd60ce871b16be 0x2d7404a82f304c9 0x4e411382290476)))) (q (q (q (w 0x20344b982f500b6 0x13742a28333033a 0xbd609c8aec85e7 0x7d40f080350971) (w 0x203635486ad04ce 0x7725afc1fb051d 0xf0401b41dd83ea 0x2d8e1c884b896c3)) (q (w 0x24dc0ee8b611609 0xbcc26e8545101a 0x44c5b181110d52 0x1ab419880e902c2) (w 0x6ac197411185ea 0xb0c15941dd834e 0x77435289550262 0x4dc08843318d5a))) (q (q (w 0xbd435681dd0662 0x11cc211411185e6 0xe441cb839910ae 0x254042801516be) (w 0x1ab40ee8b5d0122 0x15c26e8545126e 0x4cc17983310222 0x4cc048801483bb)) (q (w 0x77446d895312e6 0x1514199811100ae 0xdfa088cb5309ba 0xbce37d81dd9516) (w 0x1c4c0b8851d069e 0x20f440e43318e2e 0x20b4426878c8667 0x20361e0842a89bb))))) (q (q (q (q (w 0x142428881250a81 0x215e38d83990736 0x1b024aac1330a21 0x2d5453a4b5d9072) (w 0x14425b0c08b0122 0x3cc00a4b658272 0x16443134b6781f2 0x1aa435289bc96d3)) (q (w 0x262c351899096d7 0x3e455a4b6d96d6 0x2ad60b0815f017e 0x2dbe16182cb067d) (w 0x2b4c41d4b718e36 0x2dce09c815e9077 0x2445bacb550029 0x9944834b778116))) (q (q (w 0x16725bcc1bb0386 0x1e443a587ff1462 0x2de638b8b7905ce 0xe0c0b28b731275) (w 0x6e25b9c7170e26 0x4e45b882670476 0x6ec0e1893b120e 0x266446e830505ce)) (q (w 0xb7c2ce4b7b83f6 0x2dec25284a90cae 0x1d3c3c587f91056 0x1c5c1348b730f36) (w 0xdfa16fc543060a 0x3445a74b738f36 0x25d42b982df16f2 0x2674490899b1342)))) (q (q (q (w 0x1a7435083050a86 0x44434f8aad0d36 0x2de617a816285bf 0x5940bb8b451125) (w 0x3041594b4591b6 0x24e409c8b71067e 0x2dee46d871b068a 0x99c10781fb0f11)) (q (w 0x241409c8b7104ca 0xb9c0dd81c31272 0xdfc3cd874f0f16 0x2de40688b4516f6) (w 0xb7c4c58987123e 0x1a8418287170e26 0x1a7c42b869b0d3a 0x5e455342df8222))) (q (q (w 0x70c3c5c08510e6 0x262c4c38973123e 0x1ac34e86a1060a 0x2a9e34f8aad155e) (w 0x1ffc32b84a30b39 0x1e443a3874b105a 0x1c5c17187918f1a 0x2dc611e8224968b)) (q (w 0xa5c5bcc33f0686 0x2a54099893b168a 0x15cc0e1808b0122 0x24844cd89a112ea) (w 0x2a9c2a188dd133a 0x2ab416f8aaf0496 0x1a8434e869b0d3e 0x44638d83050222)))))) (q (q (q (q (q (w 0x25d409c808b16f1 0xb7e46e871b0a8e 0x22c0488af916f1 0x1645b84aa78e36) (w 0x2be638d833f0686 0x1cca5b8c8dd0272 0x43b28b79908a 0x81c1048b7b834a)) (q (w 0x2dfe5b8893a96fb 0x1afa5c0c2970496 0x18042e14b838ce2 0x4225c2c587034a) (w 0x19d4328848502ee 0x68c0f885b50c22 0xe542698b83170a 0x8242f285e707ea))) (q (q (w 0x1cdc3af800101ba 0x1d943d488051026 0x1ee439a87390e7e 0x841da87b50f6e) (w 0x16742c3838907a2 0x1e3c3fe82e70b32 0x1d8441c880f105a 0x1dfc3a787470e92)) (q (w 0x1c5c389877b0efa 0x3762b985430a8a 0x42649b808510d9 0x1c6c0d1c1390685) (w 0x2dda0f8c205052e 0x151449b8935119a 0x37412981f107eb 0x1ac38b829d0532)))) (q (q (q (w 0x25ac5bb40dd832e 0x151406e88f11302 0x2a9c4a140dd9702 0x258c474854512fa) (w 0xa5c12580dd133a 0x7c626d86be81bb 0x1ac2a1878b12e5 0x3745bf86a5155a)) (q (w 0x261a06ec24b052e 0x2d6c2b9869f168a 0x2aa2242c99d0b2a 0x25d45b882af0122) (w 0x12144d086a5155a 0x944134824b1276 0xb8c3c787490efe 0x37638b806b01ba))) (q (q (w 0x3741fa871b16c9 0xabe426882c81bb 0x22404789551529 0x5021fac71b120e) (w 0x2bbc481808f16aa 0x2444638b74890b 0x2bbc42b8485012a 0x37439cc3f50a8a)) (q (w 0x3740e1873881bb 0x1afc24f82e481bb 0x1d3c3a388390f1a 0x1c5c389882b105a) (w 0xb9450486be893f 0x127c32a84a50932 0x24ea24fc7170e26 0x127c16fc29705be))))) (q (q (q (q (w 0x268c4ba866f012a 0x1a744d08aad130e 0x26944cd86a30d52 0x254553449f81ba) (w 0x236c4a989731272 0x2dda32ac5430a8a 0x1aa44bd88e512be 0x2d844b947398a8a)) (q (w 0x127c39c85430a8a 0x2ddc48e40dd81ba 0x127e356891b1192 0xe0a39cc54501ba) (w 0x263c2a5873f84d2 0x1e6c41c86bd0b62 0x152e2a187170e26 0x20ac32982970ca9))) (q (q (w 0x5740b2854b0e9e 0x4cc078866f0ae6 0x29d44c989911316 0x24435086a70d56) (w 0x26544b9891f0116 0x15142a18739131a 0x6ec2ce454b81ba 0x194414b84a305f6)) (q (w 0x1ce63fc882b0ca6 0x1ce43a7879b16a1 0x4cc078815d02ca 0x2140488875152a) (w 0x19bc2b989750116 0x266c5568987155e 0x1aac35689a31342 0x267449086a10d4e)))) (q (q (q (w 0x1c4c06e854b134a 0x225206ec1110e2e 0x9c418d838116ae 0x152e0b287170e26) (w 0x143a3a4c2a9154d 0x1e6c2a547618a26 0x3c40ae87390e9e 0x267432585730d5e)) (q (w 0x21443a8aaf130e 0x22c0488a950266 0x1ac42ca8aad12ea 0x26843538ad48a97) (w 0xba22a5c6b10a96 0x137638b865309ba 0x2abc12582df130d 0x1fec2ce42df955a))) (q (q (w 0x137441684a90e8e 0x70c2b982df0ca6 0x1a8434d89211342 0x261c4ce854b1346) (w 0x1fea26ecaad155e 0x16742a5c82d109a 0x129625284a90cae 0x70c252879105d1)) (q (w 0x268c35082df1242 0x267438b85730cde 0xb7e5568aaf130e 0x1296353869b15a9) (w 0x12944d082df09b9 0x1aac34e8ad485bf 0x2b5216fc2df1336 0x269416f86ad0d3e)))))))) (q (q (q (q (q (q (q (w 0x372088c0dd0222 0xfb402242df861e 0x26fc3548992894b 0x1a7434f898a8953) (w 0x30432a44a98952 0x25cc045809114ea 0x2dda26ec5430a8a 0x19564c188f512da)) (q (w 0x1d3c1a7879b0701 0x9440bd877b1166 0x4cc0bc827102ba 0x70c53a887309ba) (w 0x224c04880850116 0x1a7c4ca8973155e 0xb7c254830d0caa 0x37403587170e26))) (q (q (w 0x37608885430a8a 0xe0216fc42d0845 0x2bb226ec24f143e 0x2440458a750e92) (w 0x254c4b9891f012a 0x150c06e849f11b6 0x206ec1110a8a 0x2c52088c7350e66)) (q (w 0x109c355849f87ba 0xc00580ff0856 0x1cce505884e8cab 0x207a39ac4db0ab9) (w 0x19540b1473995a6 0x1d2621684268cab 0x28fa3a7c1390a19 0x4dc32a477b8e36)))) (q (q (q (w 0x1df60998a948cab 0x127e215849f084d 0x89a3bfcb4b04c9 0x1e2e13382650476) (w 0x99a3c6c2f516a5 0x1e2c3c7c19b033a 0xc3418788a28f17 0x1ed64068a968f23)) (q (w 0x1ed23dcc30f11f5 0x37409b81390266 0x1ed65a988570f1a 0x1514458830f0661) (w 0x15144c043318cde 0x151448e47f99342 0x15144c148059242 0x15144d2481f9346))) (q (q (w 0x1d3c49d482b930a 0x1d1c42586fb0a26 0xd3c0b2837f0f3a 0x237456a88b5156a) (w 0x1c5c389871b0662 0x207c33786ad100a 0xcc635287f90d3e 0x1c6c19881250a21)) (q (w 0x1d1e5b2893a8663 0x215c3da83311055 0xea206ec78d01ba 0x19bc37d433188ae) (w 0x25cc34f89828f1b 0x7c618981f08f6b 0x150c38d8b651271 0x54048880c8ff3))))) (q (q (q (q (w 0x4e402d8133126e 0x1fe42a2885716a6 0x2544064805833a 0x23c42bf85fa901b) (w 0x167240fc71b1362 0xbd4288482b8386 0x165442b881f0d4a 0x150c06e871b16da)) (q (w 0x16342bf481f900a 0x1aa42fd882d8342 0x37438d88570ff2 0x37640f864b100a) (w 0x14223fcc09102c1 0x3745a648058a26 0x1642fd40dd96a6 0x25d42a18972903f))) (q (q (w 0x2326187838290af 0x17ca46dc5b10d81 0x28943e249a18c26 0x1d2e3a587a08f8b) (w 0x208a504c03504c9 0x18d41c1874b8e96 0x19b41a2870c9047 0x287e30987089417)) (q (w 0x52512c30f12d9 0x4e40998221011e 0x2ad402c8b6702ba 0x17ec2f8819d0c36) (w 0x1a94354871b105a 0x1a7434d857e952f 0x1a9c355857e954f 0x2abe0a985109553)))) (q (q (q (w 0x28241104ab58e36 0x1dec32a8139002a 0x14a40c080a70a1e 0x184c30c83a908e6) (w 0x17c40ce85910c36 0xf741c8871b0bf6 0x2b323bdc42b084e 0x2b362848a098a52)) (q (w 0xe4438d877b0b1a 0x1dee215842707ba 0x4cc294852d1565 0x2d4c1e08509026e) (w 0x109c1c883dd0ef6 0x37438d8ab50856 0x2ad655b85108ef7 0x24ea5a2c71b077a))) (q (q (w 0x4e45a6c9370a8a 0x1dee38d877b0a22 0x2d5e4ab8545129d 0x144242bcaad10ad) (w 0x150c54a4aad8276 0x2d6e25a803314ea 0x2d5e5ab8a9710ad 0x4dc0998b5b0856)) (q (w 0x1dec06e815f02c2 0x1dec5ab80dc96b7 0x17c430d822096af 0x234c1c981390bf6) (w 0x2a5e38d8a9716a6 0x25454b89551555 0x1c6c5ab808b0122 0x1dee5ad877b01ba)))))) (q (q (q (q (q (w 0x2a5e1bf8abd05c9 0x2be41a083590565 0xe441db8a089557 0x2d5e38d842b0a12) (w 0x98a408c8251021 0x98a412c23d0482 0xc40f04b5b83e6 0x2db6131826703e6)) (q (w 0x4dc09988e116ad 0xf0425a81630722 0x2d5e02d8266896b 0x12d406e4b718f16) (w 0x2d165a283a8896b 0x2dd61c888dd1332 0x151446b89791689 0x1424294852d16ea))) (q (q (w 0xe4406e871b096a 0x203e426880e896b 0x235e54a85450281 0x2d1609c8545126d) (w 0x24ec25a842b16a6 0x142225acb530272 0x14225bac71b0a52 0x26245664b7f8a5a)) (q (w 0xf741c880dd0e36 0x12d442b842b084e 0x150c4cc8acc9703 0x109c1c883dd1702) (w 0x215c06e871b0856 0x2d8442b44b5896a 0x1c6c5554b61896a 0x2d34555c6a50d5a)))) (q (q (q (w 0x37400a80570116 0x23325c0c4b50ef6 0x68e38d819f0346 0x2e042a28091126d) (w 0x68c25a89351276 0x233409c8aaa919b 0x68c25a877b01ba 0x68e2fe864081bb)) (q (w 0x1c3a466c2690c8d 0x6cc1594aab8926 0x8a4112813915f2 0x1a94356819d00b2) (w 0x1dec1258b5501ba 0x1f3206ecb61096a 0x1dee3d482b3908a 0x24404a8955164d))) (q (q (w 0xfd42a2848515de 0x37625a871b01ba 0x255c46e8b7710ad 0x37425a84970a86) (w 0xfd642287be81bb 0x2c12242c66f1309 0x148454e44b592da 0x1f362b4856d0f7f)) (q (w 0x2c9a46ec45b0acd 0x28d254ec091012a 0x4cc54c4a358122 0x2c162b1850e95f3) (w 0x27e638b871313f1 0x2d56488827110f9 0x2d525b0c4cf0d81 0x2d525bbc24b04e6))))) (q (q (q (q (w 0x1c4c46d4b5593aa 0x2e062ff86fc91b7 0x113c56bcad70a11 0x158c2844b8388aa) (w 0xc401a84be970b 0x2e263728510970f 0x12ea5c5c5ff0c69 0x2e3e2858b8d8ac2)) (q (w 0x5725c8c1ad06d5 0x20fc3fe4b8f971e 0x20fe1df842a8ffb 0xea25c9c5230751) (w 0x2542134b95891a 0x2e661db8422972f 0x175a5cdc1b30529 0x2e76320864503fe))) (q (q (w 0x2e7e26f84e50751 0x15aa5d0c3c1097d 0x278c1264ba382fe 0x2e9627b83a893c7) (w 0x14225d3cb9f0971 0xb3c34b4ba98e36 0x2e4a5d5c6cf0dae 0x1bb438e4bad8a42)) (q (w 0x2ec626786be975f 0xa4614981ad0521 0x12da149c1370a15 0x1b942844bb3876e) (w 0x2ede33686ce976b 0x1b3c36982030ba9 0x7ec0ff86d69773 0x9941338211052a)))) (q (q (q (w 0x2ef610e82669777 0x2ac25dfc05b0a21 0x4e449a4ab188aa 0x24d25e1c5111783) (w 0x2f1e5e18bc58dda 0x108a5e4c0950855 0x7d40ef4bcb88b6 0xc0c5e7c2ff179b)) (q (w 0x223c443801497a3 0x45bc87a8910f 0xec01c87a9872a 0x41408380c9018e) (w 0x29442cc403982ce 0x31e38985b10386 0xea2064c1a70029 0x164c5d5410588ce))) (q (q (w 0x1dc0af41078d9e 0x294601784be834f 0x2de62b6840b0ad1 0x2f4e1ce83a30a06) (w 0x2f564c4854712f1 0x2f5e0a0854714e9 0x6925ecc2ab0685 0xf942b44a9b9536)) (q (w 0x2f762928bdb8ad6 0x253a5efc48f0e11 0xea45f0c9530a8e 0x26325f1c5210a46) (w 0x21c25f2c97d0a8e 0x24125f3c8730a8e 0x25fa5f4c9030a8e 0xba25f5c98f0a8e))))))) (q (q (q (q (q (q (w 0x278e0e1871713c6 0x2fb647d830d1111 0x2fbe03b818502bd 0xf1a2bec58d0af9) (w 0x2ba42ab4bf187be 0x2fd6226855a97e7 0x12ea5fbc7ed104d 0x138c51d4bf98d4a)) (q (w 0x143424986629477 0x2b9e34d8ae697f7 0x14325fec18315c9 0x14943864bff8a4e) (w 0x1b3c10186d29803 0xb9455e83829807 0xa8615081a4957b 0x1afa602c2a505fd))) (q (q (w 0x19bc507c719141e 0x30265088556980f 0x15fe35286a90afd 0x1c22605c4e70975) (w 0xd3c1bf4c0d848e 0x2aec1bf4c0f8e4a 0x10443134abb8e56 0x30462ff85e28c4f)) (q (w 0x156a609c5c50c8d 0x1b4260ac4af15a2 0x13cc1d44c178d3a 0x16bc3234c1989f2) (w 0xe0c36082691837 0x13c45d24c1d8636 0x4162308104974b 0x191c32082450c4d)))) (q (q (q (w 0x30860978510983f 0x308e2ab83770d7d 0x16c426d8a030d81 0x3096373871c9407) (w 0x12fa613c6db0e11 0x2d6c1334c29877e 0x30ae02b842696b7 0x13243378c230df5)) (q (w 0x30b630c85f09847 0x582617c0850851 0x2fdc3f54c318302 0x30ce042842697ef) (w 0x199a61ac12502bd 0x6040ac4c37852e 0x2c2c20c415980ee 0x184c48b4c398ab6))) (q (q (w 0xb0c30b81b89877 0x30f63698c031772 0x1c9c38f8c3b1221 0x30fe21d86309877) (w 0x2f66371821f17b1 0x155a620c4350ab5 0x217c3ee4c4389b6 0x1c6242fc4af0e32)) (q (w 0x14746044c4590b2 0x212c4268858988f 0x1bdc625c7191893 0x1ece3d98394989b) (w 0xb862ce82e1095d 0x169a627c8490df1 0x15c42fd4c51806a 0x1c6456487fe98a7))))) (q (q (q (q (w 0x1ffe48885b10b2e 0x314a564c0ef1111 0x2a2c37e4c53847e 0x294e52985969517) (w 0x155262ac6390d9d 0x30f242ac855141a 0x10ec5294a0d89e2 0x1fb43ee4c3d8b62)) (q (w 0x1c6462486fc8fbb 0x315e0c185689893 0x2ade4638901156d 0x2ad648088c71569) (w 0x27d43184c598dc6 0x5940af4c5b940a 0x1e4e3d3879298bb 0x317e38c82e510c2))) (q (q (w 0x12ea630c42d0c61 0x3022631c4b70066 0x108a632ca4102ee 0x294a633c427005e) (w 0x11cc040842b0756 0x31a62d88c67085a 0x31a448183af1879 0x1c7261ec9071222)) (q (w 0x124c2844c698dc6 0x1552636c6e318d7 0x319a637c63117ee 0x1fec1704c7188b6) (w 0x314c31442e18fae 0x24342fe890b187a 0x17ec19b82208faf 0x23f232fc6e30cbe)))) (q (q (q (w 0x1bf23fdc345067a 0x15543f587ed10a2 0x14242898c67085a 0x216417087188fd7) (w 0xebc37e884b109a 0x17ac3fd87eb1206 0x185c32f86690ae2 0x241c06e8b3d0fae)) (q (w 0x2dd42898521122e 0x1b8c46385110a12 0xc48683a30bfa 0x1a9448286a711f6) (w 0x31a4636869b122a 0x31ac33142e198b2 0x1b8c170857b0d46 0x1cb45d2890685c3))) (q (q (w 0x240448589111772 0x1c8c50689068bd7 0x15ec2f58613122e 0x1a6c34286630cce) (w 0xe8c1708c3b122a 0xb86371890b118e 0x17ae63183c9096d 0xf2a32fc08510d1)) (q (w 0x18d21e5c42318ce 0x139c2b347d78876 0x1fee50e8a048fd7 0xbf417f803103bd) (w 0x104437185089097 0x242c48082e10752 0x213609c88fc85c3 0x222242cca270e31)))))) (q (q (q (q (q (w 0x16c42cb4a0d831a 0x169c0fa86d6943b 0x7442d34a278b9a 0x199261dc5cd16eb) (w 0xe52332c687054e 0x1ce437b47ad8f5a 0xd41e34c3d8c62 0x16b2629c5a50b4e)) (q (w 0x288c2d64c598786 0x17143674a238b4a 0x31b63418c2698d7 0x31ce48088c716cd) (w 0x31d6371884d0a21 0x175263bc5230a11 0x4e45204c7983f2 0x12fc077850498f7))) (q (q (w 0x1ec41ca4505896e 0x19ac16486988f63 0x5a41bf4c7d8cc6 0x40406d4c7f8636) (w 0x183e11b860e9903 0x170a641ca010d75 0x32162cb859d03d2 0x197a643c4e70bd5)) (q (w 0x38c4444c8982f2 0x322e26084db0976 0x5242ac8550e31 0x2d9c0b0811f00fa) (w 0x29c445488690242 0x231c0b2817102f2 0xe52463c4971202 0x2c342ad477b8ef6)))) (q (q (q (w 0x2d9e27a86d2961b 0x2442646c13d0a21 0x1ffc4864c8f8ff6 0x323e647890c8fff) (w 0x309a648c5210a11 0xc6c5644c938a52 0x12342b64ac98f72 0x10b442a4c958ad6)) (q (w 0x14242898554992f 0x326e2998c269933 0x275a64ec40b0a11 0xefc25b49d7875e) (w 0x32862e28640993f 0x1072651c31b1575 0xc341c14ca58756 0x20b61c9882c994f))) (q (q (w 0xad22bec1a10af9 0x66c0ed42b5833e 0x78e0cd81e283b7 0x1a5a34ac5930d29) (w 0x6842c046978b26 0xf361c883cc8b03 0x8821e3c391078d 0x6741114221833a)) (q (w 0x89e0ce82268447 0x782112c19d0449 0x67c15b41e18336 0xf261c883c8856f) (w 0xac2349c5930d25 0x164c34c42b1833e 0x8a60ce82288d33 0x1752312c5910c49))))) (q (q (q (q (w 0x163c2ec45d58b1e 0x18a62c886288bb3 0x175a311c5910c45 0x67c52c45d78b1e) (w 0x2c663558b1894b3 0x2a9a54ec08b1539 0x6845544aa78342 0x2fc61c88bf09553)) (q (w 0x31aa2bfc1a10afd 0x1aa46144c6b8d3a 0x28163938a049853 0x19fa2dfc5870b7d) (w 0xe2c1fc467f8b16 0x8360ca820c87f3 0x170a2e0c5870b81 0x162c34045c38b0e))) (q (q (w 0x19f62c5867c8d03 0x7220cbc197053d 0x162430841c98326 0x18362c4860c853f) (w 0x11ea23ec38d08f9 0x654105447b871a 0xed61c483b48417 0x15d22bbc1990aed)) (q (w 0x6642bc45758332 0x7c639481f08af3 0x2ef2308c6df1801 0x1a8461d4bbd8112) (w 0x30963538c249803 0x9ba51bc72d146d 0xe4452b426f8e4e 0x28563938a1494af)))) (q (q (q (w 0x2db2526c36d1499 0x23d425a478f8f1e 0x19560458654896b 0x2fea5b6c72d17e9) (w 0x1a745134bf58dca 0x27de39589f6944f 0x30525bec19516f9 0x1cc45f94bfb8a86)) (q (w 0x30563758b6497e7 0x31ba61cc5451871 0xe445984c3b8e5a 0x31be3928b1c9663) (w 0x291a501c7291405 0x2245dd4a478e56 0x1576226855c9777 0x23a0c7410001))) (q (q (w 0x1cdc00047438e86 0x1cee39d80008e6f 0x692000c73d0001 0x1d9c0d2473d8eca) (w 0x1d9e3b481a48ecb 0x6923b4c76b0349 0x1eac1ca41a58eda 0xe563d783948ed7)) (q (w 0x1c621edc7bd07b5 0x217438c476d90c2 0xf6e3f683da8e33 0x1d8a3aec7a70eb9) (w 0x21143f847638f4e 0x1dc642287708f4f 0x1cda3bac8450ee9 0x211c3b24737908e))))))))) (q (q (q (q (q (q (q (q (w 0x1dae423876a8ecb 0x1dca3d5c8370fe5 0x20dc39d4773906e 0x1d9e41b87668e77) (w 0x1dda3d6c8370f59 0x206c00047779036 0x1da640d87688003 0x1d421cac81b0729)) (q (w 0x1f8c3e847518fc6 0x1d063f187408f5f 0x1d4a3d8c7e30f61 0x1e643ca47538f32) (w 0x1d0e3cc87428f2b 0x520cdc19b0029 0x68400a41ab8356 0x6460c880148343))) (q (q (w 0x520cec19d0029 0x6a400a419f833e 0x1e6646880148353 0x523dec8df0029) (w 0x23c400a47d191ca 0x1fb647680148fc7 0x523f8c8a70029 0x23a400a47f391ea)) (q (w 0x5643380149037 0x6e2003c0070371 0x440dc400d801a 0x6e646981b88023) (w 0x15d22bbc38f0aed 0xe3c2bc4575871e 0x15de2c28576871f 0xe3a2bac5850ae9)))) (q (q (q (w 0x256c470438f8b0a 0x20de1c9857c8af3 0x2a9a2c0c58d0b01 0xe4c55448458726) (w 0x15fe1c9857e908f 0x6420d0c3930341 0xe1c3cc4191919e 0x1ef64ac87bc8f33)) (q (w 0x14220dcc95b0371 0x257c3e8485d8dd2 0x1f8e4b587e28fa3 0x1fc23f6c9670fd9) (w 0x25b43f947f1915e 0x206e4b1881a8fe7 0x290a00ac86f0029 0x13143d8486195da))) (q (q (w 0xeac21144c5899a 0x6b42eb864690cf 0x21be5ce8b69048a 0x1af2453c2ed14b1) (w 0x20e431986f906ea 0x31145038b3b15a6 0x1b9464848cf8e32 0x2346480890b0752)) (q (w 0x234e0068007033d 0x2a6a46fc4110c89 0xc6c1c148e187a6 0x23a641d8a0491cb) (w 0x892476cbcd0605 0x23c61a1833f047a 0xe0247aca070f35 0x216431a4a438f4a))))) (q (q (q (q (w 0x2a9e3a5863494b3 0x140a554c5231769 0x2aa44684ca98306 0x24044858ad691a3) (w 0x191c1228b689553 0x204438c4ad78c82 0x32ae48789111822 0x32b638682470c49)) (q (w 0xe02657c34d0e89 0x31aa658c9d51642 0x1440a44cb38d0a 0x68265ac12102be) (w 0x307265bc0f701e2 0x18d265cc889099e 0x10fc4114cbb9676 0x222443489d50636))) (q (q (w 0x208e0b281890316 0x332545ca8b0701 0x5240a580b905a2 0x62c2b5414982ba) (w 0x32f629c846305a3 0xe0265fc0590449 0x27541a7843f154e 0x2a9e0b2818510d2)) (q (w 0x330631a87390df1 0x2fb4661c8f50705 0xe0c4f986c097db 0x190413485af198b) (w 0x1d0c3e94cc78c8a 0x440038b269993 0x6ec2d54ccb801a 0x56a666c3ab0b5e)))) (q (q (q (w 0x17fc6244ccf81a2 0xbfa624c90f1222 0x307a668c2ad01e2 0x17fc4884cd38b8a) (w 0x29662ff8a5899ab 0x23f266bcb5513d1 0x303c66cc8a9025e 0x5fc5908cd699b7)) (q (w 0x12fa66bc165030a 0x13c46594cdd878a 0x1bc1d8841c99bf 0x33862fe86f680df) (w 0x9a437e85fd0c89 0x338e6228c6f15a6 0x339607b80f1164d 0x18a2673c5fd0be1))) (q (q (w 0x17c42fd8ce9847e 0x1c242fe863099d7 0x33be016819a99db 0x1c72678c7b11011) (w 0x201c2df4cf38d56 0x1f40b04cf58eca 0x33e6035842a99ef 0x582536c18314d9)) (q (w 0x1bb447e4cfb81ee 0x582554caa919fb 0x34060358cff81a2 0x340e30586091535) (w 0x12ba682c0d102b9 0x328a680c41d1a02 0x21643184ca3869e 0x34262ff86309a0f)))))) (q (q (q (q (q (w 0x32b63468cad0e11 0x30f2685c68d0e11 0x1d2c31b4c3d8cda 0xe02686c3830e97) (w 0x2394444474b8e96 0x23960b2818913aa 0x1a52687c2d30e1d 0x2ec0664d1185a6)) (q (w 0x1c3a689c14f0296 0x332a688c7091a22 0x5c45f94ccb9216 0xd1432288a904d2) (w 0x309c385840b0a7e 0x15f43314c278c3a 0x215621d88549a2b 0x283c35d81ef0b7d))) (q (q (w 0x14f429f83a89a2f 0x10ec46385588a7b 0x20663a288189a33 0x332a5efc48d17bd) (w 0x5dc4444d1b8516 0x347e2ff86f69a3b 0x1832690c8c71111 0x183637b86fb0472)) (q (w 0xeec35485c70b49 0x1bdc2d781a29a47 0x3bc0ed41a38d76 0x34860bb8d209a4b) (w 0x1692693c5810b49 0xf743204d298776 0xf9c3214d2b87c2 0x3a425e4d2d8c8a)))) (q (q (q (w 0x1bdc30e89169a5f 0x240423f84830752 0x31f2698c5fd1216 0x34ce37186a30af6) (w 0x19fa69ac57b0be1 0x19fe35d86c1057e 0x106269bc6df0a11 0x1d0a69cc40507fe)) (q (w 0x107420c804d0032 0x12bc05a847c9a77 0x34ec3e94d3d8956 0x12ac25780b508fa) (w 0x11f65da8912816b 0x1a8c17085c713f5 0x1f4c2f1890e8fa7 0x15dc69e83ab082a))) (q (q (w 0x1ec456e87f50566 0x243447f8909086a 0x143a69fc9130bfa 0x350e4548d41824a) (w 0xeb405a4d458a3a 0x27c468b4d47886a 0x34dc48b4d1790b6 0x352e3bd8d3c9a93)) (q (w 0x20126a6cc751225 0x2dc23d4d4f8dd2 0x17c223dc6530ca2 0x1341fc4d518c2a) (w 0x2ed21fcc41d0832 0x3f466e4d538a26 0x201667e88049aab 0x18c431b84090c1d))))) (q (q (q (q (w 0xffc2f1460f8b62 0x308c6a44d578812 0x28bc4f88ad314fe 0x241448a885b188a) (w 0x5c44544d49900a 0x245c6adc5311ab3 0x27c45698a7f1846 0x216c6228a2f1812)) (q (w 0x201448289151a92 0x35263a2880a9847 0x1f4e37287d31a69 0x202c30282bd0e89) (w 0x1bdc37d86bb03de 0x216c4f88a0f1a2e 0x1b0268bcc4515a6 0x69432085af0632))) (q (q (w 0x34f420a85e30c0a 0x2b743fa82b30aee 0x19ec33c8d3f0f62 0x24246a6890f1a2e) (w 0x241448a88c511fe 0x1f6461188551222 0x3114407885b13e2 0x15542178435085a)) (q (w 0x15de4028a2f14fe 0x2b4c50783770df5 0x19e46a54605988a 0x24242bb83af0c0a) (w 0x308c482891511fe 0x10d442d87d91812 0x28bc53f8555085e 0x356c23e4577900a)))) (q (q (q (w 0x308c6048577122e 0x1ba438e447d900a 0x1c72611c6a90aef 0x35363528d178dca) (w 0x244a6aec6a50e39 0x3024302866f1a9a 0x348e6918acc8c0b 0x12da6a6cd5b1a6d)) (q (w 0x353448b4d5b8776 0x201448a8c090c0a 0x299c2ab447d88fa 0x2a042ab46058df6) (w 0x130451c4a6786fe 0x1aa46a6c4db1112 0x1ec440b860c9abf 0x17f437485f08c1b))) (q (q (w 0x11ea6b0c66f0dee 0x243c2b986030ef6 0x20bc56986f71ac2 0x2434416885b188a) (w 0x2424489866f1abe 0x134426484d711fe 0x180c3528d4c8c07 0x245423e8b3d100a)) (q (w 0x16ac0f98d248c07 0x171c6968a3b097a 0x2174504852d0776 0x184c48589010d52) (w 0x1dec41685f08ef7 0x348a3bdc6df0c26 0x28ee36f890b1202 0x194c23d80b71991))))))) (q (q (q (q (q (q (w 0x12435981c70ca2 0x2c9c47d85970b3a 0x12dc63180ef0756 0x231447f8c8b0976) (w 0x222426884c90982 0x181c2f140b789b6 0x2da645c73d07e6 0x12c1054cc98ae6)) (q (w 0x106c2f185e70c0e 0x1ddc1ca842f07e6 0x23fc484847b0f9e 0x322e6458adc8eef) (w 0x2c9c14e80490221 0x34407180ed18be 0x322c25c88c511fe 0x16641d583b10382))) (q (q (w 0x1acc35b86730b2e 0x332435688fb0eee 0x1f2c51d890d0ae6 0x28bc3fe882f101e) (w 0x243c2c0885b188a 0x242448089130ef6 0x135c26088c511fe 0x222459e84d10992)) (q (w 0x245c48a847d09b6 0x1a9451c43b18c06 0x222459e84c10762 0xec648a847d09b6) (w 0x136c4448d191679 0x28bc53f891508fa 0xec61d88911100a 0x12ea23ec66f1a3d)))) (q (q (q (w 0x4e40ae460381de 0x4f609e850e8eef 0xb8411f839d0c51 0xb862bd8d350bf6) (w 0x20162d683e10b4d 0x12f251dc42d0c81 0x12da645c6a9078a 0xfac52d4cc99a56)) (q (w 0x184c6648d1987ca 0x347e3cd83829993 0x348e10f812b0681 0x38e07680e3164d) (w 0x2fc076c0c305fd 0x357e082856a9a6b 0x1c726b0c3eb15ad 0x1ee46074d638d46))) (q (q (w 0x339e67386f69acb 0x144c2938b210df5 0x244c33786ed0a12 0x23f41d88907122a) (w 0x359e6228ad3122e 0x23ec1d780d510bd 0x1f4e3e98c25121a 0x222242fc6e70a11)) (q (w 0x130427c83df0fa6 0x5946b247d391a2 0x1db43d287d30ada 0x119c4828915184a) (w 0x1f4e1d8890711a2 0x35a648583eb183d 0x59448b8c251ac9 0x1db43d28d690ada))))) (q (q (q (q (w 0x217c29388a90fa6 0x119c47e8917122a 0xec44838d6711a2 0x217e37685088fa7) (w 0x359645489d518dd 0xdfc45486f11045 0x245418d8a0f181e 0x1db43d283b1120e)) (q (w 0x130427c888902ca 0x32c2378c3b1120e 0x1bc42b3846911ca 0x245c48a8bdb02ca) (w 0x1f4c488876d0f4a 0xec44838d6711a2 0x22a45908c7e8de3 0x23961d784ae9047))) (q (q (w 0x15b427c88231111 0x23443b687a5122a 0x241c37885271ace 0x5b46584c7f8762) (w 0x27ea658c8691152 0x11a465849fb8d46 0x24443b687a518fe 0x149c6b388d10fa6)) (q (w 0x31fe1d889070de2 0x31fc65888231419 0xec448389150a4e 0x1f4c488876d0f4a) (w 0x27ec48646f18de2 0x208e30486308fa7 0x137c2b44a0d8862 0x1ba463b4c7f9abe)))) (q (q (q (w 0x35ae1ee84b69ad3 0x159c23384611551 0x35be5da8d669adb 0x234427286a51ad5) (w 0x359c46884e50ada 0x35c61d889070de2 0x2b246b9c8f5181d 0x245429384bb1152)) (q (w 0x234427286a5122e 0x35c40b286f11ace 0x1bc61d889071ade 0x2b261ce85c715ad) (w 0x68e56989f10345 0x1bc42928d370de1 0x23921d8c3b1120e 0xd7466546f181a2))) (q (q (w 0x283c505837e91cb 0x359e3a288349417 0x2c1a6b7c6e90a19 0x5c46a14b0794fe) (w 0x1a7438e4d438dd2 0x58403e8ab69ae3 0x193425880d102ba 0x21a44048181190a)) (q (w 0x10bc21e87b10c1a 0x130c26385591112 0x1ff45698a7f0996 0x31145178c090fb2) (w 0x35c448683af10b6 0x1ac447f89090c56 0x183637485db0762 0x244421d8b07145d)))))) (q (q (q (q (q (w 0x1ba46b8460d8c1a 0x14bc29583a88c9b 0x10742a984ae8a57 0x57c0ae806b01a2) (w 0x1f240b888a9024a 0xebc42d87190fb2 0x5941d8864d121a 0x244c48b85130c1a)) (q (w 0x17ec2088ce88a5f 0x14bc42e460d8be2 0x28442ac452f920e 0x33a634f8576960f) (w 0x14be29789050762 0x222403b817510d1 0x574538815f18e6 0x2ada538c165120a))) (q (q (w 0x19341d84c7398c6 0x35de3748a629aeb 0xfd61fc83f515b9 0x275c26383af07fe) (w 0x35ba6bcc4870876 0x35e4482869f18e6 0x10ec2ac855b0982 0x1f2453f8d771222)) (q (w 0x24344168719145e 0x176c47f89091aea 0x296a6a1cd430762 0x10b421d89110b9e) (w 0x35bc0b885589adf 0x14c44548a2f14fe 0x14bc6a185131412 0x241c1d8890b1202)))) (q (q (q (w 0x33c667885c08a5f 0x22a448b8b2119c5 0x10b46a28d411a87 0x156421d8911122e) (w 0x245c5178a7f1a8a 0x2c9c07989049a8b 0x32140158077075e 0x5f4404815d02be)) (q (w 0x147428a88a90f62 0x10ec21a88ff1212 0x202621e8869085e 0x37c48284cb1111) (w 0xac03b8b2701e6 0x350a6b7c15d02be 0x20246048d6f02fa 0x1ff448b83b10d62))) (q (q (w 0x10ec488842d10b6 0x142a404c43d10d2 0x14744548d43824a 0x241c67e8d449aeb) (w 0x350e6a18d5899fb 0x57c6a2c06b0839 0x22a42d281250756 0x35e60b281710b8a)) (q (w 0x107455b806b02bd 0x169c2d283ab006a 0x24442ff86310b5e 0x5943e48b3b1af2) (w 0x241c6a18cfc9af3 0x350e01a81da99fb 0x16926bdc6df0a19 0xad26a1c5a71a86))))) (q (q (q (q (w 0x35f618183010586 0x33f26bfc0f703b2 0x334c4884cfd9a6e 0x3606485842d0876) (w 0x28bc53f8d790ab1 0xec434e890f0e32 0x245c28983b11b02 0x156442688089af3)) (q (w 0x572404ca2f14fe 0x22a40928a710de2 0x1bc60b2855302e2 0x29c40af83af1a89) (w 0x2024378884d02ca 0x216c38c87d90f92 0x243c6bc890d0ae6 0x13ac25e48098a26))) (q (q (w 0xc141c1484d8776 0x191c38082690db2 0x130448885cf0c82 0x1564604842d0876) (w 0x28bc53f83b10a26 0x22a40b8876d0f4a 0x33f44048a090a62 0x242c480852f0b02)) (q (w 0x3292297c9071226 0x20260b184bd00d6 0xea2652cd6f10d1 0x13841d44cfd8b9e) (w 0x172c2d244e189d6 0x1a742e58d2889d7 0x145426185549a53 0x16941ef8c529a8b)))) (q (q (q (w 0x13f427a83a89adf 0x2eaa6c1c8891af3 0x1a746358d858926 0x102c4ee4d878b8a) (w 0x173c5d549dd891a 0x18543204d89873e 0x36362e58baa9b17 0x33c26c7c2cb1995)) (q (w 0x1b1c6764cf183da 0xd643864ced8b5e 0x6146b24d918d1e 0x2eaa6b2c16502fe) (w 0x245a6c9c39f07ce 0x35b448885691aca 0x1a746c64d6d8a5e 0x15b46b289109b1b))) (q (q (w 0x245c4858d931b12 0x60c1348bec9acb 0x414542864702ca 0x2fb648589010b9e) (w 0x2aa429083b10c1a 0x20b46b286a10a46 0x14842918aa91b1a 0x242c1d8852f1ada)) (q (w 0x1cf43ba820a9acb 0xd4c1fb85e50417 0x312465585ff06a2 0x2eac3508bed1222) (w 0x165c2ce85af03d2 0x245c4628909075e 0x1ff429388a90a26 0x15cc622880f10b6)))))))) (q (q (q (q (q (q (q (w 0x36344868913121e 0x35b429085231552 0x7a648583b10a5e 0x15b448885ff154d) (w 0x241434f8d931b12 0x149c454891703d2 0x14bc6b685231552 0x7a6487890b0762)) (q (w 0x2b140f486e91ac9 0x20bc32841e98a5e 0x31dc5d24aa790b6 0x7a4480890b17db) (w 0xf6a63bc52f0762 0x16bc21c83ad0076 0x147c52787450f66 0x9a413b827b062a))) (q (q (w 0xd3c6378c0f19c6 0x614454886919ae 0x24242b5816502fe 0x1e6c1fd88c511fe) (w 0xee48b8a2f140e 0x243431885af0b49 0x24441d583af0bfe 0x10b42b281051a02)) (q (w 0x242c5d284c10076 0x13ec44484f11202 0x1f743e58a07103a 0x139c482890f145e) (w 0x31dc38d89170762 0x2e946b485810a46 0xec40f489011216 0x2e942918d370a5e)))) (q (q (q (w 0x242c480852f03d2 0xaa4181403b8762 0xeb611d85f683d3 0x1b5a1edc3630e1d) (w 0x10e634e85cd064a 0x174432181fb0dad 0x8ec147452f8c26 0xe7c1d18aa8949f)) (q (w 0x17540d7869698ef 0x222406a88fa9957 0x332a66bc3250656 0x1c72671c36106c6) (w 0x4146c54d018dd6 0x191414588689acb 0x350a6b6c42d087a 0x1a6c38e4d8b944e))) (q (q (w 0x365614586489b1b 0x15626cbc3e51591 0x338c6ac4d9997ee 0x24442e2857c9ab3) (w 0x10442844d9b8cc6 0x367e2968c6c9b3b 0x13826d0c1770ab5 0x156a6cec6e51b3a)) (q (w 0x22a4413817114fe 0x2444671843b19da 0x338e26085c50b9a 0x244433185ff1879) (w 0x17ac6c085c50b3e 0x104c48085af07c2 0x12dc2898917121e 0x102c1d4459f8d36))))) (q (q (q (q (w 0x36821ddc3bb19a6 0x30f619388890996 0x22246a9813918c9 0x241c1d884ef0a22) (w 0x319601d86e50982 0x366c676c43b1a11 0x31d44878a07103a 0x1a6c48085af0d8e)) (q (w 0xec37289070762 0x1f7428a80b49b03 0xebc51788550f96 0x31d401d4d9b8876) (w 0x14646a38cf09b43 0x366c42a8d450c6a 0x1f9421d85ff19da 0x1f743e58a07103a))) (q (q (w 0x130464c4cf1945e 0x34c42554c998dca 0x34fc2f18515082a 0x10b421786410bfa) (w 0x365c6b785711932 0x192c2098901121a 0x245c48284c10d36 0x351405a4415921e)) (q (w 0x241c3788c08816b 0x352a378ca2f0fba 0x10d421786f10a2a 0x244420a83af016a) (w 0x1f2c3ee880f19e2 0x28bc62287e51092 0x36046d0890f140e 0x242448b8c65120a)))) (q (q (q (w 0x192c35888c511fe 0x130448383b10076 0x21546138910816b 0xec434184c1120e) (w 0x105601d80b50db6 0x1bc62708d9d1b3d 0x105460481771b05 0x1304483890b1202)) (q (w 0x30dc17244158762 0x5dc1bf879b1572 0x335c192888911f6 0xc141658ccb0656) (w 0xd141238ce30da2 0x10542898c6d0e1a 0x1b6c34189070d36 0xec05a86f1120a))) (q (q (w 0x3454480890b0762 0x2d434186db1b42 0xec401d869b1202 0xbb462f88fa816b) (w 0x332c1948d1c85db 0x21a40fd8d1a882b 0x2ae6216843d0c92 0x2ed43728c750b3d)) (q (w 0x19ac14b82ec8b3f 0x17fc48883bb0afa 0xc1437b8da1121e 0x1b3c36b866d0d0a) (w 0x12dc25d80d10b3e 0x1a6c4858901176a 0x245c05a89070762 0x281c424803b0dca)))))) (q (q (q (q (q (w 0xec434d866285db 0x10621ddc03b0dca 0x332c2fe85dd1ada 0xeec33686870dee) (w 0x24342be83af0b2e 0x33b448885c50ba2 0x24042d78da1121e 0x245c483803b0762)) (q (w 0x1f2c5038849103a 0x241442d87fd145e 0x4bc65243bb85da 0x15f6590817911fa) (w 0x167e1d583af0fa5 0x19b437b860907e9 0x21546a284c70d9e 0x1a6c47f89090876))) (q (q (w 0x245c05a89070762 0x1f2c50388490fca 0xeec2cf85db145e 0xbb601d82ed120a) (w 0x7ec2ac83ad0829 0x17f43208643085a 0x1b3c36b866d0dee 0xec434d82ed1222)) (q (w 0x1b9448b80b5120e 0x281c42487e50076 0x2edc37b42ed8776 0xec401d869b0bfe) (w 0x281c4248917016a 0xbb6176890f0776 0x15542ac81650af9 0x1bdc37d85fd1572)))) (q (q (q (w 0x1b3c36b866d0d0e 0x21241dd82ed1222 0xec34d8a070fca 0x245c05a89070762) (w 0xdfa176c03b1aa6 0xc141a28d591506 0x18c40b88d98875b 0x1c2c29885fd1152)) (q (w 0x241c21d83ad0e1a 0x16bc3698c030db6 0x1a6c05a86830d9e 0xeb61d882ed0076) (w 0x35641ddc61f0e15 0xb2c4724415882a 0x1c2c6b68d8e8afb 0x28442ac8d150c26))) (q (q (w 0xeb448885c5082a 0x300c36d89071202 0xbb434186d30d9e 0xec401d869b016a) (w 0x1c341238d8e875b 0x1b4c1d6851318da 0xbb434186db1806 0xec401d869b016a)) (q (w 0x17e410b88fc816b 0x35cc4544217921e 0x159c0b2852705db 0xc141f389170ada) (w 0x2d446884f70da6 0xeb61d8803b0d36 0x17f42ff8571042d 0x21243fe86f70b2e))))) (q (q (q (q (w 0x24141d78a0710b6 0x1a1c66586e5096e 0x13dc34d83ad0cda 0x174c1f085af122e) (w 0x2d446885cb121a 0x34a210bc3b10076 0x2c8417943ad8af6 0x1b946398510882b)) (q (w 0xae406b8c5e8bbb 0x6c3b381c90e86 0xe3c2cb859d0b6a 0xb843d58773121a) (w 0xfe402687c10f86 0x24142cf8419083a 0x182c2ff890f0bba 0x1ff437b86fb0c12))) (q (q (w 0x28bc42d88490f96 0x23fc48486e5140e 0x18ac48b864b118a 0x1b5c18286cf0cda) (w 0x2d446884f7042e 0xae61d8803b0d36 0x15b40b2818b0829 0xae4216843f10d2)) (q (w 0xc14367866d122e 0x234427b82170dae 0xec401d869b016a 0xbb40bf80b4842f) (w 0x1b5c1828a8502ca 0x1a6c10b89110b9e 0x2d401d88d109ee 0xec6a989170762)))) (q (q (q (w 0xae62928566842f 0x85c34186cf07ce 0x2d4468869b09ee 0x57a01dc3b10076) (w 0x142205ac08502fa 0x322421342178c1a 0x17fc1bc863285c3 0xea2176c9111892)) (q (w 0xefc2d243b18c2a 0x494042815e87f3 0x5ac0ba88a910d2 0xb84481441582ca) (w 0x15542168c090076 0x13042cfca070fca 0xf7c1e545dd920e 0x319c55a47438846))) (q (q (w 0x1dce11f82208ecf 0x16bc2e28d091221 0x1b5c61e8d8a8f57 0x32240af47ab8f56) (w 0x5c466c47c182ca 0x1840a347c18f82 0x240c64f890480c3 0x124c42e41478076)) (q (w 0x1b5c1938d8a8f87 0x215613e87448fa7 0x1bdc3d982350cee 0x31242ff84410c66) (w 0x1f4c2d785c51222 0x131c26184cb1112 0x212446288ff1212 0x281c3f2881d0f56))))))) (q (q (q (q (q (q (w 0x171417647ab921e 0x105444487d30b5e 0xec48187ab1812 0xbb64878a07103a) (w 0x245a20accad0751 0x15dc2c08aff05da 0x244c4838901028e 0x2b5c66a41478bba)) (q (w 0x2eac33683a30dee 0x245c487890b0d9e 0x1eae433859685db 0xec48182ed0b5e) (w 0x1ff450388490ae6 0xbb6489890f10b6 0x1b7c5048d0b0751 0xbb657f82ec8fa7))) (q (q (w 0x219e226816f0ab1 0xbb2317c62f0705 0x1562176c90d0aee 0x1f94176842d0f82) (w 0xec4818147140e 0x240a0a3c5dd120e 0x2a2a176c03b0ece 0x2ab411047679642)) (q (w 0x109c6338059164e 0x1f062fd85f1047e 0x11642158a351629 0x59444489d51912) (w 0x18d42aa85590996 0x1c645038b3b0fca 0x1a7c482803b1206 0x234634e8911085a)))) (q (q (q (w 0x242c42285f10bfa 0x14ac28748e58e36 0x1e941bf8cdb1642 0xc140bc85590fde) (w 0xea448b87c30db2 0x115c309863910d2 0x10b420688e508be 0x240c48085f10f82)) (q (w 0x242c422871b0076 0x177648385dd028e 0x21a2472c5311a81 0x14c422c88a902de) (w 0x17fc48b85091412 0x240c485890111a2 0x10b42ac871b0076 0x243c4888a070fca))) (q (q (w 0x117c0bc886891a3 0xbb4216855911a2 0x1c6c2ee8a070fca 0x241c01d8903028e) (w 0xea430c8d10828f 0x68c3f442ed8dba 0x16421341a38fce 0x34645ef84fe8bbb)) (q (w 0xee421144ff8c26 0x113432f842691a3 0x17c42fe8c3b085a 0x38c444465f8b62) (w 0x38e26084db097a 0x12f444480031a49 0x38e26084db01c6 0x327c48b86df17bd))))) (q (q (q (q (w 0x27c41d486bb0cde 0x288c3f4863908a2 0x2a8421683e70aaa 0x16b42d781f901c6) (w 0x241c48583bf07f2 0x16044898147122a 0xec48189010aee 0x11f457f891681c7)) (q (w 0x243c4888a071092 0x68c64485569423 0x1c7436f89170cde 0xec48184271422) (w 0x38c59e8c971226 0x15dc0a38915120e 0x68e500855681c7 0x108c1e08ab714e1))) (q (q (w 0x125c01d89031812 0x1edc220876a9403 0x15cc05b8a009423 0x243442d882f0ffa) (w 0x155205bc913122a 0x1f9405b842d1a9a 0x179205bc915140e 0x6943008633045a)) (q (w 0x1b042cc87b103ce 0x111c22086710ce6 0x24244888c8f0b62 0x20742b988c511fe) (w 0x216c3fe8a071072 0x79e4868c45101e 0x1ea216fc2df0aa9 0x178c2f283fd009e)))) (q (q (q (w 0x16bc2db86410bfa 0x165c23a8479003e 0xeac2ce84ab095e 0x155421681e705be) (w 0x242405b8905167a 0xec48188c511fe 0x1f7450387e50ae6 0x203c42d87fd145e)) (q (w 0x243c48a890d188a 0x1dac3db401f9226 0x156450883b4816f 0x15dc071801e83cf) (w 0x302200fc147120e 0x197c48840e39a42 0xb7e486803b1206 0x1f0232fc42d0f81))) (q (q (w 0x280638d890b0afe 0x28463378a63122d 0x1dec2f88ce1122d 0x28440f8888909c6) (w 0x1f9c3f48ad313e2 0x2404500842d0aaa 0xb7c6a886ad11f6 0x244c0a389150d52)) (q (w 0x1c6c485857f120e 0x7c601d8903003e 0x156216fc27910a9 0x156232fc8c70cbe) (w 0x18c44138a7f1a42 0x1f042f8842d0bfa 0xec48189110b62 0x2434485857f0e36)))))) (q (q (q (q (w 0x19bc67347c18d52 0x29fc32f4827922a 0x240c48b882710a2 0x242c2bf871b0076) (w 0x136c44484c10ef6 0x51c48a81f10f82 0x7c600f89071226 0x166401188c703cd)) (q (w 0x242448887ff0b62 0x15cc24b803b11fe 0x216c3fe8a070fca 0x136c44484d109ae) (w 0x79e354890d01c6 0x197e2dc81c10b31 0x1dee2cc82dd0d79 0x1564216873f0c8d))) (q (q (w 0x1dec2d786b9118e 0x20e43f2879b0ca6 0x1ff40f384db1112 0x281c42d882f01c6) (w 0x23ec354890d0ae6 0x26c434473f8d5a 0x108c215845f00d6 0x17941fe8403045a)) (q (w 0x1d4c303803d0bc6 0x1edc3dd876b0eca 0x16641d58023076a 0x1cfc33986b30b2e) (w 0x134426d81e70cbe 0x1ff440780e309ae 0x281c42d8c450eb2 0x24340f8890f0ae6)))) (q (q (w 0x125c35686a911f6 0x240c46288ff1212 0x51c48a89070076 0x167a00fc01f1226) (w 0x241c0a3801f167a 0x1ec4419867c803f 0x38e68b801e8137 0x108a0a3c6db0e39)) (w 0x59467f41e787ce 0xb04244809a83e3 0x8b61f084228137 0x201c0f50975)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,599230685280065922371408085038),(28,3122240455364105195389349438561857214248787978),(29,6420043450085575999534),(48,56825896815999337094086801),(55,100949106390483070995275783),(77,2434178864865468838551823049048125),(90,113809990828177),(91,12064621030353373036610),(99,2454451367624186462040841685172271),(100,873791246241448070),(103,121508115734677),(110,16577724511),(113,609134205594348964570601078830),(118,9076626847212252610707),(130,8892357587952331268290),(131,76171514222288910174322900),(132,102264178589712),(136,14351864145614343323654),(148,102265118744710),(158,137453718954123),(160,927821796849270862),(162,121508719665298),(163,16980558067),(164,66498742218954119836795020),(172,693638465322098827),(200,80273610948643),(203,1378131176279400466),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,113945981302062516437450784),(210,14905419600110310195234),(211,87971266175115),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(228,10846928735012546469894),(237,819750800968704134),(238,14056995479007869206560),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(243,128106997817542),(244,9076640358011872919699),(248,9529729047),(261,247603725590029681966163705866),(262,1342130966025822218),(267,1135044561158889698),(272,837765199746654346),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(278,128107064975561),(311,13577348635934796931113),(328,131953275027600),(329,1802379),(335,13429788193594314162220),(336,282280554021248159845097685010),(343,3416435),(344,837769598330101906),(345,3187027),(346,1089973376486105234),(347,1089973376620322962),(348,139103322177744),(360,1013430876397346961),(367,15089945614031377539106),(368,7674777875450060718113),(374,5132063721132041249216388648206530),(377,316950433268979297891106881568),(378,123159664877663),(408,72846193301957053192437954),(409,3039601),(455,194621209395299),(458,14794739153262386675778),(470,9187573052624927908041),(472,72846525446943617089863874),(474,12027664488512367419398),(477,9335178535360469106861),(483,963883583378350214),(484,1035941177416278150),(485,8486466158589753491650),(486,1035945575865442438),(493,9335178530961013186717),(506,454634856505791655805331191643960242651202),(508,9076843046387410723023),(513,1108004270018846867),(522,42041906585665561145588307915515166914),(540,1121523315305275561),(553,8412670175645416308881),(573,111838108835827811588161620),(574,940873120095347694268727517276),(578,9298086821201158496334),(591,1035945575932084358),(594,977373487780929670),(596,135797739929686),(602,1116977929001156728),(610,122408203798455938494070850),(622,316931390621086864594985811982),(624,9187505488733838868674),(625,8412692696941886718105),(629,9187586561224451104966),(630,133605160050886),(639,626473226892798890700160311510),(642,614092616688564651547629764791),(661,1026942224498704541),(663,76473745677192017913512105),(665,9335079445721964413122),(670,9335079443521531822237),(677,3039591),(686,871548477452536442068228374545),(698,194620672491619),(699,2015467),(700,125903880405126),(702,76471531802160004332847150),(703,135804988711127),(704,133056612294850),(735,13282160193960348811304),(736,13282196222757367775272),(737,13282196226605859799080),(746,1080992019110232232),(747,1117020816129196200),(748,1117024664621220008),(750,114363102224523),(757,74357424381469331476250818),(769,1108004270018846873),(770,2596457949339663019897467078934560),(774,9298285045013624406237),(775,33615965075103633936962293803352315611877976113218),(776,139104597319868),(785,1135039063399416012),(786,1080994218401956012),(787,9298226494919463903404),(788,1135039063399170220),(791,792320314938308127222644801568),(806,16712032487),(810,1112506769597464715),(818,75567051312482144939860149),(830,13724918087124272185396),(831,7627107077052457967525339046019156),(832,13724936103172250435636),(841,1135043461982863540),(842,1117027414004367540),(843,1135041812513849524),(844,1135043461982617780),(888,76473745663674070997852354),(908,233105055793214),(921,14056995511447220584504),(922,871548477747684347247044329497),(923,14499438098204019736582),(924,3121521),(925,14647012050793696149510),(926,14315123789751604543522),(928,14942159955973048975366),(929,8486479672687237652674),(930,15089887040847405711394),(931,16779051104),(932,13892698193),(933,316946806048744553039025012768),(934,3547439),(935,16779018427),(936,3318025),(941,3514641),(942,3547409),(944,16778477661),(945,3547417),(947,343033539729587141693951679623265603928096),(948,14794739135668052885538),(949,14499591248083033849922),(950,237503102304318),(951,16779206839),(952,3186983),(953,1067455377946534026),(954,3186987),(955,12550668438),(958,1008891537944264800),(959,932341891634151559),(960,166584602312766),(962,9076838516396282732694),(963,3186995),(964,963869287847886934),(965,8633913992245169733770),(966,114852675792889122835365948),(967,8486322025257252348046),(968,136349642858551),(969,3547447),(970,3350841),(972,80273610948675),(978,3547457),(979,3187043),(980,2028448957264014187361744988487686),(981,13208805619304965660770),(982,14647165200672710262850),(983,3318099),(984,14942313105852063088706),(985,15052993570294320398402),(986,1112502365711941710),(988,819750797813686318),(990,80273610948709),(991,8412728729037776216258),(993,16443597013),(994,3023183),(996,3481935),(997,3514703),(998,8412728726288862822560),(1000,1035908187906162790),(1001,76473745632148872733720770),(1002,3383639),(1003,111225898279994891749154864),(1004,3449175),(1006,3514711),(1008,139105000005852),(1009,1089951383434608754),(1013,1121520017039089872),(1014,1080944184179867760),(1016,702641815480746012),(1017,1116972981198831736),(1020,113810192121991),(1021,316949224343254281396377288766),(1022,3449191),(1026,1108012517094400166),(1028,6774933939408913381472115136004175),(1030,118211392954503),(1031,3416427),(1032,3481963),(1036,13466573562360965169186),(1037,1053922586415644778),(1039,1126029114626662539),(1041,111225898334040836526440525),(1042,103915594293390),(1045,13208332681418425950255),(1046,16242229475),(1047,3449203),(1051,15705358563),(1053,3121529),(1054,3383667),(1055,127008023109774),(1058,136905775415523),(1059,135804988711095),(1061,74357424237336549335089320),(1062,9187586561223712907414),(1067,123159665295455),(1068,202868486029374),(1069,230906032537662),(1070,1925340),(1071,1802427),(1072,614085967227491239036241559584),(1075,871548477452536443168008413201),(1079,5111781311226121239412233716990152),(1091,684627416971264024),(1107,837771247530205330),(1124,96718788480622847085379616),(1126,132506722107441),(1127,2596457950851521356267744597360702),(1128,127007553347785),(1129,68915929865480813025755282),(1131,8265069166818728394847),(1133,113643491664804369251631160),(1134,1085491220020134095),(1135,1085489020191482032),(1136,16617155289764583561958767352223170594),(1138,16980590749),(1140,14056963983500848717912),(1142,609136019389154500300470665350),(1144,75566497644411818020651146),(1146,176480206962750),(1148,1134987379708313724),(1194,2048147),(1232,9335178533710799323306),(1258,95667176218673),(1259,100949475365906288218857546),(1260,196819561537603),(1261,196819561537571),(1262,1026942225639678146),(1263,13893181582),(1264,3383655),(1265,255044362110371238552971591702),(1266,9150621011627119288416),(1267,9150621011629736509529),(1268,4722789855323505426464),(1269,9150666047626010296409),(1270,113813211979918),(1271,15975456862673394073632),(1272,3449209),(1273,3088705),(1274,3088753),(1275,36574286196931022402813969),(1276,11806425166162566578193),(1277,1094503917638443206),(1278,3383599),(1279,12215238719),(1281,2454451367624149564049094705676313),(1282,13872496542763753201752),(1283,227057741840446),(1284,1139536064882999490),(1285,435603471565315064417894016839432060469280),(1286,111225898334040836526432333),(1287,38690090862203211029659704),(1289,38689205319405182097276960),(1290,36574286196931022469922886),(1291,8855473062466563088465),(1292,3481959),(1293,1914086473058533414),(1294,13208413754460270772294),(1295,9335178535360469491932),(1296,137454793089219),(1297,614092617278932528298211213510),(1298,136352528539703),(1299,1121523315976634537),(1300,1058448728514674830),(1301,91277699689437103546294314),(1302,96718788444594050133516320),(1303,235304079048766),(1304,13892698183),(1305,10738622606),(1307,106389641527148872540037137),(1308,135254427492505),(1309,132506990739537),(1310,12483739711),(1311,16779018387),(1312,12483674175),(1313,15975456862673662509088),(1314,911162559004888571988586995760),(1315,8356652372349728772538716555444256),(1316,123705125642382),(1317,118209782169742),(1318,1396182408629731366),(1319,797232803033186448),(1320,1108003715900629127),(1321,316946806196426614562297086022),(1322,309521583996834513706021339174),(1323,72846267160992591470190726),(1324,316950433158366405036788400176),(1325,1139543212648366288),(1326,9076843046387410460847),(1327,9187586561773468582041),(1328,9335178538109584171186),(1329,1139548160853369058),(1330,1013424278857842841),(1331,2596388618048186536242782853857312),(1332,1085491219751624864),(1333,16779108567),(1334,123709487784078),(1335,118208238665881),(1337,113811198836890),(1338,963850593868234838),(1339,1013428123927216264),(1340,100065155334207),(1341,9297816617319285096494),(1342,6715272446999947296814),(1343,3514721),(1344,2892097),(1346,1085491219751575712),(1347,2744623),(1348,3449143),(1350,14056995479007869141024),(1351,15033909377),(1352,138553498542176),(1353,10537361542),(1354,1008886590141939808),(1355,316931390621122897790588157974),(1356,102264380407942),(1357,2028448957264014187371642338213922),(1358,113809252540462),(1359,76472970819351584162988192),(1361,76472970819346635487969433),(1362,3481903),(1363,38689906390261073732845630),(1364,1013422079767593006),(1365,9335178535909889581244),(1366,16778748051),(1367,16778535055),(1368,8412728724089973891266),(1369,64080595611984007657504902),(1373,36574286084318489246892064),(1374,316931390473544438852371087382),(1375,11843088949288445984790),(1376,968375087236792470),(1377,16980590817),(1378,2072801),(1379,819735405792378934),(1380,9298244509318174605513),(1381,38689094494803559316766734),(1382,1139548159980667074),(1383,9150593984536427307062),(1384,2892119),(1385,3416445),(1386,1117015865104793657),(1387,9298244509318241714380),(1388,113810192154763),(1389,113811266068650),(1390,14315123807345938333762),(1391,139105000005820),(1392,96218006110347),(1393,87971266240659),(1394,102815075868819),(1395,1139547611231617208),(1396,13023977810880134250528),(1397,12550586510),(1398,123159665131615),(1399,78624410157102),(1400,7932924192900087103622),(1401,96217603424395),(1402,102816082477195),(1403,135254360219798),(1404,102264984387718),(1405,113811198787734),(1406,76473782584193713530749106),(1407,2072822),(1408,316931390621086864594717376526),(1409,10738647187),(1410,1126023615927820442),(1411,38689205319407381120532512),(1412,3383631),(1413,2892111),(1414,2596388618048038926270742678208526),(1415,1896072624640409638),(1416,1139547611231748312),(1417,136355549806721),(1418,1035945575462789254),(1419,41875712499088505114450993302169042982),(1420,1044962120432017583),(1421,114363102257291),(1422,38690238337059014033276957),(1423,842269348726947979),(1424,1135002774078464046),(1425,135255433961638),(1426,13208413754460270542886),(1427,783706608773414958),(1428,8634085096041432768608),(1429,137455464243429),(1430,842269899086741643),(1431,932347939015483531),(1432,596757225119620152176533700742),(1433,74962293209726508034556072),(1434,136905708314808),(1435,9076640358562769608851),(1436,132505715417264),(1437,3481969),(1438,9150548926544216793134),(1439,1135039063399211180),(1440,1080987070167130256),(1441,86321998798998),(1442,113260100329567),(1443,1040445877024571527),(1444,10537320590),(1445,113810661818503),(1446,123159128260703),(1447,123155369803872),(1448,96718788214907169998635025),(1449,2023578),(1450,131953073455153),(1451,788221204657979531),(1452,118208037339289),(1453,96218677321870),(1454,15200693644016407478328),(1455,833263249520951440),(1456,113643749955250747422998553),(1457,118761685803158),(1458,2048187),(1459,9187586568370404130969),(1460,1135037413930401964),(1461,135804115370086),(1462,106389641527148872540094481),(1463,1126002723596443802),(1464,8633913992245169840270),(1465,15200693611577861406752),(1466,9076843046387410460841),(1467,131951059410991),(1468,123709555318944),(1469,2028404384168011861222355525255174),(1470,2170465435547780508135207559380998),(1471,16980590797),(1472,114852675792884724251983932),(1473,9224398981278901854402),(1474,137454054678689),(1475,135254359990407),(1476,1990810),(1477,111225898334040836727767088),(1478,9076811515691722350742),(1479,1108009217820934294),(1480,1135011022027169948),(1481,8412728729037977485506),(1482,8412710712439907877058),(1483,13960339631),(1484,118211460325577),(1485,1080963428250878096),(1486,74962293209726508034818248),(1487,8412728726839155589314),(1488,1108003719725891719),(1489,123709823778973),(1490,9187505493132019597506),(1491,68917073721253115616313494),(1492,2023644),(1493,623997044508990752148858536148),(1494,1026944424931295426),(1495,2015419),(1496,113643749955257344492765209),(1497,1108004270019043529),(1498,1990876),(1500,616568497505117774933978185928),(1501,616568497357435705712513777803),(1502,129204361674891),(1503,16778616971),(1504,1597595),(1505,2048195),(1506,2056387),(1507,195),(1508,13893157039),(1509,132506252337350),(1510,1035929630799093894),(1511,609136019315345003808002588806),(1512,74357424232830200660017286),(1513,9150598488137598763160),(1514,125908444364895),(1515,7896134285344537362527),(1516,8966176068551893532811),(1517,123709823721632),(1518,139103322054816),(1519,1139548160517677269),(1520,117661570195551),(1521,68917073748280211475595359),(1522,1053959974374162527),(1523,963883579619401744),(1524,963883581632667694),(1525,1080981572138434655),(1526,9224493558521417900226),(1527,123705394077835),(1528,977398780709625990),(1529,240188780772721977534689181728),(1530,1108019114164265114),(1531,3023201),(1532,133605160050838),(1533,316941969755201819257287737366),(1534,123707608735891),(1535,137454054252698),(1536,1121523315976364201),(1537,1121531563521802409),(1538,9076626847213997441171),(1539,316950433453550339013697060920),(1540,38689205319407381657403424),(1541,1121531562246725782),(1542,9335178535359059828909),(1543,11806479191216153165853),(1544,13356005721448725102666),(1545,1121528813870252208),(1546,1925307),(1547,1121530463204991160),(1548,8412728726838417309849),(1549,132505111232617),(1550,62480206769714182362099314979279994905),(1551,76171219020335037466517712),(1552,16778748061),(1553,15772475607),(1554,16308986039),(1556,127008023109782),(1557,114363102093451),(1558,1139548160450642125),(1559,114363102445713),(1560,84122707042446),(1561,13960339601),(1562,10738704526),(1564,316941969755170293510409076768),(1567,111225898279994892219064399),(1568,871548476862227118711013711904),(1569,871548477747684348347361263641),(1570,228707009282110),(1571,316950432568012044583183843357),(1572,39881586388236554587642826637753942062),(1573,209465555796030),(1574,38690238436163497690366014),(1575,15200693646216236204092),(1576,9076843046387410591879),(1577,609136625549358436973670891714),(1578,75264709168105747360973009),(1579,123709823844505),(1580,9076838540037728813191),(1581,2596448045819939095722619451408464),(1582,10335928353),(1583,38689094494807957900247062),(1584,13577744960948678787176),(1585,135254427492487),(1587,13960339591),(1588,16510771435),(1589,1121530463808970968),(1590,1139547611231781084),(1591,4612109390880442679325),(1592,132506252337287),(1595,123709353738286),(1596,8855486620552901755047),(1597,11678212159),(1598,623997346814250652546813935828),(1599,72846193360509896198996128),(1600,10257078785413855985670),(1601,13023977843319485825112),(1602,7302553858654636807934968194465862),(1603,616568496988541378627886448834),(1605,1040450275608019079),(1606,16778748043),(1608,16779059413),(1609,1139544862452711637),(1610,123709354016928),(1613,626471413319579506172942155970),(1614,16778928333),(1615,1108012516423426255),(1616,1121528814205984976),(1617,309521584107429387212148678681),(1619,96718788214906620309930009),(1620,74961702828338959242297505),(1621,623995835435588178280642674888),(1623,123617277192007761833295906),(1624,6490995047542363553297758719295534),(1625,9187573055923462799573),(1626,990879889489035403),(1627,124806851911818),(1628,4192975698800628496909175948799931176655896608),(1629,15680308985535077679152),(1630,123708816728209),(1631,1053937981860438159),(1632,316950433269073898773391310896),(1633,4722789855323236991008),(1634,316949223900419811094124953632),(1635,4888645085047460803088564261158944),(1636,9335160519312289751241),(1637,810743601982406702),(1638,1108012508973162535),(1639,87971266150423),(1640,1108019111345447059),(1641,623997044324487282064988283088),(1646,1108012516355784839),(1647,9187573055923462873301),(1650,824254399454986286),(1652,16712032471),(1653,9298285045013624406220),(1655,873790146729861258),(1657,16779108535),(1658,2271889873848535090615370251567138),(1659,87970997739655),(1660,13893156879),(1661,100616052523143),(1662,75264524651118265860980930),(1664,16510705851),(1665,20771479616325677961960456857401491490),(1666,10738679831),(1667,38689795678274732618809406),(1670,316946806048744553038756577312),(1671,9335178535909889638581),(1672,76473782579687914410311892),(1673,544757697290793403921059741836),(1675,2015475),(1676,1139543212648243401),(1679,15200693611577592905760),(1681,9224430486133851529355),(1683,74357867184401241324699842),(1685,132506990485703),(1686,132506990485680),(1687,1108004270018969753),(1689,76171477315286115515400404),(1690,1107986675685089427),(1691,2072796),(1692,12322848430735546228806),(1693,67963555842068352477073370509482319890),(1694,846853145309238579751365017670),(1696,16779018397),(1697,74357498236005666428141736),(1698,871548477895258300936702566480),(1700,13318999609771288756258),(1703,1925213),(1706,1108012516356055175),(1707,1630361895557636173),(1709,1108012516423426249),(1710,16779206871),(1711,72846193360509895997669536),(1712,76171219020326789786992841),(1713,16779206887),(1714,596758131887771846590951170242),(1715,13761721467540317995042),(1716,15772426445),(1717,1108004270019059913),(1719,609136625549358438623475253442),(1720,16779256039),(1722,8117351087493352235054),(1723,139104396075234),(1724,9187505488733100589209),(1725,16980344986),(1726,74357866968201516813566098),(1727,74357867170865150453497991),(1730,5111783788617762967106087487774936),(1731,623997044361412295409798979800),(1732,623997044508990757096660861129),(1734,16779256051),(1736,9335178538107838881973),(1737,623997044508990749949029916873),(1738,8892393620597372199057),(1739,9298244509318174679241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404526,get4 s2404526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e37e809b0ded 0xcc20f3c3e103cd 0x173c56b433188a2 0xf2a2cfc3a908ae) (w 0x2f7c1d44607873a 0x191a32fc6131a32 0xf7c211467383f6 0x1d4e07382fe8e7f)) (q (w 0x2e623acc45f185d 0x115c211476588ae 0x1ede3dc86c08ef7 0x10a40f883ab095d) (w 0x1f5453f8557010a 0x1ee436088391086 0x240c216844d10d2 0x2cf448286a70076))) (q (q (w 0x243448885b10d4a 0x7c634d89150d46 0x15543f489f10f6d 0x1a9c48885b103e2) (w 0x1a9459e86a3121a 0x30220f8c69b122a 0x1ede34d86a5167a 0x5e4434845f05c1)) (q (w 0x7c07181f10f6e 0x7e483803b1206 0x156a071c7b11065 0x13242ad41f197ee) (w 0x7c2898d7485c3 0x31623dbc907122e 0xeac21247b983b2 0x1f063548c9e8f77)))) (q (q (q (w 0x1ffe2d283eb1445 0x3442413cc830ab5 0x1b5a419c3a30c3a 0x214634e85cd0656) (w 0x1eda275c3b909d5 0x7e00f85131a6e 0x1d123dbc1331539 0x18bc3604855862e)) (q (w 0x29fc4f8879b0ab6 0x18be517885b140e 0x18da463c8d10751 0x11345b688fb97ee) (w 0x138e2718d2e9403 0x2aea508c11f02b5 0x2ac45d14a358cde 0xec481801f18ee))) (q (q (w 0x572538c9011216 0x149c5384a8381e2 0x1edc2854a71803e 0x2ac45cf8523084e) (w 0xec481801f18ee 0x2aa2545c9011216 0x2ac42918aa18e7e 0xec481801f18ee)) (q (w 0x32c255ac9011216 0x7c3b687a5030a 0x2ad42b5891114e2 0x240c00f8c771562) (w 0x2ad6480890b0076 0x242c63b8ab11541 0x7cc1474aa19202 0x191c2d386210146))))) (q (q (q (q (w 0x148c2b585c50c82 0x160438d8ca9084e 0xf2c6b4856b0a12 0x2ad4550839d0a46) (w 0x7c63b8ab11516 0x2404485803b1206 0x2ac45cc4a8b8c96 0x242c01d890318ee)) (q (w 0x7c2918aa91202 0x85e37482169543 0x1bb421387b70681 0xd142f288fd040a) (w 0x243c62485ff0ae6 0x20b4622880f042e 0x2444289864b121a 0x242c63b8ab10ace))) (q (q (w 0x7c01d89031202 0x2aa446889171516 0x2ac454585670a46 0x240c480890b18ee) (w 0x1d9a55ac01f0076 0x190432385fd04d2 0x32e23b3c9170b9e 0x213c0c187a513e2)) (q (w 0x34ac2fe86f710a6 0x242c63b8ab10846 0x245433781651202 0x2ad455089050ece) (w 0x59428985231552 0x2ac4545856d0ace 0xec481801f18ee 0x245c53889011216)))) (q (q (q (w 0x109c3db85108ecf 0x24044858c771562 0xec481801f0dca 0xbb201dc7671226) (w 0x2b1401d42ed8a66 0x1a3c369401f803e 0x1d9e24983a88077 0x1ede38489dd0d9d)) (q (w 0x15b42b584f70a65 0xea4208864090a7 0x2a2e398801e94e3 0x7c3928ac5122d) (w 0x2e9200fca8b120e 0x1b1c3204a8b889e 0x57a550c61d0e12 0x2ad603b8aa9826e))) (q (q (w 0xad255bc48f0d2d 0x2ae617e830101e2 0x33025d1c51d0c09 0x39c0b04bb78e2a) (w 0x2fde1c7859697bf 0x194c23b82db032d 0x1fdc3c385750ca2 0x65e68187450e7a)) (q (w 0x1bea16dc6e31ac5 0x1cce38a866f0e66 0x65a3c3c08502c1 0xd4c1a885bd0b76) (w 0x1bdc35f86bb140a 0x1c5433786fb08fa 0x1f9c56987e5107a 0x1b5a0cbc7e913e2)))))) (q (q (q (q (q (w 0xf0425e43518d42 0x1cf43ba820c86a7 0x309e09b85108eeb 0x93a61bc1391231) (w 0xc6c4974c3b840a 0x31260158a50987b 0x28f262cc05b0339 0xc6c5334c658272)) (q (w 0xd241bf4a6789b6 0x14d41d44c73862e 0x101c14f4c758a72 0x9ac13681a498ef) (w 0x440068ac69907 0x992644c007124a 0xa0c131407f80fe 0x4cc06f8162991f))) (q (q (w 0x3266046842a992f 0x327e5ad81e104cd 0x99a652c2c50e19 0x12345c94ca9806a) (w 0x32b6099850a9727 0x32c62788d651749 0x287a65cc28904c9 0x73c2d34cc18dba)) (q (w 0x335e36e871c99ab 0x3366091817f02bd 0x143266dc0950851 0x1f545ae4ce18ac2) (w 0x38e071867e99c7 0x331233fc9251911 0x782644c2730b62 0x7e40f04cc58b46)))) (q (q (q (w 0xd04061833c99cf 0x33c6120864499db 0xc3456a84ef1129 0x2b3636f8acc89df) (w 0x1b3a56ac6e50cd5 0x32ac5dc4cff9b0a 0xccc3184bab9756 0x32ae2fe85e48667)) (q (w 0x18d2684c54b0ca1 0xac0cf4d0b8bfa 0xa0c5994d118182 0x152c3294d15835a) (w 0x32363768c8c8a97 0x3cc68cc13302c5 0x1c4c1868a969a37 0xb141b54a978e2e))) (q (q (w 0xdae1868abc858b 0x1d1a55ecabf0705 0x67a3a3c93b0dda 0xcc5e44abf8182) (w 0x7840d682269a3b 0xac2690c78b193e 0xac633586630592 0x348664f805b1a41)) (q (w 0xf22581c0f31605 0x12fc25d83c987be 0x198c164866a9a4b 0x1c5c389836a9a53) (w 0x34be376851086d7 0x34fe49b8d318272 0x235a6a3c7470a8a 0x24da46bc1370266))))) (q (q (q (q (w 0x1d1c2a285110dda 0x35360ea83009a97 0x11cc6a8c40b0a15 0x160405385a70c7e) (w 0x75437486e504ca 0x2e5c1ee8b150a22 0x3ec07b89531792 0x57c3a3854301ba)) (q (w 0x354e6a3809502c6 0x254133821915d9 0x24fc2954d599a8e 0x3a42858d65831e) (w 0x99c05382191ab2 0x2540b1815f04ca 0x2f245cb83dd001e 0x29544a24d599a8e))) (q (q (w 0x25044a1894b1292 0x1b7c3138cff0c86 0x87410882550362 0x7842888c8d0a16) (w 0xefc2598c9f19ce 0xeac04a81631712 0x6ec5e48b97085a 0x35b63768aec94ab)) (q (w 0x356452a8d738a22 0x29566a98d4701ba 0x14426a9cd2f1271 0x66c1334d598dbe) (w 0xe445e44d75833a 0x35cc68d8d749b03 0x351c6c0809514aa 0x351c04a81631a3a)))) (q (q (q (w 0x34745d082f514ab 0x295409b81331aea 0x351c6c0809501ba 0x34761868abc94ab) (w 0x16942d681f903b5 0x23b64768ac083b7 0x27e2277c4ef1241 0x4dc3be4d4782e6)) (q (w 0x35ce0488cfa8efb 0x2942667c06b199d 0x215c06e88d702ae 0x17ec3b985f082af) (w 0x55e0ab85108ee7 0x55c42bc0911531 0x144409c81370266 0x235e079815c82af))) (q (q (w 0x294644980f3110d 0x5826c1c3bf0b59 0xbd40af4d8582ae 0x4e454c42f582ae) (w 0x309c6c7c15f1b17 0x362c2884d9981f2 0x36146cc82f49b37 0x35b40abc95502ae)) (q (w 0x1bb4045885685eb 0x24dc0ab82f51606 0x55c37687470a8a 0x4dc07c8d8e82af) (w 0x2c0c0ab815f02c2 0x1b94158415785ea 0x1d1e09b8af885eb 0xad417f48578272))))))) (q (q (q (q (q (q (w 0x35f40ef81af03ea 0x295413989069adb 0x7140df8b7a9b0b 0xd3c5468b80837f) (w 0x19462b98650838b 0x215a546c27510d9 0x55c06e81511742 0x1c5c3898abc96f7)) (q (w 0x70c6c2815702ca 0x241c5bd8a4b1242 0x225418680d114aa 0x2dec525892101d2) (w 0x144255ecb7b02c6 0x2dc1da4d8596f6 0x182c31a40b78712 0x1e843a08b3b034a))) (q (q (w 0xa6414e81c70382 0xc3468e89f91226 0x12413f8b8906d6 0x242447f88c5164e) (w 0xe260b287170e26 0xe240e182751a39 0x295438b8713089a 0x3cc068815702ca)) (q (w 0x9cc68e438981f2 0x1c5c38983b58386 0x87c4874d8f82ca 0x2b4c3768b810686) (w 0x303c14b879d11fa 0x22a4590830d152e 0x363c4348b2702fa 0x295438b87130712)))) (q (q (q (w 0x3cc068815702ca 0x1ba42fc438981f2 0x1bf4102889d0bfa 0x27f4569824d1702) (w 0x9cc1c0879b0f3a 0x81414b89e28bf3 0x22343768341067e 0x1c4c13985f9068a)) (q (w 0x2e2441681c30e2e 0x59452a83891112 0x3a4068859502ae 0x17e6289850a8713) (w 0x2dec0b18abd0712 0x243e20584728713 0x1c4c48b83b51149 0x55c0b28a550e2e))) (q (q (w 0x2dec0b180e901a2 0x323448c43898712 0xe2407980f9158e 0x2dec0b18b7b1496) (w 0xe245bd8d588713 0x31e13a80c68713 0x26a21dac74d0499 0x278e2c6858f07f2)) (q (w 0x20fc3e88c8d1281 0xe240b18d1b01f2 0x9cc653438996f6 0x1bb41c48944957b) (w 0x1b4c4a443899b0a 0x29fc1738735060a 0x167440188010f26 0x25044a389430ae6))))) (q (q (q (q (w 0x1c4c52b84931276 0x55c0b280dd0e2e 0x1cd621683ab0a26 0x88c2a0814300b9) (w 0x55c52a81b5074e 0xe2439a888c8287 0x3e441f80e901a2 0x1b9437680dd0aee)) (q (w 0x361421584270966 0x2464111cb7b0a16 0x109c20581431496 0x3742bb86ed0dbe) (w 0x50e6c28b7b0a16 0x246447e81c31281 0x2954525883f0286 0x50e5bd8d850dda))) (q (q (w 0x15e43e881c30445 0x20fc0a18b27158e 0x2dec52580f301f2 0x3ce5bd816314aa) (w 0x2d3a0a1cb871af9 0x88e0798163168a 0x55c1c4c1510a21 0x1bb45a642238446)) (q (w 0xf22079c0f30446 0x88e25f84bb005e 0x15066b6802d1af9 0x1cd6016802f0b59) (w 0xd0252bc66f0d79 0x54c6a54b458dda 0x2aba5a6c15701e6 0x2abc0794b7b8dd2)))) (q (q (q (w 0x1bb454c4ca782ae 0x361632289449a97 0x1d34128826904ea 0x15cc208859d1006) (w 0x250c08489470752 0x1ac38b81c3127e 0x55c079815515ee 0x1bb45a6841301ba)) (q (w 0x1bb452a88fd0dca 0x142c24686ed1282 0x10841db83ab02a6 0x37425d8b4d097e) (w 0x10860ab80f302aa 0x108621086ed1231 0x108418081131ac9 0x142c25f84bb076e))) (q (q (w 0x55457b81530dda 0x2d3404280dd02ae 0x12ea210cca701e6 0x1ba42104d65891a) (w 0x55c0aa8c29194e 0x422210c0f3169a 0x1e0c53f893b0aba 0x130428984130e26)) (q (w 0x359459889450976 0x7e425f81f30a16 0x1bb461481df0362 0x54c04884210a22) (w 0x3cc5a680dd02aa 0x157652a815702ca 0x241c434844d162d 0x2d544a2855d04a2)))))) (q (q (q (q (q (w 0x7cc59886970da2 0xa940d881f503f2 0x77c6b283ab11da 0x30a428584bf03c6) (w 0x1bb437486e50dbe 0x10840dd819b0a22 0x2d3404580850122 0x1ac0a9815515ee)) (q (w 0x295406e871701e6 0x1a0c33140dd82ae 0x55e36f88e481e7 0x78e07b80f114e9) (w 0xd0a210c20500b9 0x1e6c14b89fd1876 0x1c5c3898abd06d6 0x2c07f455d84e6))) (q (q (w 0x1ba428847838006 0xbf407b8abe91cb 0x34c45764a558602 0x17142d340dd81ba) (w 0x2c5e0dd824c95db 0x306a598c4571629 0x35468e4b4d885a 0x306e0b987170e26)) (q (w 0xec25a3c091168d 0x2a2c2b543b19672 0x2d8261dc0dd0ad2 0xf8458a4b618e26) (w 0x35961ef8b14994f 0x236a6c7c1d504cd 0xc6c267838313e6 0x19026ccc7170e26)))) (q (q (q (w 0x1a8438e4d9d8b9e 0x3ce34d80f29b3f 0x18da6d0c43b10e1 0x185c2f94da3887e) (w 0x369e39789cc9b4b 0x1f8a61fc72d187d 0x36a64d8800d000e 0x24fc00680071531)) (q (w 0x36b604781609b57 0x4cc5714daf81ca 0x10b421f8d849b63 0x6740cd825e9b0b) (w 0x36ce0dc800d000e 0x98c12f805719dd 0x36d60088daa99df 0x36ca6dbcced19dd))) (q (q (w 0x36dc1a04db38022 0x36e62068b689b6f 0x5826ddc6430c8e 0x28e26deca390226) (w 0x1afa1e4c4bf0792 0x43c06241a38346 0x20141e340c59b62 0xc0c0618a82821f)) (q (w 0x37062bd85ac9b7f 0x97a6e1c2450bed 0x33da6e2c1fb03ea 0x30c2884dc78302) (w 0x2aae55586949b93 0xebc2d78b191281 0x27c420e86c10756 0x156c3f287e91612))))) (q (q (q (q (w 0x24dc21e89390992 0x254436893b1472 0x6040c1811300d6 0x1c540ae816302ca) (w 0xc9c4a483050e2e 0x84c3c54dcb9482 0xaa46e54dcd84ce 0x3452062c0c505de)) (q (w 0x23c0b142ef8c3e 0x16bc58c87d09b97 0x107436083ab075e 0x1f943f48b0913e2) (w 0x2a5421e84c90ab6 0x2bc40b2818314ea 0x5043f9801502ba 0x23c0448083153a))) (q (q (w 0x1c5c38a816300d6 0x314193836f060a 0x1b042d785aa9b9f 0x2cf42ad87e913e2) (w 0x1c5c38a86ab1916 0xebc5864c8b922a 0x1c5c38a8905167a 0x374435684bc9ba3)) (q (w 0xb40178c8b121a 0x1bb42874c8b80d6 0x374435683c89ba7 0x10f40b2806b121a) (w 0x2a744818183120e 0xf260ae818110d2 0x147448b86e10a1d 0x1e3453d4dd18a26)))) (q (q (q (w 0xaac1a2857d1226 0x245438a83430682 0x29045938215064e 0xc8c1b7831f1996) (w 0x1bac3738d268afb 0x2cf436085af0afa 0x27c420e88090756 0x1f9c3f48b0915a6)) (q (w 0x1aac6e885590fca 0x241c21e8c8b0792 0x60c08988a910d2 0x5740b2817b0302) (w 0x290418287170e2a 0x1ac19389151202 0xdbc0628a9d1206 0x2462062c1631b9e))) (q (q (w 0x3161b680c51a5e 0x37c0868a7d02bd 0xdbc06280e701ca 0x44e63280c586da) (w 0x25fa1e4caab0d25 0x99a2bec43d089a 0x362a349c11303a6 0x60c0b047e78266)) (q (w 0x31434988568fd3 0x362c09980c48d27 0x314349808f0112 0x29ee6aa82228d27) (w 0x29f607386ad1b79 0x1a4e062869318f5 0x2a76098893f0021 0x2a7654e81391b55)))))))) (q (q (q (q (q (q (q (w 0x992555c1390189 0x29040e98c65811e 0xc8c54e823b1556 0x1a4c0628113063e) (w 0x31402d8af89557 0x2c9a57ccaab0d26 0x2aac57c8131041e 0xc8c18f836f153a)) (q (w 0x314349805b0226 0x3ec0998af0818b 0x2db46d0855a8227 0x22b2349c7170e2a) (w 0x44a54ec88d02d6 0x4143234113826e 0x137c17685809557 0x19bc49d85a71296))) (q (q (w 0x1b0435f86930b5e 0x1f1c58489f10fca 0x1c5c38a843f083a 0x251c4368937127e) (w 0x2aaa349c9490982 0x137c19a81fb0406 0x1c5421e8b0c8f8f 0x1a4c4a24af98e2e)) (q (w 0x2be449d84e70f8e 0x12fc26083df0756 0xc0c16182ad0976 0x2bdc062830503aa) (w 0x5740b2806b0d5a 0x25449b893f01f6 0x88c525808310da 0x22457880950d5a)))) (q (q (q (w 0x1a4e07d81131496 0x3ec3e3c6ad0975 0x2db62268a02961b 0x3552349c6931481) (w 0xb0c1814c8b8d5a 0x314520833503a6 0x7d46328a409a4f 0x1ab46938d5583f6)) (q (w 0x2db2693c69301f6 0x241c4888b6d82ea 0x24544448869121a 0x12ec36586629b17) (w 0x23c6e68daa8d97 0x349c1908a4103a6 0x1a4c00180051aaa 0x349e30986428d27))) (q (q (w 0x235a0a3c6a5028d 0x103c0a748d7823e 0x89a6aac5390ad6 0x1a4c51e4da180b6) (w 0x20c04480148d27 0x3e46e54dbd811e 0x373e07d8af09b97 0x375635681d30605)) (q (w 0x332a349cd310d25 0x4e45a24ccb86de 0x375e0178162968b 0x375a6ecc09702c5) (w 0x12144c04dd781f2 0x376e33789c2890b 0x3776441866f10fd 0x377e38b87150345))))) (q (q (q (q (w 0x4d40af80590681 0x378e37582249bc3 0x34460af8d11067d 0x249a6f2c6830e15) (w 0x1bb45564de78ae6 0x34466f08d10955b 0xce638e833904cd 0x992312c4110c49)) (q (w 0xebc57c4de183ea 0x37ae1b6867e9bd3 0x189638586250e19 0x37b623184690751) (w 0x37be015803104c9 0x17dc2fa86e31059 0x36961098da48beb 0x1b4436983eb18f1))) (q (q (w 0xe7c63c86d69be3 0x31e66f88697091e 0x7ac15e840511c1 0x1be437b8631046a) (w 0xf20f5c7210c66 0x69200bc3d9002e 0x27c11880170ea2 0xe8c2374017813a)) (q (w 0x2760fd8642807b 0x89a118c43b0ab1 0x37141ecc26500b2 0x1d460fd81f5035a) (w 0x9cc470c5b10c65 0xe5c0828ac89be7 0x343c50f4ac9873e 0x28243874a1f8c26)))) (q (q (q (w 0x37d62e286429a1f 0x159a642c49b1909 0xc941a84df7820a 0x37ee309870a9bf3) (w 0xea231cc6390e11 0x9a44f74dfd88d6 0x4be0978dd293df 0x341a684cd090b2d)) (q (w 0x1c32683c7210bfe 0xfac2ec4dd386c2 0x38062e685a69bff 0xda2543ca8704a1) (w 0x2a421b3c3670366 0xd8c38843698e62 0x1b6c57e4a918a7a 0x1cc41868cc295fb))) (q (q (w 0x286c38c4e0382ee 0x2cf44834a1b8ae6 0x2524267888c967b 0x222c35688929c0b) (w 0x38261f385d89c0f 0x382e44384cf0fe5 0x2952706c1331505 0x133c44a4e0f8336)) (q (w 0x132c4d14e118992 0x224a708ce111146 0x36fa709c98709b6 0xf9c3b34dbf81e2) (w 0x1d9e2b68b790ad2 0x58a70ac0fb0975 0x173c5d64e17826e 0x386e0a9850a9c33)))))) (q (q (q (q (q (w 0x38761cf83a308e1 0x387e09981370335 0x38467088e131325 0x384e44884cb12e5) (w 0x29d2710c2c905f9 0x148c2854e2395e2 0x12dc1f085ea9c4b 0x99402c825e9c4f)) (q (w 0xe7460c8a849c53 0x1b4424783b09c57 0x9921d8c6d71b76 0x388a0fcc1ff03f2) (w 0x292c09a8e2d8262 0x17446dd4e2f81f6 0x379636d8de49c63 0x1c6c0b1825b0685))) (q (q (w 0x96e07882a905fe 0x2fea596c0891659 0x14043674e33875e 0xe842c983a70b1e) (w 0x66c6c081409c6b 0xd0410c8abe9c6f 0x2e7c2b64e39867e 0x38f62728b929c77)) (q (w 0x249448d8547123e 0xe4c2c0491b81ba 0x21162c688448b03 0x15fa423c58d108d) (w 0x1644313457f8b1a 0xfe635483f88c4f 0x13aa6c8c6e11b21 0x3ec0f144eb8d3a)))) (q (q (q (w 0x331601a8cc483c7 0x324a57ec69b15f9 0x1bac69146898d12 0x100e35684029927) (w 0x2e2a616c6e91859 0x1a946944b8b8e42 0x234e00888d29a47 0x3672079c6db01e5)) (q (w 0x1c7c3c64d2988ae 0x2e063908b808f1b 0xbba6e3c0e51b8d 0x1b7450f42ef836a) (w 0x375607e8dd4943f 0x36226a2c5431a89 0x1a945d94d898742 0x31ce38f8c729767))) (q (q (w 0x8c217ac6a505e9 0x1c9c6f942318e5a 0x31f65958c7c9be7 0x33aa643c69f190d) (w 0x1b7427f4ceb8dd2 0x197e36e865e89ff 0x23b26bfc0051afd 0xdb455e48ed8d5a)) (q (w 0x1d9e2c78766957b 0x2a426f8cb351be1 0xac53d4a91836a 0x38c60d68e3094f7) (w 0x301a3fdc7270ff5 0x1ab42824c078e3e 0xbce39282f28a0b 0x299a681c5891a05))))) (q (q (q (q (w 0xdbc26e4a678e52 0x34761b68d1c89bb 0x1b2a0dfc193037d 0x3746c546cb8d4a) (w 0x209e39488269b17 0x3222701c36d1c05 0x2c4c4304c8986de 0x233e38f88ce90c3)) (q (w 0x3072589c72b198d 0x1a9c6684c1d8e56 0x33463728d22998f 0x360a469c1b911a5) (w 0x1c8c6a24d238d52 0x28363908a0c9a8b 0x11f2118c5450461 0x1aac6bf447d8e4e))) (q (q (w 0x34560da8d149aff 0x29ea55ec72f1579 0x5dc5334a7b8d5a 0x32263978c8894cf) (w 0x36d2307c7270c1d 0x74c6be4d83927e 0x38fe1a782f29b6b 0xc40b04e419296)) (q (w 0x15ec62883c68063 0x2a6a628c9fb0d46 0x15cc2cc4e438472 0xd42d08ce69c8b) (w 0x261421e88828b43 0x219421e88b099cf 0x38a411f82269c8f 0xe745b44e4984be)))) (q (q (q (w 0x166e1d7859a96d3 0x2b52725c0f11809 0x2cc45e44ad5855a 0xbe40b14b31972e) (w 0x393e3568d249c9b 0x394615a800503bd 0x394e2c785910c85 0x39564c283af1381)) (q (w 0x395e0ea81cb1665 0x2e8a2ebcb690bad 0x2e025b4c7170e2a 0x47c5414ba395a6) (w 0x1a840ea8df09cb3 0x3c415683029be3 0x396e07d8e4e855b 0x33ba72ec1510a19))) (q (q (w 0x17bc2c04cef80b6 0x169c40285d89cbf 0x2016078819c8bb3 0x12ba6f4cde91101) (w 0x1c541d785b119c6 0x1c547194ce38e2e 0x16c44e94e338876 0x3b45414e619382)) (q (w 0x4840af40ed81e2 0x393a732c0891cc7 0x3ec6924e4f81e2 0x39a6073815c9ccf) (w 0x35242e04e6b824a 0x29540e9819a8b83 0x3c407b8d749cdb 0x2aa60448aa89cdf))))))) (q (q (q (q (q (q (w 0x25d2169c2d30da1 0x2922738c875087e 0xb2417f4a498106 0x3532739c6a10da2) (w 0x16c44e74d4d8d56 0x446ba4e75937a 0x74c07b82fa9cef 0x3400887f29cf3)) (q (w 0x16b273dc9b5000e 0xc24f410f821e 0x39bc69a8afa9cfb 0x34d66c080951cda) (w 0x58a600cc010529 0x78c57b4e7f81e2 0x2652740c00914ea 0x345a741c9910cde))) (q (q (w 0x1a4c5604e858d4e 0x3a260998d749d0f 0x97a745c1330fd9 0x72c17d4e8d8426) (w 0xcec6f1833e9d1f 0x2b026f1c00b017e 0xf241dd4e9181de 0x14e45cf43c98c3e)) (q (w 0x135626a80b69d27 0x26da74ac20f1b6d 0x3a5e4da89b10cde 0x1fcc47c866f1b51) (w 0x3a5c003800d0022 0x188c03182489d33 0x3400881a080c7 0x234a124c58d000e)))) (q (q (q (w 0x440cd46238546 0x21fc21f89809d37 0x273433789c89d3b 0x3a86117820a9d3f) (w 0x1dfa3cbc7690f2d 0x124c5d5477f8126 0x79e0f385d49757 0x1d0c2eac3910845)) (q (w 0x3a8e2d886bc8e87 0x318a752c6a50cc5 0x1c544334c638d4a 0x1ce45c548678e2e) (w 0xa2413147399702 0x3aa659d8b8a9d4f 0xcea755c1970aad 0xcc1804ead824e))) (q (q (w 0x3ac616f87b29d5f 0x310e38b87151885 0x12fc57b83df1729 0xac1804b958976) (w 0xf9436b4eb3805a 0x2fc17f4eb587ce 0xaa419e833b0e36 0x175e2eb8dba9d6f)) (q (w 0xbf2560c0f51581 0x312c3c64eb983aa 0x2adc36b471f8e3e 0x312e07d8d4c956f) (w 0x3aee19083250491 0x3af63708359067d 0x224275fcd311119 0x3b0644985470e86))))) (q (q (q (q (w 0x37444788990f7d 0x148429188c69d87 0x37444788991d86 0x227c2ff889c918f) (w 0x1bf42fe86410bea 0xe04102879d15a6 0x5941a7827109ba 0x1ac04288630ada)) (q (w 0x108c213888907c2 0x1c5c3898513172e 0xea42938885118e 0x148c44788990a42) (w 0x3b0406e8525114a 0x14841d48b99118e 0x374291888f1132 0x1e4471f8884918f))) (q (q (w 0x22840b2817f0cde 0x1c5c70386a50ada 0x1d2a760c8a301ba 0x1c4c0b6834f04fe) (w 0x1efc463474b8e2e 0x231e06e888f1132 0x3e438d8c2714a1 0x22645cf8ba7096e)) (q (w 0xbca5d3c893111e 0x2e9a761c34f0f22 0x148c29083a907ba 0x151c44780dd1132) (w 0x3b025d3c8c71122 0x3b0a760c8930d3e 0x59471f4ec382ca 0x1b5c2b6866d060a)))) (q (q (q (w 0x345c4504ec58d9e 0x1c5c2b68ec30cde 0x222c76288a301ba 0x12dc25d83e101f6) (w 0x2e7c4528ba71d82 0x149444988850752 0x151c29385210a46 0x1c5c06e88c71122)) (q (w 0x231e289888f1132 0x294624b80f914a1 0x2e9e07880f7110d 0x1c32760c6e30edd) (w 0x30366068ec38dbe 0x4400680071035 0x1c0ce4ec59356 0x1c0a04ec78022))) (q (q (w 0x3b264bc8011001a 0x3b2e4bd81c31239 0x2682766c2a505f9 0x17146a149a18dba) (w 0x1a6c34186d09d9f 0x3b4e29985689da3 0x302276ac729160d 0x24ec446872909b6)) (q (w 0x1c54a4ed781ba 0x218a76cc00d0022 0x284a76dc16f02d6 0x89c1314edd8e52) (w 0x3b6276fc003005a 0x1c3e84ed99332 0x3b864d4800d0022 0x1db26d4c0111b51)))))) (q (q (q (q (q (w 0x70c4df43b5876a 0x117c3234ee3925e 0xf741f284ec9dcb 0x3b9e09b850e89db) (w 0x3ba60af802b02b9 0x1b5a775c2730701 0x1d9e27d86d30ece 0x112776c71b0306)) (q (w 0x1b3a050c3e90142 0x3062777c5930b1e 0x2624459853912a6 0xc3c6614ef189d2) (w 0xe4c1cd8c7c9987 0xca41958ec898fb 0x3a9e0418ea69de7 0x299277ac3af0839))) (q (q (w 0x10fc52c4a658306 0x7341324ef78e42 0x3be639286fc839b 0x1ec277dc07b084d) (w 0xd246574efd8a2a 0x3446688815c995f 0x11044114eff8246 0x3c060fd8e6c9047)) (q (w 0x1eca781c2df1069 0x19f228ac5190a2a 0x3102781c2bf1e06 0x146477e4c4189ae) (w 0x3c163258ab89dfb 0x1762783c08319b1 0x1d12784c5a703f2 0x17ea184c3110612)))) (q (q (q (w 0x49c53a4311843a 0x18cc35a86f8824f 0x2b8e08f8ae28d6b 0x3532785c3191a05) (w 0x20c0af4f0d81ce 0x3c4610e82629e1f 0x28ca789c8110bc9 0x2341314a33812a)) (q (w 0x3c5e39a810e9e2b 0x319a78cc205162d 0x74c1324f1b885a 0x69a78fc0931e3b) (w 0x23c3c54f218242 0x1d4e06287529e47 0x305a0b5c16b16d1 0x73c7004b698b8a))) (q (q (w 0x17da792c57b1c03 0x11742b64f278c2a 0x3cae41b866a9e53 0x15b42b485351bd9) (w 0x3cbe65e8c191e5b 0x116c798c1830ad9 0x3cd613f8da29e67 0x181a79bccdf0209)) (q (w 0x20c61a4f39889e 0x17262e48d269e77 0x349e1f783e90c8d 0x1a0279ecd2d1411) (w 0x1dc439e44838906 0x1cf62e78aaa8d03 0x1dc66af84f10ad1 0x53a79fc66d1981))))) (q (q (q (q (w 0x37b4052814f8922 0x18d2248c5690ad6 0x13cc6f64f41889a 0x1c327a1c5690ad6) (w 0x1b3a7a2c6db0d06 0x243c2134f478e02 0x1c9c751490f93be 0x3d2e61387729e93)) (q (w 0x170a7a6c69b1a2d 0x3d3e2cc859d07a2 0x191459c84110751 0x3d4629081048823) (w 0x15b27a9cba51509 0x14e45d24f55974a 0xcc229cc56b0ada 0x120c32b4f578d1a))) (q (q (w 0x184c32244838ca6 0x614236856a9eb3 0x104624684109eb7 0x15a27aec45b0c8d) (w 0x17ea7afc1830a4a 0x1a843324bbf977e 0x370e11d8dc28ccb 0x1914323862119f9)) (q (w 0x11962328dfc8c43 0xa2c3c44cfd8c42 0x37bc55f4789851a 0x7546a682fd1c52) (w 0xb3c165870a957f 0x3d860708a749bfb 0x80e355820316e9 0xa7a5bac17b02c1)))) (q (q (q (w 0x11ac32348199032 0x202c7a745c78b8e 0x149c1684f638e8a 0x1dbe36d876e85a3) (w 0x15a27b2c1cb1571 0x6347a14f67974a 0x3d0e0b98892831b 0x2992754cea90f41)) (q (w 0xec43214f6988d2 0x22fc33788c28763 0x232613888c8917f 0xd043f783451485) (w 0x10f44c14a438ab6 0x3dae2ab85590992 0xc2c7b6c27b0705 0xd563cb83549edf))) (q (q (w 0x20aa3cbc08d16b5 0x9046fa4f71875e 0x24c1334f73848e 0x155c26488809eeb) (w 0x391c1704f6b9ed6 0x339c1704f779182 0x3dac7bb851d13a6 0x21c421d887c85c3)) (q (w 0x65c433457d8afa 0x17342d541978a3a 0x12341f585008b57 0x98a433c6d30da2) (w 0x3dae10782818502 0x30f63c88c3d1115 0x9927bbc36f1111 0x27a27bcc2850396))))))))) (q (q (q (q (q (q (q (q (w 0x347634f7b84e6 0xca43694ec78372 0x216642c86369efb 0x350a565c1c31595) (w 0x26c46d44f7f83e6 0x9c403884dc9b53 0x2204187886a9f03 0x3e0e1c0837f04e2)) (q (w 0x2c9a3ebc2730fad 0x23ec1184b2786de 0x102c23748fb8876 0x22f41a789cc9f0b) (w 0x146c28b87b29f0f 0x70c5438ef48a2f 0x2a1e0e88ab88a37 0x3e262c585870d75))) (q (q (w 0x215628b885506fd 0xe0c0dd83050601 0x171436b4f8b84a2 0xe4c1c885a49f1b) (w 0x49e09581269f1f 0x3e4600686231d79 0x1b4a7c9ccaf0a29 0x7dc1804f958d1a)) (q (w 0x186c1b18de49f2f 0x1cac1398cc28c37 0x3dee3978f7a9f33 0x2c727cdc43b14b1) (w 0x219258ec73102e2 0xed27cec17102f2 0x1a1c3694f9f8376 0x70c2cd4fa18652)))) (q (q (q (w 0xc3c26486c08b37 0xebc2ce4fa38e62 0x3c00987d09f4b 0x25f42ff897e9f4f) (w 0x19fc1878e7a9f53 0xcac2e68c168cff 0xd8c1b08d829f57 0x2c061b78b009f5b)) (q (w 0x3400380110fd9 0x3ec60b888b09f5f 0x1ea27cbcf970239 0x1874650447588ea) (w 0x3ece11d8ec68f53 0x25227dac1c31c89 0x3a8e4a089451d46 0x227a546ca8d1289))) (q (q (w 0x26bc7d74fb782ee 0x3ee61d789ba9f5f 0x3eee44884db1305 0xea7dec4db1291) (w 0x5d4432403b8642 0x274a76dcedb110a 0x22327dfc8a509b6 0x14744c24fbd9f7a)) (q (w 0x132c4ca4fc19162 0x132c44d4fc3914a 0x3f1e7d489849f8b 0x38a7e4c8d315f9) (w 0x1aac68040e38916 0x3f36298812e9f97 0xc0425f80351a49 0x3f3e21d8a12897f))))) (q (q (q (q (w 0x1a5a7e8c12d0a15 0x301c4e446978926 0x281445c4fd3939a 0x1ffc3e048bf917e) (w 0xefe2ca83bf13c6 0x1ffe0d786ab150d 0x33ca4f1cfd31395 0x28144d44a878dda)) (q (w 0x3ebc73d86231d32 0x377450242a38546 0x188e4408a1710fa 0x340dc80071d35) (w 0x2d765038b5c9d37 0x111c0714fd58b62 0x30243fd88390882 0x38e2d88a071dba))) (q (q (w 0x3f5e01984b317e1 0x30127cfcf9f05f9 0x31e455c4c0581c2 0x216263cc6a1166a) (w 0x394455c48598b62 0x17fc6ed4ab99096 0x39462268b8a9bb7 0x31327ecc2751401)) (q (w 0x6742fd4c4d8bfe 0x22047a089ca9fb7 0x339c28e8e469e83 0x391e0908ad899cf) (w 0x3f7644684cb1271 0x3f7e44284cb1165 0x5840908eb31c1d 0x3dc7074fe182ba)))) (q (q (q (w 0x331e66386a71fc2 0x3f8670781d914a9 0x1fea7f1c0f719ed 0x1b946134fe58cde) (w 0x220403889829fcf 0x3fae04581629fd3 0x3a92050c0250141 0x3ec7434ea58dca)) (q (w 0x29460748a509d0f 0x2b8a5d3c0e7174d 0xd7c7d64fed82f6 0x2b261d08ac89f5b) (w 0x38ba740c00f1d01 0x1a7c52f4e2f892e 0x3bd62a38ef494bf 0x3c9279ac72f1e69))) (q (q (w 0x5f47904f258d3a 0x181e1cc86069e43 0x378a739c3211ce5 0xe5c7154de38182) (w 0x28b63978a2c9c57 0x3102411c7211045 0x1c9c47045458a8a 0x31061cc8f3891c3)) (q (w 0x3dba5a8c36f16a1 0x394c5994f3986da 0x364e1d08d929667 0xf222e0c5870b81) (w 0x65410543c98366 0x3a860ca8ea08417 0x3b3a12dc13104b5 0xe7c39e4ecf8d3a)))))) (q (q (q (q (q (w 0x61e0c38f2e8e7b 0x2b2a464c36f1191 0xdc47cc4acb86e2 0x20662c488189e5f) (w 0x330a500c72d1401 0x6d43104cc386da 0x33f60da8cfc8c43 0x180a25fc6ad097d)) (q (w 0x1c8c6044f6f8d5a 0xb862a182e09f33 0x5a1d8ce530761 0x4c7404017832a) (w 0x29763558a5c8a87 0x28b2715c3a11c55 0x1ca42a24a2d86de 0x2afe3558abe8a8b))) (q (q (w 0x1cf26c9c3e51b25 0x1cb447d473d872e 0x1f5e39787d691f7 0x330a464c72b1191) (w 0x1c8452c4cc38e56 0x1046729841094b3 0x146a67ec28b19f9 0x1aa41df451b86e2)) (q (w 0x3a0621e8ef4877f 0x12fa01ec39f0079 0x3dc4024fef8d26 0x25ec2428a04900b) (w 0x11343114ff192fe 0x3fce11f8ec68c47 0x35ea7fac5b11401 0x2bfa6bdcc090a26)))) (q (q (q (w 0x16c47ec4ff78d56 0x3b47598af09fb3 0x5740b080570d5a 0x1f1477a4eb381f6) (w 0x1f0c34a4ff99b46 0x3b47f046118c22 0x325428146958d56 0x2f4c2388c958ada)) (q (w 0x3fee70289389fc3 0x3ff65ae8c071cc1 0x53e29a814f0ad1 0x3ffe2b484f31abd) (w 0x3fe2800c43f1de9 0x24dc2d88071087e 0x25244a2886d1282 0x14942b54ff99272))) (q (q (w 0x1aac0ea85d8a007 0x21b47fa893aa00b 0x24ea7fac9451282 0x3fd4803c9390992) (w 0x2d747fe8e74a013 0x22a4337816a9ffb 0x7c48b89071112 0x175c599416b9226)) (q (w 0x222669380448baf 0x278a483c08d1cf9 0x13244ca49e39ffa 0x1b946b14d27934a) (w 0x402e29385689ffb 0x27c35e81030d75 0x20a4410875d13e2 0x38ba04fc43f1b46))))) (q (q (q (q (w 0xc0473681d30112 0x3ec74386930552 0x40e24b86ad0a86 0xe6e1c8839b0a09) (w 0x3a6435e85b11dc1 0x1d247d445059f5e 0x16c44708da30c6e 0x17d412b84268e93)) (q (w 0x136c22688268ebb 0x24ec436866f0b62 0x20864a38941111a 0x387a413c1af1ec9) (w 0xf6412f4e9983a6 0x263c264899e87b3 0x401c4a44f659396 0x238c4ae8a9a9f53))) (q (q (w 0x40362608b0c9f5f 0x3aaa560c2a91581 0x1a4c7594eab8a3a 0xe6e1cb839a9d67) (w 0x274c4e285ff1e81 0x387c0af4f419396 0x27c43118a12a01f 0x20844a2462390b6)) (q (w 0x251a808c9491296 0x252c4a289411fca 0x40560e58e28a027 0x295a788c0791e21) (w 0x27ac41c88a10b62 0x281c26d89e71f7e 0x10ec77a4a5793c6 0x322618d8c88a02f)))) (q (q (q (w 0x40663e887ed110e 0x362a80dc31b110d 0x3ddc2a4836f0636 0xdbc590816a9b17) (w 0x2c9c2a48d8b1e42 0xcfc0d78b9082d7 0xbec0be871b03be 0x3c40988a8305fe)) (q (w 0x4c45414b918552 0x3c412d82faa03b 0x5e46de425b8552 0x4d40bb8886a03f) (w 0x40740b2901f02be 0x19bc502501d82ca 0x227c452889b1142 0x396454c50219072))) (q (q (w 0x3aac4568f2102fa 0x24cc46589472022 0x38444a58945127a 0x4082808cd310a92) (w 0x408652b8a070636 0x404680885491c22 0x4044811c1771119 0x2f6479550119a62)) (q (w 0x1b9e15586e70d4e 0x40425ecc17d1505 0xaa40b54f2b9d0a 0x3cac7bb84db1d0e) (w 0x40820b5cf2b0206 0x3d447650118a92 0x17fc0f548ed8552 0x27644ed8897113a))))))) (q (q (q (q (q (q (w 0x13444f38fbf13d6 0x1ff435c86b709b6 0x295c808881d1092 0x7ae2a48a0710b6) (w 0x3cac356816b1a02 0x5f4759416b984a 0x408c4108eab115a 0x24cc46589471f7a)) (q (w 0x15244a58945127a 0x109c1228b3e9043 0x87404682630bea 0x20842bb81ea912f) (w 0x5ac7958e850d5a 0x24440cb891282d7 0x245c48488c511fe 0x5ec1b788691152))) (q (q (w 0x4d40ae8159032f 0x2b945c8819682b3 0x39c0628159164e 0x1fc46de8b7482b3) (w 0x23e43378eab13ee 0x1f443de81910f32 0x39c12d8af50fc6 0x1fb20c8c159018a)) (q (w 0x314073825b15ea 0x5ac0ac8191032f 0x39c80f81608323 0x1e6612d81eb82ca) (w 0x5ac06281590322 0x1641628b4482b3 0x6b47cb816302f6 0xc0459381df026a)))) (q (q (q (w 0x13040628b3705fe 0xdbc59e419181ce 0x6440efc5490d5a 0x96c57a8e228323) (w 0x564264819101ce 0x23e20acc16b018a 0x6463f187d11fca 0xb1659b8bcd03d1)) (q (w 0xb123dec96f1535 0x3bec7f842c581c2 0x188c7e78839085a 0x2b92410ca071dba) (w 0x3c6475b48c58302 0x1d34182834505f6 0x9cc3b689e31ef6 0x64407082a9003e))) (q (q (w 0x20860ac816b1042 0x20e445f812b1cd1 0x2b940c8412b940e 0x20840b281710256) (w 0x27a2095c15902d6 0x145477e8caf1906 0x48c73448219812 0x59445fc171117a)) (q (w 0x20e435d85b71042 0x3f4c5038319062e 0x26b44e689bb1d3e 0x7c09588eb12ca) (w 0xcea095c15902d6 0x9a415189e9068a 0x2cbc61587971ed6 0x20e421680791fe2))))) (q (q (q (q (w 0x281c76e86231f9e 0xc144f142a38432 0x32c08d46bb966e 0x2c941ef83e31dc2) (w 0x3dac21483ab162a 0xbec04381bb0396 0x1ff4182842d1fe2 0x3b743118fcf1072)) (q (w 0xaa4503885b13c6 0x64435d86ad01c2 0x5ac0ac812b0546 0x59457281ea8197) (w 0x4ac0b580cb0323 0x144c09788bc8197 0x1e62097cc09188e 0x27340978fd3060a))) (q (q (w 0x5640b5812b0196 0x239c4b08d028197 0x1ef2095cc4d1a02 0x162411c812b11ee) (w 0x1ae435b83190c66 0x28b415e854d0882 0x13441398f7b148e 0x20743cd801f09ae)) (q (w 0x3c2c6f9412b940e 0x25444c58a2d18e6 0x15243568d2711b2 0x1e6c26b84d10992) (w 0x3bc711412f903a 0x281c097812a8547 0x32bc3d9412b803e 0x182438f88e312ba)))) (q (q (q (w 0x39d42d88e610b7a 0x9cc31b86350b0e 0x1344095854f0aa6 0x281c40e801f09ae) (w 0x4be7b78f648257 0x5640b585490256 0x2382095c0cb0982 0x23bc4b489bd1d62)) (q (w 0x1acc3378ddb1046 0xf8e26b84d10b16 0x26342d885ff119d 0x31cc1f186031316) (w 0x20743cd84c90982 0x3dbc69343e3940e 0x13042a48d0107c6 0x233c78586bc87c7))) (q (q (w 0x262c7418c730b62 0x1ab469388d912a2 0x281c3cd883907c6 0x135c26884c90a92) (w 0x1304095812f0322 0x5ac2a481590196 0x290480940cb984a 0x3dbc49c412b8196)) (q (w 0x4ac26084c9025f 0x30c2095c0cb02d6 0x403480441598106 0x21b40bc827f13ee) (w 0x251c33780e702b2 0x15244a589451282 0x153672c81ea87c7 0x5ac06583e30255)))))) (q (q (q (q (q (w 0x21b413f8ff48197 0x5ae0428bde8257 0x7a2065ce850195 0x33920f4c2a9179e) (w 0x31ec0b1413d827a 0x310c0428513027a 0x210c21d8a7f1206 0xc6c6c586c11406)) (q (w 0x32c3708f7702ee 0x4f61b7890d0b62 0xf8e4ea8a0110d1 0x60459381351cd1) (w 0x5e41f1454f918a 0x16c409e854f10d2 0x22a209ec36f121a 0x5ec4ea88fb1ba2))) (q (q (w 0x153c577805702ca 0x3bc7178eb315e2 0x77c59e8f77058a 0x24342d8813d09b6) (w 0x3e4209ec54906de 0x77e370834106ba 0x2241a182f704cd 0x1b8410c8af5026a)) (q (w 0xf8e6c08d74858b 0x280c6de843b0282 0x221c80d87d116da 0x180e041818e8a9f) (w 0xcfc0b1815d06be 0xaa407886238262 0x1b842a482c50a9e 0x16c413f8a00858b)))) (q (q (q (w 0x2bd40ac87d1002a 0xb1406280e704b6 0x96c57a8a74858b 0x132470880c501ce) (w 0x40722a7c1030a92 0x153c16281918322 0x24da09ec0cb027a 0x280c216843b172e)) (q (w 0xb164a0888d0636 0xb1407381590255 0x4ae09e8a410a92 0x15242608b0d1f51) (w 0x7ac08f88ac858b 0x59481181711cd2 0x4f452082c50256 0x63c142825c8257))) (q (q (w 0x57c0ef835f05ee 0x4d40448e390686 0x3c43f6800f0432 0x188a09ec6e1135e) (w 0x4f457a87ed0552 0xdbc3708911032e 0x32c2a4812b128a 0x77c10a8f908257)) (q (w 0x13740358e7e827b 0xd0c19f8205068a 0x1b8464690190552 0x4ac00f82730196) (w 0x4d409d9018832f 0x65e095801f032e 0x12ec2a480fb1c21 0x132426d8e111c0e))))) (q (q (q (q (w 0x152416c81970982 0x223c1af8efe832f 0x5940b88177110a 0x65e06586e1032e) (w 0x22c02c857d1485 0x8141a284dc80b3 0x520efc343067e 0x77c15487d11fb2)) (q (w 0x58c0c0806b00b2 0x7c13980e71cd2 0xcfc154819c80b3 0x1b8402c41df8682) (w 0x4e40cb812b0196 0x8560778f6080b3 0x1e6c17d89fd162d 0x81476383810646))) (q (q (w 0x3af44c4834506ba 0xaa447681df0686 0x323410a8e230026 0x7c13980cb0dc2) (w 0x16426481970256 0x4d410a8e2c84bb 0x65c02c84c904ba 0x594734819680b3)) (q (w 0x48c3f8419780b2 0x5c40cb81350262 0x1d84533405980b2 0x1ac5bb8b00832f) (w 0xbec0dd8163118a 0x65c44f832301c2 0x3af41a2835d1d8e 0x4c15481df0686)))) (q (q (q (w 0x4ac00f8c8d0fda 0x1644d780cb0dc2 0x4d409d87ec81c3 0x3eda070c05901c2) (w 0x1640708165117e 0x3860f8863680b3 0xc6418b85891c85 0x37cc22089d913b6)) (q (w 0x207452387fd145a 0x281c42d8f7b0f36 0x32a0cbc5b104e6 0x19c43fd41f19ab2) (w 0x65c2c484d101c6 0x1ff42238df313b2 0x281c42d8859103a 0x2bc2071c5b104e6))) (q (q (w 0x132449c81e30806 0x39a444341978982 0x164071894084bb 0x32c377812b003e) (w 0x132409789e681c7 0x1f1c49c42858982 0x2bc2162c4c10992 0x221a26ec13303c6)) (q (w 0x22122a7c0bf042a 0x584311c12101ce 0x4cc3f8467180ae 0x5c40bb8671024a) (w 0x38e0f880e302ca 0x16607180591289 0x292c0738e111af5 0x32c2a4808902c6)))))))) (q (q (q (q (q (q (q (w 0x2382071c0590256 0xb7c3a289e90472 0xc6418b848b0f66 0x27644ed8fd50ff6) (w 0x216c3fe881d0b62 0x111c50388391f12 0x7c676e8c090882 0x3a3a071c13701c5)) (q (w 0xd741bf8011060a 0x77c10a8ebd068a 0x254c44989890552 0x383a10ac6e114ea) (w 0xd141bf83051582 0x854356839b03be 0x1e6c0f884c909b6 0x8563708549140e))) (q (q (w 0x1e6c13c844710a9 0x281c4f48edd1812 0x262c1918e908ce3 0x79433884c913ce) (w 0xd7c1ae8ec71172 0x77c1a18ebd068a 0x26a43e880130552 0x854471895d134e)) (q (w 0x221a10ac5490dc2 0x65c0f842a38546 0x12bc0688afa832f 0x25ec04384290756) (w 0x3f3c3ee842d142e 0x19c649c8a2f1dba 0x3d47e78afb12f5 0x65c3e882850ce2)))) (q (q (q (w 0x4ac0658549042a 0xd0a065c0e300b2 0x2bea10ac21b0552 0x40419a428581e2) (w 0xa8c70780c90356 0xa8e24b86ad0736 0x132426d854f1c45 0x38c09d87d103e2)) (q (w 0x2502065c0cb0256 0x32c09580e3032e 0x38e0b28ae08197 0x38c09dc17704b9) (w 0x59402c8a8302ca 0x5dc44240e38196 0x2c0f5812102e2 0x1640c88a98832f))) (q (q (w 0x464252811483d7 0x5840e580831db6 0x2fc05d8e5905f6 0x3f5418281eb0186) (w 0x38c0cb81650992 0x2ee09580590196 0x22e205fc4dd1271 0x2ec3e881711cb2)) (q (w 0x65c0b28191017e 0x2ee02c80cb01c6 0xebc2168cdb12fd 0x3d942578edd0756) (w 0x292c3ee80d1131e 0x15240448a2f02c6 0x1ab440440bf9376 0x3b743e584c11eca))))) (q (q (q (q (w 0x20c4bf857d145e 0x1fb4078816315f6 0x1640958549017e 0x4dc74540bf8176) (w 0x22f205fc0bb017e 0x5947db81710a9a 0x16602c80bb017e 0x260c2f2807b0841)) (q (w 0x17c2ff8f9b0ae6 0x23046498f41138a 0x2c7440e880f068a 0x273c5038c451ef6) (w 0xdbc4df89d30dce 0x359a02fc9cb04e6 0x15cc2f284830c02 0x81410f89cf138a))) (q (q (w 0xd0415e82970556 0xabc1a28a2d067e 0x31147bd879b101e 0xdbc4d988f3140e) (w 0x1bbc370813d03ca 0x24544df89b500be 0x8147cf405f9396 0x77c19d83050e36)) (q (w 0x3dec3cd8345145a 0x17c3f982a9140e 0x2454139836f12da 0x17e02c89491396) (w 0x260c03580831bd1 0x31457d81631c22 0x40c12d80f11326 0xc1412d40bb8a92)))) (q (q (q (w 0x1bb40ef834506fe 0x1fcc4b68a070f36 0x26fc64687f30176 0x1644a4805f00b2) (w 0x2ee0448a4a80bf 0x17a05fc6a715a9 0x17c02c84b5026e 0x396479087f280bf)) (q (w 0x5c40bc88c11102 0x16602c805f02ca 0x2d4202fc17b1cd1 0x32aa065c36f11ea) (w 0x114403440e3840a 0x40e18c8f6c80d3 0x377a08ac2872029 0x72c12f412b86e6))) (q (q (w 0x185c68a413d850e 0x281c3cd8a0a8323 0x77e0aa8e6e832f 0xa8a0f5c66f0c09) (w 0x3cf205dc4030176 0x17e460441f18e0e 0x9766978a41043f 0x100c6b680ef1f79)) (q (w 0x97426084c91272 0x97669785110e36 0x17e4337812b03d5 0x34bc10f89471296) (w 0x7ae37483108257 0x34bc26480bb1271 0x9742a4812b0982 0x4ae1648ca48177)))))) (q (q (q (q (q (w 0x215c5c48d590175 0x87e4f787ee8177 0x19aa12ec057093d 0x5dc43142a38186) (w 0x39c0d382ab82f2 0x2a0c0ae813b02ca 0x5dc311413b82ca 0x59402b816102e2)) (q (w 0xc460b887f0834f 0x383409d81a7024a 0x11d205dc0bb02ca 0x117c77d413b88f2) (w 0x24e42a38936834f 0x18e1b38062867f 0xd060028b4b1af9 0x345c07b80910d42))) (q (q (w 0x3f8a1cdc33f0d42 0x372210c0dd030a 0x4e41cd44758f9a 0x12d607e8c0a894b) (w 0x144406e86a1094a 0x1a8425a839b0dda 0x34c419f439b81ba 0x25046cc888c894b)) (q (w 0xd0225ac949128a 0x2440b181391a2e 0x22921a0c0f7094a 0x12d226ec9d31b32) (w 0xe6c63884b596aa 0x1fe40b287e90842 0x2440b181391272 0x3741a086ab01ee)))) (q (q (q (w 0xd94308454d894a 0x31c410b8295035e 0x74c1328dcd0f16 0xd0442386a70a9a) (w 0x1fe40b1817f0272 0x3dc21084a50122 0xd061cd800301ba 0x108624c849d1a11)) (q (w 0x3a9426f8ac50d31 0xe6c06e8c6319a2 0x24c3c5439b8682 0x1ab45d0449983a6) (w 0x140a1449d81fa 0x153636f88328287 0x252c51a834f1159 0x28d22a7c717128e))) (q (q (w 0x17e648989171642 0x20dc1cd80fd0285 0x12f20a1c3410d5a 0x1bb40ae8dd719c2) (w 0x1ab406e81430272 0xd04645834101fa 0x9440388ddc8287 0x27f42fc8ff10d7e)) (q (w 0xe0c3cf89f10f36 0xe6e5aa87170e26 0xd0435685770285 0x165c26a86c08287) (w 0x1e6c3cf89e113e2 0x34344fc84450896 0x1c5c38985b104fe 0x186464d43418636))))) (q (q (q (q (w 0x3904456444b873a 0x4dc7f544bd8e2e 0xf8e04a83e289ab 0x50c0f185470281) (w 0x18166138bd68c03 0x1c4c2d8831b1a19 0x14cc2b346118e2e 0x532338c0dd0cd7)) (q (w 0x27e443640cd819a 0x1a6602183f0829b 0x318225ec31b0979 0x281442087431676) (w 0x16c42ff87130982 0x3a5c2ff8c5a8d6f 0x16c438989ab136e 0x1aee1c884b68d73))) (q (q (w 0x1c4c2ff83330ca1 0x194656280dc8667 0x2242373c6df0e9d 0x151c448474f9b32) (w 0x1e662a389828f2f 0x19bc35b47bd9326 0x1fcc40d87d10fc6 0xcd235bc8f90fda)) (q (w 0x67c707830301ce 0x1f1e0d580c90336 0x285421684a30665 0x16c42b985670842) (w 0x1f443f186b70cde 0x1fb453a87f31036 0x127a199c0dd11f2 0x32b419984a38116)))) (q (q (q (w 0x20b432882170286 0x108447443339d0a 0x17fc37b85b10ae6 0x206c3e887e30cde) (w 0x23e43f68a750fe6 0x255461384218e26 0x20b432882170286 0x1ade19985131d0a)) (q (w 0x5940c184b51271 0x21404a84211c1a 0x1adc376849f0116 0x37410b83330a26) (w 0x1944742882d0286 0x100c2b0850a8667 0x44c26a8e2302ba 0x374199849701f6))) (q (q (w 0x1d3c4c143338286 0x27a210c54712f6 0x25cc44985b11d06 0x9fc210898b1326) (w 0x60c0c2806b17ce 0x4cc706816302ca 0x3a1406e871301e2 0x27e1998beb0ca2)) (q (w 0x59413f84211aa5 0x2fac0b1815f01ce 0x37409b8bef17ce 0xccc0a1809f17ae) (w 0x2fa413a8ff8896b 0x2f9c25a8089191a 0x27c5eb813717de 0x50c06e871317d6))))))) (q (q (q (q (q (q (w 0x50c1998e5b0666 0xcce6a58d9a813f 0x360a25ac1430946 0x31e41928c4100c6) (w 0x6141148291054a 0xa140f48bd102fe 0x2c07881331c1a 0x19447428143096a)) (q (w 0x37404f86a10aee 0x13542018e2280c7 0x18c24b80fb09ce 0x18e04f814301ba) (w 0x309c0f4c6ed067d 0x7a4288422997ae 0x18c0a182290266 0x27c35080631cce))) (q (q (w 0x163c43740638286 0x54c286409f95ae 0x23742b58d650852 0x116c0a186df0a4a) (w 0x1dea114c06301ba 0x50c60f809f194e 0x367c3a188dd1882 0x18c06e845b0452)) (q (w 0x54c6978772850b 0xa46416849f1662 0xa4456b858f0509 0x1d0c5348f330caa) (w 0x310422d81430e3a 0x8a403180dd1d0a 0x2b5c6538422850b 0x310411482850dd2)))) (q (q (q (w 0x18c06e845b0286 0x50c0898b8e8453 0xa1635680fb01ba 0x164432042298452) (w 0x383430242918b1e 0x3740a185090ac2 0x19bc65142a58452 0x26144c188911162)) (q (w 0x5fc49c85471302 0x37438b81650306 0x307c1f5809e8807 0x374201856b0a46) (w 0x2f5a25ac4c117aa 0x8a40a1850d995a 0x164409b8e248b23 0x24e42a3894f0752))) (q (q (w 0x12d427884f717aa 0x3a1415286ed0dd2 0x37403182290ca2 0x383400786008b23) (w 0x141c2b08b9302ba 0x1ba425a84f70b22 0x194474282a50dda 0x8a45ea80dd00c6)) (q (w 0x24e42678798854b 0x37e402144038806 0x2f5a021c5cf07e2 0x191225ac00f0026) (w 0x83c12b82150c4e 0xaa40b18343012e 0x1bb409c8bd701e2 0xea40218e850806))))) (q (q (q (q (w 0x148c5ea8521096a 0x231c0a183cd030a 0x15b42b385250306 0x8a406e8063054a) (w 0x10c7428403191a 0x60c0c288c70752 0x15b429285230a42 0x37403182a50ace)) (q (w 0x8a425a8bd5079a 0x100c3cb40438286 0x85606e81831272 0xa4c06e85210a19) (w 0x12d402181050a42 0x374031814317aa 0x389c60f40438452 0x50c73340638dd2))) (q (q (w 0x10e11480430d5a 0x15ac114ce1b084d 0x24fc1d442a581ba 0x2a1c21183910772) (w 0x37429085230086 0xe5c1c88a228687 0x6842bc86ab0f8e 0xa961a182a48807)) (q (w 0x12921a1c08b084d 0x44c28542a5854a 0x5745c68143054a 0x50c06e80fb0226) (w 0xa9615280430d56 0x2aca142c2850949 0x80c3ff44a58526 0x50c1498a98896b)))) (q (q (q (w 0x1aac38e8cad0dda 0x22c559450d8086 0x33cc283815f178e 0x14342b185211c1a) (w 0x113c22a80430286 0x10e06e82a5050a 0x1c5c38981dd0df1 0x7766b48b9e8287)) (q (w 0xa164d486b9135d 0x13944da896d0751 0x3b8c58042a589ce 0x274c4608915069e) (w 0x11f2283c0430e26 0x26d44d585051076 0x6d44d789b71362 0xea2282c1b70362))) (q (q (w 0x1a945958b9f1766 0xc4c463450d8dca 0x1c4c2608c190d7e 0x2eac5dc459181ba) (w 0x142c37687468c03 0x153c4a446058a12 0x1e4406e817f02ca 0x1ade02189188a9f)) (q (w 0x1ae609c854f8a9e 0x1ae428786ed0a9d 0x15342b584e90982 0x1e2a287c0dd173e) (w 0x346c09b8d75170e 0x3e4302454d82c6 0x153404786048a9f 0x153638e86ed0a9e)))))) (q (q (q (q (q (w 0x2bdc2a7c1510a15 0x1ae4148850e8d73 0x1812287c0dd0ad6 0xf162c08a23078a) (w 0x1c5c1cd81c30bf1 0x3740c2817f02ca 0x1adc3c889411292 0x13a426083c5175e)) (q (w 0x2bfc35c854d01ba 0x3a5c36f87e08737 0x27e43cf89f10d7e 0x26bc4da88770cfe) (w 0xe6c0db81b1036a 0x130402187130a1e 0x3742b5818502ca 0x4e4688439b976a))) (q (q (w 0xd141a7894b078b 0x10fc13f8cba8a1f 0xdfc2428ddd0f42 0x153638b87131576) (w 0x33da2fcc16d10c5 0x1f840ee46b781f2 0x21741cd41dd8dd2 0x246c48e439b9752)) (q (w 0x5a455d46b98086 0x3a5c45b86f9869e 0x1be23a7c717136e 0x25ac4b887f10cde) (w 0x2e4c004800f0026 0x149426087170e9e 0x2e4a37cc0dd0a4e 0x14943728c7d1656)))) (q (q (q (w 0x13a446383130df2 0x37426f8523054a 0x1e5c35286f88f2f 0x137c29182a50626) (w 0xa9606e84e9118e 0x30f21cdc39b0d72 0x1be602180dd1e62 0xd3c55d8ddb0a99)) (q (w 0x3740c281650e2e 0x1e6669889448f2f 0x17fc2ba847b1385 0x2b740a187a70566) (w 0x15d62c386b30b62 0x376c3378e9d0c61 0x15d2318c7130d7a 0x10fc754457592c2))) (q (q (w 0x221445d827f1a8e 0x22f446188b110ca 0xe6c2b380dc8f4f 0x5a451c88988f9b) (w 0x3a941a78e9705e6 0x16342c989b7116e 0x148c29085270752 0x37438b87cd0a26)) (q (w 0x1f8e1cd86bb0df2 0x149436f87e10ce1 0xe6c06e86bb0fc6 0x2d8c0a88b528ce3) (w 0x148404f85050752 0x15b428985250a46 0x19c435286a90ace 0xe6c06e87130df2))))) (q (w 0x121479a8ddc813f 0x5942a681430d66 0x12ea0a1c0dd030a 0x2c0c2bc44859cba) (w 0xbcc0b2856c8a0b 0x26dc45b8e97069e 0x2a6c0dd0e2e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,24846642993039092099235815724867576661325478240270),(15,95663820357678),(24,91819959500935),(28,3122240455364105195389349438561857214248787978),(29,9335174032858675601589),(30,1008923428546789520),(33,1499231),(44,614090803521052000414520320094),(47,100615851294873),(48,56825896815999337094086801),(49,2810235579389896638672795872250530063367913666),(52,72845492303143909704466573),(55,100949106390483070995275783),(63,792729752825897095),(77,4237315833064303522959802078134545244209348674),(78,1085497268139139241),(79,74962034860721787821949023),(80,114910240563337),(90,113809990828177),(91,247614002861602096447494873094),(93,614087779472288341232139903070),(95,133605830877331),(98,12416393279),(99,2454451367624186462040841685164049),(100,873791246241448070),(101,4722789852024097996817),(102,4462655056206179551408873255616652),(103,121508115734677),(110,1835103),(112,2596428235151942711924782415609888),(113,1630433368712503394),(118,1107986675685130387),(121,139104933011682),(129,96718788480622846145724433),(130,8892357587952331268290),(131,76171514222288910174322900),(132,102264178589712),(135,74357461319992925412966534),(136,14351864145614343323654),(137,118209782177926),(138,1085468127255666827),(147,7896048723000072126550),(148,102265118744710),(149,1139548159443640499),(151,972879786375585878),(157,19109680895795185690677187267669344262),(158,1085468127255675049),(160,927821796849270862),(161,4103680161368816411540276689595524101538545720),(162,121508719665298),(163,16980533463),(164,66498742218954119836795020),(166,96720928406546229053816864),(167,8301994203254759858316),(171,2072733),(172,96217536315537),(181,932345738918305937),(195,8412728714190879137937),(198,8412728728487013326993),(200,9150670557278186627245),(203,42041906513831184774519326768749805600),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,2596448045819348736855267885908000),(210,14905419600110310195234),(211,132505043869835),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(223,2089335797133173826439968242941962),(226,2596457948433337581044274775195677),(228,10846928735012546469894),(230,792729753027199111),(237,74357461319984127709397126),(238,76473229073770815791227074),(239,7158160955549188022410),(240,1035927981128999046),(241,100615448510550),(243,1080992019110289576),(244,138003072270431),(245,129207784300683),(248,76473450448211047400054960),(252,128104850071694),(257,1040455771153162409),(261,30225064158939170161885194),(262,1342130966025822218),(266,623996742129835780815851888735),(267,138554573152482),(271,13024198523545893404704),(272,837765199746654346),(273,9076834030390720249999),(274,1053937981860438154),(275,1053944578930204810),(276,120960239394977),(278,128107064975561),(280,12987016787981905813536),(292,124806650757288),(301,842274297670394003),(302,8486466158036507517062),(311,13577348635934796931113),(320,788225053955334286),(322,343045836833112709596349828557832050114640),(328,16175112400),(329,1802379),(335,13429788193594314162220),(336,282280554021248159845097685010),(337,9224480055968939597971),(338,74961555254386918515531831),(341,83572548182049),(342,1108019111278198931),(343,3416435),(344,75566940618497555267240082),(345,3187027),(346,1089973376486105234),(347,1089973376620322962),(348,139103322177744),(354,6863013036623255052377),(360,123709018054801),(361,9187586561771723751605),(365,16309379303),(367,15089945614031377539106),(368,58491143595836943550005854831098126368),(374,5132063721132041249219137427275970),(375,9335169526511208620205),(377,37783211921947516931080224),(378,8966135551548611543186),(388,123617129618052973334986786),(392,5756041752418271895585),(408,8892357580805304344770),(409,9799024774),(412,9076640353613826449550),(415,117661570121823),(416,1349348909256789893604516292838356022550732806),(417,13960339595),(424,1121523865061097655),(425,9076770979996004171911),(426,307039355139001662269479469084),(435,138551150198940),(436,16913268865),(437,28714017582901922745229334),(452,16778535063),(455,194621209395299),(458,14794739153262386675778),(461,74961407671423281697194079),(470,9187573052624927908041),(472,5111783788617615348096607863570604),(474,38689094494803559316799526),(477,9335178535360469106861),(479,9150666051479267893455),(482,1126006572088516768),(483,963883583378350214),(484,76473782579687914745594029),(485,8486466158589753491650),(486,1035945575865442438),(492,8633913992795529773222),(493,9335178530961013186717),(497,932341339932147846),(506,454634856505791655805331191643960242651202),(508,1044962122311327951),(513,74962256293694518452109446),(520,8892326058356624605360),(522,42041906585665561145588307915515166914),(528,5030607096388973569376172651184160),(540,1121523315305275561),(549,626471413319575002573314826434),(553,8412670175645416308881),(562,8892357580805304238225),(570,8412688188943541469279),(573,111838108835827811588161620),(574,114852565094406983399596124),(577,921139219441970303187357696050),(578,9224480043323885281441),(584,4624946529148337540062929277395089),(588,70729798237272470224715911),(590,118211393020039),(591,1035945575932084358),(593,1035945575932059782),(594,66498742417136145625399430),(596,135797739929686),(602,8929264587446643253417),(606,5111627780967406707803135074893849),(607,8486470661088325591190),(610,122408203798455938494070850),(618,13892763787),(622,41875712281177808423326802043518451744),(624,9187505488733838868674),(625,74357350589983389159800985),(629,1121523315976560841),(630,133605092892873),(631,8265118744350733107257),(639,76473708761182573084483798),(642,1031442522906378374),(643,41875712474311567711087859322535018510),(646,73450545544812373672034498),(647,9298285019719822450717),(650,123315045737123898500644930),(651,123314123386407213708361757),(653,2089320948200596116642836349575182),(661,1026942224498704541),(663,76473745677192017913512105),(665,9335079445721964413122),(668,75264044999732556069077149),(670,9335079443521531822237),(672,4990071994997422689235071879233679),(673,135253017944150),(674,12987052816778052313120),(677,1616856045618741298),(678,41875712504038753597962326221880262712),(679,14765269143),(686,340313440749110817997157044534133464940558),(698,152221325455680640922420853400898023089808393419640401075647217696),(699,2015467),(702,1080977169931051089),(703,16577749207),(704,16242262243),(712,62478340738515767724333113874055946295),(717,108202698242195238399959087),(719,5111783787106199801156788100366530),(720,128106460790951),(725,9187586561222571794598),(735,13282160193960348811304),(736,297137347494716228791800496162),(737,13282196226605859799080),(739,1085494517279621265),(740,9335137998015349260457),(746,13960339651),(747,623996742093032377854448730280),(748,74962477695182193261084838),(750,114363102224523),(757,74357424381469331476250818),(762,129758144544938),(764,684626310412345368),(768,41875732796355807458372374233878298824),(769,8264929563477825224847),(770,1802374),(771,1035945575999725773),(774,9298285045013624406237),(775,4103505916690493054526937070523963172245274690),(776,299615645461923304932227940377),(781,9335174031210683146397),(784,75264524556531677361733805),(785,6752206471942394576920),(786,76473782561672416254722220),(787,1135037413930541228),(788,1135039063399170220),(791,2596448044912654372142095236792352),(792,4193041033181758238442714896213214776628338744),(796,76473782561672965943689425),(806,16712032487),(808,2072671),(810,1112506769597464715),(815,76473450479740094625972418),(818,9224493566767821938869),(821,76472970819351584230146242),(825,1085495067505270953),(830,13724918087124272185396),(831,9150404814659709632569),(832,10884029392041627942946),(836,139104530301141),(841,14429921343),(842,8523269561548874711178),(843,1135041812513923252),(844,4706053881015717925517962442309766),(858,63145794043468081231188187460934246448),(859,118208238592135),(860,995414828485697590),(861,135254427492547),(869,75567051298961999470731414),(883,16980345019),(888,76473745663674070997852354),(892,1117011468803104825),(908,233105055793214),(911,37783396492988639789695036),(921,309521584070553927758970847288),(922,1108012517093924999),(923,14499438098204019736582),(924,37783101309053563100954672),(925,14647012050793696149510),(926,9187564041576979701936),(927,119310971953353),(928,14942159955973048975366),(929,1035947225669828815),(930,15089887040847405711394),(931,12483518598),(932,500935525693930426610160922237344579715089),(933,37783101295544413486030865),(934,3547439),(935,41875712504038751383961190673578131481),(936,1053944579802652841),(937,1107986125593714751),(940,132505044304017),(941,3514641),(942,71335294362920042194411695),(944,16778477661),(945,3547417),(946,132505581248713),(947,75264709082511512360452249),(948,14794739135668052885538),(949,14499591248083033849922),(950,237503102304318),(951,16980533431),(952,75264524628598618993475744),(953,9224430507024505487498),(954,262473513392650549699564290058),(955,12550668438),(957,132505044328646),(958,123155705282656),(959,113811266068615),(960,166584602312766),(961,963870386017198219),(962,9076838516396282732694),(963,113810192122001),(964,8892294512816187121750),(965,8633913992245169733770),(966,14020088512500852293692),(967,8486322025257252348046),(968,136349642858551),(969,3547447),(970,3350841),(971,2810223327230135436007750621893807655887503389),(972,1966192),(978,3547457),(979,41875550224947930218708569106380423196),(980,9335174030110903369933),(981,13208805619304965660770),(982,14647165200672710262850),(983,3318099),(984,14942313105852063088706),(985,15052993570294320398402),(986,1112502365711941710),(987,42041906585667374903288646729167675586),(988,9076838540037728952455),(989,114363101986887),(990,1117010369157464159),(991,8412728729037776216258),(992,127008090284239),(993,16443597013),(994,3023183),(995,74962477487990216754020486),(996,3481935),(997,3514703),(998,74961518351887723954503775),(1000,1035908187906162790),(1001,76473745632148872733720770),(1002,3383639),(1003,13577312604388260962351),(1004,3449175),(1006,3514711),(1008,139105000005852),(1011,10403004550),(1012,123705327009934),(1013,1121520017039089872),(1014,1080944184179867760),(1016,702641815480746012),(1017,1116972981198831736),(1021,36574286196931022201487422),(1022,3449191),(1026,873798944500670602),(1030,118211392954503),(1031,3416427),(1032,3481963),(1036,307042983687456028022492430370),(1037,1053922586415644778),(1039,1126029114626662539),(1042,103915594293390),(1043,74357866968202067710435497),(1045,13208332681418425950255),(1046,16242229475),(1047,3449203),(1051,15705358563),(1054,3383667),(1055,127008023109774),(1058,16712130787),(1059,16577749175),(1061,74357424237336549335089320),(1062,9187586561223712907414),(1064,1121523315305160857),(1065,76473745596118426715701408),(1068,316949224232528776009104212016),(1069,230906032537662),(1070,1925340),(1071,1802427),(1072,614090803299830711702534996000),(1075,616568497505045712391198146712),(1091,684627416971264024),(1092,8892123369431062618246),(1099,76171182131349388753494155),(1107,837771247530205330),(1122,102814606057617),(1123,121506236194840),(1124,11806461172968749006865),(1126,132506722107441),(1127,309521584107542002496432750654),(1128,127007553347785),(1129,1026919683100868776),(1131,118208238690451),(1133,113643491664804369251631160),(1134,1085491220020134095),(1135,1085489020191482032),(1136,13577348635934797389872),(1138,1925274),(1144,75566497644411818020651146),(1148,1134987379708313724),(1155,1035945575932354699),(1159,8855446083207043350670),(1194,2048147),(1232,1139543212648317098),(1259,100949475365906288218857546),(1262,1026942225639678146),(1263,13893181582),(1264,3383655),(1266,9150621011627119288416),(1268,4722789855323505426464),(1270,113813211979918),(1272,3449209),(1273,3088705),(1274,3088753),(1276,11806425166162566578193),(1277,1094503917638443206),(1279,12215238719),(1281,2454451367624149564049094705676313),(1283,227057741840446),(1284,1139536064882999490),(1286,13577366650333038239821),(1287,38690090862203211029659704),(1288,720662262109593742),(1289,38689205319405182097276960),(1292,3481959),(1293,316947410622438425180156444710),(1294,13208413754460270772294),(1295,1139543212648267957),(1296,137454793089219),(1297,614092617278932528298211213510),(1298,136352528539703),(1299,1121523315976634537),(1300,1058448728514674830),(1301,91277699689437103546294314),(1302,1441214006924009504),(1303,235304079048766),(1304,13892698183),(1305,113811198836883),(1306,309521584070535899066608844832),(1307,106389641527148872540037137),(1309,132506990739537),(1310,12483739711),(1311,16779018387),(1312,12483674175),(1314,911162559004888571988586995760),(1315,8356652372349728772538716555444256),(1316,123706803404945),(1317,118209782169742),(1318,1396182408629731366),(1319,797232803033186448),(1320,118207634554904),(1321,316946806196426614562297086022),(1322,9076671883760161308810),(1324,37783101309054662612598832),(1325,1139543212648366288),(1326,1044962122311065775),(1327,1121523864993988761),(1328,9335178538109584171186),(1329,1139548160853369058),(1330,123709018415257),(1332,1085491219751624864),(1333,16779108567),(1334,123709487784078),(1335,118208238665881),(1336,596757225045801650684908077250),(1337,113811198836890),(1338,963850593868234838),(1339,1013428123927216264),(1340,100065155334207),(1341,968387181864411271),(1342,968375636992401550),(1343,3514721),(1344,2892097),(1345,100616052621459),(1346,1085491219751575712),(1348,3449143),(1349,75264044999737504878420162),(1350,1080966174814380079),(1351,15033909377),(1352,76473561164692741804105885),(1353,10537361542),(1354,1008886590141939808),(1355,28714202072861757489225750),(1356,102264380407942),(1358,837755302799220769),(1359,76472970819351584162988192),(1360,626473226929692370600772370637),(1361,76472970819346635487969433),(1362,3481903),(1363,38689906390261073732845630),(1364,11745362059),(1365,72846340947976033335263408),(1366,1532051),(1367,16778535055),(1368,8412728724089973891266),(1369,64080595611984007657504902),(1370,10738606219),(1371,623997044509004268445566959796),(1372,4990071994997422693743621322424488),(1373,36574286084318489246892064),(1374,11806425144171730042905),(1375,8523269561548874842287),(1377,16980590817),(1378,2072801),(1379,819735405792378934),(1380,9298244509318174744777),(1381,38689426680315922522431502),(1382,139103523373250),(1383,9150593984536427307062),(1384,2892119),(1385,3416445),(1387,9298244509318241714380),(1388,113810192154763),(1389,113811266068650),(1390,14315123807345938333762),(1391,139105000005820),(1392,96218006110347),(1393,87971467567251),(1394,102815075868819),(1395,1139547611231617208),(1396,13023977810880134250528),(1397,12550586510),(1398,9187586566722344992934),(1401,96217603424395),(1402,102816082477195),(1403,135254360219798),(1404,240186966904296145429062623246),(1405,113811198787734),(1406,1139547611231699122),(1407,2072822),(1409,14429716627),(1410,1126023615927820442),(1411,38689205319407381120532512),(1412,3383631),(1413,2892111),(1415,1896072624640409638),(1416,1139547611231748312),(1417,596758433233301074223443673120),(1418,1035945575462789254),(1420,1044962120432017583),(1421,114363102257291),(1423,842269348726947979),(1425,135255433961638),(1428,8634085096041432768608),(1429,137455464243429),(1430,102816149790859),(1431,932347939015483531),(1432,8892366589103936233606),(1433,9150670557827942449320),(1434,136905708314808),(1436,132505715417264),(1437,3481969),(1439,1135039063399211180),(1440,1080987070167130256),(1441,86321998798998),(1442,12617998506),(1443,127007553347719),(1444,10537320590),(1446,132502963167313),(1447,123155369803872),(1448,11806492698715896414225),(1449,2023578),(1450,131953073455153),(1451,788221204657979531),(1452,118208037339289),(1453,96218677321870),(1454,38690090808160015501213752),(1455,833263249520951440),(1456,113643491624267574021652505),(1457,118761685803158),(1458,2048187),(1459,9187586568370404130969),(1460,1121530463808970936),(1461,135804115370086),(1463,1126002723596443802),(1464,8633913992245169840270),(1465,15200693611577861406752),(1467,131951059410991),(1468,123709555318944),(1469,15771902095),(1470,2170465435547780508135207559380998),(1471,16980590797),(1472,14020088508102268911676),(1473,9224398981278901854402),(1474,137454054678689),(1475,135254359990407),(1476,1990810),(1477,13577366650333239574576),(1481,8412728729038313029826),(1482,9076825026490604814486),(1483,13960339631),(1484,118211460325577),(1485,1080963428250878096),(1486,74962293209726508034818248),(1487,8412728726839155589314),(1488,1108003719725891719),(1489,15385147569556775731260),(1490,9187505493132019597506),(1491,100615448510488),(1492,2023644),(1494,1026944424931295426),(1496,113643749955257344492765209),(1497,1094493471136932041),(1498,1990876),(1499,309520072839564486373655674928),(1500,616568497505117774933978185928),(1501,616568497357435705712513777803),(1502,129204361674891),(1503,137454725906571),(1504,1597595),(1505,2048195),(1506,2056387),(1507,195),(1508,13893157039),(1509,132506252337350),(1512,74357424232830200660017286),(1513,9150598488137598763160),(1514,125908444364895),(1515,7896134285344537362527),(1516,824245053807550609),(1517,123709823721632),(1518,139103322054816),(1519,100616052613262),(1520,117661570195551),(1521,68917073748280211475595359),(1522,1053959974374162527),(1523,963883579619401744),(1524,963883581632667694),(1525,1080981572138434655),(1526,9224493558521417900226),(1527,123705394077835),(1528,977398780709625990),(1529,240188780772721977534689181728),(1530,1108019114164265114),(1531,108211921663782136115421254),(1532,133605160050838),(1533,316941969755201819257287737366),(1534,123707608735891),(1535,137454054252698),(1536,616566683636709930837038432400),(1537,1121531563521802409),(1538,9076626847213997465747),(1539,37783396492988639521259576),(1540,38689205319407381657403424),(1542,1139548161054572717),(1543,11806479191216153165853),(1544,13356005721448725102666),(1545,1121528813870252208),(1546,1925307),(1547,1121530463204991160),(1548,8412728726838417309849),(1549,28715198197040638696038417),(1550,7626978365443625745080110457028633),(1551,76171219020335037466517712),(1552,16778748061),(1553,15772475607),(1555,2048139),(1556,127008023109782),(1557,114363102093451),(1558,139103993348301),(1559,114363102445713),(1561,13960339601),(1562,10738704526),(1563,12215083062),(1564,316941969755170293510409076768),(1565,75264044977214008176410719),(1566,136351656902713),(1567,13577312604388730871887),(1570,228707009282110),(1571,316950432568012044583183843357),(1572,135254359793799),(1573,1040449723772100783),(1574,316950433269073898224575283262),(1575,15200693646216236204092),(1576,73450914556265487358607560),(1577,609136625549358436973670891714),(1578,75264709168105747360973009),(1579,123709823844505),(1580,873792346357121158),(1582,10335928353),(1583,38689094494807957900247062),(1586,96768768655495),(1587,13960339591),(1588,16510771435),(1589,1121530463808970968),(1590,1139547611231781084),(1591,4612109390880442679325),(1592,132506252337287),(1593,11806479223652149010464),(1594,8412728729037172129949),(1595,13429788193594314203180),(1596,5111783787408652625982233968566452),(1598,9298285049412409254083),(1599,72846193360509896198996128),(1600,10257078785413855985670),(1601,14905419600110645796898),(1602,490066093753129244513101901416082075967560),(1603,75264118786712700003614914),(1604,36574175471422334178689049),(1605,127008022913159),(1606,1532043),(1607,1085463729074946190),(1608,16779059413),(1610,74961702814824861019668632),(1611,10268860558),(1612,113812742463627),(1614,16778928333),(1615,8486322025257252274310),(1616,1121528814205984976),(1619,1049465171377447046),(1620,896312544523829383),(1623,15089999657227509891106),(1624,616566986015765833424005963970),(1625,9187573055923462799573),(1626,990879889489035403),(1627,124806851911818),(1628,1085463728604979342),(1630,123708816728209),(1631,1053937981860438159),(1632,1139544862318485724),(1633,544987235649716256),(1634,1112498521582665895),(1635,73449401707052269158244490),(1636,9335160519312289751241),(1637,810743601982406719),(1638,1108012508973162535),(1639,87971265175567),(1641,623997044324487282064988283088),(1642,9076843046387410395305),(1643,16980558059),(1644,123707608768654),(1645,114363102445743),(1646,1108012516355784839),(1647,9187573055923462873301),(1649,2454451367623817491130021256298518),(1651,76169927396920719559073873),(1652,16712032471),(1653,1135039063265132748),(1654,1126003273486385299),(1655,7158129430351393734795),(1656,1085497266528559277),(1657,16779108535),(1658,2271889873848535090615370251567138),(1660,13893156879),(1661,100616052523143),(1662,9187564032778806075537),(1663,623997044508990752148858577112),(1665,2535581007851665260734022372622370),(1666,10738679831),(1667,37783101309060161110409278),(1669,13577871061738244931632),(1670,316946806048744553038756577312),(1671,76473782525637019884339388),(1673,544757697290793403921059741836),(1675,2015475),(1676,10067533966),(1677,14429610126),(1678,38687655585709916623675414),(1679,15200693611577592905760),(1680,579425458483194356600140841094),(1681,1040455773166624934),(1682,9076834030390720249990),(1684,1121528814205788361),(1685,132506990485703),(1686,132506990485680),(1688,187),(1689,76171477315286115515400404),(1690,9076730430555317198986),(1691,2072796),(1692,12322848430735546228806),(1693,67963555842068352477073370509482319890),(1694,846853145309238579751365017670),(1695,1687630),(1696,16779018397),(1697,74357498236005666428141736),(1698,12987070831177098764368),(1699,11806425166162566520849),(1700,13318999609771288756258),(1702,1040432681274695830),(1703,1925213),(1704,14027432090),(1706,8301958174457740894356),(1707,1630361895557636173),(1709,1108012516423426249),(1710,16779206871),(1711,72846193360509895997669536),(1712,76171219020326789786992841),(1713,16779206887),(1716,15772426445),(1717,1108004270019059913),(1718,4990071994997422689235071879233670),(1719,609136625549358438623475253442),(1720,16779256039),(1721,113811735707783),(1722,7158124910807975280774),(1723,139104396075234),(1724,9187505488733100589209),(1726,74357866968201516813566098),(1727,1089998115900416135),(1728,13893132463),(1729,102266662387880),(1730,8707700969084058984465),(1731,623997044361412295409798979800),(1732,76171514222288910778302665),(1734,16779256051),(1735,1040432130981970062),(1736,1139547609687875765),(1737,9298280544713001541833),(1738,8892393620597372199057),(1739,9298244509318174679241),(1740,299615645461923308780518637593),(1742,1121528814205796553),(1743,16779255991),(1744,1053944578930204827),(1745,111225898279992691517685777),(1746,9224457533572756398253),(1747,138554572284028),(1748,1089970077414260850),(1749,837768498281513106),(1750,96218006077575),(1751,96218006102151),(1752,10738671763),(1753,8412526042313250930856),(1754,609139646203506830684535799943),(1755,75565021909394468820607146),(1756,1135037413930442924),(1757,9298244509318241452204),(1758,96217066496016),(1759,1107986124788465811),(1760,9076892588182670459046),(1761,137454725505197),(1762,101716571013289),(1763,10268844167),(1764,16778682515),(1765,118209245298823),(1766,6862977020473640075402),(1767,968374534997622918),(1769,9335178535359059763357),(1770,968374537145409671),(1772,62266099870727869073277062),(1774,9298248963432396005392),(1776,833262699832221838),(1777,6936818040514165268627),(1778,1139547611231781052),(1779,8486321992267675230262),(1781,819754099772031039),(1782,8412728724089973784721),(1783,96768768532615),(1784,75264635363083714307678375),(1785,13577348635934797389871),(1786,1121528814205984944),(1787,72846193360509896266252482),(1788,1121523865061089449),(1789,9335178535360469491900),(1790,1139548160517415093),(1791,1117024664621359272),(1792,9187586561224450891945),(1793,436900844592824345),(1794,1116994972370542679),(1796,1117024664621293736),(1797,74959009283906837427200087),(1798,12282232979),(1799,74356096071763240099594374),(1800,1117015867252736089),(1801,7896134288640320413774),(1802,135254427492535),(1803,10067493003),(1804,75264524651118266733535426),(1806,1080981022584717456),(1807,106663836344454),(1808,9076901567341157327014),(1809,6752183951195412414550),(1810,15101173914),(1811,74357535124984718876590274),(1812,96768768655499),(1813,1085491218744606873),(1816,9298280541963685331113),(1817,2292167330180429690711001501270038),(1818,9187586560124805365912),(1819,6457112607209724887118),(1821,68917073721255315042222240),(1822,8412728729038313152706),(1823,37783211921947516662448157),(1826,13208386729564038815782),(1827,113810192179339),(1828,8744810635517526139046),(1829,1107986675685302419),(1830,1112489724482896014),(1831,8486470661088258187398),(1832,111225787599529899735777297),(1833,16175112368),(1834,9298194954321929101383),(1835,614091105974070521880817033383),(1836,100616052646035),(1839,138004951490731),(1840,9298276032309361516649),(1841,87971467477131),(1842,96218006134923),(1843,9076834030390720520326),(1844,100616052621465),(1845,100616052646041),(1846,74356096071763242045816970),(1847,7158160955548516860042),(1848,8265069165717538734161),(1849,1121523862846480534),(1850,9150675058121249792105),(1851,4624869764775942602002249773301894),(1852,828762948696924295),(1853,1116991675178483832),(1854,1035945575932084363),(1855,100615649910926),(1856,100949106403997718168084494),(1857,9298249001915302977622),(1859,118209782366271),(1860,7158124915755777605766),(1862,1058442681200779430),(1865,68917073748281861346967709),(1866,75565021909394468820607149),(1867,1135043461781430389),(1868,873798944769237147),(1869,1026919682631073959),(1871,9298249016208954138736),(1872,30225396227355194209665034),(1873,931005871798895159291025457208),(1874,134156727894231),(1875,132502896590993),(1876,11843372707404541722672),(1878,6936818042713054355603),(1879,9076694401758298161287),(1882,1121531561172869304),(1884,9076838516946374115503),(1885,1121521114201645228),(1887,1245208),(1888,16309379255),(1889,139104597278908),(1890,1053941280395296874),(1891,1026919682631098536),(1892,927840490828922958),(1893,8486430115490425069607),(1894,9076626847213997572243),(1895,75264524642109965081100456),(1896,1139547611231748280),(1897,76472970819351583693226144),(1898,36573585135081780064796704),(1899,67706708771828323725066272),(1900,1008905284121591904),(1902,36573585135079581041541152),(1903,70729023428980979902242951),(1904,1035926881885814886),(1906,1085495067438088337),(1907,16779018379),(1908,10738679943),(1909,96718788444594050401951776),(1910,9261387045017488916633),(1911,136905708314840),(1912,8302030247994227081244),(1913,9187406391946964574286),(1914,12322888959833724805134),(1915,309519165923775795572653817873),(1916,1711436585126035516),(1919,9224245838549129363613),(1920,609125138982963969095692861578),(1921,2434178864865948503441732438204450),(1922,74355800923858063028699251),(1923,1013412732240896145),(1924,614092617278932527195276755086),(1926,1040432681274695833),(1927,96218006110353),(1928,1058442681200550027),(1929,1914089222441812010),(1930,932341891634380939),(1931,74357461319992925412966543),(1933,13892640849),(1934,824255500577259655),(1935,932345739992227975),(1936,10537279627),(1937,8633913992245169700999),(1938,9187573052624927580329),(1939,1126032413766033578),(1940,1013428677307007121),(1942,68917073725751215135105169),(1943,4464621024276342235168),(1945,1085491219751624857),(1946,1657386792259280913),(1947,616567590700032066023480500418),(1948,11806492698165737947153),(1949,96218006134929),(1951,1139543212648267893),(1953,963853888912629777),(1954,1139547611231649980),(1955,76473745677189818688970968),(1956,13872496542763753201720),(1957,1126029114627014830),(1958,2040051),(1959,891425031574052344718489354278),(1960,8892357587952935248066),(1961,616566985757479877998930313376),(1962,75264044999732556740444320),(1963,626472924550663518751311913154),(1964,1139543212648169648),(1965,132506252443793),(1966,1085495068646301872),(1967,139103322177689),(1969,487304290122605574901487157182466651111458),(1971,75264044999739153810210976),(1972,123708548259985),(1976,108202661326189092844003375),(1977,1121528813870096557),(1978,932341341542989959),(1980,824254950418817166),(1981,4169387533112218869792),(1982,9187586568370605432985),(1983,609136625549358419379538477223),(1984,38688541083473598684069905),(1985,6490985146439458115533167367938080),(1986,8265136755452319170704),(1987,1135039057962598461),(1989,435611613005568007699451870981857816608782),(1990,9187586566722344911032),(1991,135255501365443),(1993,2535548817784198423396314847182882),(1994,9335174032858675847352),(1996,37782510954696409776373792),(1998,85771571437601),(2000,9187586567820849619097),(2001,13872496536165609562167),(2002,13208332681419566997542),(2003,126456924520550),(2004,1117015867253014617),(2005,1121530463137374361),(2006,139100905865373),(2007,4665206778834143300767217378230312),(2008,927827291655487521),(2009,1026919682966642856),(2010,108203104088588605979025455),(2012,8855473044873370263623),(2013,9150512885652569923662),(2014,1116994972370608217),(2016,9298086840441269624910),(2017,9298122867041077305433),(2018,8486186877131357364311),(2019,9298240005716868702286),(2020,626472924476817994559859818664),(2021,129208119943351),(2022,16980074653),(2023,316946805790553200696800821280),(2024,14765236363),(2026,316949224232528776009641082936),(2027,119310837670039),(2029,75566534713549145121046662),(2030,963872585040011353),(2031,7895909108658951888924),(2032,5030631860934444735308793803636880),(2033,100616052547719),(2035,1990795),(2036,9150512881256066572303),(2037,113809789468811),(2038,10537345171),(2039,8486470661088258211903),(2041,1067478468093370536),(2043,16980435127),(2045,1117010367815549017),(2046,1990887),(2047,72846193360509894789431449),(2048,100949475365900790123339790),(2049,139103322112160),(2050,74962256293718160435437736),(2051,1008923976758403161),(2053,123709554950301),(2055,873790147669377158),(2059,100949475365906288218857486),(2060,39881505204134218898388170430679998496),(2063,788210208736026657),(2065,102264782725153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba42a68bc30751 0x2cac69985ea8a9b 0x149c2a686a518fa 0x1f3428985230a42) (w 0x1be404f86e901ba 0xae406e409f8736 0x27e1cd809f0a9b 0x36621cdc0e902b1)) (q (w 0x2eb45da457984fe 0x27c06e8bd517c2 0x108613f84208ce3 0x2612359cbad0a11) (w 0x1bb410a46f98a8e 0x15ac28486df042b 0x27c5ea8be1175a 0x219204fc67101ba))) (q (q (w 0x303a338c16902e6 0x1c5c0b28183187a 0x34823e6c04301ba 0x12cc6ba8afb0262) (w 0x25466d8b1b0782 0x34721e0cbc70086 0x9fc1a081c701a6 0x60c0c2889910ee)) (q (w 0x160c06e871302ca 0x2212069c043124a 0x5cc44f41c78bf2 0x38fc432434190fa) (w 0x12ce38b8ddd1106 0x26dc3c88e971c7d 0x60c28688b7124a 0x14842938bad02ca)))) (q (q (q (w 0x159c2b685130a46 0x10c06e87170a9a 0x1812286c09f178e 0x2f1c06e8b9318ce) (w 0x26ba2c1c50d013e 0x15cc069828f0c8e 0x125c20989ab0782 0xfe44d481b50362)) (q (w 0x3740c2858d0b1e 0x15ac0bf874f03ba 0x3a9418982a51362 0x164c4da89251132) (w 0x130427485830b1a 0x2f1c02180dd0a1a 0x175404f41dd813e 0xa5c3728668854b))) (q (q (w 0x133c1a78a970e9e 0x24944db88b701aa 0x16342c98989136a 0x231c2a682a5175a) (w 0x5940bf8183187a 0x10c06e85670ada 0x2d1c30242a583ba 0x37404f85d5175a)) (q (w 0x27c15281dd0e86 0x1b946b187428783 0x27c418786be8a1b 0x26c474b847d109e) (w 0x33ac4d789ab0a1a 0x163426087130522 0x10c49289b5074a 0x27c29289b70a26))))) (q (q (q (q (w 0xe9c28181830ad6 0xf0406e82a503ba 0x66c06485d8813f 0x13943548d5a83bb) (w 0x9fc39c42a581ba 0x3e1c74f86fa874f 0x3cd44c243c1939a 0x2cec1e085b10e92)) (q (w 0xe0c3ce87a115a6 0x1ce2281c7170e26 0x274c4e2843f069e 0x59413f85031306) (w 0x30f40c2817f0f4e 0x140e02180dd0306 0x140c286c4b31101 0x2e540aa8941128a))) (q (q (w 0x1c6c37286ed00c6 0x15341d0839d072e 0x30f40c2817f02ca 0xa940c185130086) (w 0x27c06e84e50ace 0xd3c33782f280c7 0x22e45b589c10a07 0x12a624b87170952)) (q (w 0xf842c1c3890971 0x66a1f0c0dd09ca 0x12e409b8b71077a 0xe5c5758d1b02c6) (w 0xe2455780dd09ca 0x16c479a8fc68bf3 0x2b4c25983c111c2 0xe0c3d08b3b0f3a)))) (q (q (q (w 0x141a1e0c7170e26 0x2d541e089151fd2 0x1c7435284a90bf2 0xe8403183e1183e) (w 0x6140bf81650a9a 0x144c0218183187a 0x3742728567054a 0xa962bb8063813e)) (q (w 0x12e21c4c6e90711 0x4cc0a98d75077a 0x144406e84e5072e 0x1dca1e0c6e903d6) (w 0xf863748139026e 0x207c04b83bd0b05 0x1ba40c283e102c6 0x18c15283890afe))) (q (q (w 0xef604f80dd09ca 0xef21f0c27f0c21 0xa941c4857f0782 0x3f6a031c09f00c6) (w 0x18c2b642a58342 0x18e04f80dd09ca 0xcfa10ac6e50429 0x18c10a85110272)) (q (w 0xe2637c8994842b 0xef645985471161 0x1e7210ac6510429 0x303c5f583c19746) (w 0x231c1f58169183e 0x1c5c532856d187a 0x85404f83a10086 0xef42898be50712)))))) (q (q (q (q (q (w 0x143c03180dd0a4e 0xe5c06e8527077a 0x15ac10a8063013e 0x3eba1f5c21501ba) (w 0x236c304860b0b7a 0x1b042fe8b1317d6 0x1e7c56989f10dfa 0x162c33c867b0f3a)) (q (w 0x13040b48abb181e 0x15b416d8c3d118e 0x10c38b871314ca 0x8543de809f079e) (w 0x37429383bd0a26 0x149c1de850f00c6 0x85404f839701ba 0x1b941f580630712))) (q (q (w 0xb6e10a80dd0ad6 0xfae4c885471301 0xe741cb85910d71 0x213c4f8856d0742) (w 0x149c1de834f0f1a 0x85404f80dd0a26 0x15ac03187bd0cde 0x85406e82db07d6)) (q (w 0x3fa031c0630712 0xae0ae802b12aa 0x37410a8bdd00c5 0x27c5cc8063813e) (w 0xe841168c1e81ff 0x27c03180dd0a4a 0x1b945578426842b 0x15e445c422d80c6)))) (q (q (q (w 0x5941a78f871166 0xd3c43280dd02fe 0xb6e06e818502fe 0x27044e6827f09b9) (w 0x3542ae894a8953 0x10c4988995122e 0xd3c5c044dd82ca 0x18c468809e8a0f)) (q (w 0x27c473a8b608a1f 0x1e7c3378e831d3e 0x1c4c16d837f05e6 0x60c61e81650e2e) (w 0x265216dc04301ba 0x59425982db0952 0x60c61e818502fe 0x1f3216dc04301ba))) (q (q (w 0x27144e5834f0782 0x85416d89d31182 0x231c28786af0aee 0x3fc02185130a4a) (w 0x8b406e818302fe 0x85439f8566842b 0x27e06e8063013e 0x18a10ac0d506d5)) (q (w 0x15b428780ff0e86 0x2472031c09f01ba 0x27e021891f0a8e 0x2cd207fcf4d00c5) (w 0x8b60db81b1065a 0x1aec5d685cb1c4d 0x1584292822d19fe 0xb6e02180dd0306))))) (q (q (q (q (w 0x70668181c11835 0x253446a897b12e6 0x1d2c569843f0dfa 0x19d433b879d04fe) (w 0x172c179837f17d6 0xd3c18683cf1b12 0xe2404f83eb175a 0xb6c5f083bd17ce)) (q (w 0x1c4c1168cff0b5e 0x5fc0b280430e2e 0x231c2b08513030a 0xb6e06e85250306) (w 0x2e045f585cf183d 0x2f54289806317ca 0x7044bd436b8712 0x9fc4a688d50f6a))) (q (q (w 0x24e410d8be88383 0x2fac0e085471f02 0xdac2f982051b3a 0x1e7456986fd0bfa) (w 0xbcc1bf86750cee 0x2eb41a7830d079e 0x2f9c1c4809f07d6 0x1a745ea8be1077a)) (q (w 0xb6c38d869f108a 0x1c4c28988c70a4a 0x59403186b10e2e 0x3740c2818302fe) (w 0x17146b7409f81fe 0x1fac42f833e8383 0x27e06e8063013e 0x79a10dc5d50b3d)))) (q (q (q (w 0x17545d685cb0ba6 0x86c2b080ff19fe 0x10c0c1822d0aee 0x37429285230a42) (w 0x167a07fc063013e 0x141c4a141e78522 0x54c4a284dd115a 0x1e74569817f00d6)) (q (w 0x5940c28b550706 0x109c06e87170e26 0x1c6c0c188c70a26 0x3fc2ea81e70d3e) (w 0x27c29285230a42 0x265210dc0dd00c6 0x22cc4c6898f0a0e 0x8560b2821485b7))) (q (q (w 0x24a445585071255 0xa5c16d82151262 0x2b4c10d813911e2 0x1c5c38983830f3a) (w 0x144c0bf81650086 0x1a7c32a871b118e 0x17540f38b550306 0x1494291852101fe)) (q (w 0x3740c28063013e 0x22ac0e2892a842b 0x85418689311252 0x10c38b871316aa) (w 0x144c0c2817f02ca 0x17540f38183118e 0x27c29285230a42 0x27c5cb806301ba))))))) (q (q (q (q (q (q (w 0x1dcc556819c838b 0x33ac5cb8c710bf6 0x195442285d5038a 0x148c07f871b0d3e) (w 0x3740c180630a4a 0x7cc71840ff813e 0x71676785c50b4e 0x27e07f8229013d)) (q (w 0x139c2b58bd517c5 0x18c04f856d09ee 0x8b45d640ff81ba 0x13ec27b856b0086) (w 0x18c06e809f0ada 0x17541e54215978e 0x3fc10a869d0437 0x27c2b684f709ce))) (q (q (w 0x38fa031c0dd00c6 0x804050409f8e2e 0x3a45368a770232 0x18c06e855f0ac6) (w 0x18c21683e08143 0x3742af84b881ff 0x3aa46a3420180c6 0x856031842d04fe)) (q (w 0x8a606e84e918ad 0x1714348832d0dad 0x26e216dcc6b144e 0x398410a89c501fe) (w 0x1c5c389827f1a1a 0x40461e8063085a 0x31a07fc1730086 0x15cc063c063085a)))) (q (q (q (w 0x25ac7d38ac7002a 0x36044b6890112c6 0x10c004800f0026 0xdae03180dd08ba) (w 0xe04186834f1109 0x2e2c41487a513f2 0x18c21687170e26 0x86464f43c184fe)) (q (w 0xf862a784ba8797 0x37403185630aca 0x13b463e86b287d7 0x12a603180dd0dca) (w 0x3742338bad18fd 0x5b404f44b380c6 0x37b445e887d09bb 0x37428985210a4e))) (q (q (w 0x15a406e450780c6 0x3e1c092814a8a1f 0x103c1a08a35068a 0x13a426f8b9f1bda) (w 0x3a7c283850f0982 0x24ac4e589c9061e 0x10c06e87170966 0x2f14284414b80c6)) (q (w 0x12a40a586bb0abe 0x52e1f5806301ba 0x144c29384dd116d 0x1bb41e244dd81ba) (w 0x5cc51a8345127e 0x15a411484c11132 0x11b474b887709ba 0x26bc33f8ea51b52))))) (q (q (q (q (w 0x164c0da895b136a 0x52c0db858d0362 0x10c06e871707d6 0x1bb44a5414b80c6) (w 0x2eb45cf8485078b 0x273423384610966 0x3740a58971136e 0x2e1406e414b80c6)) (q (w 0xfae0a5871b00c6 0x1422242cbc116a5 0x272c1878e9f0a0e 0xfac24284b31256) (w 0x52c352871b0086 0x2734648810487d7 0x18c06e83eb12e2 0x14221f5c14b0e36))) (q (q (w 0x19fc236887709ba 0x6d44db89af1d2e 0x1a941f581b70362 0x10c06e814b0e36) (w 0x35ac5d6414b80c6 0xfae03180dd0abe 0x18242ff851f0ae9 0x1e5c0a1878d0b76)) (q (w 0x1e9c1a781650c62 0x3740c2818302fe 0xf0444041438c56 0x251c0a184b3938a) (w 0x1e6c41e81651232 0x1e7c4f8879d15a6 0x1e9c3e687a11676 0x60c0bf8043187a)))) (q (q (q (w 0x217c31580dd030a 0x125c03180dd0ac6 0x85445041438296 0x21b226ec87f1386) (w 0x210459d8b8b04fe 0x10b4389866f0d7e 0x854451450f80c6 0x10c61e850f1102)) (q (w 0x147e26e89430a1f 0x30f426084df1bda 0x24d41f582290ad2 0x18c02180dd0dda) (w 0x85433789c48453 0x1e9c26e850d013e 0x138c4638c3d0ce2 0x149c5d68ded07ba))) (q (q (w 0x374289840b0a42 0x52c31580630086 0x85444644df8952 0x8a426f850889c7) (w 0x137e0a584a90286 0x137c35d855f0a11 0x18c06e81430452 0xfaa0a1c4a90296)) (q (w 0x50c4a5422992e2 0x50e0a1822910be 0x30f407f86710a19 0xf7410080e9118e) (w 0x14842938bad1bda 0x18c02180dd0a26 0x1c6c0a584850a12 0x3fe0a186a90d4a)))))) (q (q (q (q (q (w 0x61455a86b70a09 0xe841d2847101ba 0x18c0a5862b01fe 0x2eb207fc0dd158a) (w 0x18c06e8455178e 0x142c0a884748287 0x113c5e38b9f0976 0x2ea40a1806301ba)) (q (w 0x34820a5c0ff0286 0x57c0b0813901f2 0x34c063890b012a 0x36a41fc89a90ae6) (w 0x26ac4d788771d4a 0x6d42c789b5124a 0x6dc2c681b10b26 0x104c22d845d0296))) (q (q (w 0x18c02180dd01fe 0x13b46c940c7892e 0x3bbc0318525175a 0x1a7c06e84e70d76) (w 0x15a434f83e081a7 0x31c06e84e701a6 0x3fe1a783a6818f 0x4146f68beb17ce)) (q (w 0xef45f28bd50712 0x144c063842d17c2 0x149c290852500c6 0x259c1d4414b81ba) (w 0x3fc3f84201935e 0x4c4b88963002a 0x144c2168009001e 0x80422e85270a4a)))) (q (q (q (w 0x14840a5845b08aa 0x8a6031840b01ba 0x21dc4db80ff116d 0x8a43df83a79356) (w 0x149c2928513085a 0x116c22a820108ba 0x102c06e85210296 0x31c0f4414b80c6)) (q (w 0x25120f4c14b0a12 0x18c06e845b0dda 0x8060f4814b0a12 0x2ec444e84e310c5) (w 0x31c49c87130cde 0x5940a6879f13e2 0x8040218183187a 0x37403181e908ba))) (q (q (w 0x8a4259892e8453 0x18c0f4845d09ba 0x59437686e50402 0x3740c18c3d02fe) (w 0x8a6376894b0086 0x3740f4845d0a3d 0xf86187820100c6 0x17646a182951dbd)) (q (w 0x6d42c78285094a 0x10b40218c190362 0x115422e845b089e 0x1bb438d806303d2) (w 0x13cc26086e50b02 0x36c40a580dd0ad2 0x76c1b542858452 0x10c00483911b02))))) (q (q (q (q (w 0x160438d820103d2 0xa141f041db8dca 0x15a426086ed0dca 0x76c0a580dd0452) (w 0xdae60c850e850b 0xa144928929125a 0x7a422e844f0086 0x1bb4372820100c6)) (q (w 0x37411485690982 0x273a142c1db0296 0xa144da89c506d6 0x18c0f4845d089e) (w 0x130437686e50402 0x52c06e82290ad2 0x76e376894b03b6 0x34dc0ed814b0a11))) (q (q (w 0x31c19f414b8296 0x21b41e0894283b7 0x246406e817f02ca 0x116c4a2894b0086) (w 0x18c06e81db08ba 0x2b1c18682148403 0x258c4b3888f002a 0x24007801312e2)) (q (w 0x11740a182011876 0x1c6c11681db08b6 0x3740a580630086 0x8060928bfe8287) (w 0x8561c980130561 0x26bc4b387bf1875 0x18c06e845b0296 0x163c19686d88453)))) (q (q (q (w 0x8b60db81b10b26 0x148411689351561 0x3740a580430abe 0x50c28481db00c6) (w 0x10c015815e8287 0x2c143768139018e 0x1bb409c806301ba 0xae06e8ac50286)) (q (w 0x8a45e383a708e9 0x149429381e908ba 0x60c27d85690a26 0x10b406e814b0056) (w 0x27ec210402b80c6 0x2fac5f386711272 0x37b427683e707ba 0xac0318bad020a))) (q (q (w 0x3742938521118e 0x4c17a8be0818f 0x2f520a1c0430726 0x31c2c685931d4a) (w 0x3a7c28340c78286 0x148408289cb139a 0x17c20a1c06301ba 0xac37483eb0afe)) (q (w 0x1e8413f8b3b1a16 0x50c338814d0a1a 0x18c21687131bda 0x10c61e88c70a26) (w 0x50e06e85210a4e 0x3a5c45b81690979 0x5a404f414b936a 0x25c44b587f10cde)))))))) (q (q (q (q (q (q (q (w 0x24007801312da 0x31c19f814b0286 0x149c2898043187a 0x27a021c0dd118e) (w 0x3ad436783050cda 0x183204fc06307ce 0x2f9c0b3809f108a 0xef45d681051bda)) (q (w 0x34c5f08bd50712 0x10c37485210a4e 0x374289855f118e 0xaa021c02b00c6) (w 0x10e021809f90ba 0xaa063c13517dd 0x57a021c043182a 0x36043b940d3903e))) (q (q (w 0xe4c2c686b28287 0x113c01586e919d6 0x374021845508b6 0xbc0d5404380c6) (w 0x15c05084b9019e 0x60c6d887e902ba 0x37427480e916c6 0x309a04fc043013e)) (q (w 0x52e01580a18dd2 0x45c08e82cd019d 0x52c0a080e502ba 0x30642b48bad07d2) (w 0xac0318db11ad2 0x2f8406e80430306 0x27c49c854717aa 0x3946468bd68297)))) (q (q (q (w 0x52c09c8bfd02ba 0x3740218183013e 0xe4c2c68b828087 0x113c22d86e919d6) (w 0xac03180dd0086 0x18e36e8ac28087 0xae06e80430056 0x22b2021c671038d)) (q (w 0x21c204fc88d02d2 0x21ea06ec97502f2 0x5dc44e414b82f2 0x52e0a5899c829b) (w 0x21d20b3c68718d5 0x71e155889502e6 0xac0e1878104a5 0x370c20588de83b7))) (q (q (w 0x8a62e88df883d3 0x2ee2116c0c1114d 0x16c479a42859dde 0x5360a6899c8557) (w 0x34b219fc2890b8d 0x6bc1b2436b8c26 0xe26139837c86cb 0xe9e392872b13a5)) (q (w 0x1fa1dec36f1dd5 0xa346c1407f83ae 0x73c2d5428d8516 0xf063928da6839f) (w 0xdfc13483451b6d 0xfa624685ea87c3 0x15b21f5c4930509 0xe0a1fcc469030a))))) (q (q (q (q (w 0x3ec44ba43e187c2 0x57430181628843 0x11d61248fc888ab 0x12aa0d1c02b0345) (w 0xac2ad44858056 0x12a60158556894b 0x1562255c02b146d 0xac2aa44b38056)) (q (w 0x12be01584ae897b 0x12b2258c02b0961 0xac52344ad8056 0x106e015841a89bb) (w 0x106220ec02b0839 0xac20f44198056 0x137e0158c6e883f 0x2fca271c02b1811))) (q (q (w 0xac60345058056 0x14360158a028a0f 0x281a287c02b18bd 0xac507451f8056) (w 0x153601588ce8a8f 0x216a2a7c02b0ed9 0xac62245558056 0x15660158a2e8aaf)) (q (w 0x34ea2adc02b0e31 0xac69e455d8056 0x1be015806e8abf 0xfd22b0c02b1a71) (w 0xac00f43f58056 0x15d60158a12803f 0x286a2bcc02b1a0d 0xac55345838056)))) (q (q (q (w 0x16460158e028b1f 0x1fea2cfc02b160d 0xac38f45ab8056 0x17ce0158cc28ba7) (w 0x3b722fcc02b1ded 0xac76a46038056 0x18360158a588c0b 0x3e62308c02b13d1)) (q (w 0xac1da46318056 0x19460158aca876b 0x3cba28dc02b0a35 0xac7bd46558056) (w 0x19c60158fd48cd3 0x2d7233bc02b1899 0xac623467f8056 0x38601580e08d67))) (q (q (w 0x32a05dc02b0175 0xac02c40cb8056 0x1ae60158fce80b3 0x2162317c02b0c5d) (w 0xac0cb46f98056 0x171430f8ab68057 0x27420cbcdf516d2 0x13dc15c46fd8e4a)) (q (w 0x26c44b5866a8573 0x2e9436f8aa08cd7 0x26c415c85330cd6 0x1f4a15cc6fd12d6) (w 0x14cc3468ba918aa 0x414278846108ce 0x1bf415c896b1362 0x119e1c986628573)))))) (q (q (q (q (q (w 0x412331c7dd095d 0x26da2c6c3930b1a 0x1c944b8466b8e4a 0x1c4e01a8eae8dfb) (w 0x1c5e30b8dc30c89 0x1a6215ccf4d0571 0x941f843cd879a 0x1c944a54699805e)) (q (w 0x1c7e01681e08e33 0x1b6239ccbad0acd 0x1a7c38e47499962 0x1d3e57484b28e97) (w 0x134e26984d90f65 0x15a226cc2cf0659 0x17a46fa476d975a 0xcb416d81fb0b02))) (q (q (w 0x11843d447818e3a 0x9a455f801e8f1b 0xe041de837f060a 0x8ec72f8c008f2f) (w 0xc8471086d28477 0x353401983c68f3b 0x10e419281cf09ee 0x10e602b8694878f)) (q (w 0xf0c7e585810b59 0x363a1e1cd7f03b2 0x8ee0ea8e290476 0x18d23cfc4110ad9) (w 0x1f9440e84b30812 0x3f41a944098882 0x1e86053815e86a7 0x29414a47a7852a)))) (q (q (q (w 0x1b3636684ba814b 0x2da2154c2a91d59 0x33c23d4c3211c42 0x1a3463547b58c3e) (w 0x32841228c128f7b 0x48c0be815c848b 0x7be0f785c08f7f 0x17063d2874d1f15)) (q (w 0x13242ac8a7f0979 0x144c7e844bd8e52 0x1f8e69889468f9b 0x45a3f5c089191d) (w 0x33ba067c569019e 0xd8424847ef8016 0xdbc33444918a76 0x1294585841c8cd3))) (q (q (w 0xf9439f47f98876 0x1fee35585ac8e7f 0x1a6213806900b9 0x1fea154c35b0551) (w 0xce40b1435b83aa 0x1bf41e28bec8673 0x1c941b483a70cd6 0x7ec34b8748878b)) (q (w 0x95c5274697835e 0x95e21385fb0146 0x33fc60f871b0d2e 0x116c53486fd1eba) (w 0x19ac46e8d87105a 0xf0415c864b078a 0x237470c8369074e 0xe9c1e0866b0dfa))))) (q (q (q (q (w 0xfc22fdc3c506d2 0x9e0f08027198a 0xda42b68185051d 0x28a438c43f1878a) (w 0x185c34b802707e2 0x173c6ce873d0d42 0x361c37e8bad1b12 0xae4325866b0ace)) (q (w 0xe9c1e083c506d2 0x1bf470c8c1e804f 0xf141b4866b0ace 0xf321f8c3a70782) (w 0x1a6434b80a30306 0x9c5d685cf0e7a 0x15b42b38d8707e2 0xae4325866b0dfa))) (q (q (w 0xf141b483a70782 0x1bf41e08f510bf6 0x9e28483690cd6 0x28e00680071ced) (w 0x9e01386ed0e31 0x192c34f8d89190d 0xe9c1e280270572 0xda437e83c108b6)) (q (w 0x43407d8780879b 0x31ac7c686910976 0xae4325869f079a 0x4141d383c5004e) (w 0xda41e0866b0dfa 0x31fc6c383e8879b 0x1bf422d8105079a 0x9c34f8d890cd6)))) (q (q (q (w 0xf141b482b90c96 0x362439c83c1074e 0x192c1e280270d3e 0xe9c37e866b0572) (w 0x39f2013c3690782 0x1b3a112c225197e 0x174433942b98d36 0x34a42e78f4686d3)) (q (w 0x7021d3ceef1412 0x17147c741c18d3a 0x37b42b543c18d3a 0x2b1401343c5830a) (w 0x6141fc8ed2879b 0x37dc380864087d3 0xfc634686c3020a 0x1b7c5b283cd151d))) (q (q (w 0x1b745104027804e 0x164c08243cd92c6 0x3e3c62945fb9942 0x36ca30bc69d0b8a) (w 0x187c1ed466b9bc2 0x289c297858087b7 0x1a662e88b110d3a 0x17ee63587bd0bf5)) (q (w 0x1c44386871b18a9 0x1b6438d86388dfb 0x1c4637089368c73 0x29fc25985130e1e) (w 0xa0c4818b510f46 0x10b4438897501ba 0x33f47b985fb1bea 0x9c764861f048a))))))) (q (q (q (q (q (q (w 0x1a642e28f8f0f7a 0x3e341828c6b0d1e 0x13ac55945fb8d3a 0x4400680070c3a) (w 0xcc41228ca10492 0x1a642c9868f0bf6 0x1ef434e85c51f1e 0x147c68f45fb98d6)) (q (w 0x3b1c19e8daa8e33 0xda4347801111a6 0x1b3c30f86ff0e06 0xcf614886410dae) (w 0x1eaa130c09504c1 0x98466585550ffa 0x66c57e8da90ae6 0x1c4698ec51dc2))) (q (q (w 0x3fcc1248011001a 0x9c30f86130c76 0xcf42e885af0522 0x5e454f8ed8801b) (w 0x1b8438e426182ca 0x174414880111b56 0x194448c4369867a 0xe9c387463b9282)) (q (w 0x341b487b50dbe 0xda65048ec2801b 0x3434786d30596 0x36148833d0b9e) (w 0x3243818ced0c75 0x7c5af828f0db2 0x2540458091010a 0x9a4013806b14f2)))) (q (q (q (w 0x541388650851f 0xcf601387d1158e 0x442e8828f0c8d 0x21400f8225067a) (w 0x29e404a808b0122 0x1c6c148842700d6 0x17ec006869f0d42 0x282451f43a78c26)) (q (w 0x57c0b287188dc3 0x2dbc51e8227051e 0x191c36c8269060a 0x6ac09986e10b9e) (w 0x1a8438d8291004e 0x1a3c30985fb001a 0xa3e1a18c67074e 0xa3a1d3cd290fa5))) (q (q (w 0x1a7c30383a70c3e 0x175414885fb001a 0x187c2cf8ed8801b 0x147c5b9428f885a) (w 0x3d5a1d3c0270523 0x18e436945938b26 0x5e4134874e8c73 0x394c6f58513068a)) (q (w 0x1f844cc8adf10ee 0x9c0db81b1036a 0x174404e86d88363 0x6de0dc8a08813b) (w 0x6c422b89351411 0x1bfe216845f08b6 0x1bfa381c9571411 0x6c422b81b706b2))))) (q (q (q (q (w 0x10b422f845b1b3e 0x2763838705013a 0x28f43818f9d0b3d 0x9c04e836306ba) (w 0x116c6cf81b108ae 0xcf204ec42d08be 0xe44007801319f2 0x4343c140138012)) (q (w 0xc12e8feb02be 0x7c0098a08836f 0x116c0d8845713fe 0xcf66cf842d08be) (w 0x360456d863d1a1d 0x367c0d8833d08ae 0x274216845f08b6 0x184c5108d0e867b))) (q (q (w 0x115c6c08a0886b3 0x315434f82248dff 0x4c2c98d0f0776 0xd6437f89ff003e) (w 0x6c422b809d067a 0x10b422f845b1b3e 0x36040098900813b 0x117c6cf86fd0b26)) (q (w 0x54130828e844b 0x116c22f80270192 0x71c1d340c98c3e 0x324003828f8656) (w 0x10b422d81b10dc2 0xb2c18289ff068a 0x187c12582250c72 0x367c00985930e12)))) (q (q (q (w 0x32604e845f08ae 0x1a7c064808b036d 0x164c31c870918aa 0x2746cf845f0026) (w 0x315434f81b68193 0x22c2c986390e12 0x7a0dbcd9f001e 0x18f4335432b93fe)) (q (w 0x1c7436287090c3e 0x2542c986390596 0x324195433d9b02 0x6c404e8225067a) (w 0x10b422f845b1b3e 0x117c0098592813b 0xc141a2828e8193 0x5413080ca851f))) (q (q (w 0xa3c0138011000e 0x4c18282cb0c3e 0xcac06486390e12 0x8940db833d13fe) (w 0x367c0d8809d0a26 0x1b7c22d845f085a 0x1407b8d7c8027 0x17ec009800c813b)) (q (w 0x4e0b980ca801b 0x1b3c38485cf1411 0xee350803a8193 0x25e44a787110191) (w 0xec764861f0d42 0x4c43840c98452 0x253c6d28cfd1206 0x6de1418e948363)))))) (q (q (q (q (q (w 0x191c14b86c91095 0x20bc14584650ca6 0x15cc009855510e2 0x1a844bc81b112fa) (w 0xd740db890306de 0x1a0c4168981126e 0x25ec064866d0d1a 0x253c114803b1d92)) (q (w 0x7a411e870e8027 0x343a0d8c61f1342 0x8a401d8ec90c3e 0xd442e78979129e) (w 0x9c2fd8013060a 0xd7449b4013801a 0x8a401d8ec90026 0x20bc2aa4013801a))) (q (q (w 0x240c14b836f0ca6 0x24dc1ae81b71096 0xea40d8897d0ae6 0x224419383510b9e) (w 0x25ec4bc894f0026 0x8a401d8ec90d42 0x2604416868d0cda 0x9c2fd80c90d06)) (q (w 0x1c62009c6df001a 0x167c182842d119a 0x173c4ba84210db2 0x9c2898a090a4a) (w 0x24741b68979129e 0x3f34373800d0026 0x2242064c00d126e 0xc14779837f02d2)))) (q (q (q (w 0x3b2445885d10db2 0x36441a2835d06be 0x28ec2cf41b18e1a 0x108428485130e02) (w 0x3241f886c312ea 0x1b7c4bc894f1f9a 0x9c009891d06da 0x167a064c00d126e)) (q (w 0x36744ba8421085a 0x253c50485250a62 0x24741b6802712f2 0x1c04289800d0026) (w 0x38c38541b79a6e 0x240c1bf834507c2 0x14f42998ecb0842 0x16bc2e783050b32))) (q (q (w 0x6dc0d886cf0da6 0x25e44a789370192 0x15543fe86df12f6 0x147c3cd8557101e) (w 0x17ec009891d06da 0x26042b98027001a 0x25ec2ed883701e6 0x25f2064c5fb001a)) (q (w 0x38e00680c91aee 0xdfc1248a910841 0x37f42e783450a4a 0x1a0c6f28c6d060a) (w 0x20b42978ae71622 0x25f430980e3108a 0x253c28f879b0192 0x4c48e836d0dbe))))) (q (q (q (q (w 0x3601385fb001a 0x1692009c31b1121 0x156a064cc5307ba 0x9fc31a40e39676) (w 0x1c6459d8a448363 0x84c14041b78ab6 0x84e3ee84b083d3 0x8960b289531dfd)) (q (w 0x986236879f1eb5 0x5944a98177130e 0x3c844628a748503 0x31c53a428f9b8e) (w 0x5c44c38bfd1b8e 0xa3c45940c79272 0x24e41408893018e 0x32543758d608503))) (q (q (w 0x14e465e8491044a 0x254c23681870ada 0x1e241ab81651312 0x224a112c9390502) (w 0xa064c38177051e 0x224a112c939044a 0x22cc063c169018e 0x147c3cd4225844a)) (q (w 0x24141b7834506fa 0x1846f1428f987a 0x9cc53a80b9051e 0x241403e81e3174a) (w 0x2fbc3df8cbd1e5a 0x254c783818719b2 0x8944c781651312 0x31c4598939004e)))) (q (q (q (w 0x31c45989390246 0x24e406388b30502 0x21cc0bc898680c3 0x48c49c40b980c2) (w 0x31e0b280e502ba 0x21cc063816d1165 0x1844398f4300c2 0x61e6988938818f)) (q (w 0x78e7158c751ffd 0x402c778810b1969 0x49c572815d14ea 0x5cc0b688931166) (w 0x21cc05c80c71272 0xb4a030c16500c2 0x136436b40b98596 0x20442ad40c78d9e))) (q (q (w 0x1c8428f8c4e8217 0x1c7c12f41278bfe 0x35e4573422584c6 0x98e0c18aa284bf) (w 0xa060c68f690a65 0x1292147c0b30541 0x14ec2b442d38876 0xd5e13f8e50867b)) (q (w 0x78a1afc1ed19e9 0xb747a741e38312 0xf863e5855887bb 0x24621f8c7c31981) (w 0x2a3412844219a62 0x130c26387b28923 0x1e6c41c8c1c8963 0x1c8c28e859e89b3))))))))) (q (q (q (q (q (q (q (q (w 0x164e61b8b528a5f 0x18420e6c2870399 0x198c2ac45fb804e 0x1c6c5ff4639875e) (w 0x19ae01385748cc7 0x1e12361c6db1ac5 0x1e414a46c58d56 0x179a03cce2904ce)) (q (w 0xc3c4a4410b8216 0x1b8634e8f8c8d93 0x32126c2730499 0x18fc213465f8cbe) (w 0xf961f284728dcf 0x115c1988a0907e1 0x115e3548afe87e3 0x296a020c0410235))) (q (q (w 0x2f6a375cf5903fe 0x13e417646fd82fe 0x10ec28642ed89e6 0x10b41d58bfa89e7) (w 0x10464ee84108a1b 0x183237fc28311a5 0x2ca44cd47018876 0x1c1e26588628e07)) (q (w 0x2e2a384c76109c5 0x62c7b3470b84e6 0x214a386cc75197a 0x21ca388ca9f1516) (w 0x2c7a38fc8790c72 0xdbc2ac47258116 0x13c47ca4739804e 0x15f4738899e8e93)))) (q (q (q (w 0x2cd41938e348afb 0x17544a7474f8d42 0x2da427a832c8ec3 0x6cc67e86851966) (w 0x3cdc122432d835a 0x10fc20e44f5836a 0x1e061ea81ee883b 0x1e0e19384fb06a1)) (q (w 0x43c00187351b99 0xf044b3473583aa 0x2ce408285008f0b 0x2da43708c13091e) (w 0x34c447e448f9ca6 0x1eae06a84ae8f13 0x37bc71b47b58996 0x1ef604a8265165e))) (q (q (w 0x10823dfc36f0f11 0x209414a47c386da 0x8746c7433b8676 0x360407d8e6f120e) (w 0x75444b47e1812a 0x30c0ce47fb977a 0x1aac6c783c30d8a 0xf0e57d80951b02)) (q (w 0x1fec1e1882d19d5 0x113c37787e11d82 0x3a2457d43c388b6 0x1fee04a8d811cde) (w 0xcdc14a81fb1cf1 0x3dd4132878b041e 0x36047378afb03a6 0x25123ffc7fb012a))))) (q (q (q (q (w 0x3fe436894301fe 0x1c945ad82f70675 0x2bd43de81350432 0x1ffc00580ff05ef) (w 0x2e5c216845b0786 0x3fe3df80950f86 0xbde005809505ed 0x2e5a149c5130525)) (q (w 0xa4c3ff833b88b6 0x33aa149c7bf0f86 0x113c22d8577108e 0x1f0c07f8293172e) (w 0x22b207fc6ef0f7e 0x2545398e63026a 0xbdc6c78b308527 0xa4c0bf88ad0432))) (q (q (w 0x360407b80fb1cde 0x1efc3e180ff012a 0x5fc09c88ac8527 0x3fc1498afb02c2) (w 0x2bea07fc7bf012a 0x18c3c542938272 0x252c3fd809503a6 0x6cc15a40638526)) (q (w 0x2c5414a876f1d0e 0x277c5ad8d8f08b6 0x16c615894b1792 0xc0058af50fde) (w 0x2546c08afb00c6 0x12d411d85d880c7 0x127c35581d50e3a 0x2546c08e6f01ee)))) (q (q (q (w 0xcec3f0858101f6 0x8ee031894b0ede 0x86417b828300d1 0x8ec66c8135165a) (w 0x1f0c07f80631cde 0x18e3df80951b02 0x3dc10c8d8f093d 0x36043e18e6f01f6)) (q (w 0x2e5a07fc7bf012a 0x3f7438a8bc90a1a 0x71c07f893b1272 0x1f0c06880fb01ce) (w 0x97207fc0630f7e 0x18f414a41358006 0x109c15a85f1035e 0x39e4132878b1b9a))) (q (q (w 0x252405d800503a6 0x1c6c35386a1108e 0x3146a681351a6a 0x86604a8afb0e2a) (w 0x2bec10c8125031d 0x86649d809502c2 0x8643568ba10225 0xcdc73c421995f6)) (q (w 0x63c0e98f75018a 0x2bd409881231aea 0x3fc57d81610432 0x1efc04a8d810f86) (w 0x363c12e406380c6 0x29c13240c580b6 0x127c6c781d50bba 0x3ec73780c514e6)))))) (q (q (q (q (q (w 0x31604a8d8101ee 0x2540b080a7172d 0x3a6413240ff818a 0x18c0628afb01fe) (w 0x1f0c3df8d81012a 0x116c21340639a7e 0x3fe3a18a68818b 0x10aa091c45b2005)) (q (w 0x2ce46fb402d805a 0x3f45d041318752 0x8ee26484a88433 0x380212ec09102c5) (w 0x14ec37e42938d3a 0xcde139894485ef 0x36c46e38ab51035 0x73e34e81ce8677))) (q (q (w 0x37ea1a9c6ad06a5 0x1aac75c43c38dba 0xe861d0873c889f 0x3b9a286c31f1809) (w 0x47c5ec453b8a46 0x188e3118ba68e2b 0xef2392c0051c9d 0x3c3f743bd8e5e)) (q (w 0x1d0e10887ea8e7b 0x13d23dec3711455 0x1b7c5bf44f58782 0xb4e39682d28f7f) (w 0x2ea3e1caf900c5 0xe9422540bb8e52 0x112e350879c874b 0x1ea2204c72d0811)))) (q (q (q (w 0xdbc126479d8d42 0x40e3958102849b 0x17aa208ce530821 0x3bbc67f45eb8d76) (w 0x1aee35d8e268f53 0x18a3f5cadf1a1d 0x1cb407047ef99c6 0x1fee719806281c3)) (q (w 0x65a0d1c7290345 0x3e3c06441978d3a 0x28e0dc80a28193 0xbb20dcc58706bd) (w 0xf0419642ed89f6 0xd7e3558734865b 0x1aca33bc7210ced 0x1cbc68646b38e46))) (q (q (w 0x1be639386f88e43 0x1e5a0e2c69d0389 0xdbc7c147238e5e 0x4ee1c6813a8e5f) (w 0xb6a1c6c7310c5d 0x3bbc30042db8d3a 0x18be34d8a608c03 0x17020ffc1ff0d2d)) (q (w 0x1cac01545c186de 0x117622e8c328057 0x2ea1c0c0270701 0xe641d240bb8d62) (w 0x19c63938670874b 0x65a0edc37103b5 0x1cb43fc41978366 0x1a5e39686b886e3))))) (q (q (q (q (w 0xd620e0c3c10381 0x1ba412b43598dba 0x304c1968db884af 0x4945a1432d9bea) (w 0x1c9e27d8f5e8d73 0x68a395c4c90345 0x2b1449d41a38626 0x3f0c2978fde8e5b)) (q (w 0xf8480047318aea 0x1e5e35085768e6b 0x138a3fcc5751275 0x199a3ffc57519ce) (w 0x408c49d422d845a 0x4ae09588d28ccf 0x2026446831b1291 0x6da40dc3130a8d))) (q (q (w 0x1b2448c481f84fe 0x3d141238c6c8d93 0x260c7dd8c88848f 0x20864bd897f1122) (w 0xd3e456834f1295 0x1bfa411c68b1ba5 0xebc24246ff850e 0x20ce0be8fe2904b)) (q (w 0x29c241dcfb912fd 0x21d241ec48d13ba 0x21067ce88b502da 0x1b5a421c17b1cd5) (w 0x4944724847974a 0xfae24683ea909f 0x46a246c43b1289 0xe2c1fa43ef87de)))) (q (q (q (w 0xfd620c838b87fe 0xffe1698ad11049 0x30d203cc21d00f1 0x2d54308441982f6) (w 0x129421a8514904b 0x11a438644358952 0x20f46c3470d8a72 0x1f1431b48558b8a)) (q (w 0x146a42bc5b11dea 0x45a13ac07104ea 0x14ca08bc11d059a 0x1a0c60142cd8b96) (w 0x136626784d88a37 0x11d22b7c42d0add 0xa1c2e448598a36 0x6c621f81b08b93))) (q (q (w 0x216e6ff8e090ad9 0x228c44082811345 0x25b40b4816d02e2 0x5e4440485f936a) (w 0x192c6c448659346 0xff420385e290d3 0x37d42068c1287fb 0x3bbc1658474880f)) (q (w 0x11d67a28ae70a36 0xa8e2bd86e30545 0x250228dc1691169 0x24a22f1c9430ae6) (w 0x13242ba486f9bce 0x36bc06f8c5890e3 0x21ce0ac8f0f1d4e 0x15542f087fd1ee1))))))) (q (q (q (q (q (q (w 0xebc1f0841f03b6 0xf8609988e483b7 0x312220fc6a31b81 0x3da45d645e18d4a) (w 0x11d6123847490ef 0x2bb46fa81f31d9d 0x19fc25082e683e7 0x16641c787f70612)) (q (w 0x153c3c9855b1432 0x59461a88408613 0x2b9c5d28866871f 0x1fde341869b04be) (w 0x363442281ff04ad 0x173c37485770c8e 0x15b45d6852503ce 0x148c5d285211562))) (q (q (w 0x13b464e846e83cf 0x95e0928ee883ff 0x15d2237ce5704c9 0x35ca0bac43d02ea) (w 0x3dc12e44ed82ca 0x38e071863684bb 0x9723dcc6ab0f71 0x9a438c41398272)) (q (w 0x219e5aa871884bb 0x1a43dc1851ae5 0xc09c8dcd0e9e 0x24780809303a6) (w 0x99400186a1000a 0x10aa3a7c09303a6 0x1a843a783210e26 0xc52a474f8126)))) (q (q (q (w 0x21fe35083270012 0xb643f80350059 0x21fe01383370e31 0x10a2441c305003e) (w 0x10b443680810e26 0x24ec7ee85750956 0x1a840138945111a 0x7c39c8a7f005a)) (q (w 0x4e420980630e9e 0x104c031874f1106 0x1f7425640818272 0x15d60028db48957) (w 0x15966b9856518cd 0x1d3e1348f1d16a9 0x1844441cac5069d 0x9c20980630e9e))) (q (q (w 0x4e40bf887b0122 0x2372308cd7302ca 0x1594777861103ce 0x87a0f3c6a10012) (w 0x394c27684a5060a 0x13042708999166a 0x24209806306a6 0x10b40f386a1004e)) (q (w 0x24ea10fcc6708a2 0xb427687f91fba 0x319c216821f0272 0x79c013841300c6) (w 0x2043508218805b 0xb6276802d03ce 0xc0417d86a70569 0x4e600184988103))))) (q (q (q (q (w 0x17da070c27301c1 0x22c73e41e78bba 0xc04683ca8433 0xd4e7b4876c843f) (w 0x1c621e5c1770c45 0x6bc5cd449984e6 0xdbc0db860289db 0x121c37b41b784e6)) (q (w 0x32bc3d986790a8e 0x147c424879b06fa 0x147c40e86330b76 0x28b454082d28acb) (w 0x17de07585748bbb 0x1846090811f0fe5 0xea22c6ccdf0b19 0xea41d68ad71ad6))) (q (q (w 0x101c2708cb31622 0xeb62e283c11ca6 0x188e74d824915d9 0x3c9a3a7c4e70ad9) (w 0x1d74110476d8dc6 0x1db430a87170c8a 0x1b5a110c4510dc6 0xbd22e8c5d10ce6)) (q (w 0x1b5217ac6e512aa 0x3f144cd422d845a 0xcc19c8d7e8ce7 0x7541ad810f005e) (w 0x1a4c62540338d56 0xce603184130066 0x104c2d68713021d 0xce21adc6ab00c6)))) (q (q (q (w 0x3c8c0d043398b02 0x2b840478a988b5b 0x23c67d471782be 0x1db60bf8e588ebb) (w 0x39a243dc1851e1d 0x1a843f948858306 0x225e0c18ffa9127 0x368a38bca830e2d)) (q (w 0x2eb47ff47c58f8a 0x3d4c5d648999c56 0x3d2a291c7710a46 0x187c387489d8dd2) (w 0x9c06548a186ba 0x1e7e3cf856a8197 0x3082452cb7b084d 0x9546dd48a78dda))) (q (q (w 0x22ae18982e69153 0x1eaa459c43b0a5d 0xdac1ac44cf899e 0x9142e280c886b3) (w 0xb0e16186c48f57 0x32bc09382bf0521 0xc3c14842bf85be 0x6cc0954291995e)) (q (w 0x20417d871b035e 0x1407585f703a6 0x74c0ea80ba81d7 0x9942d084288257) (w 0x149450f46478c8e 0x10445428c74916f 0x304c7ae80c88823 0x39b245fc69d0b8a)))))) (q (q (q (q (q (w 0x1f1420e453b8a76 0xa6c23b8656883b 0x204c40a81110f5a 0x7b4316829f1032) (w 0xf44026801d046e 0x1d347228253076a 0xabc2ad8a190a9e 0x15cc08584010aae)) (q (w 0x4465da87e28217 0x218a0f6c66f024d 0x2e243f1423784e2 0x11d41668b1084a7) (w 0xa7e1448ee48537 0x672157c41f0fc5 0x1f8a166c121023e 0x1a742d340f381e6))) (q (q (w 0x107e39484a48803 0x11d629a81050a71 0x253a23bc6e50fc5 0x1faa316c3911796) (w 0x1b0c3f146e59a5a 0x18be31787e28d87 0x10021f5c3eb0ad1 0x1f8a394c69d1efe)) (q (w 0x19643f147ad98d2 0x1f1668b87e28cb3 0x1f8a13ac43f04e9 0x20c0b147eb9b1a) (w 0xd4e27d83529027 0x59e12281670c45 0x19fa40ac69b1f41 0x16ec21b863706f6)))) (q (q (q (w 0xdee013851f103a 0x250c49b87011289 0x9c1c444379296 0x38e01380e28713) (w 0x3f422ddc2831d19 0x192c15a48198a56 0x1a9e35387e2856b 0x1f8a352c6a50fc5)) (q (w 0xa9c3f1469b8d36 0x1a1e34387e2854f 0x1f8a345c68b0fc5 0x15ec3f146e38dc6) (w 0x160632585808af7 0x1f8a32ec65d0fc5 0x196c3f146618cc2 0xe0e01383828cb7))) (q (q (w 0xdf21c2c0270709 0x9c252437d804e 0x12a601384a8894b 0x1f8a36dc6db0fc5) (w 0x9c35f46838d06 0x1b0601386c08d7f 0x18d235ec0270d79 0x9c37b4635804e)) (q (w 0x18ce01386328def 0x1bea259c0270965 0x1a8c3f146fb804e 0x1abe32586ae8d47) (w 0x1f8a15bc64b056d 0x9c1bf46858d0a 0x18de013863686ff 0x41a416c64b1059))))) (q (q (q (q (w 0x9c27141078c96 0x230e5fa87e289c7 0x143a462c0271871 0x31b43f1450f804e) (w 0x23360138a52918f 0x1f8a467cd330fc5 0x9c28f48d199be 0x151e01385468a3f)) (q (w 0x15522a7c0270a9d 0x9c2ab4555804e 0x156601385588aaf 0x1f8a2adc0270ab5) (w 0x192c6c346898d12 0x26e013809a91a7 0x1f8a46ac64b1afd 0x358c3f146f18de2))) (q (q (w 0x236e3258d9291b3 0x35b246ecbb30fc5 0x192c6be48df8c96 0x1506325854091cf) (w 0x1f8a3d4c64b0f51 0x9c2c146cb8d96 0x163e013858e8b07 0x1f8a474c0271b45)) (q (w 0x9c2cf48ed98a2 0xf2632583c88b3f 0x397a477cde50fc5 0x31f43f148f18c96) (w 0x23de76887e291eb 0x1f8a158c2b10fc5 0x3d143f1476f8ede 0x23f657387e291f7)))) (q (q (q (w 0x1f8a332c6650fc5 0x9c1da48ff9e4a 0x19460138650876b 0xb82480c0271e71) (w 0x9c75142e1804e 0x24163258c789207 0x1f8a483c64b1571 0x331c3f149099d82)) (q (w 0x19fe013867e9217 0x209a486cfe70fc5 0x9c02c48278c96 0x2fe05f87e280b3) (w 0x12d21d2c3a50fc5 0x186c3f144b58c96 0x85610a87e28c37 0x272300c64b0c01))) (q (q (w 0x192c0cb409d8c96 0x1c660138718832f 0x18ea2e0c0270b81 0x119c3f1463b804e) (w 0x244658887e288cf 0x1cba12fc25f0fc5 0x9c31c472f804e 0x8ee013823a8c73)) (q (w 0x1c7a384c0270e11 0xcb43f1471f804e 0x244e7fe87e2865b 0x1f8a48acd5d0fc5) (w 0x9c39844f589ea 0xbb632582ec8e63 0x1fe23ffc0270ffd 0x9c39a47f9804e)))))))) (q (q (q (q (q (q (q (w 0x91e12387e28e6b 0x1f8a42cc8590fc5 0x9c41248239046 0x207e013881e904b) (w 0x6c242bc02710ad 0x9c40d41b1804e 0x10d601384349037 0x9720a3c1470fc5)) (q (w 0x1fdc3f1425d804e 0x215632588548fef 0x1f8a17ac2f50fc5 0x192c19c42a38546) (w 0x126601384988673 0x76a433c02710cd 0x9c0db41db804e 0x15d63258574836f))) (q (q (w 0xca116c22d0fc5 0x192c2fb40338c96 0x16362c687e28bef 0x1f8a48bcbf90fc5) (w 0x9c2b241ff83fe 0xeb61d687e28acb 0x1f8a0bac02702e9 0xab43f142218442)) (q (w 0x17862f087e2855b 0xafa184c0270611 0x9c14842bf804e 0x3ae32580ea8523) (w 0x107215cc2b90fc5 0x9c438441d804e 0x42e013810a8c97 0x1f8a013c0270d69)))) (q (q (q (w 0x59c3f1429b8536 0x1ad640a87e282cf 0x1120c6c8770319 0x46408d81f70302) (w 0xbac06080bd000a 0x11405e83ee808b 0x1a8401d86d7056a 0x96c49d403b864e)) (q (w 0x1160478089152a 0x1152060c0f1169d 0x24ec3be820f0552 0xc8400880f1000a) (w 0x3040228327064a 0x47c42040119332 0x5940b0815d010a 0x3062cf89a4808b))) (q (q (w 0xe9a08cc30f0a05 0x87464f420f861a 0x12ca12dc0030112 0x48457942a9885a) (w 0x2bdc579819a856b 0x15cc78942eb9b96 0x16c28543ef8ab6 0x1bb436f82270c4e)) (q (w 0x169a02dc23f0bda 0x22e211fc71b1152 0x250222ac8bb0b06 0x3912281c9430b06) (w 0x1e0431945ed8b62 0x3ed448c46278c6a 0x120a3c0c9431282 0x10ec46247e39062))))) (q (q (q (q (w 0x24ec34b8936902b 0x103c0a44871928a 0xb2c19741498752 0x49423b8bfe8597) (w 0x17cc5a28948865f 0xa2c7d982411082 0x6d40d681b304d2 0x156a0d6c5250a62)) (q (w 0x6b4696428b9432 0x2f1c0da8a090c3e 0x1edc32441ad8222 0x119c12087d30b9e) (w 0x91c34188ef0a5a 0x187c0da81ad0d36 0x6d40f841ad8dbe 0x24d436f83bb0482))) (q (q (w 0x7c636f83bb06ba 0x1f3c4038c8508f5 0xff424083950ed6 0x1ff441788110b1e) (w 0x156c2b984e307a6 0x257c0b8859f0aaa 0x1e141e688af12ae 0x1ac4315838712b2)) (q (w 0x167c2168d9c848f 0xe5630f8d9c870f 0xa0c19580710ca1 0x21d437282d904d2) (w 0xe1c4cd839508ca 0x28243828529001a 0x14940f8866d048e 0x187c0da85130a62)))) (q (q (q (w 0x3636f81ad06da 0x192444a830d04b9 0x13044ee8d790952 0x28242e7852d001a) (w 0x14940f8866d048e 0x6d430f85130a62 0x6b41b6851f0fca 0x9762358d94801b)) (q (w 0x173c12e88410019 0x7c433682471412 0x187c0da836d0a26 0x35c40d685310a4a) (w 0xb74329400d8dbe 0x250c2f18e45074e 0x155441787fd1282 0xf6c67e884106da))) (q (q (w 0x24d46fb85af0cda 0x3dcc11e882d1342 0x228430f870f068a 0x1b1c0da868d035a) (w 0x190c36f800d181a 0x187c006870f0482 0x5c4396400d8dbe 0xb6445686c9074e)) (q (w 0xd8c1ae834506da 0x6b436f800d0792 0x6b642f88c0801b 0x6d645681711275) (w 0x7c64578169111d 0x120a11ec2111e29 0x1d14418880b07ba 0x906183830b0ed2)))))) (q (q (q (q (q (w 0xdfa123c26d1ec5 0x97618786bd13e6 0xe0c3d18a7f0965 0x132433842dd9346) (w 0x3afc0bb851a8657 0xd8e298852506bb 0x5be456816f10d9 0x22e21c3c5251081)) (q (w 0x23021cac99b02e2 0x94a1ddc88102da 0x7e405143c9986e 0x23c80f8a9483f3) (w 0x5e454a43cd8112 0xfc08e4015802a 0x4763838874807f 0x1b8463582cf0c45))) (q (q (w 0x31a1edc2870506 0xc3c1bf40c78d32 0x153c3d2837c87bb 0x185c0e0886886fb) (w 0x23543e344678d3a 0x2e04569855688d7 0x12a6698893e8907 0x15d228dc5ff07dd)) (q (w 0x84c2ac457381fa 0x147c3cd872e8427 0x1a0c142401f803e 0xc6c44982fc850b) (w 0x5ec7324617860a 0xea625483a88c3f 0x2822299c4a90a65 0x12a455846498952)))) (q (q (q (w 0x1b962548b9e8d8f 0x412382c4a91445 0x12a45d241058952 0x1c3e2548c188e0f) (w 0x334a396c4a9119d 0x12a4003472f8952 0x1dae25488d2800f 0x1052270c4a909c1)) (q (w 0x12a463f44158952 0x1bc625486f08f6f 0x27723e7c4a91abd 0x12a429547d38952) (w 0x201e25488528a57 0x2a2a418c4a91af1 0x12a429e48538952 0x217e2548acc8a7b))) (q (q (w 0xcc243bc4a91bd9 0x12a455543318952 0x223e2548db29103 0x3b1a29cc4a90a71) (w 0x12a45d648938952 0x22a62548e929143 0x2e72457c4a918e9 0x12a423248bb8952)) (q (w 0xda6254836888cb 0xfa2051c4a90145 0x12a41e243e98952 0x78e25481e2878b) (w 0x38ea12fc4a904bd 0x12a413148c58952 0xa06254828084c7 0x114a467c4a91f65))))) (q (q (q (q (w 0x12a41f844538952 0x234e2548f5087e3 0x1c4232fc4a90cbd 0x12a417647118952) (w 0x2166254885885db 0x211a41ec4a91079 0x12a438648478952 0x1bfe25486fe8e1b)) (q (w 0x21523fbc4a90fed 0x12a431148558952 0x11be254846e8c47 0x148a44cc4a91131) (w 0x12a43b845238952 0xa6e254829a8ee3 0x4c20c6c4a90319 0x12a407541318952))) (q (q (w 0x1046254841081d7 0x3d521a9c4a906a5 0x12a41ac48ef8952 0x59e254816686b3) (w 0x206223ac4a908e9 0x12a40a448198952 0x246e2548e3c8293 0xf6a0fcc4a903f1)) (q (w 0x22bc3e743db8952 0x12a61cc83a3073a 0x1f123e7c0d51155 0x122c78148ab8d36) (w 0x49c24183a70bf6 0x143c14b862e824f 0xd62245c6db01aa 0xe0c1ee8269068a)))) (q (q (q (w 0x3cfc12e462f861e 0xdac2d783450a7a 0x976309864306b2 0x24ca1b5c1831131) (w 0x8bc3ba46439a62 0x22664ef885e8eeb 0x1cfe42f873f11b9 0x3c3a20ac5290829)) (q (w 0x1194322452982fa 0x247621784b291bb 0x376207ac0f51851 0x47c00580050e2a) (w 0x5f4508411f81e2 0x24963a38510923f 0x1d1a496c6e90401 0xdb448c87170eba))) (q (q (w 0x61443647179482 0x1e5c2f1475d9276 0x6ec095859d1292 0x10f443680831972) (w 0x1f5450c87e5094a 0xdb448c80630fb6 0x1d1a095ca411282 0x20c65c881303a6)) (q (w 0x24c6520836d1232 0x4943af8c81031d 0x1ac00c81630002 0x24c443687c300da) (w 0x1214257847901a2 0x232c1b6893b0256 0x18c4a083af02ca 0xd3c399406d8c86))))))) (q (q (q (q (q (w 0x144c399412b9296 0x298c284894b069e 0x1c6c35089491012 0x1d1c0e9857516e2) (w 0x29041b6891902c6 0x20242308846890b 0x1c6c01c8641060a 0x179428883f30bfa)) (q (w 0x6ec13382050bce 0x20442cb859d0b5e 0x250c2f187631432 0x1240f587df0fb6) (w 0x3440a88e6f095e 0x232c1b68919090a 0xebc4168935127a 0x22b452080631282))) (q (q (w 0x22340c2886d02fe 0xe6321806d0306 0xe84024c8a10a15 0x290449a82590743) (w 0xc8437f83a087e7 0x1a841f983010606 0x290449a836d1232 0x144c292812a87e7)) (q (w 0xfcc4a488090a16 0x60c01c815302aa 0x3cd201cc06d02fe 0x20242d886c113ea) (w 0xe12036c0631292 0x4ae41487a51106 0x2e2c0aacac51295 0x18c21f827f0256)))) (q (q (q (w 0x1a842bb89430f32 0x211a095c36d1232 0x392c466853b0b5e 0x2b0c4a589050bfe) (w 0x21b421f8941126a 0x1e640318717030a 0x1a842bb85e31286 0xfce520836d1232)) (q (w 0x39b4714866d1be1 0x17fc72584ed176e 0xfcc36f894b120a 0x250c095830506e6) (w 0x10fc03686a10aee 0x6140c1886d04fe 0x59449a8a4102fe 0x1e640318941075e))) (q (q (w 0xdb448c87170072 0x264080818e8257 0x1d7c092807301b6 0x1cec00081630eae) (w 0x1ac0688019009a 0xdc43fd881508f2 0x1e64095893b07fe 0xdbc03183af0072)) (q (w 0x1c5c0b288cb06da 0x3fba000c6431282 0x2464031841301f6 0x225c7d4404d86da) (w 0x19b42a5859c80e7 0xbfc36981bb052e 0x188206dc6a10602 0x10b44a285670a42))))) (q (q (q (q (w 0x20043e58ef52002 0x29040dd82590b3a 0x1ac03183af126a 0x9a47248d848257) (w 0x1e943e583851dea 0x290403188031002 0x16bc3d4850a85ff 0x1b7c1a782ff0b2e)) (q (w 0xc846c1812b0a22 0x15dc2f180db060a 0x25041d7816502fe 0x204c43684c100c6) (w 0x15d43a3816300d6 0x24e400080730d42 0x24645208717009a 0x222448240db86da))) (q (q (w 0xc0408d82590076 0x1d4c193850d017a 0x2a6406d893b1fba 0x1d1c409816315e6) (w 0x1a842608a410aea 0x13449c800100e6 0xee1b689190e2e 0x1d0c1d486911b05)) (q (w 0x3cd44a28aff10d2 0x27842d7881d1c4a 0xbc42ce83510da6 0xebc49a8a410376) (w 0x54435080631272 0x246407b80f11532 0x1c5c0c2886d06da 0x360c3a18bba817b)))) (q (q (q (w 0x178c0c280bd0896 0x2a647ee81eb1276 0xec07880f701ce 0x13044a0882d1482) (w 0x24e400080730d42 0xdb448c8717009a 0xee35387c48003 0x6000836d1232)) (q (w 0x4026c6ab0f89 0x239205ec36d1232 0x2f446a83390e8e 0x29041b689190002) (w 0x19845b885108003 0x2954625835b0112 0x24d419c8751089e 0xdb448c86ab0396))) (w 0x5ec0011482 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12483625023),(3,98967590600839),(6,139104395567159),(8,9187487455640946892896),(9,927825094242844729),(10,8264798949741574537249),(11,24846642993039092099235815724867576661325478240270),(15,74960116214655343269478432),(19,7708226811039945284971416212938800),(21,626473225859240709792163364896),(22,136903090692231),(24,91819959500935),(25,69823804974949733793914995),(28,596756619033095071866708222015),(29,1499250),(30,1008923428546789520),(31,65288783381669163635449991),(32,65289410679054060817121415),(33,85772108693537),(34,1008920126051999777),(36,123708481487002),(38,15503646834),(44,9150666050926625734753),(45,16846266539),(47,100615851294873),(48,14362001441),(49,639039),(52,4888573273646399558665425487249547),(54,614074480144479858402940936209),(55,12322888955985366491143),(57,1117010367815622745),(60,72544219934816898037104779),(63,1040428282691068039),(64,56221839838157080735432850),(77,517249969341432039186687935647780430217282),(78,9076635854412245426291),(79,102265051611169),(80,1925259),(81,810744151738220686),(82,8855378505021028368525),(90,113809990828177),(91,247614002861602096447494873094),(92,1121531562716274869),(93,1035928528602734689),(94,128658364121151),(95,124257096065138),(96,76170591335563596583649312),(98,132506252337294),(99,5132066198221267018540898227503256),(100,74357498236005668575912142),(101,30789479956497),(102,4462655056206179551408873255616652),(103,557138306314228841378277933192),(105,9224430507022760493195),(110,1008919575892967457),(112,34155991763778153507840032),(113,508963937866727472),(117,5131994379562998022733941273845875),(118,1107986675685130387),(121,139104932872306),(122,1040449725315604627),(127,72846267147482892032663712),(129,11806461176816637050897),(130,1085491219483205826),(131,76171514222283411542409331),(132,102264178589712),(133,11327920130544305618217787722030965290764719144994),(135,74357461319992925412966534),(136,1802354),(137,118209782177926),(138,1085468127255666827),(139,7969808679346279465096),(140,309521584070553913464782585885),(142,8264825971336050040848),(143,927842140230492307),(145,1139543211977072800),(147,20771621605576233774097300763688845344),(148,102265118744710),(151,972879786375585878),(152,72846082657523057020125360),(154,1035945575932190859),(156,8634008573885799587975),(157,2332724718724998253256490438705158),(158,1085468127255675049),(160,927821796849270862),(161,75566534713556295235354762),(162,121508719665298),(163,16980303986),(164,4462655062553778140785109888090264),(165,1053965467771551777),(166,1053965468308422689),(167,8301994203254759858316),(170,15101018236),(171,2072733),(172,96217536315537),(179,616568497394396770397150576754),(181,932345738918305937),(183,837755302262349857),(186,3579064710501731868689),(195,1753174),(198,123708078497937),(200,9150670557278186627245),(203,75264524642086874934255731),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,299616551934913580619228512281),(210,14905419600110310195234),(211,132505043869835),(212,873793445264703622),(213,873797843311214726),(214,1139547055636545569),(216,1657386792527716369),(218,123157785837601),(219,4464621025927287398432),(220,277330306866150144393750085666),(223,2089335797133173826439968242941962),(224,75264524642109967430238414),(226,623997044324487282064853745838),(227,123155504037921),(228,10846928735012546469894),(230,1085463728806281351),(231,1121523314097250473),(237,264950301457015742814237351950),(238,5030646720749015262794151195918470),(239,7158160955549188022410),(240,1035927981128999046),(241,1085491218274820249),(243,9224435015573411848331),(244,1058442131310518414),(246,37783396492999086156791868),(247,297137347494716231541116469282),(248,107212853936161),(249,616568497394419296642832711854),(252,1049437680969285774),(255,75566128835648177973624946),(256,16779059357),(257,1040455771153162409),(261,30225064158939170161885194),(262,1342130966025822218),(263,279256165937053721),(265,391858252256100374),(266,9224480029577976397938),(267,138554573152482),(268,126458200187019),(269,1035945575999725768),(271,8486434621845811880075),(272,596758131813890283707076526194),(273,9076834030390720249999),(274,8486322025807343861928),(275,1053944578930204810),(276,1121528812863414441),(278,5071218969410422687725250380226674),(280,12987016787981905813536),(283,684626311486234648),(285,12987052816778924843040),(286,932341891634405515),(287,41875773348793196222076787438715764907),(288,33801217365467661710479232388333880489371964375074),(290,1121528813870252205),(291,3991996744684384869592982791661288652735299618),(292,124806650757288),(294,1360149213027319846),(297,1261682),(299,10738704519),(301,1058472368484507787),(302,42041724009302902393496153898361479200),(303,76473745488014991617630322),(304,8892344060108602605713),(305,1139534414675984537),(311,13577348635934796931113),(314,34155954825249060334985233),(320,1139534413803233425),(322,626472924587552504399084978290),(325,2940990),(326,1085469776858718353),(327,282280554021248159845097685015),(328,8295815049477050219873841153589280),(329,1121523315976298665),(333,626472924587511969253659525234),(335,1085495067438080145),(336,282280554021248159845097685010),(337,9076856557181527548018),(338,9224430489429634793606),(339,100617462112370),(340,1585381974309830688),(341,13577348635934461648913),(342,1107986124788359282),(343,1058472919313989746),(344,75566940541914371100655730),(345,3187027),(346,96217804750987),(347,837769598262722675),(348,1121530463204868210),(351,67959316865511071794808827680395640864),(353,8523229028602338467990),(354,6863013036623255052377),(357,1116996623853338792),(358,873792346491412614),(360,123709018054801),(361,12987016787981637378080),(365,616566985868164852638689968280),(366,5030592215114383265172569733857312),(367,15089945614031377539106),(368,7140032177226189398194071995605024),(373,74356870794473143698374802),(374,76473229073769164979773555),(375,9335169526511208620205),(377,37783211921947516931080224),(378,1017931725769457778),(379,139103322054813),(388,11053877419088275192193349978912437587221630205986),(392,5756041752418271895585),(405,36574175471427284665614392),(406,5111783787106199814651092227203186),(407,15100780658),(408,1085484072456282306),(409,9799024774),(411,131953877983279),(413,1053930284003762282),(414,1139534415279685789),(415,1085494517279613073),(416,1080947483117223969),(417,13960339595),(423,138550948626493),(424,1121523865061097655),(425,9187491965286881632401),(426,307039355139001662269479469084),(427,13577366650333239713809),(428,1139543212648005808),(430,123155772538913),(431,571996610354788220889556443309),(433,139103053217825),(434,851282595698516124),(435,138551150198940),(436,1139544859566686396),(437,132506252230809),(445,36574175403863393710882849),(446,34088887451696),(447,1441185969646010400),(448,1441185969645944864),(449,1441185969377509408),(451,1139532212229767201),(452,11806425148020893351983),(453,55497419007054343252594314072614830150),(454,36574175444400737421295648),(455,123154967150625),(458,1035951070067343393),(461,118209245290641),(464,9187564039925631680666),(466,9335151508813828956274),(467,34088887451680),(468,116561924391106),(470,75264709154589449443999858),(472,5111783788617615348096607863570604),(474,279249568330498086),(477,1116978479159509025),(478,1441214007192444960),(479,9150666051479267893455),(480,136905372786883),(481,1139544862318485692),(482,1013430876666085521),(483,5050929127632362424119702314148009),(484,12214747190),(485,6752206471939576045596),(486,1008902533597487137),(492,8633913992795529773222),(493,75264709154589449511116975),(494,11806461176817912307744),(496,1925267),(497,932341339932147846),(498,8855446081008154804368),(500,1139534415279964305),(501,5050929130352630035238450525438112),(503,4243237584543737692202),(504,9335137998013873119426),(506,6774587281134563385326454354542662),(508,123709555286161),(510,1630361895557537869),(512,1121523866068074662),(513,74962256293694518452109446),(515,1121528813870227632),(516,15200626076826045120544),(520,72846082662016759163519133),(522,5132068675008003069521575332610242),(524,10537345166),(525,1504246261309063182),(526,34155991682703462462791694),(527,12987052816778656350240),(528,1490998),(538,8276094665860160089353458796740640),(539,623994323983012606580040908848),(540,69822624248208381634109583),(551,1040432681274720431),(553,954878033860771985),(554,579425457376087913271931486236),(555,16980435159),(558,15101190289),(562,1085484072456175761),(563,623997044324473768516387455091),(565,5030646718027566929449748637237363),(567,74962293209700666021634190),(570,75264524615085619342999709),(571,2056306),(573,111838108835827811588161620),(574,114852565094406983399596124),(577,4612194984015327379516),(581,626472919716922925827060326425),(582,1080966171660525647),(583,616566985868110797346587410584),(584,747788326140383911643862843406),(588,508940846511808544),(590,118211393020039),(591,1035945575932084358),(593,1035945575932059782),(594,1585320401054597152),(596,1085491219013042333),(597,1932092624492707862),(598,1540279456911474710),(599,1540279456911376406),(600,123314123386405015691821122),(601,1585320401323032608),(602,8523413677836462268531),(606,4464548965584940433470),(607,8486470661088325591190),(610,122408203798455938494070850),(615,12618117929805699014681),(617,123314123386405014953541657),(618,13892763787),(620,1020135437826175645975656529945),(622,1020099166546597742856253079584),(623,562984041503260701),(624,1121515618656944322),(625,436899747295903776),(629,1121523315976560841),(630,131953543487632),(631,8265118744350733107257),(633,299615645461932311582263738393),(634,9187564043226246914162),(639,76473708761182573084483798),(641,70730646787462470421692454),(642,29319845722915176140111904),(643,4612231017210124419128),(647,279253966913945622),(650,123315045737123898500644930),(651,123314123386407213708361757),(653,37783175123059703584112682),(655,3383358),(657,1121528813467484320),(660,96217804783761),(661,121509458231453),(663,4612122911575868964893),(665,1139534415615557826),(668,9187491972985744785565),(670,1139532215182966941),(672,4990042271138185103337520066846835),(673,135253017944150),(674,12987052816778052313120),(675,544999332492329016),(678,37783396497502685851615294),(679,3539006),(682,3440702),(683,3407934),(684,3506238),(685,3473470),(686,8296332496021207130562548075782162),(687,103375628089503363965288518),(688,1504253408134668358),(690,1393961290351289868872409633420785229786054690),(695,1013430876934242385),(697,74356870844021537101635699),(698,74355800919350063341297779),(699,2015467),(700,4612194984016132833342),(701,129208120270962),(702,1080987069696835665),(703,16577749207),(704,15705333875),(705,4243233078742872473638),(710,75264524642110517722882162),(711,522480785270915134),(712,53330005327897),(713,16577380406),(717,108202698242195238399959087),(719,436899746759032864),(720,128106460790951),(725,4464634545523806371902),(726,70730536107031019956355210),(733,1085496714558021798),(735,13282160193960348811304),(736,1072130429711229515070120919054),(737,13282196226605859799080),(739,1085494517279621265),(740,9335137998015349252265),(744,9187586566721338212521),(745,4612231017210392854588),(746,13960339651),(747,623996742093032377854448730280),(748,74962477695182193261084838),(750,34155733468823775514845216),(752,118207097659506),(753,1053968769125081187),(757,9076834030941080502472),(758,108203325485551235583762470),(761,66524144861216),(762,129758144544938),(763,74355800919350063542624371),(764,37783101309046415067316241),(765,34088887386144),(768,5111783788617578445616106744381555),(769,4464548963385447268384),(770,4464548965584470523936),(771,1035945575999725773),(774,4612194984014522073136),(775,4103505916690493054526937070523963172245274690),(776,1116979029653635192),(779,453139857702398665503816491033),(781,9335174026808475754610),(783,96217804775563),(785,75264709154589447095156904),(786,76473782561672416254722220),(787,61146921975065661993044060364001869858),(788,1135039063399170220),(790,132506252238926),(791,792358098593123057195790295072),(792,4612122918174683807776),(793,1657386792527921200),(794,1657386792527724592),(795,1657386792259289136),(796,3800425643785434152982),(797,8486340043495864393742),(801,67),(803,72845455409661261185933454),(804,139103053611202),(805,4464548962835691454496),(806,16712032487),(808,463901001410535438),(810,544997681010171936),(812,135806129561714),(813,138005152817266),(814,134705409581170),(815,76473745654670719161221198),(816,138003944464498),(817,135804786811034),(818,9224493557419087405170),(819,123157785804833),(820,62126433886240),(821,436897547735777312),(824,4464621029226359275576),(825,8486511163792654278743),(827,4612208498113751253054),(830,13724918087124272185396),(831,544992735422562360),(832,10884029392041627942946),(833,139104933027954),(834,136905641074802),(835,136905640812658),(836,139104060350578),(837,139104664068210),(841,14429921343),(842,8523269561548874711178),(843,4169401058206027333664),(844,9335174030110903435433),(845,16712130674),(849,16577781874),(850,16577650802),(851,16577388658),(855,9150697576126098096243),(857,4612122915973915475997),(858,1121515066619011186),(859,118208238592135),(860,10537345174),(861,9076847549436611190990),(862,1693419988130267192),(863,1693419988130136120),(864,1693419987324829752),(865,16980435058),(866,1040432131183337622),(867,1013426478418354370),(868,136351925583929),(869,75567051222394756477927538),(870,9187586562323224404118),(877,16980598898),(880,1121528813870317752),(881,16846250098),(882,1013429227600052418),(883,1085495617193910414),(885,1139543212648169641),(888,9335174016915689980018),(891,1711436585663037532),(892,4464621029225822404656),(893,1711436585662906428),(894,123709823721629),(896,37783101309056311812931632),(897,8634112177563386011744),(898,74962477695182193261347014),(899,1121520016837673154),(900,9224065644529610899488),(901,13577366650333239574575),(902,9187491965286881665169),(903,1013429226861772953),(904,9335174021313199620256),(905,1107994922089635975),(906,100615851237521),(907,12483559487),(908,34088618950688),(911,569517100915682962544873619472),(912,34155991687202664580775968),(913,792351447766887042227961823264),(914,1035946125621125267),(915,139104932864153),(916,75264192600716638309195950),(917,36574286124867380379582496),(918,9298276035065322045554),(919,76171514199766513923891408),(920,623986463087249792682428973088),(922,34155954825249060804501518),(923,14499438098204019736582),(924,3506223),(926,96768768565387),(927,1139528917117845618),(928,14942159955973048975366),(929,132502896615563),(930,15089887040847405711394),(931,12483518598),(932,9335174032859279827128),(933,16779256023),(934,3547439),(935,1121520016703488160),(940,132505044304017),(941,3514641),(942,102265386696720),(944,13960241230),(946,132505581248713),(947,75264709082511512360452249),(948,14794739135668052885538),(949,76171514199764863985320051),(950,123707340333203),(951,16980041842),(952,9187564039927376658592),(953,9224430507024505487498),(954,262473513724727971823355183114),(955,12550668438),(957,132505044328646),(958,123155705282656),(959,113811266068615),(960,886435798775119776134854410287),(961,1121523865665069209),(962,136904701403248),(963,113810192122001),(964,1425454),(965,8633913992245169733770),(966,9335174030110903509197),(967,8486322025257252348046),(968,136349642858551),(969,3547447),(970,3350841),(971,16712032439),(972,1966192),(974,9187564043223428407462),(975,8892344067806392090784),(976,941349639235444878),(979,72543260713132264395063438),(980,76171514222283411877986419),(981,616568497394396775895111680173),(982,16510705778),(983,3318099),(984,14942313105852063088706),(985,15052993570294320398402),(986,12618009843414642122777),(987,8892344074404871291040),(988,1040455772629557383),(989,114363101986887),(990,11142297321521979711530),(991,2072781),(992,127008090284239),(994,2015346),(995,74962477487990216754020486),(996,3481935),(997,3514703),(998,10537230429),(999,93696215524046854884212761),(1000,1035908187906162790),(1001,121510599205058),(1002,3383639),(1003,13577312604388260962351),(1004,3449175),(1006,3514711),(1008,1058459724167897239),(1009,990463861641951598581708652594),(1011,10403004550),(1012,123705327009934),(1013,16779255922),(1014,1080944184179867760),(1015,299615645461891783584133873686),(1016,702641815480746012),(1017,1116972981198831736),(1019,626472923665098192828168077426),(1020,8264979062936450875424),(1022,3449191),(1023,623984045235574534627597467680),(1026,873798944500670602),(1027,9335174021313266729120),(1028,136351925338169),(1030,118211392954503),(1031,3416427),(1033,96217603424401),(1036,109964183183499),(1037,4464634531777159290905),(1039,36574175408367542355623953),(1040,5030631862445306618670890688569376),(1041,9335178522162302787698),(1042,8855220860884745682976),(1043,74355800923858062693179507),(1045,13208332681418425950255),(1046,15436898419),(1047,3449203),(1048,1121515617918664857),(1049,100615851221127),(1051,15705358563),(1053,8855473096552094556231),(1054,8892375600152152965314),(1055,127008023109774),(1056,123155772473377),(1057,12282208409),(1058,16712130787),(1061,74357424237336549335089320),(1062,9187586561223712907414),(1063,1925277),(1064,1121523315305160857),(1065,9187491977934554128578),(1066,623997044324473765766668763251),(1067,299615645461887276137289482254),(1068,76473745677178270326816882),(1069,9150666052578712027296),(1070,1925340),(1071,16980181186),(1072,614090803299830711702534996000),(1074,1117015862554853409),(1075,8855220860884745650208),(1079,8634112154473641828406),(1080,72543814246066556087287840),(1081,8892204438073719857297),(1083,1013426478418247825),(1085,123706803437713),(1087,8855274858999894630432),(1088,8892375602350840627376),(1090,123707340308633),(1091,684627416971264024),(1095,810744701695393960),(1097,98967590625448),(1100,139102114037902),(1102,129207784390830),(1104,123709890822338),(1106,129206576603297),(1107,1532061),(1108,8302030247998388715677),(1109,2039922),(1111,1013431425616593053),(1113,37783101264010418793480221),(1115,1139543212648308917),(1117,9150670557827942711496),(1119,75264524642109967967109296),(1121,1108009767442530418),(1122,8302003221452083970208),(1123,1139547610761887858),(1124,11806461172968749006865),(1127,98967926169768),(1128,9187564043226247241842),(1129,1085491220087185602),(1130,1040433780785995891),(1131,118208238690451),(1132,16779108466),(1133,9298280544710786883699),(1134,8892393609601316421777),(1135,4990042271138185103337520066773107),(1136,13577348635934797389872),(1138,1925274),(1139,74355800919345115539062899),(1140,13577312602188029493265),(1142,71032952232058840738758770),(1143,9187491972986416152736),(1144,138003944398963),(1146,9298285049412408860786),(1147,1139547610493157490),(1148,1134987379708313724),(1149,1139547609687883890),(1150,1139547609419415666),(1151,9187537021625127215218),(1152,1441182120080048145),(1153,113648177709826069249294392),(1155,4990042271138222037374558685954163),(1156,15772082290),(1157,58639691477375343364489330),(1158,1138802),(1159,8855446083207043350670),(1160,1139547610493419634),(1161,1892466),(1162,16778977394),(1163,118761685434482),(1165,1013431426757615810),(1166,12986944727638216384544),(1167,707147614735442062),(1170,16778739846),(1174,15772426397),(1259,100949475365906288218857546),(1263,13893181582),(1264,3383655),(1266,9150621011627119288416),(1270,113813211979918),(1272,3449209),(1286,13577366650333038239821),(1292,3481959),(1294,13208413754460270772294),(1298,136352528539703),(1300,1058448728514674830),(1302,1441214006924009504),(1304,13892698183),(1305,113811198836883),(1306,309521584070535899066608844832),(1312,12483674175),(1316,123706803404945),(1317,118209782169742),(1318,1396182408629731366),(1320,118207634554904),(1322,9076671883760161308810),(1325,1139543212648366288),(1326,1044962122311065775),(1327,1121523864993988761),(1333,16779108567),(1335,118208238665881),(1337,113811198836890),(1341,968387181864411271),(1342,968375636992401550),(1343,3514721),(1344,2892097),(1346,1085491219751575712),(1348,3449143),(1350,1080966174814380079),(1353,10537361542),(1354,1008886590141939808),(1356,102264380407942),(1358,837755302799220769),(1362,3481903),(1364,11745362059),(1366,1532051),(1370,10738606219),(1374,11806425144171730042905),(1378,2072801),(1380,9298244509318174744777),(1383,9150593984536427307062),(1388,113810192154763),(1389,113811266068650),(1390,14315123807345938333762),(1392,96218006110347),(1393,87971467567251),(1398,9187586566722344992934),(1405,113811198787734),(1407,2072822),(1409,14429716627),(1412,3383631),(1415,1896072624640409638),(1417,596758433233301074223443673120),(1420,1044962120432017583),(1421,114363102257291),(1425,135255433961638),(1432,8892366589103936233606),(1433,9150670557827942449320),(1437,3481969),(1439,1135039063399211180),(1440,1080987070167130256),(1443,127007553347719),(1444,10537320590),(1446,132502963167313),(1449,2023578),(1451,788221204657979531),(1452,118208037339289),(1453,96218677321870),(1455,833263249520951440),(1459,9187586568370404130969),(1460,1121530463808970936),(1464,8633913992245169840270),(1467,131951059410991),(1468,123709555318944),(1470,2170465435547780508135207559380998),(1475,135254359990407),(1483,13960339631),(1492,2023644),(1502,129204361674891),(1503,137454725906571),(1507,195),(1508,13893157039),(1512,74357424232830200660017286),(1513,9150598488137598763160),(1517,123709823721632),(1519,100616052613262),(1528,977398780709625990),(1531,108211921663782136115421254),(1542,1139548161054572717),(1543,11806479191216153165853),(1544,13356005721448725102666),(1545,1121528813870252208),(1547,1121530463204991160),(1553,15772475607),(1555,2048139),(1558,139103993348301),(1559,114363102445713),(1561,13960339601),(1562,10738704526),(1566,136351656902713),(1567,13577312604388730871887),(1573,1040449723772100783),(1579,123709823844505),(1582,10335928353),(1586,96768768655495),(1589,1121530463808970968),(1593,11806479223652149010464),(1595,13429788193594314203180),(1601,14905419600110645796898),(1605,127008022913159),(1606,1532043),(1610,74961702814824861019668632),(1611,10268860558),(1612,113812742463627),(1615,8486322025257252274310),(1616,1121528814205984976),(1619,1049465171377447046),(1620,896312544523829383),(1623,15089999657227509891106),(1627,124806851911818),(1632,1139544862318485724),(1636,9335160519312289751241),(1638,1108012508973162535),(1639,87971265175567),(1642,9076843046387410395305),(1643,16980558059),(1645,114363102445743),(1646,1108012516355784839),(1652,16712032471),(1653,1135039063265132748),(1657,16779108535),(1665,2535581007851665260734022372622370),(1666,10738679831),(1673,544757697290793403921059741836),(1676,10067533966),(1680,579425458483194356600140841094),(1681,1040455773166624934),(1682,9076834030390720249990),(1685,132506990485703),(1688,187),(1691,2072796),(1696,16779018397),(1698,12987070831177098764368),(1700,13318999609771288756258),(1702,1040432681274695830),(1703,1925213),(1704,14027432090),(1706,8301958174457740894356),(1707,1630361895557636173),(1716,15772426445),(1720,16779256039),(1721,113811735707783),(1722,7158124910807975280774),(1723,139104396075234),(1728,13893132463),(1729,102266662387880),(1735,1040432130981970062),(1739,9298244509318174679241),(1743,16779255991),(1744,1053944578930204827),(1750,96218006077575),(1751,96218006102151),(1752,10738671763),(1757,9298244509318241452204),(1758,96217066496016),(1759,1107986124788465811),(1762,101716571013289),(1763,10268844167),(1764,16778682515),(1766,6862977020473640075402),(1767,968374534997622918),(1770,968374537145409671),(1783,96768768532615),(1785,13577348635934797389871),(1786,1121528814205984944),(1794,1116994972370542679),(1796,1117024664621293736),(1797,74959009283906837427200087),(1798,12282232979),(1799,74356096071763240099594374),(1800,1117015867252736089),(1801,7896134288640320413774),(1802,135254427492535),(1803,10067493003),(1806,1080981022584717456),(1807,106663836344454),(1809,6752183951195412414550),(1810,15101173914),(1812,96768768655499),(1816,9298280541963685331113),(1826,13208386729564038815782),(1827,113810192179339),(1830,1112489724482896014),(1834,9298194954321929101383),(1836,100616052646035),(1842,96218006134923),(1843,9076834030390720520326),(1844,100616052621465),(1846,74356096071763242045816970),(1847,7158160955548516860042),(1849,1121523862846480534),(1853,1116991675178483832),(1854,1035945575932084363),(1855,100615649910926),(1856,100949106403997718168084494),(1872,30225396227355194209665034),(1875,132502896590993),(1882,1121531561172869304),(1885,1121521114201645228),(1887,1245208),(1894,9076626847213997572243),(1895,75264524642109965081100456),(1899,67706708771828323725066272),(1903,70729023428980979902242951),(1906,1085495067438088337),(1910,9261387045017488916633),(1914,12322888959833724805134),(1916,1711436585126035516),(1922,74355800923858063028699251),(1924,614092617278932527195276755086),(1926,1040432681274695833),(1927,96218006110353),(1928,1058442681200550027),(1931,74357461319992925412966543),(1933,13892640849),(1935,932345739992227975),(1936,10537279627),(1940,1013428677307007121),(1945,1085491219751624857),(1946,1657386792259280913),(1949,96218006134929),(1956,13872496542763753201720),(1965,132506252443793),(1969,487304290122605574901487157182466651111458),(1976,108202661326189092844003375),(1977,1121528813870096557),(1980,824254950418817166),(1982,9187586568370605432985),(1986,8265136755452319170704),(1993,2535548817784198423396314847182882),(1998,85771571437601),(2001,13872496536165609562167),(2002,13208332681419566997542),(2004,1117015867253014617),(2005,1121530463137374361),(2006,139100905865373),(2013,9150512885652569923662),(2014,1116994972370608217),(2016,9298086840441269624910),(2027,119310837670039),(2030,963872585040011353),(2032,5030631860934444735308793803636880),(2033,100616052547719),(2038,10537345171),(2043,16980435127),(2045,1117010367815549017),(2050,74962256293718160435437736),(2051,1008923976758403161),(2055,873790147669377158),(2059,100949475365906288218857486),(2060,39881505204134218898388170430679998496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32dc2358dc90d89 0x80c6e285ef0af6 0x24d405e8bbd14aa 0x1aac52080010396) (w 0x1b5205ec36d1232 0x312c3898bf10cba 0x17340e78827089e 0x1aac05e8293064a)) (q (w 0xdb448c80630826 0x249205ec0011482 0x209c18080f708ee 0x40e586a1064a) (w 0x36e520836d1232 0x24e47fd87ef0f31 0x39c07d81151012 0x24d41808a5501a2))) (q (q (w 0xdb448c80010396 0x107208dc9491482 0x204c035886d04fe 0x77c040813302c6) (w 0xe43cc85b1184e 0x1c5c49c8073075e 0x46c38d86ad0d4e 0x72c0d7893500c6)) (q (w 0x29041b689190002 0x1d72039c9491282 0x1e64036c4f300da 0x18c38b81650072) (w 0x223418289491282 0xdb448c83231ff6 0x1cc34989390002 0x252403680628073)))) (q (q (q (w 0x672031c165111a 0x24d409e811518ca 0xdb448c80010396 0x18c38b406d9482) (w 0x1a9c156806d0f32 0x1a4c0fd8ffb0072 0x36c03983050646 0x40e580bd1282)) (q (w 0x34c4520836d1232 0x6647d288e28003 0xa2c2cc40398326 0x10f408e40638002) (w 0x1b600087310ffe 0x260a039c4c9083d 0x153a05ec0010c96 0x132c25240db8002))) (q (q (w 0x46e7668f04822b 0x12dc03d86e507c9 0xa8a03dc42b0846 0x202c2df412b8d46) (w 0x666000852e827b 0x25120cec001041d 0x2140ad41af955a 0x754156415b8302)) (q (w 0x40e187ce8397 0x15a429a86c683d7 0x14dc2b542038ada 0x4430420f918a) (w 0x946000825084b3 0xe0a127c001049d 0x41c0428b8002 0xab600082e48547))))) (q (q (q (q (w 0xdfa172c00105cd 0x426e42e78002 0xb8e00082e285e3 0x137a174c00105d1) (w 0x190c5be42ff8002 0xce600084e28643 0x303a1adc0010a09 0x4283436d8002)) (q (w 0xdc6000850e86df 0x151a1b9c0010a3d 0x42a6437f8002 0xe0e00085548703) (w 0x15621c2c0010aad 0x42ad43e58002 0xffe0008b1287e7 0x1d0220ec6430989))) (q (q (w 0x190c307441f8c86 0x118632187b08897 0x1eca235c64315b9 0x190c39b44798c86) (w 0x12de321855c890b 0xbca04dc6430135 0x190c68142f38002 0x13760008c72898b)) (q (w 0x19aa26fc0011469 0x190c0df44e38002 0x13ce0008578837f 0x163a282c0010b05) (w 0x42cf45078002 0x143e00085aa8a1b 0x174a28fc0011dad 0x190c28a45258002)))) (q (q (q (w 0x14be00085f88a2b 0x181229ac0010c05 0x430645378002 0x151e00085fa8a77) (w 0xed22a5c0010c61 0x190c28b43b58002 0x153600086708a2f 0x19fa2a7c0010ced)) (q (w 0x435945558002 0x156600087208aaf 0xe322adc0010d2d 0x437c438d8002) (w 0xae000802a8abb 0x12f22b3c0010e45 0x190c26944bd8002 0x15e6000871889a7))) (q (q (w 0x40a248c0010921 0x431c41038002 0x12c632184b08b07 0x1c7a2c7c0010e11) (w 0x439845998002 0x167e00087f88b3b 0x20922d5c0010e69 0x41d345bf8002)) (q (w 0x174e000881e874f 0x10d22f2c0011035 0x424c44358c86 0x179e00088668933) (w 0x38a0edc00103b5 0x42b240e38002 0x40ba45658c86 0xc26000830882eb)))))) (q (q (q (q (q (w 0x1c022f7c0011165 0x408545f98002 0x421b410b8c86 0xafe00082be886f) (w 0x192a2fdc6431f25 0x40f646038002 0xe26000838883db 0xdea26cc00109b1)) (q (w 0x4148437b8002 0x115600084548523 0xcaa1eec00107b9 0x428d432b8002) (w 0x46600081188a37 0x7a109c0010425 0x416e401f8002 0x1816000887085bb))) (q (q (w 0xfba241c0010905 0x428143ef8002 0xdf6000837c8a07 0x21fa060c0010181) (w 0x43e7460d8002 0x49e00081268c1f 0x18ba245c0010915 0x412e46218002)) (q (w 0x97634d82848003 0x2bb2142c6e9177d 0x127453d462f8d3a 0x18e636d88228c63) (w 0xeb2311c69d0c45 0x1a741ed43ad8d4a 0x1906354884c87b7 0x7ca321c69b10b1)))) (q (q (q (w 0x1a6c14d41f38d3a 0x59e35181668537 0x72a23ac4750ee1 0x3b7c1ec41cb8d4e) (w 0xf1e35083c68c97 0x267a116c69b0459 0x227c2b18165022a 0x39c216850b02be)) (q (w 0x13541a181370116 0xd0e4c783730fca 0xc0b2874715b1 0x22c4ef88188ac7) (w 0x1e2413882ff115a 0x38a217fc563001e 0x7540468a5d0dce 0x252c17f886c8ac7))) (q (q (w 0x24342c08563034e 0x125c25142ff991a 0x129449d44a38006 0xf9453f8e150982) (w 0x10b440c88410d5a 0x69c00780c5084e 0xbfc25189390eca 0xbfe0508c8d0116)) (q (w 0xd0a251c08b18b9 0xd3c251883f0cd2 0x4dc04582ff0f12 0x12965258e7c8687) (w 0xd0e09b808b0686 0x75471482690a8d 0x128c0458343094a 0x1ea1a1c34f026e))))) (q (q (q (q (w 0x3c40c839d076e 0x169203dc2190d5a 0xee427584231c12 0x1ba42c084b51032) (w 0x4b4486800f0a22 0xbfc1a1807b0d56 0x1b7c613407b991a 0x1494060407b80f6)) (q (w 0x1ea416b830505ba 0x144c3e98493092a 0x2064285834f06ce 0xa1c31f838f1126) (w 0x10b44ef81a70662 0x94c00582b7084e 0x327c10886df043e 0x1ec00781370a22))) (q (q (w 0x9a40468003107e 0x109c3d0890e8017 0x4dc005850b011a 0x277c00780488017) (w 0x24ea096c08d0183 0x2a428981650a1a 0x109c2168b410a16 0x36ec0f081f700aa)) (q (w 0x1b7c64c8e290b42 0x14440018c9f0422 0x4dc472812d0016 0x1ec046883f043e) (w 0x2c6a883a88017 0x109c4ef800f026e 0xa14690400b811a 0x2c38d857f0a22)))) (q (q (q (w 0x1ec001883f043e 0x2d5c288400b811a 0x127c64c871b0b46 0x156001808d0016) (w 0x122054c51d05e5 0x3c046813713be 0x4b6487850a8093 0x36ea0fbc137011a)) (q (w 0x1a210fce290b42 0x87c31f823f1032 0x160436f807b1932 0x127c21388e508ee) (w 0x69c00189df0016 0x3c04681370a22 0x1a4141823c80d3 0x844121805c80d3))) (q (q (w 0x1745ad80a4834f 0x142a02ec08d034e 0x17343d340a58fa6 0x17412a85a71e12) (w 0xc24f8427034e 0x11dc2c0800b00aa 0x23409b88e50a22 0x604570400b80d2)) (q (w 0xe9c18286d7187a 0x29462e8f21069e 0x1bb436f8055084e 0x38a464c807b0b42) (w 0x23409b85110016 0x1240fb400b801e 0x4b2005c0690016 0x1b8400f40498182))))))) (q (q (q (q (q (q (w 0x63c074810d1cfa 0x2c03d84d502be 0x109c05280c1071e 0x1bb44ef852b069e) (w 0x3c02485110dbe 0x10b4286400b8a16 0x142c28984271276 0x2ad422e81651a62)) (q (w 0x2e09b808b0016 0x7e1388071049d 0x882024c1d50f39 0x156228861503ce) (w 0x12c202ecd311295 0x35c25084b70ac2 0xf9432784aa80d3 0xc4c06a85e506e2))) (q (q (w 0x1afc32782ac80f7 0x1dec10d408d861e 0x4b613482508183 0x99404081fb0145) (w 0x99452484ec8103 0x28a40018dcd0102 0x79e00281d3011e 0x32541f683df006d)) (q (w 0x2ea447340378ada 0x74c0478a29000a 0xb1c02041f79212 0x2418f870f05f6) (w 0x5942a3421b83a6 0x149c1a7821b006e 0x22dc0fb88d31142 0x239c35086ad1ad2)))) (q (q (q (w 0x1404081e71212 0xc5148dcd0012 0x74c047826504d2 0xc41f1403781ee) (w 0x20635c88408063 0xac20f3cf3b0f11 0x37c48f41f78af6 0x87e22f84268437)) (q (w 0x1e22085c10b07dd 0xf5c0f742219a9a 0xa8c14582d3057a 0x31aa0f7c79b0fca) (w 0xec211ec40709c2 0x65e1e085c5032e 0xf0420384e10dc1 0xf04167823c847f))) (q (q (w 0xb0c6a6423d847e 0x3ef40d1888c847f 0x6e435e41a39292 0x95616f84788487) (w 0x7ba015c5130055 0x7be31b86350472 0x1e220f4c1e90f11 0xc4c2a642839632)) (q (w 0xa1e27480ce850b 0x1f442080f90d71 0x1f414380808547 0x59407c815d004a) (w 0x45c27482a28103 0x9407c81650102 0x21e40bc899a8103 0x5940408160822f))))) (q (q (q (q (w 0x1aa466e408181f2 0x3e425c428781f2 0x1ac318863a8547 0x2ddc3bb808f0f12) (w 0x3e400488a10f6e 0xa8c047878909ca 0x1f40e38165005e 0x5940b082870102)) (q (w 0x1e2c3c4407d81f2 0x99c0fd88ce8103 0x149c28540f984ca 0x148443b804283f7) (w 0x7c40b285690ada 0x99c71286e484cf 0x57407481fb03e2 0x3a603e874702ca))) (q (q (w 0x2a540bb8a5102b9 0x3a40b28b0300fa 0x7c60b28a6e82bb 0x7c40b28ab5038d) (w 0x1df20aec0e902ba 0x57409b81250622 0x1f40b28b0301d2 0x2b40fe804680fb)) (q (w 0x5cc43640478156 0x3a675387888157 0x11e20aec6e303ed 0xa243c441f18e8a) (w 0x1f6698807c83ef 0x1adc46b8f211531 0x227a0fdc8a702fa 0x130427788910ab6)))) (q (q (q (w 0xc1403e86d714be 0x99e30c88c683fb 0xa1e1848b0f0705 0x15240a6833b0295) (w 0x2d342aa414b82ca 0x74282414d89c6 0x73c3c4401b8036 0xae0158338803b)) (q (w 0x12b20e7c42d07fd 0x27c454487d9011a 0xa8e0dd82e4811b 0x122a156c35f0f11) (w 0x9a460942b1861a 0x3542c142b7885a 0xb1e13485788587 0xa7a167c4b52009))) (q (q (w 0x131c1c5429f8b8a 0xebc118843b0986 0x24dc49e860513ae 0x1812169c9451282) (w 0x4ec10942d79f52 0xb7607c8d4c8277 0xb7e34583610785 0x2372179c3271e19)) (q (w 0xcdc12842fb8512 0x75411f82dc85ff 0x90e1a6824285bb 0x252a077c0ef0589) (w 0xb164a486c906de 0x3be4c180ef1f75 0xbc613f844d05e1 0x130426487c11271)))))) (q (q (q (q (q (w 0x1b241c6893a8613 0x162431943119292 0x2b3c1c643378b0e 0x1464259433b9242) (w 0x134c21a4343885e 0xd7e1a183150e8a 0x22b41a7851d0a49 0x107c3bc43619296)) (q (w 0x135c1a4824286cf 0xdcc16283a71072 0x252c33786c91196 0x17dc44842439292) (w 0xc1418d811b1c1e 0x1324077893886e3 0x6cc03c40ef9306 0xc141b88f05104e))) (q (q (w 0x25fc0ea80ef071a 0x1e2203cc6ab1306 0x192442e40ef859e 0x230c095815c8367) (w 0x108a095c57b0d46 0x17ca0aec3b908b2 0x90e49d89190486 0xb3e2c38589187d)) (q (w 0x151423c84d10869 0x3d40cd43438686 0x3d63dc800b1a46 0x1aac0ea811b1c1d) (w 0x24c0eb878a8237 0x64c12688ea8127 0xdc623787888327 0xddc218826f0ac9)))) (q (q (q (w 0x9cc0f6870b0bfe 0x25244a189451296 0xdcc40e893d126e 0x15941bb80268717) (w 0x9cc385826f0862 0x250c4a2894b0bfe 0x207449e89371292 0x252a1c6c3731092)) (q (w 0x25244a1894503da 0xec62ba878883db 0x1d1423085171239 0x2ea1dbc347034a) (w 0x1ab42b943b9893a 0x112a20fc05907db 0x108e40e84d109ae 0x11fc26b8d57016d))) (q (q (w 0x114c27186030a6e 0xcf205bc413085a 0x4ba0c4c2ed0312 0x182430581a5083a) (w 0x137436488090632 0x1e6c41c86bd0702 0x143c1b985b10982 0x24f44658941128a)) (q (w 0x118440b412f8cde 0xff41e98c7709a2 0x20da0d2c50d0672 0xc661e482f50c42) (w 0x375418082a701f1 0x3f607e86a703a6 0xd64599800106c9 0x600686130512))))) (q (q (q (q (w 0xcf63098cc91175 0x1e2209cc1390f11 0x7fc19e42fb85f6 0xd6678f878883ff) (w 0x7fe23b86a503fd 0x6cc1f88d2b0181 0x14da060c73f0c26 0x6ce1b9855b0846)) (q (w 0x1f403084cd06f5 0x2234140894a86cb 0x11921bdc93510da 0xe0630986eb0d12) (w 0x304c37083db16bd 0x1a7406487ab0382 0x17440b341c18b8a 0xca460b41678d3a))) (q (q (w 0x1a341d443d38d0e 0xa2e13e828a87e3 0xa2a1fec48d126d 0x1a8466b428b8616) (w 0x101c27084ba8847 0x1a841928826880f 0x3cc2118836864b 0x1bc435d82b8885f)) (q (w 0x7bc2a342b98d06 0x17aa0f7c373103a 0x23b419644318d3e 0xa262e28289067e) (w 0x1c12225c68516cd 0xe461c983970722 0x11c203dc07b1119 0x26721cbc56b17b6)))) (q (q (q (w 0x32a464f414b8296 0x21c32344518856 0x146c085408788be 0x42c1d983208217) (w 0x140c2da829d0532 0x24f40e1878105d2 0x250c48c89411196 0x42e1c187fd1512)) (q (w 0x1b02174c82d1139 0x183c4a443138626 0x21b21d9c1c3111a 0x9d64a0893704ea) (w 0x251444682851291 0x12143aa42859282 0x226203ac01900ea 0xc45b84453812a))) (q (q (w 0xc653980951466 0x23843de8233050d 0xc448a81348467 0x113412c428794e6) (w 0xf8a12cc86d128a 0xfd2226ca3304b6 0x10ec11883af059e 0x34a1fac4c70986)) (q (w 0x3ef430240d3826e 0x1a7c35d86ce88b3 0x1184336847a88c3 0x10c41e7846b0566) (w 0x8c426084871aae 0x24f44a285e30c0a 0xe0c41783e514fe 0xace24b8385101e)))))))) (q (q (q (q (q (q (q (w 0x15841fb801b0275 0x405c11884c700d2 0x18141fe83af13ae 0x1f2c49e8941128a) (w 0x1ff401c83e514fe 0x4942c740698706 0xf3e55a87ec8277 0x2545cb89df08e5)) (q (w 0x21143df889d07ef 0x10345cb443199ae 0x1ba444e85f119d6 0x4ae095872c881b) (w 0x252217ac2f51271 0x1f9a189c88d0626 0x15dc5a9889d101a 0x1a6c3d644618016))) (q (q (w 0x22b47de855688d7 0x3ef40ba446f9296 0x11ce446886d126e 0x22b449b843d0331) (w 0x9d223dc94b10da 0x9d649a89450502 0x3e1c9800f0285 0xa120a1c83b1055)) (q (w 0x16c42cd42859ff6 0x25144a08949126e 0x36c46d782a488ff 0x8ca152caa90dd2) (w 0x25144a48a8d0b62 0x36c3a6893d1196 0x8ce0e18373103a 0x24dc436843f09e5)))) (q (q (q (w 0x2a1445744859296 0x2522243c7b71152 0x1ee49c8ffb00f6 0x1e220eec1a103b9) (w 0x74c3c4421d843a 0x75e0eb878883a7 0x25a047c08f0f11 0x9943c440978496)) (q (w 0x7560ea878884cb 0x1e22044c0890f11 0x2543c440838106 0x8461088788812b) (w 0x1e22246cb1b0f11 0x1e3c3c4449396e2 0x12865e48788892b 0x1dca251cbbd0f11))) (q (q (w 0x92c46f44a58496 0x12b66ba87888957 0x1e22259c24b0a81 0x36bc3c444b79b02) (w 0xbbe17787888973 0x1e2225dcdc50f11 0x36f43c444c3911e 0x134e7148788899b)) (q (w 0x1e2226acafb0f11 0x39bc3c444dd9cda 0x13a66f7878889cb 0x1e22275c77f0f11) (w 0x2cc43c444ed99b6 0x143e6c7878889df 0x1e2228cca490f11 0x312c3c4451d94ba))))) (q (q (q (q (w 0x150632587888a6f 0x3b3a2a2c24b1095 0x23fc3c445618496 0x15ce7bc87888ac7) (w 0x2f422bac24b120d 0x92c44e457f8496 0x168657087888b1f 0x1e220efc1df0f11)) (q (w 0x3c443c441918322 0x71612581c48b47 0x1e22149c2930f11 0xcfc3c4407f80fe) (w 0xf1e1e38788867f 0x1e222d3cf0f0f11 0x1cf43c440a38146 0x17463a187888b9b))) (q (q (w 0x1e222f2cadb0f11 0x1b143c445eb94e6 0x89611287888bef 0x1e221cdc39b0f11) (w 0x33543c441cd839a 0x113e22787888c0b 0x1e220acc1590f11 0x92c2df46158fc2)) (q (w 0x7ce12581f28b7f 0x1e222f3c24b0bcd 0x21cc3c440338066 0x16b62d687888c63) (w 0x1e2231ace650f11 0x3ac3c4464990f6 0x192e125872881d7 0x1e22327c8130f11)))) (q (q (q (w 0x16ec3c446478c8e 0x187e30f87888b77 0x1e22175c2eb0f11 0xf6c3c441f983f2) (w 0x96e12d878887b7 0x1e22008c0110f11 0xad43c443e387c6 0xf361e68788856b)) (q (w 0x47a1ecc3d90f11 0x72c3c4411f8496 0x14a629487888397 0x1e22024c0490f11) (w 0xbcc3c441a7834e 0xa7e14f878885e7 0x1e2207cc0f90f11 0x8fc3c4466b9b5a))) (q (q (w 0xde01b8788847f 0x1e2220fc41f0f11 0x17243c4445388a6 0x92e12582e88b93) (w 0x1e22043c0870f11 0x43c442e9864a 0xa1e14387888003 0x1e2216ec2dd0f11)) (q (w 0xc43c4411b8236 0x24e04987888063 0x1e22192c44d0f11 0xa243c4444d88a2) (w 0x1e603c87888513 0x1e221f6c3ed0f11 0xfdc3c444519552 0x3f607e878887ef)))))) (q (q (q (q (q (w 0x182152c2a50f11 0x173c1d4406180fa 0x2bc0148ca68b9f 0x2be00580308053) (w 0x12e47f686351531 0x172c1f886d28ce3 0x21740ae852a87e3 0x2ad46e38a9882bb)) (q (w 0x5946d8815702de 0x5be49d8157153a 0xc4c2678ccd0c1d 0xc4e4a4888d1c0a) (w 0x1c72295c4fb16f1 0x1840d9460f8b26 0x163c22941b38656 0x3e41686dd001e))) (q (q (w 0x24ec4a0832b1289 0x6043a385a68657 0x6cc49b46779b8e 0x24ec4a0894507fa) (w 0x1bbc2ed830f127a 0x55c0d6400f801e 0x3e00789488367 0x3e007882d1aed)) (q (w 0x195433fc39b10d9 0x1840c382f11f7a 0x24ec19583730a9a 0x1b244a489451282) (w 0x12e4192432b85b2 0x1a2e1e684ac8d0b 0xcac060cbc70181 0x73c039468d801e)))) (q (q (q (w 0x51402040738992 0x142442f83c30596 0x2a5432c81cd01ca 0x3bd40358c971aee) (w 0x1a940c384ff178e 0x2fda020c6dd0e3a 0xffc20e85af0fea 0x104216843314b6)) (q (w 0x21d41d784cf112a 0x1cc4cb899b12ea 0x2c243ea89e114fe 0x1884000879b0f46) (w 0x184c2ed868d061e 0x1a940c3825b178e 0x3c36e832b0e3a 0x2b8c345400185b2))) (q (q (w 0x3afc31884b91f3a 0xf32020c16502ee 0xbec0e3838f1b62 0x184c00081650d12) (w 0x2524007832b178e 0x7fc232833c8003 0x1a945e386130d12 0x736195800f028b)) (q (w 0x73e4cd8f7112e9 0x1a340e6818700e6 0x1e6c3d189e114fe 0x15c43098621061e) (w 0x73619580011aee 0x1ff47b88145030d 0x26fc06089830706 0x35dc2b8800f039a))))) (q (q (q (q (w 0x12f2060c32b0002 0x330452d8513085a 0xdfc2aa866d0b5e 0x1ff40e741458992) (w 0xc3c3468383028a 0xcac0008d770ae2 0x39ea000c0c100c2 0x21940d682df0702)) (q (w 0x345e380c10002 0x1282000c00f0656 0x34426a82cd006a 0x179413281bb05ca) (w 0xe9c1348793069e 0xc3c00085f301b6 0x87a007c095096e 0x104c065886d0212))) (q (q (w 0x3e187832b001e 0x1554060c1fb1f51 0xa4413d85b910da 0xe9c3f2834f0686) (w 0x252c49b85f306e6 0xc3c465893d1282 0x3e49d800f0002 0x96c020cbc70081)) (q (w 0xd34135837c835b 0x293417280b30542 0xdfc3c985b90cf6 0x70c06d855506de) (w 0xc3c465893d1282 0xf443d7855e839b 0x252a0dcc1b91906 0x1842648001039a)))) (q (q (q (w 0xb64195800f035a 0x3e57188408003 0x59425c8631152a 0x449d41ad92ae) (w 0x10fc2ac40019292 0x7fe1f4886c839f 0xa9210fcac50001 0x13a4094427b8306)) (q (w 0xb2e43685190c92 0xe9c134827f069e 0xc3c17dc5f305bf 0xcf610f8001128a) (w 0x4c404c8065029d 0x12a449a82cb0822 0x9a41a2834f02fe 0x64418785f3074e))) (q (q (w 0x416c825b067a 0x26632a8065843e 0x24d443684111eb5 0x4c6134834f02fe) (w 0x53e06585f3074e 0x19404c8945061e 0x109a032c21f0002 0x114a04cc45b012a)) (q (w 0x9fc0e742cb978e 0x251449b886d0b62 0x13041f441cf9282 0x5941528284867b) (w 0xe065e3806500fa 0x11b40fb80830159 0x1abc197804300ce 0x1ba41b5871d17a6))))))) (q (q (q (q (q (q (w 0x64412d807d02ca 0x3fec161893680cf 0x2b6030807d111a 0x1941c082d900cd) (w 0x240a033cbc70002 0x20e40c8c94b0cde 0x117423f42c386e6 0xe0c3fe80010466)) (q (w 0x19c2ed830f0586 0x25040328061043e 0x24d41b5888c843f 0x1e4c0f5821f0002) (w 0x194030806701b6 0x1961b583b28003 0x64a480011281 0x19e30d86b50c85))) (q (q (w 0x99a0f5c69f19ad 0x223210fc6070816 0xb9406880d502b2 0x9fc132886d0376) (w 0x36c3c9857904d2 0xdcc3f282d281ab 0x1f42119c3e50f96 0x13340a0806b0b56)) (q (w 0x12e435c80df095a 0x176c119426782f6 0x24ec000869f030e 0x8ce36e871d0596) (w 0xc943338dc70861 0x8cc0b2800105b2 0x99c0ac88408587 0x12e434581af01be)))) (q (q (q (w 0x79c1ae426782ca 0x2f1c1618267038e 0x1c7434f818704b6 0x59416c80010dba) (w 0x12c3ba41e78466 0x232c4a086510f7a 0x1264133c2bd0467 0x1e6c13986690516)) (q (w 0xb0e06d874d06e6 0x23ea165cbc70e7d 0x12641a283050fee 0x24451842d38cd2) (w 0x6bc4dd87ed1056 0xb2c10c821f05a6 0x2f1c12580f30ae2 0x40f383830ffa))) (q (q (w 0x162c2c286528597 0x18cc2c4823285a7 0xb6434f81fd0b5e 0x36c3a68373103a) (w 0x25da0fec2bd04e6 0xb0c2c389a70b36 0xa2c24c81fd030e 0xdcc3cd8abd0cd2)) (q (w 0x7f64a283830ffa 0x7f20a1c1431375 0x40f385db0596 0x834059836683fb) (w 0x12c00c8195045e 0x19443de82e305ca 0x92c0f340198386 0xc142458ebe8097))))) (q (q (q (q (w 0x18448888f71062 0x18e0e18062841b 0x5dc75f883100cd 0x16bc031899b072a) (w 0x3cc10f8571041a 0x79c0008bc70096 0xe22031c1fd00fa 0x24da00cc2730032)) (q (w 0xe0c3fe821f9ee2 0x13f429e423380c2 0x3afc2fe8067118e 0xe544bd81770fae) (w 0xdcc40e82331336 0x15c436e869b042a 0x50c00082d901e6 0x18c02580f30ae2))) (q (q (w 0xe0c3fe81fd00c2 0x2025c00103ce 0x20c436406383d6 0x19e2bc80d504fe) (w 0x19c18687271119 0x61c000804b128a 0x1c1c0ff406380c6 0x17c42fe86190362)) (q (w 0x5943888945126e 0x207406ac6dd178e 0x4416806306e6 0x436e87eb0096) (w 0x19a4145826680c7 0x24f44a2860d04e6 0x36c3a683730f36 0x18c0f3c5db0287)))) (q (q (q (w 0x207406a804a83d7 0x7ac416800106e6 0x201c0b2860c81ab 0x974488830507ce) (w 0x8541d2870711fa 0x18c06a869b0d06 0x416c86dd0096 0x18e0fd886c8097)) (q (w 0x15e4456818704fe 0xdcc3cd836d00ce 0xa940bd88ac81ab 0x223420689370bde) (w 0x252c4a280d5061a 0x20b402589351276 0x14a20a1c5db0286 0x5e425c886d0252))) (q (q (w 0x59449d8667036a 0xfa0fec14303d7 0x27b454c883101ca 0x131201fc9350432) (w 0x166c3eb8d450b66 0x86c01f893707fa 0xc2c183865100d6 0x64139886d060a)) (q (w 0x199c0da894502f2 0x232c49d89411296 0x1f40b2804b0bb6 0x1f943cd814300c2) (w 0x1e4c3a68373103a 0x7f41c187fd01b6 0x62c386403f8002 0x15a446d86008287)))))) (q (q (q (q (q (w 0x62e273869f0e9e 0x60c1a7819d1d7d 0x62e0c5819d82fe 0x19c186827b1119) (w 0x24d44a2818b030e 0x62e01f804b0002 0x15dc04f81250cc5 0x62c01f893504f6)) (q (w 0x80c42985388317 0x79c0c541fd82fe 0x19d42d981f083cf 0x1bec31b860b0c12) (w 0x15b4289842d1df2 0xc1c44684fb18ae 0x9cc18683770616 0x25044a589450032))) (q (q (w 0x20743cd88cb127a 0x1e4c3a683731092 0x62c0f3816501b6 0x12c00085db007e) (w 0x9a401a82648033 0xd3c09985471532 0x25442788e50856 0x1fac000403584b6)) (q (w 0x6600c803f8dc6 0x13ec0b68f2910d9 0x12e0b2809f115a 0x2f1c2098c2d0cbd) (w 0xb642c7882d006a 0xfc0008019105a 0x17c431e84ea806b 0x1ba4230842709de)))) (q (q (q (w 0x64416803f812a 0x112c2e786d68317 0x71a0f3c8310d36 0x21a0f8c1650d0a) (w 0xd412581f103ee 0x423582d90032 0x40c5846a806b 0x229447740878496)) (q (w 0x18b404386e300aa 0x64209803508b6 0x56423d40358002 0x37c54c40558d72) (w 0x22346bb805501ca 0xebc1f287dd0f6a 0xd449d8941126e 0x33a40c3825b105a))) (q (q (w 0xd616c80190002 0x1f42043c1810c61 0x37e0bd84b915c6 0x96c01a80411275) (w 0x4235801905b2 0xd6000846b0496 0x148a072c21f1281 0x35dc49a818b833a)) (q (w 0x441680350032 0x148a0cec00108d6 0xd40ce8165178e 0x19fa000c0010032) (w 0xc4422c82d70ba6 0x24ec1fe89451292 0xd613f85788033 0x25120cecc230001))))) (q (q (q (q (w 0xb644a486c905f6 0x674033818683e3 0x6764a282d90d92 0x80e49681ff83d6) (w 0x5b443687470c91 0x80c04f88ad0972 0x6760ff819d02ca 0xbb4140838718ad)) (q (w 0x61c540807283ff 0x1ce309862108ae 0x5ec5ac84b90251 0x80c6a781a28407) (w 0x353c39541a39276 0x252449d81a3030e 0x22b20d1c2d90d92 0x19bc0d1834f0152))) (q (q (w 0x252436480731296 0x67400082d91276 0x169c03f82cc80e7 0x6b40e381f701d2) (w 0x1fe0b286350082 0x1fc420808706b9 0x1ce0ce800100e6 0x22dc6c1407f925a)) (q (w 0x674000800d0b92 0x29ac7fd40a980e6 0x144c2608c570dd2 0xd3c4a5811909be) (w 0x1b2403f88ad0152 0x1cc00082d91292 0xcfc29083a880ff 0x5940218bd31eb6)))) (q (q (q (w 0x1fc496836b00fa 0x24d40ce800100e6 0x252432a894480e7 0x6240ff407f80e6) (w 0x1f5c0ae89368153 0xb042de83550472 0x21b41bf8555103a 0x5e40b8837306fa)) (q (w 0x24ec0da827306de 0x232c49e89451f52 0x1fc03e80730002 0x24b41a74119861e) (w 0x1f403d837d0152 0x9cc08c830f00fe 0x1fe4a48073128a 0x2a631083730f35))) (q (q (w 0x90c4a441199292 0x42ca82d90232 0x1fa08cc07f0c56 0x1b240a789490152) (w 0x1fc03982d91292 0x51416240738232 0x2524364893b1f52 0x1fc16c806100fa)) (q (w 0xdac03d40a980e6 0x1cc03e807f00f7 0x335a039cbc70152 0x4ac03980010d46) (w 0x1ce16c800100e6 0x1a7441883f10dad 0x4326807280ff 0x1ce09984d48003))))))))) (q (q (q (q (q (q (q (q (w 0x188a054c8311ef9 0x20c437088510652 0x14a443641198782 0x3bb4446412b824a) (w 0x51649a8305061a 0x12e49a81fd0095 0x15e20a7c18d10d9 0x22320aec14505be)) (q (w 0x236c05584710a56 0x24d40b285390e1a 0x6761cf84148313 0x19b42cf849b0a0d) (w 0x13f421486d9085a 0xea42d783ab111a 0x39142828305061a 0x1efc0dd8067033a))) (q (q (w 0x2543a58081030e 0x24d41c187fd0016 0x25144a185e31282 0x67636f80010656) (w 0x24dc03482b3030d 0x1a649d80011286 0x1a20cec32b033a 0x21b41028083089a)) (q (w 0x6744a583570a36 0x250c19589451276 0xdcc40e82d91282 0x2b14034c1eb0002) (w 0x68e1a48ea0833b 0x151c18382790415 0x304402781a3074e 0xa2c0ce894b0a36)))) (q (q (q (w 0x25042f18943128a 0x203c1b9879b127a 0x1b92027c001070a 0x6141f4820f08c6) (w 0x252436481908347 0xd4c386809e8323 0x12c49b81b110da 0x25144a585ff0322)) (q (w 0x207416c89351286 0x1a400083731072 0x13e0ce804f02ca 0xc843b4829d0fc5) (w 0xbfc126822f0036 0x16c42da83bd060e 0x250c4a2860d0386 0x24f44a085e30f02))) (q (q (w 0xdcc3cd82d91196 0x20bc3fe80db0e9a 0x1bbc02780010706 0x195c15d85068037) (w 0x35c12684a70642 0x70c41585b501b2 0x1e044a189450216 0xb6449e89410bc6)) (q (w 0x20bc3fe80db0e9a 0x18402780010706 0x109449b401b8036 0xeac20b842d00d6) (w 0x20ac608870b05fe 0x250c4a2894b0386 0xdcc40e89410bc6 0xe0c3fe80db0e9a))))) (q (q (q (q (w 0x13c0008385101e 0x1b7c6b8401b8036 0xefc0d18018809f 0x19c13f818710da) (w 0xb644a486c90be6 0x24d400d80010b02 0x13c00d4019928a 0x2b140f540198032)) (q (w 0xf3400781c680cf 0x62007c08302ca 0x19dc446401980ce 0x3541ab830d10da) (w 0x250c1b9881d1276 0x644a589450002 0x19c00c81f080cf 0x1a40ae8d7080d3))) (q (q (w 0x6400d894500ce 0x144c2b7853a80cf 0xb1423e83790982 0x59416c894903da) (w 0x19c0f583731092 0x252c4a280011286 0x53c04f40698032 0x12c49b81890362)) (q (w 0x252c2ff80690d3a 0x6c49a8943128a 0x7ac0008373103a 0x64a00cc01900ce) (w 0x1efc03f4067832a 0x28b43648935060a 0x1a61b9879b128a 0x252c2ff834d0c4d)))) (q (q (q (w 0x2af4183888d00d2 0x9cc51686690caa 0xb644658943128a 0x20743cd801b0b2a) (w 0x1a6000801906e6 0x3560348ac502dd 0x100410d800b0335 0x21b40428b47058a)) (q (w 0x6d40bc84370aa6 0x160416c893b0cce 0x10b449a80690036 0x9cc31985af0e16) (w 0x250c06a894b0bfe 0x400c8373103a 0x13ec2b6401b928a 0x24d40b28539013e))) (q (q (w 0x9bc202856481af 0x35c4a486c908fa 0x1c2c2ff842d0036 0x250c4a2894b04e6) (w 0x212440e82d9127a 0x19c06a806906e6 0x6400080db0e9a 0x3ea433f8fbc8033)) (q (w 0x24ec4a4831105e2 0x64079401b86e6 0x1a446c883680d3 0x251400082d90036) (w 0x153206ac0190db6 0x9fc4a0886d067a 0x252436485f311b2 0x42e16c86db126a)))))) (q (q (q (q (q (w 0x13ec0c382b11119 0x1a441b829b09ce 0x449a80190216 0x35606a810b928a) (w 0x153c19c84890cf9 0x138c1eb84f2829f 0x20d40a785fb088e 0x1ac40938349195e)) (q (w 0x24f4465893b0036 0x9fc095834e8037 0x1e6c4a485f307ba 0x6c4436412b86e6) (w 0x7f40bf89370e1a 0x4ac3588127069e 0x1e6c40e828b0036 0x232c00c82d906e6))) (q (q (w 0x252c2ff8935127a 0x44a1894501aa 0x9cc2f989488037 0x23ea06ac9450036) (w 0xd14446825f0a5a 0x12643348591060a 0x35449d8273126a 0x35600d89450032)) (q (w 0x21242fd809b0a95 0xdcc22384410616 0x9cc29d84990cd2 0x3544a585ff0caa) (w 0x24f446580191276 0x6c4a280011286 0x14e206ac10b0137 0x19a4216834f02fe)))) (q (q (q (w 0x9cc4a189350a76 0x432a89491296 0x251400d809b01aa 0x16c479a837a8037) (w 0x2b440e89490202 0x250449b837300d2 0x1b6c3618287106e 0x251400080190dde)) (q (w 0x26e00d81eb02ca 0x2384506867b04a9 0x1b242d88f4906ca 0x207449e88cb1292) (w 0xfaa06ac3731072 0x35c34d887708d2 0x84c260848101aa 0x21b428c80d10b06))) (q (q (w 0x2bc49b83af0362 0x24d400c82d91282 0x252c2ff81eb02ca 0xdcc40e8943128a) (w 0x6c03080010136 0x34415184928137 0x64489809a815f 0xb8c05980748137)) (q (w 0x1544241837705ca 0x252c104870b0bf2 0xcac32883b500d2 0x232c41b89410386) (w 0x5e44a2809b04e6 0x36c3c98373103a 0x6c00089431276 0xd54115862480eb))))) (q (q (q (q (w 0x3561a286ef0db6 0x17fc29d84410ac9 0x19b416080d51296 0x3e8c1be837f0b7a) (w 0xb644a486c91f52 0x9cc03e893d1196 0x20e40b889450136 0x644a1893b06e6)) (q (w 0x35600d80610002 0x14f429f85cb0419 0x1a0c7d58fad11f6 0x12bc068815a8217) (w 0x30bc5a383ab0252 0x10dc29d842d0aa6 0x1d406a810b1296 0x5e443683e50fba))) (q (q (w 0x6449d8667036a 0x1840008943126a 0x251404d82730036 0xa14131827480eb) (w 0x18403e893500d2 0x20dc00d80750136 0x35c4a440698002 0x14ec40e842d1be6)) (q (w 0x1a44a583730bfe 0x6c00089431282 0x1d44a2809b04e6 0x10fc2ef841a80d3) (w 0x35600f81b100e2 0x6600c86c300d1 0x1594222845d10d9 0x2524364838d04de)))) (q (q (q (w 0x14ec40e842d01ae 0x644a583730bfe 0x6c04d827300ea 0x232c49e8943128a) (w 0x57a00cc00105b2 0x40078161015e 0xbdc7f0401b82ca 0x1a603e81650086)) (q (w 0x3b9422f8029185d 0x11e4221850c8053 0x22b408187450a2e 0xe6c101829910da) (w 0x3ef426884d7149a 0xf640a681bb1f52 0x1e6c3c98269046a 0xdcc06d85f3074e))) (q (q (w 0x232c0008019001a 0xb643648949127a 0xf8a03ac1eb1276 0x2540058c970126) (w 0x1d656280748127 0x1b2449d8fa90055 0x1d40a386db1292 0x368424a409b85b2)) (q (w 0x2364007816102be 0x416c809b02ca 0x1d436d8019001a 0x6941f74075958a) (w 0x16dc01085170642 0x140c05982990e8a 0x250c2f188ad0f02 0xb9452688cb127a))))))) (q (q (q (q (q (q (w 0x416c89410386 0x1e4c18780190c56 0x203c1c187fd01b6 0x17cc136826b070a) (w 0x24f41db88ac8043 0x26e18489371196 0x840a684d109ae 0xe9c37781571276)) (q (w 0x6439c8a7f061e 0x17cc136826b04d2 0x304015402180ea 0xa2057c93b10da) (w 0x13240154029810a 0x1d406580ae8183 0x2be01086db061e 0x24ec0608319030d))) (q (q (w 0xc3c36d83730f36 0x26c01082d90032 0x24ec01584d109ae 0x9b401086db015e) (w 0x17cc1d38a7f04d6 0x252418780750e72 0x21b41d587588043 0x178c0bc882b01ca)) (q (w 0x6449d809b9282 0xed2057c00100c2 0x364150832104d6 0x293417282bb0166) (w 0x3e8c0e1837f0b72 0x24f449d89411f52 0xdcc41c830f1196 0x2bc059c0db0f26)))) (q (q (q (w 0x18403e83830ffa 0x1d400080210296 0x2340928d0480eb 0x171c29e8110811b) (w 0x18e206bc019126a 0x23406b828d0a62 0x6d47d4817910da 0x18403e81651276)) (q (w 0x8403a80190706 0x8656280210366 0x79403ac29906a9 0x15040dd81e105c6) (w 0x15e4134823507b2 0x1bbc00082d9074e 0x6449e88cb001a 0x19c2046c0db0f26))) (q (q (w 0x1b6c3f540d782f6 0x35c446830d011a 0x61a06cc13f0042 0x360c1d5823d0f6a) (w 0xa4c2d282690fba 0x22342c0859107ca 0x1a742e280d70d86 0x84006800101b2)) (q (w 0x170a06cc0191276 0x39140f283d11a92 0x15040dd81e10a06 0xd2c1a3826907b2) (w 0x3431583a70af2 0x250c49e88cb0d62 0x3cc1c187fd1282 0x640108001106e))))) (q (q (q (q (w 0x9dc43640e585b2 0x22341a580870a8e 0x178c072830d0482 0xe0c3fe882f01e6) (w 0x18ac00088371282 0x232c01086b10dde 0x22b400c8935127a 0x13e010804f01b2)) (q (w 0xb8c11a826d00e9 0x36c3c983a70af2 0x81c13587bc80eb 0x1d41a3824681b3) (w 0x178c12083a70af2 0x1ac437780190c56 0x1ff40e1893d1196 0x1d3406c8383105e))) (q (q (w 0x250c4a0802101b6 0x20dc07980758002 0x123a085c0210002 0x1a640fa807f09c2) (w 0x7cc2b0864b0c3a 0x15e203fc5c50802 0xc14088c4e3056e 0x160448888f70982)) (q (w 0x13c08585c500fe 0x416c89351276 0x37a027c0210032 0x9a432340df8c3e) (w 0xf7c1b4410b885a 0x188c34780b918d6 0x160403f85a50c0a 0x1a74006800105b2)))) (q (q (q (w 0x842e2862b0f0a 0x394046407f8032 0xd2c456407580ea 0x223413b81e30a8e) (w 0x1d4186824106f6 0x24f449a85e31282 0x6431580011196 0x1ff402786b10dde)) (q (w 0x3cc0108383105e 0x1d60108001106e 0x1e343838119018d 0x1d434e87850b8a) (w 0x3431582d9009e 0x7aa006c0210032 0x341c187fd015e 0x441b80f3158a))) (q (q (w 0x1b0c03f800d8042 0x80c1b0400d801a 0xb1449d8fa91f7a 0x8600682d91292) (w 0x23247d4806306c1 0xb644a482c51276 0xdcc3cd8021001a 0x1bd415486448043)) (q (w 0x89410283ef0bfa 0xb9c2bc82691c62 0x13e1b987e50f36 0x151c04a810b0331) (w 0x35c1a7847b115a 0x13c186888d010e 0x250c49d89411296 0x400682d9126a)))))) (q (q (q (q (q (w 0x91a027c0190042 0x1e6c17385790692 0x18e1c187fd06e6 0x18c183830b1ec5) (w 0x25044a581c301b2 0x232c49e89430bc6 0x36c3a680190c56 0x400683830ffa)) (q (w 0x8601086b1009e 0x6449d809b03d5 0xe0c3fe802100c2 0x10442b440218002) (w 0x13041a7826902fe 0x252416283dd0be6 0x24d400c800d05b2 0x18e0bf8474809f))) (q (q (w 0x8449a818b009d 0x6400683730f36 0x24d4291807a80eb 0x1d403e81650032) (w 0x148c00c40218042 0x147c379837e80eb 0xf741a780d71f7a 0x1e6c16c89490d92)) (q (w 0x24ec006894b06e6 0x84046c8ab00ff 0xf74197834e8137 0x51417340af801a) (w 0x252403187eb069e 0x8400c809b015e 0x24d400683730f36 0x21b40fd834e8137)))) (q (q (q (w 0x73446483dd1f52 0x2be006894b1292 0xb941a4826d051d 0x1e6c173857905c6) (w 0x2e606d879306e6 0x24dc21a84b105e9 0x9c443684651866 0x1f9441b82d90a8e)) (q (w 0x112c183830b0e8a 0x22340f383fb0d36 0x2e41828935061a 0x250c06d874d01b2) (w 0x24f44a589410386 0x2bc00c80211196 0xdcc3cd809b1276 0x109a063c001001a))) (q (q (w 0x7ec0c340e58662 0x10d403884b110da 0x18ec03580e5126e 0xfec063834f06ea) (w 0x2bc34d844b03ce 0x1e6c00c82d91276 0xc1449a83730fca 0xc2c3a2830d111a)) (q (w 0x252c0e180b9060e 0x26c06c8021127a 0x250400680db0e9a 0x2be46580011286) (w 0x13ec0f3818316f1 0xc3444680af0d92 0x70c06c80b9060a 0x250c4a0894b0136))))) (q (q (q (q (w 0xb64465893d126a 0x36c3a680210032 0x228a04dc001001a 0x61443140af86d6) (w 0x7ac05989488173 0x52c030807d0042 0x2192059c09b0002 0xc3c3c88a25010e)) (q (w 0x2a200dc0190036 0xa3407286870746 0x1f40b28029010a 0x8434d80190136) (w 0x1ac20c4029926a 0x21b4014893703b6 0x24ec33381b502f2 0x52c03081eb1282))) (q (q (w 0xa6059809b0002 0x78c436816d1159 0x24d44a080ad010e 0x64014809b0132) (w 0x11b40fb879e8133 0x8445580988153 0x6403289408043 0x26c03080db0f26)) (q (w 0x1d449a80210052 0x24d404d81650052 0x121c18981868043 0x1a8c1a7817f01ae) (w 0x252403f804f07ba 0x20e43cd8021126a 0x1f7406d879306e6 0xa6006801907ca)))) (q (q (q (w 0x5f41a181091869 0xd3c136886d0522 0x24ec1ee85f31192 0x232c49e894b1292) (w 0x341b987e50f36 0x2324098404f8052 0x1e6c4a483dd0be6 0xa4006801906e6)) (q (w 0x78c4564029809e 0x2ac436888d02da 0x6c0b289350152 0x6401480db0f26) (w 0x13e13581b88037 0x942032ccaf0279 0x1940de82e5199e 0xdf437984bd07aa))) (q (q (w 0x1e4c3a68125009e 0x3e8c1f287dd01b6 0xc3c35f86790cf6 0x401c16283731072) (w 0x24f44a5893b036a 0x165431582d91196 0x59400680190042 0xa400d806100fa)) (q (w 0x1ec00c401b9292 0x6c014893500fa 0x9a4130886c809f 0xd3c456837d02da) (w 0x13c351831303c6 0xdcc41c8021126a 0xf943ee80db0f26 0x1840b2800d0032)))))))) (q (q (q (q (q (q (w 0x2524187801b0052 0xa614f82888037 0xd3c3b58a930a15 0x3408883a70982) (w 0x13e00d80210032 0x151c43684490bf5 0x9a40fb84e30672 0xc2c37081970982)) (q (w 0x252c49d804f060a 0x1a7400688cb127a 0x42c0862f03ae 0x7ac010801b0032) (w 0x131c48085fa809f 0x61c43685fd0dee 0xeb41968df50cda 0x15e4260826918d6))) (q (q (w 0x6416c8111074e 0x21243cd801b0042 0x24f4465800106e6 0x232032c00d1296) (w 0x1040d64075809e 0xa40e388410c3e 0xb64027807500fa 0x6c00c8021001a)) (q (w 0x155c6a088ac8053 0x13046cb883d0cb6 0x19418286e116d2 0x18ac3c2894b1276) (w 0xa40e285810b8a 0xb64010800d0032 0xcb2020c0010036 0x5e41e9886d051a)))) (q (q (q (w 0x16042e2893b0cce 0x3400c8029038a 0x400d82d90042 0x43420340298082) (w 0x65c44084e705b6 0x18ac3c2869d117e 0xc3444640418b8a 0xf6c027c57909f6)) (q (w 0x7143b8804104d2 0x1e1416c858110aa 0xa4564862b0036 0x64000800d0042) (w 0x9a402781668083 0x13d44688dbb020a 0x1e14000800d0082 0x8400d85c50c56))) (q (q (w 0x322020c0290032 0x1cbc42a858d08b6 0x1040b2807d0ee2 0x1e142e280291592) (w 0x18ac000801b0d3a 0x600c8021001a 0x360d0819b0c5d 0x109c24f80a706b1)) (q (w 0x25430a816107ee 0x20b46168cd70d5a 0x85c00086dd0c1e 0x2dc2764019905a) (w 0x165c43580230756 0x21bc17885ed0b62 0x248449789271252 0xdcc00089231256))))) (q (q (q (q (w 0xe1440783830ffa 0x128200dc019096e 0x1c0c4f285970756 0x4e402c899f1336) (w 0x641c187fd0036 0x6e00083c88033 0x6600c80218076 0x8e00085930aed)) (q (w 0x254011861505b9 0x30f201dc0190053 0x24ac497833b0126 0xec2c080ef077e) (w 0x6448980190002 0xee00089188033 0x2c27280730959 0xb4020c4b7012a))) (q (q (w 0x58200cc0190076 0x13e0b2800f0c2a 0x19600080190842 0x59401881350b41) (w 0xc600c806500fa 0x13c00784930bd5 0x594210803103aa 0xd200cc0010032)) (q (w 0xc64a2886d1012 0x8c00c80370081 0x8e09c80408033 0x3ba00cc0190076) (w 0xfc00c40358b02 0xde01d8023105a 0xec01b89090045 0x1232014c0290047)))) (q (q (q (w 0x20201bc4d30c7e 0x160428e8037012a 0x8c0ea80190052 0x6601189130076) (w 0x30c25540238496 0x1ab407d8a4b0afe 0xde05881be8053 0x8e01d80231211)) (q (w 0x157450e842d0f75 0x268c4cd870304e6 0xe0c3fe8023133e 0x614018403f8032) (w 0x4062020c1610fd2 0x3c4073800b1c16 0x16401f89390082 0x252400c803b0052))) (q (q (w 0x250401b8a988053 0xaf41178209127a 0x93c2f385bf1286 0x214045849116ee) (w 0x1d34011802900d6 0x962011c01901b6 0xfc30688091b8e 0x24400c8041093a)) (q (w 0x8e011803b01ee 0x126402080e71011 0x164014c9451276 0x170201bc0190076) (w 0x2ddc018803f81ce 0x36c01b806b010a 0x6401d80230d4e 0x20246e3886c8047)))))) (q (q (q (q (q (w 0x2524014849905e2 0x8c0488373128a 0x27a011c03b0032 0x3c8445a40298252) (w 0x57a018c1c7152a 0x8c0b28bdf0052 0x396445640298076 0x22c4368a9902da)) (q (w 0x8c0b28029010a 0x8c0b28d730076 0x136444340238076 0x5fc2438e591272) (w 0x314011402983c6 0x151c131834e806f 0xa406582711012 0x116c01b808b0212))) (q (q (w 0x24d44a480bb1276 0x641b980230826 0x3c6c30140418076 0xdc49d83b91272) (w 0xec02080911292 0x1fcc38a88c0806f 0x152405d817110ca 0x2a5407880448083)) (q (w 0x3fa022c1651ae6 0x13e020804508b6 0x13c045813502bd 0x59403e84211ae6) (w 0x8e0008023006e 0xf843e340379226 0x642c7800b0726 0xec01188d50d56)))) (q (q (q (w 0x2142484037806e 0x387c73f874d00d6 0x17640ee80db0376 0x235435580190722) (w 0x2c0118581096a 0x196138886c809f 0x39fc03580850b82 0x1f1c039c0f10266)) (q (w 0x36c271842d0baa 0x235435580190612 0x2524005803b0046 0xec35587c51276) (w 0x3ccc7fd40758046 0x202426f407b8982 0x1ee03a894b00f6 0x13e01d8037009d))) (q (q (w 0x2bfc014834f00f5 0x1aac005836b01ea 0x18b422d802311aa 0x16041b980750826) (w 0xa601d804f006e 0x9c43cf81830171 0xdcc2a384d904d2 0xec014804c80eb)) (q (w 0x17a014c9490046 0x108433381b50252 0x391c0ee404d8002 0x1ee3558d731cb2) (w 0x594420816b06b9 0x1f1c22f876080fb 0x396472380150806 0x5946b9841300fa))))) (q (q (q (w 0x17fc013407f8d56 0x25144a582730712 0x13c3b7834f1286 0xdcc3cd881d1092) (w 0xe4403d80370032 0x59400084210d56 0x228a013c0230052 0xeec0b4808517be)) (q (w 0xe4403d80271182 0xa421086ab02ca 0x15aa013c0230002 0x18b40918ac91142) (w 0x1fc01b802708b6 0x8c01481650842 0x2a62011c4130002 0xec011802d0016))) (q (w 0x1a8400c80db00e6 0x32005c0230076 0xf2c05a400d8782 0x391c00a80450f0e) (w 0x35cc03e813f1cb2 0x1582ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(3,98967590600839),(5,13893058592),(6,9187564043220945027206),(7,123154899255329),(8,9187487455639067426862),(9,927825094242844729),(10,123159195344929),(11,24846642993039092099235815724867576661325478240270),(13,12483739762),(14,1121523314097201198),(15,1360130521329647633),(16,1523826),(17,16644694202),(21,76473782007651037207789600),(24,67705454366216860805111836),(25,69823804974949733793423406),(26,614090803668842154377303973934),(28,1612415116274950179),(29,1523894),(30,1008923428546789520),(31,1072130429711243025869003030542),(32,74961887142615522330026017),(33,85772108693537),(35,515043508537341656271311437958),(36,9187564043223428407342),(37,1121520016166436897),(38,123157785657377),(42,623984046342419740584478883872),(44,9150666050926625734753),(45,16846266539),(46,2064508),(47,100615851294873),(48,704545),(49,1121528813467484317),(50,102264245461039),(51,166042362306595),(52,626472622134669104664431165473),(54,343041848581133682446881382027504432832544),(55,12322888955985366491143),(58,4888617850369031494939696251133984),(60,22655951787956629449651299603986806281093027053600),(64,8633913987295756763182),(65,9731956782),(67,1085474173093027886),(68,9597706286),(71,9597673518),(75,7600707155339020124207),(78,9076635854412245426291),(80,1925259),(81,810742502202130478),(82,119311038955674),(84,8892344060107528740910),(87,9150670551778212118552),(93,1035928528602734689),(94,74961001311562375147143200),(95,124257096065138),(96,76473782007651037140680736),(101,30789479956497),(102,4462655056206179551408873255616652),(103,557138306314228841378277933192),(105,1126029114626801803),(106,911224825362320089969479507985),(109,432),(110,1008919575892967457),(111,1035914236226486318),(112,34155991763778153507840032),(113,62129386946608),(116,132502560841774),(117,5131994379562998022721845437816878),(118,1107986675685130387),(119,614090803558139171936909811758),(124,833264898251276334),(126,7932924188501302198318),(129,1441218403963764753),(131,76171514222283411542409331),(135,74357461319992925412966534),(137,118209782177926),(138,12986944724889504055321),(139,1035951069262037025),(141,4685716995400618433612464750747694),(142,8264825971336050040848),(143,927842139089559599),(150,1360184397399375886),(151,614090803521065506265130491936),(157,1125986225015685152),(160,927821796849270862),(161,1121520015293784209),(164,4462655062553778140785109888090264),(166,72844274430684240670031904),(170,15101018236),(172,84122707042350),(186,436897547668365329),(198,123708078497937),(204,563003285104230429),(205,873790146729820294),(207,873796743799586950),(211,6530926609500642304046),(212,873793445264703622),(213,873797843311214726),(215,16107331696),(216,1657386792527716369),(219,4464621025927287398432),(224,75264524642109967228846224),(227,123155504037921),(228,10846928735012546469894),(229,1040432129102463022),(231,594280739692506680201109241888),(233,100616522227758),(234,127005875298350),(238,614092617278932509601144324230),(239,7158160947851935432750),(241,1085491218274820249),(244,1058441029919817774),(247,2434168957718266375670545084858400),(251,132503030603822),(252,1049437680767713326),(253,14429692049),(256,16779059357),(264,95119232557102),(270,129204093018158),(272,1040432681274490926),(273,9076834030390720249999),(275,1053944578930204810),(276,1121528812863414441),(278,619045284278017209959238000754),(280,12987016787981905813536),(283,684626311486234648),(285,12987052816778924843040),(287,1040432131384459310),(290,1121528813870252205),(292,124806650757288),(296,1360113478899384334),(297,1261682),(299,10738704519),(306,96768164479022),(321,1044962120432017454),(339,100617462112370),(341,13577348635934461648913),(342,571996610354788220889556426798),(343,1058472919313989746),(346,86321730248750),(348,626472924587507460155802927218),(351,8295815047059457006195102043095072),(355,11878727712),(359,1657386792058101839),(360,123709018054801),(361,203417369485362),(366,1040432129304018990),(368,7140032177226189398194071995605024),(372,9187316318854703898670),(373,74356870758437199585361966),(375,9335169526511208603694),(377,1121523313090437166),(409,9799024774),(411,202317723639856),(412,53332488683552),(416,1080947483117223969),(423,138550948626493),(424,1121523865061097655),(429,3579082729847909646368),(430,123155772538913),(431,479138343840596640478122039811007288967193),(432,9297996768450333007969),(433,139103053217825),(437,132506252230809),(440,74962293209700666021363758),(441,413),(449,420),(453,41875712499088504229061340199548895265),(459,72543851202616101191286928),(464,9187564039925631680666),(467,4026990624),(468,116561924391106),(472,74355800919336318439153710),(482,1013430876666085521),(483,616563963332200838486138626094),(484,12214747190),(487,8855157811595044765808),(496,1925267),(498,428),(502,7932937721840172687406),(505,424),(506,500954136914040568625366293155679532867616),(508,123709555286161),(510,1080977172749623377),(515,616568497394396769846455304342),(516,15200626076826045120544),(527,5030631862445638813233886274527278),(528,1490998),(529,139104932946103),(535,1139547610358931570),(540,69822624248208381634109583),(551,1040432681274720302),(552,10738556974),(554,70730646652354481600380956),(563,623997044324473768516387455091),(567,76171477058537500743311392),(569,9150512904347959033953),(571,2056306),(578,76169927532028709454045288),(585,8633913987296629211182),(588,62126165450784),(593,129203757473838),(594,9224430507024505192495),(597,4990042271138184995248929181163567),(598,7157994304219489812526),(600,15052993577442018517068),(601,4990042271138184995248929785143343),(604,87971198984238),(605,101716235460654),(607,8486470661088325591190),(609,810744701494034478),(614,80273945772048),(617,96768164454446),(622,74356096071763240099594286),(625,53332220182560),(626,7158160942353773314094),(641,8634112156672664846374),(642,517972787932479526),(646,53332488618016),(647,1040432130646196270),(650,15053106169082507141192),(652,123705125642286),(654,1044962122311065646),(657,1121528813467484320),(658,563016481593065532),(663,4612194984014454849553),(665,1139534415615557826),(666,544988887132012576),(667,1040449723772100654),(668,9187491972985744785565),(673,135253017944150),(674,74357424237336549335040047),(675,4026925088),(678,544997684231733304),(683,563003285641101341),(685,508960090113040416),(689,9187537021624724111406),(691,96722588838731328396951584),(697,824251650273296430),(698,4990042271138222037374558282866735),(699,2015467),(700,3758489632),(701,129208120270962),(702,1080987069696835665),(704,15705333875),(705,463919145969901590),(716,69521130482871455388450832),(718,76170222544830296958304288),(721,1058442679187234862),(726,70730536107026070811787310),(733,1085496714423746606),(735,1080943079433035808),(736,1072130429711229515070120919054),(742,96767426256942),(744,132502762119214),(747,623996742093032377854448730280),(750,34155733468823775514845216),(752,118207097659506),(753,1053968769125081187),(762,129758144544938),(763,1040432131183132718),(764,4612194984015663063088),(776,1116979029653635192),(779,453139857702398665503816491033),(785,9187564043223227007144),(788,1135039063399170220),(791,1121528813870399654),(794,87971467452462),(800,1121523315238314134),(804,123705394077742),(807,84672462856238),(814,134705409581170),(816,138003944464498),(817,135804786811034),(818,9224493557419087405170),(820,62126433886240),(821,87970997657646),(825,8486511163792654278743),(832,10884029392041627942946),(837,67707003892721253980946465),(842,8523269561548874711178),(850,16577650802),(851,16577388658),(860,10537345174),(865,16980435058),(869,75567051222394756477927538),(870,9187586562323224404118),(877,16980598898),(881,16846250098),(894,123709823721629),(897,8634112177563386011744),(906,100615851237521),(914,1035946125621125267),(924,3506223),(931,12483518598),(932,9335174032859279827128),(934,3547439),(941,3514641),(947,75264709082511512360452249),(950,123707340333203),(958,123155705282656),(961,1121523865665069209),(970,3350841),(971,16712032439),(995,74962477487990216754020486),(996,3481935),(997,3514703),(998,10537230429),(1000,1035908187906162790),(1014,1080944184179867760),(1016,702641815480746012),(1017,1116972981198831736),(1022,3449191),(1026,873798944500670602),(1027,9335174021313266729120),(1028,136351925338169),(1040,5030631862445306618670890688569376),(1046,15436898419),(1047,3449203),(1049,100615851221127),(1051,15705358563),(1056,123155772473377),(1057,12282208409),(1067,299615645461887276137289482254),(1069,9150666052578712027296),(1070,1925340),(1074,1117015862554853409),(1083,1013426478418247825),(1090,123707340308633),(1091,684627416971264024),(1104,123709890822338),(1109,2039922),(1111,1013431425616593053),(1127,98967926169768),(1130,1040433780785995891),(1133,9298280544710786883699),(1139,74355800919345115539062899),(1140,13577312602188029493265),(1144,138003944398963),(1146,9298285049412408860786),(1148,1134987379708313724),(1156,15772082290),(1157,58639691477375343364489330),(1161,1892466),(1163,118761685434482),(1165,1013431426757615810),(1170,16778739846),(1292,3481959),(1317,118209782169742),(1342,968375636992401550),(1343,3514721),(1354,1008886590141939808),(1362,3481903),(1370,10738606219),(1378,2072801),(1407,2072822),(1425,135255433961638),(1437,3481969),(1439,1135039063399211180),(1444,10537320590),(1467,131951059410991),(1475,135254359990407),(1519,100616052613262),(1528,977398780709625990),(1542,1139548161054572717),(1553,15772475607),(1566,136351656902713),(1605,127008022913159),(1616,1121528814205984976),(1627,124806851911818),(1643,16980558059),(1657,16779108535),(1673,544757697290793403921059741836),(1676,10067533966),(1682,9076834030390720249990),(1688,187),(1691,2072796),(1706,8301958174457740894356),(1720,16779256039),(1743,16779255991),(1752,10738671763),(1759,1107986124788465811),(1763,10268844167),(1767,968374534997622918),(1798,12282232979),(1799,74356096071763240099594374),(1800,1117015867252736089),(1801,7896134288640320413774),(1803,10067493003),(1806,1080981022584717456),(1807,106663836344454),(1809,6752183951195412414550),(1830,1112489724482896014),(1834,9298194954321929101383),(1836,100616052646035),(1843,9076834030390720520326),(1844,100616052621465),(1849,1121523862846480534),(1856,100949106403997718168084494),(1882,1121531561172869304),(1885,1121521114201645228),(1887,1245208),(1910,9261387045017488916633),(1931,74357461319992925412966543),(1936,10537279627),(1965,132506252443793),(1977,1121528813870096557),(1986,8265136755452319170704),(2002,13208332681419566997542),(2004,1117015867253014617),(2014,1116994972370608217),(2016,9298086840441269624910),(2027,119310837670039),(2030,963872585040011353),(2033,100616052547719),(2043,16980435127),(2051,1008923976758403161),(2055,873790147669377158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404526 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5200cc3270ecd 0x2c00084210096 0xfb4733400b8046 0x308c01a40158016) (w 0x371c0094023883e 0x25ec02c857d0a9a 0x253c03c80bd0992 0x8c49c800b1306)) (q (w 0x3ea42ad40138076 0xec0118013004f 0x74c04780808027 0x160401980590006) (w 0x4c4a240298016 0x4e01d80230052 0x4c350800b1a49 0x8e01d80fb07da))) (q (q (w 0x8c0ea83e111cd 0xec07d80130d42 0x384c4218fc08053 0x22e406f8672805b) (w 0xb402e819907ea 0x20743f284e30a1a 0xb61f287cb06e6 0x3f7201bc00b07f9)) (q (w 0xdc271802d05e6 0x108c01489390016 0xa601d80130bb6 0x3ec392811305d5) (w 0x14dc366851c808b 0xec35080fb0046 0x4e01485810026 0x24da011c0e702b1)))) (q (q (q (w 0x9f415f404b8016 0xb402e85f90a2a 0xb3c26385131a6e 0x10ec01c855b0462) (w 0x1f9440e87fd0096 0x24e401983730706 0x2c01485810026 0x75402240138076)) (q (w 0x2c1f680fb11ce 0x24ec00989448053 0x126418284be8027 0x2354089402d81f6) (w 0x17040358a4b005a 0x1ab407d800b01b6 0xb600982730076 0x2f44108dc70af9))) (q (q (w 0xb449c800b0026 0xb4013803b00b2 0x6dc47981ee804f 0xce025843b04e6) (w 0x9e00980270b2a 0x12c42da87950639 0x156c071811503de 0x19a415e84090876)) (q (w 0xdcc40e83370932 0x19c49b804584e6 0x1ce406d8a7f0e9a 0xb449c80270d62) (w 0x251400580130002 0x41e480139276 0x349411180fc804f 0x9c07d800b0d4a))))) (q (q (q (q (w 0x224711402d8026 0xb40e582dd011e 0x4c24b802701f6 0xc0c15380f8804f) (w 0x74c07b808f09ba 0x16400180050012 0x244c009803b0d4e 0x15444640038026)) (q (w 0xdcc01b87e5022a 0xc217800b1272 0x1600980270076 0x9c01b8fdd09c5) (w 0x1601d800501ce 0xab43328f170145 0x2c2bd85630dc6 0x67a004c1d50d4e))) (q (q (w 0xb742fb808f0112 0x8b45f8801c805b 0x197433088cf03f2 0x84475d844f054e) (w 0x16b404484d30a1e 0x2401680f7021e 0x140ea81cb1646 0x9c01d86a70006)) (q (w 0x2082001c0130016 0x29f426083050bba 0x3ec48b85e1097e 0xc009801b00b2) (w 0x144c1ad40058016 0x49441b885d069e 0x94c25f86cb0982 0x3ec23b82b9122e)))) (q (q (q (w 0x2c24b86a50a86 0x4c00d800504e6 0x15f407040058006 0x25ec26485b11b8e) (w 0x382004c9831042 0x252480389410b62 0xc02c80090876 0xec00289390016)) (q (w 0x1d3403380448013 0x439c80db14fe 0x2400dc6b10096 0x1600180051272) (w 0x261298c8b0225 0x142ca80330005 0x14004803a803b 0x6c00e40058026))) (q (q (w 0x251400180051272 0x1603b8e168007 0xa2001c0031275 0x2600587250d5a) (w 0xc4a4812f02a9 0x2504155886c8027 0x6e0058949126e 0x134c132808f0fd9)) (q (w 0x2448c401d835e 0xc5434040278002 0x15e42a381c90472 0x9fc21f806f0362) (w 0x1e0c324888d10da 0x2742d785b50e8e 0x140c2f181bb0b2e 0x24dc35083af0aee)))))) (q (q (q (q (q (w 0x4465893d1232 0x28643e48b3b0016 0xe640a4402987e6 0x1bf42b588850746) (w 0x5fc2938125072e 0x24e401480028067 0x9e4a08013004e 0x2512014c0f70761)) (q (w 0x4dc3e34027804e 0xde28c864901ee 0x250c2d88ac50909 0x2fc01b800b1292) (w 0xec3538909106e 0x1f1a01bc003004e 0x2502022c45104ae 0x2b1447a4037806e))) (q (q (w 0x11dc01d86a7006e 0x22ac4a28003004e 0x3dc3354027804e 0x5fc3b68044806f) (w 0x2ad47f187c6808b 0xfa027c1851c1a 0x21b4414880900e2 0x252449b801b039e)) (q (w 0x2ddc01d800b128a 0x4c353804f004e 0x1262009c03b0006 0x66c0cf87ed0c2e) (w 0x383455a8fe3110e 0x367a01fc185031a 0xcc1a780598dbe 0xc009803f0b7e)))) (q (q (q (w 0x4e01d80270016 0xc14403874910ed 0x50c3348499069e 0x344c16a86d0804f) (w 0x22bc2d78d55081e 0x387475a80e30752 0x5fc29c8767085a 0x4e49a8012807f)) (q (w 0xcd425d88f10a21 0xb7411f818302a6 0x77408d8cb71b7e 0x27407780350946) (w 0xec00986ab03aa 0x1e6c2b340358006 0xd4361834f06e6 0xec00986ab008a))) (q (q (w 0xd3a01ac9450006 0xc6b881430dbe 0x9fc297405d8026 0x24dc436894b1286) (w 0x3f5c110406f8016 0x16bc182828306a2 0x21b413f88e90af2 0xfcc59d800b126e)) (q (w 0xdcc3cd856700ba 0x176009803b006a 0x124c0d386490529 0x1fb41e380890946) (w 0x7401680f701f6 0xec0ea805d035e 0x4c001800b006a 0x221421c8bde803b))))) (q (q (q (q (w 0xc1440480358306 0xec00980030932 0x9a02ec945003a 0x3544a14027830a) (w 0xd3a039c04b10da 0xc14013803f15fe 0x9cc3348499068a 0xc009803b0d56)) (q (w 0x2514005801d00ba 0xfe445085688007 0x22841e24013830a 0x4e00984f109ee) (w 0x132001c9350005 0x9cc42b401d9fc6 0x15f45ef806b001e 0x3740e38865022e))) (q (q (w 0x108403081650016 0x59400e80010006 0x3e00180010842 0x18a459f839d008d) (w 0x14c17c85f519ae 0x7a427284a3043a 0x8c32485191fc6 0xbe4249401d8106)) (q (w 0x1924041801d009e 0x10840b2800f0a32 0x129200ec0010006 0xc0b2871b01a6) (w 0x4210882d009e 0x13a011c01d001e 0x108401180278d4e 0xe2a011c00f0002)))) (q (q (q (w 0xfcc5528067158a 0x7400780030016 0x421080270046 0x2cec00d400f801e) (w 0x1f1a007c00f07e6 0x1f1a00dc7151e42 0x2f7c02b801d9c1a 0x3f8c00d835d1cd2)) (q (w 0x108400786ab02ca 0x1aac02780010006 0x8e0008421001e 0x10844208843038d) (w 0x9e01180010006 0x36fc02180e70059 0x1aac0b281d5008a 0x14cc32e8c0c805b))) (q (q (w 0x33c42d84f90b52 0xc0c157806f0db6 0x7640178025000e 0x25c191831f11aa) (w 0x22145ef803500ae 0x2c355816501ce 0x10840078027005a 0x1e01180030002)) (q (w 0x1db43e380a100e5 0x2cec55287c90086 0xb435588d507e6 0x4210800f004e) (w 0x3e00380230006 0x1a403786e30401 0x9c003800f0086 0x1e001800b0046))))))) (q (q (q (q (q (q (w 0x6bc0b28fe3079d 0x3e00080030842 0x39c0b686b91179 0x1084007834110fa) (w 0x1e00380010006 0x2f7c07680571c1d 0x3e35083271cd2 0x1c54011c1770061)) (q (w 0x3c75f835d027e 0x12ca012c1651fc6 0x2f7c26e890b0d2a 0x17c090832701ce) (w 0x9442081c71cb2 0x421086a102ca 0xc0038013004b 0x663508018804f))) (q (q (w 0x1c012800b0065 0xc01380010842 0x9401380190086 0xc2108165000e) (w 0x922001c9350002 0x75417485810b76 0x171401d851d0092 0x136c0a640078006)) (q (w 0x24844978c3d1116 0xcca00cc0030002 0x3a42d188051a32 0x994043801903a6) (w 0x9e00181f70106 0x16c2e68e4d0e39 0x9941778371044e 0x17442eb402d8006)))) (q (q (q (w 0x387c807864f03be 0xb413281d30ae6 0xc074808303ee 0x21c0fb8019004e) (w 0x2ec54a40198006 0x17c25c8e590c22 0x9e07382b502f6 0x2ec182851301d5)) (q (w 0xdcc3f280c10476 0x2449c893b1292 0x1fca016c03b0dbe 0x1144706802f8176) (w 0x24ec09d818f006e 0xec36f80091c22 0x11ca016c019005a 0xdcc3f282e1004e))) (q (q (w 0xec00489390016 0x6600c802d1276 0x371c0028db1005d 0xaa013c0e70302) (w 0x1b7c4a488091f7a 0x20cc237402b804e 0x9c01589490176 0x14d418b8016804f)) (q (w 0x32c081801f04a2 0x21b40388271087a 0x1d6c005893d126e 0x1d341b9879b0e72) (w 0x2c239810101b6 0x5e01d893b004e 0x2c1b0884308e5 0x6400b8948803f))))) (q (q (q (q (w 0x604002801c802f 0x11bc49d400581ce 0x235457f801b000a 0x6600b803b0d56) (w 0x2bfc4a4801f0075 0x5c00c803b0d56 0x1d449c40179276 0x2ad448d834f0fe6)) (q (w 0x3d6c56282d11c1a 0xc236856d0152 0x421081851fc6 0x2942b44019802e) (w 0x239a00dc1250ad6 0x7607d84ab170e 0x7e09286630089 0xe9a013cac5002d))) (q (q (w 0x7c013834f1012 0x5c001836b0076 0x5fc293801a803f 0x151c18d82368037) (w 0x64013834f074e 0xc1b5801f0036 0x221a00bc949002e 0x1a2c26681e302e6)) (q (w 0xc72c8635095a 0x5940008421006e 0x12b40b684cc8033 0xdc2288e0d0fe2) (w 0x5c210801902ca 0x8c75f40198002 0x59412b812500be 0x1084005811f027e)))) (q (q (q (w 0x6c00b80190002 0x3f8c05d877c8033 0x5941ae8e691082 0x1200dc0010842) (w 0xd744208fe30d56 0x5c000842102ca 0x6c4d140058032 0x2f7c02b80050082)) (q (w 0x21041ae8fe31cd2 0x5c000842102ca 0xdac00140058032 0x2ad447c401b800a) (w 0xd8c1a785251c1a 0x10840b28f5b0a26 0x6c02180030002 0x6e0028019002e))) (q (q (w 0xc7f1836b0085 0x6000842102ca 0x6c4608169015d 0x5c00c80050002) (w 0x5ec00740018006 0x130c30b82c6800b 0x66c0cf81ab110e 0xba472c86350352)) (q (w 0xec3508029000a 0x40018063004a 0x1a840cd88e6801f 0x3a0444d40178002) (w 0x21b200cc89110c6 0x64265804b02ea 0x58c03580170022 0xa4003800b03be)))))) (q (q (q (q (q (w 0x41f987c90d42 0x132c3e683388023 0x24e4008888d1276 0x1400381250012) (w 0x9401d86a10052 0x5f4000800300c6 0x3e140664009801e 0x188c1228f73007a)) (q (w 0x7440b18e7300a2 0x239c09085c50c82 0x7ec07d8dcf0956 0x2c08f86a10006) (w 0x1f442658582801f 0x1662008c141110e 0x45400c4017823a 0x12c00b8071087a))) (q (q (w 0xdcc3f280111e42 0x24e400583f30f92 0x1a8425580d11276 0x46007800b023e) (w 0x236c01e8501020d 0x16042f48ff71942 0x33cc0068f210382 0x1400780110b8a)) (q (w 0x1a840018063004a 0x2c01d811f0002 0x12cc5a440058012 0x47c00288d501ee) (w 0x2c004803b0d42 0x2bfc02a40058002 0x9407386a10016 0xec6cf83271dda)))) (q (q (q (w 0xc9c776893b0002 0x26000803b1b3e 0xa470f813311cd 0x36000803b0d42) (w 0x3a40fb805b0c89 0x2bfc2ce806d085a 0xec6cf86a10016 0x12c49c85490006)) (q (w 0x1a842a48025002a 0x2400080050076 0x9a41d0400f9276 0x3c00680118a8e) (w 0xc3508aff069e 0x3600280010076 0xd3c00681510021 0xc3508aff0a46))) (q (q (w 0x3c00080050076 0x5940548042801b 0x14001800f001a 0x1e00080070012) (w 0x1b4c2a282c90ae9 0x2635080030452 0xec35087250039 0x3600580070002)) (q (w 0x140c0dd809d1249 0x24e43508941075e 0x1c0c7d2400f8dbe 0x3c02540119336) (w 0x155c4c2400f8f2e 0x266a00ac9751162 0x226c16989c106be 0x34407382970b06))))) (q (q (q (w 0x5e182830105fa 0x27044e38e550a09 0x22e41d784548033 0x6c2ab80108037) (w 0xe400b81bb0032 0xc1400484c1002a 0x151c1d3826d04d6 0x3449c800f069e)) (q (w 0xfcc50c83730fca 0x1e5c0058383105e 0x14003803b0d42 0x16400040098002) (w 0xd3c0328546801b 0xec0028013001a 0x1600380010012 0x140b285230049))) (q (w 0x4b2002c0030002 0x1d34525840700d6 0x36c0dd8e1f01f6 0x2bfc2c0862f08ce) (w 0x1a74003800b0aee 0xc002800111aa 0x34c449a80210076 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h32 h55 h59 h61 h79 h95 h96 h101 h105 h109 h119 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2404526 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3791,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1010 82),(R u34 Z1911 34),Z2757⟩,⟨⟨Z333,Z3916,Z333,Z333⟩,Z1211,(R u34 Z2119 34),Z2991⟩,⟨⟨Z565,Z4021,Z565,Z565⟩,(R Z1392 u95 95),Z2271,Z3220⟩,⟨⟨(R u79 Z808 79),Z4111,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u32 Z1630 32),Z2539,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,Z1991,Z2795⟩,⟨⟨Z386,Z3937,Z386,Z386⟩,(R Z1260 u29 29),Z2179,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z646 79),Z4041,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1424,(R u109 Z2356 109),(R u63 Z3266 63)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4138,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1737 98),Z2630,Z3617⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,(R u82 Z1113 82),Z2025,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),Z2223,(R Z3096 u59 59)⟩,⟨⟨Z704,(R Z4059 u29 29),Z704,Z704⟩,(R Z1497 u95 95),Z2381,Z3325⟩,⟨⟨Z926,Z4157,Z926,Z926⟩,Z1790,Z2671,Z3665⟩⟩,⟨⟨⟨Z287,Z3886,Z287,Z287⟩,(R Z1178 u119 119),Z2051,Z2956⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,Z1358,Z2252,(R u127 Z3154 127)⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z4093,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,Z1545,Z2474,Z3432⟩,⟨Z967,(R u98 Z1828 98),Z2719,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u34 Z1922 34),Z2767⟩,⟨⟨(R u79 Z340 79),Z3922,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1218,(R u34 Z2131 34),Z2997⟩,⟨⟨Z591,Z4026,Z591,Z591⟩,Z1398,(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),(R Z3224 u128 128)⟩,⟨⟨Z816,Z4117,Z816,Z816⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1075,(R (R Z2009 u111 111) u119 119),Z2805⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,Z1273,Z2188,(R u127 Z3061 127)⟩,⟨⟨(R u109 Z651 109),Z4045,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1436,(R u109 Z2361 109),(R u63 Z3270 63)⟩,⟨⟨(R u82 Z902 82),Z4142,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 (R Z1745 u66 66) 98),Z2644,Z3632⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,Z1126,Z2029,(R Z2911 u128 128)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R u82 Z1323 82),Z2229,Z3112⟩,⟨⟨Z719,(R Z4063 u29 29),Z719,Z719⟩,(R u32 Z1513 32),Z2435,Z3333⟩,⟨⟨Z938,Z4162,Z938,Z938⟩,Z1795,Z2680,Z3684⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3900,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,Z2055,(R Z2963 u105 105)⟩,⟨⟨(R u79 Z545 79),Z4008,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1367 u59 59),Z2256,(R u127 (R u109 Z3164 109) 127)⟩,⟨⟨(R u32 Z789 32),Z4097,(R u32 Z789 32),(R u32 Z789 32)⟩,(R Z1550 u96 96),(R (R Z2484 u111 111) u128 128),Z3491⟩,⟨(R u18 Z974 18),(R u98 Z1838 98),Z2731,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,(R u98 Z1948 98),Z2779⟩,⟨⟨(R u79 Z344 79),Z3928,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1232 u96 96),(R u98 Z2158 98),Z3007⟩,⟨⟨Z608,Z4030,Z608,Z608⟩,Z1403,(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),(R Z3229 u128 128)⟩,⟨⟨Z830,Z4121,Z830,Z830⟩,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1082 18),Z2014,(R Z2880 u55 55)⟩,⟨⟨Z406,Z3949,Z406,Z406⟩,Z1282,(R Z2196 u59 59),Z3071⟩,⟨⟨(R u79 Z656 79),Z4049,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1443 u96 96),(R u109 Z2365 109),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u82 Z909 82),Z4148,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1765,Z2652,Z3639⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1154 u55 55),Z2040,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z512,Z3991,Z512,Z512⟩,(R u82 Z1331 82),Z2235,(R Z3119 u128 128)⟩,⟨⟨(R u79 Z751 79),Z4081,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1519,Z2450,Z3357⟩,⟨⟨Z952,Z4166,Z952,Z952⟩,(R u34 Z1802 34),Z2691,Z3704⟩⟩,⟨⟨⟨Z310,Z3906,Z310,Z310⟩,(R u32 Z1190 32),Z2060,Z2968⟩,⟨⟨(R u79 Z550 79),Z4012,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1375,Z2261,Z3195⟩,⟨⟨(R u32 Z793 32),Z4102,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u63 Z1571 63),Z2488,Z3498⟩,⟨(R u18 Z986 18),Z1850,(R (R Z2747 u101 101) u119 119),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R Z1979 u55 55),Z2787⟩,⟨⟨Z353,Z3933,Z353,Z353⟩,Z1239,Z2171,Z3017⟩,⟨⟨Z614,(R Z4034 u29 29),Z614,Z614⟩,(R u32 Z1412 32),Z2343,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4134,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1731 98),(R (R Z2616 u55 55) u59 59),Z3613⟩⟩,⟨⟨⟨Z146,Z3858,Z146,Z146⟩,(R u18 Z1094 18),Z2018,Z2897⟩,⟨⟨(R u65 Z434 65),Z3955,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),(R (R Z2218 u105 105) u111 111),Z3091⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R Z4054 u29 29),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,Z1493,Z2370,Z3320⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4153,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1778,Z2656,Z3647⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1161,Z2044,Z2940⟩,⟨⟨Z532,Z3995,Z532,Z532⟩,Z1341,Z2241,(R Z3123 u128 128)⟩,⟨⟨(R (R u79 Z771 79) u95 95),Z4089,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,Z1533,Z2459,Z3392⟩,⟨Z963,(R u34 Z1814 34),Z2699,Z3719⟩⟩,⟨⟨⟨Z329,Z3912,Z329,Z329⟩,(R u32 Z1197 32),Z2080,Z2977⟩,⟨⟨(R u79 Z556 79),Z4016,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1387,Z2267,(R Z3199 u61 61)⟩,⟨⟨(R u32 Z797 32),Z4107,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1620 32),Z2513,Z3524⟩,⟨(R u82 Z1000 82),(R Z1877 u45 45),(R Z2751 u101 101),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u34 Z1912 34),Z2761⟩,⟨⟨(R u79 Z334 79),Z3917,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1212,(R u34 Z2125 34),Z2992⟩,⟨⟨Z585,Z4022,Z585,Z585⟩,(R Z1393 u95 95),Z2273,Z3221⟩,⟨⟨(R u79 Z810 79),Z4112,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u32 Z1631 32),Z2541,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1071,(R (R (R Z2005 u101 101) u111 111) u119 119),Z2800⟩,⟨⟨Z387,Z3938,Z387,Z387⟩,Z1262,Z2181,(R u127 Z3055 127)⟩,⟨⟨(R u79 Z647 79),Z4042,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1428,(R u109 Z2357 109),(R u63 Z3267 63)⟩,⟨⟨(R u18 Z890 18),Z4139,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u98 Z1739 98),Z2640,Z3618⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3863,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1114 82),Z2026,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2224,Z3099⟩,⟨⟨Z712,(R Z4060 u29 29),Z712,Z712⟩,(R Z1499 u95 95),(R u63 Z2388 63),Z3327⟩,⟨⟨Z935,Z4159,Z935,Z935⟩,Z1791,Z2673,Z3670⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3895,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2052,(R Z2959 u105 105)⟩,⟨⟨Z542,Z4005,Z542,Z542⟩,(R Z1363 u59 59),Z2253,(R u127 Z3161 127)⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4094,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,Z1546,Z2476,Z3439⟩,⟨Z969,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1044 u29 29),(R u98 Z1942 98),Z2768⟩,⟨⟨(R u79 Z341 79),Z3923,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1224,(R u34 Z2134 34),Z2998⟩,⟨⟨Z595,Z4027,Z595,Z595⟩,(R u32 Z1399 32),(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),(R Z3225 u128 128)⟩,⟨⟨Z818,Z4118,Z818,Z818⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R (R (R Z2010 u101 101) u111 111) u119 119),Z2859⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,Z1274,(R Z2191 u59 59),(R u127 Z3062 127)⟩,⟨⟨Z652,Z4046,Z652,Z652⟩,Z1440,(R u109 Z2362 109),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u82 Z903 82),Z4144,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1746,(R Z2645 u119 119),Z3633⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2030,Z2912⟩,⟨⟨Z488,(R Z3985 u29 29),Z488,Z488⟩,(R u82 Z1325 82),Z2230,Z3113⟩,⟨⟨Z721,(R Z4064 u29 29),Z721,Z721⟩,(R u32 Z1514 32),Z2436,Z3335⟩,⟨⟨Z948,Z4163,Z948,Z948⟩,Z1796,Z2681,Z3686⟩⟩,⟨⟨⟨Z300,Z3901,Z300,Z300⟩,(R u32 Z1184 32),Z2056,(R Z2964 u105 105)⟩,⟨⟨Z546,Z4009,Z546,Z546⟩,Z1369,Z2257,(R u127 Z3165 127)⟩,⟨⟨Z790,Z4098,Z790,Z790⟩,(R Z1552 u96 96),(R (R Z2485 u111 111) u128 128),Z3493⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),Z2733,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,Z1958,Z2781⟩,⟨⟨Z345,Z3929,Z345,Z345⟩,(R Z1233 u96 96),(R u98 Z2160 98),Z3013⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,Z1404,Z2329,(R u63 Z3235 63)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4122,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2587 82) 98),Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2015,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z420 1),Z3950,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,Z2205,Z3085⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4051 u29 29),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,(R Z1445 u96 96),Z2367,Z3317⟩,⟨⟨(R u82 Z910 82),Z4149,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1766,Z2653,Z3641⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1155 u55 55),Z2041,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z520,Z3992,Z520,Z520⟩,(R u82 Z1332 82),Z2236,(R Z3120 u128 128)⟩,⟨⟨(R u79 Z752 79),Z4082,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1520,Z2453,Z3359⟩,⟨⟨Z960,Z4167,Z960,Z960⟩,(R u34 Z1810 34),Z2693,Z3706⟩⟩,⟨⟨⟨(R Z321 u15 15),Z3907,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u32 Z1191 32),Z2063,Z2969⟩,⟨⟨(R u79 Z551 79),Z4013,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1376,Z2262,Z3196⟩,⟨⟨(R u32 Z794 32),Z4103,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u32 Z1607 32),Z2499,Z3501⟩,⟨(R u82 Z997 82),Z1855,(R Z2748 u119 119),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R Z1982 u55 55),Z2788⟩,⟨⟨Z376,Z3934,Z376,Z376⟩,Z1245,Z2172,(R u127 Z3045 127)⟩,⟨⟨Z615,Z4037,Z615,Z615⟩,(R u32 Z1413 32),Z2344,(R u127 Z3253 127)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4135,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1732 98),(R (R Z2619 u55 55) u59 59),Z3614⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,(R u82 Z1103 82),Z2019,Z2898⟩,⟨⟨(R u65 Z437 65),Z3956,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R (R Z2219 u105 105) u111 111),(R Z3092 u59 59)⟩,⟨⟨(R u109 Z663 109),(R Z4056 u29 29),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1494 u95 95),Z2371,Z3321⟩,⟨⟨Z917,Z4154,Z917,Z917⟩,Z1780,Z2664,Z3651⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2045,Z2943⟩,⟨⟨(R Z533 u15 15),Z3996,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1342,Z2242,(R u127 Z3151 127)⟩,⟨⟨(R (R u79 Z772 79) u111 111),Z4090,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,Z1534,Z2460,Z3397⟩,⟨Z964,Z1824,Z2700,Z3721⟩⟩,⟨⟨⟨Z330,Z3913,Z330,Z330⟩,(R u32 Z1199 32),(R Z2086 u45 45),Z2978⟩,⟨⟨(R u79 Z557 79),Z4017,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1388 u95 95),Z2268,(R Z3200 u61 61)⟩,⟨⟨(R u79 Z804 79),Z4108,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u32 Z1623 32),Z2525,Z3536⟩,⟨(R u82 Z1007 82),Z1905,(R (R Z2752 u101 101) u119 119),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u34 Z1916 34),Z2762⟩,⟨⟨(R u79 Z335 79),Z3918,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R u34 Z2126 34),Z2994⟩,⟨⟨Z588,Z4023,Z588,Z588⟩,Z1394,Z2275,Z3222⟩,⟨⟨(R u79 Z812 79),Z4113,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u32 Z1632 32),(R u34 (R u18 Z2551 18) 34),Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R (R Z2006 u101 101) u111 111),Z2802⟩,⟨⟨Z395,Z3939,Z395,Z395⟩,Z1264,Z2183,(R u127 Z3056 127)⟩,⟨⟨(R u109 (R u79 Z648 79) 109),Z4043,(R u109 (R u79 Z648 79) 109),(R u109 (R u79 Z648 79) 109)⟩,Z1429,(R u109 Z2358 109),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4140,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1740 98),(R Z2641 u119 119),Z3619⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2027,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z455 u105 105),Z3981,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u82 Z1319 82),Z2226,Z3101⟩,⟨⟨Z716,(R Z4061 u29 29),Z716,Z716⟩,Z1500,(R u63 Z2390 63),Z3328⟩,⟨⟨Z936,Z4160,Z936,Z936⟩,Z1792,Z2678,Z3680⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3896,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2053,Z2960⟩,⟨⟨(R u79 Z543 79),Z4006,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1364 u59 59),Z2254,(R u127 (R u109 Z3162 109) 127)⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,(R Z1547 u96 96),Z2479,Z3488⟩,⟨Z970,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1048 u29 29),(R u98 Z1943 98),Z2776⟩,⟨⟨Z342,(R Z3924 u29 29),Z342,Z342⟩,Z1227,(R u98 Z2154 98),Z3003⟩,⟨⟨Z597,Z4028,Z597,Z597⟩,(R u32 Z1400 32),(R (R u109 (R Z2325 u105 105) 109) u111 111),(R Z3226 u128 128)⟩,⟨⟨Z821,Z4119,Z821,Z821⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2011,Z2872⟩,⟨⟨Z403,(R Z3945 u29 29),Z403,Z403⟩,Z1277,(R Z2193 u59 59),(R u127 Z3063 127)⟩,⟨⟨(R u109 Z653 109),Z4047,(R u109 Z653 109),(R u109 Z653 109)⟩,(R Z1441 u96 96),(R u109 Z2363 109),(R u63 Z3272 63)⟩,⟨⟨(R u82 Z906 82),Z4145,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1751,(R Z2646 u119 119),Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3875,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1151 u55 55),Z2031,Z2920⟩,⟨⟨(R Z509 u66 66),(R Z3986 u29 29),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),Z2231,Z3117⟩,⟨⟨Z722,Z4079,Z722,Z722⟩,(R u32 Z1515 32),Z2446,Z3339⟩,⟨⟨Z949,Z4164,Z949,Z949⟩,Z1798,Z2682,Z3697⟩⟩,⟨⟨⟨Z304,(R Z3902 u29 29),Z304,Z304⟩,(R u32 Z1187 32),Z2057,Z2965⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,Z1370,Z2258,(R u127 (R u109 Z3166 109) 127)⟩,⟨⟨(R u32 Z791 32),Z4100,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2486 u111 111) u128 128),Z3495⟩,⟨(R u18 Z983 18),(R u98 Z1840 98),Z2735,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3813,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1057,Z1959,Z2782⟩,⟨⟨(R u79 Z346 79),Z3931,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1234 u96 96),(R u98 Z2161 98),Z3015⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,(R u32 Z1406 32),Z2341,(R u63 Z3236 63)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4123,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2594,Z3587⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2016,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z421 1),Z3952,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2216,Z3086⟩,⟨⟨(R u79 Z658 79),(R Z4052 u29 29),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1446 u96 96),Z2368,Z3318⟩,⟨⟨(R u82 Z912 82),Z4150,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1768,Z2654,Z3642⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1156,Z2042,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z3993,Z522,Z522⟩,(R u82 Z1334 82),Z2239,Z3121⟩,⟨⟨(R u79 Z755 79),Z4085,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z1525 u29 29),Z2456,Z3384⟩,⟨Z961,(R u34 Z1811 34),Z2696,Z3716⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3909,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1192,Z2067,Z2971⟩,⟨⟨Z554,Z4014,Z554,Z554⟩,Z1377,Z2265,Z3197⟩,⟨⟨Z795,Z4105,Z795,Z795⟩,(R u32 Z1617 32),Z2511,Z3517⟩,⟨(R u82 Z998 82),Z1862,(R (R Z2749 u101 101) u119 119),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R Z1983 u55 55),Z2793⟩,⟨⟨Z377,Z3935,Z377,Z377⟩,Z1251,Z2175,(R u127 Z3049 127)⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,Z1418,Z2345,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4136,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3615⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3860,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),Z2020,Z2901⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R Z2221 u111 111),(R Z3093 u59 59)⟩,⟨⟨(R u109 Z664 109),(R Z4057 u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1495 u95 95),Z2374,Z3323⟩,⟨⟨Z922,Z4155,Z922,Z922⟩,Z1781,Z2665,Z3658⟩⟩,⟨⟨⟨(R Z244 u101 101),Z3884,(R Z244 u101 101),(R Z244 u101 101)⟩,(R Z1176 u95 95),Z2046,Z2947⟩,⟨⟨(R Z534 u15 15),Z4000,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1343,Z2245,(R u127 Z3152 127)⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z4091,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,Z1535,Z2461,Z3399⟩,⟨Z965,(R u98 Z1826 98),Z2706,Z3722⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3914,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1200 32),(R Z2089 u45 45),Z2989⟩,⟨⟨Z558,(R Z4018 u29 29),Z558,Z558⟩,(R Z1389 u95 95),Z2269,(R Z3201 u61 61)⟩,⟨⟨(R u79 Z805 79),Z4109,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u32 Z1628 32),Z2537,Z3538⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2753,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u34 Z1917 34),Z2763⟩,⟨⟨Z336,Z3921,Z336,Z336⟩,Z1215,(R u34 Z2128 34),Z2995⟩,⟨⟨Z590,Z4025,Z590,Z590⟩,(R u32 Z1395 32),(R u109 Z2312 109),Z3223⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,Z1659,(R u34 (R u18 Z2557 18) 34),Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,(R (R (R Z2008 u101 101) u111 111) u119 119),Z2804⟩,⟨⟨Z399,Z3942,Z399,Z399⟩,Z1265,Z2185,(R u127 Z3057 127)⟩,⟨⟨Z650,Z4044,Z650,Z650⟩,Z1430,(R u109 Z2359 109),(R u63 Z3269 63)⟩,⟨⟨(R u82 Z901 82),Z4141,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1742 98),(R Z2642 u119 119),Z3620⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2028,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,(R u82 Z1322 82),Z2228,Z3111⟩,⟨⟨Z718,(R Z4062 u29 29),Z718,Z718⟩,(R u32 Z1512 32),(R u63 Z2399 63),Z3331⟩,⟨⟨Z937,Z4161,Z937,Z937⟩,Z1794,Z2679,Z3683⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3899,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2054,(R Z2961 u105 105)⟩,⟨⟨(R u79 Z544 79),Z4007,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1366 u59 59),Z2255,(R u127 Z3163 127)⟩,⟨⟨Z788,Z4096,Z788,Z788⟩,(R Z1549 u96 96),(R (R Z2482 u111 111) u128 128),Z3489⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1051,(R u98 Z1944 98),Z2778⟩,⟨⟨(R u79 Z343 79),Z3927,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1229 u96 96),(R u98 Z2157 98),Z3004⟩,⟨⟨Z603,Z4029,Z603,Z603⟩,(R u32 Z1401 32),(R (R u109 (R Z2326 u101 101) 109) u111 111),(R Z3227 u128 128)⟩,⟨⟨(R Z829 u96 96),Z4120,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2013,Z2878⟩,⟨⟨Z404,Z3948,Z404,Z404⟩,Z1280,(R Z2195 u59 59),Z3068⟩,⟨⟨(R u109 Z654 109),Z4048,(R u109 Z654 109),(R u109 Z654 109)⟩,(R Z1442 u96 96),(R u109 Z2364 109),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u82 Z907 82),Z4146,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1763,Z2647,Z3637⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1153 u55 55),Z2039,Z2922⟩,⟨⟨(R Z510 u66 66),Z3990,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),Z2233,(R Z3118 u128 128)⟩,⟨⟨Z723,Z4080,Z723,Z723⟩,(R u32 Z1516 32),Z2448,Z3341⟩,⟨⟨Z950,Z4165,Z950,Z950⟩,Z1799,Z2690,Z3703⟩⟩,⟨⟨⟨Z307,Z3905,Z307,Z307⟩,Z1189,Z2059,Z2966⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,Z1371,Z2259,Z3177⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,(R u63 (R u32 Z1562 32) 63),(R Z2487 u128 128),Z3496⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),Z2744,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1058,Z1971,Z2783⟩,⟨⟨Z349,Z3932,Z349,Z349⟩,Z1235,Z2170,Z3016⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,(R u32 Z1407 32),Z2342,(R u63 Z3246 63)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4133,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1730 98),(R (R Z2615 u55 55) u59 59),Z3602⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,(R u18 Z1089 18),Z2017,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z426 1),Z3954,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1287,(R (R Z2217 u105 105) u111 111),Z3087⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4053 u29 29),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,Z1490,Z2369,Z3319⟩,⟨⟨(R u82 Z914 82),Z4152,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1777,Z2655,Z3644⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1158,Z2043,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z3994,Z528,Z528⟩,Z1337,Z2240,(R Z3122 u128 128)⟩,⟨⟨(R u79 Z761 79),Z4086,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1532,Z2458,Z3385⟩,⟨Z962,(R u34 Z1813 34),Z2697,Z3718⟩⟩,⟨⟨⟨(R u79 Z328 79),Z3911,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1196 32),Z2074,Z2972⟩,⟨⟨(R u79 Z555 79),Z4015,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1381,Z2266,(R Z3198 u61 61)⟩,⟨⟨(R u32 Z796 32),Z4106,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u32 Z1618 32),Z2512,Z3522⟩,⟨(R u82 Z999 82),Z1868,(R (R Z2750 u101 101) u119 119),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R Z1984 u55 55),Z2794⟩,⟨⟨Z378,Z3936,Z378,Z378⟩,(R Z1256 u29 29),Z2177,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z645 79),Z4039,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1423,Z2348,(R u63 Z3265 63)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4137,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1736 98),Z2623,Z3616⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,(R u82 Z1109 82),Z2021,Z2904⟩,⟨⟨(R u65 Z443 65),Z3958,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),(R (R Z2222 u105 105) u111 111),(R Z3094 u59 59)⟩,⟨⟨Z671,(R Z4058 u29 29),Z671,Z671⟩,(R Z1496 u95 95),Z2375,Z3324⟩,⟨⟨Z924,Z4156,Z924,Z924⟩,Z1789,Z2670,Z3661⟩⟩,⟨⟨⟨Z275,Z3885,Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z2953⟩,⟨⟨(R u79 Z539 79),Z4003,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1355,Z2250,(R u127 (R u109 Z3153 109) 127)⟩,⟨⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z4092,(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,Z1536,Z2472,Z3427⟩,⟨Z966,(R u98 Z1827 98),Z2710,Z3724⟩⟩,⟨⟨⟨Z332,Z3915,Z332,Z332⟩,(R u32 Z1202 32),Z2117,Z2990⟩,⟨⟨Z562,Z4020,Z562,Z562⟩,(R Z1390 u95 95),Z2270,Z3208⟩,⟨⟨(R u79 Z807 79),Z4110,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u32 Z1629 32),Z2538,Z3539⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2755,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
