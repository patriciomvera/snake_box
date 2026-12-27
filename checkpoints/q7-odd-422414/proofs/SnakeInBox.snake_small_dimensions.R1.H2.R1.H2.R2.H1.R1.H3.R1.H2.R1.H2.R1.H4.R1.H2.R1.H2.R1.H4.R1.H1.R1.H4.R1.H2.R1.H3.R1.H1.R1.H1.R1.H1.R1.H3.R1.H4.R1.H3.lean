import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2441873 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 119311441748167) (lf 141838208024582) (lf 141838208024582)) (node (lf 120409073868939) (lf 199018853187658) (lf 120409073868939) (lf 120409073868939)) (node (lf 133602945163411) (lf 1056863) (lf 133602945163411) (lf 133602945163411)) (node (lf 14228750536) (lf 3375473) (lf 14228750536) (lf 14228750536))) (node (node (lf 2885902347) (lf 16711885015) (lf 2885902347) (lf 2885902347)) (node (lf 100066833784966) (lf 1990771) (lf 100066833784966) (lf 100066833784966)) (node (lf 11437233557518980268054) (lf 3522833) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14564270217) (lf 3187075) (lf 14564270217) (lf 14564270217))) (node (node (lf 1171591) (lf 120410617757850) (lf 1171591) (lf 1171591)) (node (lf 102266125508746) (lf 136905641320629) (lf 102266125508746) (lf 102266125508746)) (node (lf 101717040857256) (lf 3178821) (lf 101717040857256) (lf 101717040857256)) (node (lf 8707854109071898132620) (lf 119859250413626) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 118209782145171) (lf 1810641) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400999) (lf 136905574121688) (lf 1400999) (lf 1400999)) (node (lf 102816283967642) (lf 3359067) (lf 102816283967642) (lf 102816283967642)) (lf 1089988771796639890))) (node (node (node (lf 9799024774) (lf 118761685926038) (lf 9799024774) (lf 9799024774)) (node (lf 1269903) (lf 1941613) (lf 1269903) (lf 1269903)) (node (lf 1089973376486105234) (lf 8658067577) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639))) (node (node (lf 13624270987) (lf 1794139) (lf 13624270987) (lf 13624270987)) (node (lf 11879653513) (lf 1666395090623021106) (lf 11879653513) (lf 11879653513)) (node (lf 101717107859607) (lf 3309867) (lf 101717107859607) (lf 101717107859607)) (node (lf 630859) (lf 3441021) (lf 630859) (lf 630859))) (node (node (lf 3422773267) (lf 8389369947) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 139104933028021) (lf 12684992683) (lf 12684992683)) (node (lf 1531963) (lf 3408207) (lf 1531963) (lf 1531963)) (node (lf 1504253957554880526) (lf 1982578) (lf 1504253957554880526) (lf 1504253957554880526))) (node (node (lf 118209782145159) (lf 196819561496646) (lf 118209782145159) (lf 118209782145159)) (node (lf 1450033) (lf 2072701) (lf 1450033) (lf 1450033)) (node (lf 139100906021045) (lf 3490139) (lf 139100906021045) (lf 139100906021045)) (lf 7852499029))) (node (node (node (lf 13355835527) (lf 5973401685) (lf 13355835527) (lf 13355835527)) (node (lf 1417385) (lf 8389500973) (lf 1417385) (lf 1417385)) (node (lf 16443154611) (lf 3187075) (lf 16443154611) (lf 16443154611)) (node (lf 1646665) (lf 3424627) (lf 1646665) (lf 1646665))) (node (node (lf 7453250302387237781643) (lf 12765570287405265141786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 134156727763122) (lf 1400875) (lf 1400875)) (node (lf 101167352037526) (lf 3522871) (lf 101167352037526) (lf 101167352037526)) (node (lf 13691871370) (lf 3441023) (lf 13691871370) (lf 13691871370))) (node (node (lf 14161240211) (lf 139103053766861) (lf 14161240211) (lf 14161240211)) (node (lf 15906250925) (lf 1135043461982617780) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455803985946) (lf 3539279) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 63228026216531)) (node (node (lf 1269787) (lf 1908841) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 14020102025498287898684) (lf 1466419) (lf 1466419)) (node (lf 138551150198956) (lf 3359079) (lf 138551150198956) (lf 138551150198956)) (lf 14832836821))) (node (node (node (lf 7305658333200028598407) (lf 8120901705) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 8657936489) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 3416479) (lf 1499191) (lf 1499191)) (node (lf 14564335817) (lf 3424633) (lf 14564335817) (lf 14564335817))) (node (node (lf 1171471) (lf 120960977617098) (lf 1171471) (lf 1171471)) (node (lf 12550774955) (lf 66528306159669) (lf 12550774955) (lf 12550774955)) (node (lf 8120639541) (lf 3522875) (lf 8120639541) (lf 8120639541)) (node (lf 15906480331) (lf 1490998) (lf 15906480331) (lf 15906480331))) (node (node (lf 1237015) (lf 6376087639) (lf 1237015) (lf 1237015)) (node (lf 11879637135) (lf 13872528070710125068344) (lf 11879637135) (lf 11879637135)) (node (lf 846779546229620890) (lf 3424599) (lf 846779546229620890) (lf 846779546229620890)) (lf 133605361377491)) (node (node (lf 12550627467) (lf 136904835670185) (lf 12550627467) (lf 12550627467)) (node (lf 133602945179827) (lf 139104597409980) (lf 133602945179827) (lf 133602945179827)) (node (lf 178126521466952) (lf 3506535) (lf 178126521466952) (lf 178126521466952)) (lf 12617996333166656897094)))) (node (node (node (node (lf 1138823) (lf 119311441748119) (lf 1138823) (lf 1138823)) (node (lf 981886983751221386) (lf 199018853187626) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 133603213598867) (lf 1056831) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630279) (lf 3408241) (lf 1630279) (lf 1630279))) (node (node (lf 10403029131) (lf 136903762043081) (lf 10403029131) (lf 10403029131)) (node (lf 12416524455) (lf 1666395641519816786) (lf 12416524455) (lf 12416524455)) (node (lf 11437260579116744491030) (lf 3522841) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15638012041) (lf 3375485) (lf 15638012041) (lf 15638012041))) (node (node (lf 3288457225) (lf 1810525) (lf 3288457225) (lf 3288457225)) (node (lf 1417261) (lf 139104664576213) (lf 1417261) (lf 1417261)) (node (lf 136351858475188) (lf 3293509) (lf 136351858475188) (lf 136351858475188)) (node (lf 183624750678086) (lf 133053390143546) (lf 183624750678086) (lf 183624750678086))) (node (node (lf 12282159239) (lf 1777873) (lf 12282159239) (lf 12282159239)) (node (lf 1400975) (lf 136905574121656) (lf 1400975) (lf 1400975)) (node (lf 1548349) (lf 3391835) (lf 1548349) (lf 1548349)) (lf 1089990970819895442))) (node (node (node (lf 1543626759) (lf 118761685827734) (lf 1543626759) (lf 1543626759)) (node (lf 1237135) (lf 1024109) (lf 1237135) (lf 1237135)) (node (lf 93091568025198314593337364) (lf 1056893) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118210990497927) (lf 3506545) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 11476885643) (lf 12765570287955625001034) (lf 11476885643) (lf 11476885643)) (node (lf 15637815465) (lf 134706483585203) (lf 15637815465) (lf 15637815465)) (node (lf 100617327796375) (lf 3424565) (lf 100617327796375) (lf 100617327796375)) (node (lf 745547) (lf 3359103) (lf 745547) (lf 745547))) (node (node (lf 12013723795) (lf 14832853205) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 1135043461982863540) (lf 15906218155) (lf 15906218155)) (node (lf 32439015923739) (lf 3440975) (lf 32439015923739) (lf 32439015923739)) (node (lf 14027423944) (lf 2031736) (lf 14027423944) (lf 14027423944))) (node (node (lf 963870385950048390) (lf 196819561496614) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 401453) (lf 14020102025498824900700) (lf 401453) (lf 401453)) (node (lf 139100906021037) (lf 3539291) (lf 139100906021037) (lf 139100906021037)) (lf 14564368595))) (node (node (node (lf 11208417415) (lf 5973401673) (lf 11208417415) (lf 11208417415)) (node (lf 1482921) (lf 139104127393965) (lf 1482921) (lf 1482921)) (node (lf 12685090997) (lf 3293443) (lf 12685090997) (lf 12685090997)) (node (lf 14027399367) (lf 3506547) (lf 14027399367) (lf 14027399367))) (node (node (lf 11543879818) (lf 121510733439179) (lf 11543879818) (lf 11543879818)) (node (lf 3959791659) (lf 16309174450) (lf 3959791659) (lf 3959791659)) (node (lf 100617260679318) (lf 3359035) (lf 100617260679318) (lf 100617260679318)) (node (lf 14631395466) (lf 3473791) (lf 14631395466) (lf 14631395466))) (node (node (lf 14161436819) (lf 16980353237) (lf 14161436819) (lf 14161436819)) (node (lf 15906349229) (lf 2039929) (lf 15906349229) (lf 15906349229)) (node (lf 11584825526706189451290) (lf 3342675) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 63227757748243)) (node (node (lf 6107389979) (lf 991337) (lf 6107389979) (lf 6107389979)) (node (lf 32439150206995) (lf 139104664527069) (lf 32439150206995) (lf 32439150206995)) (node (lf 138551150149804) (lf 3408231) (lf 138551150149804) (lf 138551150149804)) (lf 16443449557))) (node (node (node (lf 11275411590) (lf 14564384981) (lf 11275411590) (lf 11275411590)) (node (lf 3691323431) (lf 202318730330216) (lf 3691323431) (lf 3691323431)) (node (lf 34638307680295) (lf 3482023) (lf 34638307680295) (lf 34638307680295)) (node (lf 15638077641) (lf 3449251) (lf 15638077641) (lf 15638077641))) (node (node (lf 122891) (lf 990912328639266970) (lf 122891) (lf 122891)) (node (lf 11611234443) (lf 68727329415253) (lf 11611234443) (lf 11611234443)) (node (lf 8120639529) (lf 3162431) (lf 8120639529) (lf 8120639529)) (node (lf 15906513101) (lf 117659958689846) (lf 15906513101) (lf 15906513101))) (node (node (lf 5838921751) (lf 778331) (lf 5838921751) (lf 5838921751)) (node (lf 1450151) (lf 13872528070709319761976) (lf 1450151) (lf 1450151)) (node (lf 103366643826858) (lf 3473751) (lf 103366643826858) (lf 103366643826858)) (lf 120410953375891)) (node (node (lf 14698111115) (lf 15638003880) (lf 14698111115) (lf 14698111115)) (node (lf 133603213615283) (lf 139104597278908) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 3359083) (lf 1679561) (lf 1679561)) (lf 12617996333166656897046)))) (node (node (node (node (lf 1204359) (lf 118761685926086) (lf 1204359) (lf 1204359)) (node (lf 6241345549) (lf 199018852991018) (lf 6241345549) (lf 6241345549)) (node (lf 837769598330101906) (lf 778303) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 598087) (lf 3441009) (lf 598087) (lf 598087))) (node (node (lf 10403045515) (lf 16711885013) (lf 10403045515) (lf 10403045515)) (node (lf 15637749927) (lf 1666395641519816754) (lf 15637749927) (lf 15637749927)) (node (lf 101717107957927) (lf 3309861) (lf 101717107957927) (lf 101717107957927)) (node (lf 8560262142083443769480) (lf 3391869) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 149534520999944) (lf 6241869909) (lf 149534520999944) (lf 149534520999944)) (node (lf 7315234859) (lf 139104664576181) (lf 7315234859) (lf 7315234859)) (node (lf 136351858475176) (lf 3342661) (lf 136351858475176) (lf 136351858475176)) (node (lf 183624750678030) (lf 1753174) (lf 183624750678030) (lf 183624750678030))) (node (node (lf 14429642887) (lf 14765719760) (lf 14429642887) (lf 14429642887)) (node (lf 1368207) (lf 136905573990584) (lf 1368207) (lf 1368207)) (node (lf 4094124077) (lf 3440987) (lf 4094124077) (lf 4094124077)) (lf 6241820755))) (node (node (node (lf 10134560903) (lf 118211594469526) (lf 10134560903) (lf 10134560903)) (node (lf 10335993998) (lf 893005) (lf 10335993998) (lf 10335993998)) (node (lf 12416622771) (lf 1056889) (lf 12416622771) (lf 12416622771)) (node (lf 13423403142) (lf 3359091) (lf 13423403142) (lf 13423403142))) (node (node (lf 13624369291) (lf 12765570287955625000986) (lf 13624369291) (lf 13624369291)) (node (lf 12416524425) (lf 16376553682) (lf 12416524425) (lf 12416524425)) (node (lf 101167352135846) (lf 3359031) (lf 101167352135846) (lf 101167352135846)) (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411))) (node (node (lf 14161207443) (lf 14832853197) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 1117027414004367540) (lf 12685025453) (lf 12685025453)) (node (lf 11584834534455804051498) (lf 3457359) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1728595) (lf 2064508) (lf 1728595) (lf 1728595))) (node (node (lf 5972877321) (lf 196819561267238) (lf 5972877321) (lf 5972877321)) (node (lf 401449) (lf 14020102025498824900668) (lf 401449) (lf 401449)) (node (lf 103916332548268) (lf 3318163) (lf 103916332548268) (lf 103916332548268)) (lf 14832804051))) (node (node (node (lf 13355901063) (lf 8120901719) (lf 13355901063) (lf 13355901063)) (node (lf 1482925) (lf 16913375404) (lf 1482925) (lf 1482925)) (node (lf 16443187381) (lf 3326211) (lf 16443187381) (lf 16443187381)) (node (lf 14564270279) (lf 3539315) (lf 14564270279) (lf 14564270279))) (node (node (lf 13691363466) (lf 121510733439131) (lf 13691363466) (lf 13691363466)) (node (lf 3959775243) (lf 2007157) (lf 3959775243) (lf 3959775243)) (node (lf 1515577) (lf 3391803) (lf 1515577) (lf 1515577)) (node (lf 14027432139) (lf 3506559) (lf 14027432139) (lf 14027432139))) (node (node (lf 3556941843) (lf 16980353229) (lf 3556941843) (lf 3556941843)) (node (lf 8707709976289488486540) (lf 13872528070710125199448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103916399648923) (lf 3359063) (lf 103916399648923) (lf 103916399648923)) (lf 12470512453668838203410)) (node (node (lf 12550627475) (lf 860233) (lf 12550627475) (lf 12550627475)) (node (lf 63225878470707) (lf 139104664395965) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228341815) (lf 3424615) (lf 4228341815) (lf 4228341815)) (lf 16443482325))) (node (node (node (lf 13423149193) (lf 136903762043093) (lf 13423149193) (lf 13423149193)) (node (lf 12282306727) (lf 202318730330160) (lf 12282306727) (lf 12282306727)) (node (lf 11437260579666835947558) (lf 3547567) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027399305) (lf 3473785) (lf 14027399305) (lf 14027399305))) (node (node (lf 122887) (lf 120960977617050) (lf 122887) (lf 122887)) (node (lf 102815948431499) (lf 68727329415221) (lf 102815948431499) (lf 102815948431499)) (node (lf 136901614297269) (lf 3350935) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906611405) (lf 136351656640566) (lf 15906611405) (lf 15906611405))) (node (node (lf 12282159251) (lf 778327) (lf 12282159251) (lf 12282159251)) (node (lf 1450127) (lf 136905641238713) (lf 1450127) (lf 1450127)) (node (lf 103366643826842) (lf 3490135) (lf 103366643826842) (lf 103366643826842)) (lf 133605092909203)) (node (node (lf 14698373275) (lf 7315677259) (lf 14698373275) (lf 14698373275)) (node (lf 102816619585683) (lf 139104060407996) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 3391851) (lf 1745097) (lf 1745097)) (lf 12617996333166656798742)))) (node (node (node (node (lf 1204363) (lf 972895731106496662) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 199018181902378) (lf 1269911) (lf 1269911)) (node (lf 1089971177462849682) (lf 210015311609918) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 712775) (lf 3457393) (lf 712775) (lf 712775))) (node (node (lf 11476787339) (lf 16711885001) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 1666395641519685682) (lf 12416589993) (lf 12416589993)) (node (lf 101717107957911) (lf 3326245) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663051) (lf 3416479) (lf 1663051) (lf 1663051))) (node (node (lf 5570224147) (lf 6241869901) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 139104933028053) (lf 11879686315) (lf 11879686315)) (node (lf 136351858458792) (lf 3359055) (lf 136351858458792) (lf 136351858458792)) (node (lf 183624750645262) (lf 1785946) (lf 183624750645262) (lf 183624750645262))) (node (node (lf 14429905047) (lf 942179) (lf 14429905047) (lf 14429905047)) (node (lf 96768433111182) (lf 136904768684216) (lf 96768433111182) (lf 96768433111182)) (node (lf 8389107771) (lf 3473755) (lf 8389107771) (lf 8389107771)) (lf 7852433491))) (node (node (node (lf 11208351879) (lf 1777753) (lf 11208351879) (lf 11208351879)) (node (lf 160532187676712) (lf 892973) (lf 160532187676712) (lf 160532187676712)) (node (lf 12685058227) (lf 3162371) (lf 12685058227) (lf 12685058227)) (node (lf 14362927238) (lf 3391859) (lf 14362927238) (lf 14362927238))) (node (node (lf 13624500363) (lf 12765570287955624935450) (lf 13624500363) (lf 13624500363)) (node (lf 15637881001) (lf 16376553650) (lf 15637881001) (lf 15637881001)) (node (lf 101167352135830) (lf 3408183) (lf 101167352135830) (lf 101167352135830)) (node (lf 120410282221707) (lf 3408255) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 12013756563) (lf 16980353243) (lf 12013756563) (lf 12013756563)) (node (lf 11879686285) (lf 1135041812513849524) (lf 11879686285) (lf 11879686285)) (node (lf 11584834534455804051482) (lf 3490127) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 63227757764691) (lf 133055537627226) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 1261038683465875464) (lf 196819158614054) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 11879678120) (lf 14020102025498824769596) (lf 11879678120) (lf 11879678120)) (node (lf 138551150198964) (lf 3514795) (lf 138551150198964) (lf 138551150198964)) (lf 16443416787))) (node (node (node (lf 13356032135) (lf 8120901717) (lf 13356032135) (lf 13356032135)) (node (lf 12081004712) (lf 15906472108) (lf 12081004712) (lf 12081004712)) (node (lf 16443220149) (lf 3350935) (lf 16443220149) (lf 16443220149)) (node (lf 15638012103) (lf 3375481) (lf 15638012103) (lf 15638012103))) (node (node (lf 13691617421) (lf 120410684874907) (lf 13691617421) (lf 13691617421)) (node (lf 1342104577746755594) (lf 68727597867123) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 8120639543) (lf 3473723) (lf 8120639543) (lf 8120639543)) (node (lf 14832738507) (lf 3539327) (lf 14832738507) (lf 14832738507))) (node (node (lf 434197) (lf 1135028616763703500) (lf 434197) (lf 434197)) (node (lf 1450155) (lf 13872528070710125199416) (lf 1450155) (lf 1450155)) (node (lf 102816351084699) (lf 3408215) (lf 102816351084699) (lf 102816351084699)) (lf 120410953392339)) (node (node (lf 14698111123) (lf 8121032745) (lf 14698111123) (lf 14698111123)) (node (lf 102816619602099) (lf 139104597410012) (lf 102816619602099) (lf 102816619602099)) (node (lf 174826577150006) (lf 3457383) (lf 174826577150006) (lf 174826577150006)) (lf 1761367))) (node (node (node (lf 5033287691) (lf 14564384969) (lf 5033287691) (lf 5033287691)) (node (lf 12282290311) (lf 202318730297392) (lf 12282290311) (lf 12282290311)) (node (lf 11437260579666835947542) (lf 3383707) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 15638143177) (lf 3539321) (lf 15638143177) (lf 15638143177))) (node (node (lf 1171595) (lf 120960977551514) (lf 1171595) (lf 1171595)) (node (lf 12550758539) (lf 139104933028083) (lf 12550758539) (lf 12550758539)) (node (lf 136901614297257) (lf 3547567) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832738445) (lf 1523770) (lf 14832738445) (lf 14832738445))) (node (node (lf 14429642899) (lf 1810649) (lf 14429642899) (lf 14429642899)) (node (lf 11476983951) (lf 136905641107641) (lf 11476983951) (lf 11476983951)) (node (lf 103366643761306) (lf 3539287) (lf 103366643761306) (lf 103366643761306)) (lf 981902380739747986)) (node (node (lf 120409073868947) (lf 7315480619) (lf 120409073868947) (lf 120409073868947)) (node (lf 133603213631667) (lf 1139544861982818492) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745101) (lf 3457387) (lf 1745101) (lf 1745101)) (lf 12617996332616565440534)))))
set_option maxRecDepth 65536 in
private def p2441873 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc21e8c1d90409 0xe6c1cc43d3875a 0xe641cd838487ab 0xb5613982d4870b) (w 0xe6618f83ab060d 0xcca1ebc3ad0755 0xdb419243d9875a 0xf6e0bc808f0686)) (q (w 0x9bc1bbc31b06ed 0xc1c1eb839684df 0xeb41c043d785aa 0xc1a1d5c3ab07bb) (w 0x40c00443b5876a 0xf7e033808c8207 0xf860c981990415 0xa6c1f1c3dd06e1))) (q (q (w 0xc24145827304da 0xf9e086810487cb 0xfa606480cb05f1 0xfae1e3824f0799) (w 0xd321f6c31f0745 0xdbc1a7434d8712 0xd861d68360869f 0xe8a1f7c3a70669)) (q (w 0xec4183436186c2 0x95412981808763 0xfce03d800887e3 0xe6c1ac43f580ee) (w 0xd561d6835486b3 0xe921fbc3590695 0xd040bc43a5874e 0x23c18b832687f3)))) (q (q (q (w 0xc9e15f82e4862f 0x2321fdc02702c1 0x1d400443fd80fa 0x232200c07907ff) (w 0x101603c8403807e 0x53c1f7c3ef065d 0xafc15744078246 0x102e1d683468813)) (q (w 0xd5c1b1c3a706c5 0xc2618483ca881b 0xf2a207c2bf05c1 0xe6c1a54411861a) (w 0xf1c0e883c88827 0x105e139826c882b 0xb6a18dc31b070d 0x50a1c2c29b070a))) (q (q (w 0xe420a1c1450126 0xeb41c641458736 0x9040db81b0870f 0xe1c1c04391847a) (w 0xe3c1d3832e875b 0xbbc1f6838c8833 0x3d40b382a507db 0xe5c16d441b8602)) (q (w 0x19402f8008883b 0xa2c1398384883f 0x44c0ae43858602 0xe841874421821a) (w 0x10961d3838e8847 0x47a1c3c387072d 0x109e18282a50832 0xc1415284190245))))) (q (q (q (q (w 0xe3c1d383728247 0xc441878000871f 0xc461d28382861f 0xce220cc07d0479) (w 0xf641d1431d863a 0xf6613982da8673 0xbda1a3c3dd068d 0x7cc16643dd856a)) (q (w 0xa8c14483dc8853 0x10ae1c4837e87bb 0x45c17b442d866e 0x3d40a7442f85fa) (w 0xdf61d3837c8863 0xe9e0a8842d0505 0xbf2216c1ef03c1 0xad416c443383ea))) (q (q (w 0x10de14582f0886b 0x8e411f805107e5 0x10e612e83c487e7 0xf2a21dc28b0799) (w 0xbf41e6443d826e 0xa140b181670512 0x6540c6443f82a2 0x110e10682090883)) (q (w 0xa4004844583b6 0xf1c03383f5011a 0x232223c43904b6 0x83412d83c7046e) (w 0x3e0078013002e 0x90211bc439088e 0xa2c14e444783b2 0x112e12f82088893)))) (q (q (q (w 0xfc004444d8476 0x23422681db089f 0x96c1e3806707ea 0x8de04f82370872) (w 0x602226c39b06e9 0x5c1064451849a 0x7c40c044538026 0x114c1fa824083e3)) (q (w 0x115621c825b078e 0x75c22bc25b078d 0xda22cc4550872 0x38401880a10122) (w 0x2412683f5007e 0xf1c0ed823707e6 0x38621c845504b6 0xadc0b182fb0799))) (q (q (w 0xcd416c814f056a 0xcbc18f8319072e 0xefc07a811d065a 0x93411f807100fa) (w 0x87c1e58181026e 0xc14180820f0442 0x116411b83b90132 0x96c1e381d90792)) (q (w 0x5c105843908aa 0x38621c80e10026 0xf2a08ec44b0479 0xc6615a82b705c2) (w 0xf2c13283e507d5 0x65c051825b05ce 0x63405081950326 0x5c0c182370132)))))) (q (q (q (q (q (w 0x76c02f820c865b 0x2422b832d0872 0xcd60708029065f 0x3d41e682b70245) (w 0xb341df816d05fe 0x41c17381610796 0x24404980a3052e 0x9940cd80a104ce)) (q (w 0x81411981d90792 0xf1c10f808d00b2 0xcb41dc809904b6 0x5f40bd802d000e) (w 0xcd4070832f005e 0x3ba091c439046e 0x86c10240ef812a 0xf1c0d7818103ae))) (q (q (w 0x48c196843904b6 0x38400780e1065e 0xdec21f400f8872 0x6c2070c3050666) (w 0x6c2091c02d0372 0xe5c16a4237805a 0xc7c15a820f0796 0x38417b82650442)) (q (w 0x6dc0da825d078a 0x69c1808123046e 0x602070c3bf00e2 0x5b2091c21b043e) (w 0xbf408b80e7019a 0x8dc0db81b905ee 0x38600780e10162 0x4d409b81310771)))) (q (q (q (w 0x83c1e583850437 0x9741e282650442 0xf340da81b7001e 0x6ca070c23701c2) (w 0x234070802d00fa 0xbfe113818081c3 0x22196c091028d 0x8340ed832f8082)) (q (w 0x96c1e380e10052 0x8f2199c25d078a 0x82409181b7836e 0x441fa800903b6) (w 0xf1c07080290666 0x38612e83c504b6 0xa9a199c1230415 0x3d415b82d9070e))) (q (q (w 0x4c417d83b9079a 0x24c056816d0852 0x86c1df801d0122 0x8fc1f9807d0032) (w 0xf24070800f0602 0x5ec0e683cb041e 0x38402083f28437 0x82c11081d90436)) (q (w 0x115c21c820d0666 0xf1c12683328437 0x86e21c821b04b6 0xb841738115059d) (w 0x14c01380088667 0x2340ae815f0022 0x59c1df807d0482 0x76421c402782c6))))) (q (q (q (q (w 0x6541048438866b 0xfec00443858436 0xf1407a81db077e 0xa9c07881330772) (w 0x9741d1831f071a 0xf24008831905de 0x73411a8335011a 0x6540cb8027070a)) (q (w 0xfac125824d0302 0x38400783010486 0x10e2013c3c70436 0x9c13282390402) (w 0x9e1e3821b01c2 0x114219ac0e10471 0x96c01343858496 0xe1e18283a6804f))) (q (q (w 0x9a415182710631 0xe0418f8371071a 0x2c407380e9053a 0xc040b3828b070e) (w 0x39a1b8c267001e 0x45c0b680cd0192 0xdc41e682f705fa 0x6040dd83bf001e)) (q (w 0x76410081d70792 0x1f40088335039a 0x64c0c1807107ea 0x96c1e3821b004e) (w 0x113a19ac25d078a 0x8ec04681db0022 0x9741e383c5066a 0x98410d80e104b6)))) (q (q (q (w 0x3c40b04027804e 0x16420d8427077e 0xfb415340e1804e 0x86e18080f502ce) (w 0x47a11dc0bf02c1 0x3d40b3814d07de 0x57401883bf0162 0x254089810d006e)) (q (w 0xb9413c81350282 0xad415b83190796 0xee40138059060a 0x4dc17283ca829b) (w 0x41c2138111021a 0xbbc0b1815d01e2 0xefc1c6831f0746 0x99c0a6821b0546))) (q (q (w 0xee401380590602 0x8cc0ec803f0792 0x8a41f58243039a 0x934091824b0302) (w 0x107c03d806700be 0x99c070414d804e 0xf2c09b8241005e 0x90c1e483190666)) (q (w 0x93c125822907d6 0x2440a040e180f6 0xb440af82e702e6 0xacc1568111020a) (w 0x65c0708447005e 0xee403d814d040a 0x48c033841f00be 0x92c127824d0302))))))) (q (q (q (q (q (q (w 0xb420f40e1804e 0x9c0ec8239047a 0x107c013413781c2 0x86e070823c829b) (w 0x53410d802d0471 0xeb414e402d81c2 0xc0418c828b0546 0xb240538140829b)) (q (w 0xa241e582f705ce 0xc0414f829d04e6 0xf74140421b81d2 0xe0418f837b071a) (w 0x3a40a683cd0436 0x66c133800f01ce 0xa40c0806704ca 0x8fc0d381af005e))) (q (q (w 0x4dc1e480e100f6 0x75c0138203039a 0x3e013841f005a 0x9e13882b505c1) (w 0x502007c00f08ad 0x2bc13d402d821a 0x10e2070c2e105ca 0x108c1a0400f801e)) (q (w 0xb4209bc1790002 0x4ca0a6c2f5022e 0x3fc0b041d781fe 0x111c026806a8437) (w 0x7d415642338482 0xb8405782e48497 0x6de0db8240815f 0xeba13cc0ff0565)))) (q (q (q (w 0xade183822b06c6 0x8e2180c2210411 0xaa211bc23d046e 0xa020a5c2870296) (w 0x89417f43198516 0xdfc1c4836685ff 0x44408b815a863f 0xd0607f82ae866b)) (q (w 0x5e21b8c3af060d 0xf8c1344345868a 0xd761b7835c86f7 0xeda1bfc1cb04c9) (w 0xcfc1984387863a 0xc1c08f83b70663 0x81400a8208823f 0xe240c682048713))) (q (q (w 0xe9e11080e0871b 0x9921d6c22104c9 0xc1a1d7c1bd0376 0x9cc13443ab8756) (w 0xf8e026812e87bb 0xb821f2c2710535 0xafc17b43ed83de 0x296052827a87df)) (q (w 0x5e21f9c2b505d5 0x44416841798686 0xe32168c2ad0566 0xdbc1b443438442) (w 0xdbe040824086d3 0x72a1c3c387060d 0x94c17b43fb82fe 0xe1e1c3814e8837))))) (q (q (q (q (w 0x70a1bac41306e9 0x7d40a64413830e 0xb5618682d4829b 0x2203c175080d) (w 0xc5400043138626 0x23e192808e8003 0x5da085c32b0215 0xedc18341778676)) (q (w 0xc1e1d98306862b 0xc82085c39b0215 0xcfc1914321867e 0x5de1d081768647) (w 0x5e2189c36d0625 0xcf4000417986da 0xc960d584128003 0xbb2195c3630691))) (q (q (w 0x14c15743398672 0xdc219dc2ad03be 0x6ac15b433d86c6 0xcfe0648172856f) (w 0xb6a1b6c3ab0539 0xfdc0e4439b87aa 0x92e0f6824a8743 0xece15781ef0565)) (q (w 0xa5a1dbc40d0461 0x108e17d841381a6 0xd84117441b8836 0x92403982f1084f) (w 0xeac14d443982ce 0x10fe02681de8757 0xc4614e831105d9 0x8e21b6c28b06d9)))) (q (q (q (w 0x9341d681d9036a 0xa8c0a2834a849b 0xf40c481c6888f 0xcae195822a807b) (w 0xa6c11583690715 0x8ac1b483788717 0xde60d5818704d2 0xd1e14d83470385)) (q (w 0xbda225c07d047d 0xe9417544238846 0x115614582ea88a3 0x82c102804d03c5) (w 0xb1616282ae88af 0x70c00f800b0001 0x11c0ea8353038e 0x82a000c1f903fa))) (q (q (w 0x43c083400b8306 0x82a00fc16102be 0x1440f040478316 0x61c0fc41d5847e) (w 0x5f40c9845686a7 0x5ec0be825688b3 0x11760d8823e88b7 0x8dc0f0800700a2)) (q (w 0x118607f812c88bf 0x4cc098810d0211 0x88c10e818088c7 0x88e0fa8332843b) (w 0x41a0eac1d50471 0x11960ad815f009e 0xb92233c0fd0265 0x45c1674469827a)))))) (q (q (q (q (q (w 0xd4e0e8835288d7 0xbea234c2c108d1 0x6e411c446d81a6 0x9441f7446f837a) (w 0x764237821c84a3 0x11ce07f815c88e3 0x87610e847104a1 0x382128c07d02bd)) (q (w 0x9aa238c17d058e 0xfca04dc2770136 0x774104426b8516 0x2d605a828684ef) (w 0xe4a1f9c1eb03c5 0x6ec209439386ba 0xa5a0ddc2fb05ee 0x7440fd441382fe))) (q (q (w 0x6ac195832488eb 0x11de0f982ce8657 0x22188c3030621 0x43c0b044798056) (w 0x7ac156447b82be 0x14411c41f383e6 0x7ac21f447d847e 0x61c1d08352887f)) (q (w 0x7441db83528743 0x8c420681f8876f 0xe6e139839a881b 0x102c12e83250001) (w 0xb04157447f86aa 0x13c0ad448181f6 0x2b400e448382be 0x88e11182e0815b)))) (q (q (q (w 0x334242c10f02e5 0x12260958160890f 0x221f9c3f30415 0x444082448b8096) (w 0x39a246c2b3055a 0x123e04c829f01d2 0xaca248c1d90565 0x124e0ec82ad0222)) (q (w 0x76424981050565 0x7e05f801e8927 0x82a24ac20f05c1 0x50224bc19f032e) (w 0x126617280af0226 0x110217ac2f508d5 0x4610682090022 0x232005c20f0015))) (q (q (w 0xab2220c077009a 0x174004446b857e 0x7b411f449b80c6 0x1aa1b7c36f03c2) (w 0x232035c003000e 0x18c245449d8936 0xbf224fc131025a 0x99c15242938526)) (q (w 0x128e15f83408943 0xa6a252c187038d 0xb417244a78616 0xca2016c2af015e) (w 0x58205bc0b70626 0x284073431380fa 0xca605f80088143 0x12a611a81ed03c5))))) (q (q (q (q (w 0xc0c0d58427086d 0x13c0994427860a 0xcbe01f832e8957 0x56a256c1870789) (w 0x9bc1b344af8226 0x12ce0f681de8963 0xbda219c4330599 0x104046446d88da)) (q (w 0x12de0718160896b 0x39a257c10d095d 0xb2a25cc0a70146 0x8840a342cb8866) (w 0x2402884428867 0x45415744bb80ce 0x95a25fc433097b 0x51a12bc3ad081e))) (q (q (w 0x125c0f18257097a 0x6340bd817d0326 0x110c05180070416 0x12ec03d8067024a) (w 0x7ac25f81e282f7 0x1ec003844302f6 0x49405180670976 0xe9c24b82e082f7)) (q (w 0xaac12bc1470866 0x118c08684b90886 0x94015817b0266 0x9603384bb000e) (w 0x4402980e50265 0xf7c033803f0012 0xddc1364025804a 0x434099417b86ce)))) (q (q (q (w 0x39a1d3c147013e 0x29c05180410182 0xe9a25dc0030122 0x12f601284bb00ce) (w 0x12fe10482df0559 0x23425f81d90105 0x12f404f804108c6 0x19c0128003000a)) (q (w 0x20e0ba83b8804b 0x6ac0e14175877e 0x5d60128174897b 0x504086811302b1) (w 0x5c1f941138972 0x19425a415988a6 0x240ed839087e7 0x130605f807d07e6))) (q (q (w 0x2402f80e30119 0x130e0ba80bf07e6 0xf340d5828b068d 0xd1e1828303078e) (w 0x8c41b3834d0385 0x7340c184c58356 0x132604f8132898f 0x82410584c7078d)) (q (w 0xffc26481430442 0x1c426080bf060a 0x5d42618157010e 0x640d080ac8287) (w 0xf7c08940ad8416 0x502089c079007e 0x50c19784b9095e 0xfb40f141a182ea)))))))) (q (q (q (q (q (q (q (w 0x51c0c5820904f6 0x1f407f80ad0866 0x132404f84af0972 0x19c004804107e6) (w 0x5d40a181130342 0x44e008808c815b 0x2b402f817500ea 0xfb602981608343)) (q (w 0x50c05680750342 0xafc17c40ad82ea 0x5d60de82968287 0xf1c1e481d10655) (w 0xbea0d0c305078a 0x2920bac2f902ea 0x6f617182e5033e 0xa5e0fc83f70385))) (q (q (w 0x8ba171c1450551 0xa2c1d543f78356 0x2540b843ab8616 0x9bc183416f82de) (w 0x8541de417184ce 0x18c04f801884df 0x14c08443ff8082 0x109a219c1110556)) (q (w 0xf1c1e6824902ce 0x23403d82bf00e2 0x52419780090212 0x39404644278222) (w 0x4c404f8427009e 0x59c18844af825e 0xafc07483cd0516 0x524095810901ce)))) (q (q (q (w 0x17400480bb056a 0x66c05244c380c6 0x61c13640a584ca 0x90c17783a307a6) (w 0xf340b380a5814a 0x9c415a8303057e 0x93c0d0426d8132 0xbbe17281f5059e)) (q (w 0xbba1e9c19b04f5 0x9b41e982650486 0x22c04b84c3025a 0xf1417282e7095e) (w 0x59c04c80a484db 0xb2408883cd025a 0xad41e2830304da 0x296173827105ca))) (q (q (w 0x61c0178241068d 0x10cc08480e7057e 0x127c02e808b010e 0x2740558131025a) (w 0xb9c13880a50126 0x2961e2814905ca 0xf2414f826706f5 0x39c15780e9030e)) (q (w 0x18c09380090176 0x4fc09e809700ba 0xab2055c2dd04e2 0xffc004807b03be) (w 0x9ec0be81970346 0x4cc046804f08c6 0xb7409f83c50156 0x9a41c782a88157))))) (q (q (q (q (w 0xe441e3826703a2 0x40402983c9030e 0x22c044813301e2 0x524055803f065e) (w 0x9c405283c50606 0x2ee0be83fa8157 0x68e111833304ca 0xc140e884470649)) (q (w 0x6d422f422384ce 0x992136c26103aa 0x88c1e3826d07d6 0xf240d182e9058e) (w 0x68e1e282e1056a 0xc5c07980550215 0x6a41fc8345061e 0x71c0e1803d0076))) (q (q (w 0x3b41d183a90816 0x61c145831105da 0xf340b383050606 0xb8415a81a3057e) (w 0x30c09a83c50156 0x29409f813d012e 0x1560e682b28077 0xf1418281a10656)) (q (w 0x10241e440ab878e 0x8c41e681d10187 0xd2405583630492 0xfd41e381ab064a) (w 0x27c072808d00e2 0x29401d8129024a 0x85410882130796 0x20c182820f078a)))) (q (q (q (w 0x1c426283c68077 0xcbc00483df00f6 0x60c0e68053013e 0x82c104812f0262) (w 0x83c01d8067004a 0x9604183050292 0xee10281970719 0x74423a83930551)) (q (w 0x2ae20083de814b 0x6ac13384b10461 0x2fc24540f3860a 0x10fa085c15d02be) (w 0x7d417a41298406 0x68e02884a88343 0x10da0e3c30b0891 0x1a426441f58616))) (q (q (w 0x84612d8324840b 0xd4a111c19908b1 0xc341eb426d84b6 0xb1e12d83b684f7) (w 0xa5a174c2590819 0x9741bc429784ba 0x7e003801e85df 0xe8215bc25b056d)) (q (w 0x97419542f584ba 0xc4600784c4861f 0x10e218bc09f08c5 0x6ac17a43258356) (w 0x23401c8391078e 0xcce02781088657 0xcca1a2c18d0415 0xcce046812f0222)))))) (q (q (q (q (q (w 0xafc0d582c70791 0x1c41fa816f078e 0x5be072809f011a 0xcae027832b0791) (w 0x39c197803f0202 0x4fc21980970192 0x45c0b781310266 0x10cc04f8442822f)) (q (w 0xf14056812f0262 0x5240418025022e 0x5be0de8130822f 0xf241e381d101e5) (w 0x234157807107ea 0x264072809f024a 0x2b41e281870106 0x404029832a868f))) (q (q (w 0x39c195c32f007e 0x25c06483470266 0x2b409e813f078a 0x20c012811702de) (w 0xc740b38152822f 0xab40e681f906be 0x2c41f48109079a 0x2340738071009e)) (q (w 0x4cc0c380f10656 0x4fc1a383c5012e 0xc140b780ad027a 0xd1e0a48083004a) (w 0x59c181833902a5 0x4240a183cd0516 0x1c402780b10196 0x25c195808d01ce)))) (q (q (q (w 0x4f409f80f1078a 0x940988133015a 0xad408b81490106 0x13c2134109868e) (w 0xf2208bc083013e 0x61c16382e900aa 0x45c09780ad078a 0x1c41fa83c70356)) (q (w 0x424072809f011a 0x1560418025068e 0x4260c383050385 0x7841f5826b055d) (w 0x90411f824303da 0xb9208bc303078e 0x8fc093843304be 0x6ac1e381170482))) (q (q (w 0xe940438109034e 0x7f41ad8357069a 0x19c02e83c5030e 0x524182805500b2) (w 0xa6a02ac083004a 0xc6c1bb826904fa 0x9040e681f906b6 0x9cc01283050606)) (q (w 0x6ac1e381a7030e 0x127c25d83a6822f 0x1dc004809f00c6 0xf1c08b815380f6) (w 0x5241e580830356 0x5240a98082822f 0xe5c205810882a7 0x73415682b505aa))))) (q (q (q (q (w 0xf1c16382e90792 0xf2c012807102a6 0x422120c117030e 0x7f4135c35b069a) (w 0x61c012830500b2 0x394195813285ab 0x45c12082d5011a 0xbda08bc083004a)) (q (w 0xa2c10583cd04be 0xc4414d81830512 0x6ac11883670636 0x54c0e68433078e) (w 0x27c046844300e2 0x19c097813101ca 0x9cc08b83c5015a 0x52404183050606))) (q (q (w 0x15602a80e58796 0xdfa08bc27d07b9 0x54e0be817f03da 0x127c120c09f0011) (w 0x79c0f282ea84fb 0xd5423f83a503f2 0x71c14583810706 0xa840a18187079a)) (q (w 0x2404f806308c6 0x940a483050606 0x34406680e90106 0x9240fa41e580aa) (w 0xe9403d83c702ce 0x69c16a43118706 0x2b41e2808d0062 0x50c13683c88657)))) (q (q (q (w 0x1ec18883c7079a 0x941c083550656 0x79406880cf019a 0x4f404b80c7065e) (w 0xf1402a80a70106 0x50c21d426d815a 0x3340a480db08c6 0x20c09e809701a2)) (q (w 0x3a4136829d014e 0xcaa136c30300aa 0xcbc0f2826d010e 0x33c06380ad078a) (w 0x29c041813d012e 0x12ac04640a780aa 0x37602e80dd01b6 0x15404183cb014e))) (q (q (w 0xf3415f816e814f 0xf240fe81c700b2 0x102c0e883590702 0x61c10882970696) (w 0x3a40418025060a 0x6f2012c1ab00aa 0x4c404f84430866 0x20c0a48067025e)) (q (w 0x6f401283c4837b 0x1740464025878e 0x127c00480d907ea 0x174002827c80bb) (w 0x33c0df803680bb 0xb540d38031047e 0xf14046805501ae 0xfc041807b07be))))))) (q (q (q (q (q (q (w 0x20c1e5802500ba 0x8c2012c0a700aa 0xb4c07240318356 0x6ac1434025804a) (w 0x156056812e806f 0x56a02ec13b07b5 0x25a041c0e7024a 0x9bc1dd40a781ee)) (q (w 0x35e13982d6819f 0x4ba06cc0ff02b5 0x4e07f84610026 0x7c2072c2cb05f1) (w 0x4ee104820d032a 0x5d407284130599 0x66c0cc82e6832b 0x6f60e882ee8333))) (q (q (w 0xe22000c1870001 0x6fe23b82cf03de 0x6f20b4c16902b9 0x76408e41bd84ce) (w 0x65c0cf83d0838f 0x67c1258180833f 0x67e0ec823d036e 0xcb20f2c025070d)) (q (w 0xc2c1b641ef812a 0x9b6038808c83e3 0x77e15983b303bd 0x8be178827f045d) (w 0x446087811105f5 0xbea137c0250861 0xc3406b427f857e 0xa760298104850f)))) (q (q (q (w 0xaa2165c2710929 0x3e416242cf84ce 0xb16066817281f3 0xb4e0ae833f02c1) (w 0x5a216ac2bf0675 0xf9a0b4c097014e 0xbbe15682af00a6 0xbaa09bc1cf026d)) (q (w 0x5c22141cf86c2 0xb4200bc131041a 0xe6420e41f383e6 0xc9c09482ac85d7) (w 0x9cc1754129857e 0xbc603d81c685d7 0x53a02ac06700a9 0x940a8414f804a))) (q (q (w 0x5de012817682a3 0x12f2182c25d0949 0x94c20d431184b6 0x54e0f581528657) (w 0xcaa12dc25b07ed 0x96405242c38586 0x612e8000814b 0x1172014c02906dd)) (q (w 0xe440f081ed02fe 0x1f40ac80aa83c3 0x53a0acc0670112 0x3f4004414f863a) (w 0x27c01f80aa83db 0x2b407e813104fa 0x118a02ac06700aa 0x5a2055c13300a6))))) (q (q (q (q (w 0x5a212cc15f02d6 0x5720b4c259017a 0xc41e3425983da 0x97601f83de8063) (w 0x78c0be81eb0689 0x7ae0e882ce82fb 0x110a0b8c1710791 0x1c1b7417d82fa)) (q (w 0x9661288259005e 0xaca167c05307c5 0x4da027c04f00a2 0x5b417d413783a6) (w 0x74e15f824f08da 0xf7a17dc0630969 0x27c020846300fa 0xaca195c069000a))) (q (q (w 0x82a080c10103ba 0x10b421141dd84c6 0x1c040836e865b 0x6e00d81a48673) (w 0x75219dc1af0471 0x2219fc17f0372 0xfd422181db04ba 0x184222434580ce)) (q (w 0xcee19d823680c3 0x9fa13bc05f04ed 0xee21a3c2bf0932 0xc2c1924353887a) (w 0x3c1e383cd0516 0xcf6007833c864b 0x96a1abc0650915 0x3c012837106c6)))) (q (q (q (w 0xf1c185824300e6 0xa2c0e7825a86bf 0xd7e1af83cc839f 0x12321b0c025056d) (w 0xdb613b820900ce 0xdb40e68361078d 0x52620882430292 0x3c1a9811f0771)) (q (w 0x11e0348046823f 0x125c15781270059 0xafc170832707e2 0x5261af8149005b) (w 0xd7c1b0c21f07e1 0xc241e641498292 0xa2c139838a8613 0x90c1e683cb0356))) (q (q (w 0xb440e6800f0612 0xdc2125c3c70496 0xb461e6800f0616 0xb4418181cf0799) (w 0xb4c038822d06c6 0x38415a800f077e 0xb041a181cd0442 0xd0c11080e10556)) (q (w 0x116c0a48243078e 0x2e404b41cf8496 0x3ee0af815d01f6 0x57615983890205) (w 0xefa116c30b0799 0x1e408541498292 0xab41c4815d029a 0x15c037413b8276)))))) (q (q (q (q (q (w 0x5e4105808f00b2 0xa340218183042e 0x70c16d80ed01d6 0xf5414f829b038a) (w 0xd94191831b069a 0x734115836b06ce 0xfc409d82730322 0x954121843d0796)) (q (w 0xee400781ab0822 0x5240e783c704be 0xb6110802c8087 0x11e202bc1cf0086) (w 0xd8423980d9008e 0x4041a0814d07e2 0x11e0a48057039e 0xae239802b01b1))) (q (q (w 0xb60e7802d008d 0x7f2023c00f03f1 0x3c0ff4057801e 0x23e00781fa80df) (w 0x70a075c00f0461 0x3c0e4413b801e 0x5e600783988293 0xec20c8c00f0629)) (q (w 0x3c1b841c3801e 0x72600783b4838b 0xf20e7c00f060d 0x3c1d5403d801e) (w 0x7ee007827a83f3 0x7c20f2c00f03c9 0x3c11741f1801e 0x7fe00782ea83fb)))) (q (q (q (w 0xc20b8c00f02e1 0xd7402b400f801e 0x18c0c7801a8063 0x4540a0401b80ce) (w 0x20424480e6831f 0xe940e24081817e 0xd6c1a683108457 0xfe2117c18700de)) (q (w 0xba402d821302ee 0x5de02c808d00e2 0x11c042806d0089 0xc841b18359001e) (w 0x5241a883490696 0x91c12281770072 0x8bc0c381ab0452 0x4c0ac4045861e))) (q (q (w 0x1fc0268390808f 0x1fe0e8804480db 0x2161cb835500ad 0xf240a4c07f078d) (w 0x12c00382b300da 0x1e01283bf009a 0x42414584510691 0x6ac18182ad056a)) (q (w 0xf241248045039a 0xb62036c3c700fe 0xf2c1a98215010a 0x12b415682b5057e) (w 0xf3402c81f70606 0xf1c02281cd00da 0x1b403f83c880db 0xa2c1f2406d878e))))) (q (q (q (q (w 0x9841c283eb034a 0x4240d3823f04be 0x1bc1ad831b069a 0x341c881cd095a) (w 0x7dc1818009002a 0x8a4043800700b2 0x360fb806b00da 0x340318007089d)) (q (w 0x7dc19c8148802b 0x86c1e480070012 0xefc00680630802 0x68411b406d804a) (w 0x7dc10780af085a 0x2141358056810b 0x12b403f83c7035e 0x1c004805903ee))) (q (q (w 0xf2403681a702be 0x3403184010436 0x117a042c025077e 0x6bc127833b02a6) (w 0x85405283c702e6 0x7dc13380850796 0x57c003800900b2 0x3dc078821b0792)) (q (w 0x34031840102c2 0x1b40488025077e 0x93c196833a80db 0x121c073408582e6) (w 0x584036812b02d2 0xefc200801502be 0x340318009004a 0x2fc1df4015800e)))) (q (q (q (w 0x18c0048015004a 0x232003c007001a 0x941df807d096e 0x14c1c8400d800e) (w 0x23401f832f001a 0x941df807d000e 0x5603f800d878e 0xe941e6824908a9)) (q (w 0xab41a482b5057e 0xc0c02281cd0422 0x11600a83c9001a 0xd6c036c34d0421) (w 0x854006818700ae 0x361e583b900b6 0x51c210809f0801 0x3fc0eb812f0146))) (q (q (w 0x1c0068025077e 0x1e00a83c9008a 0x772006c0470261 0x941df840100ca) (w 0xd92022c007078a 0x83c0e6800f0736 0xf2c1a9820b041a 0x1f40388303075a)) (q (w 0x1c1e2840100ca 0x1160228025077e 0xb412f81a3040d 0x19403a800c808f) (w 0x1f40238044801b 0x2b4200800d00ca 0x941df8007078a 0xd9408d82e2808b))))))))) (q (q (q (q (q (q (q (w 0xf1c038800f01e6 0x99c01283bf00fa 0xf741ba8310808f 0x11c0e683430796) (w 0x60c1dc83c904ce 0x100400680450316 0xf1c00383c5015a 0x11e01283bf00fa)) (q (w 0x83c1e583530869 0x7340ae8343055a 0xd2c1b183d5001e 0x1c418183110692) (w 0x60c03e83c700f2 0x114056800d0316 0xf1401283bf0802 0xf12006c047000e))) (q (q (w 0x941df800700aa 0x48c173814c808b 0x7640d7823d055a 0x100c00f8233033e) (w 0x11e26082510006 0x23408e8053065d 0x584056804706ae 0xf1400680450982)) (q (w 0x11e01283bf000e 0x156003841f0789 0x941df800d096d 0x15203fc00d011a) (w 0xefc006807f0476 0x340894055804a 0x28203fc007078a 0x27e24284870122)))) (q (q (q (w 0xcc418d848f0241 0x9cc16b839f073a 0x27c15f83cb06a6 0x42c00f82ad056a) (w 0x1940458357017e 0x34181807f00b2 0x941df8007078a 0x15407880450772)) (q (w 0x10c0dd826480ff 0x7c04f82ab064e 0xd5c10180bf0216 0x14c197808d00ca) (w 0x114023805500fe 0x1c1e280ad001a 0xc9a003c025077e 0x2da006c129043a))) (q (q (w 0x8406280490312 0xa0415482690296 0x109422680eb006e 0xd241a5836306fa) (w 0x1042010c1ab04ce 0xa641404037844e 0xda412d404384d2 0x11e02d83b8808b)) (q (w 0x1044112822105a9 0xf12024c229045a 0xd3420882210422 0x744107808f06b6) (w 0x8841e280490792 0xe413640558822 0x15402c82f5058e 0xf1410780490792))))) (q (q (q (q (w 0x1260d584110442 0xd3400c81830275 0x7420383370132 0xee404880f504de) (w 0xefc0b68009008e 0x22420c80770666 0x69c1e483c5010e 0xb7c21781d5035e)) (q (w 0x6dc038816305ee 0x954110833f05fa 0xdc20882250302 0x15602483c7045a) (w 0x1540e684ad052d 0xf1410781d5034e 0x8940c082550442 0x1241e380370822))) (q (q (w 0x4442044055845a 0x6e411f807d03a6 0x8940c0825507de 0x15411680370822) (w 0x6c201bc049078e 0x93c13281b500f6 0x12e2024c22d006e 0x19c0d88141005e)) (q (w 0xb84105832f0592 0x8b401b81db0332 0x117c0c9819b036a 0x72c0cd840f0176) (w 0x104401b8265036a 0x8b41278049047a 0xd1c23481d2805f 0xdc116824f0822)))) (q (q (q (w 0x58c0a783948093 0x99c07a82fd0546 0x3841dc83af056a 0x7541f0832b0302) (w 0xefc00480490792 0x734038807b010e 0x8e411f847d0896 0x93c13280bb005e)) (q (w 0xbe2088037045a 0x1260c6800503c5 0x2ec11184570686 0xdc1168265068e) (w 0x10a02ac411005e 0xdf422681ab04ce 0x60c18883490696 0x94c01683c908ae))) (q (q (w 0xbc1e38037045a 0xebc1f780488087 0x82c1f082090302 0x99402a80670176) (w 0x104401b822d0086 0x99c2234043805e 0x82024c1d10422 0xdc1088049004e)) (q (w 0xf141e481d10822 0x8601783c70086 0xdc017847105a9 0x10c010822d0822) (w 0x9e01d82e08043 0x118a017c07902d1 0x70a01bc00500c6 0x1ba021c2a5028a)))))) (q (q (q (q (q (w 0x8ac176404986ba 0x1be0b5829280ab 0x1de170818f05cd 0x156145830b00a9) (w 0x5d2029c053020d 0x72203dc0950592 0x1054007407f869e 0xef418683d8810f)) (q (w 0x61c01881c88117 0x10e13380428063 0x7b2037c25500dd 0x12841e740a180c6) (w 0x8400a8030814b 0x74405240158792 0x1c0e24031854e 0x8415a8031084a))) (q (q (w 0x52018c0ff01e2 0x49c01882e5041e 0x3fc1e480ff00b2 0x21200ac067078a) (w 0xce40d78081019a 0x1e400a82590052 0x3dc07e80ff00ce 0x35200ac0a10006)) (q (w 0x108404b4029817a 0x16c02b40318146 0x20617f82e680b7 0xc2042c0150261) (w 0x9e2018c21b0192 0xc423940a1809a 0xc607f812f0266 0xf1a050c0a1009e)))) (q (q (q (w 0x28e1e283c903d6 0x10e01080430791 0xbea042c0850259 0x4fc04240ad80fa) (w 0x2f60bf82c2816f 0x5c2030c00500c1 0x1c02140c5800e 0x326010811e8087)) (q (w 0x312070c30d03fd 0x1c06440c58042 0x1fe03f83048193 0x34e13f80d307dd) (w 0x85c10c813900b9 0x22e067808a80bb 0x5e41cb80d70795 0x34417e40cf8042))) (q (q (w 0x9c40de40d7819a 0xa7a079c0d70486 0x3a401081790702 0x109405240e984e2) (w 0x9a415a80f106e6 0xf040c382f902b6 0x3cc13380e9004a 0x35c138824f018e)) (q (w 0x29606680d10286 0x21412d809902f5 0x57c23282dd00e2 0x941e1818705f2) (w 0x73a012c14304e2 0x1b603680e98042 0x50c06b824f079e 0xf3c01280cd01a2))))) (q (q (q (q (w 0x50c0638095014a 0x90c12780cd01a2 0x115c1e2402581ae 0x94c1f88197004a) (w 0x93c06680d10286 0x50c1e4402581ae 0x712052c0cd01a2 0x93c1e340c78042)) (q (w 0x1c15b40f381ae 0x90c07981d10042 0x2961e280a501ae 0x1dc00d80dd02f9) (w 0x115c1f881930316 0x2440a18025014a 0x93c12980cd01a2 0x99c1ee401b81ae))) (q (q (w 0x129a03bc187004b 0xcf404340a58516 0x10ac14040878042 0x841e381ab039e) (w 0x240928018819b 0x72c0cc8193033a 0xbc17f82650112 0x57c241806f0122)) (q (w 0xbf4065815b002a 0x2ec166408982d6 0x11b4044842904ca 0x6c0144089812a) (w 0x5ac037802305fe 0x36c16f80848047 0x8c01a80d50036 0x39417c80b902be)))) (q (q (q (w 0x6e0b5806f012a 0x540b7832f0105 0x9f2011c48302b6 0xbc241802303de) (w 0x6c17980d10196 0x6e044816b0122 0x240a181ef0025 0x36401580a10196)) (q (w 0xb92009c16b0036 0x128c0b6401b85de 0x8e07c80d304fe 0xc2014c005062d) (w 0x9e40ef8051009a 0x24c077402b81fe 0xc60f98388805f 0x2da01ac21500b5))) (q (q (w 0xcd40538195013a 0xf22026c17502b6 0xacc1e440518922 0x20e19283be80b7) (w 0xf22044c0210391 0xabc1e4409183b2 0x25615683c88127 0xf22050c2b10791)) (q (w 0xa840f140a78206 0x2ee15f83c8816f 0xa6a065c2ab0791 0x3fc1e440d18042) (w 0x3560eb83c881a7 0xf2205ec0bd0791 0x840bc40d7849a 0x36e010819081b3))))))) (q (q (q (q (q (q (w 0xf2206ec0210385 0x12041e440e58926 0x7e150801e81df 0x6fa079c4bf0791) (w 0x840f240f78542 0x3f60e383c881f3 0xf2207fc02103f9 0xbc41e4410384fe)) (q (w 0x31615080c4820f 0x2aa080c1010791 0xa840be40ab8542 0x13e02783c88213) (w 0xf22016c02d0791 0xd1c1e440fb81f6 0x44e13b83c88217 0xf2201bc2a1006d))) (q (q (w 0xa840f0411b8436 0x47e1508464823b 0xf22090c2d50791 0x341e4412588d6) (w 0x28e15080a2801b 0x1fa021c2a10085 0xa8404340218042 0xa6150802880ff)) (q (w 0xf22029c2a100a5 0xc41e4401b8036 0x8e01183c88063 0x132015c02b0791) (w 0xda4007404d8542 0x7340038089010f 0xfcc03e807108a6 0x3ac18f82848253)))) (q (q (q (w 0xa2405883c70356 0xcc05481c101ce 0x48c00c806f003a 0x1c4131821f0402) (w 0xb40e680030366 0xad400380ce8033 0xd4c0e583af05ee 0x82c08582650316)) (q (w 0x54c05b802d0032 0x4a41f9807d000a 0xf2a00cc04100ca 0x83c1a9800701c2) (w 0x19400c83890602 0x5540ab804c8033 0x6406a82050026 0x4e094806507e6))) (q (q (w 0x55c07b84b904ad 0x4c406a8205021a 0x104032812907e6 0xb1408f40198026) (w 0x2da00ec0e7005e 0x704091402f82a6 0xbc1c4825f04c6 0x7405c8033052a)) (q (w 0x4a400181b3000a 0x1f400980410032 0x734043400387e6 0x1c01880058112) (w 0x6400283008033 0x1c400980070006 0xe1f9807d00ca 0x222002c0d90745))))) (q (q (q (q (w 0x4e0038249008a 0x2200cc0030801 0xfb4221401d8006 0x7402f808d01c6) (w 0x27a00ec0190006 0x2fc0af8161007e 0xc00c801d04ba 0x12e400680c88007)) (q (w 0x11ec00f8059012e 0x101401f816101e2 0x57c001816b04ba 0xe00c801d017e) (w 0x9240b380ff02a1 0x3d4021400d80e6 0x1cc1e340198772 0x6e107801a803b))) (q (q (w 0x144027804b01f9 0x1e400f402f81ca 0xce0b383cc8063 0xa2002c00503e9) (w 0x124044402980d2 0xce01983be807f 0xb2021c1110209 0x1fc1e24045816e)) (q (w 0x12e05e81208093 0x36a026c0070111 0x1c06c404f800e 0x19600380dc80bf) (w 0x3a2034c007018d 0x1c0fc406f800e 0x1fe00381fa80e7 0x382043c00703e1)))) (q (q (q (w 0x1c02a4089800e 0x1b6003806c80ab 0x332010c0070041 0x1c01f409f800e) (w 0x160038004807f 0x12ca003c0070091 0x2c20b4045808a 0x6b405a400b8112)) (q (w 0x45408680a08093 0x26409a800a8143 0x110c08480ab059e 0xa44141400b8052) (w 0x6e421140a98166 0x108c23782f68163 0xa9415482b5039a 0x30c14e81248167))) (q (q (w 0x2de13a83da816b 0x51412782670165 0x2ce1df80f500ca 0x6a403980ed016d) (w 0xc6415e82bb010e 0xf3413380190152 0xefc059806906fa 0x88401340698232)) (q (w 0xae40c283da804f 0x9c1e583dd0136 0xa3c14681cd03ce 0x27c05182a9056a) (w 0x113408c82670032 0x1a4032814501ea 0x43c03d4019877e 0x6408c80c3016a)))))) (q (q (q (q (q (w 0x24c0168042804f 0x8541e2802f0226 0xa1c04482b5041e 0x6408c83cb06a6) (w 0x9e013805f072e 0xf14017800d078d 0x641a98089042a 0xe8c1e583cd077e)) (q (w 0xda4027831d00be 0x360138119009a 0x11c02b82b50035 0xcc1e284ad00aa) (w 0x46419283cd005e 0x3400c8027077e 0x422006c04d06ba 0x660148067068a))) (q (q (w 0x7bc0a380c10971 0x24407980168037 0xa600683b8804f 0x1da00cc0610031) (w 0xf141e5806f06ee 0xbe0148019005b 0xa4033800b0795 0xb4017806f06ee)) (q (w 0x3400c83b88017 0x4dc02c803e8033 0x4ec01c81a9011a 0x9d41fa8021007a) (w 0x2640248269006e 0xf1425680c504ce 0x1bc2158377069a 0x6600c83bf0052)))) (q (q (q (w 0x2ac0c180990189 0x88403383010416 0xb603683c68043 0x2c0148021078a) (w 0x49c040400b8032 0x24406b80510076 0x8a00cc221004e 0x28400d4021849e)) (q (w 0x19c00b8011020e 0x3600683b90122 0xddc06881170275 0x9cc037831b069a) (w 0x2c00683cb095a 0x2941658000801b 0x15400282b503d2 0x641e28229079a))) (q (q (w 0xd3418d80210066 0xa4026835d00de 0x172000c00b001a 0x3e403f828702ca) (w 0x16c04a80f1056a 0x3c12d81cd048e 0xefc1e583c7003a 0x1341b4805f072e)) (q (w 0x112002c00b0002 0x2f4011804b0202 0x40058083024a 0xe42000c0050052) (w 0x11ec0b0801f00a6 0x29c00040058002 0x3603e80008017 0x2007c0790001))))) (q (q (q (q (w 0x1d4000401182aa 0x660b08000802f 0x200dc0d30001 0x2fc000401d8172) (w 0x860778000803f 0x2011c4670001 0x3ec0004027880a 0xbe16980008053)) (q (w 0x2019c11b0001 0x2140004037815a 0x5600a80008073 0x2015c02b0001) (w 0xca4000403b8626 0xe0018000807b 0x2018c0310001 0xff4000403f83da))) (q (q (w 0x10e058823e8003 0x4600882350205 0x11609f809d0071 0x37c04b813d0071) (w 0x110200ec045003a 0xe44002811d01c6 0x160018031001a 0x7c00e849b0001)) (q (w 0x54013803e8063 0xdc018803b002b 0x7c00e849c8063 0x93c02182f6803b) (w 0x962568024806f 0xdc06180110249 0x12b401a40118176 0xe5c1a9808b0796)))) (q (q (q (w 0xf14026805f06ba 0x126401440358006 0x164047820f015e 0x73406580410002) (w 0xc1e283910016 0xc03580268003 0x44000802e8017 0x2c01a80050042)) (q (w 0xf14016804d06ba 0x1c400340018006 0xc000800d000b 0xf1c00983cc8017) (w 0x3401a800b0096 0x6001800100e2 0x8a005c0250795 0x126c01e808d01be))) (q (q (w 0x4600082fb003e 0xddc008800b0065 0x2e001800100de 0x1a008c0630265) (w 0x1e00680710006 0x1c00d80110011 0x2c00780170482 0x5400040078002)) (w 0xbec00e8019000e 0xac0028001000e 0x400180070062 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441873 : (runProg 5 (evenMask 217) (s2441873,get4 s2441873 0) p2441873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  intro h23 h32 h59 h61 h79 h80 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u120 := (R u127 (R u119 (R u87 Z2841 87) 119) 127)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u40 := (R u56 (R u39 (R u8 Z2021 8) 39) 56)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2441873 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2198,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z664,(R (R (R u53 Z2721 53) u55 55) u61 61),Z664,Z664⟩,⟨Z1277,(R u63 Z3235 63),Z1277,Z1277⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3826,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u1 Z211 1),(R u112 Z2255 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z967 u81 81) u115 115),Z2912,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R Z1365 u59 59),Z3399,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R u98 Z1840 98),Z3866,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z2328 u111 111) u125 125),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2995,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3632,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨Z1955,Z4055,Z1955,Z1955⟩⟩,⟨⟨Z554,(R u112 (R u80 Z2476 80) 112),Z554,Z554⟩,⟨(R u119 (R u87 Z1168 87) 119),(R (R Z3118 u123 123) u128 128),(R u119 (R u87 Z1168 87) 119),(R u119 (R u87 Z1168 87) 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3733,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R Z2114 u97 97)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z2219 u111 111) u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2753,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1286 u81 81),(R u63 Z3265 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u51 (R u39 Z1765 39) 51),Z3830,(R u51 (R u39 Z1765 39) 51),(R u51 (R u39 Z1765 39) 51)⟩⟩,⟨⟨(R u65 Z233 65),Z2276,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1008 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1375,Z3524,Z1375,Z1375⟩,⟨(R u53 (R u39 Z1855 39) 53),Z3876,(R u53 (R u39 Z1855 39) 53),(R u53 (R u39 Z1855 39) 53)⟩⟩,⟨⟨(R u1 Z423 1),(R u14 Z2339 14),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z1107 82),Z3004,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1447,Z3682,Z1447,Z1447⟩,⟨(R (R u39 Z1984 39) u55 55),(R (R Z4076 u32 32) u96 96),(R (R u39 Z1984 39) u55 55),(R (R u39 Z1984 39) u55 55)⟩⟩,⟨⟨Z558,(R (R (R u51 Z2615 51) u55 55) u59 59),Z558,Z558⟩,⟨Z1182,Z3177,Z1182,Z1182⟩,⟨Z1533,Z3739,Z1533,Z1533⟩,(R u34 Z2134 34)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u12 Z2227 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z906 82),(R u53 Z2762 53),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z3318,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1799,Z3837,Z1799,Z1799⟩⟩,⟨⟨Z244,(R Z2302 u61 61),Z244,Z244⟩,⟨Z1023,(R (R Z2961 u123 123) u125 125),Z1023,Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),Z3579,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R (R Z1901 u97 97) u103 103) u117 117),Z3883,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R (R Z1901 u97 97) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z2363,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1115 82),(R Z3017 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1471 u61 61),Z3688,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2076⟩,⟨⟨Z618,Z2647,Z618,Z618⟩,⟨Z1235,(R Z3201 u61 61),Z1235,Z1235⟩,⟨(R (R Z1550 u78 78) u96 96),Z3784,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u98 Z2154 98)⟩⟩,⟨⟨⟨Z139,(R u12 Z2243 12),Z139,Z139⟩,⟨Z917,(R u56 Z2870 56),Z917,Z917⟩,⟨Z1341,Z3331,Z1341,Z1341⟩,⟨(R u98 Z1836 98),Z3860,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z300,(R (R Z2323 u111 111) u125 125),Z300,Z300⟩,⟨(R u87 Z1051 87),Z2969,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u12 Z1410 12),Z3596,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u98 Z1937 98),(R (R Z4035 u32 32) u96 96),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z512,(R u63 Z2394 63),Z512,Z512⟩,⟨(R u87 Z1161 87),(R Z3094 u59 59),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1494 u95 95),Z3719,(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2102⟩,⟨⟨(R u79 Z658 79),Z2693,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1265,(R (R Z3225 u125 125) u128 128),Z1265,Z1265⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3791,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R Z2191 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2200,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z669 u78 78),(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1280,(R u63 Z3236 63),Z1280,Z1280⟩,⟨Z1746,Z3827,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z225 65),Z2257,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z998 82),(R (R Z2933 u59 59) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1367 u59 59),Z3439,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u98 Z1841 98),Z3873,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u8 Z359 8),Z2329,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1076,Z2997,Z1076,Z1076⟩,⟨(R (R Z1443 u76 76) u96 96),Z3639,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R u39 Z1979 39) u40 40) u55 55),Z4062,(R (R (R u39 Z1979 39) u40 40) u55 55),(R (R (R u39 Z1979 39) u40 40) u55 55)⟩⟩,⟨⟨(R u79 Z555 79),(R u112 (R u80 Z2479 80) 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u119 (R u87 Z1171 87) 119),(R (R Z3119 u123 123) u128 128),(R u119 (R u87 Z1171 87) 119),(R u119 (R u87 Z1171 87) 119)⟩,⟨Z1500,Z3735,Z1500,Z1500⟩,(R Z2115 u97 97)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2221 u111 111) u123 123),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u56 (R u53 Z2755 53) 56),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1311,(R u63 (R u56 Z3266 56) 63),Z1311,Z1311⟩,⟨Z1781,Z3831,Z1781,Z1781⟩⟩,⟨⟨(R u65 Z237 65),(R Z2297 u61 61),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1009 82),Z2948,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1381,Z3566,Z1381,Z1381⟩,⟨(R u53 (R u39 Z1866 39) 53),Z3880,(R u53 (R u39 Z1866 39) 53),(R u53 (R u39 Z1866 39) 53)⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2356 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1109 82),(R Z3013 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1464,Z3683,Z1464,Z1464⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z4077 u32 32) u96 96),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u56 (R u8 Z1198 8) 56),(R Z3198 u61 61),(R u56 (R u8 Z1198 8) 56),(R u56 (R u8 Z1198 8) 56)⟩,⟨Z1535,Z3741,Z1535,Z1535⟩,(R u98 Z2145 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u12 Z2232 12),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z907 82),Z2799,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),Z3325,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1826 98),Z3840,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z2307,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u53 Z1032 53),(R (R (R Z2964 u113 113) u123 123) u125 125),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3589,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R (R Z1904 u97 97) u103 103) u117 117),Z3884,(R (R (R Z1904 u97 97) u103 103) u117 117),(R (R (R Z1904 u97 97) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2367 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1120 82),Z3071,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1472 u61 61),Z3706,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2080⟩,⟨⟨(R u14 Z628 14),(R u56 (R u51 Z2652 51) 56),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨Z1241,Z3220,Z1241,Z1241⟩,⟨(R (R Z1552 u78 78) u96 96),Z3786,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u98 Z2157 98)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u112 Z2250 112),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u51 Z926 51),(R u56 (R (R Z2880 u40 40) u55 55) 56),(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1352,Z3335,Z1352,Z1352⟩,⟨(R u98 Z1837 98),Z3861,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z2324 u111 111),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u87 Z1052 87),Z2971,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u12 Z1414 12),Z3606,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u98 Z1943 98),Z4039,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u12 Z522 12),(R u63 (R u39 Z2396 39) 63),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u119 (R u87 Z1162 87) 119),(R Z3096 u59 59),(R u119 (R u87 Z1162 87) 119),(R u119 (R u87 Z1162 87) 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3721,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2103⟩,⟨⟨(R u79 Z659 79),(R (R (R Z2696 u114 114) u115 115) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1268,(R (R Z3226 u125 125) u128 128),Z1268,Z1268⟩,⟨(R u98 Z1735 98),Z3801,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R Z2193 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2217 u111 111) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u14 Z680 14),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R Z1282 u81 81),(R u63 Z3246 63),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u51 (R u39 Z1752 39) 51),Z3828,(R u51 (R u39 Z1752 39) 51),(R u51 (R u39 Z1752 39) 51)⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z2261 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1000 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1369,Z3495,Z1369,Z1369⟩,⟨Z1850,Z3874,Z1850,Z1850⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R u14 Z2336 14),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u18 Z1083 18),Z2998,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1445 u76 76) u96 96),Z3641,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R (R u39 Z1982 39) u40 40) u55 55),(R (R Z4068 u32 32) u96 96),(R (R (R u39 Z1982 39) u40 40) u55 55),(R (R (R u39 Z1982 39) u40 40) u55 55)⟩⟩,⟨⟨(R u79 Z556 79),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u119 (R u87 Z1174 87) 119),(R (R Z3120 u123 123) u128 128),(R u119 (R u87 Z1174 87) 119),(R u119 (R u87 Z1174 87) 119)⟩,⟨(R u14 Z1508 14),Z3737,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u34 Z2122 34)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2222 u111 111) u123 123),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u56 (R u53 Z2756 53) 56),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1316 82),(R u63 (R u56 Z3269 56) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),Z3833,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2299 u61 61),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1010 82),(R (R (R Z2959 u113 113) u123 123) u125 125),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3572,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u53 (R u39 Z1868 39) 53),Z3881,(R u53 (R u39 Z1868 39) 53),(R u53 (R u39 Z1868 39) 53)⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2357 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1113 82),(R Z3015 u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1469 u61 61),Z3684,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2064,(R (R Z4078 u32 32) u96 96),Z2064,Z2064⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u56 (R u8 Z1201 8) 56),(R Z3199 u61 61),(R u56 (R u8 Z1201 8) 56),(R u56 (R u8 Z1201 8) 56)⟩,⟨(R (R Z1547 u78 78) u96 96),Z3756,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u98 Z2148 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u12 Z2233 12),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z910 82),(R (R (R Z2801 u114 114) u117 117) u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z3327,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1827 98),Z3841,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z2309,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u53 Z1043 53),Z2965,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1394,Z3591,Z1394,Z1394⟩,⟨(R u98 Z1932 98),Z3885,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u12 Z462 12),(R u112 Z2369 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1126,(R Z3092 u59 59),Z1126,Z1126⟩,⟨Z1479,Z3716,Z1479,Z1479⟩,(R Z2089 u33 33)⟩,⟨⟨(R u79 Z656 79),(R u56 (R u51 Z2653 51) 56),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1248,Z3222,Z1248,Z1248⟩,⟨(R u63 Z1566 63),Z3787,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z2252,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u87 Z948 87),(R u56 (R (R Z2883 u40 40) u55 55) 56),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1363 u59 59),Z3339,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u98 Z1838 98),Z3862,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R (R Z2325 u111 111) u125 125),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1057,Z2972,Z1057,Z1057⟩,⟨Z1424,Z3613,Z1424,Z1424⟩,⟨(R u98 Z1948 98),Z4048,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u63 (R u39 Z2399 39) 63),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u119 (R u87 Z1165 87) 119),Z3112,(R u119 (R u87 Z1165 87) 119),(R u119 (R u87 Z1165 87) 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3722,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2106⟩,⟨⟨(R u79 Z660 79),(R u53 Z2706 53),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1273,(R (R Z3227 u125 125) u128 128),Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z3803,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R Z2195 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2218 u111 111),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1285 u81 81),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u51 (R u39 Z1763 39) 51),Z3829,(R u51 (R u39 Z1763 39) 51),(R u51 (R u39 Z1763 39) 51)⟩⟩,⟨⟨(R u65 Z232 65),(R u112 Z2266 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1007 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1370,Z3496,Z1370,Z1370⟩,⟨Z1852,Z3875,Z1852,Z1852⟩⟩,⟨⟨(R u1 Z421 1),(R u14 Z2338 14),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1103 82),Z3003,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3680,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R (R (R u39 Z1983 39) u40 40) u55 55),(R (R Z4069 u32 32) u96 96),(R (R (R u39 Z1983 39) u40 40) u55 55),(R (R (R u39 Z1983 39) u40 40) u55 55)⟩⟩,⟨⟨(R u79 Z557 79),(R u53 (R u51 Z2499 51) 53),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z3122 u123 123) u128 128),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨(R u14 Z1510 14),Z3738,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u34 Z2125 34)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2223,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u56 (R u53 Z2757 53) 56),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1319 82),Z3317,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R (R Z1798 u97 97) u103 103) u115 115),Z3835,(R (R (R Z1798 u97 97) u103 103) u115 115),(R (R (R Z1798 u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2300 u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1011 82),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3574,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1887,Z3882,Z1887,Z1887⟩⟩,⟨⟨(R u65 Z449 65),(R u112 Z2358 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1114 82),(R Z3016 u114 114),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1470 u61 61),Z3686,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2067,Z4130,Z2067,Z2067⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z3200 u61 61),(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨(R (R Z1549 u78 78) u96 96),Z3763,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u12 Z2239 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2802 u114 114) u117 117) u120 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1332 82),Z3328,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1828 98),Z3858,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z2320,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R (R Z1044 u17 17) u23 23),Z2966,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R u12 Z1404 12),Z3594,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u98 Z1936 98),Z3886,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z2380 u78 78),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u119 (R u87 Z1159 87) 119),(R Z3093 u59 59),(R u119 (R u87 Z1159 87) 119),(R u119 (R u87 Z1159 87) 119)⟩,⟨Z1490,Z3718,Z1490,Z1490⟩,Z2091⟩,⟨⟨(R u79 Z657 79),(R u51 Z2656 51),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1262,(R (R Z3224 u125 125) u128 128),Z1262,Z1262⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z3789,(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,Z2170⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u112 Z2254 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z960 87),(R u56 (R (R Z2884 u40 40) u55 55) 56),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1364 u59 59),Z3341,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1839 98),Z3864,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z2326 u111 111) u125 125),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1063 87),Z2992,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1429,Z3620,Z1429,Z1429⟩,⟨(R u98 Z1949 98),(R (R Z4050 u32 32) u96 96),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R u79 Z551 79),(R u112 (R u80 Z2474 80) 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u87 Z1167 87),Z3113,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3724,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R Z2112 u97 97)⟩,⟨⟨Z663,(R u53 Z2710 53),Z663,Z663⟩,⟨Z1274,(R Z3229 u128 128),Z1274,Z1274⟩,⟨(R u98 Z1739 98),Z3806,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R Z2196 u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441873 ok2441873)
