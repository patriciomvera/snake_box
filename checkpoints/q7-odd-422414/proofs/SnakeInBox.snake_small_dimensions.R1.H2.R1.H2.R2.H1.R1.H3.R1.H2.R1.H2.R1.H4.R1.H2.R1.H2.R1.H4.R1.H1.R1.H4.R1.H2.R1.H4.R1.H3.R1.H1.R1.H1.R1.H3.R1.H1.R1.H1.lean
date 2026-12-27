import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573142 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3309875) (lf 141838208024582) (lf 141838208024582)) (lf 2214830105) (lf 696397) (lf 6376054863)) (node (node (lf 25840603766799) (lf 3309923) (lf 25840603766799) (lf 25840603766799)) (lf 3020251149) (lf 1053955576194228362) (lf 1062978719843958954)) (node (node (lf 7748434236364146507923) (lf 128652524994576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320616) (lf 12470512453668838203410) (lf 133605831098546)) (node (node (lf 87421711769747) (lf 138550948364346) (lf 87421711769747) (lf 87421711769747)) (lf 103916399583387) (lf 119311441764505) (lf 1056893))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (lf 1324114368224616454) (lf 127008023060679) (lf 133606435250403)) (node (node (lf 113809185431687) (lf 3309933) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 15906513101) (lf 130307900154029)) (node (node (lf 47830836371463) (lf 138548666662936) (lf 47830836371463) (lf 47830836371463)) (lf 3825639475) (lf 6241853525) (lf 139104664576181)) (node (node (lf 6862900449933387776138) (lf 138552290541646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860061) (lf 12765570287955625001034) (lf 3350935))) (node (node (node (lf 900812294115631238) (lf 3408207) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524455) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (lf 11745452199) (lf 936862535504150670) (lf 1892527)) (node (node (lf 48929945346057) (lf 113260301500446) (lf 48929945346057) (lf 48929945346057)) (lf 16443220149) (lf 48934106587159) (lf 13872528070709319761976)) (node (node (lf 121506572181645) (lf 131957099724906) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021037) (lf 8389369947) (lf 3211543))) (node (node (node (lf 11476787339) (lf 3211609) (lf 11476787339) (lf 11476787339)) (lf 10994736874783114616842) (lf 58829174300683) (lf 1117020816129196200)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 132505178579089) (lf 64329148555347)) (node (node (lf 972878684850667656) (lf 1687630) (lf 972878684850667656) (lf 972878684850667656)) (lf 136902151184537) (lf 1777753) (lf 14020102025498287898684)) (node (lf 87421577519247) (lf 4228341807) (lf 121510733389981) (lf 3309861)))) (node (node (node (node (lf 9799024774) (lf 3309881) (lf 9799024774) (lf 9799024774)) (lf 4362346521) (lf 1745101) (lf 6241787937)) (node (node (lf 43432789794827) (lf 3457383) (lf 43432789794827) (lf 43432789794827)) (lf 7315267629) (lf 6241755211) (lf 62129722712109)) (node (node (lf 10182981059645284720658) (lf 85772107743256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225878454323) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826842) (lf 136903762026649) (lf 8658034753))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (lf 126455112851590) (lf 127008023044231) (lf 1892455)) (node (node (lf 96217938911371) (lf 3408241) (lf 96217938911371) (lf 96217938911371)) (lf 34637904994347) (lf 15906480269) (lf 1135039063399416012)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 7852433429) (lf 1135043461982863540)) (node (node (lf 33537319477275) (lf 131955757547606) (lf 33537319477275) (lf 33537319477275)) (lf 68723839311901) (lf 121510733439179) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (lf 15637815465) (lf 13490512009) (lf 66528037642281)) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622125) (lf 44535523123217) (lf 62129722695761)) (node (node (lf 101715094462613) (lf 128653464518686) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 12617996333166656897046) (lf 136905574121688)) (node (node (lf 990878240020267148) (lf 136355548954736) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115557073053) (lf 68725718605853) (lf 3490077))) (node (node (node (lf 13624500363) (lf 3473755) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 120410416455883) (lf 1630362445917470794)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 1080978823360086160) (lf 1666395641519816786)) (node (node (lf 50029859676187) (lf 1917034) (lf 50029859676187) (lf 50029859676187)) (lf 1116994424494424216) (lf 8120901719) (lf 139104127525053)) (node (lf 10671538318) (lf 35738222010417) (lf 1135028616763703500) (lf 3162411)))) (node (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 56630151028807) (lf 12987084340327048937504)) (node (node (lf 43433863536647) (lf 3309929) (lf 43433863536647) (lf 43433863536647)) (lf 12684992683) (lf 5436448781) (lf 68727060930605)) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (lf 1378164161628233746) (lf 1089990970954121427) (lf 66528305913909)) (node (node (lf 120409073885339) (lf 136352327729216) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 1117012018962530456) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 40133852274697) (lf 40133852274697)) (lf 3825541159) (lf 1646665) (lf 1612345298024710182)) (node (node (lf 113811198828687) (lf 3506545) (lf 113811198828687) (lf 113811198828687)) (lf 25841409253391) (lf 44535523139599) (lf 1974507)) (node (node (lf 118208171532435) (lf 126454307012636) (lf 118208171532435) (lf 118208171532435)) (lf 12416622771) (lf 14295916693) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 128657491050586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 95509714830349899516968988) (lf 120960977617098) (lf 3326221))) (node (node (node (lf 2885902347) (lf 3277139) (lf 2885902347) (lf 2885902347)) (lf 8560118009301034123400) (lf 14564270217) (lf 13282196226605859799080)) (node (node (lf 792713258540826760) (lf 3375485) (lf 792713258540826760) (lf 792713258540826760)) (lf 62125695688745) (lf 7583965261) (lf 13577380161132188991568)) (node (node (lf 119309428007063) (lf 1425454) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023577) (lf 119311441748119) (lf 136904768684216)) (node (lf 990895282651824268) (lf 139100905906333) (lf 6241755165) (lf 3440927))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 120410282221707) (lf 15906726115)) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 63227757764691) (lf 134706483716307)) (node (node (lf 50029859659795) (lf 2064508) (lf 50029859659795) (lf 50029859659795)) (lf 33539064422427) (lf 5973385241) (lf 139104060407996)) (node (lf 35736342749213) (lf 96718788228421268288176160) (lf 1135028616360984732) (lf 3408175)))) (node (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 56630151012359) (lf 63229100089443)) (node (node (lf 87420906365067) (lf 3457387) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 14832738507) (lf 139104396091627)) (node (node (lf 17044108140563) (lf 126454038577176) (lf 17044108140563) (lf 17044108140563)) (lf 102266662445202) (lf 1089990970954113170) (lf 139104933028083)) (node (node (lf 120407194820747) (lf 126457662455886) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311931) (lf 51133398278219) (lf 3260675))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 5973352521) (lf 1044962122311188646)) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11142112670088899641358) (lf 12322848423588720590862) (lf 1925351)) (node (node (lf 963853893275631750) (lf 138548935098396) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685090997) (lf 16443482325) (lf 66527500640313)) (node (node (lf 103914386186381) (lf 128658296356966) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472891) (lf 120410617757850) (lf 3490065))) (node (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (lf 58827831894059) (lf 50033081294923) (lf 136905372803273)) (node (node (lf 936845489248256136) (lf 3473789) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416605713) (lf 7583965201) (lf 16175177905)) (node (node (lf 828746454143238280) (lf 131953073193006) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184565) (lf 118761685926038) (lf 68727329235005)) (node (lf 86441664369572614550798358) (lf 9298023808193998979228) (lf 105181121517887267174711324) (lf 3178789))) (node (node (node (lf 918828892453707914) (lf 3473761) (lf 918828892453707914) (lf 918828892453707914)) (lf 1053944578930204810) (lf 129206509461643) (lf 130307900137643)) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 50033618214931) (lf 134156727894226)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 8120901657) (lf 778303)) (node (lf 2214846481) (lf 12953551032) (lf 778271) (lf 3178801))))) (node (node (node (node (node (lf 1138823) (lf 3326259) (lf 1138823) (lf 1138823)) (lf 2214830097) (lf 178126521466952) (lf 6376054815)) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (lf 7315234859) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 15944596496403) (lf 131951059927056) (lf 15944596496403) (lf 15944596496403)) (lf 8855234388183685070992) (lf 120410953392339) (lf 2007157)) (node (node (lf 87421711769739) (lf 113262583201856) (lf 87421711769739) (lf 87421711769739)) (lf 102816351084699) (lf 136903762043081) (lf 8658067521))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 118210990497927) (lf 15705358563)) (node (node (lf 96217938927759) (lf 3342701) (lf 96217938927759) (lf 96217938927759)) (lf 8707709976289488486540) (lf 14027432077) (lf 139104396091597)) (node (node (lf 10256524826167014998022) (lf 86871887822876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4094074931) (lf 7852466261) (lf 139104933028053)) (node (node (lf 8043492070650799079562) (lf 119861129461846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723839311925) (lf 12765570287955625000986) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 3440975) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 14027399367) (lf 66527500755017)) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (lf 11745452175) (lf 1712209) (lf 1695919)) (node (node (lf 84628054252200188107210772) (lf 117658348077086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443154581) (lf 48934106488855) (lf 136905641238745)) (node (node (lf 121508719730837) (lf 136355146301546) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021021) (lf 6241869853) (lf 3522841))) (node (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (lf 10994736881380184383498) (lf 58829979607051) (lf 1117024664621220008)) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 64329148555315)) (node (node (lf 972878684850651272) (lf 1753174) (lf 972878684850651272) (lf 972878684850651272)) (lf 136901614182553) (lf 5973401685) (lf 139104664527069)) (node (lf 87421510402190) (lf 4228341791) (lf 139103053766813) (lf 3326245)))) (node (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (lf 4362346513) (lf 14228750536) (lf 12987084340327049003088)) (node (node (lf 43433863536651) (lf 3506535) (lf 43433863536651) (lf 43433863536651)) (lf 7315365933) (lf 7315497035) (lf 68726792478797)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (lf 63225475784723) (lf 120410953375891) (lf 68727329415221)) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 136903761928345) (lf 1056881))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (lf 126455515504774) (lf 963883583378350214) (lf 57731273482279)) (node (node (lf 113810124955787) (lf 3441009) (lf 113810124955787) (lf 113810124955787)) (lf 26941189349391) (lf 8707854109071898132620) (lf 1080994218401956012)) (node (node (lf 87421443301511) (lf 113260167282716) (lf 87421443301511) (lf 87421443301511)) (lf 7852204085) (lf 14564368595) (lf 1117027414004367540)) (node (node (lf 51129505521691) (lf 136353804124246) (lf 51129505521691) (lf 51129505521691)) (lf 68723570810909) (lf 121510733439131) (lf 3383707))) (node (node (node (lf 1812062219) (lf 3178833) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 14564335817) (lf 62129453998121)) (node (node (lf 114910844559503) (lf 3506553) (lf 114910844559503) (lf 114910844559503)) (lf 26941189365777) (lf 7583965263) (lf 62129722695729)) (node (node (lf 119307280507029) (lf 131951999451166) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 12617996333166656798742) (lf 136905574121656)) (node (node (lf 990895282651873428) (lf 138554572243056) (lf 990895282651873428) (lf 990895282651873428)) (lf 139101174472877) (lf 8389369941) (lf 3522845))) (node (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167038635) (lf 129206509478091) (lf 1630362445917470762)) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (lf 106114751783081) (lf 1080978823225868432) (lf 1666395641519816754)) (node (node (lf 50029725442067) (lf 1966192) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 5973401625) (lf 139104597410012)) (node (lf 87421510402190) (lf 35738221944865) (lf 995415378645057692) (lf 3309867)))) (node (node (node (node (lf 4764852231) (lf 3277117) (lf 4764852231) (lf 4764852231)) (lf 1482921) (lf 56630687899719) (lf 12987084340326780502048)) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (lf 11611234445) (lf 7315628109) (lf 13429734148749316948012)) (node (node (lf 954862087250813074) (lf 113259898847256) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816485367955) (lf 981902380739747986) (lf 13724918087124272185396)) (node (node (lf 102815008776339) (lf 138551351017536) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 1117012018962432152) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 3211591) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 2751782921) (lf 5436416071) (lf 15638257891)) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11142112670088899674150) (lf 44535523106831) (lf 1974503)) (node (node (lf 118208171532423) (lf 128653330300956) (lf 118208171532423) (lf 118208171532423)) (lf 12685058227) (lf 14832836821) (lf 66528306077785)) (node (node (lf 86322065875085) (lf 131956025983066) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 990912328639266970) (lf 3244303))) (node (node (node (lf 5033385995) (lf 3342675) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 15638012041) (lf 136905372803303)) (node (node (lf 936828446616682632) (lf 3391869) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416622097) (lf 5436448785) (lf 13577380161132188991536)) (node (node (lf 101715094446217) (lf 102266258800686) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 119311441649815) (lf 1121530463204868280)) (node (lf 1302559) (lf 7084401006900703232156) (lf 8389369885) (lf 3473695))) (node (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (lf 837765199746654346) (lf 129206375243915) (lf 15906726091)) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 47834460741651) (lf 134706483716275)) (node (node (lf 32437673615371) (lf 105565599039546) (lf 32437673615371) (lf 32437673615371)) (lf 32439015923739) (lf 66526426865689) (lf 1139544861982818492)) (node (lf 2214846493) (lf 96718788228421268019740704) (lf 778331) (lf 3457327)))) (node (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (lf 56628003282983) (lf 12027736550504451858438) (lf 194620672491619)) (node (node (lf 113809185431691) (lf 3506539) (lf 113809185431691) (lf 113809185431691)) (lf 15906250925) (lf 15906480331) (lf 132507057873101)) (node (node (lf 17044108140551) (lf 128653061865496) (lf 17044108140551) (lf 17044108140551)) (lf 133052988022930) (lf 5973385299) (lf 136905641320661)) (node (node (lf 120409073901723) (lf 128656685744206) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 51133398278171) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 7047094345) (lf 1908841)) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (lf 11142112669538808283150) (lf 12322848423038629232654) (lf 1925327)) (node (node (lf 963857191877664902) (lf 95668115193886) (lf 963857191877664902) (lf 963857191877664902)) (lf 12416622741) (lf 14832803989) (lf 13872528070710125199448)) (node (node (lf 121506572230797) (lf 131956831289446) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665309) (lf 1810525) (lf 3522833))) (node (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (lf 58827026554891) (lf 58829174317131) (lf 136905372803241)) (node (node (lf 936845489248239752) (lf 3506557) (lf 936845489248239752) (lf 936845489248239752)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 16175145137)) (node (node (lf 972861642219094152) (lf 136351119769646) (lf 972861642219094152) (lf 972861642219094152)) (lf 136901614280857) (lf 972895731106496662) (lf 14020102025498824900700)) (node (lf 86441664369572614550798350) (lf 4362592315) (lf 139103053766869) (lf 3195173))) (node (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 129207314768011) (lf 15772442827)) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 63227757748243) (lf 134156727894194)) (node (node (lf 50031738707979) (lf 128655343566906) (lf 50031738707979) (lf 50031738707979)) (lf 11584834533905444192282) (lf 66526426767385) (lf 210015311609918)) (node (lf 4362346527) (lf 12953551024) (lf 6376087639) (lf 3211569))))) (node (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (lf 4362346525) (lf 1679561) (lf 6375989279)) (node (node (lf 43433863553039) (lf 3359079) (lf 43433863553039) (lf 43433863553039)) (lf 4094042157) (lf 1679437) (lf 68727060930667)) (node (node (lf 46732801122323) (lf 136349106503696) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 119311441666201) (lf 8658034801))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 127008023109831) (lf 16242229475)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 15906611405) (lf 139104396091565)) (node (node (lf 10256777027746147745798) (lf 1277980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7852171315) (lf 5973385237) (lf 139104933028021)) (node (node (lf 8043618171440365453450) (lf 126458199326806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738221912093) (lf 12765570287955624935450) (lf 3482023))) (node (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 14564270279) (lf 66527500754985)) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (lf 792729753094504590) (lf 5436465229) (lf 1080992568866095278)) (node (node (lf 84628054252200188107210760) (lf 119857371365406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 47834326425623) (lf 136905641107641)) (node (node (lf 121508719730829) (lf 138554169589866) (lf 121508719730829) (lf 121508719730829)) (lf 106115557138589) (lf 68725718605909) (lf 3244315))) (node (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (lf 102816082665643) (lf 12175256455500821782538) (lf 1925227)) (node (node (lf 5570224147) (lf 3441023) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 1080978823360118984) (lf 64329148424243)) (node (node (lf 1269787) (lf 1785946) (lf 1269787) (lf 1269787)) (lf 864792845361676440) (lf 48934106603545) (lf 139104664527037)) (node (lf 10671571094) (lf 4228243487) (lf 139103053717661) (lf 3162407)))) (node (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (lf 434221) (lf 1630279) (lf 12986931216839938277408)) (node (node (lf 25840603750407) (lf 3178857) (lf 25840603750407) (lf 25840603750407)) (lf 7315234829) (lf 6241787981) (lf 68726792478765)) (node (node (lf 99516339626131) (lf 1245208) (lf 99516339626131) (lf 99516339626131)) (lf 63225878437907) (lf 133605092909203) (lf 68727597867093)) (node (node (lf 102814874558603) (lf 131954281152576) (lf 102814874558603) (lf 102814874558603)) (lf 846779546229620890) (lf 1117012018962530504) (lf 8657969217))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 1035941177416278150) (lf 1612345848116297798)) (node (node (lf 96217938911367) (lf 3457393) (lf 96217938911367) (lf 96217938911367)) (lf 26941189316623) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 118208171548823) (lf 117658213859356) (lf 118208171548823) (lf 118208171548823)) (lf 7852236853) (lf 14832804051) (lf 1135041812513849524)) (node (node (lf 51129237069837) (lf 138552827412566) (lf 51129237069837) (lf 51129237069837)) (lf 68723570745373) (lf 121510733373595) (lf 3211529))) (node (node (node (lf 2885804043) (lf 3260753) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 15638077641) (lf 13282160193960348811304)) (node (node (lf 97316510998665) (lf 3187075) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688749) (lf 5436465169) (lf 62129722499121)) (node (node (lf 101715094462601) (lf 136350046027806) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 12617996332616565440534) (lf 136905573990584)) (node (node (lf 990895282651873420) (lf 138555109113976) (lf 990895282651873420) (lf 990895282651873420)) (lf 139101174472861) (lf 6241820701) (lf 3359007))) (node (node (node (lf 9887797121271134789642) (lf 3539291) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816082649227) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 1728595) (lf 1666395641519685682)) (node (node (lf 50031738724379) (lf 1982578) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 66526426882073) (lf 139104597409980)) (node (lf 18144022470681) (lf 96718788228421268288241712) (lf 1135028616763703452) (lf 3326251)))) (node (node (node (node (lf 2617434119) (lf 3309885) (lf 2617434119) (lf 2617434119)) (lf 1482925) (lf 56630687948871) (lf 12987084339227268874272)) (node (node (lf 81605370651179753903570950) (lf 3359083) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906218155) (lf 7315496973) (lf 13429788191944845393964)) (node (node (lf 954862087519248530) (lf 117657945423896) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213615283) (lf 1089988771796639890) (lf 13724936101522781667380)) (node (node (lf 120407194820755) (lf 117661569302606) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 1117012018828214424) (lf 3195139))) (node (node (node (lf 84122371432583) (lf 3293511) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 5973286983) (lf 128108608643271)) (node (node (lf 7600842271574581174410) (lf 3391859) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11142049619144025096206) (lf 12322848423588720623686) (lf 1974479)) (node (node (lf 711652314142883974) (lf 131951865233436) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170901) (lf 16443449557) (lf 66528306077753)) (node (node (lf 103914386186389) (lf 136354072559706) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187757) (lf 120960977617050) (lf 3293455))) (node (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (lf 58827026571307) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 7583965257) (lf 13577380161132188794928)) (node (node (lf 119307280490633) (lf 105564793733166) (lf 119307280490633) (lf 119307280490633)) (lf 11511056563710483300376) (lf 118211661586583) (lf 2072701)) (node (lf 18144022454295) (lf 9298023808194401697964) (lf 68725718556701) (lf 3490079))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430763) (lf 129207314800843) (lf 15906726059)) (node (node (lf 10403111059) (lf 1179664) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 63227623530515) (lf 134706483585203)) (node (node (lf 50029859659787) (lf 113262180548666) (lf 50029859659787) (lf 50029859659787)) (lf 11584834534455804051498) (lf 8120901705) (lf 1139544861982818492)) (node (lf 18144022437905) (lf 106115557171377) (lf 778327) (lf 3506479)))) (node (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (lf 56628003266567) (lf 118211393167559) (lf 194621209362531)) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 13758980237) (lf 139104127639757)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (lf 1089973376486105234) (lf 6241820755) (lf 136905641320629)) (node (node (lf 120409073868947) (lf 131955220676686) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 51133398212635) (lf 3293443))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (lf 7046766601) (lf 7047159881) (lf 66528037642343)) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702699) (lf 14027448523) (lf 1925295)) (node (node (lf 963857191810515078) (lf 1294366) (lf 963857191810515078) (lf 963857191810515078)) (lf 16443187381) (lf 16443416725) (lf 13872528070710125199416)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 6241869909) (lf 3277077))) (node (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 114912858316945) (lf 1085497268139327664)) (node (node (lf 972878684850667668) (lf 1523770) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288604825) (lf 118761685827734) (lf 14020102025498824900668)) (node (lf 86441664369572614550765582) (lf 4362592303) (lf 121510733455517) (lf 3227941))) (node (node (node (lf 17043571204107) (lf 3514795) (lf 17043571204107) (lf 17043571204107)) (lf 3288703019) (lf 1053962173398221003) (lf 15772442795)) (node (node (lf 14161240211) (lf 119856431841296) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 12470404365078758055954) (lf 134156727763122)) (node (node (lf 85231410240267290920763402) (lf 131953878499386) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399648939) (lf 103972048106303450790821912) (lf 8658067577)) (node (lf 18143888220177) (lf 12953518256) (lf 6376087631) (lf 3162419))))) (node (node (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (lf 2214797329) (lf 1745097) (lf 6241853521)) (node (node (lf 25840603750411) (lf 3424615) (lf 25840603750411) (lf 25840603750411)) (lf 3288702989) (lf 5436448843) (lf 62129722712141)) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (lf 32439150206995) (lf 133605361361107) (lf 66528306159701)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 103366643826858) (lf 136903762043033) (lf 1056889))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (lf 95668787273862) (lf 118211393151111) (lf 16242262243)) (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (lf 26941189349415) (lf 14832738445) (lf 139104127393965)) (node (node (lf 87421443301523) (lf 102265050841116) (lf 87421443301523) (lf 87421443301523)) (lf 4094107701) (lf 7852499029) (lf 139104664330421)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 12765570287405265141786) (lf 3514795))) (node (node (node (lf 1812045835) (lf 3490127) (lf 1812045835) (lf 1812045835)) (lf 11879653513) (lf 15638012103) (lf 66528037642313)) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 5436465225) (lf 1974385)) (node (node (lf 84122774184073) (lf 126454441230366) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 12617996333166656897094) (lf 136904835801273)) (node (node (lf 846763051944411276) (lf 133057014022256) (lf 846763051944411276) (lf 846763051944411276)) (lf 139101174472885) (lf 68725718605901) (lf 3375389))) (node (node (node (lf 13624369291) (lf 3440987) (lf 13624369291) (lf 13624369291)) (lf 96218878664843) (lf 12175328519691929477130) (lf 59930564976683)) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 1080978823360118928) (lf 63228563054643)) (node (node (lf 32437673631771) (lf 1884262) (lf 32437673631771) (lf 32437673631771)) (lf 1116998273120764072) (lf 5973401673) (lf 139104664395965)) (node (lf 10671571086) (lf 1581121) (lf 139103053652125) (lf 3211559)))) (node (node (node (node (lf 1543626759) (lf 3506491) (lf 1543626759) (lf 1543626759)) (lf 160532187676712) (lf 47834058006599) (lf 12987084340327049003040)) (node (node (lf 43432789794823) (lf 3211625) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 7315529805) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 102264782405656) (lf 99516339658901) (lf 99516339658901)) (lf 1378133375302656018) (lf 133605361344659) (lf 68727597867061)) (node (node (lf 120407060603019) (lf 133053792796736) (lf 120407060603019) (lf 120407060603019)) (lf 102816283967642) (lf 977398781112287384) (lf 1056833))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 13745036271623) (lf 13745036271623)) (lf 3288670247) (lf 1035945575462789254) (lf 1612345848116297766)) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (lf 34637904994319) (lf 44535523139655) (lf 1135039063399170220)) (node (node (lf 118207768879239) (lf 119857237147676) (lf 118207768879239) (lf 118207768879239)) (lf 93091568025198314593337364) (lf 16443416787) (lf 1135043461982617780)) (node (node (lf 85837127663781805736280084) (lf 126458467762266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714816837451367415836) (lf 120410684874907) (lf 3293449))) (node (node (node (lf 5033287691) (lf 3162451) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 15638143177) (lf 13282196222757367775272)) (node (node (lf 114910844559501) (lf 3219847) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 62127843434513) (lf 62129454063665)) (node (node (lf 119307280507017) (lf 138549069316126) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 119311441748167) (lf 1121530463204868280)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 8389369933) (lf 3408159))) (node (node (node (lf 86321394720907) (lf 3244381) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 129207314784459) (lf 1630361895557480490)) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 50033618231379) (lf 1666395090623021106)) (node (node (lf 32437673615379) (lf 2031736) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487963) (lf 8120901717) (lf 139104597278908)) (node (lf 18144022470673) (lf 96718788228421268288241696) (lf 1135028616763637916) (lf 3359023)))) (node (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (lf 12081004712) (lf 47834057990151) (lf 1859683)) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12685025453) (lf 14027432139) (lf 13429788193594314162220)) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 1089990970819895442) (lf 13724936103172250435636)) (node (node (lf 102815008776331) (lf 119860592590926) (lf 102815008776331) (lf 102815008776331)) (lf 35738222026781) (lf 1794139) (lf 3227907))) (node (node (node (lf 92918464454791) (lf 3375433) (lf 92918464454791) (lf 92918464454791)) (lf 3825606697) (lf 7047028807) (lf 15504007367)) (node (node (lf 7600842271574581174406) (lf 3424627) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11142112670088899674126) (lf 12322848423588720623630) (lf 1974447)) (node (node (lf 963857191877664914) (lf 136349911810076) (lf 963857191877664914) (lf 963857191877664914)) (lf 16443154611) (lf 14564368533) (lf 66528305946681)) (node (node (lf 121506572230805) (lf 138553095848026) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 120960977551514) (lf 3375377))) (node (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 1663051) (lf 136904835915945)) (node (node (lf 936845489248256140) (lf 3441021) (lf 936845489248256140) (lf 936845489248256140)) (lf 62125695688721) (lf 5436416017) (lf 13577380161131920359472)) (node (node (lf 119309428007061) (lf 113261375242286) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 118761685926086) (lf 68727329366109)) (node (lf 17044242358287) (lf 9298010295745849426076) (lf 68725718491165) (lf 3522847))) (node (node (node (lf 918828891648401546) (lf 3440993) (lf 918828891648401546) (lf 918828891648401546)) (lf 1053937981860438154) (lf 120410416439435) (lf 130307900334251)) (node (node (lf 12013723795) (lf 102264245534736) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 5973286937) (lf 1056831)) (node (lf 2214846489) (lf 106115490054320) (lf 778319) (lf 3522863)))) (node (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (lf 1324083581899038726) (lf 113812943986823) (lf 194621209395299)) (node (node (lf 96216999387271) (lf 3244397) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 14832771277) (lf 139104127639725)) (node (node (lf 47830836371475) (lf 136349643374616) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 7852433491) (lf 139104664576213)) (node (node (lf 120409073868939) (lf 136353267253326) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860077) (lf 50033349713947) (lf 3326211))) (node (node (node (lf 110512261177481) (lf 3359055) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 5973286921) (lf 62129454243913)) (node (node (lf 82209907429036952849072136) (lf 3342709) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524477583) (lf 113813078204559) (lf 1892559)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 12685058197) (lf 1761367) (lf 13872528070710125068344)) (node (node (lf 103914386137229) (lf 138553901154406) (lf 103914386137229) (lf 103914386137229)) (lf 103916399599773) (lf 6241869901) (lf 3162391))) (node (node (node (lf 10403045515) (lf 3539287) (lf 10403045515) (lf 10403045515)) (lf 10994520702001000833034) (lf 50033081278475) (lf 1080992019110232232)) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 114912858284177) (lf 1990771)) (node (node (lf 7969822186296669536392) (lf 1572928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 118211594469526) (lf 14020102025498824769596)) (node (lf 86441664369572064459407374) (lf 4362592287) (lf 139103053766861) (lf 3260709))) (node (node (node (lf 43431850270727) (lf 3539297) (lf 43431850270727) (lf 43431850270727)) (lf 4094009387) (lf 981897982156300426) (lf 129207851638955)) (node (node (lf 14161436819) (lf 126453501706256) (lf 14161436819) (lf 14161436819)) (lf 132504104607889) (lf 12470512451469814947858) (lf 1099011914909499570)) (node (node (lf 85232590957988797898440714) (lf 136351925076026) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103916399648923) (lf 136903762043093) (lf 8658067569)) (node (lf 35736342732825) (lf 106115490054320) (lf 6376087583) (lf 3277107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25524e7c5090aad 0x23e24e8c2d705c2 0x23ce4e888f305aa 0x132c4e8c5f70969) (w 0x2756225840a93a7 0x22124ebc081056d 0x23843e649d991c2 0x259a4edc8190f9b)) (q (w 0x15e448c49dd8c7a 0x20624f0c63d13bf 0x15e448e49e391c2 0x1ea441149e59392) (w 0x277e4ef89bc9047 0x1f541f987a71041 0x27a60b2838893cf 0x20744f5c8c9118d))) (q (q (w 0x231c46488aa93db 0x27be28680089157 0x1fba4f8c5850815 0xf744a849f391c2) (w 0x231c464887693eb 0x7ec2fc861293ef 0x27ee31e873a93f3 0x3dc4fec0210011)) (q (w 0x28063e6887293ff 0x237c3bd4a0383ba 0x23844394a058f56 0x282647088de940f) (w 0x184c505c77b10e6 0x202e470880a941b 0x23fe4dd84d911fd 0x283e4a584d911e1)))) (q (q (q (w 0x18c4444c7a51111 0x282650488c29423 0x1fba509c9fb0ef6 0x1844fe47ef93c6) (w 0x285623a85b093fb 0x229a50bc49713a9 0x286e46f8a1991c2 0x137626e84df0815)) (q (w 0x1f5a50ec9f70e7d 0x230444f4a1f8f52 0x83c34a87dd1443 0x1a54510882a9447) (w 0x21f43dc46958806 0xe2a510c8b10f73 0x289615b816504a6 0xfca513c9f3114d))) (q (q (w 0x170c49a4a2985aa 0x23a43bd4a2b9366 0x1dec3d488ea945b 0x22bc3e947d78fae) (w 0xe5c49a4a2f8fe6 0x136410386129463 0x28d61f089549467 0x257251bc12f0ab9)) (q (w 0x5dc0ed4a3987b6 0x28f612c82b69477 0x254e1ee83db12a5 0x184c51fc7390dad) (w 0x206443988a707e6 0x290e18b80089483 0x1f643fec8cd0ff9 0x1cba522c20f0622))))) (q (q (q (q (w 0xe743ae4a47867a 0x1b4a524c77d0e1e 0x1572525c2d10c92 0x2212526c4430896) (w 0x28bc0ed48859432 0x27a61c889e8945f 0x1db2527c3310631 0x2062528c291052a)) (q (w 0xfbc1ba8a539016 0x29563c081fb0732 0x1f7e3cd87df041d 0x1bf252bc5870ea1) (w 0x276c0ee4a598e32 0x100a4edc3df07e2 0x85a3cdc79b105a 0xd74173882d86ae))) (q (q (w 0x2976136800894b7 0x297e46988d510e9 0x7a2530c3c30711 0x4b40f24a63825a) (w 0x794096896294cb 0x4b4058899494cf 0x79a534c1e503ce 0x2a40044a6b8162)) (q (w 0x2544058896094db 0x29b6536895094df 0x29c6096858502b5 0x21ea539c3db07e1) (w 0x29de4108a7590fa 0x22bc4224a798c22 0x211e43e884694f7 0xf1c10b4a7d8fea)))) (q (q (q (w 0x2a06500861094ff 0x206e46988d51035 0x62e0c5818f0011 0x624541c18d0011) (w 0x2a1e4708862950b 0x1e9c4074a8990e6 0x203646a880c9517 0x261a545ca8b10d5)) (q (w 0x2a1c4684a8d8f1e 0x6040c18008951f 0x100c3d088309523 0x23943bd4a938fc6) (w 0x1dc414d83fa91cb 0xd744164a958796 0x177c23485b6952f 0x27c62c089f09533))) (q (q (w 0x223f9c7a50fe5 0x180c4ca4a9b8156 0x18044a14a9d9282 0x2254eca9d0c0a) (w 0x27b439f4a9f8332 0x2a8e2f989649543 0x2162552c30506ed 0x238442a4aa79192)) (q (w 0x1fde3d487f69553 0x12e42a58aa71085 0x2ab617383fa9557 0x25ba557c5df0815) (w 0x21ca558c9630ad2 0x23544694ab39552 0x1f563d387d4956b 0x1e9e3d3887b0c21)))))) (q (q (q (q (q (w 0x25441d982eb042d 0xff41fc829712ba 0x2ae605581e6956f 0xed454b4abb832e) (w 0x2afe1738216957b 0x2255ecabd12b9 0x100a560c9611576 0x1e843f14ac3904e)) (q (w 0xca441887a1841e 0x11dc2db43298806 0x2b1605481e68fc7 0x64c563c12703c9) (w 0x2b2e38c874c9593 0x2afa566cac90011 0xa3c1c34abf85d6 0x83a567c3b507ee))) (q (q (w 0xee41c447db8fb6 0xe24032838695a3 0x65c0c9800895a7 0x2b36566895c95ab) (w 0x7aa56bca7707e1 0x2a40f54ad98336 0x1c6437d4adb832e 0x2b7e0ca81e495bb)) (q (w 0x20fa570c5f50c21 0x2b964398ae391c2 0x23544324ae78972 0x168c42bc85715d3) (w 0x1e0c3be899095d7 0x2bbe38c874895db 0x2bc63c2878d1321 0x2642579ca7b0fa5)))) (q (q (q (w 0x25ba57ac78f0f0e 0x1e3c4af4af78f0e 0x2bee17a83fa95f3 0x70c08a4afd8796) (w 0x2bfe076833f0a76 0x2502421c8c91085 0x16c2580c9431556 0x278c46f4b0388ee)) (q (w 0x263a4f1c77b07e2 0x27124c7c98709ee 0x24ea582c9330752 0x255249dc93f07ba) (w 0x24ee49d83df07ca 0x25561ef89e703b9 0x21142a584b91329 0x1f4c3d187a510b2))) (q (q (w 0x211658081dd0fa2 0x3bc29d81b70229 0x279e19a811490b3 0x25e44a381671261) (w 0x23a643e88e89603 0x27223ebc7d703b9 0x22b2583c78b0f0e 0x10242754b098f4a)) (q (w 0xa400444eb880e 0xda412283fa9617 0x22564708894961b 0x2c3e1d0825906f1) (w 0x2c46108821506d1 0xc6a589c2d307e5 0x2c561c3838b01f6 0xd9a45bc8c9116d))))) (q (q (q (q (w 0x120258bc211042a 0x2c662da85b90932 0xfba58dc5f512c5 0x17e449e4b1d9036) (w 0x2c860578a9a963f 0x1d021ebc33907ad 0x1e8c46b4b239186 0x25823d1c8c70ebe)) (q (w 0x4c400448c78bee 0x2a7a593c133164b 0xce41c44b298266 0x4cc56a4b2b8662) (w 0x85a596c1e903ce 0xa4413b4b2f851e 0x1e42598c389071e 0x43ec8b33919a))) (q (q (w 0x95412d8b35841e 0x2b5404e88fc966f 0x235445a4b398336 0x2cee12c82ba916b) (w 0x1fbe15b87ef07e1 0x1e463c987910001 0x1e4e00180070271 0x9e259ecab51151)) (q (w 0x1c1437642798522 0x2d0629685f0967f 0xfbc529ca5306f1 0x25fc12c895a9687) (w 0x2d160cd85b492b7 0x20425a3c0f50011 0xe644c147a98f52 0x2d2605781e89023)))) (q (q (q (w 0x2d2e26c82d70dad 0x20fa5a6c63d0e81 0x2d3e36b8a199432 0x1e9645687a5103d) (w 0x22b638183910edd 0x1daa5a8c4d90dad 0x2b40044b538d32 0x2d5e03081e696ab)) (q (w 0x176c5574b5980ca 0x16e25adc5b1155f 0x7925aec19d0a16 0x14d43954b5f81f2) (w 0x2d8e2d5838a96c3 0x16d25b2c7030edd 0x22bc44c4b67833a 0x1dc41a0876a96d3))) (q (q (w 0x1dac1a0872a96d7 0x235444b4b6d8ee2 0x2dbe1998318912f 0xc6a5b8c52f0a29) (w 0x49c0044b73866e 0xdd25bbc12b16eb 0x289c15b4b798f52 0x2dee59088c6944f)) (q (w 0x1dc25bec19b071d 0x23344274b7f8a72 0x1c0c39f484f904e 0x20e646688389703) (w 0x1dba5c1c4750b71 0xb1c36a4b858772 0x25641698902970f 0x2e2615282d512b3))))))) (q (q (q (q (q (q (w 0x1d824acc8f312b1 0x2aa44534b8b8d0a 0x2e3e28485b8971b 0x221a5c8c6850da9) (w 0x107420548c99192 0x9c015855e9727 0x2e56299840a8057 0x2e5e29a84510815)) (q (w 0xc6a5ccc4270abd 0x2e761c58b9b8666 0x1ae43124b9f871e 0x102a5d1c6811743) (w 0xcf43964ba58a5a 0x1d225d3c7490ea2 0x1d425d4c63b0e06 0xd925d5c3450c76))) (q (q (w 0x93432f4bad8662 0x1d425d7c7490e9a 0x2da43364bb18492 0x1dbc14f86aa9767) (w 0xce41fd4bb58ed6 0x8541818bb787fa 0x23443b04bb98426 0x10c06947ab8f56)) (q (w 0x2eee04c80d705f2 0x100c0008b33104d 0x40c018802f104f 0x7f40a18145020e) (w 0xc6419983f8820f 0x1af43114143949e 0x1cba599c6c1028b 0x85a5dec7670682)))) (q (q (q (w 0x1bea5dfc33d048a 0x9141b44bc19666 0x79a5e1c3fb07f2 0x18ec3a54bc58132) (w 0x2f261da838a978f 0xfe2549ca93041d 0x1daa5e5c3fd052e 0x9241814bcd8a6a)) (q (w 0x2f3e1fe874b1796 0x1d225e8c52b0b61 0xfc2054bd38cba 0x2e3c07c8138807f) (w 0x1e3c4c94bd58b72 0x11142154bd78f02 0x2f6656b860e8857 0x17b62f684090bdd))) (q (q (w 0x7a22f7c4d90c25 0x21f44584bdb8156 0x2f7e284855897bb 0x2f862ef846f0b6d) (w 0x1be251bc9f1146d 0x141c2da8be38a72 0x19742c1874897cb 0x1d24126874c97cf)) (q (w 0x157c222855897d3 0x254404088f497d7 0x12541468a9297db 0x1d841a4834f0a52) (w 0xfbc0d781b10ebe 0x125640c87c711a2 0x14a62dc84990b69 0x1cfa3e3c8d50f9d))))) (q (q (q (q (w 0x1c143e7c77b1412 0x2fbe505860e9413 0x16845f8cae911c5 0x1e042e08bf38ef6) (w 0x117c4134bf58be6 0x5a424a4bf788b2 0x12563c481f10752 0x16d42d880670901)) (q (w 0x2fee14f821697f3 0x2ff63c183a907dd 0x2ffe19b86f50e55 0x2a863c48aa107dd) (w 0x1bba600c4a50d59 0x218a601c66f06e6 0x19a23d5c5a10f56 0x2acc30948638d0a))) (q (q (w 0xf8c0ec4c058a96 0x1f1c4324c0782ee 0x13e427788268f8f 0x11740b485a489df) (w 0x2264457886890cb 0x117433785a11133 0xcdc1a08386915f 0xf8c0b381d89813)) (q (w 0x23b40f789089817 0x35c00d8042981b 0x17042d2404381b6 0x3046544860e981f) (w 0x2f7443d4c138b46 0x305616f86d297bb 0x305e31f84d50da1 0x79a60ac6491829)))) (q (q (q (w 0x2b9425a4c19830e 0x132c3684c1b8c26 0x307e2638612983b 0xff2610c5790c1d) (w 0x187c3164c2385f2 0xfe2612c8810c3f 0x23a442e4c27879a 0x21d430748e98ef6)) (q (w 0x30ae471877a9853 0x2fba616c5d317dd 0xedc1fc4c2f8b82 0x234c46a88e29863) (w 0x238e3ad88d38ef6 0xff2418c8310805 0x23443ae4c338496 0x237c503860a986b))) (q (q (w 0x2216442862c91bf 0x290a42ec87d10b9 0x1ea44754a0784e2 0x30e63bd837b186f) (w 0x2ff261dca9707f9 0x156261ec87f1046 0x2fba61fc5570052 0xe841bb4c418412)) (q (w 0x1b445ee860a9887 0x311e03c80d6988b 0x4ac0f4801b02b5 0x30fc21685569893) (w 0x1b52626c5611897 0x2e342a34c4f8996 0x1e2c26584150da2 0x31461958714971b)))))) (q (q (q (q (q (w 0x18b250dca1b0ef5 0x2a9c2a44c538c7a 0x20ac2014c5590ee 0x1b4459e875a9057) (w 0x3166439860a98af 0x1d2262dc37d0631 0x1c643b54c5d8ca6 0x31860bb837a98bf)) (q (w 0x197a631c40d0ab5 0xd40694c658492 0x18fc4388c2498cf 0x3c00084ef0f3a) (w 0x151c2a5845f09f2 0x20fc42a89d30972 0x21cc43e88e11116 0x10542fa860b10f6))) (q (q (w 0x90c32f483f8996 0x2156381875e8487 0x182a43dc1770b49 0x100a445c54b1566) (w 0x11bc2d8482f905e 0x2ace30b86f891c3 0x1be438083370e5d 0x1a561448694984b)) (q (w 0x1c4a634c9f70e75 0x8d43284c6b917a 0x1dea636c62d0c62 0x2b9430848df91be) (w 0x31c60418c6f896e 0x184a427c84f0805 0x16243a64ae795ce 0x21ae43e886a98e7)))) (q (q (q (w 0x1dea63ac19f0b71 0x30f43074c37986e 0x30de61b8376987b 0x85a421c843110d) (w 0x168a17bc2fd05ee 0xe22443c77b17e2 0x9341fb4bf1876e 0x31de07b81e4849b)) (q (w 0x274a63cc4150969 0xa441394c7b882a 0x31fe1c1831898fb 0x155a640c0f70011) (w 0x17c0f44c83884a 0x20c0ed4c8583ca 0x322620684b8990f 0x279a645c06708fd))) (q (q (w 0xf9c4ac49e781e2 0x2ef629c8bbc92b3 0x27e24fdc78513f5 0x2dec58f49f98f1e) (w 0x301e2ff8c0696f7 0x28ca607c5f3181d 0x1e145254a338f16 0x17be3c585ee9497)) (q (w 0x301252ac3df14a9 0x1e3c5ec4c058bea 0x306e2fb8c1a97b3 0x222a617c5f3185d) (w 0x1e2c622488b8bea 0x304e2f98c12988b 0x2112520c7891481 0xf7c24a4845953a))))) (q (q (q (q (w 0x1e763ce8000892b 0x23cfc79f0001 0x1e5c00047958f2a 0x63cc80008f2f) (w 0x83a3ccc7d9041d 0x1f8410747d98fba 0xcbe402832e841f 0x1102201c8290805)) (q (w 0x23ac3bd4441906e 0x1dee473877a8fbb 0x1f22197c8d5065d 0x20943dd47c990fa) (w 0x1f0e41287c28f77 0x1efa3e5c8250f95 0x23343f247bf919a 0x1f9646687e88fc3))) (q (q (w 0x1f6a3cac8cf0f29 0x233c20147db919e 0x1e5e46087968807 0x20aa3ecc8c10fb1) (w 0x229442647e99182 0x64528000900b 0x1ed23d7c8710f5d 0x21c441a47b590e2)) (q (w 0x1e76438879c904b 0x1ec2414c871105d 0x205c3f647b1902e 0x200e40b88028fdb) (w 0x2ffa3cfc8170f3d 0xf8458748178a5e 0x20be3c08c2e9057 0x12ea41ac6011719)))) (q (q (q (w 0x29ec2d3854d03ae 0x23943bd8ae9154e 0x117463c48379856 0x21c65748840909b) (w 0xfba43ec16d1885 0x10e454948a5872e 0x190c3228a929183 0x233e0328276919b)) (q (w 0x235600380fd1661 0x168a473ca051031 0xfc2475c75f13d2 0x286c36a49e99046) (w 0x2e361b8866c961f 0x85a5ffc7a50da9 0x2f8a617c2f505f6 0x14bc3804be38a5a))) (q (q (w 0x2bcc0ed4c438df6 0x6141c44c798976 0x48408f879e991b 0xe9c3d04c8f83ba) (w 0x1d8454785a49923 0x324e1d085c902da 0x60c0f380570391 0x325e1e483fa992b)) (q (w 0x219264ccae91855 0x13b45594c9b8b92 0x327607c85129567 0x1c0264fc0ff0a25) (w 0x18413b4ca18c2e 0xe241c783b51947 0x2ffc1f84ca583ce 0x329e11c87a097ff)))))))) (q (q (q (q (q (q (q (w 0x27b61f989ed0e81 0x1bf2654c79f10a5 0x32b61828cab89da 0x328618284ed1941) (w 0x1dc2649c6851925 0x1a145874caf8772 0x32c602a8464961f 0x32ce51687d503b1)) (q (w 0xb1c65ac39107f5 0x32e641183ee996f 0x215e2d188570a91 0x1eaa65dc8d10ebd) (w 0x85a65ec68508ba 0x33061ac8cbf86be 0x12ea661c8e707dd 0x1b942d14cc594f6))) (q (q (w 0xfe2372c75f10fa 0x331e54a887d952e 0x2efe1fd8bbf0edd 0x1dba5c3c683170d) (w 0x45c2ae4cc98786 0x333604c80089997 0x1e8c39f4ccf813a 0x334638186e88f47)) (q (w 0x2282669c79f1125 0x228614586931052 0x330a66ac09d03d1 0xf1410b4cd7872e) (w 0x336e17c829719b3 0x3376348868f1525 0x337e17a83b507f5 0x1b42670ca1b0da1)))) (q (q (q (w 0xce410b4ce38d0a 0x339e3918bb499cb 0x115c674c1650b6d 0x33b6391876a99d7) (w 0x1b92677c4ed0ab1 0x1b5a372c5c902da 0x168a678c3f30f4a 0x44a679c1690b92)) (q (w 0x33d60e881cd01de 0x157a083c7c3020d 0x8145ec47c3804a 0x13fe42784fe99ef) (w 0x33e6276845d0b41 0x106a5f9c45d17e5 0x23c4134cfb8026 0x33fe53a860a99fb))) (q (q (w 0x193246fc4cb11bd 0x4b42ac4d018476 0x17942f3840a9a07 0x341e3d088a29a0b) (w 0x2db45e6c5331799 0x342e10483ee9a13 0x22686c6850eb5 0x13b42ab4d0f8302)) (q (w 0x34464e985a1081a 0x15742ab80f90a2d 0x1a4e44f86929a27 0x168a68ac08f0f3d) (w 0xfea68bc16509da 0x4b42ae4d1985fe 0x12dc67d84b49a37 0x3146628874099f7))))) (q (q (q (q (w 0x347638f85050df1 0x1bea628cc510e75 0x122425a4d1f8e42 0x3c3cf4d21891a) (w 0x348e25c84b5009e 0x151c2a580e50a01 0x140469188529a4b 0x214e2a3854b01ca)) (q (w 0x1cfa693c49b0901 0x22680c73b1a02 0xbe410b4d2981f2 0x1fa443785d89a57) (w 0x1ba407584fc8bb3 0x4bc2af44fd8dd6 0x13c233486f8852 0x34a696c4b9096a))) (q (q (w 0x124c34a4d2f893a 0x34c631e86d10dae 0x34ce24984890cd1 0x155a449c7a11125) (w 0x297c3074d358842 0x183a69cc75f1a6f 0x89a69dc3ef14ee 0x1c14686423f847e)) (q (w 0x34fe23d85b69a7b 0xcdc10b4d41833e 0x351619b83189a87 0x351e1c783c104ed) (w 0x183a6a4c3b90715 0x6441c44c5598aa 0x33de1cb8cf69a97 0x15726a6c7e1043d)))) (q (q (q (w 0x2a040ec4d4f8852 0x35366a687989aa3 0xe2a6a9c81907e5 0x4a40044d55831a) (w 0x3f428a4d57825e 0x239c5394d598b6e 0x10542a34d5b8732 0x357e39b875e9abb)) (q (w 0x235224ac5c90929 0xe443af48d581fe 0x58457f81629ac3 0x9ac1c54aff87f2) (w 0x108c0044d63876a 0x359e08b8cee9acb 0x16da6b4c4570b6d 0x1c07e84818902))) (q (q (w 0x4526b5cbf90a2a 0x3b60b0816301da 0xfba6b6c3c1042d 0x22456c7cf115a) (w 0xef46b64d6f8266 0x35ce3d088be9ae3 0x102a6bac0211a51 0xff22eec5e10bba)) (q (w 0x4cc6a74d7785fe 0x34b441c8ac29af3 0x1e9e3d38a2c9af7 0x1d826bec7570cd1) (w 0x174c1d0861114be 0x35fe351876a94bf 0xc6a6c0c5610e99 0x1ec6444d8381fe)))))) (q (q (q (q (q (w 0x36160f58c898aba 0x361e27d811f0a99 0x36262c1857f0815 0x182a6c5c06504e5) (w 0x102a6c6c5cb0ac6 0xff26c7c58b0b12 0x127c4ea4d9186c2 0x19645d349d58a66)) (q (w 0x35642d84d93880e 0x36561b087509ab3 0x50605f814103b9 0x29ca6cbc39907dd) (w 0x35f427e4d998732 0x35f66368415095e 0x18e40138241044d 0xf343b842278aba))) (q (q (w 0x1e7c28e88309b37 0x108411387509b3b 0x1a7c1e08770844f 0x1c941de876e9b3f) (w 0x1dc41c086809b43 0x368e2378be10d3a 0x1b343b04ba19742 0x369e3cf883c9b4b)) (q (w 0x12e46968089011e 0x97a696c4151b0e 0x1ba26d4c7990fca 0x340a6d5c8e5116e) (w 0x2ea43684dad89da 0x2ad443c8b090eb6 0xd043964ba990ea 0x36c61e887709b5f)))) (q (q (q (w 0x84c3964db38d3e 0xe645ec4db58cbe 0x357627b8d5c9b6f 0x2c743af48e991d2) (w 0x36e62878700963b 0x34426ddcaaf18bd 0x1db2688cae3150e 0x1acc3114dbd8d06)) (q (w 0x129424d85b09b7f 0x370e2ef8c5e9b83 0x33626e2c1170abd 0x37046c44cd98792) (w 0x127c2054dc78a12 0x338e2658ce29b93 0x372e38e83150df9 0x370e6c48dc71b85))) (q (q (w 0x13cc6d3cda708cd 0x151c027800f0802 0x2aa44e984b910a6 0x182c445887315c6) (w 0x1c406844018996 0x1db41e185ea89e7 0x1db2429c71918be 0x1a8c62f488b8d4a)) (q (w 0x371e2838aaf0816 0x327e37c8c9f0df5 0x1b926e6c3b507ed 0x2940f346e58742) (w 0x28562958a149b9f 0x85a6e8c4691ab1 0x374e12482970682 0xb8e17187db0ff5))))) (q (q (q (q (w 0x1fee2038723175d 0x226eac52f0815 0x1c5a6ebc0a10136 0x376637486ef064a) (w 0x102a6edc69f0ed9 0x10246e84ce799ce 0x2abc676840a9ba3 0x37761a2874e99db)) (q (w 0x2f7436a4ddf8e06 0x378e2ee85b69bc3 0x3796203841d1a25 0x1dca50ac5331429) (w 0x1c143af4773902e 0x27de4fb860e9bcf 0x17aa53fc3cb14fd 0xb7c3d04de9880e))) (q (q (w 0xc845224deb85b6 0x31ae4148c6a9bdb 0x2a5a6f7c4991729 0xfe46f8c3fb05e6) (w 0x35cc3894df38772 0xcb42918c6a9ae7 0x37de38d86f89beb 0x37d43ad4df98a0a)) (q (w 0x6742dc4df58ec2 0x14342ac4dfb8a1e 0x1014204858c9bfb 0x380618b838e9bff) (w 0xc3a701c4991749 0xbcc4164e058ffe 0x381e18286ee905b 0x1bea704c8291179)))) (q (q (q (w 0x2f743094e0b860a 0x184a707c6d11c1b 0x9743374e118ad2 0x385629585169c27) (w 0x2db2634cc690c25 0x1d4270bc4090d46 0x376270cc65706c6 0x143418c4e1b9c12)) (q (w 0x387e20486aa9c3b 0x184c3a086cf07e5 0x281453a89eb1032 0x1b5a367ca2d11ca) (w 0x13642f78e2197ba 0x389627b85489c47 0x151a68dc9f11a35 0x11dc0044e2789ee))) (q (q (w 0x38ae52183889c53 0x155a716ca8b06f1 0xfe2717c509083a 0x1c943a64e319982) (w 0x85c392874a9c67 0x38d617a82fb1982 0xde271bc7210edd 0xc343c84e398f52)) (q (w 0x38f61af87509c77 0x1db271fc29b0ed9 0x85a720c217067a 0x14d43964e438766) (w 0x37842f7472d8e96 0xbcc10b4de189b2 0x34e2723c2f91c8b 0x187a724c5d30406))))))) (q (q (q (q (q (q (w 0x187e3d084111106 0x392e3bb87050f45 0x3372726c0a503d1 0x168a727c70f0e1a) (w 0x9c6944e5182da 0x395609989629ca7 0x25b272bc13303d5 0x174c4b84e598df2)) (q (w 0x3976284896c9cb7 0x170c4b883c31249 0x17046db4e5f8b82 0x36b66d685a29b6f) (w 0xa1c24885250651 0x6c60d881af046e 0x30f2143c05f1a1d 0x1bf44b643298ba6))) (q (q (w 0x157c25f85b88923 0xd444b744bf8a16 0x30f6096890c8a4b 0x29e62e08a791b31) (w 0x25bc55885791879 0x343e1d48970987b 0x3986323864919b9 0x258a731c271071d)) (q (w 0x49c098890d0ad6 0x399e3d28b909ccb 0x34ea734c45d12c9 0x1e7a69dc57906a2) (w 0xfba735c16f02e6 0x1d7a736c3490746 0x39be1d183ef0656 0x39c616482cf0f31)))) (q (q (q (w 0x25425c9cb930ab9 0x170c67b4e7384de 0xe4c1a383ee99ef 0xb24167820e9ceb) (w 0x39e60cd85b89cef 0x39ee1c58333071d 0xe2a687cd0f1249 0xafc11f4e7d8322)) (q (w 0x170c609423f8046 0x14d429586f8857f 0x3a0629585129cff 0x1dba741ce7f12d9) (w 0x13dc5754e858666 0xb8447a4e879c4e 0x16dc07e85b09d13 0x3a363b889709d17))) (q (q (w 0x3272747c3cf0edd 0x2a242d04c9d8a56 0x1dbc4b84e918c1e 0x3a5618a83869d27) (w 0x3a4e2dd85c91d25 0x164a74bcae5096d 0x31422c8c591080e 0x3dc4fe45939c12)) (q (w 0x27f60f383890716 0xd741fe4c5183ca 0xfea74cc2f91c13 0xfe2416c3f9105a) (w 0x325a74dc3c506ae 0xc5c1c44c9785e6 0x3a7e0c481ca9d3b 0xf141fc4ea18786))))) (q (q (q (q (w 0xf7c3c78a2c9d47 0x4360868e9e9d4b 0x27b616a863d13d9 0x3a7e0e680ef03a1) (w 0x36c12784530085 0x3aa64f589fa9d4f 0x158449e8d031219 0x184430581f30402)) (q (w 0x245218db89d57 0xc5438e86fa9b73 0x254415788de9d5b 0x2c2436084b90daa) (w 0x21cc43c896715c6 0x1e2c622860b0c7a 0x1d6a757c4cb0bee 0x23443688eb18e66))) (q (q (w 0xabc36a4eb3914e 0x23643608b0912a2 0x1ccc31e875b12ce 0x25b42848eaa855f) (w 0x315c458870514ea 0x11744b282af19c6 0x2b8c50284b50972 0x1e2c7578ab11d66)) (q (w 0x1a1426585f712de 0x2ad469e896c855f 0x18444b28875139e 0x30f449e81f31936) (w 0x2ac4759855d150e 0x17dc4b7878b0ac2 0xabc20686850996 0xaa422d866c855f)))) (q (q (q (w 0x1c3410788df1052 0x1d6c4a882cd0756 0x2ad436086d50ec2 0x21d44b388951612) (w 0x1924323887310f2 0xabc622860b0c7a 0x17dc4b7878b0d0a 0x168c4b242a98996)) (q (w 0x1d840d484ed0a12 0x29d455a86111d56 0x22a4558896d150e 0x311438288a71162) (w 0x17dc3c58c570da2 0x1ae44b3863d0996 0xabe4b782a912d2 0xeae0f480250ab9))) (q (q (w 0x24f40968c85159a 0x116e4a883e507c2 0x257c1fd8e4f1ac1 0x1b5c10282c705a2) (w 0x21cc45388d10c22 0x15d4486845b140a 0x1e2c2b08ab10af2 0x1af44a884cb0bee)) (q (w 0x25a435c89670c7a 0xabe157896f0552 0x1d04163834507f9 0x2c244f5895f0dae) (w 0x237c43c887713ea 0x259c31e82af0c16 0xaa44b486b90d7a 0x25bc3c585f70996)))))) (q (q (q (q (q (w 0xbec36c8e408553 0x337c1dc83fb07f2 0xe1c0cb8276855f 0xbec10b8331194a) (w 0x337c35883fb07f2 0x27ac5c086fa85a3 0x1694725886712da 0x66c4b2845d0b92)) (q (w 0x1ad44b08ca502ca 0x1ac4359862312d2 0x24941c882af12e2 0xbec1fe8345076e) (w 0x337c16883b3042e 0x21b4345810688b7 0x1be427685a10f56 0x11742e487a30e06))) (q (q (w 0x18c47a8bd512ca 0xc6c52180450132 0x79408b80f70042 0x243422d837f03ce) (w 0xbec1fe834506ba 0xedc1d98925042e 0x188c4b882d10722 0x337c157896112d2)) (q (w 0x41e35a86b10d66 0x11743d58ab310c5 0x18f44b386bf12c2 0x235c44a89eb0e82) (w 0x1de43428b8b11a2 0x1a4430f8e4e855f 0x23144ec8ab50ec2 0x258431e87411186)))) (q (q (q (w 0x25a435c86bb12ce 0xda44b5822d055e 0x257c4ae8abd020e 0xf941ee83e1127a) (w 0x25b43878779054a 0x41e19c896f0e0a 0x1adc4b482af12d5 0x25b408389510d7a)) (q (w 0x390a083c96f0e0a 0x3ec1c342af876a 0x2944b042d18716 0x116e26c84cb11ea) (w 0x23d230fc6b912d1 0x257a3d5c96b099e 0x8142b08c3d1b2a 0x1b5c570860b0c76))) (q (q (w 0x364445382c70f16 0x21cc570820512be 0x1b044a883e1140a 0x2b54548895d124a) (w 0x30f42b5890d0256 0x2582462c78b03ce 0x169422e88d78d7e 0x23143058873150e)) (q (w 0x187c3c581e702ca 0x5a42ff81da918b 0x2ace02f800891b3 0x1302570c2031245) (w 0x16d25c0c4270142 0x36d45d74c45955e 0x1f6441d4c57974e 0x358618d83889937))))) (q (q (q (q (w 0x36562ab8e530ab9 0x289a6dac7f7056d 0x2aca513cb9104b2 0x14cc2da4ab38042) (w 0x6540f54e418816 0x294c5394e438262 0x16dc2968dc894a7 0x351437c4dc98b72)) (q (w 0x1a343ae4d458e02 0x7a459481e69ca7 0x2b7e0988ade9653 0x1564755c4450859) (w 0x14243804eaf8abe 0x1be419b87009d67 0x9fc59a4eb58a12 0x3ad418c87009d6f))) (q (q (w 0x9b45cf4eb98a12 0x39062948e409d77 0x399e1708e671b31 0x109c5cc852b0ab9) (w 0xe3c1d9831a9d7b 0x4c40f24ebf8716 0x2dee56f8b7a9d83 0x1d2a592cb251229)) (q (w 0x6640f34ec38cbe 0x3b1e210840a9d8b 0x2c7c5518b7b1635 0x2a8c58d8adf1652) (w 0x86c59a4aa3963e 0x2f7430a4adf843a 0x12942f546159722 0xdfc58dc76f0eda)))) (q (q (q (w 0x9644b44b1f8df6 0x2dee45a86ec9653 0x25aa764c7f70565 0x111c2ae4ecb8d6a) (w 0x1d9c6d74ecd889e 0x15640128eaa9b5f 0x12943404eab8abe 0x7aa767c46f0b6e)) (q (w 0x16da768c19501f2 0xe22769c1870bc6 0x14b42db4d479a8e 0x145276acc750a2a) (w 0x111c2174ed78a5a 0x3b6e222842e9db3 0x40e0b58103035d 0x12641998c5b0d01))) (q (q (w 0x5ae34e876b0eda 0x1db42d4837d0d01 0x1da45b14c5b8ed6 0x1dbc1bf85b696c7) (w 0x316c339867516c6 0x113c64f874b149e 0x3fc0b5840b1b12 0x39fc38c86fb0df2)) (q (w 0x1a7c1e0876c82d7 0x2fa45278331042e 0x1be407f816b0e9a 0x21120b5c7190df6) (w 0x21420a81f3099a 0x24d4481894b1376 0x23c2422c99d1352 0x23ea5b1c0850126))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e5b189410102 0x1b5a62dc07b01b2 0xadc4f988a70996 0x25844af878f05aa) (w 0x3b7e20a84b89dbb 0x92462d863b1db9 0x316e227865f049e 0x1b5c26c84cb11f5)) (q (w 0x133c36b4ee197ae 0x24ec62d89509dc7 0x4ac2c74c5b92d6 0x39fc0f2844f0266) (w 0x3b9e4fa895e9dcb 0xfdc35d8ee518b5 0x9bc1c18a0706fa 0xc64124874704a6))) (q (q (w 0x3fc227865f0426 0x383a62dc6fb0df2 0x24f2707c78b0996 0x24c3eb4ee587ca) (w 0x2584707896a9dd3 0x7241fe83d89dd7 0x3bbe25284a91ddb 0x1e2c2658e970c25)) (q (w 0x126424e8eec9d2f 0x161c0898eef0d02 0x5ac767838b193e 0xc6412482110e8e) (w 0x1bec07f865f0426 0x1be473f844f0816 0x1a0422b8e969ddb 0x25844b58eeb0d06)))) (q (q (q (w 0x383c4b04eef80f6 0x56408b8845153a 0x12a44a8858f01b6 0x1a0449d89e70d06) (w 0x327c237819b0322 0xfdc35d86bd0ac2 0x3fc109831906fe 0x316c77687470df6)) (q (w 0x102c32f824f0492 0x18ec22786f91cfe 0x11cc0e881a29de3 0x1a0c3408499093a) (w 0x7a2239c6bb1dd6 0x154408984731dde 0x158477885870a12 0x3bb41bf86bb0c76))) (q (q (w 0x1bec07f82130632 0x113c2058c5b0cbe 0x168a239c6f91cfe 0x2a1c4b289710b82) (w 0x240a775c165114e 0x25647758ee10416 0x36a775c09d12be 0x3bac05a81a300e6)) (q (w 0x24f2775c05f0012 0x3bc64af8eef83f6 0x327c2a88eeb03d2 0x3fc73f84ed02d6) (w 0x23e2775c6fb0df2 0x2502779c93f03f2 0x7ec4a18947106a 0x56408b88451de6))))) (q (q (q (q (w 0x1a0c254858f01b6 0x66c0c8868113ce 0x11cc775846f0a12 0x18ec2b084ed12a2) (w 0xfdc77386bb049e 0x84c18c8eed06fe 0x197c12486fb01fe 0x102c62d86bd0e8e)) (q (w 0x2a8c37c8e7f089e 0x1a84135868088e7 0x11bc2c78363042e 0x293c2058331080a) (w 0x173c6bd46a181fe 0x1e2c26584011b1a 0x29ec439896b12e2 0x10542a3885b1552))) (q (q (w 0x259c4b089630ac2 0x142435084310d76 0x5ac36f86650b2e 0x1d2c5518e7f09da) (w 0x100637d86f908e6 0x25140f28b3903d1 0x20d648b8a3303ee 0x253c422c18503c9)) (q (w 0x170c490893903ee 0x182c30988350b82 0x32fa41ac78b0996 0xfca42dc3311ac6) (w 0x3b9c4af82d50412 0x2a1c2d1816510b6 0x20d443f88731046 0x24344b885c10f16)))) (q (q (q (w 0x25844b2896b12a2 0x1af459cca4f068a 0x327c2c385510d76 0x11cc3a58aa30802) (w 0x1be407f84ed02d6 0x100673f85610df6 0x25d44a081671255 0x252c0b3893488e7)) (q (w 0x174c3074c5b92fa 0x1a041098c7e997f 0x11bc250865f1b92 0x3fc35084e50e96) (w 0x1bec37c85090896 0x1ae420086bb1cfe 0x161c2b08b388d43 0x3b744b548c7918e))) (q (q (w 0xb41fb807b1dce 0x1d2c31d82430492 0x9ac10b8037118e 0x5ac7568a0706fa) (w 0x1af437d80ff09da 0x13a437c854f0aa2 0x128424b868104a6 0x39fc3508c9f09ca)) (q (w 0x1ae4200844b0d76 0x293c1098ec2805b 0xb44a840378632 0x100422586bd006e) (w 0x1bec37c80ff0d72 0x7ec779402d8d62 0x23cc770403781b6 0x1e344e54401931a)))))) (q (q (q (q (q (w 0x25644aa878309cb 0x7743e98b090802 0x24f4200caa3006e 0x1002350c95116c6) (w 0x17c1b080d516c6 0x45c1a28009026a 0x44c0e848c792a2 0x231c0018a370346)) (q (w 0x3b944a841a38bd2 0x231c0d1893c918f 0x65c6b741a38662 0x293c14f838b0346) (w 0x35409686a08347 0xed403183651dce 0x68c34082a308fe 0x1af431d834502d6))) (q (q (w 0x111c20384050d76 0x45c284844d08a6 0x1ac435c8baf1d9a 0xcc410b8a4f04d6) (w 0x1be407f8be90e9a 0x68e01687490df6 0xa5c3408c8b0715 0x11fa350c26b0536)) (q (w 0x68c150868100ba 0x101435d85090d42 0x9ac35886b9175e 0x1d341988217149e) (w 0x1bec37c80ff17d2 0x16bc1c541a3805a 0x9ac150829d0d02 0x1dfc4798b4e88ff)))) (q (q (q (w 0x251c4a08c7b0996 0x10044a1894b129e 0x45c01080d516c6 0x1a8626584b68803) (w 0x1006773840102b5 0x279c200812b02b5 0xd941df829712a2 0x11ec42d838b0012)) (q (w 0x18ec1a284570b5e 0x293c198821704d6 0xb544c1440181fe 0x216e36886d30996) (w 0x253c49f8bfd1245 0x22cc4118a1f03b6 0x216e5eb896b10b6 0xdc49f82051245))) (q (q (w 0x307201bca9d10b6 0xfec01b485b8f16 0x2d8a01bc951068a 0x254401b807b01aa) (w 0x5940cd8191118e 0x1a0c14f829b0716 0x327c23f84010d02 0x101c229844d0346)) (q (w 0x1af435d86b9175e 0x18ec10b826b0d62 0x2fa43a48a4f0662 0x3fc0b5802d0e9a) (w 0x1f72016c6fb0df2 0x1e743f5403796f2 0x2ab454b41a384be 0x29b212fc3e3157a))))) (q (q (q (q (w 0xa940f281e70256 0x113605681e88803 0x100454f847f8256 0x1fae0ca8ac68803) (w 0x97c49e84018802 0x2af41f089509287 0xb143608228953b 0x169443884b68453)) (q (w 0x117464948718ef2 0x1af435b896912d6 0x2af4492897114de 0xf2c1e487790eee) (w 0xa4423f8229054a 0x25941fd8a9d06ba 0x2a7412f8943127a 0xd741ab821707f6))) (q (q (w 0x250e3618bf884bf 0x254254ec3e312b9 0xf8454b8a9f85ce 0x296e52d825e9673) (w 0x258c36b84151109 0x1bdc4b3855f0c7a 0x25a434086b90c2e 0x22163bb845708ba)) (q (w 0x2d3e2dd85c91d19 0x21c40f480251109 0x2d244b084cf010a 0x4ac1c3831b169e) (w 0x61456a8965124a 0xb441c581650336 0x337c179896b11ea 0x2a5c4b7828f0536)))) (q (q (q (w 0x257452d88c712a2 0x97c16383f51672 0xe2a12fc36106ae 0x2a7449e4885832e) (w 0x2a761ef893c94b7 0x14b428b4b3992be 0x286425b4b798b56 0x2866267845d1722)) (q (w 0x1dc43b685390e55 0x1de43bb8a18983b 0x31fe12f8b389433 0x2d5212fc25f12bd) (w 0x27dc39f4b558152 0x133422e8c6e93ef 0x25ca637c7790eee 0xce41c34a35946a))) (q (q (w 0x324e18d83869917 0x144a746c3c11629 0x2dfc3954ec38a5a 0x129435b86aa96ff) (w 0x29443b7876d04ee 0x3b7635e896894a3 0x31fa770c2c3071d 0x29b40f34eeb83ca)) (q (w 0x31fc775812b024e 0x322a775c25f07ba 0x1b0c4b04c8b8662 0x91412082c49ddb) (w 0x257423f8ad48483 0x97c1ed8c7f13ea 0x2dfc394425f9dd6 0x133426c899c8e53))))))) (q (q (q (q (q (q (w 0x17042e1893893eb 0xafe3bb82be96ff 0x3bae4da8579122d 0x2b9a4a9c9531469) (w 0x28d63bc8777099a 0x1134573cc850011 0x28e651c895e9de7 0x99c00481331de5)) (q (w 0x2d5410b82e7058a 0x99e51c835906be 0x3f436086c31d5d 0x3bce098800503d6) (w 0x25a44b08c6f11e9 0x3aac07e81e498df 0x4c477980b10d82 0x103451a426784ce))) (q (q (w 0x7f42ac855f0ac2 0x79414380fd124a 0x1ec0518a6f11ea 0xa9400281310452) (w 0x8a401381e8850f 0x2434133828716aa 0xd7c10b82e704be 0x99c1608a3906b2)) (q (w 0x25441f0895c84cf 0x1a0c5a7426784ce 0x2a1c44a85a50cd2 0x18f426786d7114e) (w 0x25844b6845d0c32 0x1b0c5e0896912ce 0x25ac47a86bd0d82 0xfd417882ef067a)))) (q (q (q (w 0x8a44b28369058e 0x249403281990482 0x5945488a4f0012 0x7a40f381310266) (w 0x97c51c87790eee 0xf844a8826712de 0x99e57184b68453 0x79407e86c11d5d)) (q (w 0x2b453680b10262 0x2c61f089510452 0x8a63d088830c39 0x12da143c45d0969) (w 0x60476042c188ba 0x18762868eae896b 0x2cb4058c0b112b9 0x28d60c98ec09107))) (q (q (w 0x2c451a8b551105 0x3b0605681ea9107 0x174c6374ef38266 0x31be492896512e2) (w 0x1034662ccc510d1 0x17044b84ef58b42 0x28d45aa8b2c9def 0x3be60cd838a965b)) (q (w 0x85a77dc8831dcd 0x2146374efd86b2 0x7aa637c8f512c2 0x18e43624eff9902) (w 0xe1c37b802d1e03 0x14ac3a287470a2e 0x8fc012855f0aba 0x28d40998b4903d2))))) (q (q (q (q (w 0xa3c1c58ad51df2 0x33041da8cdf07f6 0x1d1e77d80b11106 0x26da6b0cb2b1ac1) (w 0x2dfe5bf892f0ba6 0x3c0e3bc877713ed 0x65c0f380610715 0x9dc35883029e0b)) (q (w 0xda2783c245051e 0x7a404e8f071916 0x91478280090266 0x220c12f83b907f6) (w 0x2c451a87471df6 0x97c6458b0c9e13 0x2c3605887471df6 0x220c5868f0707f5))) (q (q (w 0x7a404e80031df6 0x1ac46df4b0d8266 0x172408387a29b7f 0x291c492896f12e2) (w 0x15742b0852b12ca 0xe441a287770abe 0x940cd8185161a 0x1d1c09981e903ca)) (q (w 0x25aa586cf090162 0x31bc1548f078d62 0x25c44b289250b92 0x2b04486892503fa) (w 0x264055895111ea 0x18c5ea8f05076e 0x240cb81e503ce 0x1c0c08342a9946a)))) (q (q (q (w 0x25bc4b885c90f46 0xe441a28777124a 0xe3c154831a820f 0x1d1c77d825f1656) (w 0x65c0f380611e12 0x28d44418b0d0012 0x1de442b42a98162 0x1bfe37f896c8e8f)) (q (w 0x1d1c33e84ed09ee 0x24944b7856d1d26 0x45c4b18277121a 0x25940c281650f26) (w 0xd6459583870336 0x3b9c10a8331067a 0xe123d1c2a904be 0x2cba1c2c1e713fe))) (q (q (w 0x1c643b64857848a 0x27fe2038bae9107 0x259c35d883f12c1 0x1854462868f12d2) (w 0x1ddc2b584d91bc2 0x214555483f8ef2 0x23163bc8415099e 0x25a44b080851431)) (q (w 0x25c2555c6b90d7e 0x2d3c36f8883107e 0x3b9c1fd82c70636 0x78407a896512d6) (w 0xe1c0c2892503fa 0xbcc77c88f5070a 0x85c66f828f0536 0x24341fd824506d2)))))) (q (q (q (q (q (w 0x1e4c4b18ee70f46 0x25821c2c2a904be 0x10544b347a3882a 0x168c01884ee907f) (w 0x21043dd8ae9017e 0x12e422f84591092 0x25ac5a784cf10e2 0xb1c3bc82f50536)) (q (w 0x2b8c2204b0d83fa 0x132401886430972 0x33142d244418ef2 0x2bac2a344c98ef2) (w 0x132422f845909de 0x25bc749856d0882 0x2c3410b8cc1067a 0x97c4868779082a))) (q (q (w 0x25c2220c2450016 0x2aac588829b1106 0x97c359896b0606 0x23d412282c712a2) (w 0xd641478c928993 0x1f844464aab9982 0x1d0411a864d0442 0x219c3fb89eb056a)) (q (w 0x1b1c2d1840f10da 0xc0c74982531d0e 0x2c4419e8c8b0ada 0x13dc555836912de) (w 0x11044b384c912da 0xd1477387790eee 0x97c48682a912c6 0x2c0c9816512a2)))) (q (q (q (w 0x25940c2892515aa 0x91416388c70336 0x1ec04e896111ea 0xe141fd81e91692) (w 0x8d64638ad51dce 0x34406c84a300f1 0x25bc2b68106856b 0x8d41dc83b51982)) (q (w 0x3b9c0c2819b12ca 0x243446382a912c6 0xedc083423584be 0x33044b7856d0772) (w 0x8d40f28385076a 0x258c12f890d1dce 0x1bfa083c8c70552 0x16ec5de867f1c96))) (q (q (w 0x2d9c2dc838f194a 0x25bc2b6810712ca 0x32044b88cc101f2 0xe441dc83b50272) (w 0x79c3c983850042 0xd14773823503ca 0x243446382a912c6 0x18475f410784be)) (q (w 0x1aba11acee70012 0x18476786810d62 0x18c5c7430380c6 0x8451a8009046a) (w 0xda646381e503ce 0x1bdc21583031e01 0xe3c2db8c7515fe 0x18c0558793046a))))) (q (q (q (q (w 0xed4010800700c2 0xbec0f3823f048e 0xabc08383fd0492 0x27f477383b906d2) (w 0x329211ac8c703ca 0x320405980f91706 0xff417c82350012 0x79c01089fd055e)) (q (w 0x41c4638ee703ca 0xda61578ee6846b 0x3b9c17c86bb0165 0x27f465283fd06d2) (w 0x231c64081071dce 0x231a1c2c8c703ca 0x231a1c2c38503ce 0x840f3442b83ca))) (q (q (w 0x25ba215c8c70856 0x18f438184418e96 0x2c2455a86d70ebe 0x128e3bb887910ea) (w 0x299c48681fd0c21 0x24942e487790eee 0x25ac4638965099e 0x14f43a98ab08993)) (q (w 0x4e42b080ed02c6 0x128c264853f118a 0x133c4b486b912ce 0x23d44b085c91432) (w 0x45c0038951124a 0x92412383b70722 0x79c055807b12d6 0x25c41b482fb05f2)))) (q (q (q (w 0xff416383b30772 0x8d44b28ee7020e 0xfe4463842b070a 0x231c0f281071dce) (w 0x258c35c8eaa81db 0x116422f84ed09de 0x2f3c4b7423592c2 0x1d7c3818e4f070b)) (q (w 0x2a1c58488d10daa 0x1ddc11a85a310d2 0xb1c50c89690ef2 0x133c4388ee707fa) (w 0x1ec4b0896b11ea 0x259a11ac8c703d2 0x1046208842b8d72 0x1b5c38186470709))) (q (q (w 0x2b8c55a88a70ebe 0x8d420884b91082 0x172450c84cf12d2 0x1ddc49288f512c2) (w 0x3b9c1fe82c70ef2 0x231c0f4807b12d6 0x12e421b86d6846b 0x1edc3dc8ae31162)) (q (w 0x1de43bb8031017e 0x2d2411a4031899e 0x25c40058965118e 0x40c0fe88f4846b) (w 0x21b42b287cb17ee 0x116427785a30e8e 0x24342e4887108be 0x25c40058779124a)))))))) (q (q (q (q (q (q (q (w 0x4cc4b1812b022e 0xbec17c8965046a 0xee41b4822d07fa 0x6140cd83911dce) (w 0x64c004810702ca 0x40e46380ed032e 0x25441c2c08511e9 0xda41fe82f90206)) (q (w 0x25ac26781071dce 0xff417c88f505f6 0x40e7738369020e 0x249448681fd0061) (w 0xb1c0818951010a 0xbec11a812b12d6 0x66c1c883b9045a 0x64c0048165030a))) (q (q (w 0x23d446380ed032e 0xda408383fd05f2 0x1afc31140319dce 0x13dc4b686bb0e02) (w 0x25841bf874709da 0x258c49285c90062 0x8b411a81170266 0x2417c81650722)) (q (w 0xda417d81970326 0x41c1fe8971030a 0x66c4b28ee70772 0x258c2b588c701da) (w 0xe4411682350266 0x240cd82f902ca 0x231c0c281970326 0x41c1fe82fb01da)))) (q (q (q (w 0x243477383b906d2 0xbec17c82350256 0x6140b2810707fa 0x66c0cb81930012) (w 0x3b9c1dc8391118e 0xfe41b4822d01da 0xfe2018cee7020e 0xaf464540ed8766)) (q (w 0x41e25286aa8207 0x8d6018847f1219 0xdac4868c7f156d 0xda659c8031054a) (w 0x2a45664235846a 0x104456a81e68823 0x8d4486836b0062 0x2d540f3423586d2))) (q (q (w 0x10460c283698062 0x274a251c70112d9 0x11742d2886914f6 0x25ac4b38961082a) (w 0x1de435b86c10d86 0x66c4b286bd12d2 0xc40b28b2d12c6 0x24940cd89650b86)) (q (w 0x32aa1b4c3690822 0x64c0f344118e06 0x64c77044c986d2 0x132601884c906d2) (w 0x15960038b5f1631 0xda40c98c770991 0x13261af83fc86d3 0x3882326c31712d9))))) (q (q (q (q (w 0x3784519870d1cc2 0x1abe0fe84d91c92 0x41e3b681070edd 0xc4152836b156d) (w 0xc237fc3691672 0xecc1fd86ff0206 0x25aa081c3691672 0x1d0473086ff8d6e)) (q (w 0x21dc55a89eb0ec2 0x183c386870f10ea 0x1ddc2bc85d31e06 0x13240f6896f0ef2) (w 0xe441db82af124a 0x8d4018834507f6 0xdac55b83691672 0xda459c8031054a))) (q (q (w 0x25c41dc83fa846b 0x2afc1b48b39046a 0xda459c80310206 0x156461f81348063) (w 0xda4018893c8207 0x8d604f82c48063 0x17aa111c2ed0446 0x14e4682849f155e)) (q (w 0x1d34227824285db 0x123446042438e96 0x1b441428237064e 0x1dfc369875d0eb6) (w 0x10fc006803286d3 0x343d7820e801b 0xce05e80bf0502 0xa06273840509d1)))) (q (q (q (w 0x1842273c41518d9 0x18f436944e98996 0x56a3d7c2d50e8f 0xf0c73e4841807a) (w 0xc84071830e90cf 0x22361dc83f690e3 0xbb63b682ed0ee1 0x198636e86b30cc1)) (q (w 0x230639283bd0ed9 0x2232462c2450db9 0x11742d249fd86be 0x138e271840a9433) (w 0x10b2555c1910b69 0x2ade28b8d13000a 0x2b363bf868519c1 0x3a02575caa31b6d))) (q (q (w 0x9643354aff9b12 0x2d3e2e08944961b 0x5aa5afc0ff0631 0x1e1c4e64b838c42) (w 0x28443bd4bcf8f02 0x97c0ae4a118c32 0x25bc2b6890c97ab 0x3364556821698db)) (q (w 0xff2637c35f06b2 0x1d343a883f91ba6 0x15842b589630162 0xdac1ed895f14b6) (w 0x2c42bc896e8163 0x15e448a40b1921a 0x1bd407f831c922b 0x24544d5431d866e)))))) (q (q (q (q (q (w 0x11744e2491598da 0x244c2b589949357 0x31fe45386d098ef 0x324e2ab84471895) (w 0xd045ea874d1879 0xfe42b08217067e 0x97c1fe82e705d6 0xf841b589511472)) (q (w 0x2c61f1893d0162 0x1d4219fc36107f1 0x2dfa5eac557088e 0x1dea652c5bb0b6a) (w 0xada655c78b14f6 0x1dec23387f300aa 0x182c56185c11072 0x1b543478a0b1b1a))) (q (q (w 0x12e42078a1b0f16 0x1e2c2fb8cab096e 0xd8461840558996 0x32ae1378c0888cf) (w 0x33164b584cb12c1 0x2492670c05d00f1 0x5bc56f4d8d82ce 0x374e08781629b6f)) (q (w 0x2582725c09312c1 0x10242c74e87870a 0x154464e4e93880a 0x36be29c8dae993b) (w 0x325bcc0fd16f1 0x1e0c6cc400d8466 0x21ee2ff887a8467 0x4325c8c77f1721)))) (q (q (q (w 0x1df46f3410d8776 0x2e2e3bf8b8a9b33 0x33526f3c5fb1c49 0x2d5452d4e258256) (w 0x21962fe88649d9f 0x33ca426c5fd1099 0x18146434cf38bfe 0x28ee2ff8a3a990f)) (q (w 0x361a6aec5fd1ab9 0x1df47364d878c06 0x39d61ed8e749cdb 0x383a752c5f91d49) (w 0x1e2c2744e0f8bee 0x1ebe3c287ae89d3 0x2f52685c78f1a15 0x1e2c6714bd58b06))) (q (q (w 0x23a62fe88e899c7 0x399a67bc3db19ed 0x6542b24e678f1a 0x250e35e89428acb) (w 0x2eea509c7851425 0x1df45044bbb8006 0x22be2fe88ae9413 0x2c7246fc78b11bd)) (q (w 0x17cc53c4b1d8f06 0x34ee3c38d3a94f3 0x39ba6f0c78b1bc1 0x1e047244e6f8f06) (w 0x1fbe1ee87ee9c93 0x18521edc3db1ab5 0x17c18146158efe 0x31a63c38c688607))))) (q (q (q (q (w 0x27b2301c603191d 0x1e3c62049ed87ba 0x20de30288369883 0x20d25d4c77f1751) (w 0x181469648358bee 0x2d400180b6991f 0x4dc002813a816b 0x4de3c58c16816f)) (q (w 0x389a09dc3e31475 0x17dc35043e38bf6 0x13a62fb84e88d43 0x368a51dc7851a79) (w 0x17cc67b4c178bbe 0x34b62fb8e9699ef 0x237a69ec0071d75 0x17f45f948df8bee))) (q (q (w 0x297e3c08a5e97e7 0x34ea53cc78f14f1 0x1e0c1ed4d3b8412 0x2e862ef8ba087b7) (w 0x289a4f6c78d13d9 0x1e146984a278efe 0x356e1cb89e29a63 0x12e26d1c2950d55)) (q (w 0x17d420a84cd010a 0x1e5c3d980969c4f 0x1ece5888dcc812f 0x16b603385ad0905) (w 0x1bea6e6c1f31271 0x1f0a74bcc430e5e 0xea458e47c38042 0x36642ea8cdc963b)))) (q (q (q (w 0x3aee1e3892512e2 0x1054770c6c112cd 0xfe41758cd89df7 0x2434492825f07fa) (w 0x1ddc30982070406 0x23d451c80b10ef2 0x296c1f089510146 0x1a144b84f0186d6)) (q (w 0x3c264398f009e07 0x1a141638cb50eb9 0x25bc38c89711722 0x25a437d870313f6) (w 0x1af4599814312ce 0x1ddc35b896b0d82 0x229c1f089510162 0x79c07a88d11186))) (q (q (w 0xdac52d8a3903d2 0xf1475d4cb59e12 0x25c275dc31f0722 0xcf439f876d0e0a) (w 0x192475d83f9068a 0x28e405887770c8e 0xb1275dc68306d6 0x1e4c01386bd04f2)) (q (w 0xfec12f82a90272 0x7a40f380f507fa 0x3c2e52d8a3904f3 0xd643a5872512e1) (w 0x3aec4b4896f1722 0x25b446888c30d7a 0xbac10b86d5196a 0xb1c36b863b05ce))))))) (q (q (q (q (q (q (w 0x3c2435b896b1e16 0xdac51c83e112a2 0x1f7a65ac8a70eee 0x4243de879b0c96) (w 0xafc0d780df0a3e 0xbc44b580b102da 0xb9c1758217063e 0x28e417788f50406)) (q (w 0x37e1f0895106d6 0x1b5c06f840112c9 0x21fc43c87cb1612 0x174c348868f0c26) (w 0x25c4724820314be 0xe4466c83c7124a 0x1ddc09f825f07f2 0xb1c52d80b10ef2))) (q (q (w 0xbc44b582ef11ea 0x254417382eb042e 0x37e1b58a3907c2 0x24944b886af0881) (w 0xfd466c8341078e 0x85c18f87770722 0xb1c48682e705d6 0xbbc47a87790162)) (q (w 0xf844a882f112d6 0x25c2084c36b1472 0x192439f8e4f0eda 0xcf41ac896f0c8e) (w 0x18ec08483f9068a 0x1a0c58489eb0dae 0x28cc6f0887910ee 0x85c06f890d040e)))) (q (q (q (w 0xb9c17588f512d6 0x1ddc16382ef05e2 0x254451c80b10ef2 0x28e413c836b07c2) (w 0xdac52d83e112a2 0xaa477d89628163 0x254425c8a3907fa 0x32d4571877900f6)) (q (w 0xdac52d83e114de 0xa3459a41098162 0x2f4017823d0092 0x1b5c18f8207017e) (w 0x25ac10b890d0daa 0xbc417382eb01be 0x1eec5848109058e 0x37447a887f10f2))) (q (q (w 0x3b3c0518f01096e 0x1ddc058807b14de 0xdac52d8a390ef2 0x32d457183e112a2) (w 0x1262dd85b4805f 0x2542058c6c112a1 0xa2c54940df8d7a 0x6be31e896a8213)) (q (w 0x1eaa11ec6190c5d 0x258478582ef05e2 0xf844a88a390d86 0x1bfa12fc02f06d6) (w 0x29bc05188f5099e 0x296c4a8802f04be 0x241a017c3e106d6 0x24aa12fc9a1099a))))) (q (q (q (q (w 0x157213cc8ef099a 0x2ad45c5428d885a 0x210c25c42bf90ea 0x1f6c403835487c3) (w 0x10060c181e687eb 0x193a220c04f0f39 0x28c0f446499126 0x193e22e85a68c97)) (q (w 0x352357c45d0cdd 0x3d41c440a7814e 0xd4e1a98a928e7f 0x1dc23bbc8990cdd) (w 0x1ca444547798d4a 0x1adc46347298d4a 0xeb61d6820e8f57 0x271a3deca21017d))) (q (q (w 0x204a3e5c9cb0e0a 0xc452d47df8fbe 0x204e382896e900f 0x210e1af82eb07ed) (w 0x14e462b488b842e 0x226631e873c9127 0x1be24e3c4d911e9 0x142461f4a218a12)) (q (w 0xafe15f84e89467 0x16da51cc11b0f3d 0xecc6954a5b8322 0x29be1fc83fd076a) (w 0x1d3262bc47b18e9 0x2cf45c8485590aa 0x37ac4184b3d9716 0x157c2228b94996b)))) (q (q (q (w 0x387c3954d2b8ab2 0xcf4395c107183a 0x1c8c299874c9c3f 0x3aee20f84c09c93) (w 0x16e2767c2d711e1 0x13b40244efb88ae 0x1df44698d988093 0x168c208875e91a7)) (q (w 0x281443588d10823 0x10544a04f01945a 0x32ee5028cba9e13 0x1d2c77e835f0e95) (w 0x1940348b8e9dfb 0x3c361b2874c9e17 0x2c9629f81331649 0x24ba787c8d50df9))) (q (q (w 0x1b6c71a4f1182ce 0x1d2a36dca7f07ee 0x18644d74e358e32 0x3c56017895c9e27) (w 0x1322788c1771e21 0x1b6e36d8f1785f6 0x1db278cc3b9070d 0x330436d4f1b8772)) (q (w 0x2e965d28c3e8db7 0x1b6a78ec6b712a1 0x2ca44ae46db95fa 0x3c7e3c387a69653) (w 0x3c86101820111d9 0x7440e5805900ed 0x3c8e3c38a0c80ef 0x3c960b681771245)))))) (q (q (q (q (q (w 0x258a493c169124d 0x24f4793c90d023a 0x25a416089609e53 0x15e43c3860a8583) (w 0xadc53e84b69e57 0x1a0c22b866c94fb 0x3b2676487dc9e5b 0x16d2797c0e90ddd)) (q (w 0x3cc628485291a56 0x3cce223844f139d 0x110e221844b139d 0x3dc00484771925) (w 0x28cc4e786fd0c6a 0x102c6f7853917c6 0x14a47988b8f1e66 0x280a79ac5090b6a))) (q (q (w 0x31e2501c4e90126 0x1dfc3bd4c798c0a 0xbc61b4f37805e 0x2d1e5a38558986f) (w 0x79279cc3151a3d 0xb541f84f3b8042 0x3cfe32b8e3c9e7b 0x26327a0c7031b01)) (q (w 0x25a2479cb8911e6 0x9141804b89947a 0x1e343c489c89e87 0x3d1e3428b0c9e8b) (w 0x35c06982470601 0x3d2617783fa8603 0x1a0460b86bd1b15 0x2ccc33e8276982f)))) (q (q (q (w 0x3d2e17983fa9b17 0x1e62716ce2d0b49 0x172c4144f4d8d22 0x342e1a88d0a9e9f) (w 0x22fa648c3a31921 0x36943d34f519bd6 0x173c2e588309b4b 0xcac7a887129ea7)) (q (w 0x382e3818e0a9ea3 0x3d3a60fc575183d 0x1fac0044f4f8b9e 0x1c1438782289eab) (w 0x192611d86488e1f 0xacc15b80110441 0x3ac6758860a8443 0x71a7abc1890011))) (q (q (w 0x1f841104f5980de 0x28c0f342218f32 0x3d6e5b4866a8fc3 0x33727aec5c10c21) (w 0x227afc56f0aea 0x60c5e24f619c4a 0x3d960b987909ec7 0x3cda349c7d90d25)) (q (w 0x1f723ecc6851eb6 0x7ec6614e399c72 0xb847714cc38bf2 0x3d9e257862c9dc7) (w 0x310e3808c430a25 0x199e3b086670b49 0x104655a8ae90821 0x3d763bf84d91eb9))))) (q (q (q (q (w 0x219265ac4d11969 0x170c7284f698f8e 0x3db628f87169ed7 0x1d227b7c7190edd) (w 0x1e1444c4f718ec6 0xbc2e187a69133 0x18c421b86509ee7 0x5bc7b24f758c5e)) (q (w 0x3dde2ba860a9ecb 0xada7bcc35907f1 0x96401b4f7b858e 0x3db43774037805e) (w 0x1c243754f6d8dd6 0x3df6440820f0c36 0x3dfe04680870f39 0x10427c0c3c70631))) (q (q (w 0x5dc55285c102ee 0x117443d4411805e 0x100c430857c954b 0x138627084e28afb) (w 0x37b2271c25906e9 0xbc1bc837501ce 0xcf419c876c90c3 0x38d42278c649bdb)) (q (w 0x113c6824c659596 0x3e0e5658e351ede 0x1cf43a085230e29 0x341e68386968e2b) (w 0x13027c2c48b0d2d 0x225c3374f8788ae 0xf6a7c4c6191856 0x24c09d4f8b85aa)))) (q (q (q (w 0x3e3e0178a049f1b 0x261a7c8c07103a1 0x26d27c9c993105e 0x27a27cac9cd0b82) (w 0x184c1c5887f0722 0x35561368d5493d3 0x18442b484cd133d 0x290c4b64f978c1e)) (q (w 0xe3c14883d89f33 0x1f140bf43d98712 0x196c4b5417f8f2e 0xb4c47a4f9b842e) (w 0x3e7e20684c09f3b 0xeba7d0c2dd07e5 0x17043af43af8fbe 0x3e8e1d4892a8fbf))) (q (q (w 0xb637a86f70059 0x3e96205865d0ea1 0x25c27d3c45d12d1 0x15a44824fa98f02) (w 0x38427cbcf970c1e 0x38427d5c93704f2 0x3eac2e989cd04be 0x114c0204e119f2e)) (q (w 0x23ec26589028083 0xc544b649f593ea 0x3eae26689969f2f 0x1d2c299844f0b1d) (w 0x170465d4fad8e9a 0x392e725893c9977 0x772292c5251219 0xb544f14faf8126)))))))))) (q (q (q (q (q (w 0x1c941ad874c9f63 0x3ed638c8c9e9f67 0x150643585410b45 0x3ede38c8be9042d) (w 0x1f0250dca1b0dad 0x83a092c1250f2a 0xfc41a78349074a 0x25aa3e0c2d51452)) (q (w 0x15046594fb989b2 0x15222a0cbef145a 0x2fbc659885d0b36 0x2b4c13b459b945a) (w 0x15845f44ad3870e 0xb4c04287ee9f77 0x1de61e087789f7b 0x349a7dfcf9d07e1))) (q (q (w 0x313a33cc0690cf2 0x21447c4c4f85aa 0x2f742744d279306 0x14f408a4fc1989e) (w 0x388427440ef81de 0x170447e41158996 0x2d3c4a7453d920e 0x24d40b489b2969f)) (q (w 0x13a453b8a289f87 0x3f1e3c8889c9f8b 0x39da2adc42d0ab5 0x3da446c4fc99052) (w 0x17442e688309ed3 0x3f3650f88d89f97 0x32ca2a0c1770a81 0x1e847e54fcf82ee)))) (q (q (q (w 0x3f461a783490592 0x24aa7e9c305186d 0xde27eac99702da 0x20844078a730556) (w 0x3f6632987509faf 0x1dc27edc171104d 0x1f5446c4fdd8d32 0x1d7c24788a09fbf)) (q (w 0x121c2d248a18eb6 0x16fc61587a715d2 0x3f8e03881cc9fc3 0x3d4a7f2c10b0011) (w 0x20bc4b84fe79922 0x3fae0bb895c9fd3 0x1d427f1c3d11fc5 0x72a7f6c40b0cb2))) (q (q (w 0x270a7f7c10f079e 0xf44441495b92b6 0x3fc610b83d18d3e 0x3ec27f9c06f01a5) (w 0x1f140be4fb18f1a 0x24ca0bec0e90f2e 0x129c06947c588ba 0x81410588ee9feb)) (q (w 0x3dde2638f769fef 0x3fe61ad871d0e99 0x3fee299853b02b5 0x1e727fec3150711) (w 0x1a144ce4fff809a 0x27540e450019336 0x40161028924a007 0x401e1b186570e95))))) (q (q (q (q (w 0x356a804c2051255 0x26c2805c78f040a 0x722806c9c50b82 0x1e72807c3d5053a) (w 0x3e920bdc17902f6 0x334c3284fa58ff6 0x404627888268ca3 0x3182809c1f31251)) (q (w 0x170c4944c6184b2 0x21962e18864a02b 0x1dde12c877710f5 0x13dc6f381d50b45) (w 0x5d423185a683ab 0x2a3e547875aa02f 0x21b2394c3cb0e51 0x24c43281f31f9a))) (q (q (w 0x40663908c2e9f9b 0x406e49e81f91205 0x40762e18a8111b1 0x407e0f981f911dd) (w 0x20b674c8a7f1059 0x408610a83c7020d 0x1bea767cecf1295 0x1e044e543418682)) (q (w 0x9644e050238f16 0x2a5c618502592fa 0x25c45c88968a04f 0x2b8447850299612) (w 0xb5c47d4ae1a03e 0xc478a501f933a 0x25040fc88faa057 0x23bc80e88fca05b)))) (q (q (q (w 0x40be1da8f4aa03b 0x2632818cfad0edd 0x2442819c91d0412 0x242a81ac1fb03ee) (w 0x166a81bc1fb0412 0x24222cdc56b023a 0x248a81cc1f703e6 0x40e681c890b0402)) (q (w 0x40ee4898579133d 0x1334482857911d9 0x40f630786112076 0x50650f87bb0281) (w 0x3c84484820711dd 0x3d2e1e58f4a9e43 0x40fe49085791399 0x2682820c5d3126d))) (w 0x24d2821c92b0ba6 0x26b2822c9cb0ba6 0x2732490c9210ad6 0x1041a082)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(21,118211594215559),(22,1121529913650340019),(23,516155),(24,1531967),(25,3033022500816123363345640462213086264139325454),(27,38689574254271261716135983),(31,954875282531164297),(32,1049431081818857606),(33,62871522110316104501043340),(36,120406858768467),(42,20771479608894411059501318760839897102),(59,66498447197157976588845200),(75,23575750664013640577925126),(83,62871780364736984255660168),(88,1892398),(90,927837191354318991),(91,117658348617879),(111,1925166),(118,106115422945461),(119,1103480875222524053),(129,7969961829221736317074),(131,9335151511563211866284),(132,32946327979816186408239144),(134,990894734506696851),(138,38689795660253736032665632),(146,3172948079714691530758),(155,1657386792527913033),(157,10551947470165694996494),(160,589384679741348435351477003970130569469966),(161,106115355795602),(162,15436898479),(181,1139547611231772898),(189,1824007880823758854),(190,25087350714439489479065606),(191,27202970889757340920266758),(197,120407060603014),(209,17531121683048928624328710),(215,131949516365927),(216,386576056749472643801173466243810168381466),(234,57496047686536682561383837842467463199),(263,222104838832168),(272,6125540258811087567217190901202984),(273,788223404620783751),(275,616564265785070719723181252782),(276,4206317070397085155368),(281,11806479192865622065184),(282,6494042137350181625991),(286,13208386729564038815782),(287,11879637135),(288,833262149740863630),(289,9187577558973266985127),(294,1049444828667314345),(303,1135020365459718225),(307,15237433987234829778958),(316,927827294809628700),(320,131955422773392),(323,100949253964441708053258310),(326,69521204589668203077222534),(340,118209916428351),(343,106115557187752),(346,53199082445646305766228104),(351,37783101309053563033845792),(352,100953939941841238550511630),(360,103366643761299),(369,33851841631294956146851856),(374,1139540462124204220),(379,132503232192657),(384,594274090083935937876026572940),(385,76170997623370205348618379),(398,134704335896755),(404,2596457942690238840002795830247453),(407,126034796609696959604080660),(415,136902151209113),(416,1094498966950027442),(425,299606879753503323454850826265),(436,63145794036037720617211347521329856569),(450,79170139185167),(469,972895727683551367),(470,14905532195049333653533),(471,37478951172067865624117276),(488,9335174031210683146397),(491,9298010295746184970396),(492,76169411027718040785748122),(493,4612109392530448449568),(496,13245185627274198171662),(497,12618090910408166268998),(506,2361439975203838165016),(512,87421711663243),(513,216059672625224),(520,69292378558581835830655951012748550175),(533,1925222),(544,1823999081979174918),(545,1094495120404390089),(550,96217938968711),(557,87420771901521),(563,1121502422637977753),(569,7600896314770914394139),(575,96217938993287),(576,70730278001249820706291850),(584,134154512908402),(586,1020100375767538236669171064861),(593,124258908258418),(602,118208171581587),(607,66196621656182437750923407),(612,136902151110825),(622,116562259992721),(624,132505379938449),(625,94904624722236330264117295),(626,1135039056150757441),(627,7302553858654636807933867944697928),(628,1585329197416046624),(629,131955691233424),(631,27506272503542194532073478),(633,6494033123002691993736),(638,916177787583101432530488442964),(639,34457559077345613054541842),(658,136349642924089),(660,120410617782426),(670,1135026962529230864),(672,2596381189803451016162071757979679),(685,569517707998579937309006938246),(690,1053962723153666195),(702,36271058496239748084465688),(712,136354006220952),(713,62476312257366017395436919340032163912),(717,316941063171517562829509222425),(726,1053963822531436699),(748,37480131907821365445066780),(750,121510733349021),(758,138553297944732),(759,12987016786332369551377),(769,1012721393541556220450100592650),(778,309519165923766793322409361440),(782,73450730012249808406995078),(783,1892458),(804,36271648864101102483046444),(805,96217938968721),(806,102816350888050),(807,104576031423285595711594522),(808,297139463225581012236298698758),(816,74962293209714411527602344),(819,517286689427102108695301729244003095109658),(828,130305953980587),(841,33853944816841031007174696),(842,37480722275689318188646449),(848,1504264403250921486),(855,13355924648408021327914),(871,2596448044912543664643410831540256),(877,139104932995265),(882,517286693199637728055689100903967705489437),(895,1433712),(903,37783396502000237560561704),(906,7627107077052457967525339045756980),(916,76473708765689469166059693),(917,626472622208523650349258932396),(918,76171514204269013099806900),(927,846779546229465235),(931,111225898316026438285582384),(953,76473708738656327737770163),(955,264948790484262715057731133471),(956,1139543211641364653),(957,233105055793214),(968,213856219643910),(969,117657945956491),(970,216055242899462),(971,218254266155014),(972,213308745809960),(973,220457719136328),(974,222652312666118),(975,224851335921670),(976,224853617901608),(977,113256610586695),(978,3023169),(979,4722789871817522135072),(980,3547451),(981,16174530623),(983,111225640025577860217970735),(984,3350797),(985,9150454358104169881752),(986,3318031),(988,3514641),(989,3547409),(990,111526358554691710335696904),(991,3186967),(992,67132504475160644348535541293432176669),(993,118211594018951),(994,8633778838071021232156),(995,2842911),(996,3514653),(997,9298249016208954138736),(998,3383583),(999,38690090862203211029659704),(1002,3514655),(1003,38689094494794762149871630),(1004,37783101309056862575353898),(1005,216057524879400),(1006,237503102304318),(1007,14020102025498824761404),(1008,96217939001489),(1009,990912328437547147),(1010,3186987),(1012,218258695880776),(1013,120407194804371),(1014,3350827),(1015,316932297315451575566866841614),(1017,3481903),(1019,3547439),(1021,9335174029561080512725),(1022,3186995),(1025,3350835),(1026,3285329),(1027,1294399),(1029,3383611),(1030,3416379),(1032,7600923318221502128187),(1033,136347831410803),(1035,136355885244595),(1037,3121473),(1041,3547457),(1042,3318087),(1043,3099395317538511470598),(1044,222656742391880),(1045,94905289007684416478355482),(1046,139101174177937),(1047,562999987106463776),(1048,224306009833544),(1050,7140032168158544756798453321498703),(1051,2596373760651725951946609912168479),(1052,3187019),(1055,126449676312647),(1056,7969898747490334834833),(1057,1121502422705234089),(1058,102815008792726),(1059,3514703),(1062,100949254004974105169363023),(1063,186372858675272),(1065,626472924476854018960980017339),(1066,940909693458982192140555878460),(1067,101716906614955),(1068,121508115734677),(1069,1657386792527921231),(1070,3514711),(1072,777460801270952862130324717608),(1073,13356005721448725102666),(1074,12765628834200219279389),(1075,1139531114798727325),(1077,3514715),(1079,1040449725516685447),(1080,1378133375638200343),(1085,12765561280205473407007),(1086,106115489955993),(1089,1139547611231781052),(1090,846779545692659851),(1091,38689094629935189986885658),(1092,3481959),(1093,9187347846801613250732),(1094,1139516821147680944),(1097,5111783788315420822729688700616904),(1098,3383659),(1099,3416427),(1100,13872496542763753201720),(1104,63140926257732844179407098236942032968),(1106,792320313167227029267520159773),(1109,3088753),(1110,435603470956614993224499058610609563566112),(1111,32342381650910976496230442),(1114,3416435),(1115,3449203),(1120,1139547610761617589),(1122,8892393620597372297385),(1123,11678236735),(1124,3449191),(1126,36573880323514957748928556),(1127,1053937981860438171),(1129,37783396492988639789695036),(1130,1053958323832209555),(1131,1892430),(1132,86441553689108172293513230),(1135,508957341333971006),(1136,1058466873409683661),(1137,38690238436163497690366014),(1138,230906032537662),(1139,176480206962750),(1140,316947410474810426097557692478),(1141,517286690623895503302918893763445859770450),(1145,8855301942176215605295),(1151,1080990364070625361),(1162,136353804386393),(1168,1135024764043100249),(1171,6862891406993494630427),(1181,105564794503231),(1185,990912328639283375),(1193,105565599940671),(1194,2596381181641910286021285139103758),(1196,1080959577744744497),(1197,9150639005139001606187),(1223,8929206021953145167936),(1237,9298212923638247186507),(1251,9664602193),(1255,1094495120471548102),(1256,1504246261309063238),(1257,1504264403250921542),(1258,14832836817),(1259,91276186993368266130579473),(1260,3383655),(1261,2596381181642057859973874815516686),(1262,126451958292585),(1263,1117019161626460249),(1264,8486186887577791701081),(1265,38689094508322055652769824),(1266,1117024659184681049),(1267,116560246309013),(1268,254559459675580420158321463121711418703904),(1269,3449209),(1270,299615645461891771489036132384),(1271,1094492921112117382),(1272,119311441690777),(1273,3383599),(1274,131955220938833),(1275,316949224343168706955740381216),(1276,1585315452715278367),(1277,13872496542763753201752),(1278,9335174003719671251113),(1279,9187577558973267247317),(1280,2892063),(1281,2292145045748233125346855126032406),(1282,227057741840446),(1283,8966176068551625236614),(1284,37783396492988639521259576),(1285,194072393007166),(1286,4722789869618498879520),(1287,1080950781651853342),(1288,316947410622438425180156444710),(1289,36574286196931022201487422),(1290,1058466323519676623),(1291,119311240405195),(1292,104576031423286146071388186),(1293,38689795660254835611516976),(1294,13023977843319485694008),(1295,3547423),(1296,1099011914909573335),(1297,37480722275684918531293224),(1298,747772610141253106745984901134),(1299,2535581007247054731934273276076046),(1300,792320314938127972791786790944),(1301,1080983767806247005),(1302,235304079048766),(1303,91579599102934788543299598),(1304,8855139778499468304443),(1305,1094495120471548039),(1306,118210050646163),(1307,968386083359498375),(1308,15089576277628300705802),(1309,114852565094406983399596124),(1310,91277847263391892245962766),(1311,911162559004888571988586995760),(1312,8356652372349618029015633177739296),(1313,1094477525801844870),(1314,4206091864026900660242),(1315,1135043461982617785),(1316,14020088512500382261301),(1317,13577348635934796931113),(1318,118211527385238),(1319,102266997989522),(1320,9335151508261589835914),(1321,2596309380213084992755351517659162),(1322,37781330205429911647502367),(1323,1121523864993988761),(1324,1139547611231568050),(1325,990912328102273181),(1326,842269349062525062),(1327,37782916783059432370339869),(1328,1139513522008596634),(1329,118208171548814),(1330,118208171557017),(1331,87421510426710),(1332,6457076582811758673998),(1333,113811198828698),(1334,716152614698401838),(1335,106115422945425),(1336,7933005262641651941512),(1337,96718788228420168709439520),(1338,3514721),(1339,2892097),(1340,37782289530702285125320736),(1341,3481935),(1342,1906744597028558015456429025345550),(1343,139101174472872),(1344,10589007610744807227424),(1345,842259452384133254),(1346,102814874558598),(1347,3383643),(1348,2892123),(1349,2842939),(1350,119859653386330),(1351,12802616916633994494044),(1352,87421711769734),(1353,3099395317540793450536),(1354,139102986444973),(1355,106115288629401),(1356,1139531116141191322),(1357,932332543839166598),(1358,10603733055),(1359,106114751766574),(1360,299616551602750575809202159648),(1361,95),(1362,104576031414278396255363103),(1363,3449175),(1364,3383639),(1365,990912328639144093),(1366,106115489980589),(1367,139103053766856),(1368,16644751449),(1369,85222285787279),(1370,3416445),(1371,4908912642396202648349303235002568),(1372,113810125045899),(1373,113812004135051),(1374,869298644347723834),(1375,106114953126063),(1376,842260551291682894),(1377,213310893555784),(1378,96217939001483),(1379,87421510426771),(1380,102815008759955),(1381,1139547611231617208),(1382,37783101309060161110409278),(1383,869297544769192109),(1384,1139516821147631770),(1385,8633923006042299809964),(1386,102815008776326),(1387,106692426240241958979502112),(1388,986391133402873998),(1389,842269348257251467),(1390,1139547611231699122),(1391,31131758528153741401669642),(1392,86871888756769),(1393,3383631),(1394,2892111),(1395,87421241933958),(1396,3416411),(1397,309512516130661026575986065440),(1398,136352327803005),(1399,1139547611231748312),(1400,136352327802993),(1401,2744607),(1402,16644571265),(1403,2031745),(1404,1572993),(1405,132504104698029),(1406,139104395731117),(1407,9187460452737296728210),(1408,8486340030308973068315),(1409,990912328639307915),(1410,9298212941231439749181),(1411,16644964481),(1412,3481969),(1413,109411541598346),(1414,13355929156955920621615),(1415,316950433158366405036788400176),(1416,136351858401432),(1417,792320313167227027617648738321),(1418,1089974476467503274),(1419,136352328261805),(1420,8634062630277010899082),(1421,9335151499467107565724),(1422,309520072064607570597802934301),(1423,5132053817913626334644123978662043),(1424,113810124980367),(1425,15200693644016407478328),(1426,7932816107608877383704),(1427,118208171532426),(1428,128655343083563),(1429,102816753819802),(1430,118210050777247),(1431,98967926169768),(1432,8633918497494601515146),(1433,1859759),(1434,1918659564040838266886),(1435,32340684347767820887670790),(1436,12886196287),(1437,91277847263391892178780174),(1438,37783101309053563100954672),(1439,13651153631026661179442),(1440,1135028616293875868),(1441,2596309380213084992759749564170266),(1442,990912328639144095),(1443,7969961829221534875782),(1444,113810125013127),(1445,13577380161131920089105),(1446,113643749955255696299327544),(1447,1135026963468754974),(1448,13577380161131920097297),(1449,1139544862318485724),(1450,96217938935951),(1451,94018915745931),(1452,11476918411),(1453,1139531116342493384),(1454,986406529451647123),(1455,116010960453811),(1456,1117027414004408500),(1457,927828394320977935),(1458,139102986403957),(1459,990912328639144083),(1460,3481963),(1461,139104060407989),(1462,9335169527061367455956),(1463,103916332540050),(1464,1103514963975757970),(1465,134706416214162),(1466,716156463526002822),(1467,87421443301514),(1468,133055739748507),(1469,1878064824006098994),(1470,986391134678106271),(1471,138553096110173),(1472,7933036814230610911367),(1473,1139547611231772903),(1474,1139544860908855483),(1475,13577871088677286715472),(1476,91282532736386614472073230),(1477,14020088508102268911676),(1478,109411771653769707727052827),(1479,1094495120404332698),(1480,13577366650333239574576),(1481,7969961830324536705174),(1482,121510599164104),(1483,134704738697353),(1484,968389382498336903),(1485,133053592002706),(1486,8929066403223441719442),(1487,1089973925570625682),(1488,9335142501614171562171),(1489,1090000867967975594),(1490,8154433776310325674119),(1491,9298280542513307254996),(1492,874060931337305936670510252112),(1493,136903694032953),(1494,864792845294567576),(1495,9187577558973267247304),(1496,1121515066820534441),(1497,1914089222441615402),(1498,9335151511563212128460),(1499,12953493680),(1500,1080970025589129360),(1501,515043509754858294182025461899),(1502,136355885326525),(1503,9335043399330544689324),(1504,134156727500975),(1505,1116998823077904536),(1506,87421510361227),(1507,136905573728361),(1508,869297544030929050),(1509,12953518253),(1510,139104060383445),(1511,16913465473),(1512,990912329109119178),(1513,1121530462131003561),(1514,1121514518809747640),(1515,16913006721),(1516,232760535926422353189601148960),(1517,113810125013131),(1518,3023201),(1519,1094495120471548054),(1520,1139539913039519898),(1521,133605831188693),(1522,1094498968963555482),(1523,1121530462063894697),(1524,136905573990569),(1525,118211594494102),(1526,95667175546895),(1527,4722789871818059005984),(1528,869297544366366874),(1529,38689574245281106435366974),(1530,562999986703908926),(1531,27506161805062804009533446),(1532,8634067138824709456076),(1533,130304812941480),(1534,96718677547956825762299933),(1535,2596428236360241211622221278478368),(1536,1135037413930541228),(1537,7505387856700126030729720984199195),(1538,38688873246482259215908886),(1539,10551947470165694996502),(1540,134702725243050),(1541,86441664356061815668711446),(1542,5756068777307792465944),(1543,1558314196654440474),(1544,12802616899589953486880),(1545,38689020838453646253621274),(1546,111225898316026438285271081),(1547,5132034008455146133830219586699419),(1548,120407194837134),(1549,38688873214956512337248288),(1550,9335169527061367193780),(1551,106390195037557474279890976),(1552,106390195037557475151970329),(1553,106115221495953),(1554,9298276039463033012434),(1555,139101174431901),(1556,15348267581761871609888),(1557,228707009282110),(1558,38690238337073308623962141),(1559,132504104632497),(1560,106115422945437),(1561,106114684625033),(1562,15200693646216236204092),(1563,4722789854223926706202),(1564,38689094494809606832078874),(1565,106114684649625),(1566,136350113390681),(1567,118761685926023),(1568,3468402265405987995673),(1569,8966135553199758000274),(1570,1139531116342476954),(1571,515044718053547159299254501514),(1572,972864940955304071),(1573,8486475169637500305608),(1574,8486470663288825380953),(1575,111225898279994890541080623),(1576,103366643671194),(1577,13208413754460270772294),(1578,316941063208415568323806494742),(1579,1058466323049701515),(1580,15200693629172195197008),(1581,8855274911783164182555),(1582,1121530463808970968),(1583,1139547611231781084),(1584,777458686794480180998057615391),(1585,972895731106103367),(1586,76473745663680668939780273),(1587,7674534665130284777607),(1588,36574286156393677350109216),(1589,36272091640008665385730100),(1590,136349643120727),(1591,1121502422503907485),(1592,2596381189803045151770248386699281),(1593,1121530461929537689),(1594,986403780672577675),(1595,963883580156223566),(1596,195616893917576365164294520846),(1597,12322934004626561294410),(1598,851282595832750218),(1599,15200693639618629533776),(1600,98416425255046),(1601,1040450275608510671),(1602,10671538315),(1603,86441110967250403264249873),(1604,827009236169668783868652159055),(1605,102816753819818),(1606,846779546229530781),(1607,465561775549407417097021457150760446427167),(1608,1842040971433844776),(1609,8597218685024632193230),(1610,990879339733221515),(1611,106114483200145),(1612,190773858123838),(1613,181972664418344),(1614,119861331779735),(1615,9003105606939157643476),(1616,133597307232307),(1617,1053937981860438159),(1618,1135022565288525917),(1619,1842029975445053484),(1620,186368428949510),(1621,1103511113872875695),(1622,134156726722611),(1623,1139540462862344379),(1624,12175256455500821782571),(1625,38689094494794762149904406),(1626,34155253821948813988233265),(1627,12952510513),(1628,130870942632534542473691168),(1629,38690238436155800907399228),(1630,21270183513565901537836806884918157372),(1631,106390195055571873393016861),(1632,136902151184556),(1633,4722659250934311747615),(1634,16107814993),(1635,1139531664957341849),(1636,1139544860908806301),(1637,118761685827607),(1638,716152614832693382),(1639,87420973490319),(1640,1666466560019808338),(1641,198463056855046),(1642,87421241925767),(1643,316941062212174279358271455261),(1644,106115557032093),(1645,869298643810885777),(1646,37783101318056363772248104),(1647,132504104689837),(1648,918845935957803149),(1649,13577366650333239771215),(1650,103916265373864),(1651,76473745650166570851860680),(1652,120960977551387),(1653,120960976511003),(1654,9335174027361318961352),(1655,118761685434451),(1656,2596428235151315392007591835336736),(1657,12765709898993713274909),(1658,66498742345067553988214924),(1659,3357703773920434716701),(1660,104579868404601372392775759),(1661,6775131975356348764950071230414920),(1662,207997805689110650529914150922),(1663,15827882927678319951952),(1664,7627077366491404415415201427030088),(1665,972895731106177177),(1666,139103053611165),(1667,37480832969660159670714408),(1668,9335169527061367455961),(1669,11806461178467314008089),(1670,114852675792886373922201692),(1671,138548934615101),(1672,8377170021389043361204896317169738),(1673,8929206035155875692742),(1674,15089792453708613804042),(1675,12766097243746845032539),(1676,132504104698001),(1677,968386083359547545),(1678,1139544311555875029),(1679,1139544311555596466),(1680,12322848430735546228806),(1681,1012735900909727103666564030482),(1682,6937420966373282454330931436748870),(1683,7600923328665922953231),(1684,116008611299462),(1685,995413729243398294),(1686,4169360520861242884110),(1687,7674768884196946591880),(1688,61147003124512628533347499552801423432),(1689,1630361895557636173),(1690,1040450275608510665),(1691,14056995496602202996768),(1692,316950433268988321584915120160),(1693,36573474445595293937795097),(1694,1089973925906169995),(1695,1058466873409224843),(1696,1058466873409495179),(1697,134702188298408),(1698,1094498968359354514),(1699,76473192009122789901680778),(1700,1139516821147566234),(1701,986391685037965469),(1702,1918668573440592896006),(1703,1040450275608019079),(1704,2596381189803045075185964910067734),(1705,124524082079557739037982752),(1706,846779546028187787),(1707,118207768879242),(1708,8929215044004330766538),(1709,316941062212174279357734584349),(1710,103367400792108542938767439),(1711,940873120095347681622732800057),(1712,8929070911222122234002),(1713,1058452027854921882),(1714,968384434159108234),(1715,118761684885527),(1716,120960977158219),(1717,599233709292125307270466224332),(1718,1139514622124392616),(1719,968361341193699466),(1720,139100906021032),(1721,36272091640008663774887976),(1722,116008611340426),(1723,132504104665233),(1724,1040450275608092807),(1725,55497418992198156086805039802011418694),(1726,1247046469598402444111371694857565554346160133588142177020594382037064),(1727,1139544862318362829),(1728,136905573728345),(1729,133055068405939),(1730,6774859662702258768415708425093199),(1731,12618090908207934595091),(1732,136903762043084),(1733,124806113878154),(1734,85765866643483),(1735,136903761952921),(1736,136902151110809),(1737,9298280542513911234761),(1738,972895730300936330),(1739,792320315380849830561017430048),(1740,14020088512500852293692),(1741,1139540462862344349),(1742,28110587807869519404285958),(1743,1139539913106481325),(1744,1139547609687875765),(1745,1080994218401956011),(1746,63140926257731936820896533722448666656),(1747,32039854976035745423245318),(1748,17531343052985563827470346),(1749,38689906390261073732845630),(1750,7018248577946078808968689353449498),(1751,134706416558269),(1752,1139540462862180509),(1753,1139539913106366621),(1754,15975159617400802197518),(1755,2089234281818527575651939109789706),(1756,8966135553747701547142),(1757,9335174031210750632136),(1758,139104597016685),(1759,1974499),(1760,130306826453197),(1761,9335174031209609765079),(1762,118211594469399),(1763,76473745663681217957617864),(1764,986403230916870298),(1765,1121529911972421813),(1766,1134992876326101023),(1767,113810125045905),(1768,8929215044004330725581),(1769,7969822201690302128264),(1770,134704336044232),(1771,113809252556943),(1772,921139219441970303187357958226),(1773,1139544861915447469),(1774,1121530463204868153),(1775,1121523865060548665),(1776,34156139324219942154534929),(1777,986399382491603098),(1778,8929206035155875651785),(1779,12618090910408166268950),(1780,995415378108162204),(1781,1842034374364004401),(1782,139104060121269),(1783,121510599155912),(1784,869298094591910033),(1785,1139516821147426961),(1786,63140926257734053179022696360545189960),(1787,1121529913046376658),(1788,1121529913046393045),(1789,1094495119531794579),(1790,1094493471136465043),(1791,136354006221005),(1792,1094477525197996179),(1793,121510196502728),(1794,1801471740275482642),(1795,1666430276136091730),(1796,106114684625049),(1797,133605830336563),(1798,13614273638832905256992),(1799,4169450606598625550368),(1800,58491143595836943550005854830896799776),(1801,13355924648406880313355),(1802,1089990971155439762),(1803,9335169527061703000269),(1804,1121523315305160857),(1805,7504798598752878612143434870915144),(1806,8966086009753687195827),(1807,5132063722038993922395282962063532),(1808,13023977838920633810992),(1809,316946806048807617726653923345),(1810,87421443252359),(1811,12322888959833657434129),(1812,986402131471908998),(1813,8965964399367460831366),(1814,1906774311216278323433512003518490),(1815,8966104026902922125513),(1816,136902151209132),(1817,1139547609419415733),(1818,1139547611231748280),(1819,1139544311153000629),(1820,38689094494810157191872538),(1821,14352084835742194417670),(1822,1121523865061171369),(1823,1139544858761240749),(1824,986407629500252314),(1825,986406526565638286),(1826,869293696008650897),(1827,106114953126033),(1828,1139547609755197624),(1829,113260301246479),(1830,113810125013137),(1831,37783396502006285545832488),(1832,104575551798932480008347677),(1833,114852675792886373519163437),(1834,87421308952662),(1835,968361341394993287),(1836,134155586912370),(1837,16912195613),(1838,120410953375858),(1839,103916398944347),(1840,37783396483989687744757812),(1841,1058448728715903115),(1842,87421309050969),(1843,309519165923712737481087778833),(1844,119853948723275),(1845,1842004685268148230),(1846,96718677800160054565314592),(1847,940931148534558564588705980448),(1848,1747432393037717551),(1849,129205167022126),(1850,96718788228419618550841369),(1851,1819489987075645487),(1852,986403780672577695),(1853,102816485294234),(1854,986391685037899933),(1855,133605831155925),(1856,981904030141407378),(1857,124259378307186),(1858,1139544860908757171),(1859,113259361722383),(1860,79172421034033),(1861,120960977551507),(1862,9335142475223274987690),(1863,1139544860908757149),(1864,316941063208429079672444764192),(1865,119311374590104),(1866,1094478076094881962),(1867,9298276039463032750258),(1868,106114214731921),(1869,106115020071065),(1870,1094478076094660755),(1871,990895282651816076),(1872,9335043396029929128083),(1873,106115221594269),(1874,28723126303),(1875,8597119583838369095820),(1876,15532703509397612847192),(1877,8486470663288824971407),(1878,1121529913046163637),(1879,8486470663288824971398),(1880,63145469524914422804438884659791364176),(1881,1094498968963571890),(1882,1094498968963571893),(1883,18438037404183536125165574),(1884,8966135553749580988562),(1885,7674777890850203615367),(1886,968391031765778567),(1887,8929093429219252453522),(1888,788217356300238983),(1889,995415378779332754),(1890,120407194714251),(1891,1040449725651321031),(1892,38689094494803559316799526),(1893,1695856),(1894,128107534688406),(1895,8855148803289835233310),(1896,986404327542382734),(1897,1139531115805270173),(1898,599229175598864247485581377675),(1899,1089992620221554834),(1900,1049465171377447046),(1901,1035947225669755014),(1902,1433706),(1903,100949106390486919353589774),(1904,1433702),(1905,111225898279992691517825041),(1906,10603716655),(1907,12886327359),(1908,316941062728683106823458512918),(1909,1117012564556595289),(1910,1433678),(1911,10603733025),(1912,12886196257),(1913,968370137823658119),(1914,492728548786953075409384194062),(1915,16912195675),(1916,986391685037899935),(1917,120410617364555),(1918,1121530463204679852),(1919,6604650535400697315462),(1920,40378910957826702094111176657683841050),(1921,138546049294443),(1922,103366643671179),(1923,1925232),(1924,7600770183740147687454),(1925,1094495120404078731),(1926,75264635255001721095913624),(1927,73753441168057331587858579),(1928,981870484633411611),(1929,8486484121854260568154),(1930,1523775),(1931,136905372475561),(1932,1139516821147631786),(1933,1139544861982597307),(1934,1974318),(1935,4464535454785588412448),(1936,85772108693537),(1937,4464535452586565156896),(1938,711654509138894875),(1939,117657944973335),(1940,117658348617751),(1941,12987052815129657344025),(1942,1630433370859986986),(1943,13651108582381641228307),(1944,1094495120403939478),(1945,1094502817254269129),(1946,1094502817254269082),(1947,1909594969065898043),(1948,1139544311555645621),(1949,87421510344839),(1950,792320314938127972792055226400),(1951,1121523315305357481),(1952,136901546647641),(1953,8855301948225745174700),(1954,136355549028417),(1955,109412398870107956040917039),(1956,106115489980561),(1957,139101174341777),(1958,14315236413281755627560),(1959,222659493994568),(1960,297140974715081595626671513649),(1961,224308761436232),(1962,986375739837333638),(1963,842259452384067718),(1964,6936682921528617214091),(1965,1914089222441812010),(1966,106390084321064235808587793),(1967,37783396483989686670753832),(1968,716156463190515850),(1969,87421711687819),(1970,1751932692720738310),(1971,108202698242201285848326219),(1972,2170445636063934506370168323809294),(1973,12765570287405265018909),(1974,921139219441970303187357696050),(1975,1139547611231649980),(1976,9335174027911947329752),(1977,38689094625425541501812765),(1978,891425031574052344718489354278),(1979,106390195037557475152355401),(1980,136902151209141),(1981,11142630591742628675598),(1982,8195009592078595304595239553302568),(1983,1823983689688825871),(1984,9334921799941448163474),(1985,9335174031207529119901),(1986,13429788193594314154028),(1987,936862535235256395),(1988,316947410622438425180424880170),(1989,37783101250491923128770592),(1990,86441553765684210439553055),(1991,227057741840443),(1992,8117414164280441471121),(1993,76170370280877286633226272),(1994,1135043460169924701),(1995,102816485367922),(1996,842271545871089778),(1997,1121524412400894064),(1998,79169199677487),(1999,936862535503691847),(2000,792320313167227027617246085137),(2001,7600761188634916823101),(2002,626472924366146531820909822121),(2003,128648968003659),(2004,2064513),(2005,981897974504890385),(2006,9187577548526832779416),(2007,708130115142863273691581767702),(2008,34155622684767196247613472),(2009,1139547609419391129),(2010,76473745663672971553325268),(2011,9335174031209408135340),(2012,16106790929),(2013,136905573605465),(2014,316936528740341710701602275345),(2015,792325151194808753520040599584),(2016,316946806196372558170414243872),(2017,8855419025868774957083),(2018,2596428231524501039675556892106784),(2019,200662080110598),(2020,25390246441301327309316143),(2021,224306613780509),(2022,32342123337931204138885149),(2023,316941063171404971189557518358),(2024,299609599688991978583224606749),(2025,6604510890821396422682),(2026,8043708243427744768027),(2027,71116294083873212285346432526089142287),(2028,1121528813870317752),(2029,225330477396380492665574211590),(2030,1139543212648267964),(2031,129660651740331165289259022),(2032,38689094625423892435697690),(2033,9335043388333347782801),(2034,707149264137044102),(2035,4612104892779514535976),(2036,1134957139782516768),(2037,102260688543771),(2038,9187564034979037544632),(2039,9335043392731394293913),(2040,76473745663677916805136541),(2041,7674552679528794251400),(2042,8154397742011788673160),(2043,85771571175457),(2044,1121529912375025817),(2045,995412625906122888),(2046,1094478076094881946),(2047,1823981489793130502),(2048,8855491110951476633678),(2049,8006828266634064593036),(2050,10469515297),(2051,1121530463137374361),(2052,927827290380312609),(2053,3468280653921995063325),(2054,1135035763588415581),(2055,5111711971772919562686222809907348),(2056,284752506234715910802440798214),(2057,864776894657339423),(2058,864776896603971648),(2059,104576031423285595711201291),(2060,9335156016812576481457),(2061,1080950781652107297),(2062,296752146821960069988190399553306005471246),(2063,8855364976073895190575),(2064,9335151511563211907253),(2065,16913399937),(2066,8855491099955487432747),(2067,869297543963713689),(2068,15680867498409660645424),(2069,63),(2070,927828394321231905),(2071,106115422855313),(2072,76473745668169972097417368),(2073,1080969473886650401),(2074,105563317084191),(2075,86871619674145),(2076,86871888822305),(2077,1117005967486820430),(2078,7140022261010161706786314013868064),(2079,1135043455740772441),(2080,1135043456009175133),(2081,1135020366264770638),(2082,1135039057962598493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573142,get4 s2573142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2792823c2f90991 0x183c308903b0996 0x7e4103890aa093 0x23c40fb88eca097) (w 0x15ac48c504ba096 0x413e80089a0a09b 0x414648982011255 0x414e48e82011269)) (q (w 0x41564d090010ec1 0x71c0e6853b0225 0xbcc17a89f4a0af 0x416617983fe85eb) (w 0x2b2c73f865d0b1d 0x149c2c9505b9c6a 0x1ca610a87288b27 0x283273fce7f1849))) (q (q (w 0x5dc4db505d8996 0x5dc47b505f9302 0x7740ec808111fa 0x4186204859491ef) (w 0x34b2822c4cb2089 0x133413350638126 0x2814591426790e6 0x38fe71f81069647)) (q (w 0x1c645658c9d0df1 0x376e1e58ddaa0cb 0x15642af84450b29 0x90e38c8242a0cf) (w 0x31fa834c63d1645 0x284c46f8a050eae 0x164a3abc4cb0c7a 0x284c46184d109aa)))) (q (q (q (w 0x18f45028f2317de 0x31fe74d82168b27 0x286a5a5c63d1695 0x1a143a34a1b8c7a) (w 0x41ae48389011206 0x41b66058c07125d 0xada837c68511c5 0xedc1ff4a2f945e)) (q (w 0x41661da9058a0e3 0x41ce12f85d304f1 0x26a648e856b1351 0x24b283acb8b1365) (w 0x9ca83bc9090ad6 0x264762427396b2 0x3b1637b863896b3 0x267a57dc3c915f5))) (q (q (w 0x7aa83cc905010a 0x12642d6507b8156 0x3be1a180ee8b5b 0x2c92479c2a511e5) (w 0xbc1bb4b25825a 0xde6017837886ef 0xdd21bdc02f06f5 0xbc51e4375805e)) (q (w 0x18063008ede947b 0x3b8a143c5fd050d 0x17cc7b54edf8f1a 0x17fe2ff90169dc7) (w 0x1cfa394c6db0e51 0x1e34514473f81ee 0x307e2fb8c1e9453 0x3d723a3c7850e8d))))) (q (q (q (q (w 0xf745894f5d8be6 0x3dae3c38f769627 0x2baa5a5c7851695 0xbc5134aeb805e) (w 0x38b60178e2c944f 0x30e2787c3171e1d 0x17e46a84c39805e 0x2e260178b888bf3)) (q (w 0x280a6a8c78b1c45 0x1e3c6614a038bee 0x32ee3c08cba9987 0xca2711c78f1f89) (w 0x181477443298f02 0x38e60178e388c0b 0x356a372c02f0dc9 0x1e045f74d5b805e))) (q (q (w 0x3dde0178fd69dd3 0x5022fac5f51c21 0x17ec0ea414183ea 0x17ee3c38eb083ab) (w 0x10423e0c78d0f81 0x3d455944118be6 0x28a61ee8a289567 0x3daa60fc787183d)) (q (w 0x1e043ef45f78bee 0x17f62fe8a188fbf 0x452271c02f09c5 0x1e3462741158f16) (w 0x313e0178c609433 0x2c3a501c3e51405 0xf7c6614b0f8efe 0x17ce2f98cba98c3)))) (q (q (q (w 0x388a65dc78d1f81 0x8141944cc387ba 0x18161f286048653 0x1f0260bc69d182d) (w 0x1e0420847c187ba 0x384626684b68823 0x1202711c4cd0c01 0x2c6428a852d0812)) (q (w 0x23f42e188ee8903 0x3dae33886229d63 0xfea7e0c28f04ed 0x2de46954fc58db2) (w 0x26d45a589b29faf 0x251a80bc9af11fa 0x1b9c3374f099e12 0x41f653d86008dcf))) (q (q (w 0x16ca83fcf630011 0xb44541508180c6 0x7d447750839792 0x7be0f788d883eb) (w 0x241c4db89390102 0x242a46ccee5129e 0xedc73e490b981a 0x242c0f681f4981b)) (q (w 0x292c524822883db 0x18020fac6851e8e 0x41e44cf8229899e 0x289a524c905137a) (w 0x22ac4fd4a4b899e 0x470248ab8e8e 0x26b62b489ac9c0b 0x332a556c3c91559)))))) (q (q (q (q (q (w 0x165c2324ccb881a 0xddc6568e509cfb 0xda2656c80b150e 0x32140d24cdd99ba) (w 0xb5c52541a583ca 0x321628485b09497 0x102a83cc6370abd 0x15846774d359a6a)) (q (w 0x42165f18c2499df 0x85a843c305189d 0x7f447850899bb6 0x7b60f6890b1246) (w 0x26d20fecdbd0e8d 0x2a242fe490b8b86 0x36f60b685c309d2 0x17ba845c16d0bf9))) (q (q (w 0x2d44835508d83f2 0xd444f64b518c7a 0x40d481b893ea0d7 0x423e10388f8a06f) (w 0x243e4b98209121d 0x1f7a848c4c31f3d 0x3142849c5c11a6e 0x27d44f45095830a)) (q (w 0x31524f4c0ab00c2 0x16e42db84ed0b76 0x383670686d698ab 0x13441a783490211) (w 0x229c5208a290f5e 0xb545028fb11032 0x244684789108213 0x15bc2c987071425)))) (q (q (q (w 0xb5450d84d50212 0x404e809893e8213 0x261a847c5050df9 0x7ec4915015a02a) (w 0x2502809d013040a 0x16d284bc98303f6 0x7ec4a350998bc6 0x193c4c1509b9312)) (q (w 0x34a327c98b130e 0x3c7ff509d807a 0x9f40ed8fff841e 0x38e43ea8349069e) (w 0x28b4659900b18c2 0x17046d2509f872e 0x281446883db0732 0x39427f4da5805e))) (q (q (w 0x428e1ca87a0a143 0x21ac5f78cef0b45 0x33be6598117145a 0x239e1ee88e71625) (w 0xfca7d0c34f1f41 0x228441487371cee 0x39b45fa87a7090e 0x281446888190b82)) (q (w 0x22b239bc5750ade 0x3a12450ca051032 0x9f452248ad866e 0x3ec07e870097eb) (w 0x82c10488ec9d0b 0x25242fe8940a14b 0x24a410188f8a14f 0x13ec8084ff79fee))))) (q (q (q (q (w 0x42a608b8faea023 0x42ae40683990821 0x2e62856c30509c5 0x3af60028ebd0a2e) (w 0x3b52847c71f211d 0x16c276ac007033e 0x126c6ac50af88e2 0x67c2db50b18812)) (q (w 0x111c21650b388e2 0x42de2858b66a16b 0x16d2857d0af17f1 0x1a245494b47968e) (w 0x224e4498baea173 0x3142525c0851495 0x4cc66a50bb8336 0x42f6096864a99ab))) (q (q (w 0x37f285fca350011 0x4ac5a44dfd8262 0x430e7ea8378a183 0x1e269fc1991a7d) (w 0x34c06c80798532 0x431e5c5896aa18b 0x1bea864cec7139d 0x2eb63a68be9175a)) (q (w 0x25a4492882b12b9 0x432e35d86229057 0x4cc1d550cd8d7e 0xfec58883d68757) (w 0x399c4ae43d787fa 0xe6459e4e6791ea 0x43461d58008a19f 0x7aa869c0f30225)))) (q (q (q (w 0x435e09990d5815e 0x43663c2877d1395 0x27144d085fd136d 0x11f624c847ca1b7) (w 0x157283ad0751361 0x23d286ec0250042 0x23d286fc961190e 0x2722870c9610106)) (q (w 0x2522871c77d0efe 0x43964a2894117e6 0x439e55181770b45 0x43ae60390e98f8e) (w 0x21b4411823312bd 0x8ce551845d0b42 0x262c48084cd14f1 0xe1451e42338466))) (q (q (w 0x11742d0886d0fee 0x25844b489651546 0x2f5c1058610870b 0x33ba53ccaa31326) (w 0x7ec4c54cef82ee 0x43be0fd8986a1db 0x43c64c1820b11f5 0xe641058b8b1205)) (q (w 0x23f41058986a1e7 0x43de1058900a1eb 0x365a522c0e31489 0x43bc4a24d97805e) (w 0x1ec80f8a26a1df 0x2b1420089f512a2 0x267400481831ec6 0xf147bc4a279336))))))) (q (q (q (q (q (q (w 0x43ee65b8b8aa1f3 0x431a87ec2071235 0x2e2a863ca8711a2 0x234433685fd06e2) (w 0x28b45028b6910d6 0x1a143bf802f1e6e 0x8244af4f379546 0x246a880c90d21ff)) (q (w 0x1852881c98b0412 0x1856575898d0996 0x8dc28f868d1ae5 0x39bc6cb87df0ec2) (w 0x2e3228fc02f0732 0x147c4c68b8b0d0a 0x17f422e85a10c2a 0x2254543887f1046))) (q (q (w 0x183c43a8ab510e6 0xe6483a451f9546 0x33fc46d4615930e 0x2a8c4d986150996) (w 0x2bae0428a7c8c2b 0x33fe551902317dd 0x325c6b9d047042d 0x26cc552894aa20b)) (q (w 0x11745c685fca20f 0x2e425c6c895150e 0x21d45848ab521f6 0x3f4c78050fb90f2) (w 0xf6a780caa3005e 0x101c2f443db9546 0x3e741194fd3880a 0x19bc65085a08467)))) (q (q (q (w 0x202c22e825909c6 0x202e5518895150e 0x2542650d0dd0165 0x4b414642338466) (w 0x8cc06b8ea721ba 0x1adc1ed82c70dba 0x3d8c86842338d66 0x26c412c8fbd11fa)) (q (w 0x127c25284a70466 0x2f8c62585e909da 0x17b42dd8dbf0d66 0x25845eb8dfd1fa6) (w 0x8ce1cc86b712a2 0x246a146c02f17e5 0x43dc1048f631ec2 0x1acc62584ed051a))) (q (q (w 0x37f47e985ed0b76 0x2594119896117ae 0x21413386108467 0x257a133caa3099a) (w 0x60c65042338466 0x429409681e503d2 0x328622e8e2c851b 0x2eda119c6b10465)) (q (w 0x50c1c28e97058e 0xe16311836b12a2 0xe1487c8f17042d 0x1acc35b8afb1bfa) (w 0x299475343858d62 0xbfc1fd86dd037a 0x17a424f84a7070a 0x188c6258be309da))))) (q (q (q (q (w 0x2bec35986b11802 0x3f4c2f685bb0466 0x29e4483423392e2 0x1f1c2fe425f84be) (w 0x287c7bb813a870b 0x5dc873886d10d6 0x365c3d488608f8f 0x168440c886d14f3)) (q (w 0x96440582cf0592 0x25044a483db08ba 0x312c4a884ed0f8e 0x1b7c2dd86b30d6e) (w 0xe645eb82331fa6 0x2ad46af47c79546 0x2a8c6158bef18c2 0xcac1928a54976f))) (q (q (w 0x1d7c263852318d6 0x21fc46e86110c1e 0x29e252acaa30732 0xb3c1648a551046) (w 0x254412c80930fde 0x2f8c2f484850d6e 0x265c5db86b30c46 0xe643e389451362)) (q (w 0x8cc01786df0b76 0x3e3478e47c797ae 0x5dc2fe886d143e 0x261c4c1893f1316) (w 0x1f1e11985bb0f8e 0x29562fb868b09fd 0x38b253cc2331279 0x43b40bb845d04b2)))) (q (q (q (w 0xe6435b8951127a 0x8cc3e390970b76 0x1f1c877895f1546 0x39bc63542338466) (w 0x2ad429184c5098e 0x17cc41787a71046 0x1f1e55187dd1856 0x2a8c2668a81190d)) (q (w 0x21561a288549503 0x1d82119c6b10465 0x29d40bc870d14aa 0x439478085f3156a) (w 0xbc36f8c2b145a 0xde2386caa31292 0x29560bb90e71516 0x23d2545c6172109))) (q (q (w 0x31ae66c8c019a32 0x30942768c9921cd 0x16ec359862317c6 0x3e326afcaa3005e) (w 0x312c4a884ed21d2 0x3f4c2dd89610d6e 0x7e478b8c6a9f1b 0x29e46af86b31f1a)) (q (w 0x1ac43c082330bda 0x2bec87c82168467 0x3dc2ad4a799e2e 0x3644753455b800a) (w 0x129424f82ff0dba 0x8cc4b24f8d894e 0x156c527423392e2 0x14b429c86fd0e9a)))))) (q (q (q (q (q (w 0x260c1cc90548ab7 0x17f41cc898a9f3b 0xbc6158ae91e02 0x117479b50d19546) (w 0x43a64c6898b1e6f 0x204265ecaa31979 0x1d7a408cf0121a2 0x43da705c3771c16)) (q (w 0x2ad44fa87a721e6 0x4346551802f1856 0x1a142768d032065 0x103414350f397e6) (w 0x13b4468855715c6 0xa1e2658cbd1716 0x24f44b490c71549 0xe840b68f00954b))) (q (q (w 0x44265f98968a18f 0x289a885d0e721c9 0x25aa1d5cdfd0756 0x4b46444a279e6e) (w 0x132c795891b14c6 0x211c51389c11386 0xbc8718a2d14ea 0x3cdc8834a279546)) (q (w 0x77c04982609913 0x3ac07287ed1872 0x11641cf84ff1062 0x439c208856f08be) (w 0x237c2fb817710f6 0x32244e089c31292 0x2ba453a8961144e 0x30ac5168a1f0f52)))) (q (q (q (w 0xbc36f853f0fba 0x8cc2dd8aa321c6 0x21d4274426192ca 0x1fb6873893c88b3) (w 0x27947b189f50c15 0x237a4f2caa30012 0x30f43ab49df93be 0x4b4017896113be)) (q (w 0x8409689e51546 0x28b453a81e703ca 0x312c27685a302ca 0xbc8718c2b15d2) (w 0x1434873893d1546 0x17b42dd8c4b09da 0x1ae46158ae91fa6 0xbc11990e304c2))) (q (q (w 0x10645fb49df9546 0x247c25c85710aee 0x36140f3812d00f6 0x16844a6816502f2) (w 0x312c27690e70b46 0x237c55189bd133e 0x277c4cf89c90996 0x30ac5168ae9108e)) (q (w 0x3f4c871802f0b76 0x2a8c11982610d72 0x43cc3e3426192ca 0x2ad43b086df1382) (w 0x78a48fcaa31856 0x246c0968d4f199a 0x247c3428da50412 0x43a41cc87611bfa))))) (q (q (q (q (w 0x2a8c0178c2b156a 0x247c6448948923f 0x2ad47ce90e921a2 0x30ac0b2817715d2) (w 0x8cc01785bb1022 0x1ae455182610e62 0xe640bb8f00923f 0x2eba4efc9831282)) (q (w 0x2ad43af89e58e06 0x289e551802f1856 0x322638e8a6520ad 0x129c5138391175e) (w 0x14b42d185e902ca 0x16ec6fe8c4b09da 0x17b40178c2b15d2 0x8cc130891f1fa6))) (q (q (w 0x27942f94a279546 0x13b4873893f0732 0x312c7e9802f0b76 0x30ac5748fd3144e) (w 0x984119802f123e 0x17f44b445f39546 0x27048128ca0923f 0x17f24f2caa306d6)) (q (w 0x9ca513c685151e 0x1a0435e8c890522 0x9ce0b2845d12d2 0x32263bf87831319) (w 0x1d222f9c2330be6 0x328629c8be30c66 0x1bea637cc6f0d89 0x36163a481430c66)))) (q (q (q (w 0x325c1b090fd1201 0x270410b84e91796 0x234446d880b14ea 0x35e40044bcb8ebe) (w 0xfe41b090570306 0x36143818bcb0722 0x25441d585e9094e 0x3cfc36086b91942)) (q (w 0x43e46fe836b0b76 0x9cc4b043ab8bda 0x16ec54385a30b42 0x2a8c37884ed06d6) (w 0x31bc597868084e7 0xe441fc83fb06be 0x129c13988d10ebe 0x17a43788e03094a))) (q (q (w 0x2ebc2ad8c4b0e06 0x17b47e990f90756 0x8cc1b585bb1bfa 0x1042139c2610be6) (w 0x18d437c43ab901a 0x421c37d44118e92 0x1ddc43686170f52 0x25a40bb845d0bfa)) (q (w 0x25aa3bbc961127a 0x24f44b48177144e 0x1ddc3818961144f 0x1ae42dd86c112a2) (w 0x3872597c2730466 0x1d3437c86fb06b2 0x27d45d48f5c9797 0x2ea64ce900111f6)))))))) (q (q (q (q (q (q (q (w 0x25048008a8f21cd 0x3dec1fd4a27944e 0x24c43683910fee 0x258449e90e714aa) (w 0x1a0412986bd12a2 0x312c27686f1144e 0x289e5d78703005e 0x29561af8bb10991)) (q (w 0x102c2528499144d 0x9cc5978fd30ab6 0x17cc119836b0b76 0x155a119c78104c2) (w 0x8cc4b242618822 0x2a8c688423392e2 0x104686c89cc84e7 0x24fc4a683990e19))) (q (q (w 0x132c16a90ce8ab7 0x25444b5895f12d2 0x16ec4b086b30d82 0x5dc2ad45f38d72) (w 0x7ec614455b9022 0x1c364c8894d2156 0x244c7ce82091a6d 0x289e5518bd71306)) (q (w 0x2044547c16503c9 0x2f5c4cb89df1023 0x2f5c408855a93bf 0x59466781e28ab7) (w 0x2ad487790f51c16 0xe646158bef101a 0x14344ef855b130e 0x14fc3118c25193a)))) (q (q (q (w 0x2a8c5eb8561005e 0x26404e89ee8ab7 0x59487881e31d56 0xbc2dd8f0117de) (w 0x2a8c4c1839917ae 0x42ac6144811825a 0x260c4088941212e 0x20465518bd70b76)) (q (w 0x26224efca8f1e01 0x277a4f7c98d0eae 0xe644f749df97ae 0x2f5c2b0802f13be) (w 0x237c4e449df9546 0x4b435889df005e 0x14cc2ca85610b76 0x27be017882e93bf))) (q (q (w 0x252a386caa30e19 0x1d5c615898d2156 0xbc35889ef2136 0x277c5518bd70e1a) (w 0x16542b085bb1022 0x16ec2ad89650a66 0x17cc11985331fa6 0x1bec3d490ac8ab7)) (q (w 0x1adc381887f12a2 0xe641048d390c1e 0x244c4cd8a270e1b 0x1d5e5518bd71306) (w 0x202c43991010c1d 0x3a9c48048119546 0xf6c16382d30dba 0xe64408891b0412))))) (q (q (q (q (w 0x2f5c35b895112be 0x25a2408c6230eae 0x16ec88087310a3e 0x20442c385610dbe) (w 0x17a425384a5093e 0x188c3ab8bd70a66 0x15842ad85870be6 0x185228fc5bb0466)) (q (w 0x245c4c389b10e1a 0x15842dd87570a3e 0x8cc2ad858717ae 0x147e55185f30c46) (w 0xa2434982d501bd 0x365c7378761046e 0x21fc43a8823156a 0x1994017860f17b2))) (q (q (w 0x16ec8808aa30732 0x12144af85870ac2 0x17a42ad851f17ae 0x132228fc2330a66) (w 0x13b43e1455b85d6 0x326455185a30012 0x60c0c089651546 0x298c09681e502ca)) (q (w 0x17cc6af893c8be7 0x1e047e985330b2a 0x16ec01782330bda 0x132c5c68c588c2b) (w 0x25ac4b48aa50d0a 0x16542f989610c2a 0x17b43c08fd30a66 0x16ec01782330ac2)))) (q (q (q (w 0x85a2f9c9651546 0x23ea30acf1715f6 0x29e467f8207220a 0x2e2a386d0f91226) (w 0x2ad44b48685171a 0x132c305887310ea 0x1854551878112d6 0xbc2dd90f90e1a)) (q (w 0x25942c385ed0ac2 0x147e28f82330be6 0x4b47558d1703c9 0x26ca2f9caa314c6) (w 0x17cc30589970996 0x30ac5168ae914ea 0x25aa30acaa30d62 0x1ac4017896111be))) (q (q (w 0x7dc4a5470d8ac2 0x2a8c5f788df123a 0x16ec38682328eaf 0x117443142338a3e) (w 0x8ce11989708a3f 0x188c61284ed17e5 0x304443d470d938a 0x2d0a408caa303f6)) (q (w 0xe5c0ff835104b2 0x3f5449589131336 0x7fe0178983133e 0xbc5f98e511265) (w 0x37f46a2491d9546 0x30ac574891c93bf 0x250248ecaa3005e 0x335a4f7c99721d6)))))) (q (q (q (q (q (w 0x267c495891306a2 0x289e551802f1306 0x25242ac811720d9 0x3c9448e85fd09da) (w 0x28b43ea8c2b15d2 0x263253ccaa3005e 0x28da547caf11e8a 0x21ac7714a378846)) (q (w 0x340c1bc84ed101e 0x266c0ff839704b2 0x265c4c18fd51256 0x422c4b441ff95ea) (w 0x203e5438965124a 0x257a48ec91d12c9 0x13b448e4aa5a00a 0x7fc359862313be))) (q (q (w 0x1adc4a88af50b76 0x308448d41ff86d6 0x28b45f98a751386 0x3104489491b9546) (w 0x594532903b123b 0x260c6158ae90b46 0x2bd401785bb132e 0x16ec48d4af19546)) (q (w 0x245c7758c40965f 0x440a5a1caa3130e 0x16ec5a18b2f17e6 0x33344804b2f95ea) (w 0x594266842303c6 0x29d42d186111a0a 0x30ac5168bf315d2 0x25945c6caa30b76)))) (q (q (q (w 0x33325d8c02f15ea 0x43dc608c1e30846 0x168c4c581651a0a 0x308655185bb17e6) (w 0x30ac5748bb112ca 0x2bc4597812d0aba 0x1acc31189df09da 0xdac119802f03fe)) (q (w 0x7fe5518dfd15ea 0x25ac4928dbd12d1 0x2a944b28af192c2 0x265c771892a9763) (w 0x2ec60ff8bb09853 0x1174274827310e5 0x1572620c96b12d2 0x182c4e9840d187a))) (q (q (w 0x9cc434887314f6 0x25a4265845d0b42 0x13b457a85bb12d6 0x25842f385e51a6a) (w 0x2ec40ff89651546 0x29a44a849d38466 0x267c01781092092 0x346a084caa3133a)) (q (w 0x824489812d1822 0x168c0b2810921e2 0x30ac5168ae914ea 0x14fc4c189991a0a) (w 0x2bd43aa802f0b76 0x3082084caa30bce 0x2a8c6158b8d15d2 0x424597812d0aba))))) (q (q (q (q (w 0x37f457a8233005e 0x277c2768bb103fe 0x4261b589d30c46 0x43d40e0809901a5) (w 0x108c3d38a710012 0x132c0968a4d0892 0x26cc5a18d051a36 0x2ec42f38109132e)) (q (w 0xbc2dd8dfd03fe 0x4265518af50466 0x2bd44b0901314f1 0xe5c12c8e3883ff) (w 0x7fc4c3892f1362 0x1adc87289511e22 0x17ac2028c4b09da 0x16ec35986231a3a))) (q (q (w 0x42457a8233005e 0x404c57841ff9546 0x7fe08481ff12ca 0x26c66a280f70e01) (w 0xbc88549d38ab2 0x34d431189d2949b 0x2ba452684ed14d3 0x2a8c1b5802f1856)) (q (w 0x8cc2f285e70b76 0x25940ff810915ea 0x45c7e7893c8213 0x32cc0718c3683ff) (w 0x2a8c1cb802f213e 0x3f546d68a2694f3 0x1ac45474a279546 0x13b40ff855895e3)))) (q (q (q (w 0xbc6158ae90b46 0x24d20ffcaa31e4a 0x289c72884e90d62 0x30ac5168ae914ea) (w 0xbc2dd8c4b09da 0x37a2513caa315ea 0x289c4b24b43880a 0x289e08486b91686)) (q (w 0x24bc4a28f1114f1 0x289c0ff89b5130e 0x36a0ffcaf50b76 0x5840e08b171e86) (w 0x4b401e8a710d7a 0x29d4358904913ea 0x16ec3d38a2d0986 0xbc6828aa315ea))) (q (q (w 0x58611981ff0212 0x706551802f19dd 0x7fe4a084cb1295 0xbc3d386b10382) (w 0xd243cc41c19546 0x16ec0e08964944f 0x586084816115ea 0x15bc42d86950dad)) (q (w 0x17dc26588df0c7a 0x30a449b89351262 0x21cc453886b1ca2 0x2a8c0178a05145a) (w 0x261c102892e8383 0x14b42f584850382 0x1ae45a18c4b09da 0x19943aa85bb0d62))))))) (q (q (q (q (q (q (w 0x8cc084816115e2 0x1a5616a83ec8bef 0x3d8c5928d650ab9 0x34146fe8209051a) (w 0x1af411981610bee 0x584778895f0212 0xce409683648213 0x423c31a8b1b0aba)) (q (w 0x1d245658a4f15ba 0x5866fe871917d2 0x5843118a4f0df5 0x58656587191bfa) (w 0x248c4a48dbd1295 0x3c442fc428da1d6 0x27d41468945151a 0x45c0a689ef01b6))) (q (q (w 0x293c56e86350aba 0xce41e9829706ca 0x17ac58d849f094e 0x984276850d0a5a) (w 0x2b2c5f4802f0ca6 0x5842dd87190e92 0xa361b582330212 0x17de37d850d149d)) (q (w 0x2b2c14686231896 0x8cc0848b430e32 0xdac0b0901306d6 0x324a0b0c2330212) (w 0x341432a86230bee 0x1d24565836b02c2 0x58611981090e32 0x5ac1b286711bd9)))) (q (q (q (w 0x2d0c3588bae851b 0x26322fbc6b90e32 0x2442329c78b0f1e 0x346c1464911a14a) (w 0x45c875893c851b 0xd6c7f849ef92ca 0x3b3414689ef206e 0x17dc2f38d05088e)) (q (w 0x58435c8c9309da 0x1d245f48acb0b76 0x42611981090e32 0x5862dd877712c9) (w 0x1bec68e8f811635 0x188c37c850d051b 0x8cc084836b0d66 0x155c31b89de888f))) (q (q (w 0x25847908c408bef 0x15740968bbb12ca 0xc6437d86370012 0x2c6c24f84a7078e) (w 0x35e42fb852d0bd6 0x17de6fe836b0b76 0x37f42fb86230519 0x38745e0428d86d6)) (q (w 0x5844a886c11896 0x111c810836b051a 0x1be20b0c2330212 0x1b043118bc11c3a) (w 0x5865a18160851b 0x2592223c3cd1f89 0xbc516886b149a 0x111c3b645f79546))))) (q (q (q (q (w 0x5841198109079a 0x277e71f83fa8eef 0x4243bb8161079a 0x1e1c4cf41618466) (w 0x198412686dc8eef 0xbb4330cc2f049b 0x1c845de87631686 0xbb6084823302c2)) (q (w 0xdac0d2812d1785 0x37f40b08721177a 0x24f23b1c2330212 0x310449289ef83e6) (w 0xbb42dd896512c2 0x6dc0ad42ed8ec6 0x4b468d81e50892 0x1d8e68285e71786))) (q (q (w 0x256e1b5878712b5 0x13b43b18af70bed 0xdac08485bb14d2 0x179c3908bbd0e3e) (w 0x5860b0823305da 0x12144b28b070381 0x312c276852d0bd6 0x16ec3588b430d72)) (q (w 0x8cc0b086650eaa 0x247b18bb88383 0xbb61e68dfd0ec6 0x25344a58c53128d) (w 0x267462989988bef 0x5dc0ef8093133e 0x23943ea88c90bee 0x77e551802f145a)))) (q (q (q (w 0x24c26583e118a5 0x26d44d98945135e 0x185c17681df132e 0x30fc4e98117081a) (w 0xdac4a885590aae 0x70435c86b1160e 0x58411981090d7a 0x19c468f41df9546)) (q (w 0x309c3b181431bda 0x21ac3f642ed879a 0x2a8c583802f145a 0xc645278dd287c3) (w 0xbb41f089648bef 0x1ac40ef84ed0a1a 0x4240b085bb0382 0x24f20b0c36b0466))) (q (q (w 0x25a449289611f9a 0x85a0efc9650383 0x14b42ab42ed9d32 0x129432a86350816) (w 0x29fc6ed88830c46 0x2fa45e58359042e 0x58438c8acb0e92 0x426119836b0212)) (q (w 0x21ca0b0d0091305 0x2a944b0860f101e 0x15842dd8aa315ea 0x34aa1f0c6b10212) (w 0x19bc27686171362 0x9644b0845d17e6 0x2fbc1b589f12206 0x30ac44b85bb0ac2)))))) (q (q (q (q (q (w 0x1adc4a88aa3005e 0x42411985e715ea 0xf86358896507c2 0x237c4c682051269) (w 0x18d65518bef02c2 0x24cc4e082d519ed 0x28c44c647639316 0xbc2dd86348fdb)) (q (w 0x4241f08a8f0ac2 0x237c48e89828c6b 0x15845f789f12066 0x42401785bb1546) (w 0x18d42f383e1151e 0x14941f943e18466 0x111c6f68bc28c6b 0x1be2223c3cd184e))) (q (q (w 0x2b842768d190ece 0x2fbc57485f3149a 0x158401785bb1856 0xf8435986230b2a) (w 0x8cc08485331686 0x4064126480f9546 0x117471683911636 0x1ddc49b89c302da)) (q (w 0x1adc407878712b6 0x2d0c11983e10b76 0x14cc2f584a5093e 0x3a123bbcaa30212) (w 0x6940f2850d20f2 0x237c49a41a5825a 0x429c407c1f31256 0x6940e0491d9e4a)))) (q (q (q (w 0xdac01786c112a2 0x2ba42f9891c834b 0xbc0d28c2b17de 0x16543bb8aa3160e) (w 0x14cc2b085bb1686 0x8cc22381a58212 0x8cc2f389f107c2 0x38fa0e0c109034a)) (q (w 0xf341fd8bc30e42 0x6942f389f10382 0x69611983e10212 0x182c30a880f03fd) (w 0x2c1c5168bef14ea 0x2d0c2ca86b11546 0x158401785bb0d72 0x7060d281090a66))) (q (q (w 0x37b419886710df5 0xf346138bc30e42 0x6940e085e713e2 0x25941f081090466) (w 0x1be41998e1c834b 0x1acc31181c195ba 0x8cc38c8b1b06d6 0xf8608481a50a66)) (q (w 0x21cc3d4880b2185 0x40ca223c25910fe 0x182c0b085f38996 0x58655186530c1e) (w 0x1be230ac4470ec5 0x188c4b4896119f2 0x1f1461447639546 0x1be42768e510b42))))) (q (q (q (q (w 0x18544a886c10c46 0xf840b08873150e 0x2c6c1c885870ac2 0x4240d287190a66) (w 0xf8655185bb0466 0x266c82884470c1d 0x5b465646159546 0x21cc22389330eef)) (q (w 0x132c82944479546 0x2a8c30a860f0c16 0x24d40b689e48c2b 0x111c30a878b133a) (w 0x1b6c810828c888f 0x1b6c22389510e32 0x15841b585bb07c2 0x14cc58d83910b0e))) (q (q (w 0x4240d282330e32 0x160c1198d0512ca 0x1dda146c109034a 0x8245ec43e19546) (w 0x2424494893505aa 0x21cc35e895107c2 0x158401786b102c2 0x2a8c1c885870e32)) (q (w 0x18346b989f4888f 0xf84492460d9546 0x18346b98f2087c3 0x376c1e383e110e6) (w 0x1c642b084470db6 0x2c6c4b283910b0e 0x8cc14687190a66 0x341408481a50b76)))) (q (q (q (w 0x8cc08481a50b06 0x27343c489928213 0x254c5f941a595da 0xa367d189a08467) (w 0x3cf21f0c10912b9 0x18dc842444787ba 0x438c208460d8aae 0x24ac67989408823)) (q (w 0x11742678aea8c2b 0x23cc4c5898d11f2 0x206c22347779546 0x202e054806a8f8b) (w 0x31c2407c45d04cd 0x3554715491d899a 0x12c03f817c92a7 0x2a1c25b85a10bfa))) (q (q (w 0x1334308887315c6 0x247203fcaa308ba 0x1fc478417d9546 0x3e9c0be407f9292) (w 0x5f64b0807f11ea 0x5f23e3cbb70f8d 0xe14480417d97ae 0xe165518a8103b6)) (q (w 0x260c4c5880f11f1 0x24765218b30901f 0x12ec4adc4ed18c5 0x26c6551845d17e6) (w 0x270c39b856f09fd 0x45c0ed81711362 0x10e42628a7b0faa 0x1dec51686050ac2))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c29f8bef0f4e 0x3bd239bcaa30126 0x2a8c2ac855d09da 0x274e5f990ec9363) (w 0x8ce4ba823312f5 0x3b9c532891b12c1 0x262a4f2c1a5030a 0x25843868bf30e6e)) (q (w 0x309427681a521ca 0x279449d89510c46 0x1cde3118c2509da 0x13b45328b2f12c1) (w 0x425c4e990e493cb 0x168c0b2873713ca 0x8cc7738c2b15d2 0x69461284ed0d6e))) (q (q (w 0x1b1c2f681090b76 0x2a8c359862317c6 0xe241c887de8467 0x312c5d686f50e06) (w 0x2a1c2b088d112e2 0x25a422e85a11d22 0x1cde5518bd70c46 0x25a422e826711e9)) (q (w 0x1be43a186dd05ee 0x3ab439b84ed1896 0x25444b08bd70c46 0x127c7e986b70b76) (w 0x188c5f185e9094a 0x17b40c28a650d66 0x244239bc23307c2 0x328c1c78c811ec6)))) (q (q (q (w 0x31440f283bf0266 0x614532873703ce 0x1cde2f683e10d6e 0x15844d88a1f2151) (w 0x1684748809310da 0x23d24d8caa3127a 0x1be43a186dd05ee 0x99c4d884ed1896)) (q (w 0x2584311896908ba 0x24ec4a88bd71363 0x127c7e98ead0b76 0x8cc1f085e9094a) (w 0x1cdc359862317c6 0x8ce39b8ef10d6e 0x259239bc18514c9 0xedc84a42338466))) (q (q (w 0x1fcc51285a29277 0x2d8c615877b15d2 0xbfc49d87ab12a2 0x127c252824d058e) (w 0x13b47e98bcf0bd2 0x1acc3118be3184a 0x1adc2dd83e1076e 0x93655185ed0466)) (q (w 0x25447d4904b1361 0x119c2dd893b0f56 0x129424f8fd31d5a 0x2f8c4ae85e91f1a) (w 0x42435b86b30c46 0x259411985ed049a 0x1d6c60a870e8467 0x2c245b488d10a3e))))) (q (q (q (q (w 0x16841d38869150e 0x2a8c342845d197a 0x23442fd8ce2849b 0x226c44a8a75114e) (w 0x17ee55184cb0d0a 0x13b42fd8a8b0a3d 0x25cc4be897f049a 0x16ec4ba897b1302)) (q (w 0x254a126c1a50c52 0x25a22fdcd551eae 0x22be129870f915e 0x10a0becef102f9) (w 0x355c0be8211051e 0xe1c0c681851b16 0x10e0d385bb0712 0x328c0f3830102f9))) (q (q (w 0x10c0de83bf071e 0x15742f4849f094e 0x183431b852d0dee 0x3f4c36081a70b76) (w 0x4242f68233049a 0x25ac22e8d2c8087 0x3bbc49e809312d2 0x165439b896112be)) (q (w 0x254402185610a66 0x8cc1268fd30d82 0x4292021c1090bda 0x25844af8c4120fe) (w 0x2702306c7371af2 0x3bbc62049538996 0x1836306896112be 0x257c7778fa71d21)))) (q (q (q (w 0x15842ca873712c2 0x143455181a50c1a 0x10c5f18c2509da 0x4242dd824d1fa6) (w 0x2e42021c2330bda 0x29d445384e907d6 0x696265889b112a 0x9361b1803b02c5)) (q (w 0x1fa1f5c1851015 0x69459e4385870a 0x254428f82d50996 0x25ec4c0897312fa) (w 0x63452141a592ea 0x71a28fc3870716 0x18dc2ab460d9506 0x240c690569017))) (q (q (w 0x226c0c48e9c9137 0x12e422e89528313 0x62244dcaa30976 0x362425385871b96) (w 0x3bc45b183848313 0x69c2dd816501a6 0x25444b0905717ae 0x157c7738133003a)) (q (w 0x62400284290f86 0x161c6c489d5094e 0x185c0d28dcb1016 0x8cc2f680430d82) (w 0x25820c4c5bb0212 0x2a141c682530e1e 0x76c03f43858c2e 0x3bc45b18a1f0e1f)))))) (q (q (q (q (q (w 0x5942d180d310da 0x202e55181a70b76 0x2fa43a6821506c9 0x2584405838d04ee) (w 0x353c86e812f003a 0x25440018bd71af2 0x40dc30749539dce 0x6142d18a8710e6)) (q (w 0x26c65518bd702ca 0x25844d888af0719 0xe144a985610b0e 0x1bc42f4849f094e) (w 0x624276852d0dee 0x10c3608617034a 0x16ec08482330bda 0x7947b18b248313))) (q (q (w 0x27d422390970412 0xb5446e8b3d1046 0x266c4ce895720aa 0xe165eb89a11306) (w 0x97c4c582871319 0x2b8c411887307da 0x10341a2889b1092 0x1bdc37985570e9e)) (q (w 0x328c7b1838f11e6 0x37f40f3800900f6 0x203a3a7c95117ae 0x23cc5b1807f12aa) (w 0x156424f811701b6 0xd147a1824b0bd2 0x2fa43a885390de2 0x16ec5eb8109206e)))) (q (q (q (w 0x1d3c70c8aa312a2 0xe1432b81a71dce 0x16ec30b8109034a 0x21cc57182c08e9f) (w 0x1ec7b189f50c16 0x2a8c51a81e70012 0x1abc69c89c4915f 0xe3c37e82530e06)) (q (w 0x2a8c3078873112a 0x1ec206889a91bb 0xdf409a806b0abe 0xe4446e83171486) (w 0x2a8c307887315c6 0x262c22389c09137 0x226c2768e9108ba 0x40dc307887f1046))) (q (q (w 0x2a8c1c88617115e 0x264c22389ca9137 0x161c44d8960915f 0x2f5c23e874f0ac2) (w 0x25440e281bd0722 0x6241df83bb042e 0x8cc2f68617034a 0x1b0402185bb0212)) (q (w 0x1fc4ed880e8e9f 0x45c4798ef116c6 0x157c4ea830103ce 0x2cc437b8c3f0f86) (w 0x1d3c0018429070a 0x6f40e283bf12a2 0x185c0d281890722 0x8cc0d381090b76))))) (q (q (q (q (w 0x2a8c36085ed17ae 0x243c2c3827280ff 0x1a145c88cbb114e 0x254422e82d50996) (w 0x25ec4c0897312fa 0x1f145c5418992ea 0x9ce37a8bac834b 0x85c70c83858206)) (q (w 0xe241c58a4304d2 0x1d3e7568a851d3a 0x1d3a3e2c2d50229 0x1d3e2dd8189212a) (w 0x7440582730711 0x353c86e84ed025e 0x25443a78d79187e 0x129c24f8bd71dce))) (q (q (w 0x9ce2dd818912c2 0x2a8c3088ad7101d 0x440c14389928e9f 0x27d43a790a52066) (w 0xe3c5218f6311e6 0x2f5c39b81e71946 0xa1c483480b92a2 0x3ef418089031202)) (q (w 0x2d2143c25300c2 0xe3c0358385049a 0x3bc414340b5800e 0x94c03083010eee) (w 0x2f5c48e8217016a 0x202c77389511d5a 0x2d61df83911dce 0x85c6ca86570c71)))) (q (q (q (w 0xefc05a80030852 0x258413981bd0386 0x62475684a7093e 0x2a1448e40b58b76) (w 0x2a1400390568387 0x9362c38ead0386 0x40dc3078a89123d 0x15844b08165030a)) (q (w 0x93400290571546 0x3ab42538bd70b76 0x1d7c12f424d8b0e 0x1fc43fa8ab514ea) (w 0x1c0c31c82190572 0x85c37c88f30cae 0x1ec2a98c9d1ec6 0x2f5c0f381e5123a))) (q (q (w 0x262a12fc9511d5a 0x22bc4b584471716 0x21fc43a8823156a 0x254412f90370c1e) (w 0x161c2b08bd71dce 0x89431c425f9546 0x97c21482170cae 0x9341c881bd077e)) (q (w 0x17a40c48ead016a 0x10c360807f17c6 0x11f42f681090b76 0x29d427440438466) (w 0x10e021896480ff 0xe2c5958269042d 0xfe41228a85123a 0x1b044ae83b707f6))))))) (q (q (q (q (q (q (w 0x2d62f680430212 0x7462080d32095 0x353c86e849f025e 0x6262dd8fd3174a) (w 0x157c299812f0b29 0xbd454b4225987e 0x21cc61883fb0c16 0x62454385610b2a)) (q (w 0x25841db81650b46 0x129c27685bb0822 0x10a4112852d0bd2 0xfea0c4caa31fa6) (w 0x6241c58277051e 0x4244ae8003076e 0x17b4360895d1276 0x2d408482330086))) (q (q (w 0x2ab471840b592ca 0x15846f04189876e 0x267447d8ba9203e 0x93655189a12002) (w 0xe2402d831520ad 0x2a140e1838b1d3a 0x38c202dc467076e 0x244c0fb824d205e)) (q (w 0x70e23383b71282 0x3b945b1904b0e1d 0x21b450f8e471546 0x9361ac9023123e) (w 0x9340b28fc10715 0xc0e183fb07f2 0xedc0d385bb00b6 0x16e49d895108ce)))) (q (q (q (w 0x2d44b2895d0312 0x8cc2f681090086 0x21a45848ce28087 0x25e422e863d0b42) (w 0x25ec4c0897d12fe 0x2d655185bb12ea 0x319a0c4cb392211 0x69c39b817d013e)) (q (w 0x5f60c28e56813f 0x70e59c90371235 0x70c126c1851de5 0x1f1a04fc09f12c2) (w 0x257c4b0870d03f6 0x6f401889e521ca 0x16ec04f85fb0722 0x13b405a84110dbe))) (q (q (w 0x4242f68233184a 0x2f8c2f484a7093e 0x10c36280430c46 0xd74838409f8466) (w 0x201c8848960837b 0x16ec05a809f1276 0x8cc20885ed0212 0x188c5f18c2509da)) (q (w 0x264a04fc9650086 0x2eba05acc8909ca 0xfaa0e1cc4b0dea 0x97e12690bf04da) (w 0x327454388731069 0x158431186f90ec6 0x29d477884e884e7 0x9cc381875b11b6))))) (q (q (q (q (w 0x25c405a896b0d0a 0x622139c58712d2 0x97c1398c4b09da 0x2d42538fd308fa) (w 0x188c5f185e912c2 0x10c04f810912ba 0x1b142dd85ed0466 0xfea05ac2330086)) (q (w 0x16c1db8189957e 0x4244ae8ead016a 0x10c31182330bda 0x1af4021c965013e) (w 0x27e0fd84e880b7 0x312a05ac6b10085 0x3a5a084c52d0a66 0xe241c783bb0cfa))) (q (q (w 0x281c86e817c8467 0x312c11986f70d02 0x8ce0c287370b2a 0x25844b5809f1279) (w 0x42411985bb013f 0x2f3c7738a2d14ea 0x129424c895f1546 0xf842f681090bd2)) (q (w 0x2d402186b91fa6 0x154c0ac423380b6 0x8942ca8a47003e 0x168c2768c4b0dfa) (w 0xe240b281b7150a 0x2a8c08483b70b76 0x25ac5a58966844b 0x85c17988f512de)))) (q (q (q (w 0x2f0c61883fb06ba 0x2ba44538225062a 0xedc5e78c2b140a 0x2a8c49d88c712a2) (w 0x10c35c80b51fa6 0x16c2f683e10466 0x2ba455a88ea80b7 0x21d404f40b59546)) (q (w 0x5f44af8971016a 0x1a04138800921ba 0x13b428687030de2 0x2f5c6258baf0386) (w 0x3d8c85289e8813f 0x7940f381330012 0x2a8c0c285611c02 0x79451a8d6e816b))) (q (q (w 0x254416a80b504e2 0x3b9c4b5895f030a 0x39bc1a68f4c816b 0x2ad43c88cc31976) (w 0x46422f895f1046 0x418c43f88750236 0x24f4486860f1406 0x2d44b8903712d6)) (q (w 0x27c2b0858712c2 0x3b9c4a88bd70b76 0x16c2f686b11546 0xf8435e8499094a) (w 0x3f4c35c81090bd2 0x295410b409f8086 0x1c741c3826b016b 0xedc3588baf0386)))))) (q (q (q (q (q (w 0x231c3ab896082fb 0x1ac40be85612046 0x1af41f0893b08ce 0x16c2f685bb013e) (w 0x10e02186b91fa6 0x14e46e58be91e19 0x2eac08a405b8a5a 0x10c4b2409f9986)) (q (w 0x5f619683ae8087 0x70e4948f691315 0x1acc4b584cb1e3d 0x25bc492895f040a) (w 0x89655185bb12c2 0x2fcc5f784ed1899 0x25a44af82051546 0x2bd44b08965124a))) (q (q (w 0xc411285bb1686 0x18f43e2422587c2 0x25844b7896712d6 0x1af44a886b10467) (w 0x401411286b90b76 0x18f408a422592be 0x9ce1e1909484bf 0x17f427f81711279)) (q (w 0x2ba4262856f187a 0x30ac78f8bef1a56 0x25bc4b48bf309da 0x16ec29f896512c2) (w 0x10c457a85e70dbe 0x2a8c02182251a0a 0x254435c8232850f 0x16ec14386b10d7a)))) (q (q (q (w 0x8cc84a8eee8467 0x10c11283e10786 0x282c824423392be 0x9342fd42879546) (w 0xf0c1198ee71672 0x8961f08043044a 0xee45998f390311 0x10c1f082250467)) (q (w 0x41c71f87b2849b 0x2a8c50242f58772 0xbd43908bc28603 0x3c621c2c6b30772) (w 0x198c21487c31d8a 0x2a5c1ae8009051e 0xfec1fc8f05047e 0x1acc1c28a631592))) (q (q (w 0x10c1f082250772 0x127c2528660847f 0x4243628f390bd6 0xfae02183b90c46) (w 0x25441f5823f03bd 0x77e1f08225049a 0x77a11fcbb91785 0x1bcc78d41df9686)) (q (w 0x93633e86711e32 0x2f0a1f5caa3110d 0xee443e84118772 0x129424c868104d6) (w 0x93479c8d1d0bd6 0x10c11283e103be 0x2a5c147851e83bf 0xe146188a3707f6))))) (q (q (q (q (w 0xe161dc8d050bce 0xe143118f390821 0xf84021822503be 0x2a5c1479082870b) (w 0xee46188a3707f6 0x93479c8bc28823 0x179c6828411070a 0xf8411283b903be)) (q (w 0xc61f080310086 0x261a0efc24518c9 0x3f0c76f81c38386 0xb1403d901d1502) (w 0x194c71a82430c76 0x1ec0e142259546 0x8941a2824107de 0x21fc43c88231612))) (q (q (w 0x194c4fa8161127a 0x5864b081df2026 0x36c753824b1c69 0x85c0f281df02c2) (w 0x129c2b08587193a 0xe441e0837d093e 0x2c6c58f85eb175e 0x2f0468e8ead0df2)) (q (w 0x16ec35b86c10c46 0xc45a1871907c2 0x14cc02d41618086 0x2f643a7898680b7) (w 0x23cc3298f2113ea 0x231471a41c39546 0x70a112c2170cb6 0x15847a1824b01b6)))) (q (q (q (w 0x1c6432b8be91c6a 0x8946b886c512a2 0xef41e0849f094e 0x2c6c2f583910ed2) (w 0x1c641f085bb00b6 0x16e0b080430062 0x4240b0cd6d1635 0x10c018871907c2)) (q (w 0x14b40b041c39686 0x2fa41ad81c304c2 0xf8402d85871596 0x16e02180310e32) (w 0x188c58f906503c9 0x2ce415486c11c92 0x1c641f0805b1dce 0x263202dc0430062))) (q (q (w 0x23cc7908bd9022a 0x36c551856112c2 0x127c2dd863b049e 0x2f644af4115894e) (w 0x3b9c4a888f31e42 0x36c55185610722 0x77c08a8e350496 0x3b9c4a885bb0d62)) (q (w 0x129c24f83910d7a 0x85c5f485870bd6 0x42458d83bd0782 0x16c1f086b91686) (w 0x16e01880430e32 0x4561ac908913bd 0x12946c48acb17d2 0x16c36d83b91e36)))))))) (q (q (q (q (q (q (q (w 0x10c018871907c2 0x28dc0a4860c80b7 0x2b745d683171d9a 0x3e0c08386230542) (w 0x36243a486550cb2 0x85a0b0c7190786 0x5ac34f86771916 0x179c7c18be702c2)) (q (w 0x4541e18d050e32 0x3e0c5f387490cb2 0xf0c4298d051b12 0x1c6402d85e70bca) (w 0xc602183e10062 0x762021caa313ed 0x2a8c0ee405b9546 0x5865518546822b))) (q (q (w 0x183a0e1caa30c25 0x2a8c0ed41d99546 0x77655185a483b7 0x1842112caa30b41) (w 0x2a8c30542419546 0x936551854a8487 0x1522130caa30a99 0x2a8c2d342a19546)) (q (w 0xd6e5518a408553 0x12e21c2caa3096d 0x2a8c25d43e19546 0x117e55187d68823) (w 0x2f6223ecaa317dd 0x2a8c2f744b79546 0x12ee5518a088973 0x1f3a272caa31815)))) (q (q (q (w 0x2a8c3ee44ff9546 0x14e655188e48a3f 0x28b22a3caa31855 0x2a8c3bd45499546) (w 0x15365518cfa8a97 0x30e22d0caa31a45 0x2a8c69245a39546 0x169e5518cb28b4b)) (q (w 0x34822f2caa30dc9 0x2a8c52f45e99546 0x17be5518d7a8bdb 0x34ea2fdcaa31f1d) (w 0x2a8c506460b9546 0x183e5518e508c1b 0x2842308caa31599 0x2a8c6d546139546))) (q (q (w 0x19865518c688ca7 0x1e9a331caa31ab5 0x2a8c50946719546 0xb0655182c08d03) (w 0x238a372caa314f9 0x2a8c46946f19546 0x1c365518d508de7 0x3c8a387caa3186d)) (q (w 0x2a8c78f474f9546 0x1d6e55187d88eaf 0xda333caa30ccd 0x2a8c58740379546) (w 0x1dde5518f8a8ec7 0x3dca3bdcaa313c5 0x2a8c7c447a79546 0x1f165518ee88f67))))) (q (q (q (q (w 0x15023e3caa31d91 0x2a8c19445419546 0x1f3e5518fe08653 0x40f23ebcaa31c71) (w 0x2a8c80547d99546 0x50655181408fbb 0x3ec22cdcaa30b35 0x2a8c2c947f19546)) (q (w 0x202e5518a2e8b27 0x41ba407caa320d1 0x2a8c70848359546 0x21a6551906c90a7) (w 0x32fa43acaa311ed 0x2a8c59148879546 0x22be5518c2c9137 0x239a462caa31c19))) (q (q (w 0x2a8c32748d39546 0x236e55190928c9f 0x417246ecaa31a71 0x2a8c36748e39546) (w 0x23965518a1a8d9f 0x3eba473caa31f9d 0x2a8c62a48eb9546 0x23ee551908c91ef)) (q (w 0x3a42450caa31141 0x3f7c2a4490f9546 0x247e43585489237 0xd7c396865b1c79) (w 0x84e36d82130cb6 0x1852396c85d0499 0x26544d0899709ee 0x16c60389268c2b)))) (q (q (q (w 0x24a61f08960924f 0x22341dc83591629 0x994660888c92a7 0x20c08a495392a6) (w 0x255e040811492ab 0x7224b9cccb07c1 0x15dc418497580de 0x10341f0498b8ae2)) (q (w 0x117412c86e49363 0x274e53b81c28dcb 0x229c12084930da9 0x37524edc4d110e6) (w 0x277e3a8874d0cb2 0x9024f1c09307c1 0x2e2a4f2c4c50b7e 0x3b3432f49e98b76))) (q (q (w 0x28160b381da93ef 0x70a503c1190f3d 0x23ac26587cd10e6 0x147407488269413) (w 0x283611882b29417 0x14400a82311d6d 0x76c15c82b701c2 0xc9c50f87f7022a)) (q (w 0x284e57282409423 0x8824e9c9d31625 0x28441f84221941a 0x90a506c82307e6) (w 0x1e1c2b4854914ea 0x286e54b83fe9423 0x28960e489d502c5 0x28b60ad89d501b5)))))) (q (q (q (q (q (w 0x7420ddc1bb01a5 0x287c28f4a2f819e 0x28de0cb8e629463 0x3fca520cf6316ed) (w 0x60c0e44a478136 0x1a745d14a4d80de 0x1fc61ee87f0949f 0xf8252ac2590b45)) (q (w 0x297e26581c315ca 0x293a534c3a9088d 0xb5c4eb4a4f88d6 0x16da4ebc1d31dca) (w 0x379c4c34a718336 0x27a61c889e894f3 0x16b626086bb0b59 0xaa253ec4f707d5))) (q (q (w 0xce43b74a8189ee 0xa5c14e80da9507 0x2a1622e89c2853b 0x2c52544cfc70d2d) (w 0x22b418c4a8b9916 0x2a3e43585fc951b 0x2a8e13b80691da9 0x2a96145828306f1)) (q (w 0x25a2566c52512bd 0x1d2256bc9670c32 0x2bae62e87499926 0x2bb6351869917f1) (w 0x321a288cab70a21 0x1b7255bc38515e6 0x2a8c13a4af19ee2 0x1a963528db09547)))) (q (q (q (w 0x2572579c3011aa5 0x13dc1304af59712 0x2c4e23b85b8961f 0x21a6434892712ed) (w 0x2582493caed0ed5 0x2c242a549778d6a 0x15b408e82a095db 0x2bcc5848a3e823b)) (q (w 0x1724863456d8a96 0x98642e8260947f 0x3f6a58bcb7b0a8d 0x171c2e282a90bfe) (w 0x2fcc20b840f15d2 0x13dc22e88370a8e 0x105e1db8f48881f 0x152a2e2ccb90a3d))) (q (q (w 0x60456345c79766 0x2c7e2e081d8906f 0x2c8e3a2833d06cd 0x722592c0c52005) (w 0x2cf60048b2f8216 0xfda5bdc3b70715 0x2da42a54b8986b2 0x1dfc1808c34971b)) (q (w 0x8c1154ba58d0a 0x8ae6c78aca8047 0x9025d4c5c109d1 0x220c5454bad89b2) (w 0x70a5d8c28f0536 0x170c0ee4bb38996 0x85439281069773 0xef4604876c9777))))) (q (q (q (q (w 0x2f2e42385489783 0x322c5958699119d 0x11742e346999bda 0x16ac07e85128b8f) (w 0xd0456948cf8a5a 0xc5410a86b11b7e 0x193e4c7864e8683 0x13dc4c7c45d0551)) (q (w 0x2f3e4b2896112d2 0x209a5ebcb7703c9 0x21ec072851b009e 0x3c43587cf0c1e) (w 0x169c2a487d503b6 0x19c423e843902ce 0x209e24384648c1f 0x13400782571669))) (q (q (w 0x1f542d381db06f2 0xbc2a3880d0a92 0x158c2b3883090f7 0x2ade0418ab697b3) (w 0x25bc3c28b4d12cd 0x21365e5884c969b 0x215e1fd885707f1 0x19c25f3c1f911e9)) (q (w 0x2ee25f7c7810ba6 0x1cb42a44bb982da 0x7925f9c4150e5b 0xbc3064c079522) (w 0x1bc638286f09817 0xfbc16c82dd144d 0x13bc0b042dd87e2 0x134c26b8ac289df)))) (q (q (q (w 0x27d422e8ab6944f 0x2ade48189c1133a 0x74c54e81f11149 0x2be459c8546953b) (w 0x2e365c6866e9823 0x2e7260ac3e312c9 0x286251bca3704e2 0x112c06a47a58f4a)) (q (w 0x34ba01fc40b007e 0x235458c4b9d892e 0x111a610c007033a 0xe40af47a58f4a) (w 0x309c59588569853 0x30ae0c283c30716 0x30b61e181850715 0x30d61fc833110ad))) (q (q (w 0x5640ae84511729 0x30de1e18c8c972b 0x16a442c2711109 0x24c2084a019402) (w 0x310635089a09873 0x2d062db8b410b71 0x1f7a626c4cb0ec5 0x253a3efc3f11036)) (q (w 0x25244a0894b19c6 0x31562b588ec9037 0x2a9c23e80490541 0xb545c840498a72) (w 0x2c3e20a8b0e98b3 0x9da62ec49d19c1 0x2612149c0d50526 0xf744af498594f2))))))) (q (q (q (w 0x318e57c854914f3 0x145a632c5c30ce1 0xea44774c678a5e 0x26a42658c7698d3) (w 0x28c6518813a98df 0x25aa638c5c10a81 0x133c1f04c898d66 0x323621d8648899f)) (q (w 0x25422a9c5531db5 0x1c6471f4c998d86 0x328e5bf8b8a9943 0x3742656c4ed02c1) (w 0x8547464cb38bbe 0x32f66d186ab1973 0x311265fc56903b1 0x32b2665c4070a06))) (q (q (w 0x34c42744cad882a 0x177c7eb4cd78996 0x33be39f81ea99c3 0x2fe267cc655155d) (w 0x2d640044cfb89da 0x1fae3f58e2519ff 0x352a681c3cd1e91 0x1eac4b54d118786)) (w 0x1be638c86f88f57 0x221a1a0c6b70681 0xf9447548878f02 0x11d7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(17,126455515504783),(21,118211594215559),(22,1121529913650340019),(23,516155),(24,1094496220117393614),(25,3033022500816123363345640462213086264139325454),(27,4722848401019082522671),(31,537330057645358923178858102924),(32,1049431081818857606),(33,38690090862202111517982752),(36,542264285573814571098813235222),(42,20771479608894411059501318760839897102),(45,10551816850933027127318),(59,66498447197157976588845200),(60,918831641232777354),(63,1932106368723574816),(75,23575750664013640577925126),(79,5050854815561786180684566646612000),(83,62871780364736984255660168),(88,1892398),(90,1121515067424538796),(91,117658348617879),(111,1925166),(118,106115422945461),(119,134700644655253),(129,7969961829221736317074),(131,9335151511563211866284),(132,8486497687635838484680),(134,990894734506696851),(138,10551816850933027094542),(142,12618117929806504124441),(146,3172948079714691530758),(155,1657386792527913033),(157,10551947470165694996494),(160,8782503735888970096005641551355918),(161,106115355795602),(162,15436898479),(176,1540279456911474758),(181,1139547611231772898),(189,1824007880823758854),(190,37481017220918218510893084),(191,27202970889757340920266758),(196,106115490021551),(197,120407060603014),(209,17531121683048928624328710),(210,2596457948433337581045924848066592),(215,131949516365927),(216,386576056749472643801173466243810168381466),(221,66800826086393288456257672),(222,7121285482350571135129),(224,626472924513779036704038428858),(225,1585337443484827680),(234,7018560508610361091499881717309471),(236,1585337443753328672),(237,10551816850933027127310),(238,1558296054712582170),(239,76473745663680668939722921),(246,711654513233231905),(247,86441553689107622403383310),(250,4237642543515028428393852329292736487647207468),(254,911200342474988358849300062256),(255,1080977170870444062),(263,222104838832168),(265,1121529364297031849),(272,6125540258811272052672876463357994),(273,788223404620783751),(274,1558296054712647754),(275,616564265785070719723181252782),(276,100949475365900790123339790),(277,9335174031208602861721),(281,1139544309341053103),(282,6494042137350181625991),(286,13208386729564038815782),(287,74962256122560483270262928),(288,1585337443753263136),(289,1585337443753328720),(294,1540279456911376406),(303,36574175471424535349559328),(304,1932092074401251350),(307,38689020784402751794970641),(313,139100771573917),(316,927827294809628700),(320,131955422773392),(323,614090802635468669987062267936),(326,9298086840439994327101),(329,4746598883509989897574609851596936),(334,936852637952909448),(336,1540279456911474710),(340,1558295504352788506),(343,106115557187752),(346,53199082445646305766228104),(351,37783101309053563033845792),(352,12323478996806590398478),(360,103366643761299),(366,7870367246532081400369504906903569),(369,33851841631294956146851856),(374,869293695672983697),(378,626472622282310626644432740504),(379,132503232192657),(384,27717009470),(385,76170997623370205348618379),(398,134704335896755),(404,4612082370932885618717),(407,126034796609696959604080660),(415,136902151209113),(416,133606837543093),(425,299606879753503323454850826265),(429,1020099166546521173416250572832),(436,63145794036037720617211347521329856569),(442,1414163272303001642),(443,1414163272303001626),(444,1414163272302936090),(445,1414162721943142426),(450,1504246261309063182),(469,126039482375444899532595231),(470,14905532195049333653533),(471,37478951172067865624117276),(488,9335174031210683146397),(491,76171477090079192420417688),(492,76169411027718040785748122),(493,562985691509030944),(496,1504246261309030414),(497,12618090910408166268998),(501,4722780864068645797914),(506,2361439975203838165016),(512,87421711663243),(513,216059672625224),(519,2596457949037800486361735711146015),(520,1504245711217672206),(523,869297544165040273),(533,1925222),(544,1823999081979174918),(545,1094495120404390089),(547,96718788444595699669393440),(550,96217938968711),(556,1873559573567758368),(557,87420771901521),(559,4722645723640808783886),(563,1121502422637977753),(569,7600896314770914394139),(574,576511335744389152),(575,96217938993287),(576,599233709255209296722970951818),(584,134154512908402),(586,1020100375767538236669171064861),(593,124258908258418),(602,118208171581587),(603,27808540770861508565794848),(604,1585329197147226129),(605,4612231017210124419128),(607,66196621656182437750923407),(612,136902151110825),(615,12322933991431280402446),(622,116562259992721),(624,132505379938449),(625,11585037196439035723823),(626,10551803340134145040406),(627,7302553858654636807933867944697928),(628,1585329197416046624),(629,131955691233424),(631,6936809416135599331503817682403334),(633,6494033123002691993736),(638,916177787583101432530488442964),(639,4722911482202137542712),(648,599232500292505204447992463560),(655,28992077886),(658,136349642924089),(660,120410617782426),(668,28186771518),(670,1135026962529230864),(672,316940458708607755516733816863),(675,27918336062),(676,28723642430),(677,28455206974),(678,827042477460455760500823244872),(681,1035947224662728838),(685,136902151102633),(690,1053962723153666195),(694,2596448044912359161173876716994592),(702,36271058496239748084465688),(712,136354006220952),(713,2596455474971368998528150107832352),(717,38688983926936803318423577),(720,123624987840968476690931730),(721,576493191252230170),(722,846853145309220565352855535686),(723,4722645723640808816662),(726,8154397743114857177230),(738,4722659250934311747616),(739,38689611206323248063561770),(748,37480131907821365445066780),(750,121510733349021),(754,7708172398800220013494626989596701),(756,1504253408134668358),(758,4612172451171568713757),(759,6774587278111916776881606179225670),(761,8855301930077360087073),(762,7140032177226189398194074075979808),(763,65288857254216050618286216),(764,316940458302666779409885904918),(765,27717009467),(766,12765628834750780792858),(767,12765628834200420605963),(768,12322888959833724805134),(769,1012721393541556220450100592650),(770,4722722293080878473238),(773,4464526432741718720537),(774,576509136184262688),(775,316940458708495163874970165277),(776,4612194984016132833342),(777,38689869460746876463071270),(778,7018337710537631101633530939990094),(782,73450730012249808406995078),(783,1892458),(794,792356584151846177842567446560),(804,36271648864101102483046444),(805,96217938968721),(806,102816350888050),(807,7018312956572696246457826399485978),(808,297139463225581012236298698758),(809,4722888963654916128830),(816,4464634540574997348384),(817,4722659249284238802973),(819,63145347830456800377835441619514777626),(824,576511335207518240),(828,130305953980587),(832,4464634545523806371902),(841,33853944816841031007174696),(842,792320314938127972792055300143),(844,76473450263543670596026540),(848,1504264403250921486),(850,1139543211641249949),(855,13355924648408021327914),(871,316949224232461206070567043104),(877,139104932995265),(882,2170443156859309931684232843091982),(883,109412029908191688335450154),(888,38690238458685345057439806),(889,4612231017210392854588),(892,1139547611231699154),(895,1433712),(902,4169432583401338306577),(903,576493741612089370),(906,7627107077052457967525339045756980),(916,1139543762806513837),(917,626472622208523650349258932396),(918,4722762847470307754006),(923,968376734893449369),(927,103366643605651),(931,13577348635934797389872),(932,75264635318065312367788238),(935,544983938792669216),(939,544986137815924768),(941,4612194984015730008106),(945,4612194984014522073136),(953,76473708738656327737770163),(955,4612194960923368480800),(956,1139543211641364653),(957,4722659250934311682080),(968,213856219643910),(969,117657945956491),(970,216055242899462),(971,218254266155014),(972,213308745809960),(973,220457719136328),(974,222652312666118),(975,224851335921670),(976,224853617901608),(977,113256610586695),(978,316946806196314003678341488672),(979,4722776354420160725021),(980,3547451),(981,10604118079),(983,111225640025577860217970735),(984,3350797),(985,38689869460746876731506730),(986,3318031),(988,3514641),(989,3547409),(990,111526358554691710335696904),(991,3186967),(992,1000352270272777440785355505693),(993,118211594018951),(994,563000536862277664),(995,4722645732437975711782),(996,3514653),(997,9298249016208954138736),(998,3383583),(999,4722776352771094609946),(1002,3514655),(1003,576493741612023834),(1004,871584748658467005222938705952),(1005,216057524879400),(1006,292768064599359517),(1007,2596457949339441528347698817007648),(1008,96217939001489),(1009,990912328437547147),(1010,3186987),(1012,218258695880776),(1013,120407194804369),(1014,8855301932278463569979),(1015,316932297315451575566866841614),(1016,508942496047685664),(1017,3481903),(1019,3547439),(1021,9335174029561080512725),(1022,3186995),(1025,3350835),(1026,3285329),(1027,1294399),(1029,153519073715405641344901922830),(1030,3416379),(1031,38690090848697359949873208),(1032,316940458708612265713833828383),(1033,136347831410803),(1035,136355885244595),(1037,911200040096166714917453103134),(1041,3547457),(1042,3318087),(1043,12175256457150223441930),(1044,222656742391880),(1045,94909310753730187271462938),(1046,139101174177937),(1047,562999987106463776),(1048,224306009833544),(1050,38690238436166247341850686),(1051,87421711753363),(1052,3187019),(1055,126449676312647),(1056,7969898747490334834833),(1057,1121502422705234089),(1058,102815008792726),(1059,3514703),(1062,316944992623171196288982704190),(1063,186372858675272),(1065,1504245711217238030),(1066,940909693458729988909940834361),(1067,106115490021547),(1068,121508115734677),(1069,1657386792527921231),(1070,3514711),(1072,777460801270952862130324717608),(1073,13356005721448725102666),(1074,12765628834200219279389),(1075,1139531114798727325),(1076,708167595791297905581151739926),(1077,3514715),(1079,1040449725516685447),(1080,1378133375638200343),(1082,5801308944721869720671272428625942),(1085,21269818298956882983922769333749760018),(1086,106115489955993),(1089,1139547611231781052),(1090,1058449279075737739),(1091,1585335794216992797),(1092,3481959),(1093,9187347846801613250732),(1094,1139516821147680944),(1097,623997044361407791259945992392),(1098,3383659),(1099,3416427),(1100,13872496542763753201720),(1101,4722911475605067776056),(1104,5131994362031248920666086989824032),(1106,792320313167227029267520159773),(1109,36574286196933771584536624),(1110,139102986346675),(1111,4722929481205739159581),(1114,3416435),(1115,3449203),(1120,1139547610761617589),(1122,38689795660251537076518944),(1123,11678236735),(1124,3449191),(1126,36573880323514957748928556),(1127,121510397894811),(1129,4722659247634904252433),(1130,1053958323832209555),(1131,1892430),(1132,708177872841365309530366246959),(1133,38690238436154151438614560),(1134,38690238436154701194428448),(1135,508957341333971006),(1136,1058466873409683661),(1137,4722875438011351810080),(1138,38690090848697359413002288),(1139,38688983814345163366719510),(1140,316947410474810426097557692478),(1141,10551893420373096783894),(1145,1080969473349263407),(1147,542278793643060783018334748694),(1149,1585329197147217937),(1151,1080990364070625361),(1157,1117012562409136157),(1159,38689020838453646253965344),(1160,105563317993505),(1162,136353804386393),(1165,38688983814330319892619278),(1166,73450877460084016599351430),(1167,23287824446),(1168,1135024764043100249),(1171,76473561187221736735260878),(1172,1504315530608689166),(1181,106115422740637),(1185,990912328639283375),(1193,76473745659151227903410351),(1194,86441110967250403264217105),(1195,86440483710397902728904721),(1196,1080959577744744497),(1197,972895727079022663),(1209,100953275899579284265820174),(1210,8117274542246028517515),(1211,1974350),(1218,846816881224440323224990384150),(1221,224306345377817),(1223,12765628834200420999194),(1236,1080981568514555993),(1237,9298212923638247186507),(1238,1135024762164027481),(1240,1504311682318065678),(1251,9664602193),(1255,1094495120471548102),(1256,1504246261309063238),(1257,316939249376860688774806634513),(1258,14832836817),(1259,11142342353119804121105),(1260,3383655),(1261,15200693639616548700192),(1262,126451958292585),(1263,9187564034978970435768),(1264,8486186887577791701081),(1265,12322785372643577421855),(1266,12987084338676909056032),(1267,116560246309013),(1268,14020520895449146466411),(1269,3449209),(1270,299615645461891771489036132384),(1271,10603470877),(1272,119311441690777),(1273,3383599),(1274,131955220938833),(1275,8855486620552029077654),(1276,1585315452715278367),(1277,13872496542763753201752),(1278,9335174003719671251113),(1279,9187577558973267247317),(1280,13023680556810107043862),(1281,34155548960833047976206358),(1282,86440483764441098257408014),(1283,15089576277628300640262),(1284,2596428230315575206541880887336982),(1285,28110587807869520008265734),(1286,8782600290678562532121020840796174),(1287,1080950781651853342),(1288,544986138285834302),(1289,1508776250087964704),(1290,1058466323519676623),(1291,119311240405195),(1292,13577312604387052888111),(1293,869298093988085913),(1294,13023977843319485694008),(1295,3547423),(1296,1099011914909573335),(1297,37480722275684918531293224),(1298,517514552801962505459857457288),(1299,213310893596689),(1300,11806425149669892284448),(1301,1080983767806247005),(1302,547222695745580433061920735368),(1303,66498631664601462463430801),(1304,38688983814345163366719502),(1305,1094495120471548039),(1306,118210050646163),(1307,73148682898660260387635339),(1308,15089576277628300705802),(1309,114852565094406983399596124),(1310,11142315338119512449038),(1311,8965694149300729634845),(1312,716158662683582609),(1313,1094477525801844870),(1314,4206091864026900660247),(1315,7674777866107433869448),(1316,6774938895399978805198602399047727),(1317,37783101309046414865981457),(1318,8117283551094550700171),(1319,9335142501613366255786),(1320,9335151508261589835914),(1321,2596309380213084992755351517659162),(1322,4722848400468722704410),(1323,1121523864993988761),(1324,1139547611231568050),(1325,990912328102273181),(1326,842269349062525062),(1327,38689795588188994565046286),(1328,1139513522008596634),(1329,118208171548814),(1330,118208171557017),(1331,87421510426710),(1332,792320315381066004991593152541),(1333,113811198828698),(1334,716152614698401838),(1335,106115422945425),(1336,990912328102273183),(1337,96718788228420168709439520),(1338,3514721),(1339,2892097),(1340,12885418031),(1341,3481935),(1342,38689869393186286123597850),(1343,139101174472872),(1344,12765664862997775466522),(1345,1139544860908789941),(1346,9150638968849547518027),(1347,3383643),(1348,307042983687456023622700843014),(1349,1089974476467544234),(1350,1139531664487506066),(1351,15827788350986566361114),(1352,87421711769734),(1353,3099395317540793450536),(1354,139102986444973),(1355,106115288629401),(1356,1139531116141191322),(1357,932332543839166598),(1358,96718788228419618752159773),(1359,106114751766574),(1360,299616551602750575809202159648),(1361,73148646149317538956542123),(1362,1414190210337841178),(1363,3449175),(1364,3383639),(1365,990912328639144093),(1366,106114617548957),(1367,139103053766856),(1368,16644751449),(1369,10403111055),(1370,3416445),(1371,39881586467469552325556749537978343450),(1372,113810125045899),(1373,113812004135051),(1374,869298644347723834),(1375,106114953126063),(1376,842260551291682894),(1377,213310893555784),(1378,96217939001483),(1379,87421510426771),(1380,102815008759955),(1381,1139547611231617208),(1382,136352327991353),(1383,869297544769192109),(1384,1139516821147631770),(1385,8633923006042299809964),(1386,102815008776326),(1387,128658296430691),(1388,986391133402873998),(1389,842269348257251467),(1390,1139547611231699122),(1391,31131758528153741401669642),(1392,86871888756769),(1393,3383631),(1394,2892111),(1395,87421241933958),(1396,3416411),(1397,75264635367604908268863694),(1398,24764219454),(1399,1139547611231748312),(1400,626472924403049029917168238768),(1401,4722659250934043246624),(1402,11142887365091176865806),(1403,2031745),(1404,1572993),(1405,132504104575133),(1406,139104395731117),(1407,9187460452737296728210),(1408,8486340030308973068315),(1409,990912328639307915),(1410,9298212941231439749181),(1411,16644964481),(1412,3481969),(1413,109411541598346),(1414,13355929156955920621615),(1415,103367400792108542871592982),(1416,136351858401432),(1417,986403781007851659),(1418,1089974476467503274),(1419,4722888963653842223154),(1420,8634062630277010899082),(1421,9335151499467107565724),(1422,309520072064607570597802934301),(1423,12987084357369412124704),(1424,113810124980367),(1425,1103501218603802792),(1426,65591937160266257146192015),(1427,118208171532426),(1428,128655343083563),(1429,102816753819802),(1430,118210050777247),(1431,8117274542246364078220),(1432,8633918497494601515146),(1433,1859759),(1434,1918659564040838266886),(1435,32340684347767820887670790),(1436,12886196287),(1437,91277847263391892178780174),(1438,66496713050082214058999942),(1439,13651153631026661179442),(1440,9298145413631751454874),(1441,121510666248348),(1442,990912328639144095),(1443,66499000725604620498452614),(1444,113810125013127),(1445,13577348635934461386769),(1446,13873068562588591915064),(1447,1135026963468754974),(1448,61149599567608196705190767747211780144),(1449,1139544862318485724),(1450,96217938935951),(1451,94018915745931),(1452,120407194738827),(1453,1139531116342493384),(1454,986406529451647123),(1455,116010960453811),(1456,1117027414004408500),(1457,927828394320977935),(1458,139102986403957),(1459,990912328639144083),(1460,3481963),(1461,139104060407989),(1462,9335169527061367455956),(1463,103916332540050),(1464,1103514963975757970),(1465,134706416214162),(1466,716156463526002822),(1467,87421443301514),(1468,133055739748507),(1469,869297543829495962),(1470,986391134678106271),(1471,138553096110173),(1472,7933036814230610911367),(1473,1139547611231772903),(1474,1139544860908855483),(1475,13577871088677286715472),(1476,1121502422705283248),(1477,14020088508102268911676),(1478,4722848421910810181674),(1479,1094495120404332698),(1480,13577366650333239574576),(1481,7969961830324536705174),(1482,8154379716068944035988),(1483,134704738697353),(1484,968389382498336903),(1485,133053592002706),(1486,923349533773119624),(1487,1089973925570625682),(1488,9335142501614171562171),(1489,1090000867967975594),(1490,4612208498113751007292),(1491,9298280542513307254996),(1492,12987070839973460172832),(1493,136903694032953),(1494,12987084350772409008145),(1495,9187577558973267247304),(1496,76473745415953549356310701),(1497,12987084350772140957728),(1498,9335151511563212128460),(1499,2596457950850635696354132704362527),(1500,1558295503815794717),(1501,9335174029561348718773),(1502,136355885326525),(1503,9335043399330544689324),(1504,1139540460647653546),(1505,1116998823077904536),(1506,87421510361227),(1507,136905573728361),(1508,869297544030929050),(1509,22482518078),(1510,139104060383445),(1511,104580717454789895864901658),(1512,990912329109119178),(1513,1121530462131003561),(1514,1121514518809747640),(1515,87421510426762),(1516,224306345467980),(1517,113810125013131),(1518,3023201),(1519,1094495120471548054),(1520,1139539913039519898),(1521,133605831188693),(1522,1094498968963555482),(1523,9663946783),(1524,136905573990569),(1525,118211594494102),(1526,95667175546895),(1527,562993938047434781),(1528,869297544366366874),(1529,38689426653311919024750614),(1530,34456304550111119189278738),(1531,27506161805062804009533446),(1532,8634067138824709456076),(1533,130304812941480),(1534,96718677547956825762299933),(1535,2596428236360241211622221278478368),(1536,132504104697872),(1537,7505387856700126030729720984199195),(1538,38688873246482259215908886),(1539,87421711728774),(1540,134702725243050),(1541,576509136184238112),(1542,986394433816969373),(1543,1558314196654440474),(1544,27918860446),(1545,38689020838453646253621274),(1546,12618554794363924963398),(1547,626468692609219500911581560987),(1548,120407194837134),(1549,38688873214956512337248288),(1550,9335169527061367193780),(1551,1585333594590093344),(1552,8634062628076712738963),(1553,106115221495953),(1554,9298276039463033012434),(1555,139101174431901),(1556,65289410679054060817121415),(1557,1139516821147476125),(1558,1139513521471742109),(1559,132504104632497),(1560,106115422945437),(1561,106114684625033),(1562,106115490013355),(1563,1139513522008613021),(1564,12322780866295170981919),(1565,106114684649625),(1566,136350113390681),(1567,118761685926023),(1568,100954604024644386245132302),(1569,8966135553199758000274),(1570,1139531116342476954),(1571,515044718053547159299254501514),(1572,972864940955304071),(1573,8486475169637500305608),(1574,4612194984014454964272),(1575,94904624852840169098043423),(1576,103366643671194),(1577,13208413754460270772294),(1578,684626314170916880),(1579,1058466323049701515),(1580,111225787599529898595065903),(1581,8855274911783164182555),(1582,111611974221965),(1583,1139547611231781084),(1584,35738154893343),(1585,28724166703),(1586,4722776354420362051613),(1587,1103514964244193426),(1588,5756032738067560767504),(1589,1085473624343945232),(1590,136349643120727),(1591,8855401038960740999249),(1592,316950432346619576207425142815),(1593,1121530461929537689),(1594,986403780672577675),(1595,963883580156223566),(1596,195616893917576365164294520846),(1597,12322934004626561294410),(1598,851282595832750218),(1599,869289297358069913),(1600,98416425255046),(1601,1040450275608510671),(1602,1094495670428688586),(1603,86441110967250403264249873),(1604,1892464),(1605,102816753819818),(1606,36271648864106050285371436),(1607,465561775549407417097021457150760446427167),(1608,1842040971433844776),(1609,8597218685024632193230),(1610,990879339733221515),(1611,106114483200145),(1612,1695790),(1613,181972664418344),(1614,119861331779735),(1615,9003105606939157643476),(1616,76473745663680669208248497),(1617,940910600227007776967636115516),(1618,1135022565288525917),(1619,1842029975445053484),(1620,186368428949510),(1621,1103511113872875695),(1622,12618523262569463603279),(1623,1139540462862344379),(1624,12175256455500821782571),(1625,9335142492817743012045),(1626,34155253821948813988233265),(1627,12952510513),(1628,1139543759182471338),(1629,34156139315207796238442528),(1630,76473487395751189125103803),(1631,12987084355170455969824),(1632,136902151184556),(1633,34155548960842945191600160),(1634,16107814993),(1635,1139531664957341849),(1636,1139544860908806301),(1637,1139531116678127770),(1638,716152614832693382),(1639,87420973490319),(1640,1666466560019808338),(1641,198463056855046),(1642,118208171483271),(1643,500954132654754361014874962020046910062624),(1644,106115557032093),(1645,869298643810885777),(1646,4237642504136466491769222900821201007961079848),(1647,132504104689837),(1648,76473487310172899324944534),(1649,13577366650333239771215),(1650,103916265373864),(1651,76473745650166570851860680),(1652,120960977551387),(1653,120960976511003),(1654,9335174027361318961352),(1655,6936818032266620067982),(1656,2596428235151315392007591835336736),(1657,12765709898993713274909),(1658,66498742345067553988214924),(1659,3357703773920434716701),(1660,9335174025712856965339),(1661,8634067138824441004115),(1662,207997805689110650529914150922),(1663,986375739367628934),(1664,7627077366491404415415201427030088),(1665,1139516820342153361),(1666,139103053611165),(1667,37480832969660159670714408),(1668,9335169527061367455961),(1669,11806461178467314008089),(1670,114852675792886373922201692),(1671,138548934615101),(1672,1139531114798792861),(1673,8929206035155875692742),(1674,15089792453708613804042),(1676,132504104698001),(1678,1139544311555875029),(1683,7600923328665922953231),(1684,116008611299462),(1685,995413729243398294),(1686,4169360520861242884110),(1688,61147003124512628533347499552801423432),(1689,1630361895557636173),(1694,1089973925906169995),(1695,1058466873409265803),(1696,1058466873409495179),(1697,134702188298408),(1698,1094498968359354514),(1699,76473192009122789901680778),(1700,1139516821147566234),(1702,1918668573440592896006),(1703,1040450275608019079),(1707,118207768879242),(1708,8929215044004330766538),(1710,103367400792108542938767439),(1712,8929070911222122234002),(1713,1058452027854921882),(1715,118761684885527),(1716,120960977158219),(1717,599233709292125307270466224332),(1719,968361341193699466),(1720,139100906021032),(1722,116008611340426),(1723,132504104665233),(1724,1040450275608092807),(1726,1247046469598402444111371694857565554346160133588142177020594382037064),(1727,1139544862318362829),(1728,136905573728345),(1729,133055068405939),(1731,12618090908207934595091),(1732,136903762043084),(1734,85765866643483),(1735,136903761952921),(1736,136902151110809),(1737,9298280542513911234761),(1739,96718788498638895130804256),(1740,14020088512500852293692),(1741,1139540462862344349),(1742,28110587807869519404285958),(1743,1139539913106481325),(1744,1139547609687875765),(1747,32039854976035745423245318),(1748,17531343052985563827470346),(1751,134706416558269),(1753,1139539913106366621),(1754,15975159617400802197518),(1755,2089234281818527575651939109789706),(1756,8966135553747701547142),(1757,9335174031210750632136),(1758,34156102417216048789192733),(1759,1974499),(1760,130306826453197),(1761,9335174031209609765079),(1762,118211594469399),(1763,76473745663681217957617864),(1764,986403230916870298),(1765,1121529911972421813),(1766,1134992876326101023),(1767,113810125045905),(1768,8929215044004330725581),(1771,113809252556943),(1772,921139219441970303187357958226),(1774,1121530463204868153),(1775,1121523865060548665),(1777,986399382491603098),(1778,8929206035155875651785),(1779,12618090910408166268950),(1781,1842034374364004401),(1782,139104060121269),(1783,121510599155912),(1784,869298094591910033),(1785,1139516821147426961),(1786,63140926257734053179022696360545189960),(1787,1121529913046376658),(1788,1121529913046393045),(1789,1094495119531794579),(1791,136354006221005),(1794,2140056527769685803014),(1795,1666430276136091730),(1796,106114684625049),(1799,4169450606598625550368),(1801,13355924648406880313355),(1802,1089990971155439762),(1803,9335169527061703000269),(1805,7504798598752878612143434870915144),(1807,5132063722038993922395282962063532),(1808,13023977838920633810992),(1809,12322888959833657188366),(1810,87421443252359),(1811,12322888959833657434129),(1812,986402131471908998),(1815,8966104026902922125513),(1817,1139547609419415733),(1818,1139547611231748280),(1819,1139544311153000629),(1821,14352084835742194417670),(1824,986407629500252314),(1825,986406526565638286),(1826,869293696008650897),(1827,106114953126033),(1829,113260301246479),(1830,113810125013137),(1831,37783396502006285545832488),(1833,114852675792886373519163437),(1834,87421308952662),(1836,134155586912370),(1837,16912195613),(1838,120410953375858),(1839,103916398944347),(1840,37783396483989687744757812),(1842,87421309050969),(1843,460557220555862572927285731360),(1844,119853948723275),(1845,1842004685268148230),(1846,96718677800160054565314592),(1847,940931148534558564588705980448),(1848,1747432393037717551),(1849,129205167022126),(1850,96718788228419618550841369),(1851,1819489987075645487),(1852,986403780672577695),(1853,102816485294234),(1854,12175837419852752576522),(1855,9298276039463033053394),(1856,981904030141407378),(1857,124259378307186),(1858,133605830647955),(1859,113259361722383),(1860,79172421034033),(1861,120960977551507),(1863,1139544860908757149),(1865,119311374590104),(1866,1094478076094881962),(1868,106114214731921),(1869,106115020071065),(1870,1094478076094660755),(1871,990895282651816076),(1872,9335043396029929128083),(1873,106115221594269),(1874,28723126303),(1876,15532703509397612847192),(1877,8486470663288824971407),(1878,1121529913046163637),(1879,8486470663288824971398),(1880,981870490338172944),(1881,1094498968963571890),(1882,1094498968963571893),(1884,8966135553749580988562),(1885,7674777890850203615367),(1886,8929206034605582499975),(1887,8929093429219252453522),(1888,788217356300238983),(1889,995415378779332754),(1891,1040449725651321031),(1893,1695856),(1895,8855148803289835233310),(1896,986404327542382734),(1897,1139531115805270173),(1899,1089992620221554834),(1900,1049465171377447046),(1901,1035947225669755014),(1902,1433706),(1904,1433702),(1907,12886327359),(1909,1117012564556595289),(1910,1433678),(1911,10603733025),(1912,12886196257),(1915,16912195675),(1916,986391685037899935),(1917,120410617364555),(1918,1121530463204679852),(1919,6604650535400697315462),(1921,138546049294443),(1922,103366643671179),(1923,1925232),(1924,8486430102296889712670),(1925,1094495120404078731),(1927,9003105611335123452051),(1929,8486484121854260568154),(1930,1523775),(1931,136905372475561),(1932,1139516821147631786),(1933,1139544861982597307),(1934,1974318),(1936,85772108693537),(1939,117657944973335),(1940,117658348617751),(1942,1630433370859986986),(1943,13651108582381641228307),(1944,1094495120403939478),(1945,1094502817254269129),(1946,1094502817254269082),(1949,87421510344839),(1951,1121523315305357481),(1952,136901546647641),(1953,8855301948225745174700),(1955,109412398870107956040917039),(1956,106115489980561),(1957,139101174341777),(1959,222659493994568),(1960,297140974715081595626671513649),(1961,224308761436232),(1962,986375739837333638),(1964,6936682921528617214091),(1965,1914089222441812010),(1966,12987070839973459787793),(1967,37783396483989686670753832),(1968,716156463190515850),(1969,87421711687819),(1970,1751932692720738310),(1971,108202698242201285848326219),(1973,15906685155),(1974,921139219441970303187357696050),(1975,1139547611231649980),(1978,891425031574052344718489354278),(1979,8681188242660230442564585647194127),(1980,136902151209141),(1982,8195009592078595304595239553302568),(1983,1823983689688825871),(1986,13429788193594314154028),(1987,936862535235256395),(1992,8117414164280441471121),(1993,76170370280877286633226272),(1994,1135043460169924701),(1995,102816485367922),(1996,842271545871089778),(1997,1121524412400894064),(1999,936862535503691847),(2000,792320315233275877970132860945),(2002,626472924366146531820909822121),(2004,2064513),(2005,981897974504890385),(2006,9187577548526832779416),(2009,1139547609419391129),(2010,76473745663672971553325268),(2011,9335174031209408135340),(2012,16106790929),(2013,136905573605465),(2015,792325151194808753520040599584),(2016,1053939631262097546),(2020,25390246441301327309316143),(2021,224306613780509),(2024,299609599688991978583224606749),(2025,138553297944777),(2028,1121528813870317752),(2030,1139543212648267964),(2033,9335043388333347782801),(2034,707149264137044102),(2035,4612104892779514535976),(2036,1134957139782516768),(2037,102260688543771),(2038,9187564034979037544632),(2039,9335043392731394293913),(2042,8154397742011788673160),(2043,105563586428961),(2044,1121529912375025817),(2045,995412625906122888),(2046,1094478076094881946),(2047,15717659162145441464860687),(2051,1121530463137374361),(2054,1135035763588415581),(2055,5111711971772919562686222809907348),(2056,34759827421229969580310534),(2057,105563720744993),(2058,981890282352779328),(2059,911198831170329092485899042863),(2061,1080950781652107297),(2064,9335151511563211907253),(2067,869297543963713689),(2068,15680867498409660645424),(2069,63),(2070,927828394321231905),(2071,106115422855313),(2072,76473745668169972097417368),(2074,105563317084191),(2075,105563720712225),(2076,86871888822305),(2077,1117005967486820430),(2079,1135043455740772441),(2080,1135043456009175133),(2081,1135020366264770638),(2082,9298239962828331688015),(2083,136902151053457),(2085,86871620321313),(2086,1035911484024758359),(2087,9298240005716868702286),(2089,1080949682677350433),(2092,869297544769151121),(2093,626472924476808980763803721880),(2095,9298140900131283918875),(2096,1117012018358452376),(2099,9150553451042148909206),(2101,299615645461891771488432029721),(2105,9298086840444423741521),(2106,940906974040123966614305194044),(2107,963856092365529116),(2109,932332544376094859),(2110,15680196381248863199246),(2112,8117553796209653702795),(2120,932356183070220359),(2122,103366643671197),(2123,927847086958428193),(2124,1139531116342124698),(2125,1035933478015516705),(2126,7674750842310646415500),(2128,34457559077345613054541847),(2129,15089729419809256800296),(2135,8634067138824709456011),(2136,8929291605748087439565),(2137,990912328303599755),(2138,1049465170840576134),(2139,990912328974688403),(2140,279807396055062016701030105128),(2141,120409141239967),(2142,968370137823649937),(2144,113810125037703),(2146,62871669594184056575180936),(2148,73450766923757856256327884),(2149,15436898511),(2150,1859791),(2153,954879131560116373),(2154,932332544376094855),(2155,968387730009702535),(2157,856730678146176996341057290266),(2159,86445796809556787676307482),(2160,113259361591311),(2167,981890282486972449),(2172,136902151151773),(2173,106694824587215559564427344),(2175,12885172249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x365a68bc5df1c2d 0x1e3422347838f06 0x2eb63c58bac888f 0x281258fc781163d) (w 0x1e2c5d94a05805e 0x236e3c088da9767 0x42ba68dc4a52161 0x1e345344b039606)) (q (w 0x276e3c589da94d3 0x3e82452c02f1149 0x11bc60b4d1f8f12 0x1f7601787dc982f) (w 0x21d2405c3e51015 0x1e2c462487587ca 0x23763c088dc918b 0x10a473c02f11cd))) (q (q (w 0x1e3c40840438f0e 0x42620381089023 0x1b920d2c77f0349 0x1e3c3d246e5805e) (w 0x1a6610a86988f4b 0x1aa214bc2971761 0xbc2a046a9997a 0x166e0fb859a8a83)) (q (w 0x22ba3bfc77f1069 0x1e3467847818f02 0x20d63c288e48f1b 0x3efa472c78b1411) (w 0x1c51b43dd87ba 0x1f7e3c787de9413 0x2eda367c78f0d9d 0x1e1c5a8478f8f1e)))) (q (q (q (w 0x28361ef8a0c946f 0x183a3c4c7891141 0x2be41f8460f805e 0xa42a948a187ce) (w 0x1e163c2880e8aa7 0x1bc2407c78b14bd 0x1e2c47146f18efa 0x23961f288e491c7)) (q (w 0x28ca1efc3df0f1d 0x4ac760478f8b0e 0x2d4655882a094bf 0x7925d8c6570c45) (w 0x15a40214bb7830e 0x1afc5fc4cbd92de 0x34865d9896a99e3 0x215a691c86f0011))) (q (q (w 0x2c445674d259d36 0x2c461cf8e52959f 0x2cfa697c3c71c6d 0x25144a68d3589ee) (w 0x26cc11489ae928b 0x240a69bc9a311fa 0x1a142f64d39810a 0x2fbc83b45ed8996)) (q (w 0x8a269dc60d1242 0x41cc23e42299796 0x170448b4bcb8c1a 0x70c120856b1242) (w 0x403c0e549218a7e 0x35460bb898e9a97 0xc5e28683170e01 0x26da380c9f31479))))) (q (q (q (q (w 0x272c62089ab9356 0x133433849f39342 0xff44af4c4183f2 0x3dbc5fd8c5e9aa7) (w 0x3556170856c97f7 0x2e1e3b88b8707ed 0x335a307c5c30c1d 0x76a66bc5750ade)) (q (w 0xa7c62f4d5b8faa 0xb844784d5f9ede 0x238c4b04d659296 0x267c81d906a9adb) (w 0x35ce4cc899d1226 0x3a3a6bdcf4912a1 0x10540b04d858e42 0x1b4c265904e9b17))) (q (q (w 0x3b5c2dc4d958dae 0x3a6c5704d978b6e 0xc9c1d64da3a096 0x15ec1a58352875b) (w 0x1a746c4434b8ae6 0x14ac0328d591746 0x19623d85b10b6e 0x1a743b88c7d1745)) (q (w 0x1962ef806508de 0xd4e0ec85f30485 0x260a2b9cd8b12cd 0x2d1a2bdc98d0996) (w 0x32142848c3f08f6 0x2d1e01a815a8be7 0x29622f7c4890bdd 0x259a52cc0fd01f6)))) (q (q (q (w 0x25823d1c1610f46 0x36964398c7d9766 0x3d4a4acc9590ef5 0x36ae0ec81c3098e) (w 0x1d8473782890f31 0xfc61f883ef046e 0x1dc20d8c4390361 0x10e6682840b0d46)) (q (w 0x15842b48a3312c5 0x35966b2877a9b5b 0x25b26d8c9151699 0x11741c24dd39106) (w 0x376e38c8be89bab 0x378649583971305 0x193e57c891f0c9d 0x247e2a487d521bd))) (q (q (w 0x2f0a6f4c2590fad 0x3fac4b24dfd879a 0x2be46b2893e9c03 0x111c4b5493f9672) (w 0x252c0f889349673 0x2a0e19e8a829acb 0x9044fc85671f95 0x382e5c780309c07)) (q (w 0x38360b683970fad 0x364a30ec0050c39 0xc5442b4d938dbe 0x3b218ac3890716) (w 0x13b411240ed86b2 0x121c2478668844b 0x10fc3de86d69c23 0x376c672443f887a)))))) (q (q (q (q (q (w 0x15623decf6f1596 0x25e22c0c5050b02 0x1832672c97b0c32 0x41f43e94e198ad2) (w 0x38764aa84cd0106 0x1f0a715c8470821 0x121c6d347c38a12 0x357c3de448780a6)) (q (w 0x38b61d98ffc9b4f 0x27f2718c3b31d29 0x27f6718821703be 0x8ae38c822b1f59) (w 0x2842020c24f0081 0x4ac0f14e378b82 0x81c3064e39813a 0x3cec60c4e3d899a))) (q (q (w 0x2bb436b4e3f830e 0xa2c64d846495db 0x2045064c9b8916 0x3f041494e4985a6) (w 0x26fc1d489308527 0x241469a89069ca3 0x2044a54d3591fa 0xa741ea40819206)) (q (w 0xf56724851e853b 0x732481c85d0541 0x1d603a82a3094a 0xa8e20f803908a9) (w 0x2bca20fc2d51189 0x15b43a74e4985aa 0x394e16a83e714f2 0x3df272bce7f187d)))) (q (q (q (w 0x1ce466e4e639052 0x2eca39cc349069e 0x1bc253bca2914ee 0xc0443982430d92) (w 0x28845de838a8d93 0x142628485b51a8a 0x1bf65b78bbd0df9 0x2dbe0c1809903c5)) (q (w 0x33764398ae313a1 0x7067b787190381 0x902020c0410ea5 0x3d7c33047539c42) (w 0x22330c6cb0d9a 0x388666a8f63096a 0x22ba737c569110d 0x3de442b477d8efa))) (q (q (w 0x1b7435886ac915f 0x39fe0c88bf08d5b 0x296a3d6c7950f59 0x131c4184e8d8bc6) (w 0x262c23e860d0b7a 0x3a3e2a48a7513ca 0xd36167834d15e5 0x8241a8857913a5)) (q (w 0x3a464118a6893a7 0x3a562dd8d690d41 0x5c42d380e50551 0xe12154c54910d6) (w 0x16d422b85bb1426 0x2d647aa4a138b72 0x3a9e86a80089d2f 0x171475bc7c90361))))) (q (q (q (q (w 0x174c2a4878117de 0x123e2478a229d83 0x2fba511c1831589 0x99465c4ec58996) (w 0x16842f48bd89d93 0x3192766c11f0a86 0x281c4c54c65840a 0x2e9419585c4940f)) (q (w 0x11f2195cdeb1922 0x83c7a788290ade 0x347c16c84d709a6 0xb6618088191cda) (w 0xf9c57c87350b89 0x16dc22b8c0289a7 0x59484c85e309da 0x16dc4f4838a9dab))) (q (q (w 0x218c335845704a6 0x13d437749e98d0a 0x227c3c887e90616 0x1b2c34b8d07113a) (w 0x13c00982890472 0x8f415d87c7086e 0x152c444851f0fee 0x2e342458547116a)) (q (w 0x6a46cc430b8c32 0x2b343c441a98356 0x13d61d086f28357 0x3762365c7051749) (w 0xfa40fe47e9917a 0x21543c141fd8722 0x25cc4aa48558732 0x16fc561489f8106)))) (q (q (q (w 0x5ac4b64ed78b7a 0x3ace759896c9dbf 0x41a1d5c3ab12d9 0x20c4cf4e1f9c3e) (w 0x1af40834083920a 0x3022178c2f10772 0xbac10b82f1057a 0x9bc35b8e1e85e3)) (q (w 0xbc41fb89531516 0x8cc76482330772 0x9be3c5896a8467 0x32e2178cad70dd5) (w 0x1e2e10a83b910ae 0xfe41fd82971785 0x290a14bc2150772 0x2d0c38f858d1892))) (q (q (w 0x21640cd83870eda 0xc5442b83610536 0x2a541fc83fb1e0a 0x1e2c10a83b91856) (w 0x25340fc8904862b 0x15a450e82428f17 0x32f43c58be7141e 0x16ec583876d0e06)) (q (w 0x2a541a283610536 0xfe41fd8cdf205e 0xa5c18a83b912c6 0x5ac33b89fc852f) (w 0x1c6444181071706 0x5ae36d82970772 0xee40b588571629 0x5ac19883f882d7))))))) (q (q (q (q (q (q (w 0x22bc1c3416b8772 0x8fa0b5c3b902d6 0x8fe0b582330772 0x8fc1fc86991785) (w 0x8ce0b582330772 0x37b46458675020d 0x34641fc8bc3067a 0x5ac14b83b90466)) (q (w 0x8ce35d896082d7 0x5aa11fc7870385 0x5ae1dc829710fa 0x3e1a14bceab03d5) (w 0xee4569429b881a 0x1a663948ad2862b 0x2eea3c3cca112d9 0x1c848104859878e))) (q (q (w 0xe6c18483768e43 0x21f617d8e088737 0x2be413786db1f51 0x220e0188c5e84df) (w 0x3e92457cc1717c1 0x9bc57b49539b12 0x27f619e876e84df 0x2542507c6db1775)) (q (w 0x3624719488b9116 0x290e6ad8548943b 0x1dea30ec61d12d9 0x25f44c687ed1aca) (w 0x24c5214a8b84de 0x2ab481c4a4384de 0x3642556c1d3206a 0x9bc34a4af785de)))) (q (q (q (w 0x2bb61378aec8d2b 0x2672349c2890d25 0x174c46f499d9a72 0x25844b5892512e2) (w 0x5ac34e8a1c95f3 0x21661ac88591182 0x25b238ec71d12d9 0x18844b646fb8df6)) (q (w 0x189e36f86268c43 0xfca37bc6f712d9 0x9bc1f643f384de 0xc6e36f831a87db) (w 0x70a28bc6df0a2d 0x9bc0ec41c384de 0x1c6638c896c83b3 0x1d0238fc71f12d9))) (q (q (w 0x9bc39d474184de 0x1cf6137873c8e77 0x25b2282c50512d9 0x1b7c28a45078a0e) (w 0x146636f85188a2b 0x25b2287c50f12d9 0x1bd44b6450d8a1a 0x1b5613786d48deb)) (q (w 0x1d82368c26f0da1 0x9bc369476184de 0x1d76137875c8da7 0x90a120c26f0481) (w 0x9bc3af424384de 0x1c6e38d896c8ebf 0x1b5a1f7c26f07dd 0x9bc53946d784de))))) (q (q (q (q (w 0x117e137845e94e7 0x2dc2583cb8f12d9 0x1b7c3124b718dbe 0x2d8636f8b608c4b) (w 0x2e9a5c7c26f1809 0x9bc23e4ba78dbe 0x2f965f2896c88fb 0x306a5f3cc2512d9)) (q (w 0x317c4b64c0584de 0x2db636f8b6c982f 0x344a609c26f1825 0x34744b64c1b8dbe) (w 0xc061378300984b 0x340227fc26f09fd 0x9bc28f4c2b84de 0x14e613785388a3f))) (q (q (w 0x15222a3c26f0a8d 0x9bc2a5454984de 0x168e13785a28a97 0x169a5f1cbe312d9) (w 0x9bc2f245a784de 0x31266fc896c8bcb 0x25b262fc26f1be9 0x1b7c6b549cf939e)) (q (w 0x32866e1896c9917 0x2e8265ec6df1ab1 0x371c4b64ba18dbe 0x327e64f896c9a03) (w 0x3792689cdfb12d9 0x9bc4744d1d8dbe 0x342636f8d0891d3 0x385a2fdc26f0bf5)))) (q (q (q (w 0x38bc4b64d398dbe 0x356e1378e749ab3 0x25b23f7c26f0fdd 0x3ad44b64d6b9d72) (w 0x1836137860c9b87 0x3afa6e3cead12d9 0x1b7c69e4de58dbe 0x36e66dc896c9a7b)) (q (w 0x2de26d7c6df1b5d 0x9bc3094b798dbe 0x37b674e896c8c27 0x194a6b0c6df1ac1) (w 0x2b744b6465384de 0x198e137866295bb 0x25b2519ca3312d9 0x9bc3384a219442))) (q (q (w 0x17e613785f88ce3 0x30723e5c6df0f95 0x1b7c3954c1d8dbe 0x37d671a896c8e57) (w 0x25b26e5cdcb12d9 0x3c2c4b64d459a8a 0x36ee6dd896c9bf3 0x25b2387c26f0e1d)) (q (w 0x110c4b64dfb9e6a 0x385e798896c8887 0x2e8a717cf0f12d9 0x3ccc4b64ba38dbe) (w 0x199e13786669c67 0x1dea01bc26f006d 0x3dbc4b6477b84de 0x2b2e565896c9c6b)))))) (q (q (q (q (q (w 0x25b2621cc4312d9 0x9bc38a4b839706 0x1e9e13787a68e2b 0x1f1a3d9c26f0f65) (w 0x9bc2a047c784de 0x39d61378f768a83 0x1f3a302c26f0c09 0x9bc3eb47cf84de)) (q (w 0x17d613785f48faf 0x166a3ecc26f0fb1 0x1b7c58a459b84de 0x164e1378592962b) (w 0x25b2394c6df0e51 0x9bc44d4e9da0b6 0x234e13788d29137 0x23da473c26f11cd))) (q (q (w 0x1b7c68d48f784de 0x345e36f8d169a37 0x243a755c6df1d79 0x3a144b6490f84de) (w 0x99e13782669d0b 0x18d2018c03112d9 0x32144b6463584de 0xf461e8896c990b)) (q (w 0x25b25cdc6df1735 0x9bc1f54eada192 0x25b41378a3e87d7 0x224e36f8892947f) (w 0x25b2016c02d12d9 0x77c4b6491d923a 0x84e36f821283bf 0x28324f2c26f13c9)))) (q (q (q (w 0x9bc53e4a0d84de 0x293e36f8a4e94fb 0x1202551c6df1545 0x9bc57944818dbe) (w 0x144636f851095e7 0x25b275acfb512d9 0x2bbc4b646f98df2 0x2dce36f8b7295df)) (q (w 0x21ea54ec26f1539 0x9bc452487b84de 0xf7613783dc914b 0xb722b6c26f0ad9) (w 0x9bc5f942dd84de 0x103e137840e97e7 0x2e3248dc26f1235 0x9bc2e34b8d84de))) (q (q (w 0xd061a0896c8b8f 0x2822307c26f0c1d 0x9bc6054a098dbe 0x374636f8dd09817) (w 0x32fa426c26f1099 0x9bc0244cbf84de 0x1aa636f86a88093 0x31c2396c26f0e59)) (q (w 0x9bc4904c7184de 0x34ee1378d3a9243 0x2e7a659c6df1965 0x1b7c70a4b9f8dbe) (w 0x1e3e3c7896c9c2b 0x2c5a5e5c26f1795 0x9bc1144b1784de 0x319e36f8c668453))))) (q (q (q (q (w 0x3382588c26f1621 0x1b7c65c4ce18dbe 0x37de6fb896c9973 0x25b26cbc6df1b2d) (w 0x1ef44b64d5f9abe 0x296652c896c8f7b 0x193a48fc26f123d 0x9bc143464f8dbe)) (q (w 0xd4e1378352850f 0x25b275ccfb712d9 0x382c4b645f38be6 0x34be697896c9c17) (w 0x25b26c2cd8512d9 0x9bc4ac4bfb97f6 0x38361378e0c92b3 0x35522e2c26f0b89))) (q (q (w 0x9bc5ff4d5584de 0x29561378a5497ff 0x28c2686c26f1a19 0x376c4b64a3184de) (w 0x36ae1378daa9bb7 0x380a6d6cdad12d9 0xc5c4b64e0384de 0x19636f8064862f)) (q (w 0x10fa6cac26f1b29 0x9bc5c3443f84de 0xfc613783f0970f 0xd320e0c1c112d9) (w 0x9bc1ea434d84de 0x8ae115896c87ab 0x25b2716ce2d12d9 0x9bc6f44e319c62)))) (q (q (q (w 0x274e13789d29bd3 0x392237ec6fd12d9 0x9bc3644e4984de 0x1d4e13787528d93) (w 0x394a620c26f1881 0x9bc7474e5384de 0x369e6d3896c9d1f 0x25b25efcbdf12d9)) (q (w 0x9bc50945818b02 0x360e36f8d829427 0x38f272bce5712d9 0x9bc7604e3d84de) (w 0x1426284896c9d7b 0xaa23e1c7c312d9 0x9bc52942a984de 0x31961378c6494a7))) (q (q (w 0xb62195c26f0655 0x9bc70c42d984de 0xc2e137830a9c33 0x387a137c26f10a9) (w 0x1b7c34c48558dbe 0x1b7e390896c8d33 0x25b2390c88312d9 0x1fb44be48839ff2)) (q (w 0x22ae455896a8fdb 0x260c4b6c6190d5d 0xe2a70fc989130e 0x15226f6cded14ba) (w 0x2a3e81585c9151e 0x241a75fce5d1631 0x26ae4d089ab10a6 0xde2687cd0f12bd)))))))) (q (q (q (q (q (q (q (w 0x5b42e483a10cce 0x199e2928af28b93 0x3b062a586191eb5 0x3b2681589991336) (w 0x2da42e38f130cd5 0x171c4b04ee38a96 0x13b46a845c792d2 0x138c1968b169aa3)) (q (w 0x138e28f87a90612 0x1b4a772c63d0479 0x32d2646c6d5191a 0x8244864cb589aa) (w 0xf347c88a969dd3 0x2a4466a88f49de7 0x2d0e8158b431c7a 0x249477ac20108f9))) (q (q (w 0x16144868b43030e 0x2d0e2b085bb2056 0x3bd62c38ef51219 0x25741d086f312de) (w 0x61c0cd8971124a 0x3c062b085bb155e 0x25ac2fe86b112d1 0x5942a488df10d6)) (q (w 0x25942b085bb12c2 0x2de42ac902b1e02 0x2de44b085591686 0xbfc3948c3a9687) (w 0x80c4b5895f11ea 0x17c423e88df040a 0x15842dd902b0b22 0x25c42ef89250a66)))) (q (q (q (w 0x66c492895d09ea 0x258c53e8965030e 0x25840b2902b1686 0x11f25a1c96f0b76) (w 0x2494815893d03e6 0xbfc0a883fc9877 0x25ac486895f11ea 0x237c10082050406)) (q (w 0x2d0c2b0902b08fa 0x158461d892512c2 0x1afc2a94f018b76 0x1a022a9c1e10b5a) (w 0x25ac1f58c530dc2 0x111455786b512ca 0x25bc2b085bb081a 0x1b864b385391192))) (q (q (w 0x259453e855f12c5 0x16b40578009032a 0x5942dd902b17b6 0x154e4ea855316f2) (w 0x1b8420584251bfd 0x30ec7808553088a 0x25c4299856102ca 0x25bc492895d09ea)) (q (w 0x29f2212d02b0b76 0x299c486455382da 0x11f40f98201127a 0x14fc2b085bb084a) (w 0x16ec77a89252056 0x1096492902b0ac2 0x3bd2370c78112e1 0x2f6e49285610b76))))) (q (q (q (q (w 0x158461dc5bb08f9 0x257c6f988f49deb 0x8041028203121a 0x8043c04df39dea) (w 0xea41fc895e9e03 0x12ec37983450722 0x2f6c4b78df312e2 0x2f6e49285610b76)) (q (w 0x94c4b48ec11dc1 0x2d843418c091956 0xeb2604cb85195e 0x191c2eb85d51052) (w 0x1bfc11d8d0d0d96 0x1cec35e897112d2 0x12ec18088c311a2 0x158460489711026))) (q (q (w 0x25bc8158bdb124a 0x24942b08780875b 0x238c77645d5a056 0x25ac604c5610baf) (w 0x40ac5ed89f11a72 0x24f40f885d512e2 0xeb44af8925165a 0x32ac29287889957)) (q (w 0x257c0f885d512e2 0x24942b0896f075a 0x2cb449e902b17b6 0x40e48158c0883e3) (w 0x1bfc0f88b2d0b0e 0xeb63538ad283e3 0x1dc2292c3b9195e 0x368485b831b075a)))) (q (q (q (w 0x25aa1d6cd891742 0x30261c886a30fe2 0x130c4b582c70db9 0x1d0c30687f10ef6) (w 0xeb41c88c090ed6 0x2e8418d852512be 0x36844a88561216e 0x170c23e43ad9b12)) (q (w 0x2f6c2b083ad12ca 0x2434100902b03e2 0x80437089250b0e 0x24942b08587121a) (w 0x238c46b4525a056 0x15843a1cc890dc3 0x2992604d02b1743 0x243447a8cd515aa))) (q (q (w 0x7cc1008203127a 0x3002532c9251812 0x1bcc101896b0722 0x204c2e9877d0d02) (w 0x25bc81589250ac2 0xb1c35888aa8efb 0xcf410a888d15a6 0x1c0c5b083370d06)) (q (w 0x25c41dc8b85195e 0x1df64b785610efa 0x25bc2b089f10355 0x1c0c0fe41ab92be) (w 0xc0434087f1114e 0x6ac69c896b13da 0x257c10285d512e2 0x25bc53289670efa)))))) (q (q (q (q (q (w 0x2f6c0f889510a4a 0x6ae81589250ac2 0x38344b58d1712c9 0x7c64ae83970fe2) (w 0x3b041a382c91a0d 0x259c2e287dd069a 0x25741cb86c70d66 0x2ca41028969090a)) (q (w 0x2a6463e41fd92a2 0x20844b2816514ea 0xb542238cf714a6 0x161c48681fd12d6) (w 0xe5c2b0820503e2 0x2ca44b8895d124a 0x7c681589510356 0x259453a816d1ce9))) (q (q (w 0x11bc4b58bb31a5a 0x2e8c358896108ae 0x1dc41e98291149e 0x1a741f3856116d6) (w 0x25744928397040a 0x25440f882051876 0x6ac492902b0ac2 0x345c4b541f192e2)) (q (w 0x170c2e68965196a 0x1f7423e860d0692 0x40ac2b0896f0b8a 0x2494102895d072e) (w 0xd1c65a86fe83fb 0x15842e287dd0c1a 0x40ac2e68205072e 0x161c486892512ba)))) (q (q (q (w 0x81423e81ab03fa 0x7c4492902b0ac2 0x8142e241f192e2 0x40ac6c489f1159a) (w 0x2574492839707ce 0x8143c041fd8356 0x7c4492902b0ac2 0x6ac21241f183fa)) (q (w 0xa463618bec83fb 0x3d9a1e9c40520c1 0x95c3848827119a 0x3b0427e866904ba) (w 0x22dc464896715ae 0x21442a58b690a72 0x199456188390f36 0x2584471896a884b))) (q (q (w 0x14fc3a184248a4b 0x175621885610c1a 0x25a435886bb0a49 0x14922eac5610baa) (w 0x1bfe2b08a150d62 0x1d0e33486b315ad 0x115c37f8969176a 0x102c29a850316b6)) (q (w 0x342434183d30baa 0x170c2e885cd12ca 0x11f45b489710b76 0x15844b7854b1e02) (w 0x4fc0d5895d2056 0x37622eac9250402 0x16c40328ad709da 0x11a436188bb0d7e))))) (q (q (q (q (w 0x238c26a89610f36 0x173436d896512d6 0x22dc4b885bb0b86 0x14e4780847d0c1a) (w 0x257c0d5902b0ac2 0x1cc4492820103e2 0x1962ea8d89090a 0x25aa27ac5d309e9)) (q (w 0x298c54b845b1aee 0x80c49e88f51e96 0x90e0ec824303e6 0x182436a82c707f9) (w 0x1b8426a842488b7 0x25a454b845b0c1a 0x3424341869d0d4e 0x17344b28d1712d6))) (q (q (w 0x25c40fe82430b86 0x17ec43988a709ea 0x27c42c3848512de 0x7c44af8065121a) (w 0x158429f81ab12ba 0xfa032d02b124a 0x391c12880a70046 0x2dac35f8745042e)) (q (w 0x2e5c3558c5d16da 0x2ed429a840b089e 0x2ed429a8cbd1e96 0x258447a8dd10d76) (w 0x40ac36388e30972 0x24942e189650b76 0x1942b081c30986 0x25a422b8742807f)))) (q (q (q (w 0x2f4465e40a78d06 0x40ac2a58b69014e 0x1ac436d8d0900ca 0x25942dd803f12d6) (w 0x322a01fc9250b86 0x1ac435a8bf90a56 0x25942dd80651bfe 0x139a053c9250b86)) (q (w 0x2324359896715ae 0x1944b1902b0a72 0x22444b0873112d6 0x1ad44b084c71052) (w 0x29c35885cd0ba2 0x24942b081c312d6 0x1dc41c8877a814f 0x115c33486830d9a))) (q (q (w 0x101c35f8cbd15ae 0x25a46e886c719ce 0x1dea0d5c54b16d2 0xd2465a87a1074a) (w 0x6ac4b786cf069e 0x13544b08fcb0d76 0xfc4af80a71766 0x19481585610386)) (q (w 0x170c4b285cd0b76 0xc04439403f924a 0xfe815803f014f 0x24340d5c7eb11e9) (w 0x7cc1008203127a 0x170c4b2803f03e3 0x7c423e403f924a 0xfc81589250ac2))))))) (q (q (q (q (q (q (w 0x11bc2ef8cbc83e3 0x5ac4af41fd8812 0x154c23e895d040a 0x158401f81f112ca) (w 0x1944b1902b124a 0x80c0d5893c807f 0x3c043c0890d03e6 0x24942b08de712ca)) (q (w 0xfc4b8854910ba 0x6ae815806512c6 0x364472682ff15f1 0x80c49e895f11ea) (w 0x1e0448681f3040a 0x25c449285611e02 0x2b6056895083e3 0xfc0d5811703e1))) (q (q (w 0x42ec4b241aba056 0x29f44ae893d0722 0x13d40f981a90de6 0x24942b087810ba6) (w 0xfc4b8830111a2 0x25bc03289632056 0x2a9c29c40658356 0xe220d5cde70353)) (q (w 0x3cc08981f1866a 0x14ac03281910396 0x25bc56684ba81e7 0x3c9c02442438ac2) (w 0x12746c4433592c6 0x25c486981c90486 0x3cc1e183b70776 0x40ac52d8aab0a56)))) (q (q (q (w 0xcd461d80650322 0x40ac2b0890d03ee 0x1b72079c0650322 0x1cec4b582c70c76) (w 0x204c36581fb0ef6 0xf0c1db897112be 0x25a40e688c30722 0x11bc24d849d0602)) (q (w 0x17846f1896f092e 0x15844f885850b0e 0x3cc03281912056 0x25c41a284ba8487) (w 0x42c2288ea102b2 0x2aac29585150b1a 0x11f402485bb022e 0x1940c8902b0ac2))) (q (q (w 0x2aaa19ac96f12c6 0x1cec27686c90b76 0x34644098b3f12d6 0x39fc1db8971060a) (w 0x7e44af88f502d6 0x15844b7833503f6 0xc0446180f300ca 0x40ac1218539116e)) (q (w 0x145424e8b2e866b 0x162429485e11bc6 0x90c19a8d8f0b16 0x3ce032819101e6) (w 0x1dc42ff869d12d1 0x16ec76b8e5f0f22 0x20bc23e843312e2 0x119c4af81fb13f2))))) (q (q (q (q (w 0x21cc03285611b1e 0x90e2a4886b0602 0x5d40ed804f1501 0x11f42198ed70f22) (w 0x6ac08f81210e9e 0xcd62a4886b0faa 0x257c2e0816b12e1 0x25bc19a81fb03aa)) (q (w 0x21744358c150486 0x6ac2a48121023e 0x24f42b0896309ee 0x55c613424392ca) (w 0x16ec2e081d112e2 0x3d2c81343a580ca 0x1b2439d43bb92e2 0x25ac1d283bb1026))) (q (q (w 0x23d41db80731a32 0x15840fd81f912be 0xe964b7902b00ca 0x7446eb815501a5) (w 0x258447a80731d3e 0x34e44b58bb311f6 0x25c426185bb1cbe 0xe94417874f08fa)) (q (w 0x15241808a751186 0x90c4f8858712de 0x24f481580650ac2 0x368467a415592ca) (w 0xf0c20483d300e6 0x44c1a1876e874b 0xf0c74f81d10a6e 0x6cc0f8411380ca)))) (q (q (q (w 0x45c83341f18786 0x7c40e581650b4e 0x44c1e1810d1c2a 0x24340fb80f30b22) (w 0x14d45b080652056 0x16ec03283c30ede 0x4341d28d88821b 0x166c4b180650b76)) (q (w 0x40ac0798965121a 0x24340fb856108fa 0x12a467a410da056 0x15fc2f387711b42) (w 0x1da089c3c31b12 0x1dbc5b08343042a 0x43408983d31dea 0x258c0fb80650786))) (q (q (w 0x3cc4b2890d0b36 0x24340fb8fe92056 0x1584079896502aa 0x257a03bc93d2056) (w 0x7dc0fd890d067e 0x40ac2b0847c81e7 0xec06d410d8b76 0x7141e28cd91c8e)) (q (w 0x3cc486895f11ea 0x4340fb81fb03f2 0x4364ea893d00ca 0xe441e68d9912e1) (w 0xe7c1ce83f48227 0x12ec379873b0476 0x5564b785611026 0x25942c281d512c5)))))) (q (q (q (q (q (w 0x5544b885e31a0a 0x21ac0fb81fb121a 0x152423e88c310ba 0x15842dd810d0602) (w 0x257449e902b00ca 0x55c779410d80ee 0x55447a897107f2 0x44c0fb81f9121a)) (q (w 0x25bc032856108fa 0x40ac18088d11186 0x2d9427f411392be 0x15841e683f9068a) (w 0x71661783fc82ab 0x191c34883091cc5 0x25ac73086810d96 0xe441e2875d038a))) (q (q (w 0xd1411d902b07f2 0x12ec2e785cb0e76 0x44c0aa89711026 0x25bc032856112be) (w 0x22dc18088d11186 0x259a089d02b0a72 0x25ac3408bb311ae 0x1cd42b0830110e6)) (q (w 0x428c45041c592de 0x75626a8cb51062 0x5dc3718ed512c9 0x95c1ca87d706ea) (w 0x20c4263897683e3 0x2d4c4b481f10f42 0x1c144b881d512d6 0xd241a787030e0e)))) (q (q (q (w 0x257403287410e76 0x22dc461881912de 0x2da428f87a90a72 0x27e423e848d0a96) (w 0x7ec18088730ac2 0x329c57941f1927a 0x134c39a8831072a 0x2b5a19fc7070e12)) (q (w 0x147431486530d62 0x1e8444788311856 0xc0446185610fb6 0xb2478e43438d8e) (w 0x7141a1839514e6 0xcfc27f8349069e 0x11f424681f10876 0x21cc08981fb13f2))) (q (q (w 0x15844b783011032 0x1dc4ae893d2056 0x12bc3374077821a 0x18ec4a8862d1652) (w 0x259c35b896915ae 0x25ac35986b10dba 0x2da429c88c911c6 0x158430684c30a96)) (q (w 0x411c66c83fa8227 0x392a0e2c20912be 0x325c54b41f18d76 0xdd61e683f90687) (w 0x235a1d2c2011249 0xeee3c2896711be 0x25ac87c896f0af2 0xfec68c83451c8e))))) (q (q (q (q (w 0x23d44928c27079a 0x824103820112be 0x109648685bb2056 0x20b4227c20311e9) (w 0x1146102895f084a 0x4b42c28d4f1521 0x20d44b18a6712ce 0xb1c4b584d91422)) (q (w 0x2a5c1fd896f15fa 0x257c61383cd06c2 0x40ac0fc820b127a 0x249468284250b76) (w 0x3f94420445b88a2 0x125e6828a4116de 0x38e409581b71081 0x6ea0dbcd05092e))) (q (q (w 0x2dda0ddce39013a 0x125e0f180d300de 0x2a4424b809917ad 0xf40db89d50376) (w 0xdd44af41b79a0a 0x23d40db81bb9dde 0x1094228892508b6 0x2745488b3c836f)) (q (w 0x3160f380c50132 0x3141bace251521 0x1dbc1228b22818b 0x6e45bb8b4702b2) (w 0x125c0378a910366 0x31441680d901a6 0x2745bb8c06818b 0x85a062c0c50132)))) (q (q (q (w 0xec5488fe31fde 0x6ec062c0c5006a 0x20b44af41bb836e 0x6ee0dd8925040a) (w 0xe960dd83a51219 0x309c1fd89fd1c8d 0x24340db90ff079a 0x24f20ddc3a50376)) (q (w 0x2a5454b43a583f2 0x23d40db8207121a 0x257a0dbcc270376 0x23d40db84258416) (w 0x1b944b441b78376 0x6dc101892488a3 0x28fa0dbc1bb11ea 0x308c157895d0bca))) (q (q (w 0x80c47a8a9707f2 0xc044688201121a 0x147c3d4854910d6 0x6ee81581b712e2) (w 0x25bc55e84f5147d 0x40ac6c883fd07f6 0x3a5c4b281b712e2 0x23d40f9893d1c4a)) (q (w 0x80e100890d0406 0x24920ddc2f30375 0x259449281bb0406 0x24320ddce251d2e) (w 0x113c49281bb0402 0x6ee49289ef124a 0x2e52100c61f12cd 0x257a101c4090a76))))))))) (q (q (q (q (q (q (q (q (w 0x6ee49281bb040a 0x257c102ce9b1c8d 0x6ec0ac8b771dde 0x391c24b8ef0855f) (w 0x1bc157810f0366 0xabe0dd80d301b2 0x244af8e391ddd 0x6fc0d9810b07fe)) (q (w 0x354a0dfc1bb00de 0x6fc0ac8b771dde 0x33e06781bb00de 0x257c7778a4d16ed) (w 0x5644ea8a2f19b6 0x79a179c1bb02c6 0x391c4af8eef06ea 0x33c06882f3021e))) (q (q (w 0x3362157c1bb055e 0x257c179c3ff1d32 0x32c0858ccf1dde 0x562065c1bb055e) (w 0x33c0658a251566 0x71a065c2af0376 0x33e0dd80db19b6 0x257c06780c305e5)) (q (w 0x2ddc00480f51dde 0x56401080cb0376 0x43470540cf855e 0x18c02f813d0392) (w 0x1c04c806f0136 0x58c0ac8021019e 0x3bc204cc2af0376 0x6fc06d40cf9c8e)))) (q (q (q (w 0x33a065c0990196 0x333c06581bb021e 0x6ec15780990216 0x336451681d08133) (w 0x6ec1ab835d1c8e 0xa72065c15702a2 0x78c0e38b250672 0x55c0a888450302)) (q (w 0x33c66781e8819f 0x5440dd81b71dde 0x402067c95f0132 0x6046a581cb0666) (w 0x6dc299852b1ec2 0x6ec0a8884502ae 0x40427086ac8203 0xfb434a82c712d6))) (q (q (w 0xc0444d88190c76 0x21144a8895d0732 0x363c777896f0c96 0x33c039806f00e2) (w 0x6dc4b8902b12be 0x5442b083450376 0x1c406540cf8132 0x2640dd80cf152e)) (q (w 0x6cc71c80088197 0x32c5bb815b0216 0x257c77781bb00de 0x2640dd8071152e) (w 0x6ec5208eee80df 0x34455981c6819f 0xd5c1ae8e4719b2 0x257a080c1490376))))) (q (q (q (q (w 0x1bc04c8101019e 0x1bc0f48eee80df 0x40612280da819f 0x42c0678ccf1ddd) (w 0x6ec065806f02b6 0x257c1a1809880df 0x12aa037c1bb00de 0xa7c205800908e2)) (q (w 0x7344b281110216 0x25c42dd85c10392 0x72204cc1bb036e 0x333c70b810b0062) (w 0x1bcc4af8eef025a 0x25c4815839119b2 0x1d2065c1bb036e 0x42c205800900c2))) (q (q (w 0x1d60dd81c70222 0x32e5ca80cb1bfd 0x42c052815d0392 0xd9c7778ccf024e) (w 0x26403a8cd912be 0x1d64b781bb042a 0x29409380cb02b9 0x16ec4af8eef199e)) (q (w 0x71c0e48339078a 0x6ec03a8217021e 0xd0c1ff407592de 0x2a44777895f19b2) (w 0xd401e81bb00ea 0x30406380c90076 0x2a44563407580de 0x36444af8eef199e)))) (q (q (q (w 0x31c01a81bb00ea 0x2a440f3407580de 0x6ec66c895f1dde 0x1d4037803b006a) (w 0x51c7ac8b768077 0xd40dd8a9103c6 0x26601d807500de 0x3bbc4af814d07f1)) (q (w 0x296037803b0132 0x257c086834302b9 0x6ec05280991dde 0x574101858c8183) (w 0x81406b40c79be2 0x31c018858109ba 0x24f407980750182 0x264777895f0076))) (q (q (w 0x1bc01e81bb0bba 0x2a5c5ca403d814a 0x6ec01e807300e2 0x29404c8eef12be) (w 0x54c72383fe807b 0x286a03ac1bb021e 0xf40e88071019a 0x264777895f00ea)) (q (w 0xee0dd806f0076 0x32541238b7702b1 0x292c100403d9c12 0x336401e83a480df) (w 0xec47a81bb07f2 0x74414c83fa807b 0x6ec01e8a970792 0xf601d88f5084a)))))) (q (q (q (q (q (w 0x1d601d842511e9 0x2665488ab90011 0x24f441b80a5a182 0x6ec01d88f503f2) (w 0x25ac114806e8183 0x3824037c95d05f6 0x15c0e38cd9076e 0x10044a88a6700f6)) (q (w 0x25c48158a230306 0x25840fc893d036e 0x23d40dd80750182 0xc42c640c78076) (w 0x56c7fd83611686 0x2edc00d8fd302b2 0x2ddc00481e503d2 0x24f441b80c1018e))) (q (q (w 0x6dc01e807503f2 0x6e01d88f50376 0x259c71b8d4f12c5 0x25bc4b589f5106a) (w 0xd840ab82c7185e 0xec81583f907f6 0x6d40858009021e 0x6dc4b881e50036)) (q (w 0x6ec5bb8bb712ca 0xf601d88f5084a 0x1d601d820b11e9 0x30c41fe806f19b1) (w 0x52403a895f07f2 0x254404281e514ce 0x40ac01e8a230306 0x23d40dd81b712e2)))) (q (q (q (w 0xe944b0801b0076 0x24f201ec03b11ea 0x42c01e81f9014a 0x6ec01d88f50036) (w 0xee18284908037 0x7d430482cd1721 0x191c72789690ec2 0x229c4688b690d72)) (q (w 0x152c25d889b09fe 0x259c36089510602 0x24544b8902b0f0a 0xd141c8896f1c42) (w 0x257466c822d07fa 0x391c0e28bc3076e 0x7dc49e820711ea 0x6c486820912be))) (q (q (w 0x396201ec1b70376 0x188c2b9806f89da 0x217438186b10d66 0x258c815854909fe) (w 0xd144b78e21122a 0xf44b586b512c2 0x23d472381c507fa 0x6ec0fb893d040e)) (q (w 0x6c486820912be 0x24544b783450976 0x391c71081c507fa 0x7dc4af88f5127a) (w 0x25c48158209040e 0x6c48681bb036e 0x257c1e283fa807b 0x6c48681bb0412))))) (q (q (q (q (w 0x17041dd4075807a 0x24540db89712056 0xd1487c896f1c42 0xf40fb893d1d46) (w 0x23d417f896b0376 0x2434104895f040e 0x71a052c0750036 0x3060c38c190186)) (q (w 0xcec06080a512c9 0x23d449e83c51d46 0x81c0fb807512be 0x6c48681bb0412) (w 0xa4422f403d807a 0x2960b285a680eb 0x1102060cb030011 0x3b744a840c3801e))) (q (q (w 0x3262e08670818f 0x32e4108a750481 0x25744b28a311279 0x33e6d18ef0819b) (w 0x3ce54b803502c5 0x24ba085c6bb0061 0x1c0c510410d83e6 0x259c62989fb0c2e)) (q (w 0x4464e78ead081a 0x3c6c3b680f70df9 0x383c38186830922 0x2584566863d13f6) (w 0x1aec4f88967169a 0x1ac44b581110d72 0x176c2ef8e5d1a56 0x21dc4f5887313b2)))) (q (q (q (w 0x25bc01e85bb03b2 0x3a1407b8e168223 0x5366b581499d66 0xe2c55f8df91f81) (w 0x10c1a28acd111a 0x36244b78bbd17ce 0x370c01e856113e2 0x2f940a68a210e06)) (q (w 0x16d42dd85290c46 0xbdc06a40439cba 0x132c266896b11ea 0x35466e824081ab) (w 0x2584031805d007a 0x3564004840d0892 0x110c0218a33139e 0x14a420585bb08ae))) (q (q (w 0x39745f285b5160e 0x534759864d1b86 0x3aa44b540438c46 0x2fe402d86b50fa2) (w 0x1dc44a18673118e 0x1654719863912ce 0xf437c896f07a6 0x3a0c2b081170e06)) (q (w 0x5945108c85139e 0x2d1449e8eb306fe 0x67c6dc812f004e 0x39742af814d0b6a) (w 0x201c500888682a3 0x59449e815112e2 0x2aac2da8b45124a 0x39742af8117007a))))))) (q (q (q (q (q (q (w 0x5460a689cf0ac2 0x3ab40048c570085 0x39742948d891466 0x54e0a68eb30c9a) (w 0x2e6400f80d321c1 0x76c08b807b0abe 0x201c49e803d00b6 0x764439819b0f9a)) (q (w 0x127c2538a330ac2 0x6440cf85f11b72 0xf45f3815302ca 0x2f8c2dd814d1cba) (w 0x259c4fd87aa82af 0x27ac08b863900b6 0x38cc211896f143e 0x1be443f88771a56))) (q (q (w 0x55c0ec85df155e 0x24f4519802b0ac2 0xf40cf819b1b72 0x2884381814d1cba) (w 0x44402141578b76 0xac01485610c72 0x2f9c70b8dfb1466 0xae72e8be302a6)) (q (w 0xac0048df90a11 0x534759864d02a6 0x5940ab402b97c6 0x354602402b8056) (w 0x285c2058961093a 0x109c00f85611d06 0x36e43e18a330846 0x54422b819f081a)))) (q (q (q (w 0x5340158c850b6a 0xae72e803d1b86 0x25ac2e984cb0bf1 0x305c3598971100e) (w 0x4bc49e803d0b2a 0x188c214855f022e 0x3704234846f12c2 0x321401584050812)) (q (w 0x249451985b502ca 0x10e72e8b451556 0x3c1a06ac62119e1 0x1af44b0895111ca) (w 0x45c06a862308ea 0x1584642802b007a 0x10c72e8b45127a 0x392c63c40d59466))) (q (q (w 0x2fe435e880712a2 0x157c5cc840d12c2 0x2d1449e804301aa 0x5946428457007a) (w 0x3c1a021ce5d0b6a 0x25843118c050996 0x157c5cc840d0852 0x115c0158e5d007a)) (q (w 0x3565198561190a 0x11d44b08bb31e0d 0x21cc5198561190a 0x4cc49e805b0f9a) (w 0xf4021895d005e 0x16d40b280d5022e 0x1acc69041519cba 0x54431186bf12c2))))) (q (q (q (q (w 0x24f402d87cd10e6 0xbc06a81170266 0x28cc2b0804312ba 0x16d40b2802b007a) (w 0x18dc21640439cba 0x111429a840b08d2 0x3ec2af8bdf0922 0x19c021800901ea)) (q (w 0xac72e8c850b6a 0xddc381803a8087 0xf44ae83a111ba 0x5144a8403b92e2) (w 0x10344078e4b0852 0x17e46e28961007a 0x66c004893d100e 0x59401d8d13033e))) (q (q (w 0x2abc6f789251c16 0x16ec0158e5d0bba 0x2ecc43f87a90996 0xf42b089610086) (w 0x2ccc47289508077 0x35601e819b127a 0x1b044af87c112a1 0x37e42a68d49104a)) (q (w 0x3545838ebf08ae 0x17c408886230c52 0x14cc015853f034e 0x2b8c43f88230996) (w 0x15844b08bb310e6 0x160c4b78431007a 0xec2028d2b022e 0x318a06ace5d0086)))) (q (q (q (w 0x1af433f895116f6 0x2c1c22b886312d2 0x24942f1819112e2 0x29d4015861701aa) (w 0x25845d98873112a 0x356021803d0ac2 0x2574017803d050d 0xec2c285830b76)) (q (w 0x36fc4b580d50086 0xee01590cd0056 0xac72e8c832195 0x133c47a40d58076) (w 0x664501893c8223 0x19ec70580f50012 0x18dc4b589510c46 0x3544b08dbf1666))) (q (q (w 0x28cc4e78bdf022e 0xac02185bb0076 0x29ec2a5402b807a 0x105404984cb07c2) (w 0x259c4b0896b12a2 0x1ae435d86b10d7a 0xac4ae802f12c6 0x1a147608966805f)) (q (w 0x1aec4b48b290d7e 0x178452d897112a2 0x30aa01dc46900ca 0x97423240439122) (w 0x259c56b8ec10cd2 0x14ac555895d0d7e 0x1a142cb80650816 0x225c2dd86bb12d2)))))) (q (q (q (q (q (w 0x135456188390a8e 0x183423e848d0b96 0x12b48158561007a 0x3b04658866881ab) (w 0x25a4815896715ae 0x2b0c4b588390d0a 0x258421886bf0d6a 0x35476540f592d2)) (q (w 0x12344b086bb01ea 0x172c2a388970c1a 0x1584417896508fa 0x61c2da40d5807a) (w 0x15cc5f984ed1e52 0x132c4b586b312ce 0x194417896501aa 0xf4306847d0b76))) (q (q (w 0x258c29c8aa70ac2 0x176206acd8f1b12 0x259c2b98d5d09e2 0x132c263896b0d66) (w 0x123403281a70ac2 0x235c07acd8912c6 0x183429c8aa701aa 0x51601e856108fa)) (q (w 0x2a9c06a80f50465 0x158423e860d0a72 0x149c3294151807a 0x13dc3f4415389e2) (w 0x2b5c0a985d91052 0x1940d384d502a2 0xf4306847d091a 0x1cc429c88b70ac2)))) (q (q (q (w 0x51406a8d8912c6 0x35407a89611d96 0x158401e860d08fa 0x18b206ac539154e) (w 0xc3a07ac43b0826 0xc8427d88cd1622 0x200432986eb0e76 0x176441488130976)) (q (w 0x259c56b815301ea 0x11f42468065034e 0x27ac2b0803d0c1a 0x2ad429c88b71192) (w 0x3d64b4896f0a8e 0x1b2c7f3832706a9 0x20a440488911856 0x12ec39d843b0476))) (q (q (w 0x12342b085cb1026 0x132c644414592de 0x54e01e8ba082a3 0x158401e88e31911) (w 0x3d3c409804282af 0x1e4476b404392de 0x606815815282b3 0x30dc3b788ad16c1)) (q (w 0x60e2dd80651cbe 0x95c186817906f5 0x20a43df820f0246 0x5c21989691dae) (w 0x25ac0d583e30d62 0xd244f881d512c6 0x18345668351069e 0x14e455385bf0b7a))))) (q (q (q (q (w 0xc0440c8547101a 0x60c4ae81d312de 0x11f406a882f12e2 0x259401e85612056) (w 0x10ec19f41b392be 0x257c0d9889b09fe 0x25744b785bf0c1a 0x35441789710306)) (q (w 0xf42b0902b08fa 0x16ec032815512ca 0x25c406a896f08fa 0x15844b2902b105e) (w 0x25dc4b54183807a 0x16ec0aa80648367 0x25c406a896f08fa 0x15844b2902b105e))) (q (q (w 0xcd460a4155807a 0x10ec19f817c836b 0x226c27f8239050a 0x243456686351a16) (w 0x257c0da896313e2 0x25bc0c1893d02aa 0x20bc2df8aa71032 0x14e4180860d01aa)) (q (w 0x15844b2902b08fa 0x55603281a7007a 0x3d20bec0d500ed 0x165c25688d70d76) (w 0x16d207ac0d502aa 0x25840c08967195a 0x16ec4f8896301ea 0x2a9c01e856108fa)))) (q (q (q (w 0x5f403281870a72 0x420400440f582aa 0x30640f28e3f0aa2 0x61c07a8591096a) (w 0x11f406a85bb02fa 0x554032803d0ac2 0xc9c1d740d5a056 0x111c20f828b0476)) (q (w 0x208c2658a191452 0x2ecc43c8b0910fe 0x346c139824281eb 0x1942f383c30ee2) (w 0x35420484050b1e 0x1c3c196871682ab 0x5e618681790dda 0x48c3c880870275))) (q (q (w 0x2b0c45e87bf02f2 0x16f400b84331052 0x11f40d584f707c6 0x14e445b8aa70c1a) (w 0x259a091c5490faa 0x2ca422b87b302ae 0x7f465e896112d2 0x257409189651966)) (q (w 0x1cc409f902b02aa 0x15844b18dff0b1e 0x12142048405007a 0x1944b885e712a2) (w 0x54c56b412381aa 0x4ec6d988ae8277 0x149c28e86e90c2e 0x179c24281a70bb2)))))))) (q (q (q (q (q (q (w 0x25c42cb80d500ca 0x22dc01e856108fa 0x131c0d9413b8a72 0x1584306813b09aa) (w 0x1da09dcf15007a 0xf4c03285e7018a 0x34e44b5407781aa 0x183403b88f509b2)) (q (w 0x1942f3803d0ac2 0x166470d40c581aa 0x2e3426b85bd116e 0x2b5c306847d0a72) (w 0xb020aac969007a 0x133404281c315ca 0x2ca40aa86bf12c2 0x55678a8951007a))) (q (q (w 0x208453a84b91e0d 0xf344af82d31142 0xf434e87710722 0x254424281550bce) (w 0x5563988f1512e2 0xf3c10b82fd0225 0x25ac35286a30ee2 0x1942f3803d0996)) (q (w 0x2b5c5c6411381aa 0x11ac4b48b2902a6 0x3c544a880d508ae 0x25a45948ec082a7) (w 0x12ac4b386830d3a 0x44c4b081530d7e 0x55447a80730986 0x4ec4b280c50ac2)))) (q (q (q (w 0x25c403285e71e2a 0x3c5430680d512a2 0x2e1a062c03d0ac2 0x3d443c895f1612) (w 0xdac01e84cb1766 0x166433440f592e2 0x11f42a388970ca6 0x1c0c01e83ad12ca)) (q (w 0x1afc56b89690d06 0x33243a280f512c2 0x1014204843912d6 0x48c2b081a712a2) (w 0x3141e187710d3a 0x3544b880650bce 0x1dc47a40f5a056 0x3d4815860d09b2))) (q (q (w 0x3141e1843912d6 0x19401e856112e2 0x1de06a8409080a 0xf4c09f86190289) (w 0x10ec3cd885109fa 0x18344b789eb0e76 0x172c29c88b7090a 0x1584417881308fa)) (q (w 0x3546ff853f007a 0x186c35881ae818b 0x214427e80c512d2 0x10ec7a7879b1102) (w 0x172c4f588b70e76 0x20bc23e85390c1a 0x37fc409853f2056 0x121401e856112de))))) (q (q (q (q (w 0x35b2062c07701aa 0x25943aa80d50076 0x158401e8077105e 0x1ac46448ad68077) (w 0x259a07ac03b12d6 0x1cc44b48c891afa 0x14e445b88c9018a 0x224407a8547112e)) (q (w 0x131c3cd88511e9e 0x20bc01d8ecb12c2 0x158423e85cb0c1a 0x3542428077007a) (w 0x11bc34d84aa818b 0x133447a8073018a 0xec4b58ecb12c2 0x18344b285bb0986))) (q (q (w 0xf42b0882f08fa 0xee03b80d500ca 0x3c54773893b118d 0x25aa01dc0650076) (w 0x158401e86b70bae 0x258201dd02b0076 0x132c46b407782a2 0x1d145b040c592d6)) (q (w 0x3d601e852481ab 0x2fda089c5bb0fb1 0x65c69e41238ace 0x5160cb8ac48277) (w 0x2c5a0a8c33107ed 0x2344137415389ee 0x2ad42a341559046 0x1a1476041579716)))) (q (q (q (w 0x5f62dd84e882f3 0xa820c0c3b707f5 0x137426041838352 0x19c0e441a98136) (w 0x33a42d341ab80ba 0x9842a441afa056 0x9dc10a831a8367 0x24020dacb9f1662)) (q (w 0x27320ddc94912ae 0x21745a841bf935a 0x3cc7a141c58a92 0x92415140f382c6) (w 0x6c05b41cb842e 0x102c08781ca8037 0x36423480790532 0x52c26e84c101a6))) (q (q (w 0x7401480030a62 0xa6407940798042 0x24f206cc0d301b2 0x12f426f8dc9014a) (w 0x15840c140a5a056 0x40ac03c80a501b2 0x2dc4b184ed022e 0x3e409e8021003a)) (q (w 0x1e600d86b50d86 0x40ac052cbed08bd 0x1e449e80b78d86 0x71200dc1170036) (w 0x258c81586bf175e 0x144c29786b5080e 0x45c00d8e8100f3 0x19c200dc0f909da)))))) (q (q (q (q (q (w 0x24f481581af0b76 0x1374004812f2096 0x45c6ba84c10986 0x6c2aa850301f2) (w 0x24f401e80a481b3 0x40ac06c81a90d86 0x6c2818555022e 0xc940738e04814b)) (q (w 0x194c3778c030096 0x2b5c005845f0b4e 0x22dc004803d12d2 0x40ac2a388970a72) (w 0x115c07c84ed022e 0x1aec05284770d7e 0x29649e801b1cba 0x36643a897510d1))) (q (q (w 0x15c26086b509d5 0x15e0e489750356 0x366815803d01b1 0x3640b2803d00b5) (w 0x1b0c4a885490faa 0x14c449e81172056 0x15442aa8c1b0a5a 0x3baa06cc01b014a)) (q (w 0x2ebc82f860d0192 0x1ad426185a7176a 0x40ac010812f0982 0x120c01e8009022e) (w 0x319c68e893d01b2 0x306c296840901f2 0x1afc05285510aaa 0x6d206cc6bb0036)))) (q (q (q (w 0x40ac36185a702ca 0x36449e80f9022e 0x28bc1fd40f38d76 0x412c81c9037076e) (w 0x24010812f0982 0x102407c848301e6 0x155460d852d0a62 0x1aec00d80a50aa2)) (q (w 0x63402b40f381b2 0x3734679892480af 0x3bc45c28057021a 0x15e815854910d6) (w 0x169c0b28069173d 0x2ed45bf410da056 0x130435a84c30482 0x1ec1808873021a))) (q (q (w 0x2fb2086d02b08be 0x117c0b2810d12ea 0x3cc36180570b4e 0x1024298852d01b2) (w 0x45c8158c1b18ce 0x15542a880f909da 0x24f435d801b014a 0x17484e840a80af)) (q (w 0x137404d81a908da 0x141449e8117016e 0x4d400d855500ae 0x25aa05bc0f90006) (w 0x2da06cc8f5175a 0x4bc82540b7807a 0x45c81580750012 0x6c05b893d01f2))))) (q (q (q (q (w 0x2e045ce848280eb 0x1aec052801d0042 0x141403a84dd016e 0x3e4004801b00ae) (w 0x16a4761401b816e 0x6c0998d28803b 0x2e445ee8f5c80af 0x1024234851280eb)) (q (w 0x120c2d781e6814b 0x1e4c05280af0d76 0x2de00d80f90272 0x259449285c31759) (w 0x29d4079c96b11ea 0x2ac03381e6821b 0x6c05b805700cf 0x19e033848280af))) (q (q (w 0x6c02b847916ed 0x4b40528066816f 0x2dc07c801b00ae 0x3e402b812b1c52) (w 0x130c33840578036 0x15c81585550982 0x424433840678b76 0x19c4b1902b0366)) (q (w 0x16dc2dd84ed022e 0x6c07c8b2100ae 0x19c0cc8d2880cf 0x369c69d40a58036) (w 0x21741508561122a 0x130c276902b0a92 0x14545b889fe816f 0xa842b08915016e)))) (q (q (w 0x4ac4b1854910ba 0x130435f80a50266 0x13b408b902b0d6a 0x16ac0f0805701f2) (w 0x2c2c033801b030e 0x6c07c80670332 0x101c35f842e80cf 0x155407c80670a26)) (w 0xa58052 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(13,116012369559703),(14,995413179554685074),(17,126455515504783),(21,14698602610),(22,1121525513992953970),(23,1058466321438490655),(24,995415378846400626),(25,3033022500816123363345640462213086264139325454),(27,481918149437308975),(29,1777779),(30,33),(31,139102784815219),(32,75264635254997320633229446),(33,7626800067015688746573870955954248),(36,66194370617440249982484502),(42,20771479608894411059501318760839897102),(43,116012369928343),(45,10551816850933027127318),(50,14563901555),(51,986404330763640864),(55,134155586125907),(58,309519165923762285322587865105),(59,15503835217),(60,539807147018841826709767602198),(63,1932106368723574816),(64,8855148803294063091727),(65,9150512881256066441231),(75,23575750664013640577925126),(76,932332544577388678),(79,5050854815561786180684566646612000),(82,950373334184550432),(83,2891838),(86,87420772081710),(88,1892398),(90,1121515067424538796),(96,8634067138824708964486),(97,1823999082314743823),(98,16108019793),(99,868398),(100,562999986569592864),(101,176477790928928),(102,8043618172533635022862),(103,99516406693921),(106,1103501218133999731),(108,1585399019894177824),(111,1925166),(118,136902151200949),(119,134700644655253),(121,12987588811659330846752),(122,131955220480062),(128,7674678793512701493384),(129,7969961829221736317074),(131,9335151511563211866284),(132,1035949424760234190),(133,1058467423098429554),(134,15828387399010601795616),(136,12323073621712030973966),(137,106394622706556704860012576),(138,10551816850933027094542),(142,12618117929806504124441),(145,225331988959537450160681533446),(146,3172948079714691530758),(155,1657386792527913033),(157,842269348257161331),(160,8782503735888970096005641551355918),(161,106115355795602),(162,102816082550923),(164,1017933926738583666),(166,1017933926738903154),(168,869298094323687600),(169,4280162589091381624882),(170,8783303496237146274366720655712288),(171,4612194984015327379516),(172,3431504264859693957126),(176,1540279456911474758),(181,139102583791803),(188,37783175123059703584112682),(189,1824007880823758854),(190,1585388572453232672),(191,27202970889757340920266758),(192,106115422879901),(196,106115490021551),(197,120407060603014),(209,17531121683048928624328710),(210,309519165923766780676683456544),(212,7822351843439678726283),(216,47189460052425859396275059923991371802),(217,391858252256100374),(219,2072609),(221,5801348550340646313704295925809174),(222,7121285482350571135129),(223,1135043459901522009),(224,76473745587108479151587442),(225,193519952724000),(236,193520221224992),(237,10551816850933027127310),(238,1558296054712582170),(239,76473745650164368942637170),(246,711654513233231905),(247,86441553689107622403383310),(248,129203219849231),(255,1080977170870444062),(263,222104838832168),(265,1121528811319795827),(272,6125540258811272052672876463357994),(273,788223404620783751),(274,1558361475721683018),(275,616564265785070719723181252782),(276,34155954825249060804501518),(277,76473745564587181741637746),(281,1925198),(282,6494042137350181625991),(286,13208386729564038815782),(287,1585333595194130464),(288,193520221159456),(294,1540279456911376406),(303,36574175471424535349559328),(307,3394556734618204373009),(311,7708108006276379231926934898696224),(313,139100771573917),(316,927827294809628700),(320,131955422773392),(323,74962256181087481713115168),(326,9298086840439994327101),(329,579418808948415062281202778248),(331,69521167673662054769836182),(333,936862531476611143),(336,1540279456911474710),(340,3357640721874572009491),(346,53199082445646305766228104),(351,37783101309053563033845792),(352,12323478996806590398478),(360,103366643761299),(364,309521582816053719262191419409),(366,960738189015429097558074720273),(369,33851841631294956146851856),(374,869293695672983697),(376,13651644583309495656498),(378,626472622282310626644432740504),(384,3383358),(385,76170997623370205348618379),(389,20605366681673887102344423472401563686),(394,76473192036149335736828076),(395,1017931725836279922),(397,98968060182643),(398,134704335896755),(404,4612082370932885618717),(405,8295815047059456848576262514737184),(407,126034796609696959604080660),(416,132503701987442),(421,4464512927989814886425),(422,2398355978600413659161),(425,106394327428017445472501839),(429,1020099166546521173416250572832),(436,63145794036037720617211347521329856569),(443,1414163272303001626),(444,1414163272302936090),(445,1414162721943142426),(450,1504246261309063182),(461,11585073224685896048666),(469,126035128894303908177338399),(488,9335174026808475754610),(490,2398355978599809671185),(491,76171477090079192420417688),(492,76169411027718040785748122),(493,562985691509030944),(494,11806564761258609205280),(495,37783396389389903293841439),(496,1504246261309030414),(501,414381199000584218),(503,11806208975238779568160),(504,7870515857365382683056122205012000),(505,11806208975238511067168),(506,2361439975203838165016),(512,87421711663243),(513,216059672625224),(519,309519770386672096487546535967),(520,1504245711217672206),(523,869297544165040273),(533,1925222),(543,279801350429790208583092281358),(547,11806425149670160719904),(550,96217938968711),(552,579383444399789070069419859982),(556,1873559573567758368),(559,279240771163570190),(563,1121502422637977753),(569,7600896314770914394139),(574,50583440965664),(575,96217938993287),(576,579422134970316159343226077299),(579,32039854998553744164143110),(583,37480722275687667310362664),(584,134154512908402),(586,1020100375767538236669171064861),(593,124258908258418),(602,118208171581587),(603,27808540770861508565794848),(604,1585329197147226129),(607,66196621656182437750923407),(612,136902151110825),(622,116562259992721),(624,132505379938449),(625,34760565286481620881547311),(626,10551803340134145040406),(628,1585329197416046624),(631,6936809416135599331503817682403334),(633,6494033123002691993736),(639,544999332492329016),(643,120410819158130),(646,118211661160562),(647,120410684416114),(648,569518312498392242719450267763),(650,963886882650996851),(651,981901281160478835),(652,981902380672106611),(655,3539006),(660,120410617782426),(668,3440702),(670,1135026962529230864),(672,3394610784961363705887),(675,3407934),(676,3506238),(677,3473470),(678,827042477460455760500823244872),(685,136902151102633),(690,1053962723153666195),(694,299615644945346908628552384544),(697,12618608822715979284559),(701,1080977173152145472),(702,36271058496239748084465688),(704,968391028141899890),(713,307045703955184262901943222304),(720,123624987840968476690931730),(721,32438948806682),(722,846853145309220565352855535686),(723,279240771163602966),(726,8154397743114857177230),(738,292768064666533920),(739,8634004027399043792938),(740,940939013525403961419945697309),(748,37480131907821365445066780),(750,121510733349021),(756,1504253408134668358),(758,37783101309046414865858589),(759,55497418989722276008234279252146061382),(761,8670960626972531286130),(762,871585959134056323021737222176),(763,65288857254216050618286216),(765,3383355),(766,12765628834750780792858),(768,12322888959833724805134),(769,1012721393541556220450100592650),(770,355810211233259542),(773,4464526432741718720537),(774,48383880839200),(775,409860003831472157),(776,4612194984016132833342),(777,4243233078742872473638),(778,7018337710537631101633530939990094),(782,8486470661086043594866),(786,15436898419),(787,15705333875),(804,36271648864101102483046444),(806,102816350888050),(807,4746623651378383082843009983168538),(808,297139463225581012236298698758),(809,522480785270915134),(816,2535600817008984088925786398326816),(817,292766414593589277),(819,9150269643441586962464),(824,50582904094752),(828,130305953980587),(832,4464634545523806371902),(841,33853944816841031007215656),(844,5132046387552089907998960790126707),(848,1504264403250921486),(852,8855504637148823773299),(855,13355924648408021327914),(869,37783396492999086156791868),(872,1657386792527921232),(873,1657386792527921200),(874,1657386792527724592),(875,1657386792259289136),(877,139104932995265),(879,9335133493863415980146),(883,109412029908191688335450154),(888,4612231017211466842174),(889,4612231017210392854588),(890,134704335839346),(891,124808731189362),(892,1139547610090717298),(893,134155586650226),(894,74961555222847426533671026),(896,15237492522483032907790),(902,4169432583401338306577),(903,32989308665882),(906,931043344219167655751412285492),(908,139104933027954),(909,136905641074802),(910,136905640812658),(911,139104664330354),(912,76473745632143375913828466),(916,1139543209829310579),(917,626472622134709627167352127603),(918,396364600662540310),(923,968376734893449369),(924,517290344743233387603466977292448157933625),(925,1693419988130267224),(926,1693419988130267192),(927,103366643605651),(928,1693419987324829752),(931,13577348635934797389872),(932,75264635318065312367788238),(935,544983938792669216),(937,4169432585602509176864),(939,544986137815924768),(941,4612194984015730008106),(942,1711436585663037500),(943,1711436585662906428),(945,4612194984014522073136),(953,76473708738656327737770163),(955,4612194960923368480800),(956,1139543211641364653),(957,292768064666468384),(959,4612208498113751253054),(960,562998336093945885),(961,11806479192865622130720),(963,76473745650166568704155762),(964,626464155262989642046774902816),(965,1116979578671136801),(966,279805883901577742343670726688),(967,9187464955233519591538),(968,213856219643910),(970,216055242899462),(971,218254266155014),(972,213308745809960),(973,220457719136328),(974,222652312666118),(975,224851335921670),(976,224853617901608),(977,12618608887587232473170),(978,34156139256653304165687328),(979,409871550515511325),(980,3547451),(982,145686498721798),(983,111225640025577860217970735),(984,3350797),(985,4243233078743140909098),(986,3318031),(988,3514641),(989,3547409),(990,9335174018565024350322),(993,986406525491798130),(994,563000536862277664),(995,279249568330498086),(996,3514653),(997,9298239943588489093232),(999,409869901449396250),(1002,3514655),(1003,32989308600346),(1005,216057524879400),(1006,35738087718941),(1007,309520072027714082450652397600),(1008,96217939001489),(1009,990912328437547147),(1010,3186987),(1014,8855301948774091194429),(1015,19647258394225192691040270),(1016,508942496047685664),(1017,3481903),(1019,3547439),(1021,9335174029561080512725),(1022,3186995),(1025,3350835),(1026,3285329),(1029,14508844018487257410519054),(1031,4169360520860974448654),(1032,27808651554915339658027039),(1033,136347831410803),(1035,136355885244595),(1037,911200040096166714917453103134),(1041,3547457),(1044,222656742391880),(1045,94909310753730187271462938),(1046,139101174177937),(1047,562999987106463776),(1048,224306009833544),(1050,4464621029225822404656),(1051,87421711753363),(1055,126449676312647),(1057,1121502422705234089),(1058,102815008792726),(1059,3514703),(1062,32342566113845914806902846),(1063,186372858675272),(1065,1504245711217238030),(1066,626472622134709627167687671923),(1067,106115490021547),(1068,9335174029558597247157),(1069,1657386792527921231),(1070,3514711),(1072,777460801270952862130324717608),(1073,13356005721448725102666),(1074,12765628834200219279389),(1075,1139531114798727325),(1077,3514715),(1079,1040449725516685447),(1080,1378133375638200343),(1085,2170366398229017461856369264246802),(1086,132504104542361),(1089,1121515066619011186),(1090,1058449279075737739),(1091,1585335794216992797),(1092,3481959),(1093,9187347846801613226030),(1094,1139516821147680944),(1097,623997044287575774020696080499),(1098,3383659),(1099,3416427),(1100,13872496542763753201720),(1101,544992735422562360),(1103,55501070128021961757398629006233034769),(1104,11806208975238779502624),(1106,11806208973589243494429),(1110,139102986346675),(1111,9335110971468977643692),(1114,3416435),(1115,3449203),(1120,1139547610761617589),(1122,4169432583403485921312),(1124,3449191),(1126,36573880323514957748928556),(1127,121510397894811),(1129,292764765259038737),(1130,1053958323832209555),(1131,1892430),(1132,708177872841365309530366246959),(1133,4612208486017848016928),(1136,1058466873409683661),(1137,508955141706596384),(1139,409860003831472150),(1140,34760417753075723381891134),(1141,10551893420373096783894),(1145,1080969473349263407),(1147,66196141802109452939427862),(1149,1585329197147217937),(1151,1080990364070625361),(1153,1932092624492707862),(1157,1117012562409136157),(1159,3394610785512663367712),(1160,105563317993505),(1162,136353804386393),(1165,3357586662186302021646),(1166,70729060313450380912541810),(1167,7600707110801684815898),(1168,106394770266968804477763616),(1171,76473561187221736735260878),(1172,1504315530608689166),(1181,106115422740637),(1183,72542633438249964938723358),(1186,7505105637502890508614596360028190),(1193,626472924366146531271154008233),(1194,86441110967250403264217105),(1196,72541969292369486036828192),(1197,972895727079022663),(1206,109412029908202684592807978),(1209,100953275899579284265820174),(1211,1974350),(1218,846816881224440323224990384150),(1221,224306345377817),(1223,12765628834200420999194),(1230,8855364976076176875535),(1236,1080981568514555993),(1237,827020117203327869744820748302),(1240,1504311682318065678),(1251,9664602193),(1255,986407080079966322),(1256,1504246261309063238),(1257,4464472389545183354897),(1258,14832836817),(1259,11142342353119804121105),(1261,1855545174051389472),(1262,126451958292585),(1263,9187564034978970435768),(1264,8486186887577791701081),(1265,12322785372643577421855),(1266,1585317101915709472),(1267,116560246309013),(1268,7708211984171665776226566818062434),(1269,3449209),(1271,10603470877),(1272,119311441690777),(1273,827020117424760862824603811854),(1274,131955220938833),(1275,8855486620552029077654),(1276,1585315452715278367),(1282,10551803340134145040398),(1283,26901403531150036876476422),(1284,8670811975195317854323),(1285,28110587807869520008265734),(1286,130868618266211813188427790),(1287,9335174026260062372021),(1288,544986138285834302),(1289,66196436950010233708871694),(1292,13577312604387052888111),(1293,869298093988085913),(1294,9335174015815440072885),(1295,3547423),(1296,1099002568590942322),(1299,213310893596689),(1300,11806425149669892284448),(1301,1080983767806247005),(1304,3357586677029776121870),(1305,986407080079450226),(1306,118210050646163),(1307,7464550728467797449360258563366960),(1308,15089576277628300705802),(1309,114852565094406983399596124),(1310,11142315338119512449038),(1312,716158662683582609),(1313,2914864812663677116442),(1314,4206091864026900660247),(1315,7674777866107433869448),(1316,6774938895399978805198602399047727),(1317,37783101309046414865981457),(1320,9335151508261589835914),(1322,481917599077490714),(1323,1121523864993988761),(1324,1139547605325471858),(1325,990912328102273181),(1326,842269349062525062),(1327,788217356300263559),(1328,1139513522008596634),(1332,96718677764131256539545629),(1333,113811198828698),(1334,716152614698401838),(1335,106115422945425),(1336,990912328102273183),(1337,11806208974139200765984),(1338,3514721),(1339,34155401386890355515187232),(1340,12885418031),(1341,3481935),(1342,4243165518152533000218),(1343,139101174472872),(1344,12765664862997775466522),(1345,139102986379445),(1346,9150638968849547518027),(1347,3383643),(1348,307042983687456023622700843014),(1349,594269254159224484082466930736),(1350,1139531664487506066),(1351,4612167953620597448730),(1352,87421711769734),(1353,3099395317540793450536),(1354,139102986444973),(1355,106115288629401),(1356,1139531116141191322),(1357,932332543839166598),(1358,11806208973589243486237),(1359,106114751766574),(1360,299616551602750575809202159648),(1361,70730241085226080816947315),(1362,1414190210337841178),(1363,3449175),(1364,3383639),(1365,990912328639144093),(1366,788225052746457119),(1367,139103053766856),(1368,16644751449),(1370,3416445),(1371,39881586467469552325556749537978343450),(1373,113812004135051),(1376,842260551291682894),(1377,213310893555784),(1379,87421510426771),(1380,102815008759955),(1381,1139547609419415666),(1382,136352327991353),(1383,9150454358104304099480),(1384,1139516821147631770),(1385,8633923006042299809964),(1386,102815008776326),(1387,128658296430691),(1388,986391133402873998),(1389,842269348257251467),(1390,1139547610090455154),(1391,31131758528153741401669642),(1392,86871888756769),(1393,3383631),(1394,2892111),(1395,87421241933958),(1396,3416411),(1397,75264635367604908268863694),(1398,508963937866727472),(1399,1139547610493419634),(1400,626472924403049029917168238768),(1401,292768064398032928),(1402,11142887365091176865806),(1403,1121502421832638609),(1405,132504104575133),(1406,139104395731117),(1407,9187460452737296728210),(1408,8486340030308973068315),(1409,1053963273782313099),(1410,9298212941231439749181),(1411,986406529451376754),(1412,3481969),(1414,13355929156955920621615),(1415,103367400792108542871592982),(1416,14020088509751536082989),(1417,986403781007851659),(1418,846779546363838579),(1419,522480784197009458),(1420,8634062630277010899082),(1421,9335151499467107565724),(1422,309520072064607570597802934301),(1423,1585335794418778144),(1427,118208171532426),(1428,128655343083563),(1429,102816753819802),(1430,118210050777247),(1432,8633918497494601515146),(1434,1918659564040838266886),(1435,32340684347767820887670790),(1436,11806997106822836772896),(1437,91277847263391892178780174),(1439,13651153631026661179442),(1440,9298145413631751454874),(1442,990912328639144095),(1444,113810125013127),(1445,13577348635934461386769),(1447,1135026963468754974),(1450,96217938935951),(1451,94018915745931),(1452,120407194738827),(1453,1139531116342493384),(1454,986406529451647123),(1455,116010960453811),(1457,927828394320977935),(1459,990912328639144083),(1460,3481963),(1462,9335169523761758765171),(1465,134702188085363),(1466,716156463526002822),(1468,121510196109427),(1469,869297543829495962),(1470,986391134678106271),(1471,138553096110173),(1473,1139547610694869106),(1474,1139544860908855483),(1476,1121502422705283248),(1477,14020088508102268911676),(1478,481939041164967978),(1479,3247018814125625311254),(1481,7969961830324536705174),(1485,103915862507635),(1487,842266599142604915),(1489,1062978718233084019),(1490,4612208498113751007292),(1491,9298280537014675341427),(1492,12987070839973460172832),(1493,136903694032953),(1495,9187577558973267247304),(1496,1121524965713928361),(1497,1585329197147611168),(1498,9335151511563212128460),(1500,1558295503815794717),(1501,9335174029561348718773),(1503,9335043399330544689324),(1504,1139540460647653546),(1505,1116998823077904536),(1506,87421510361227),(1507,136905573728361),(1508,869297544030929050),(1509,76169927396920718954840096),(1510,139104060383445),(1511,104580717454789895864901658),(1513,1121530462131003561),(1514,1121514518809747640),(1515,87421510426762),(1516,224306345467980),(1519,986407080079573106),(1520,1139539913039519898),(1521,124259646742642),(1524,136905573990569),(1525,118211594494102),(1526,95667175546895),(1527,562993938047434781),(1528,869297544366366874),(1529,3800425643785434152982),(1530,34456304550111119189278738),(1531,27506161805062804009533446),(1532,8634067138824709456076),(1533,9335174018562608398450),(1534,96718677547956825762299933),(1535,279807092827397356973113868320),(1541,48383880814624),(1542,986394433816969373),(1543,1558314196654440474),(1544,27918860446),(1545,3394610785512663023642),(1547,1139547610761887858),(1548,120407194837134),(1550,9335169523759611019379),(1551,1585333594590093344),(1552,8634062628076712738963),(1554,1139534964968824946),(1555,139101174431901),(1556,65289410679054060817121415),(1558,1139513521471742109),(1559,132504104632497),(1560,106115422945437),(1561,106114684625033),(1562,106115490013355),(1563,1139513522008613021),(1564,12322780866295170981919),(1566,136350113390681),(1567,118761685926023),(1568,414374600588386321),(1569,8338910223695174844530),(1570,1139531116342476954),(1571,515044718053547159299254501514),(1572,1121520566459342962),(1573,8486475169637500305608),(1574,4612194984014454964272),(1575,94904624852840169098043423),(1576,103366643671194),(1577,13208413754460270772294),(1578,684626314170916880),(1579,1058466323049701515),(1580,111225787599529898595065903),(1581,8855274911783164182555),(1583,7707625170669437038695704552898632),(1584,35738154893343),(1585,28724166703),(1586,409871550918410269),(1587,1103501769634365555),(1588,5756032738067560767504),(1589,1085473624343945232),(1590,136349643120727),(1591,8855401038960740999249),(1592,37782289562225833249341471),(1593,1121530461929537689),(1594,986403780672577675),(1595,963883580156223566),(1597,12322934004626561294410),(1599,869289297358069913),(1600,98416425255046),(1602,990912328974811250),(1603,86441110967250403264249873),(1605,579422437386274564424498511987),(1606,7464223873909382567510261274902572),(1607,465561775549407417097021457150760446427167),(1608,1842040971433844776),(1609,8597218685024632193230),(1612,1695790),(1613,269898132273184108093777444874),(1614,119861331779735),(1615,9003029041347177382002),(1616,9335174018015335997554),(1617,940910600227007776967636115516),(1618,1135022565288525917),(1620,186368428949510),(1623,1139540462862344379),(1627,12952510513),(1628,1139513521673158771),(1629,34156139315207796238442528),(1630,8117553798412569755763),(1631,1585333595462623264),(1632,136902151184556),(1633,34155548960842945191600160),(1634,16107814993),(1635,1139531664957341849),(1636,1139544860908806301),(1637,1139531116678127770),(1638,716152614832693382),(1639,87420973490319),(1640,1666466560019808338),(1641,198463056855046),(1642,118208171483271),(1643,61151627521332319459823603762548301856),(1644,106115557032093),(1647,132504104689837),(1648,76472712537912401219207283),(1649,13577366650333239771215),(1650,8634112156672665083962),(1651,76473745650166570851860680),(1652,120960977551387),(1653,120960976511003),(1654,9335174027361318961352),(1655,6936818032266620067982),(1660,9335174025712856965339),(1661,8634067138824441004115),(1662,207997805689110650529914150922),(1663,986375739367628934),(1664,76473745654661923538010226),(1665,1139516820342153361),(1666,139103053611165),(1667,37480832969660159670714408),(1671,138551351279677),(1672,1139531114798792861),(1674,15089792453708613804042),(1675,9335169526510470668403),(1676,132504104698001),(1679,96718529974004235079254033),(1681,8523364151432687272074),(1682,869298093652418713),(1683,7600923328665922953231),(1684,116008611299462),(1685,995413729243398294),(1687,1139531664957284466),(1688,61147003124512628533347499552801423432),(1689,1630361895557636173),(1690,7505115550092362133623752429551632),(1691,6774919088359793276237139554197518),(1692,9335169526510537777267),(1693,76170222544830295817306144),(1694,842269347921617011),(1695,1058466873409265803),(1696,1058466873409495179),(1697,134702188298408),(1698,1017928976990093426),(1699,76473192009122789901680778),(1700,1139516821147566234),(1702,1918668573440592896006),(1703,1040450275608019079),(1704,104579868404599722252656671),(1706,299615644945346908628552253457),(1707,118207768879242),(1708,8080646800015688802418),(1709,11806208973589042167833),(1711,1139547609687761010),(1712,6936818046560271220851),(1713,1058452027854921882),(1714,8855148809891133005857),(1715,118761684885527),(1716,120960977158219),(1719,968361341193699466),(1720,139100906021032),(1721,5030631862445306618660444455690272),(1723,132504104665233),(1724,1040450275608092807),(1725,106115489734702),(1727,1139544862318362829),(1728,136905573728345),(1729,116010557792371),(1730,1139531664151781490),(1731,12618090908207934595091),(1732,136903762043084),(1733,12618036865563303231567),(1734,85765866643483),(1735,136903761952921),(1736,136902151110809),(1737,9298280541962477576307),(1738,911200040096166714914433204272),(1739,8080637785666051260531),(1740,14020088512500852293692),(1741,1139540462862344349),(1742,28110587807869519404285958),(1743,1139539913106481325),(1744,1139547609687875765),(1746,1855596303758327840),(1747,1139547609688113266),(1748,17531343052985563827470346),(1749,15054128499941211496480),(1750,986362543550120025),(1751,134705007009907),(1752,113648177664781274600841272),(1754,15975159617400802197518),(1755,2089234281818527575651939109789706),(1756,8338914712448710787186),(1757,9335174027361318928498),(1758,34156102417216048789192733),(1759,1974499),(1761,1017933926738862194),(1763,1121520564580032626),(1764,986403230916870298),(1765,1121511768487010418),(1767,113810125045905),(1769,1139547610761625714),(1770,12322906976431257542670),(1771,113809252556943),(1772,921139219441970303187357958226),(1773,1139547609419292786),(1774,1121530463204868153),(1775,1121523865060548665),(1776,7600923335263932358715),(1777,986399382491603098),(1778,7121285479051029528691),(1780,481918149437284378),(1781,1842034374364004401),(1782,6936818041062712983666),(1783,121510599155912),(1786,1139547610493157490),(1787,1121520566325100658),(1788,986406527370879090),(1789,1049459124130234482),(1790,9335169500119573962904),(1792,119859249930267),(1793,1010265460739090184216986771485),(1794,2140056527769685803014),(1795,1666430276136091730),(1800,1630361895557537869),(1801,13355924648406880313355),(1802,981904029939548275),(1803,986406526230118514),(1804,544983389036855328),(1806,255041945144229759231042174993),(1807,7342801794834034060705374474338346),(1808,118208171581585),(1809,12322888959833657188366),(1810,87421443252359),(1811,12322888959833657434129),(1813,1932087675817869326),(1814,869297544567668850),(1815,9003065053099081228402),(1816,869297544567799922),(1818,1139547609687883890),(1821,14352084835742194417670),(1822,396360202078855185),(1823,120407194837127),(1824,986407629500252314),(1825,986406526565638286),(1826,869293696008650897),(1828,4169256928722756689952),(1829,113260301246479),(1830,113810125013137),(1832,9298194926832661831741),(1833,4464621016580431929376),(1834,87421308952662),(1835,76171477238713925323776114),(1836,134155586912370),(1837,16912195613),(1838,120410953375858),(1839,103916398944347),(1842,87421309050969),(1843,460557220555862572927285731360),(1844,119853948723275),(1845,1842004685268148230),(1846,96718677800160054565314592),(1847,12987070844371237863453),(1848,1747432393037717551),(1849,129205167022126),(1851,1819489987075645487),(1852,986403780672577695),(1853,102816485294234),(1854,12175837419852752576522),(1855,986394433817034909),(1856,981904030141407378),(1857,124259378307186),(1859,113259361722383),(1860,79172421034033),(1861,120960977551507),(1862,1139531115805499549),(1863,15052953035147955142681),(1864,130870832168244530724995101),(1865,119311374590104),(1866,100953386305342292135370766),(1868,106114214731921),(1869,106115020071065),(1870,626472923849565622568469332082),(1874,28723126303),(1875,7637668203528969142410),(1877,8043748803866770071667),(1878,69823546729544850863652978),(1879,8486470663288824971398),(1880,981870490338172944),(1881,1017933926738837618),(1882,76473745587107379573063794),(1883,71281717476027459592656562891572617242),(1884,9335174016363585175666),(1885,7674777890850203615367),(1886,309504657153580314506679263258),(1887,70730241089747271422132338),(1888,4243237584543737692202),(1889,995415378779332754),(1890,4612194968620151078941),(1891,1040449725651321031),(1892,70730646877534465519370282),(1893,1695856),(1894,826972057051852366034575286295),(1895,8855148803289835233310),(1896,986404327542382734),(1897,1139531115805270173),(1899,213311497658440),(1900,1049465171377447046),(1901,1035947225669755014),(1903,1139547610694828146),(1905,569518308771681508285745709098),(1906,108203325485551235583762470),(1908,10201079841),(1909,1117012564556595289),(1915,16912195675),(1916,986391685037899935),(1917,120410617364555),(1918,1121530463204679852),(1919,6604650535400697315462),(1920,562998336093921305),(1921,138546049294443),(1924,8486430102296889712670),(1931,136905372475561),(1932,1139516821147631786),(1933,1139544861982597307),(1934,1974318),(1936,85772108693537),(1939,117657944973335),(1940,117658348617751),(1942,1630433370859986986),(1943,13651108582381641228307),(1951,1121523315305357481),(1952,136901546647641),(1955,109412398870107956040917039),(1956,106115489980561),(1959,222659493994568),(1960,297140974715081595626671513649),(1961,224308761436232),(1970,1751932692720738310),(1973,15906685155),(1974,921139219441970303187357696050),(1978,891425031574052344718489354278),(1983,1823983689688825871),(1986,13429788193594314154028),(1987,936862535235256395),(1993,76170370280877286633226272),(1994,1135043460169924701),(1995,102816485367922),(1996,842271545871089778),(1997,1121524412400894064),(1999,936862535503691847),(2005,981897974504890385),(2006,9187577548526832779416),(2009,1139547609419391129),(2012,16106790929),(2013,136905573605465),(2016,1053939631262097546),(2020,25390246441301327309316143),(2021,224306613780509),(2024,299609599688991978583224606749),(2028,1121528813870317752),(2030,1139543212648267964),(2035,4612104892779514535976),(2036,1134957139782516768),(2038,9187564034979037544632),(2042,8154397742011788673160),(2043,105563586428961),(2047,15717659162145441464860687),(2051,1121530463137374361),(2054,1135035763588415581),(2056,34759827421229969580310534),(2057,105563720744993),(2058,981890282352779328),(2059,911198831170329092485899042863),(2061,1080950781652107297),(2064,9335151511563211907253),(2067,869297543963713689),(2068,15680867498409660645424),(2069,63),(2070,927828394321231905),(2071,106115422855313),(2072,76473745668169972097417368),(2075,105563720712225),(2076,86871888822305),(2079,1135043455740772441),(2080,1135043456009175133),(2081,1135020366264770638),(2082,9298239962828331688015),(2083,136902151053457),(2085,86871620321313),(2086,1035911484024758359),(2087,9298240005716868702286),(2089,1080949682677350433),(2092,869297544769151121),(2106,940906974040123966614305194044),(2109,932332544376094859),(2120,932356183070220359),(2122,103366643671197),(2123,927847086958428193),(2124,1139531116342124698),(2125,1035933478015516705),(2128,34457559077345613054541847),(2129,15089729419809256800296),(2137,990912328303599755),(2138,1049465170840576134),(2140,279807396055062016701030105128),(2141,120409141239967),(2142,968370137823649937),(2144,113810125037703),(2146,62871669594184056575180936),(2154,932332544376094855),(2155,968387730009702535),(2157,856730678146176996341057290266),(2160,113259361591311),(2167,981890282486972449),(2173,106694824587215559564427344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40ac338840116fd 0x369c61e40b78156 0x40ac338860d0b76 0x130426180b7193a) (w 0x19c02b80a50156 0x4cc03c414b8036 0x13b408b814b1a52 0x19c64e801b01f2)) (q (w 0x146405b8b2680f3 0x1ad435d8bb50036 0x145c296840918ce 0x2de07c806700f2) (w 0x2dc2618a9b0981 0x14640998057014a 0x6c07c806700f2 0x136403a401b807a))) (q (q (w 0x259447a897100af 0x1d64b5806792d2 0xe2a03ccfb911e9 0x1242052c3b71a4a) (w 0x51c087872f0bee 0x2de0e681c70a76 0x43e2a488471251 0x36d20a3c65b14ad)) (q (w 0x37a20a5c51f1d0e 0x14020c1c39102ca 0x6cc28d80e91952 0x12c047841517e6) (w 0x3d420c6c45f0b4e 0x55c2e2877b0a4e 0x16ec6d341ab974a 0x153c76d41af8ac2)))) (q (q (q (w 0x76c0d6806c836b 0x15243dc87d5017a 0x1a2434388310f62 0xb5c21f85210daa) (w 0x3843d6800c80db 0x4540ed80bf002a 0x287c3dd81410572 0x90403688b30fee)) (q (w 0x3605382d70972 0x11c3fa87b90179 0xb5c12d880b13ae 0x541f2800c802b) (w 0x176c673400d80f6 0x369c6bf8d88802b 0x158413740478e32 0x2240ba81da80db))) (q (q (w 0x2f608c8a38814f 0x11a05fc1711a29 0xba411a40478062 0x18b44ad86ee8283) (w 0xb2416787a0835b 0x140c08485b4838b 0x71e04e81ea8213 0x72e0cd81c98266)) (q (w 0x6862db8e8b0341 0x85a0e8c8ad0635 0x75635c8a1d12a6 0x78674e8bb11be9) (w 0x25aa0f1ce831d69 0x24320faca791c92 0xb3c68341f78ad6 0x2ce20fec28905aa))))) (q (q (q (q (w 0x80653c83011032 0x80e28f80931419 0x25bc4b384cb1069 0x1e42102c96105aa) (w 0x25aa045c0910116 0x10d439d4091840a 0x216a102c6430c5a 0x81e3418765178e)) (q (w 0x3152104d04d1349 0x40ac69d8bcb099a 0x8d62b4823e8417 0x70a11dd02b0a3d) (w 0x1674429423f8ad6 0x40ac2a488471882 0x26343f685c48487 0x3ffc5024245a056))) (q (q (w 0x1f54184827d046e 0x1c3c3eb82451516 0x25f44a585490b4e 0x26346b287ed126a) (w 0x8dc4304245a056 0x208c3d48a7307de 0x26a41a94261a056 0x91662d8244850b)) (q (w 0x762148c6191381 0xa664d48a2b20a6 0xae214ec1290ab1 0x40ac15b429fa056) (w 0xabe81582b28547 0xfca159d02b0575 0x40ac45042b7a056 0x16e815805a8573)))) (q (q (q (w 0x76a08ad02b0229 0x40ac1f741dba056 0xb36815835a8577 0x11f2174d02b08bd) (w 0x40ac25b42f3a056 0xbee8158aa085ef 0x20ba17ed02b17f9 0x40ac1804321a056)) (q (w 0xcc681584fe8603 0x151a19ad02b0a71 0x40ac2a44339a056 0xcfe815854a8677) (w 0x169a1a1d02b0c05 0x40ac6434353a056 0xd5e81588e886ab 0x39b21add02b0c15))) (q (q (w 0x40ac3064367a056 0xe96815861086eb 0x194a1d6d02b0c25 0x40ac33843afa056) (w 0xf1681586808777 0x1bca02ad02b00a9 0x40ac3a743c9a056 0xf4e8158756879f)) (q (w 0x1dea1f1d02b0ec5 0x40ac3d943e5a056 0xfbe81587c487db 0xca21f9d02b0f8d) (w 0x40ac3e74329a056 0x107e81585928803 0x226a212d02b0efd 0x40ac3c0442da056)))))) (q (q (q (q (q (w 0x10ee815878c8873 0x20d221fd02b11c5 0x40ac3c44441a056 0x11168158f928887) (w 0xfaa227d02b1639 0x40ac53e43eba056 0x886815822088b7 0x284222fd02b12a9)) (q (w 0x40ac579446ba056 0x11be8158ab688db 0x15b223ad02b0de1 0x40ac68f4479a056) (w 0xb7681582dc88fb 0x103a241d02b17e5 0x40ac48d440fa056 0x125e8158ba48923))) (q (q (w 0x2fba24ed02b1719 0x40ac42644aba056 0x1268158048895f 0x31c225bd02b0e59) (w 0x40ac5e544b9a056 0x12f68158b168977 0x1f7a114d02b0451 0x40ac48f44cfa056)) (q (w 0x135e815864e89a7 0x2562143d02b050d 0x40ac2e244e7a056 0x13d68158d5489d7) (w 0x28c227dd02b17fd 0x40ac0f744fda056 0xfc681583f083df 0xf521a6d02b0699)))) (q (q (q (w 0x40ac72443d5a056 0x14068158e8e89ff 0x38f2282d02b15d9 0x40ac75e4509a056) (w 0x14668158e1c8a27 0x3b12154d02b0551 0x40ac632451da056 0x14968158c4c8a3f)) (q (w 0xb62185d02b0615 0x40ac52142d9a056 0xcae815832a8a57 0x227a296d02b1c31) (w 0x40ac365452fa056 0x14d681586668a67 0x43a0a5d02b0295 0x40ac0bc410fa056))) (q (q (w 0x33681580cc82f3 0x6ca29bd02b1e01 0x40ac06441b3a056 0x55e81581568193) (w 0x3b8a29cd02b1d81 0x40ac59d453ba056 0x152681585c68a8f 0x138a0ddd02b0375)) (q (w 0x40ac07a44e3a056 0x636815818c81eb 0x29a0d5d02b0355 0x40ac7f440a7a056) (w 0x80e81582028a97 0x54a048d02b0121 0x127c7fa4153a056 0x35619e80d48a9f))))) (q (q (q (q (w 0x1a6219ec3c7141d 0x7cc30743c78772 0x15463638a3683e7 0x295202ac52500a9) (w 0xdc41514553861a 0x208c3fb81db0572 0x1556631823b0faa 0x155a2b6c1670fad)) (q (w 0x2abc20e85ad0896 0x3a241f2444b96f2 0x25c4733896a8b0b 0x5822c6c95f12d2) (w 0x16ec06c458f9562 0xcec53a80d88b23 0x11dc35a85b70b76 0x3b6c4ea84c08b27))) (q (q (w 0x164e01e85928b2b 0x163e19d885d0b1d 0x1ac13a828f01ad 0x2abc6e48b41094e) (w 0x164c23b87e30bba 0x270a035c6bb0d86 0x9d64b881570792 0x9d44e583c91391)) (q (w 0xa3e56b86ee84eb 0x9d41c88389060a 0x224c19a88b70b76 0x1afc55784c1036a) (w 0x13b403585b71b92 0x1ad423b80031626 0x10746cb406b8d76 0x1c03584070352)))) (q (q (q (w 0x2d02035c59308ee 0x112420284dd148e 0x1afc5838003085e 0x1ac2dc85070352) (w 0x163a0dac4770b26 0x16e4206896309da 0x3b640da8aef160e 0x1afc28385950352)) (q (w 0x1ac58385b90b6e 0x1ae23b80030b26 0x25ac4b484d90019 0x254435a893d11ea) (w 0x1ac055809b0d86 0x253a006c6bb007a 0x76a035c9230956 0x59419d87d517da))) (q (q (w 0x34a04dc6c3001a 0x13740d4842f0892 0xc0a68d450a0e 0x16402f8477000e) (w 0x67c35d86230136 0x1a1c2324059801a 0x1e7c586849d107a 0x25a44b58b2912ba)) (q (w 0xce444b811f15ae 0xe4422587708137 0x2c341bc89710d06 0x25a4594882b12ba) (w 0x17c0c7816515ae 0xce444b823b0f52 0x254435d800d033e 0x3c04d89630d86))))))) (q (q (q (q (q (q (w 0xcec1a987d503b6 0x1142cb84ad00b2 0x1ad4361895102ca 0xf4006819f0d76) (w 0x360068199127a 0x25744b883a10fad 0x1164a88b29124a 0x1762006c6bf0019)) (q (w 0x27e42f485670ac6 0x21cc19f8a7b0776 0x12cc12640598602 0x26e72e85b480bf) (w 0x27cc055c8470675 0x19a414181a281a7 0xa8a0ccc45d0d5e 0xcfa0d4c2d3010a))) (q (q (w 0x282a0dac23d1112 0x1b4a11ec433091a 0xc041f988a70c56 0xe9c1a7879884eb) (w 0x20641b383e508da 0x1c0c03742838602 0xde62308e1280df 0x1c440828307065d)) (q (w 0x100c3ed83930692 0x41610f87e70f2a 0x14e4335862b0e29 0xfa43d081fd117e) (w 0xcfc5b483990726 0x2c343af8696843f 0x1cf4198862b0a42 0x227456183490e22)))) (q (q (q (w 0x37a4073879115be 0x2da418088d1006e 0x7ec4a54307867e 0x376c4fb432f931a) (w 0x7ec4c9442f95de 0xc2c29c41fb929e 0x112e2cf8e068617 0x11de1d4851307c9)) (q (w 0x12ce20a8e2b0675 0x2ecc193843d0c91 0x206443982b9056e 0x318475b83e4856f) (w 0x144e75282f30776 0xd4a2c7c5bb0885 0x140405e82e9017e 0x2fe19d87d5014e))) (q (q (w 0x13141c284890775 0xada2c9c33b108e 0x165636b86d50516 0xc3c1a383230575) (w 0x4c21a81588b37 0x5c42ce89d1070a 0x2a0c6fe4159814e 0x161c7d9459d984e)) (q (w 0x241c0fc894e8b4f 0x16a62388de283f3 0x157e2ae8e150abd 0x102a2d7c53312e1) (w 0x3f428b45b197d6 0x16fe2c38da681fb 0x18722e2c01b0aad 0x1a7460b45c78252))))) (q (q (q (q (w 0x175e206855c8bab 0x15ec21f83e10ac2 0xcec423803d1306 0x1776100895e8bb3) (w 0x178616a8a0d0475 0x17961a98d6707d5 0x15622fbcaf712a1 0x39aa2fcc50b0262)) (q (w 0x5c41a945ff811e 0x4400983ac8c07 0x144029849c8023 0x8dc11882ae80a3) (w 0x47c2a185a08463 0x9961328950855f 0x2bba2d0c4150411 0x259a304cda719f2))) (q (q (w 0xd5e4b0896506ae 0x29ca2c7c58f05e5 0x1d64275460b872a 0x18361a882f30662) (w 0xcec174885d00bd 0x8f41ba405f86ea 0xba4025801305e6 0xcec42e82a106a6)) (q (w 0x12e2838df68027 0xcec42e80130499 0x8f642785a48027 0x29ec2f485cb098e) (w 0xcfc1798375154e 0x3c2425b424d866a 0x1c9481840138026 0xf2c3c383fa8543)))) (q (q (q (w 0x76c02984b28797 0x131c6c590110112 0x287c5538a7b0bd2 0xcfc17983750242) (w 0x1054241823b066a 0x23d48708e228907 0x159c2f744b792ce 0x105427484cb0ac6)) (q (w 0x1224647450798f6 0x169663d84e90996 0x26ea2f7c48312c1 0x1802307c999087e) (w 0x17a46c3846119fa 0x105463d84cb0b4a 0x16964b0846189d2 0x183a2f4c4d506e9))) (q (q (w 0x103c4b2460f8bde 0x2ac407a440f92d2 0x25740f989248c23 0x15a420f41f392ca) (w 0x259c20f896e8c27 0x2ac430fc96b0c37 0x18ae1cc81aa8c43 0x24944b485ed12d5)) (q (w 0x1aa2f6c96112ba 0x178c6c2463583fe 0x267c22f89048c73 0xcec29687d5129a) (w 0x267c04183e08c87 0x14b44238543129a 0x20e19d864306ea 0x162c6c7869d1b75)))))) (q (q (q (q (q (w 0x117c50f823a87c3 0x150e126896088bf 0x211c321c2af17b1 0x98616482608c8f) (w 0x7761dd84b103b9 0xec4b48d510ab1 0x76c77b81dc8963 0x1e42324c33b0faa)) (q (w 0x25a4561845d0552 0x307c19d87d5014e 0x27940ee896f0b7a 0x1f540ed808f14ea) (w 0x3e409e42a98676 0x4f60b1815d006a 0x5761888f7f1001 0xf6a0b1c32301c6))) (q (q (w 0xb32325c23b04c2 0x1b5a327c2e109b2 0x88215bc4cb056e 0x428c43d422184b2) (w 0x16f426a811f1062 0x150429688e70802 0x5dc1a4834f12d2 0x13142e782408ca7)) (q (w 0x19a64c58daa8ccf 0x19c633383470f42 0x14ba339c3db12e1 0xdd450f88470ac2) (w 0xada297c23b0676 0x199c5ec42b7914e 0xd4c04788731cd6 0x19fe174805f0602)))) (q (q (q (w 0xade40c860b056d 0xb8a297c4cd0a5d 0x394c05842e3869e 0x25bc4b0896b0996) (w 0x36aa305c03d0d66 0x199c60f88310ade 0x1afc305895e8d03 0x115c3738a548c17)) (q (w 0x9646228b5b02ca 0x594024469589da 0x17fc1a9469986a6 0x24c2f045ff85d2) (w 0x14ac6f08de88d37 0x14ee29d8ec88d4b 0x25944b08e010551 0xaa6358833b10d6))) (q (q (w 0xc1a2b6c3970ad9 0x151c60f821f043a 0x24dc16482cf04b2 0x5cc2c985551266) (w 0x14ac0498b0102ce 0x230c439860b03a6 0x87e11d87f70602 0x74c4cd84730d49)) (q (w 0xb1c1f2421f843e 0x9f41aa82e2860f 0x59c54e839b0ada 0x2064492821f0fba) (w 0x1ea419d87d50602 0x87e4b789610476 0x14e41a7837310f5 0x1dac1c8868318c2))))) (q (q (q (q (w 0xc3418487030ede 0x2fe427686ef0dd2 0x25a456b821f0bc6 0x22dc4ae896712de) (w 0xaa468b86b1066a 0x87e35a86c70c16 0x25aa154c30d0249 0x259c4b080f519ae)) (q (w 0x87c3aa896f05c7 0x182c18088a710e6 0xe6e04481da86ab 0x229c2b785751a61) (w 0x307c2b78d3088e7 0x15b6265843f09d2 0x25bc332875505c5 0x17ec4538873043e))) (q (q (w 0xb8e35d860b12ba 0x412352c21f12d5 0xde43168d330832 0x18f430c82db05be) (w 0x13a44b38ee508f2 0xd5435284cb087e 0x25844b78c1f12ba 0x232418088730122)) (q (w 0x74c6088897066a 0xaa2082c60b043e 0x313c043865306a2 0x44361895109fe) (w 0x259c4b280cd11ce 0x8ec3d481d312d2 0x4144ae896f12d6 0x4610f860b05c6)))) (q (q (q (w 0x326a110c2211371 0x86c24e8393010e 0x2ca410085e10f5e 0x2b5c77286c312a2) (w 0xc0425688a712d2 0x182c19a88c912ce 0x4144ae896f12d6 0x442cb821f05c6)) (q (w 0x21ac0bb86488023 0xd3c34941058676 0x444b8421f8eba 0x15d439c873c8553) (w 0x229c46188d10ade 0x18f43828301078a 0x25fc4be898112f2 0xf142ba873885b7))) (q (q (w 0x229c46885cb12d6 0xc041ef84eb12ce 0x25c44b787050732 0x1ac4008860b05b6) (w 0x1a2c16c84da85c7 0x1a0414184750776 0x200c3fe88051e9e 0x3ac18787ff1002)) (q (w 0x22dc1b382050dd6 0x208c53a88c31192 0xebc18083350d8e 0xb6c11d87050676) (w 0x25ec4c0897919ca 0xb2434b42d992fe 0x24c7b28555113a 0x1a3433542db8a56)))))))) (q (q (q (q (q (q (q (w 0xd2410f430f84ae 0xf7c27588d10b9e 0x87e1cc830107b6 0x2b5c4b382051525) (w 0x172c1a4834f1622 0x230c46888c90b9e 0xcd41ef84eb043e 0x25bc38283990602)) (q (w 0xb8c16c86c70552 0x3d4a10fc60b0022 0x2e2c1958685026e 0x229c4de89c31392) (w 0x270209bc30111a2 0x186410242a98cc2 0xaa429989bb1526 0x1d742e785cb0512))) (q (q (w 0x4dc382836707be 0xe641ed8783046e 0x230c46888c912e2 0x87c18083351032) (w 0xb8c008860b05b2 0x19ac7c2849c8023 0x228c45f8f6d06da 0x22dc1c983950f42)) (q (w 0xa243354137866a 0x30c24e421f84ae 0xdbc1b6835303b6 0x83c45f8f6d061a) (w 0x1f541c983950f42 0x30e19a88b70676 0x1d1c36b828b091d 0x18f41a4834f07d2)))) (q (q (q (w 0x384434386d08513 0x46008895e8517 0x132c0acc15909d1 0x104c16e84da8553) (w 0x1e646c58161072a 0x16d47b284ed1096 0x12340908349069e 0x32fc024858f0b76)) (q (w 0xac4b185690a5a 0x21cc40c816512ce 0x1b1c19d885d0602 0x258a16cc0110c16) (w 0x25c208ec4ed023a 0x38044ae896f05b2 0x15846ac892a85b3 0x16ec49a82f309d2))) (q (q (w 0x397404d9099188a 0x187a16ec30110e6 0x59c16e89630ad2 0x38040b2895d12de) (w 0xb7616c860b0022 0x2437e805d016d 0x26c70b8b070252 0x6fc81f8dad1cba)) (q (w 0x272c4df841f0ac2 0x12cc0eb818c80bb 0xb7402e8938816f 0x25740b3896f05b2) (w 0x594008860b1c02 0x4a61a282ba80bb 0xcec43585c303b9 0x25a44c78960837f))))) (q (q (q (q (w 0x351427682d992ca 0x1874358862305bb 0xd4c19d811710d6 0x100460f84ee85c7) (w 0x258420a80891562 0xb8c4b1896512ce 0x3c42e830110e6 0xd4c19d87d503b6)) (q (w 0xb8e35a860b0022 0x21cc4b5856d12cd 0xcae4b08301114e 0x45c435861d05b9) (w 0x199431183530676 0x44305832b0c22 0xb7602e896f05c6 0xe542d1834f1489))) (q (q (w 0x80459484ff0726 0x1aec4b586c312a2 0x25744b782e30022 0xb7602e835305ba) (w 0x1e8c0448c1f1b39 0x123435a8cbf12c2 0x47c558852d197e 0x2174439802b12c6)) (q (w 0xcec3ea81db001e 0x1741a9830112de 0x176305801105ba 0x258c4b3861312d5) (w 0xb744b7805d0056 0x17ca02ec60b0022 0x2ecc27485610b76 0x38c026812485bb)))) (q (q (q (w 0x1e0c38787d706a2 0x76c007895d0732 0x20643ea8e0106a6 0x17429f83010676) (w 0x47c5fa42e392de 0x38041a9870f0fae 0xe643398783069e 0xc0440c836712ba)) (q (w 0x444b782e312c6 0x1792171c05d0eaa 0xcae2e083210ac2 0x5fc2dd83a907e1) (w 0x38409085b70f22 0x2dc0c6845700a6 0xc0446888190b2e 0x39dc14140b782ca))) (q (q (w 0xd9c0438f7f0f22 0x1042141c3011032 0xd460908601090e 0x13b47a9843302c1) (w 0x16ec0eb85b50686 0x2ac465f852d0092 0x21cc0b2817312de 0xc0419d885d0faa)) (q (w 0xb8c4ae802b12c6 0x2fd2171c01100ba 0x1f5c1a9834901c6 0x8dc171896f0e1e) (w 0x25741cc83db09d6 0x2e4a008c01100ba 0x444af405d93e2 0x10fc23983d28023)))))) (q (q (q (q (q (w 0x15a46c542378602 0x426404d84ed12c6 0xf400842e38bc6 0xd5622e84b28023) (w 0x25721b7c46f1365 0x2584049896508a2 0x1b044a882d50d72 0xf4e359807712d6)) (q (w 0x30e21efc0310b7d 0x181c13743f18832 0x10ce0b98db684df 0x125c3c1863b1bbd) (w 0x4521d2c399074a 0x2b8c43f8a1f12e6 0x36246d3411590e6 0x78c6d344518baa))) (q (q (w 0x5dc195897083c7 0x3742188bf688df 0x103428b851113a2 0x15843fd855d0ab2) (w 0x16f44b584cb087e 0xcec435884703ba 0x4423781770d62 0x239c27e800f022e)) (q (w 0x48c4b040dd92c2 0x2a043078563023e 0x5dc06e800f12c6 0x25744b288e709fa) (w 0xf4c19d886b0d62 0x17041d5845881bb 0x25844b589710732 0x369a091c03108a2)))) (q (q (q (w 0x16ec4b880f50ac2 0x48c4b184b90a82 0x374358896512ba 0x21ac25840dd8022) (w 0x258447381170676 0x21ac0bb8bcf12c6 0x3744ae89650676 0x2a1c2b081548247)) (q (w 0x1704607881110da 0x25a44b0897108ba 0xc40e0895d02ee 0x78c4b841558c46) (w 0x258c25c85410b76 0x2594311895d02aa 0xf4c00880dd0246 0x48e2dd85b281bb))) (q (q (w 0x18220aac583044d 0x160c75641e39942 0x16a2113c405080e 0x1964578418f831e) (w 0x312a1d5caaf0b06 0x364a1e9c5030afe 0x2f6424144598b06 0x76c0908e6b08df)) (q (w 0xcec3ea859305d2 0x69c262805888e7 0x361c0e9824508de 0x91619d885d082a) (w 0x9142658e0300b1 0x16620a830110e6 0x1e7c02c866708dd 0x361c239808f0112))))) (q (q (q (q (w 0x21741808873082a 0x28cc06040598676 0x13a416e85610b76 0x2baa122ce5d087e) (w 0xb7672e87191942 0x397438c8ca10e91 0x1d444ef8c9288e7 0x103401d855c88eb)) (q (w 0xeac2db84571872 0x45c08488f509c2 0x14ac30282c702ca 0xcec423852f0406) (w 0x42635b895112ee 0x164c586812105b5 0x392c4b48ad70c0a 0x25dc35b89510d62))) (q (q (w 0x1d54084896312ba 0x1acc60888970d8e 0x42600881d301ba 0x1cc85a802501ad) (w 0xec4928ba70aba 0x59c08b88f509c2 0x80c2958605058e 0x257429786b712a2)) (q (w 0x258422c83d30816 0x39ac1cd879e804b 0x19fc5ec8d870242 0x25c42f784150cce) (w 0x1f54180887312ce 0x25744b0833b10ba 0x1acc084802512c6 0xf92012c0dd0022)))) (q (q (q (w 0x42618088a70b2a 0xb540498701056d 0x1ae44b486c112a2 0x44398896112d6) (w 0xade012895d0c52 0x312c5d784ed19a1 0x15f405e85fe85b7 0xde416d84311062)) (q (w 0x1af44b48ad71a66 0x1a6c27489510a42 0x257401d80f512d6 0xc04439873112c2) (w 0x9429f8335116e 0x74c15b8c11112e 0x1644b040bd8022 0x2f44b1895d12ce))) (q (q (w 0x9406e8597056e 0x19fc3338642804b 0x25744b880f5198a 0x211c180887312c2) (w 0xac06e40598676 0xd1454e40bd804a 0x178c2ef822b124a 0xe440948206856f)) (q (w 0x2c2415b8e35182e 0x2ecc43f88791046 0x25ac02c86090ac2 0x1acc4b1896112ba) (w 0x4401280dd017a 0x2b742878a8c817b 0xac4ae82b70df2 0x158413782ae8253))))))) (q (q (q (q (q (q (w 0x25c4333824d17b2 0x258c4ae85970252 0x234443988190056 0x188c19d88470602) (w 0x258c20a818d005e 0x165c4b389610056 0x4a657b890c805f 0x14ac1e68d7b21c1)) (q (w 0x25940f9810509fa 0x4164ae8e0112c2 0x108461c8aaf1ad1 0x140c763418d881a) (w 0x1a62103c5590aba 0x1dc4f1426f8ad2 0x157420686c112a2 0xcec423803b12c2))) (q (q (w 0x14c409e42af822e 0x1ac46458bf9152e 0x25c447a8d390e52 0x1b1c02184cd0b76) (w 0x2ac4794852d197e 0x74c15789630c22 0x230c01d81050c52 0x25841808873183e)) (q (w 0x340c4b8404392de 0x25448708681124a 0x181417485ff09ca 0xcec43987d50086) (w 0x25744b0896f0602 0x16ec67481da8087 0x4544248241143e 0x1b044a88e4b13c6)))) (q (q (q (w 0x1034285800908e2 0x353c103855d0ab2 0x4f603b896103a6 0xeec1ba88471d99) (w 0x45c09e89630676 0x1dc01d8961020a 0x106c0058134855f 0x15f42858833027e)) (q (w 0x10d424485570806 0x14844f18385081a 0x1f4c12081c314f6 0x254472588eb022a) (w 0x74c29f813d0d82 0xec4b081050c52 0xabc02180770e62 0x23d409489508017))) (q (q (w 0x17c22f86050ad6 0x10c157800b12c6 0x164c323400b92c2 0x392c19d83750c0a) (w 0x258c03b86c112a2 0x4144b0800b0056 0x31ca005c6bf03a6 0x33c10b40438e36)) (q (w 0xff417582ef05ce 0x13cc0dc8a1a80bf 0x2a03bc03501a2 0x1d6c4b8400b807a) (w 0x2b5c4b4896b1652 0x3462f18d9a819f 0x137486284490981 0x176c55785df00f6))))) (q (q (q (q (w 0x34449281a1140a 0x275c341845711ea 0x2b5c4b585390cde 0xcec3ea825912ce) (w 0xce444b823b0fee 0x340e9800b019e 0x344492410592d2 0x392c29c8a050d06)) (q (w 0x41412c81d312ce 0x25a4067833b0faa 0x1e7440a41058016 0x21c07183090762) (w 0x313c6f48aa5011a 0x33429c81a711ce 0x259c0f989651c02 0x1ea412c81d307ce))) (q (q (w 0x414005803d0476 0x2c0678755007a 0x375c75d410592d2 0x378c28784df0012) (w 0x3ca2094c00d0b72 0x62c1a980a100ee 0x1de0e9812902ca 0xb1c03b8d8d0089)) (q (w 0x3d1c336827508ae 0x258c02c89710d0a 0xce444b8105029a 0x25ac4eb88f512ce) (w 0x1fdc4a8896904b2 0x11600586230476 0x1be456e850f0631 0x1b7c03bc61312de)))) (q (q (q (w 0x259c4b580450eaa 0x2544082814d12c6 0x16da022c00b0c46 0x2862f180d11e5a) (w 0x258a022c03d0089 0x25944b884b90656 0x58c6f440d19c02 0x74c06688e714aa)) (q (w 0x4144b48e0112ca 0x11601e804512a2 0x1bbc5c584ed0245 0x218c1b9837108ae) (w 0x5944b38ad702f2 0x258c3618058820b 0x25a40828059829a 0xc04468896b008a))) (q (q (w 0xce444b8335116e 0x4164b8800b0c46 0x18f44868d9112dd 0x338c3338a0705de) (w 0x1b0c4b080f521c2 0x1144b4817904ba 0x229c439896b12ce 0x164007800b0602)) (q (w 0x25c4082835303b6 0x188c19d87d5008a 0x2ac447d40598016 0x23d425e8eb315ba) (w 0x13b41b98703063a 0x4264050876f1e92 0x59c49285e3079a 0x225c180887302ca)))))) (q (q (q (q (q (w 0x2f6417941058672 0x13c3b8879f0b76 0xfb4341848b0722 0x1c5a091c5390fae) (w 0x13c42a2832d18a6 0x4a61bb86ef0dd6 0x11bc5ec870d012d 0x19040da828b045e)) (q (w 0x22e409483090f32 0x97412b87910f3e 0xc04453811f0246 0x1ea419a88b71192) (w 0x1d5419c88970476 0xcec3ea81db001e 0x281c179409786a6 0x13c3b881250b76))) (q (q (w 0x1a0c24580e30722 0x14e42d187d70cde 0x76c0078339112e 0x48e1a9833b0faa) (w 0x39419686411669 0xddc37786eb035a 0x1ea419a88b71192 0x18b2094c1170476)) (q (w 0xdb443d86410bae 0x95c09480e30612 0x25c4b1812304ba 0x259c1528ad70076) (w 0x45c19a88c90016 0xcec3ea81db001e 0x1dc4b1409786a6 0x41404b814d0dbe)))) (q (q (q (w 0x25a431180590eaa 0x25ac0058967008a 0x62203bc0d100b3 0x1f4503890d1d36) (w 0xf347a488f511f6 0x1004439800f00ee 0xc040f980cd11ce 0x25944b5804503a6)) (q (w 0x85a022c0591c02 0xd841af8359155a 0x11202cc1d300be 0x17e35e8045807a) (w 0x25847258e9509d1 0x74c0b28e010d76 0x15d42f4407792a2 0x25e295823280fb))) (q (q (w 0xcec439884700ee 0x17c4b589510bf6 0x1adc022c03d008a 0xc241ce803680bf) (w 0x33635a8e4a80ef 0x3464a881d30a8e 0x36ac2378a070249 0x28423289710c0a)) (q (w 0x38047358925107a 0x59c0bb817302de 0x122c2fd887302ca 0x225c12c89670a72) (w 0x25da082c00b0672 0x34410e81050a56 0x2b5c11d849d0fee 0x2c4b3895104b2))))) (q (q (q (q (w 0x289c5ec837481a3 0xc943af85cb0b9e 0x10cc7b2839d006e 0x151c1a182cb0242) (w 0x23d45f68af505d2 0x23440b9896712a2 0x1fdc19d87d50602 0xc4401b41058476)) (q (w 0x2004172820d073e 0x3d943ce821b0ff2 0x75c0908af50a8e 0x5bc0b9896707ce) (w 0x8ec3fb802b12c6 0xce444b80a112e2 0x5940b389250016 0x25da01bce0104b2))) (q (q (w 0x41405d803711d6 0x1f5444b80a112e2 0xac4b1833b0672 0x5940b38e01124a) (w 0x254412c800b0d8e 0x5740ed400b81a2 0xd4c3ea80e30646 0x2c19d8a551bd2)) (q (w 0x25a402f895101a2 0xf402286b1008a 0x76c02986a08017 0x2c4ae40378112) (w 0x27c42e2805c8017 0x23d2022c40b083a 0x16ec1dd405393ae 0x1be407f814280bb)))) (q (q (q (w 0x60c1fd405f95ba 0xfcc03d82c703ce 0x96411d87f70a8e 0x2a0c54b8bc28113) (w 0x1642050cc27079a 0x2ee0ca8e8b1b9e 0x13044b184c3047d 0x2bc0148133121a)) (q (w 0x2ec00490c11692 0xa6006800b127a 0x2b5c015805f0c41 0x29d40148457093a) (w 0x2ca44b486230676 0x1d5435d86c312a2 0x115c01440bb8d7e 0xce453a88970cda))) (q (q (w 0x1b0c4a88b290676 0x25ac05d89710d0a 0xa635a86bb12d2 0xc24271859f06f5) (w 0x154a05dc23b0f52 0x2ec1078adf02f6 0x14e4337868908c6 0x86c19c889715ae)) (q (w 0x23d205dc967043a 0x25bc61e8b4b1c9a 0x24f43aa805f0c36 0x3464b3896b0016) (w 0x1d6c0ab8cb704e9 0x3444b885c10d0a 0x254459480890176 0x1aec4b486230d86))))))))) (q (q (q (q (q (q (q (q (w 0x25744b38301114e 0x25ac4b2800b127a 0xb5c02b40d18d7e 0xa435a80d0820b) (w 0x34fc4fa805c8053 0x38941eb405d96b2 0x34671f85f505fe 0x48e0ff8b4f0775)) (q (w 0xeba094c50b0539 0xeec39985bb19f6 0xd742ce413586ea 0x77c264413d984e) (w 0x17c7b58dd314fe 0x18cc1e58efc827f 0x17e02f8719027e 0x28636d85e30141))) (q (q (w 0x79409c887d18fd 0x17d209fcafb030e 0xa4068813f19fe 0x6bc1dd40d192c6) (w 0x33040ea413f887e 0x189411b88af12de 0x25ac33286b912ce 0xeec2dd8a950eaa)) (q (w 0x258c283842a829b 0xcec4238a75029a 0x25ac332896101ea 0x5362cb8029198a) (w 0x249461383cd177d 0x16ec4b28a950f4e 0x33144ae83bb029a 0x39940f2414d8052)))) (q (q (q (w 0x249471f81870012 0x258407a851d00ba 0x3244b2405d92d6 0x53402ec97100ba) (w 0xa4662800b127a 0x4fc11b896e829b 0x1744b3896b0eaa 0x2584662814d0d72)) (q (w 0x1994005893d0052 0x536190824c80bb 0x83a02ec6b100b9 0x20a4184822f043e) (w 0x1f477281ad0a0a 0x25bc3088c3d0c7a 0x22dc464896b0076 0x34cc07a8521066a))) (q (q (w 0x33141dd8339112e 0x55c19e80b482af 0xec4b4896715ae 0x33141dd85bb152a) (w 0x30f46bc8ae6816b 0x85a0abc0f50c22 0x2d40ab833d1e7e 0x16ec01d8565152a)) (q (w 0x395205accc50776 0x7a40b28a911502 0xb04492807b03ce 0x2d44b28dbd08ba) (w 0x257419d884710d6 0x25a4005893d12c2 0x38ea05accc512d6 0x18b456181ad0032))))) (q (q (q (q (w 0x34cc5588c3d0c5e 0xeec1ba81350a42 0xcd445b88c90076 0x25bc19d8a75183e) (w 0x225c56b837912ce 0x311a09ac9610672 0xbfc5ac8ccf079a 0x130c26688f51a32)) (q (w 0x30f4103415795fa 0x55c1ba81351562 0x25a44b085651a2e 0x142209ac6db0076) (w 0x346448688f50af2 0x249461383cd152e 0x4d44b2845d1772 0x2bf44b7833b10d6))) (q (q (w 0x25844ae80b50db6 0x1744b4800b127a 0xd7c61e40b58052 0xfec0c38cd903ca) (w 0x324163896507fa 0x25ac4b0852501ea 0x2c49e85ed198a 0x25c4014805d12d2)) (q (w 0x3cbc52a4135816a 0x22403b8adf061a 0x2b5c4a8830f06f2 0x22dc35986b712ce) (w 0x4d419c8897066a 0x25844ae80b512e2 0x1744b4800b127a 0x4f410b40778052)))) (q (q (q (w 0x259454a8dbd124a 0x14b44b1802b0062 0x257436f805f12de 0x33144b5896912c2) (w 0x333c52588f480bf 0x159460c8e3f14da 0x43ec274408992c2 0x17b404489650b82)) (q (w 0x25ac662805f12e2 0x2c49e896112ba 0x174411e405f92d2 0x249420a8cbf0b9a) (w 0xac05089631562 0x21744b38afd0b2e 0x1acc19d8a75183e 0x258402f86db12de))) (q (q (w 0x3464089859c8113 0x249461383cd152e 0x2244b2845d1772 0x2bf419d886b14ea) (w 0x25a44b0895d0db6 0x3644486408980be 0x53438e856b185e 0x259c31184150df6)) (q (w 0x258c359814301a2 0x24f44b0802b0aca 0x2244b8805f0016 0x17419d8a7500ee) (w 0x411c61e40a18052 0x59447a8c6b03ca 0x172460784cd124a 0x259422e83210192)))))) (q (q (q (q (q (w 0x21ac3d488d10142 0x257419d823b0602 0x25a4005893d12c2 0x1dc044897100be) (w 0xdd2005c02900ba 0x40fa014c20911fe 0x1d7a02ec3750956 0x174c1d084391e82)) (q (w 0x1be202fc30111a2 0x273a03bcadd16be 0x82c63b40898c6e 0x3bec24e40a18976) (w 0xcd445b86ef09da 0x34626683ba816b 0x15ca089c2ef12a1 0x1ec0f3413589da))) (q (q (w 0xa94059413d82ca 0x50e15282768167 0x25420abc26d12a1 0x28c4a840a98152) (w 0x57616189508147 0x1b1205cc2a50171 0xaf44a84163854a 0x5be15288d482cf)) (q (w 0x351a0b9cd3d12a1 0x11fc4a84177854a 0x60e111895082f7 0x25420c4cb5512a1) (w 0xa94717418b9086 0x68656d8950832b 0x24720d3c2a51661 0xa9455141ad854a)))) (q (q (q (w 0x6e620b8950835f 0x2b4a0e1ca6b12a1 0xa9401141d3854a 0x7561528c208047) (w 0x3f020ebd0bd12a1 0x297c4a841f3854a 0x81e15284e683ff 0x2542104c2a50525)) (q (w 0xa941e3420b8fc2 0x87e1528314841b 0x2542111ca5d12a1 0x37b44a8422f858a) (w 0x8f65968950846f 0x25420a2c14512a1 0x5044a8413b8276 0x93622689508283))) (q (q (w 0x25420aac2a502a9 0x156c4a8405980b2 0x3c840bd800884af 0x2e01e800a82f7) (w 0x232c53a803d1765 0xf9212cc63d0e82 0x1604022425d8722 0x9d641b8ff684db)) (q (w 0x9de1e888831d71 0xa2e22884730061 0xa4e2dd83911c69 0x9dc6c785e70ba9) (w 0x15ec064898684ef 0x1b419042a59326 0xc0446888190b82 0x363c0218fec80db))))) (q (q (q (q (w 0xade16a86d2855f 0x5215ec00b12bd 0x161c0944015880e 0x266c2b689b88253) (w 0x229c43989c11386 0xa444dd42c38602 0x268411489068523 0x9d44884229937e)) (q (w 0x323213ac0a30312 0x339a162c685074e 0x2eea165caaf1532 0xb5e56e80770666) (w 0x109417985230e25 0x29d40be8c1685cb 0x111c3d288210d06 0x16ec3418cba82fb))) (q (q (w 0x5f41c88e351ba6 0xb9e481833a82fb 0x1da175c5690b1d 0xb7402342ef8c72) (w 0x53620a814c808f 0x5216ec01b085d 0x13642c640158812 0xbfe4b5800b11ea)) (q (w 0x13fc18088a70511 0xfb430d42898402 0x20c404a856f009e 0x1a1c3da807d0c9e) (w 0xadc3d0820f147a 0xe4c1ca88a70fee 0x8ec31e821d0436 0x1ddc16a83f30602)))) (q (q (q (w 0x25bc4b389690402 0x257401e896b1652 0x2c00884ad12be 0xa6a027c6bb1932) (w 0x6c40ec40958986 0x22942e1816d0a3e 0x29d43e483970fba 0x5b618088190676)) (q (w 0x13e35f86b5009d 0x13fc06187f70461 0xf456b823b0fe2 0x1cc431182d712d2) (w 0x2574005895f009e 0x25c464c8b2912d6 0x257c35d87770d7e 0x2c49e803d12ba))) (q (q (w 0x30e35a8c9912d6 0x3dfc70288bd1ed9 0x7620d8c08d010e 0x29d455a821b98be) (w 0x22c445484d509a2 0x86a14dc6d30ea6 0x86e43988d113b6 0x369a162c3270589)) (q (w 0x1fba184ce811d86 0xe64325430d8722 0x115c7698964861f 0xfcc24e89250176) (w 0x2ca44b482d50cc6 0x257c4b58ad7019e 0x1aec64c80c30016 0x1ddc4b840bb92ba))))))) (q (q (q (q (q (q (w 0x1ddc16b89708187 0x2c4af895d12d6 0x188c05d804f1932 0xf435a86bf0d76) (w 0x257c012893c809f 0xba012c04f0016 0x24f400880dd017a 0x94027800b12be)) (q (w 0x9632a81548023 0x15e447a81d71219 0x184418080f50c9e 0x44027896b12de) (w 0xd145ea402f857a 0x37ac6ec846d09da 0x20c43cd8d5b1176 0x34cc16d84310afa))) (q (q (w 0xec4b5873115ae 0x2064290853f12d2 0xcd445b895d0bf6 0x2c40278339112e) (w 0x17ec1dd8819074a 0xec4ae802f01ea 0x13c66280df12d2 0x17b205dc2bd12d6)) (q (w 0x13c4b882ff1c42 0x115c65e40bd8022 0x1fec2578c7b12ca 0x2c401d896b12ce) (w 0x211c2dd83a512e2 0xc0419d83bb1032 0x37c4b480bb12c6 0x25ac01d8961198a)))) (q (q (q (w 0xbc15e804f12ba 0x13fc5d58504805f 0x394c4b7803b05aa 0x257c027802f198a) (w 0x23d2017c96b0016 0x147c27a89251c42 0x13c662801101ea 0x25bc017802b12ca)) (q (w 0x188c0e040bb857a 0x13c01580310516 0x2ec06f80bd0162 0x4fc4b840bb805e) (w 0x25a4296896f0c56 0x25744b08cc501be 0x258c15e802f009e 0x394c4b740bb8176))) (q (q (w 0xaf402780bd998a 0x5f406140cf8176 0xbc027895d12c2 0x25ac06780bb057a) (w 0x3d3c73b402f807a 0xf6c1b383991b32 0x1e0c16486708177 0x1acc01740c387b6)) (q (w 0x3763338668819f 0xba008c03d0021 0xd240fe413f9e3a 0x249445287dd02ab) (w 0x122c22b89651da6 0x2ca4586866f12da 0x25c43588ad712d2 0x23445b48c1f0176))))) (q (q (q (q (w 0x17ec19f881910e6 0x25744b0896712de 0x13c017800b12be 0xbc3598011027e) (w 0x15ac1ab40bb807a 0x245c58789188383 0x13344d841d79226 0x4b447a855d010a)) (q (w 0x13c4b089631c42 0x23d452081e4857b 0x2a4401d82bd1c4e 0xcfc53d89670022) (w 0xb5e09f804f12c2 0x19bc24581fd07c9 0x25a45948b0d026e 0x356c06186b115ae))) (q (q (w 0x2da416b890d069a 0xc0419f881910e6 0x257c01e87310d8e 0xbc05d895d0016) (w 0x1acc09f804f12c2 0x389400840c3805e 0xec05582bc826f 0x3f647ee82208157)) (q (w 0xe544b885bb1c4e 0x29ec1a283270722 0xf941ed83bb0fee 0x2ac11d833f11a6) (w 0x4dc47a82d3099a 0x2574005895f007a 0xec01780bb0022 0x30c09f804f12c2)))) (q (q (q (w 0x214266810e8157 0x4cc2ae88f5081a 0x258401d89631c42 0x61c240410f809e) (w 0x15ac35983570d62 0x2ac486810f0a7e 0x13c0618003000a 0x2ae09f8011005e)) (q (w 0x2b5c4b486950dd1 0x1c0c32c89710d62 0x25943a6875100be 0x2da401d802f02da) (w 0xd1419a88b7067e 0x2ac492839709d6 0x4fc01e80bb12ba 0x268202fc00b12be))) (q (q (w 0x17a055c92b0872 0x2174631405f819e 0x2584005818705c6 0x2ee02f8011009e) (w 0xa7c4e98033079d 0x11f426681a90726 0x23d41ee808505a6 0xc043db881912de)) (q (w 0x1042019c23b0fee 0x3b5c27c85990116 0x2ac420a8cbf02c2 0x307c0198e2112c6) (w 0xcec4398a7b10ba 0x257c4b28301067e 0x13c4b0895d0016 0x10542a1403392de)))))) (q (q (q (q (q (w 0x2ec4b18ab112e2 0x4401985970056 0x4fc027896100be 0x3f44179401192de) (w 0x131c1cb87dd09d6 0x25840158ab11816 0x24944b7813f009e 0x2574005895f0022)) (q (w 0x5b44b2403380be 0xcc4ae800b12be 0x1acc4b38011124a 0x25c2008c03d005e) (w 0x2ca46df830f05de 0x2574005895f0d62 0x17c0088f1d007a 0x1ac40174033805e))) (q (q (w 0x374c19980768117 0x25c4341861715ba 0x440368549093a 0x2574005895f00be) (w 0x25844b4845d007a 0xa4c0ec4011809e 0x2ca4008404f8576 0xcc4b2813f0116)) (q (w 0x8ec13087dc8023 0x22c78e8b29072e 0x2c4af805f005e 0x44492803d12ba) (w 0x4618486f88017 0x2232017c36b0015 0xee4132885502ce 0x2dcc08340338016)))) (q (q (q (w 0x32e478c82d100bf 0xce00583b90066 0x34442f188ad0e55 0x1dd2036c00b0786) (w 0x426454c88170d52 0x6441e18d110bc6 0x13a44b040778016 0x1a0c5b6808b8b76)) (q (w 0x259c18088730a72 0x27c461440bb9996 0x16ec2ef82871aae 0x115c2768b6d16b6) (w 0x14e424e86e90d06 0x94c19a88b70c32 0x1c0c39380ef12ce 0x2154083872b0012))) (q (q (w 0x25ac05d8381033a 0x1844005825300da 0x1dca036c7550586 0x34442f190990cf2) (w 0x2c0c883c31d1a 0x37c64c806c8177 0x1b6005815704ca 0x1b480980770175)) (q (w 0x3532036c0df0066 0xf9427582df0692 0x1a245e08b150722 0x258203bc00b0d06) (w 0x314c00c807710b6 0xc04453863d1dca 0x259c30c833f1112 0xb0c4af896b12de))))) (q (q (q (q (w 0x2c43390130eaa 0xb346f58fca80ef 0x2ee180807d0692 0xcc0368c9900ed) (w 0x5e44e6406d81be 0x5e44b84077937a 0x26fc28e89988187 0x30e4b580c3019f)) (q (w 0x259a03bc0771391 0xeba077c97102f2 0x13b407782910f96 0x30c49281911632) (w 0xf4005896900ee 0x2c12981571932 0x43e606800a80ef 0xba407080510345))) (q (q (w 0x9f4117807b03b6 0x365410c8019058e 0x18f47728c531036 0x287c18088a70c32) (w 0xbc19f88890476 0x664b580c3019e 0x267c4e4904109d1 0x43c49289ef0032)) (q (w 0xc0443989691932 0x30e06f806d00ee 0xe441c581911a1d 0x2c4b480770b5e) (w 0x1b4061896b12de 0x186405a406d81be 0x39fc0dc83050052 0xa6005819108ce)))) (q (q (q (w 0x2c42c83b91115 0xdd46b08d8080ef 0x62c4fa850b1a86 0x39fc0dc80291632) (w 0x94c4b48191076e 0xa6005815704ca 0x5e44cc851d1261 0x25ac12980c392e2)) (q (w 0x25a413280770052 0x1b449e80df00b2 0x1da014c00b1932 0x2c6203bc00b1972) (w 0x39ec1c781731b06 0x14744b040cf8016 0x4de4b8896b124a 0x3264014810f00ee))) (q (q (w 0xa6036893d00b2 0x3ba02cc0ef12d5 0x1de4b4896b04a6 0x2a077c3130015) (w 0xecc005413f9f2e 0x5b61de800a82cf 0x2a0b9c26b0015 0x39cc005417984e2)) (q (w 0x62e7cc800a830f 0x2a0cfc19f0015 0x644005419d833a 0x66e0cd800a8323) (w 0x2a0cbc1970015 0xdfc00541b98706 0x6160c2800a83fb 0x2a0c9c1930015)))))))) (q (q (q (q (q (q (w 0xe1c0054219876e 0x8be1c5800a8443 0x2a130c38d0015 0xf0c005426b8712) (w 0xa4e1c7800a84e3 0x2a131c02f04c5 0x55c005426584ca 0xaf61dc800a82af)) (q (w 0x2a166c3b50015 0xdf400542d38c9a 0x9a6134800a85af 0x2a16fc3c10015) (w 0xe0400542e3877e 0xbfe564800a85df 0x2a187cac10015 0x2cac005431195aa))) (q (q (w 0xc565e4800a8627 0x2a18ccd410015 0x5bc005431d99be 0xc966b1800a82df) (w 0x2a199cd9f0015 0x397c005433d9b42 0xd5e5b3800a8687 0x2a168c2d10015)) (q (w 0x31d40054359995e 0xdae6e3800a86bb 0x2a1b6cde50015 0x5dc00543719a92) (w 0x68e01781a282ef 0x2a1b9cdb90015 0x223400543759df2 0xde6628800a86ef)))) (q (q (q (w 0x2a1bdc02f10e1 0x2aac005437d9182 0xe06433800a86ff 0x2a1c1ca350015) (w 0x1cfc005438598ae 0xe26233800a870f 0x2a1c5c02f1b51 0x372c005438d9e36)) (q (w 0x6560ca800a871f 0x2a0bfc02f02fd 0x416400543939ae2 0xe5e817800a872b) (w 0x2a1cccc310015 0x42cc005439b94de 0x6860d0800a873b 0x2a17ac2f50015))) (q (q (w 0xf64005439fa12a 0x6f60de800a8743 0x2a1d2c7370015 0x69c00543ab9276) (w 0x6b60d6800a834f 0x2a1d7ca5b0015 0x2c5400543b1908a 0xed65c2800a8767)) (q (w 0x2a1dbcb450015 0x42ec00543b994e2 0xefe5e0800a877b 0x2a1e0cc2d0015) (w 0x409c00543c396f6 0xf2e5f8800a878f 0x2a0e9c1d30015 0xd0400541d583aa))))) (q (q (q (q (w 0xf36504800a8683 0x2a1e7c8850015 0x2b3c00543d19cf2 0xf5e677800a87a7) (w 0x2a1eccb9f0015 0x32e400543db986e 0xc5e18b800a87db 0x2a1f9ccc90015)) (q (w 0x38c400543fd9c5a 0x1046568800a8813 0x2a20bc02f1c09 0x1de4005441b9cfe) (w 0x5ae0b5800a883b 0x2a106c20d0015 0x3b4005442193d2 0x10ae73d800a81db))) (q (q (w 0x2a139c2730015 0x87c005443396fa 0x88e111800a843f 0x2a052c0a50015) (w 0x8f40054237846e 0x5160a2800a847b 0x2a09dc13b0015 0x60400544359576)) (q (w 0x11265ae800a8303 0x2a0e5c1cb0015 0xbc0cc444d95b2 0x2e530800a8333) (w 0x2da228c02f0b35 0xbc0d840b7805e 0x1d9c6c48bd2805f 0x16dc13585df155e)))) (q (q (q (w 0x1dc408b8ce08363 0x6c40b282ef06a6 0x6c61be84490636 0x85c0d8808b1979) (w 0x1274341845706fa 0xc0443986190a72 0x31c132896704a6 0x326403680df002a)) (q (w 0x1dc417785b68117 0x16ec24e868308ae 0x251c27486190a72 0xc04439808b1282) (w 0x25ac0638c9904a6 0x115c2dd83ae8117 0x3b2433684e90363 0x21cc06189710d0a))) (q (q (w 0x30e19f8b690602 0x37c063808b12d6 0x22e01e8c9904a6 0x242ae842305b5) (w 0xcd445b803f15ae 0x45c0ce819f0702 0xfe067816506a6 0x259c2b385630b49)) (q (w 0x29ec18088730c1e 0x31e19d885d067e 0x9fc36a83e50af5 0xc04453868904fa) (w 0x38c072828e85b7 0x13416d81a281c7 0x31c01f8962809b 0xe048098c990b2e)))))) (q (q (q (q (q (w 0x60c49f403f92d6 0xcf41d982170722 0x250400484e90b76 0x67c0ce803f1296) (w 0xfb48098c99019e 0xfe18088730702 0x2714499851d1335 0x31c02680c2818f)) (q (w 0x76c0078191007e 0xd4c071823b143e 0xcd445b80cf02ca 0x272c23b8934809b) (w 0x13431a40c3931a 0x33c0b281910186 0xa4045803f1932 0x1082026c0df00da))) (q (q (w 0x426c0fd81910c32 0x13419789692026 0x1b4014808b007e 0xc0419f88d116d2) (w 0x39bc492402981be 0x3afa01fc96f12e2 0x1844026ceb30372 0x188c01481571932)) (q (w 0xb5c083406d81be 0x85a045c71915ba 0x994063c36b04ae 0x159c7f340e58c46) (w 0x25a407a81ab09d2 0x257c4b5896112e2 0x258c072830110e6 0x8b43988157009a)))) (q (q (q (w 0x994045836b042e 0x37c64c806d0c46 0x395c004404d8052 0x2582036ce5d0292) (w 0x5241808873048a 0x8ba045c62312d6 0x369c75c88cf05be 0x217427687a30ac2)) (q (w 0x184419d836b0df2 0x37c311808b12c6 0x22e0268c990052 0x2abc5ad849b0ee1) (w 0xaa072cbeb0b62 0x16ac71a41498052 0x2f8c581419d83fa 0x288472e806d0e5e))) (q (q (w 0x43c09b406d9b86 0x25a40d5895e826f 0xe4409b896b12e2 0x3ca209bc731045e) (w 0x24f402d84d30bee 0x24920fdc23b143e 0x7ec4b8895f08ee 0x184409b81650322)) (q (w 0x13464c808b0292 0xa601e802901be 0x2b5c4b888130dd1 0xa678e8028809b) (w 0x99411180ef0e55 0x13a405d89b48117 0x24944b088650996 0x9c449e82bb12d6))))) (q (q (q (q (w 0x21cc11d88230722 0x387c19d886b0602 0xcfc5b487550586 0x2ec045826a8177) (w 0x326406f803304a6 0x1402f408b8052 0x2ec13582650116 0x326406f803304a6)) (q (w 0x25b4877408b8052 0x22c4b490972136 0xcc19f8b6904a6 0x22e0148c9901be) (w 0x25841a480370715 0xae415d827d12d6 0x404c05d895f127a 0x85c1c88271045a))) (q (q (w 0x25bc215822f07da 0x287c42380330116 0x37c11d833b1046 0x25aa045c0291932) (w 0x28ec48340bb8b5e 0x15c4df40ef8a7a 0x15e2a880ef135e 0x1da02cc05912d1)) (q (w 0x25aa077c08b01be 0x4de4b4853b1e06 0x2ec0a4c391045d 0x3bc06f896912de) (w 0x5a4289408b8116 0x24f44b289250686 0x3be1c8827112be 0x1bd46d28561187d)))) (q (w 0x41c01e896b0602 0xaf4208816b046e 0x258a0fdc265030e 0x36942b08569187e) (w 0x8dc1358a510dea 0x7ec0c3815701de 0x22c014896b0602 0x22e01e896f1932)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(5,139100167577754),(6,14698537099),(8,76473745587107379572523122),(9,69520835398016671355764758),(10,9335174029561348972757),(12,23021327195928059557959564257174433815153447534621),(13,14161666199),(14,995413179554685074),(17,126455045546031),(18,9187519004480523280431),(20,126458535329838),(21,14698602610),(22,1121525513992953970),(23,61479310120983581590534884029987176463),(24,995415378846400626),(25,76473708756678421620088878),(27,100955857984381888701390859),(29,1777779),(30,33),(31,12987642871347533242400),(32,75264635254997320633229446),(33,1121513417552896114),(34,968390482010407065),(35,9335174030109829611634),(36,8080367507011749019670),(37,1121520566727778418),(38,111834936590387714158649426),(39,7140200538584275715238110943445024),(40,58830448975883),(41,11142482000992471957535),(42,309519165222767995573359730702),(43,34714767566768984382672231532344689139379605995552),(44,9298240005718479364138),(45,1288047087694594070),(46,9298275989425454579741),(47,626470204061502298493289644147),(50,14563901555),(51,76170960693812025264308256),(53,9297870667658014490654),(54,76171477274748770261327986),(55,124252666609747),(58,76171182126839187827458080),(59,9298240005718479822963),(60,16107307089),(62,66528037380128),(63,1932106368723574816),(64,8855148803294063091727),(65,74961001586313288967913504),(68,8523418199580246466674),(69,626472622134691603421517266990),(72,9150666050928168673327),(74,932323193627697223),(75,1058371753103056922),(76,932332544577388678),(77,990912328974418034),(79,5050854815561786180684566646612000),(80,623986464931942244692758552608),(81,87420906364974),(82,106113409433753),(83,10551947481160811274251),(84,87420772114478),(85,9298086840440665522208),(86,87420772081710),(88,1892398),(89,7600707155339020124207),(90,66194370739048437453832234),(91,36390151968093990486555779992134082587),(92,7600770205733803311151),(93,9298239943588354809916),(94,74962256181066039424311328),(95,409870998947749913),(96,8634067138824708964486),(97,76171181937653916469821466),(98,16108019793),(99,9187496468337558175790),(100,68725584298016),(101,176477790928928),(102,132501754732559),(103,70730241049195083566309422),(104,50582836740113),(105,76171182126839191988830222),(106,134704738541683),(108,1585399019894177824),(110,15054128499940607131673),(111,1925166),(113,13651644583309427793939),(114,76472638732920062295376022),(118,16711688373),(119,9335034391581601021984),(121,12987588811659330846752),(122,16107815000),(126,981901281160552563),(128,7674678793512701493384),(129,7969961829221736317074),(130,37783101309053011130318865),(131,9335151511563211866284),(132,297139765346391501691985199136),(133,1058467423098429554),(134,15828387399010601795616),(135,120409476645021),(136,12323073621712030973966),(137,106114751537198),(138,874050957662197947152369704974),(142,12618536832744187748377),(145,76171182054774997659156510),(146,3172948079714691530758),(148,1121516718168154259),(154,12618608890336011542607),(155,623994323983120710570599145514),(157,87420503482414),(158,10670530575),(159,12148170866),(160,6383339152709354840110),(161,1053936882281431087),(162,10671448110),(163,9187564034427402395801),(164,11409768509),(165,927820691297132586),(166,37783138184525113457238048),(168,869298094323687600),(169,522480784801194034),(170,307045703770550168085833588783),(172,479173073694554325393727695409074487418907),(174,11476787246),(176,1540279456911474758),(177,1080992568866095151),(179,12953559221),(181,16980295873),(182,16980091061),(183,128657021624367),(185,15772000427),(187,9335106441476708581423),(188,15771984011),(189,48060557371437226769367073),(190,626472919717040028763824709664),(191,3320540048901900681222),(192,12953452701),(193,765704855117422638),(194,10671595675),(195,15771983918),(196,87420973473838),(197,98415552807026),(198,55500400845644456337817044060641550367),(199,986401031759044747),(200,14698127515),(201,10671579283),(202,1099006961804787759),(203,10671579275),(204,7342497225312352008637223834566662),(205,14698143899),(206,76473745555578331541495922),(207,14698111115),(208,87421241876526),(209,1697298636805591089158),(210,309519165923766780676683456544),(211,1053940179675463727),(212,11142189240628413808657),(213,309521281802300121991927529504),(214,8633769856713981050927),(215,70730241085224981237751855),(216,120407060095051),(217,47834259308566),(218,517972787999858726),(219,2072609),(220,12013887643),(221,708172430461504676964849680406),(222,869291496448434329),(223,3357663223379833077775),(224,8486484171882576404505),(225,113810125045806),(226,1842007985212497967),(227,716157013214765191),(228,968361341395017863),(229,986406526565621895),(232,1139531664017473651),(233,1053945678844493871),(234,1053962723153567791),(235,6937153602761000472082443011293206),(236,193520221224992),(237,1288047087694594062),(238,104575478007445985117290511),(239,76473745650164368942637170),(240,626472924144713527747822157938),(241,9335174024612539981938),(246,711654513233231905),(247,10551947454772330766350),(248,129203219849231),(249,1053939631060500527),(250,8855301882246926295072),(251,10201276503),(252,1134993977180651553),(254,12685041819),(255,716157013416009774),(256,8855301882247194730528),(257,2914878324013321682975),(258,113652235457531251960594505),(259,8855085709465080946720),(260,579418808837617502599097942063),(261,87421510361134),(262,76473450475217250927140911),(263,222104838832168),(265,1121528811319795827),(268,12953559197),(269,68457777381263691897149939918599225376),(271,9335106449724656681007),(272,12617924778),(273,94018043166766),(274,1558361475721683018),(275,9187519000632232583282),(276,623991300635166644618685767694),(277,76473745564587181741637746),(279,12617859226),(280,1360118426701742121),(281,1925198),(282,1585333595127021600),(283,846761401334513710),(285,432),(286,14429708334),(287,1585314902959194137),(288,193520221159456),(289,3357663222829942972430),(294,87421241843758),(299,136902151053358),(300,4464621029226359414840),(302,103908211294240),(303,36574175471424535349559328),(304,103366039781530),(305,1342130966025822218),(307,3394556734618204373009),(308,11611234443),(309,12617924762),(310,7933032308978427805810),(311,8080218887670598983702),(312,16980091037),(313,16979845277),(314,864778549226487841),(315,9335174026807401980018),(316,927827294809628700),(320,131955422773392),(321,2535600801592744571832816499810310),(322,871582331102155829526009708623),(323,9150666037730405482528),(324,39880734403237081226094859236246151200),(325,76473745627646373356224626),(326,9298086840439994327101),(328,8855491124144945102947),(329,11946770586),(331,69521167673662054769836182),(332,106394327545145124940087408),(333,2535598340524442603882912573423648),(334,972895731106128019),(335,1360113478899384334),(336,76473745533047689356681368),(337,1360113478899417102),(338,76171182054774999941120032),(340,58492806847479776049039024765580599323),(343,9187564028380088311922),(345,1360112928808026126),(346,53199082445646305766228104),(347,13577312604388730609711),(348,1441187618913386528),(349,1441187618913452064),(350,16980123837),(351,37783101309053563033845792),(352,12323478996806590398478),(353,614090803668837661768833384480),(354,61147023404446352143336132103339712560),(357,626472924366164547868888203418),(358,12953559213),(360,12617859219),(361,12013690994),(364,12766200861180406939674),(366,5132066196407472388682942389018738),(367,16980091053),(369,12684992669),(370,7545365893840223697830371217801248),(371,48384350765078),(372,17594266599438),(373,9334597484685063290912),(374,869293695672983697),(376,13651644583309495656498),(377,6174736416),(378,76473708774696121416556696),(379,3394597262067920928800),(381,36574286084320138514333728),(382,11806479192865420607517),(383,10671562899),(384,413),(385,76170997623370205348618379),(387,97311141625888),(388,76473745551076383328977010),(389,307043890308155370335036063782),(390,57124143269719434202447886),(391,87420973400142),(392,10671579270),(393,12416622746),(394,106114483306650),(395,124259243548786),(396,129207382007947),(397,98968060182643),(398,16174817453),(400,68725584363552),(402,129205569691802),(404,562998336295469085),(405,7932662951678455308314),(408,66528238829624),(409,139103993299117),(410,420),(412,416),(413,428),(414,139104932823221),(415,424),(416,16174719090),(417,12684337243),(421,4464512927989814886425),(422,292759817054060569),(424,3724368744993824620565539639617852106329964558),(425,17594266632214),(426,3948067152569081389070),(427,120960977617043),(428,139104060408001),(429,544986136809275417),(430,120410617757835),(435,11806479223652350337056),(436,63145794036037720617211347521329856569),(437,136904365744242),(438,869288196906827891),(439,4868357726708844335851572595777562),(440,139101174317210),(441,1017933921571094642),(442,120409141100703),(443,139101174431920),(444,12617769114),(445,168229104672791),(446,139104932954293),(447,120960977617053),(449,14429708435),(450,129207314825355),(451,12617703571),(452,136902150955161),(454,139104597409985),(455,136903292002418),(457,16980091048),(458,106115221528721),(459,12953428113),(460,12953518237),(461,12953518225),(462,120960977576075),(463,12617769117),(464,9298023803246062305434),(466,118208171581593),(469,12953313437),(470,517972787932479526),(471,120960977551517),(472,10671595670),(473,103366173999219),(474,139104597278913),(475,120960977617055),(476,120960977551519),(477,6174670880),(478,14698381471),(479,139104060088490),(480,139099630723229),(481,106114281873562),(482,544999334170386520),(483,106114416091289),(484,563016481593065532),(485,106114818744474),(486,1058433333942378611),(487,129205234032779),(488,120410617757855),(489,1116998822406758552),(490,292759816450072593),(491,846764151456030862),(492,93468824322163),(493,139100167594141),(494,11806564761258609205280),(495,76473745551076932749303922),(496,76473745627640326176055410),(497,563012083009585200),(498,35738154827808),(501,50583642456090),(502,139099832139891),(503,68725651472416),(504,100949106322925775902466055),(505,139104597278877),(506,2361439975203838165016),(510,106115020046450),(512,50032946708506),(513,216059672625224),(516,106115020177522),(519,70730203790885125263843359),(520,139101174382746),(523,234215219377815558),(525,120409476710557),(526,139104395952301),(527,37481165033591828967522336),(530,563013732679901276),(533,12148097178),(534,66527433523256),(535,626472924366146531821647741042),(537,120408470012063),(538,13892837515),(540,68725382578205),(541,34155991687204313848217632),(543,62128313196576),(544,544997684231667760),(545,76472675203001665288863776),(546,9298140903427403153440),(547,11806425149670160719904),(549,111832242766699426004688923),(550,120407194779790),(551,37783211921949165929889821),(552,96725355269305459695362066),(557,517964540790104090),(560,32156849903345165088018792345096916444036647354399),(565,66526628208720),(566,35737886392352),(570,616566985831226327944771764408),(584,409845160357371918),(586,1020100375767538236669171064861),(587,563013732679901244),(590,58830449360938),(593,124258908258418),(601,463918595677175822),(602,118208171581587),(603,100953792367916136396349471),(605,9298086840444423700512),(607,66196621656182437750923407),(615,37783211917445566571085856),(617,927820690223259674),(619,579421832443650278667359617050),(622,116562259992721),(628,1585329197416046624),(629,35738154893344),(637,34156139261156903793066016),(639,508942495779250208),(640,1837518681048088601),(646,118211661160562),(647,120410684416114),(648,569518312498392242719450267763),(650,963886882650996851),(652,31133049944347491539533841),(654,563012081130143773),(660,120410617782426),(661,355810211233259546),(662,66526292607008),(663,968317352741691409),(666,1116976274834063392),(667,68725382553625),(668,517973337956999210),(677,138544572727328),(678,827042477460455760500823244872),(679,995408227322675336),(687,8043748798918967836787),(690,1053962723153666195),(697,12618608822715979284559),(702,36271058496239748084465688),(706,648580473110888480),(712,1585399025061986336),(720,69521130518900802700566599),(723,1139547609352282265),(726,8154397743114857177230),(728,968390482211733654),(739,8486470661086244921458),(746,9335174026811630264434),(748,594276206220710150237466394638),(750,1080969467712102432),(752,4169256920474808737806),(754,65289926773522866186215450),(762,871585959134056323021737222176),(764,986407080079646867),(766,12765628834750780792858),(769,409845160357314579),(770,355810211233259542),(772,9335174024612539990130),(774,4612231002365173694489),(775,594280739692186893838958460959),(776,136355549724878),(777,37481165033591828967514144),(778,7018337710537631101633530939990094),(781,74961886876889948766273568),(787,15705333875),(808,297139463225581012236298698758),(824,7139717689373892605146036376436761),(828,130305953980587),(832,15054128499943426088992),(845,4169319980766203215903),(848,1504264403250921486),(874,1657386792527724592),(890,134704335839346),(891,124808731189362),(892,1139547610090717298),(893,134155586650226),(908,139104933027954),(909,136905641074802),(911,139104664330354),(912,76473745632143375913828466),(916,1139543209829310579),(917,626472622134709627167352127603),(942,1711436585663037500),(943,1711436585662906428),(965,1116979578671136801),(967,9187464955233519591538),(971,218254266155014),(974,222652312666118),(975,224851335921670),(977,12618608887587232473170),(983,111225640025577860217970735),(990,9335174018565024350322),(993,986406525491798130),(1002,3514655),(1010,3186987),(1016,508942496047685664),(1017,3481903),(1019,3547439),(1021,9335174029561080512725),(1029,14508844018487257410519054),(1031,4169360520860974448654),(1033,136347831410803),(1041,3547457),(1046,139101174177937),(1055,126449676312647),(1059,3514703),(1067,106115490021547),(1070,3514711),(1073,13356005721448725102666),(1077,3514715),(1079,1040449725516685447),(1086,132504104542361),(1089,1121515066619011186),(1091,1585335794216992797),(1092,3481959),(1098,3383659),(1099,3416427),(1100,13872496542763753201720),(1114,3416435),(1115,3449203),(1122,4169432583403485921312),(1124,3449191),(1126,36573880323514957748928556),(1127,121510397894811),(1129,292764765259038737),(1131,1892430),(1132,708177872841365309530366246959),(1133,4612208486017848016928),(1136,1058466873409683661),(1141,10551893420373096783894),(1145,1080969473349263407),(1147,66196141802109452939427862),(1157,1117012562409136157),(1159,3394610785512663367712),(1162,136353804386393),(1168,106394770266968804477763616),(1171,76473561187221736735260878),(1186,7505105637502890508614596360028190),(1206,109412029908202684592807978),(1211,1974350),(1218,846816881224440323224990384150),(1230,8855364976076176875535),(1237,827020117203327869744820748302),(1251,9664602193),(1258,14832836817),(1262,126451958292585),(1264,8486186887577791701081),(1265,12322785372643577421855),(1267,116560246309013),(1269,3449209),(1272,119311441690777),(1274,131955220938833),(1285,28110587807869520008265734),(1286,130868618266211813188427790),(1289,66196436950010233708871694),(1292,13577312604387052888111),(1295,3547423),(1296,1099002568590942322),(1300,11806425149669892284448),(1301,1080983767806247005),(1316,6774938895399978805198602399047727),(1320,9335151508261589835914),(1324,1139547605325471858),(1332,96718677764131256539545629),(1338,3514721),(1339,34155401386890355515187232),(1341,3481935),(1346,9150638968849547518027),(1347,3383643),(1348,307042983687456023622700843014),(1351,4612167953620597448730),(1355,106115288629401),(1356,1139531116141191322),(1359,106114751766574),(1363,3449175),(1364,3383639),(1367,139103053766856),(1368,16644751449),(1370,3416445),(1379,87421510426771),(1381,1139547609419415666),(1382,136352327991353),(1387,128658296430691),(1390,1139547610090455154),(1391,31131758528153741401669642),(1392,86871888756769),(1393,3383631),(1394,2892111),(1396,3416411),(1397,75264635367604908268863694),(1399,1139547610493419634),(1407,9187460452737296728210),(1410,9298212941231439749181),(1411,986406529451376754),(1412,3481969),(1420,8634062630277010899082),(1421,9335151499467107565724),(1423,1585335794418778144),(1427,118208171532426),(1435,32340684347767820887670790),(1439,13651153631026661179442),(1451,94018915745931),(1457,927828394320977935),(1460,3481963),(1466,716156463526002822),(1471,138553096110173),(1473,1139547610694869106),(1476,1121502422705283248),(1477,14020088508102268911676),(1479,3247018814125625311254),(1485,103915862507635),(1489,1062978718233084019),(1492,12987070839973460172832),(1497,1585329197147611168),(1498,9335151511563212128460),(1501,9335174029561348718773),(1505,1116998823077904536),(1506,87421510361227),(1510,139104060383445),(1511,104580717454789895864901658),(1515,87421510426762),(1519,986407080079573106),(1520,1139539913039519898),(1524,136905573990569),(1533,9335174018562608398450),(1543,1558314196654440474),(1544,27918860446),(1545,3394610785512663023642),(1547,1139547610761887858),(1550,9335169523759611019379),(1554,1139534964968824946),(1561,106114684625033),(1562,106115490013355),(1564,12322780866295170981919),(1569,8338910223695174844530),(1572,1121520566459342962),(1577,13208413754460270772294),(1580,111225787599529898595065903),(1583,7707625170669437038695704552898632),(1585,28724166703),(1588,5756032738067560767504),(1590,136349643120727),(1591,8855401038960740999249),(1595,963883580156223566),(1600,98416425255046),(1602,990912328974811250),(1608,1842040971433844776),(1612,1695790),(1615,9003029041347177382002),(1617,940910600227007776967636115516),(1618,1135022565288525917),(1631,1585333595462623264),(1633,34155548960842945191600160),(1634,16107814993),(1635,1139531664957341849),(1638,716152614832693382),(1639,87420973490319),(1641,198463056855046),(1642,118208171483271),(1651,76473745650166570851860680),(1653,120960976511003),(1654,9335174027361318961352),(1664,76473745654661923538010226),(1666,139103053611165),(1681,8523364151432687272074),(1683,7600923328665922953231),(1685,995413729243398294),(1687,1139531664957284466),(1690,7505115550092362133623752429551632),(1691,6774919088359793276237139554197518),(1707,118207768879242),(1711,1139547609687761010),(1719,968361341193699466),(1721,5030631862445306618660444455690272),(1723,132504104665233),(1729,116010557792371),(1732,136903762043084),(1735,136903761952921),(1736,136902151110809),(1739,8080637785666051260531),(1747,1139547609688113266),(1751,134705007009907),(1752,113648177664781274600841272),(1759,1974499),(1767,113810125045905),(1769,1139547610761625714),(1770,12322906976431257542670),(1771,113809252556943),(1773,1139547609419292786),(1774,1121530463204868153),(1783,121510599155912),(1786,1139547610493157490),(1788,986406527370879090),(1789,1049459124130234482),(1803,986406526230118514),(1808,118208171581585),(1810,87421443252359),(1811,12322888959833657434129),(1818,1139547609687883890),(1824,986407629500252314),(1825,986406526565638286),(1826,869293696008650897),(1829,113260301246479),(1832,9298194926832661831741),(1833,4464621016580431929376),(1836,134155586912370),(1837,16912195613),(1838,120410953375858),(1844,119853948723275),(1848,1747432393037717551),(1851,1819489987075645487),(1854,12175837419852752576522),(1864,130870832168244530724995101),(1865,119311374590104),(1868,106114214731921),(1875,7637668203528969142410),(1877,8043748803866770071667),(1879,8486470663288824971398),(1880,981870490338172944),(1881,1017933926738837618),(1884,9335174016363585175666),(1887,70730241089747271422132338),(1893,1695856),(1895,8855148803289835233310),(1896,986404327542382734),(1903,1139547610694828146),(1906,108203325485551235583762470),(1908,10201079841),(1909,1117012564556595289),(1919,6604650535400697315462),(1931,136905372475561),(1934,1974318),(1939,117657944973335),(1940,117658348617751),(1959,222659493994568),(1961,224308761436232),(1973,15906685155),(1974,921139219441970303187357696050),(1978,891425031574052344718489354278),(1983,1823983689688825871),(1987,936862535235256395),(1994,1135043460169924701),(1997,1121524412400894064),(1999,936862535503691847),(2005,981897974504890385),(2006,9187577548526832779416),(2013,136905573605465),(2020,25390246441301327309316143),(2035,4612104892779514535976),(2051,1121530463137374361),(2054,1135035763588415581),(2057,105563720744993),(2058,981890282352779328),(2059,911198831170329092485899042863),(2061,1080950781652107297),(2064,9335151511563211907253),(2068,15680867498409660645424),(2070,927828394321231905),(2072,76473745668169972097417368),(2075,105563720712225),(2076,86871888822305),(2081,1135020366264770638),(2082,9298239962828331688015),(2083,136902151053457),(2085,86871620321313),(2087,9298240005716868702286),(2106,940906974040123966614305194044),(2109,932332544376094859),(2120,932356183070220359),(2128,34457559077345613054541847),(2140,279807396055062016701030105128),(2144,113810125037703),(2154,932332544376094855),(2155,968387730009702535),(2157,856730678146176996341057290266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573142 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c41b8901301dd 0x22e045822f0052 0x33144b280c912e1 0x3264014808b02af) (w 0x25b44b0408b807a 0x1d54161896712ca 0x2da41298187026e 0x4de64c8029067e)) (q (w 0xb1c089805706dd 0x64492821907f6 0x6618088d1114e 0x27244cf8f9509d1) (w 0x25a401981230032 0x4dc180887302ca 0xa40458c9901be 0xb4402f82208033))) (q (q (w 0x37c09b83ed01de 0xa40ab80190052 0x100485040199932 0x259416c86130ade) (w 0x1d541a9896701ea 0x24f403e833b10d6 0x6464c896f12d6 0xa4045816501be)) (q (w 0xf464c802902ae 0x2c225849c8033 0x22dc4cd892b0c32 0x56421f4033866a) (w 0x21cc11d8a1f0996 0x15e19d88470602 0x8bc4cc82530065 0x25aa019c92b04e2)))) (q (q (q (w 0x25940b4803300ae 0x2c495405f81be 0x17942ac85c31b06 0x45c48985870b4e) (w 0x2e11d8a1f00b6 0x1fec2ac84310a21 0x10fc2de85610afa 0x21ac398800b03ba)) (q (w 0x45c0ed853f0676 0x100411d8a1f00b6 0x3be05f89608117 0x29c14881991381) (w 0x2594077800b0116 0x16c0ed80e3001e 0x8ec50f80df00be 0xcd445b833f16d2))) (q (q (w 0x26cc23089ae8017 0xaa44b5405f932e 0x158c02f81690066 0x258c3078bcf0ace) (w 0x211c42e886b0016 0xc0419d8a1f10e6 0x2e64c80df0476 0x259422e8343121d)) (q (w 0x1ef42b0896112d2 0xc240188e351abe 0x2b7437c82d309da 0x326406f86230016) (w 0x2e0148019127a 0xce2ac87fb01f9 0x2f3c08b89630076 0x8ec50f816500b6))))) (q (q (q (q (w 0x37c49e833b10d6 0xc471a405b9932 0x1be452c81fd0612 0x188c005805b15ba) (w 0x640148c9901be 0x6613f81a28017 0x25a4268868518bd 0x5c400c405b92d6)) (q (w 0x3754607866d011e 0x2b8c5438895014e 0xafc43f8873143e 0x1a1422e85c10482) (w 0x25a44b889650996 0x24f406f896b12c2 0xf4014800b1932 0x4034274400b9e3a))) (q (q (w 0x170c22d40199336 0x8f478e86108053 0x62202fc00b1932 0x170c2fe408b8aca) (w 0x29e0938222811f 0x268c4ca808f1259 0xa449540f5934e 0x5747684029932e)) (q (w 0x33c09d82231632 0x326406f800b0336 0x3f60cd81e6819f 0x62c28782230865) (w 0x33c07e80a91632 0x326406f800b0336 0x1242d08c768153 0x13b408b89630366)))) (q (q (q (w 0x2b40ff8b19089a 0x326406f80a90006 0x2a6005819b047a 0x2a020c04102bd) (w 0x29c14940cf83ca 0x33c08b8c8103ae 0x70419d885d0276 0x8f44b180a91932)) (q (w 0x125c00c40a78016 0x1bec4d5896b0e06 0x62c03d80a315ba 0xe4478e81a103d6) (w 0x5140c54019846e 0x33e11e81271886 0x4e416980f90945 0x211c0538019019e))) (q (q (w 0x17c180833b10e6 0x326406f8623047a 0x75a00cc00b0152 0x82c4fa40a78382) (w 0x29c78e80111242 0x2b40ff81eb022e 0x64439885d000a 0x37c31183010676)) (q (w 0x8f44b1805f1932 0x29a00cc0a90016 0xeca056c1170256 0x28ac19e82e104ba) (w 0x27d41dd85bb1d62 0x3f6056824c819f 0x326419d831110ba 0x8f44b180a90032)))))) (q (q (q (q (q (w 0x389447e41138016 0x31ba091c4cd122e 0xeec17989f51c4a 0x446218b7f0316) (w 0x37c31181131e3a 0x614054823d00be 0x2c00c8193032e 0x37c04540199932)) (q (w 0x2c0cd81c303ce 0x95c54f82168117 0x9d40538d9101da 0x258c0f281e7022e) (w 0x326411e833b10ba 0x29c07e8310814f 0x8f44b1833b10ba 0xb3406340a79932))) (q (q (w 0x79c1bc862304ea 0x6404580a701be 0x85a054c05f0016 0x62c0c180270282) (w 0x188c1b58c430372 0x5ec05181e901be 0x6404580a7047a 0x64c0cb818500be)) (q (w 0xc6a005c00b0152 0x25a200ccb9b02a2 0x9e1c8896f0176 0x1be202fc315042d) (w 0x197a045cadd033a 0x36c44b540a3849e 0x76c0078352814f 0x2a007c33b0faa)))) (q (q (q (w 0x103c4b0400b8162 0x5a454740a992e2 0x25c44b08965124a 0x1792058c93d12d2) (w 0x258205dc56102d2 0x25ac4b48971057e 0x37e0cb8008818f 0x52c767805312d5)) (q (w 0xdda029c33f0fe6 0x1aec0f98a5101aa 0x1400385591d5e 0xaf418d8d8301ee) (w 0x356005841102d6 0xa1c02e90452085 0x3f610c885680bb 0x172089cc330569))) (q (q (w 0xc6c1e589252072 0x35435d80531d32 0x5cc10b800b04a6 0x3f405c811280bb) (w 0x14c17c805d000a 0x5e40b986bb042e 0x94c02c82530016 0x411c029405d81aa)) (q (w 0x2c0b982170d76 0x35402c805d04a6 0x40e4009405384a6 0x3a6479483c3122a) (w 0xa4c07b8eaf12c6 0x4e35d83d9000a 0x29242dd83c90451 0x1765b1896b06ae))))) (q (q (q (q (w 0x236469b81ef1289 0x22dc02e86151a6a 0xcd43ea884710d6 0x4c5b189250676) (w 0x360c07b8eaf12c6 0x85c1c88005060a 0xf0c1ec82930d76 0xdc400583250766)) (q (w 0x328c4b4401380a6 0x25c440982f080bb 0xdc40138261060a 0x4c19a88b700a6) (w 0x2fa432e8e408027 0x9e1ab8daf0e96 0x13dc3818fbb0f45 0x21ac30a8d3702a6))) (q (q (w 0x9c19d884710ba 0x3abc4b1904716c6 0xc146c180f706be 0xa4c35d8217000a) (w 0xc941d983c307b2 0x2e2c4b8402786e2 0x363c02040b992d6 0x2e479481ba8083)) (q (w 0x36bc695804103da 0x1f541ab85290b76 0x2c18088d10676 0x24d2020c0050722) (w 0x17483a80810922 0x236449e8ae1194a 0x3dc1af90470082 0x85c1c8816f01e2)))) (q (q (q (w 0xc541d983d90526 0xcec3ea83710786 0x4c013830111a2 0x2a009c00b00a6) (w 0x2444af40278bba 0xa244b340418016 0x19943aa895f12de 0xf44b5800b0026)) (q (w 0x1761c885dc80a7 0x20660e82950e55 0x2c02981b700ba 0x1aec02040538026) (w 0x14c12980590026 0x14e009895e8083 0x2c4af81490401 0x10601e80410026))) (q (q (w 0x8ca02ec253045d 0x2c02982d50406 0x39c05a4091927a 0x8bc1a9896504a6) (w 0x25a401780e30c06 0x1043988a0d15ae 0x304445a823b0eaa 0x13fc19383910026)) (q (w 0x2c02982d50fe2 0xbe4b5893d0122 0x1064af81f10bc1 0x2547254053927a) (w 0x218c15883ad00f6 0x1644b485e118b2 0x259c4b8895f15ae 0xc044538c11112e))))))) (q (q (q (q (q (q (w 0xbc4b58053127a 0x4e01e80130016 0xc6c35880070285 0xbe1b884110e52) (w 0xaea029c6b10025 0x30741c883e502aa 0x14e424e86830916 0x24618088190eaa)) (q (w 0x25615882a71419 0x1c243ff84510dd5 0x105459b8001024a 0xba44b080e3002e) (w 0xc0440c82ab0d6a 0x25a412d8335116e 0x25431786450c62 0xcfc4448ad70476))) (q (q (w 0x80c4bb40b592ce 0x25bc4b48091016a 0x24f4005896715ae 0x4c017805312be) (w 0xd8c0a340918016 0x8742458a88816b 0x1fcc1598539093a 0x106466940b9867e)) (q (w 0x2e415383ad1eea 0x38402882cf0592 0x14ac30280930406 0x259c56b896912ee) (w 0x222439887550d8e 0x1ac44af893d067e 0x4c005802f0122 0x1d742498a0a805f)))) (q (q (q (w 0x3ac20b83230792 0x87400b83ac8123 0xba40ed80510122 0x1bac468833b0faa) (w 0x22241028335116e 0x24618088c3067e 0x25bc4098969019a 0x24f4026897115ae)) (q (w 0x14c19a88b712ce 0x14e01780130016 0xaec4af82cd04d5 0x1bac182837b0646) (w 0x206413d8adf0e16 0x1ffc19a88b70602 0x1942000c21d0002 0xa7c00b84370472))) (q (q (w 0x13aa049c3ad036a 0xd145068e770746 0x3e6c109875112be 0x874000879d042e) (w 0x76c07180510126 0x25c439886c705d2 0xcec3ea823b0076 0xcd445b833f0fe6)) (q (w 0x3344b48ad712ce 0xbc029893d0d62 0x601e80130016 0xfd2009c6750719) (w 0xda434786910696 0x22641e282310a36 0x25bc409863d167e 0xcdc00989710e9a))))) (q (q (q (q (w 0xc4c1358253060a 0xc7c1f381670856 0xc0446888c3114e 0xcd445b833f0fe6) (w 0x25ac020896b0076 0x2c0008967127a 0x87c19b90208027 0x17402c402f842a)) (q (w 0x1272020c167005e 0xac420684c31f0e 0x22247728c530882 0xeb2029c07b067e) (w 0x25426184571f3e 0x25c402c8c5910c6 0x392c029896f1776 0x178416a839100f6))) (q (q (w 0x25a4020895f0fe2 0x259c49e896b15ae 0x8ec4538b690026 0x40058301067e) (w 0xcfc3f982a28027 0x1760b38b888083 0x2560b3831307ed 0x2b7a05cc6b10025)) (q (w 0xba412d825501c6 0xcfc3f98041053e 0x2b7a06ac335116e 0x174049895f0592) (w 0xb1c363831f0e62 0x134409809080bb 0x38c028805d12de 0x33417481db01aa)))) (q (q (q (w 0xcec3ea831f12e2 0xcd445b833f0fe6 0x25a456b893d12ce 0xc7c06680d4809b) (w 0x1764b4893d12ce 0x1e7456f80170c61 0xba40ed80e300a2 0xcfc444833b0faa)) (q (w 0x18c2028c335116e 0x14415682ab0616 0x2544af82c91cee 0x1343aa805d058e) (w 0x259c49e8ad712d2 0x4c05c833f1112 0xf4000831f0016 0x4e1cb82168003))) (q (q (w 0x59404b404da08e 0x14649e800b0002 0xc6c00c86d9077d 0x6610680fb0372) (w 0xdec19380531ed9 0x206451487f105aa 0x3b2c19a88b70602 0x25a44b38ad712be)) (q (w 0x22f4400852b12c2 0x22dc1a980e31efe 0x40b281db066a 0x144005823b143e) (w 0x39f2029c755127a 0x127429c80330916 0xbc1d982530102 0x14c0b58019057a)))))) (q (q (q (q (q (w 0x25a44b3803b15ae 0x1e5c41d81170a56 0xcd445b835301c6 0x8ec50f81db010e) (w 0x594005893d001e 0x18c2007c0510002 0xaac36a84572122 0x16434288630562)) (q (w 0x232418088a712d6 0x2b5c19c8897066a 0x25c403d896912ce 0x76c4b0800f0d6a) (w 0x8ec50f893d0a56 0x2c000805102ca 0x6347348c388003 0x3e005855d081a))) (q (q (w 0x5aa00cc6b30001 0x45c4af8165001e 0xba42f0852b108e 0xec4b0800b0676) (w 0x6435f896b12d2 0x392a007c93d0002 0x4005800f0d7e 0x11ec0bc8ba2801f)) (q (w 0x435c800e8033 0x15c01b817e801f 0xcec42387d50a3a 0x16ec1d78924805f) (w 0x1a8427485d308ae 0x278a01bc87f1092 0xcec0178847002e 0x287c47581db01c2)))) (q (q (q (w 0x2c4b08cc5006e 0x4545d4401792d6 0x25940548963198a 0x25c401d896b002e) (w 0x71200bc6b912c2 0x8ec411820306ce 0x392c359801680a3 0x3c49e80010016)) (q (w 0x8ba000c0010d7e 0xc640cf80190ed2 0x1404092400f82f2 0x5e07081750f3e) (w 0x13fc3f888a70589 0x5b45dd40198602 0x19c464882ba80a7 0x15e06e82c9059e))) (q (q (w 0xa0a02ec2630565 0x10541a84081811a 0x1f9402e408781c2 0x28341648e7115be) (w 0x2c7c4e6405d8fee 0xf40004091936a 0x4e0098ae08003 0x412a049c269035d)) (q (w 0x4c1c481811c8a 0x86461a401381da 0x4a04ac41b021e 0xe645704097a08e) (w 0x4e009809706be 0x2204bc16707f1 0x258c0e58d890bf2 0x8405940a98002))))) (q (q (q (q (w 0xee2010c1e703ca 0x2abc1ec800900d2 0x2c0cd81d50396 0x33340f340698002) (w 0x13a2066c3110173 0x27a06ac983202a 0x24944b282d50b86 0x2c01d896112be)) (q (w 0x94034803b92d6 0x258c35c800b0c4e 0x27e214855e80d3 0x66c5f0800f0151) (w 0x1fc42ec400f8002 0x1ec135839112d6 0x4c414b81eb01fe 0x2a40e480088153))) (q (q (w 0x376000800b079a 0xc4409980650065 0x58c00780dd0067 0x9cc034800b12c6) (w 0xe74205400f8002 0x75400a8aaf0012 0x189c012803b0016 0x564b186b90016)) (q (w 0xc002831b02ed 0x14c00580150077 0x4cc2af40158d72 0x66c0c983110852) (w 0x339c254877080cb 0x341418d80f1039e 0x19400a83db04e2 0x189c0058963004a)))) (q (q (q (w 0x5600086b900a6 0xca012c0a907b1 0x94c1e080250336 0x5447989630296) (w 0x3e000800b001e 0x1041c882530765 0x1ec06a82d50fe2 0x7540bb8c8103d6)) (q (w 0x2c05c800712d6 0x4139833b14ea 0x2f3a00ac00b0076 0x400a81650336) (w 0x349a00ac33b10d6 0x94c1c88041040e 0x23cc18d83d904d6 0x2c0598efe804b))) (q (q (w 0x1c0bb80050067 0xee000800b004a 0x1044ce81090051 0x81c1c883b304a6) (w 0x5940cd818509ae 0x5447989f50076 0x102032c00b0002 0x14c032406980f6)) (q (w 0x3c39886290d72 0x208403f896080cb 0xedc15c85bb00ff 0xb541c380f90722) (w 0x94c18640a98016 0x257c05481e48167 0x41e6800912d6 0x25ac03f84468153)))))))) (q (q (q (q (q (q (q (w 0x14541c883b70b76 0x33b418d840704d6 0x365c4af867906fa 0x2f84054800507b2) (w 0x3c29f80010016 0x2405681c680ff 0x2a619d885d0002 0x8bc1eb825300d1)) (q (w 0x111c056c39100d3 0x2a44b580d505aa 0xcec11d8a751046 0x3c00583cd00fe) (w 0x1fe000827300ca 0x5600780530029 0x25940e081bf1211 0x2a616a804112c2))) (q (q (w 0x2a412982a10765 0x111c27f8391068a 0xc44712829912be 0xcec11d8a751046) (w 0x5403f81650336 0x14fc000800b04e6 0x2007c065001e 0x52a00ac00b0042)) (q (w 0x52032c3d904a6 0xea00ac001079a 0x56007801500a6 0xeec12980cf2029) (w 0x540cd81850296 0x2c00788f313ea 0xea40d2400f8002 0xb1458240158ba6)))) (q (q (q (w 0xb5422384ff01a6 0xec40f582a500f6 0x2407b896b03aa 0x229c4118001034e) (w 0x1cc4005823b0602 0x2f1435c8629001e 0x8540a1403b8002 0x69c1ec831b00ff)) (q (w 0xec05cc0050153 0x400586b9178a 0x1b54084904e8077 0x104453899d1a4e) (w 0x1064fa88f30602 0x33e0058033034d 0x1c1ec82530081 0x3c3988001019e))) (q (q (w 0x2c35c803b0c52 0xf6403f80248083 0x1ae40208003000a 0x1fc2012c00b0076) (w 0xee4af82d5015a 0x2740f3404192d6 0xf34020800900ff 0xf6204ec0010016)) (q (w 0x3c000804100ee 0x96012809d0016 0xf6414980070065 0x23cc000814b04a6) (w 0x192003c00b004a 0x94003800511e6 0x13a414640078016 0xcec0618a750fe2))))) (q (q (q (q (w 0x66c0c28b7f054a 0x4005800702ca 0x3e35f8007801e 0xc6c1358391004d) (w 0x9600386bb00a6 0x241ec83cd00ed 0x96012800f0002 0x944b5803b0015)) (q (w 0x14c18d40258002 0x162013c6bb034e 0x9c1ec82530d76 0x3c0128003000a) (w 0x3aaa007c0070016 0x405422d40258266 0x7c2d64027930e 0xa5426e87710412))) (q (q (w 0x40c40e983b30e46 0x1fc427f8391068a 0x65c0058e250532 0x66c01280af030a) (w 0x64c35d80530636 0x16443b8401f8002 0xe440e983b3052a 0x29d4013801f040e)) (q (w 0x1aec029831b0676 0x258c0c9818502ca 0x66c0058311004a 0x7e0008007001e) (w 0x1fc44db83a9125d 0x2dfc061802708b6 0x1c0128963003e 0xc440cd818502ca)))) (q (q (q (w 0x1e0058001001e 0x22007c10d0675 0xf4003401f879a 0x9e53b8960800f) (w 0xce4b580bd12bd 0x390a01dc0070016 0x13fc4b54041897e 0x25ac16a806880b3)) (q (w 0x8041c884350012 0xec000800b12be 0x2174024898480cb 0x31b456681f50676) (w 0x435c08b812b12c6 0x2c01d806521aa 0x242a01dc0070002 0x29d449282411ca6))) (q (q (w 0x28ac12040658676 0x19619d8a7500ca 0xb5429a8e25138d 0xc444af806512d6) (w 0x2c01d819b030a 0xdd2003c0070002 0x111c151839104a6 0x1a01dc8230fee)) (q (w 0x2d5c0044007807a 0x2482034c00107b2 0x1de48988ed099a 0x1acc14b86b102dd) (w 0x1ac40ea409d8262 0x2b6005800700d2 0x258c057c1c11219 0xbfc04e80ad0d66)))))) (q (q (q (q (q (w 0x1c000800b00d2 0x7e00f8000813b 0x2a4056c6b1000d 0x27400280030016) (w 0x69a002c0070d6a 0x276005800d1902 0x4cc0c9819b013d 0x25940478968813f)) (q (w 0x21ac047c961124a 0x6140b280ad0676 0x1600080050336 0x116c014856b0245) (w 0x21ac12081d901ea 0x12014c33b14ea 0x2002c0070d6a 0xa1a003c01f0706))) (q (q (w 0x59c6528217208e 0xeac0f2837901f2 0x5ac00083ab0142 0x1c358800512c6) (w 0x400f832505fe 0x333c0f34007800a 0x17e076805e803f 0x1a200fc01f0001)) (q (w 0x22034c0010706 0x24e005836d0126 0x17a050c16b02ad 0x17d40f38f1700c2) (w 0x240e08077014a 0x24c050801f0d66 0xc04439816b0002 0x14003806912c6)))) (q (q (q (w 0x55c35980ae803f 0x258c00f82ff03aa 0x2c003806902d6 0x82003c0050002) (w 0x2c003800300fe 0x418880038002 0x61435880f2800f 0xc0cd833b14ea)) (q (w 0x7e000800719aa 0x25944b085bb0bf9 0x5940b1820d03a2 0x3eaa02fc33b10d6) (w 0x156427688f507d6 0x436c1f783bb0ac2 0x7c4b4805f16fe 0x4cc19d886b19aa))) (q (q (w 0x594002800b013e 0xc0cd8193030a 0xeea00fc0070002 0x2a5c04b405f93ea) (w 0x21f418e8069842e 0x17e712805f00ef 0x1fe22d81c1122d 0x17c03f86b90051)) (q (w 0x7c0b5896316fe 0x5940cd8185000e 0xe00280010006 0x10400440078d76) (w 0x7e86b800d013a 0x2646e78007001e 0xa6000800321ae 0xa601486b50005))))) (q (q (q (q (w 0xa425a86b5001d 0x4003801f1b9e 0x94188400f8006 0xc000800f0336) (w 0xc21a8008801f 0x7dc179401f8002 0xeac0b78ca512c6 0x3c003800b02d6)) (q (w 0x4002801f158e 0x2c00384350172 0xc44003c0030002 0x15ac443401f8002) (w 0x21cc4db892f122e 0x7c860830108b6 0x5940cd818516fe 0x3c0b58963000e))) (q (q (w 0xf400280010006 0x13ac63489068003 0x10944b5400391a6 0x19dc4678260800b) (w 0xd943b6813f071e 0x2b2c6ed8da70726 0xaa003cedf0e32 0x1a6c4b5400f8002)) (q (w 0x257c49e89610016 0x243402b8970803f 0xa6302800a804b 0x1c640f08fad17f5) (w 0x3ca401489608083 0x15e00081e28053 0x243401580ef12c9 0x40dc01490370002)))) (q (q (q (w 0x16ec1dc4029927a 0x385c1c28d6e80bf 0x1fe0cd8e5d0706 0x29d44b88ba912c9) (w 0xf3c1c884471042 0x2ca049c03d164e 0x7ac135829300f6 0xa5c01680978016)) (q (w 0x257c4b582d5007a 0x401486b90016 0x21fc74889248133 0x6145bf897109d2) (w 0x257c00580930132 0x1ae4145896b007a 0x2584000802900fe 0x16e401684328127))) (q (q (w 0x305c1e085eb0336 0x3dac33e8e93179a 0x2e0c76f80070cf6 0x15ac41f8b8e800f) (w 0xf44b1890d0996 0x792016c96b022e 0x2584014802d0336 0x55a016c0930d72)) (q (w 0x1c016895f1dd2 0x1e01480010126 0x29dc21d89e112dd 0x1ae46b982d50996) (w 0x257c005896b007a 0x402003c007159a 0x195c4fa8df50496 0x85c25484a109f6))))))) (q (q (q (q (q (q (w 0x1dbc6af8bb50722 0x15c39080310d06 0xb5401e871900a6 0xb6005800112d6) (w 0x37bc38d8ddd1985 0x37ec294840b0b76 0x397458382270136 0xf4000800b0336)) (q (w 0x15c01e815680af 0x257c003802d12d6 0x79a016c9610052 0x66c5838ebf00c6) (w 0x2c016816280af 0x13a4142402d800e 0x16ec410896114ea 0x3a4c1c88bb50576))) (q (q (w 0xd941088ddb020e 0x1c640298041068a 0xb401e800112be 0x40a443c4093800e) (w 0x243426582d5047e 0xf4049896b12c2 0x2c4af802d12c6 0x394c542402d800e)) (q (w 0x153422b83b91dd6 0x148421e84031066 0x2ecc21d85bb0926 0x14fc2658cc31432) (w 0x29d440c8ae305aa 0x28a440f8b091042 0xa43148961007a 0x2b34003800b12be)))) (q (q (q (w 0x2c0b1896b005a 0x9c4b54007800e 0x2b34003803d122a 0x1e4af800b005a) (w 0x1c0c543822515d5 0xca422788190ac2 0x9e2e0803d05fa 0x1c0c2428fc9099d)) (q (w 0x15c42bb874d08ea 0x236a016c03d0ac2 0xd1c016890f00de 0x24941d48027068a) (w 0x170413388f51c42 0x24344b8896508ba 0xf46df800b12d2 0x1ac402386b300ae))) (q (q (w 0x13a013c9610002 0x217c554882310e6 0x13b46ed85610ae6 0x10437c834506ca) (w 0x15ac0a6402d92c6 0xb4486896712e2 0xf44b183411b7e 0x1acc4af80270d62)) (q (w 0x258401480070002 0xdd46fc8ebe804f 0x15e4221402d8336 0x2584486896f004a) (w 0xc04439881908da 0x13ac1c8802d0062 0x4358800b007a 0x2b34003895f0052))))) (q (q (q (q (w 0x23344df4025804e 0x12342938759065a 0xcc42168cbf0592 0x244275846d0a5a) (w 0x106005830110e6 0x16ec5548135124d 0xbec1ad88190e06 0xe441de404f8576)) (q (w 0x1acc3068971009e 0x257c4b0890d12de 0x24544b18acd000e 0xa4012803d004e) (w 0x1acc17580408053 0x245401e802912de 0x9c566802512c6 0x2a003c95f000e))) (q (q (w 0x96566895f00b2 0x29a013c6bb000d 0x257c514881d13d6 0x1a014c96b159a) (w 0xfcc49240418d7e 0x2c6a027c5bb0b86 0xbdc1c88e351a0a 0x257c16a8965009e)) (q (w 0x6c21785610b06 0x1c38c86f91442 0x188c612896b0016 0x15e00080270082) (w 0x2b3400584ff12bd 0x1c35a896b00ae 0x376c2b088f680af 0x2ed4115801d06ca)))) (q (q (q (w 0xb4c184808b1532 0x14c38c8add0df2 0x9c3118f2912c6 0x15c00080070082) (w 0x15c00580410052 0x7435a8006803b 0x2754642401da06e 0x109c3e184690982)) (q (w 0x3acc081818b1b12 0x340008e5d062e 0x18fc7a782e48053 0x324415b820f117e) (w 0x1fc44538347074e 0x1a141808059069a 0x25ac4b3896912e2 0x2c013895f121a))) (q (q (w 0x104398801d0002 0x20202bc0070d6a 0x25bc4b882e90c06 0x74005800f12ca) (w 0x172037c05712be 0x287c1d181db02ea 0x464141823b09d6 0x259c4b789710236)) (q (w 0x1bc0158965121a 0x2b3400e800b0cca 0x402b804112be 0x25c42bc832080bb) (w 0x1b44b2890d12de 0x10400e805d0c46 0xa0a02ec00100ae 0xd4c173808d01d2)))))) (q (q (q (q (q (w 0x25bc48a897105d2 0x2c02e89631e52 0x24f402b895f003a 0x34753401d807a) (w 0x41ec75340578336 0x15840278c1302ca 0x15c008842f12ca 0x1be40ca84ed0036)) (q (w 0x1ad4311800b0e32 0x144b4404f8002 0xedc38185bb12e2 0x6b486a801b1cb2) (w 0x188c005819b001a 0x9c02780010d6a 0x16003801d0082 0x152c31f8f5300b5))) (q (q (w 0x6ac62c82b71922 0x25a44b5834d0d0a 0x24344b3896512e2 0x1cc418088a711a2) (w 0x1400086b50016 0x74020895f009e 0x1ad40128027000e 0x2592002c03d000e)) (q (w 0x1814793802b017e 0x25840058001121a 0x3ca40244007927a 0x2494015819112c6) (w 0x24342a5853712ca 0x1afc003401d92e2 0x6c57f842e804b 0x374c01486f9094a)))) (q (q (q (w 0xc5c35a82bd1c6a 0x140b586bb0c46 0xf4c10f40278002 0x25ba020c0050016) (w 0x40c2b08967078a 0xbd438180410dea 0x25ac3118317004e 0x40b586bb0d6a)) (q (w 0x9e0128007000a 0x25942e0805b0191 0x15ac2bb89630052 0x188c35a8731003a) (w 0x23444b8890d004a 0x9c00386bb0602 0x102410b40078002 0xdfc015811c803b))) (q (q (w 0xc842dd892512ca 0x2a9c2bc82f30872 0x24344b78971066a 0x40138007127a) (w 0x42c6978bc2800f 0x403f8005057a 0x1c645108b1a804b 0x23a013cc49057a)) (q (w 0x2b8c54382c1027a 0x1afc662824110e6 0x25942e186b30d72 0x41d589250056) (w 0x1aec14581568053 0x106000802b0d62 0x1ac4020802502ad 0x4003802b0d76))))) (q (q (q (q (w 0x258422e8266804b 0x4144b586b50083 0x9c4b8804d11ea 0x25942e1800b06d6) (w 0x41d589250056 0x25bc2bc82f2804f 0x944b48623004e 0xac4b285c30052)) (q (w 0x1c1d58925121a 0x10e2012c0050002 0x5ac4b189710ad6 0xeac492890d004a) (w 0x74a002c005000e 0x12003c13f02ce 0x1a7c6e94005807a 0x220c6ed8eb90726))) (q (q (w 0xf84012c0050002 0x355a013c0050002 0x161c72e8bdf070a 0x28a014c001000a) (w 0x1aec00f404988a6 0x355c5ef401f8d62 0x472e8385000a 0x2b8c04381da809b)) (q (w 0x13e43f8873143e 0x1344f885df11c1 0x15e00280011cba 0x16e2e980cb14d1) (w 0x318c0288a750d01 0x1464b7896112e2 0x4002850d0539 0x14000827680bb)))) (q (q (q (w 0x7e01e801e80df 0x363c80385df17f5 0x402986090e32 0x12642f84087800a) (w 0x3acc0c580c106ba 0x143c78e5d0252 0x25c2046c0010096 0x21c16a80198032)) (q (w 0x2c4b4873112d6 0x2464af86b30c52 0xdcc2c5803902b5 0x258400682cb0036) (w 0x1be4045817d13ce 0x249400a897115ba 0x25a44af80050016 0x400f86230096))) (q (q (w 0x178c71a401592d6 0x19047f3401b84e2 0x229c26a82b70436 0x1a140d5830107c6) (w 0xb5400a801b12e2 0x25a44af873112d6 0x44b3800b003e 0x162c32c8aee802b)) (q (w 0x1400086f91a02 0x258405b852a8037 0x5400d89710d6a 0x258c048862312ce) (w 0x4005895f0056 0xb741ef4015803e 0x1be416980110b0e 0xe6002800115ba))))))))) (q (q (q (q (q (q (q (w 0x25ac000817d11ad 0x25ac16a80190016 0x7c4b4895f0e62 0x6635986290016) (w 0xa6c31f83010435 0xb544b885c10d0a 0x1cc4000896b0072 0x12e4b3800b12ca)) (q (w 0xb4c00886b507bd 0x22e002800115ba 0x59403882e30399 0xcac10b80310162) (w 0x259400280b50d6a 0x1c64b8800106d6 0x246725835512c1 0x23d403889630d6a))) (q (q (w 0x259c005896507aa 0x22c4b486230096 0x25a400c86230096 0x24f400f801512be) (w 0x25ac0628e52802b 0x544af801992de 0x33aa025c6b30016 0xbcc259852b0b76)) (q (w 0x259c0058e4b12c2 0xac55889630096 0x3b2a038c0150002 0x259c5588071083e) (w 0x43aa896f0056 0x3d3a015c0150096 0x13b473b81610826 0xd9c040837f141a)))) (q (q (q (w 0x206408f85bb124a 0x8ec1f7843910ba 0x2ac419d830104de 0x257c4b7897112ce) (w 0x4015806d12c6 0x12c00f800b0c46 0xfc400b402b802a 0x25840ed82e908ba)) (q (w 0x5e19f8a7b1c96 0x186c3d7856f2171 0x12141a7834900fa 0x1ad4022805912d6) (w 0x429f8c25002e 0x25a43aa8623000a 0x229c4b3896512de 0x24200bc00b0602))) (q (q (w 0x5c4b186131d96 0x25944b38c630faa 0x1d544af896912de 0x12c00f800b0002) (w 0x9b200bc02b002a 0xb1c08b80d700e6 0x5c40408a0d05d2 0x12546eb832b124a)) (q (w 0x2ac42ba84c300ba 0xc8406488f50ac2 0x25c44b2805107aa 0xc0411d895f12de) (w 0x4005802b002e 0xf449e8015000a 0x90422b805e802b 0xec424887f0d42))))) (q (q (q (q (w 0x5e26c808505aa 0x2bba00fc12b21a9 0x374c31984a51b1e 0xf7c6af82df0022) (w 0x401c0ca86bf042e 0x2c043871900a6 0xc3a015c001000a 0x1ec01d8971006e)) (q (w 0x140f281e70256 0x75400582d50336 0x7c0d640378016 0x25ac01b800d801a) (w 0x4005819b12be 0x5435c802b000a 0xbfc71280cc803f 0xb540338037800a))) (q (q (w 0x54015801f12be 0x7e4b5800b0d72 0x257c00f80190015 0x2c0cd800c8033) (w 0x62006c0050002 0x257a00cc03d0d66 0x12406d88f305ee 0xe4c1b181df1bea)) (q (w 0x129c58d85bb0722 0x363c2c485d5093e 0x1bc01380250ac2 0x1c6400c80050016) (w 0x3401c401f8002 0x2c00f862302c6 0x5200fc019002a 0x170c12f4025806e)))) (q (q (q (w 0x25944b0892512ce 0xe9403f896b12de 0x23cc00a80050002 0x2312013c00b0032) (w 0x23cc4b7856913ba 0x7c013896313ea 0x25ac00c80250016 0x145ba8096804f)) (q (w 0x9a015c0010316 0x7c01940278d76 0x136422040338016 0x26244c8898d11f2) (w 0x1e4032403791e6 0x94019800d006e 0x5400f8273004e 0xaa00fc0190016))) (q (q (w 0xbfc71280df178a 0x257c4b582d5000a 0x23ba013c00b002a 0x161200bc92b002e) (w 0x16c00b839f0722 0x544b881570016 0x7c01389f512be 0x9e35d801792d6)) (q (w 0x23cc013801f00e9 0x5a00fc00b004a 0x54013801f001a 0x6c008400d807a) (w 0x1ac400640118002 0x1c640ca8010802f 0x46000800b008e 0x23d44b4804112c9)))))) (q (q (q (q (q (w 0xe942c38bdf16fe 0x2c0128005025a 0x6431180110002 0x6e00a800d002e) (w 0x1bd43a685610975 0x7e0cd83a10a52 0x39441d48e2711dd 0x327c381875f051a)) (q (w 0xabc00f804316fe 0xcfc1a28ab514f6 0x144af80030672 0x258c000836b0016) (w 0x188c008801b12e2 0x6400a800d002e 0xc1c1284003804a 0x15840a7818f088a))) (q (q (w 0x196c1578751080a 0xb8c011821706c6 0x840f281e70722 0x440018185073e) (w 0x54002800106d6 0x188c0058025001a 0x16c2001c019002e 0x1dc40e986a30dea)) (q (w 0xb458d8031083a 0x208c4af83dd0722 0x40968c250476 0x188c0058025000a) (w 0x9cc0068019002e 0x2b9411a4011802a 0x260c4c884cd1c4e 0x241200dc98911f2)))) (q (q (q (w 0x52c0d483e905d6 0x208c1ee833f0fe6 0x23a00fc00b0476 0x94c1ba822f02ca) (w 0x208c1ee8391003e 0x258419c823b15d2 0x9cc00889630036 0x5c0058025002a)) (q (w 0x2582008c0190006 0x1b45bf88f501a2 0x443118005074a 0x6401280170006) (w 0x17d200bc001002a 0x6c1ee8391073e 0x208c439801712c6 0xc008823b0602))) (q (q (w 0x9400c80150016 0xe01e800d0d6a 0x40cf8df906e1 0x348c006c00302d6) (w 0x1400581d51cba 0xc0b580010d72 0xaf466380048023 0x5e01880158006)) (q (w 0xc0b580010022 0x2b8c08889608023 0x115436a840d114e 0xddc1248247058e) (w 0x2a5c10b89f10816 0x34bc38f86830d3a 0x42c1da83590666 0x27d4140896b00ae))))) (q (q (q (q (w 0x2d8c0b580010d62 0x14001882d0016 0x394097818a8033 0x1472e800d1d66) (w 0x5ac0008c25057a 0x90c047400d8006 0x258447a8965078e 0xce420e8ae9127a)) (q (w 0x188c0b1800d0062 0x2c5b180110032 0x40b58005105a 0xef400b400d8006) (w 0xaf40b58001001a 0x164400a400d8006 0x21cc002803d105a 0xc00686b50602))) (q (q (w 0x23bc05d82f2801b 0x4601e88f111fa 0xe242c380890119 0x3400180050002) (w 0xe5c0038216802b 0xc000800b1d32 0xd841cd4007800a 0x85a00bc0050006)) (q (w 0xc000819f07fa 0x640a1801c8033 0x40058e99072e 0x1a00cc0050006) (w 0x134c03540078d72 0x25c200dc9f5001a 0x47c4b0896b005e 0x6c03582e90242)))) (q (q (q (w 0xe24009801512c6 0x2d8c35c800d000a 0x1acc00389f50016 0x284c4b040158006) (w 0x39744378009033e 0x1ae40ea8005007a 0x1c4fa800b16c6 0x20a00dc0010d66)) (q (w 0x1a8200ec96313ea 0x406c816846b0362 0x1e2c570833b108e 0x5400d8963003a) (w 0x1acc0038b6313ea 0x153c47040078016 0x1343e1803513e2 0x39742e383850012))) (q (q (w 0x2600280070002 0x5600282ed0005 0x419283fd05d9 0x96200dc003000a) (w 0x25ac4b789671562 0xc1ca834512c2 0xb1c725880a803b 0x59c20483ff04a6)) (q (w 0x2c0008a97002a 0x59400e8003000a 0x1c00b80090036 0xc7454b4009927a) (w 0xc00280091aee 0x362004c019007a 0x249428c85d3009e 0x24f44b088f512ce))))))) (q (q (q (q (w 0x1ac4014897112c6 0xc00283890026 0x2d8c0038597001a 0x4e332800b0012) (w 0x259c5588415101d 0x4c5b1896112d6 0x2c004800f12c6 0xb1c0de4015800e)) (q (w 0x15409f8173042e 0x40b42b4841b021e 0x7e43c58ae12036 0x40078963002a) (w 0x245b1800d000a 0x3e00180130016 0x3a009c0950005 0x12dc4b0400f8d62))) (q (q (w 0xcec423893d002b 0x141c4808d12c6 0x1c3118009001a 0xfa00bc003001e) (w 0x258c18088730026 0x1c311801700da 0x1e006800f0002 0x24003809515c1)) (q (w 0xe5c03440078006 0x2600280031d32 0x2dfc05580bb132d 0x1c0068156801f) (w 0x5e5bf83ba8027 0x4413c852f001d 0x5940528b7f002e 0x1f540048b6303b6)))) (q (q (q (w 0x34003800b0676 0x258a003c003000a 0x211c49e8007002a 0x2400986b30676) (w 0x66c5eb4007807a 0xc0c063400f800a 0xf442db86f70b76 0x3c03080630866)) (q (w 0xef40f38391059a 0xc000800d0336 0xf40068157000e 0x6001800500ee) (w 0x396c06c40078d7e 0x3419d8a75124a 0xc04a800f8012 0x405c2e080d88023))) (q (w 0x2c2419d8a750022 0x140078389067e 0x1c4b8800b0006 0xe01e800d0012) (w 0x186b50001 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573142 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3560,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u48 Z790 48),(R u34 Z1723 34),(R u63 Z2399 63)⟩,⟨⟨Z308,Z3773,Z308,Z308⟩,(R u18 Z1082 18),(R Z1901 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z455,Z3913,Z455,Z455⟩,Z1230,(R Z2089 u33 33),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z645,Z4064,Z645,Z645⟩,Z1481,Z2253,(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z941 u17 17) u27 27),Z1780,Z2525⟩,⟨⟨Z333,Z3816,Z333,Z333⟩,(R u82 Z1121 82),(R u98 Z1943 98),Z2789⟩,⟨⟨Z530,Z3939,Z530,Z530⟩,(R u18 Z1290 18),(R u34 Z2128 34),Z2998⟩,⟨⟨Z665,Z4113,Z665,Z665⟩,Z1510,(R Z2297 u61 61),Z3328⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3682,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z998 82),Z1824,Z2654⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,(R u119 Z1168 119),(R Z2006 u111 111),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z574,Z3969,Z574,Z574⟩,(R u82 Z1332 82),Z2174,(R Z3096 u59 59)⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,Z1535,(R u48 Z2332 48),Z3424⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3726,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1046 u17 17),Z1868,(R Z2697 u114 114)⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2053,Z2920⟩,⟨⟨(R Z616 u80 80),(R (R Z4038 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1439,Z2223,(R Z3201 u61 61)⟩,⟨Z761,(R u63 Z1568 63),Z2364,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3586,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u48 Z796 48),(R u98 Z1739 98),(R u48 Z2450 48)⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u18 Z1089 18),(R u34 Z1910 34),Z2757⟩,⟨⟨(R Z483 u2 2),Z3918,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1242,Z2102,Z2969⟩,⟨⟨Z650,Z4073,Z650,Z650⟩,(R (R Z1496 u95 95) u125 125),Z2265,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z967 u81 81) u91 91),Z1792,Z2594⟩,⟨⟨Z340,Z3827,Z340,Z340⟩,Z1131,(R u98 Z1950 98),(R Z2800 u114 114)⟩,⟨⟨Z542,Z3946,Z542,Z542⟩,(R u18 Z1302 18),(R u34 Z2137 34),(R Z3013 u114 114)⟩,⟨⟨Z674,Z4120,Z674,Z674⟩,Z1516,Z2307,Z3339⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1009 82),(R u98 Z1829 98),Z2665⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,Z1184,Z2018,Z2871⟩,⟨⟨Z594,Z3976,Z594,Z594⟩,Z1407,(R Z2193 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z719 u80 80),Z4163,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1540,Z2339,Z3456⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3738,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,Z1880,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R Z2062 u112 112),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z622,(R (R Z4045 u27 27) u91 91),Z622,Z622⟩,(R Z1444 u91 91),(R u48 Z2229 48),Z3223⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1617,(R Z2376 u112 112),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),Z1752,(R u48 Z2459 48)⟩,⟨⟨Z319,Z3799,Z319,Z319⟩,(R u82 Z1107 82),(R u34 Z1918 34),Z2768⟩,⟨⟨Z498,Z3925,Z498,Z498⟩,(R (R Z1259 u17 17) u27 27),(R Z2111 u97 97),Z2981⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,Z1500,(R Z2272 u112 112),Z3317⟩⟩,⟨⟨⟨Z159,Z3641,Z159,Z159⟩,(R u18 Z972 18),Z1799,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z346,Z3831,Z346,Z346⟩,Z1141,Z1962,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z551,Z3955,Z551,Z551⟩,(R u82 Z1316 82),(R u98 Z2152 98),Z3071⟩,⟨⟨Z695,Z4128,Z695,Z695⟩,Z1526,(R (R Z2323 u111 111) u125 125),Z3380⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3703,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1021,(R u98 Z1840 98),(R Z2673 u50 50)⟩,⟨⟨(R Z400 u80 80),Z3873,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1189,(R u48 Z2025 48),(R Z2880 u55 55)⟩,⟨⟨Z601,(R (R Z4017 u27 27) u91 91),Z601,Z601⟩,Z1413,Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z723 u80 80),Z1546,(R u48 Z2344 48),Z3463⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,Z1069,Z1887,(R u119 Z2727 119)⟩,⟨⟨(R u65 Z440 65),Z3897,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1217,Z2067,Z2946⟩,⟨⟨Z631,(R (R Z4049 u27 27) u91 91),Z631,Z631⟩,Z1455,(R u48 Z2236 48),(R (R Z3227 u125 125) u128 128)⟩,⟨Z780,Z1630,(R Z2381 u112 112),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,Z1765,Z2499⟩,⟨⟨Z328,Z3806,Z328,Z328⟩,(R u82 Z1114 82),(R u98 Z1936 98),Z2781⟩,⟨⟨Z513,Z3934,Z513,Z513⟩,(R (R Z1282 u81 81) u91 91),(R Z2116 u97 97),Z2992⟩,⟨⟨Z659,Z4108,Z659,Z659⟩,Z1504,Z2281,Z3323⟩⟩,⟨⟨⟨Z176,Z3661,Z176,Z176⟩,(R u18 Z983 18),(R u34 Z1810 34),(R Z2644 u123 123)⟩,⟨⟨Z352,Z3842,Z352,Z352⟩,(R Z1154 u55 55),(R Z1983 u55 55),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z562 u91 91),Z3960,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u82 Z1325 82),(R u98 Z2160 98),Z3091⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,Z1530,(R (R Z2328 u111 111) u125 125),Z3397⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1038,Z1854,Z2690⟩,⟨⟨(R Z404 u80 80),Z3877,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1196,(R u48 Z2031 48),(R u119 Z2889 119)⟩,⟨⟨(R Z612 u80 80),Z4030,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1433,(R (R Z2219 u111 111) u123 123),Z3196⟩,⟨Z747,Z1552,Z2354,Z3488⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3761,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1074 u81 81),Z1894,Z2736⟩,⟨⟨(R u65 Z447 65),Z3903,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,Z2077,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z637,Z4059,Z637,Z637⟩,(R Z1471 u61 61),(R u48 Z2242 48),(R u63 Z3246 63)⟩,⟨(R u48 Z786 48),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 (R u48 Z2392 48) 63),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u48 Z792 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2401 63)⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,(R u18 Z1083 18),(R Z1903 u97 97),Z2753⟩,⟨⟨Z460,Z3914,Z460,Z460⟩,Z1231,Z2091,Z2965⟩,⟨⟨Z646,Z4067,Z646,Z646⟩,Z1490,Z2257,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,Z1781,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,Z1126,(R u98 Z1944 98),Z2793⟩,⟨⟨(R Z533 u27 27),Z3940,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3003⟩,⟨⟨Z666,Z4114,Z666,Z666⟩,Z1513,(R Z2299 u61 61),Z3333⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3683,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),(R u98 Z1826 98),Z2655⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,(R u119 Z1171 119),Z2011,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z588,Z3970,Z588,Z588⟩,(R u82 Z1334 82),Z2179,Z3111⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,Z1536,(R u48 Z2333 48),Z3439⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1048 u17 17),Z1872,(R Z2699 u114 114)⟩,⟨⟨(R u1 Z420 1),Z3882,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,Z2056,Z2921⟩,⟨⟨(R Z617 u80 80),(R (R Z4039 u27 27) u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1440,(R u48 Z2224 48),Z3220⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z1569 63),Z2365,Z3496⟩⟩⟩,⟨⟨⟨⟨Z88,Z3589,Z88,Z88⟩,(R u48 Z797 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 Z2456 48)⟩,⟨⟨Z316,Z3791,Z316,Z316⟩,(R u18 Z1094 18),(R u34 Z1911 34),Z2761⟩,⟨⟨Z486,Z3919,Z486,Z486⟩,Z1245,Z2103,Z2972⟩,⟨⟨Z651,Z4074,Z651,Z651⟩,(R (R Z1497 u95 95) u125 125),Z2269,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z969 u81 81) u91 91),(R Z1794 u97 97),Z2598⟩,⟨⟨Z341,Z3828,Z341,Z341⟩,Z1132,Z1955,(R Z2802 u114 114)⟩,⟨⟨Z543,Z3949,Z543,Z543⟩,(R u18 Z1303 18),(R u98 Z2145 98),(R Z3015 u114 114)⟩,⟨⟨Z675,Z4122,Z675,Z675⟩,Z1519,Z2309,Z3341⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3689,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R u98 Z1836 98),Z2666⟩,⟨⟨Z389,Z3863,Z389,Z389⟩,Z1185,(R u48 Z2019 48),Z2872⟩,⟨⟨Z595,Z3977,Z595,Z595⟩,Z1410,(R Z2195 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z720 u80 80),Z4164,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1541,(R u48 Z2341 48),Z3458⟩⟩,⟨⟨⟨Z244,Z3739,Z244,Z244⟩,Z1058,Z1881,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1213,(R Z2063 u112 112),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z625,(R (R Z4046 u27 27) u91 91),Z625,Z625⟩,Z1447,(R u48 Z2230 48),(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z776 u95 95) u111 111),Z1620,(R Z2377 u112 112),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3602,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z907 82),Z1754,(R u48 Z2460 48)⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,(R u82 Z1108 82),(R u34 Z1922 34),(R Z2776 u50 50)⟩,⟨⟨(R Z509 u66 66),Z3928,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1267,(R Z2112 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z656,Z4078,Z656,Z656⟩,Z1501,(R Z2274 u112 112),Z3318⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3644,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z973 18),(R u34 Z1800 34),(R u119 Z2621 119)⟩,⟨⟨Z349,Z3832,Z349,Z349⟩,(R Z1151 u55 55),Z1965,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,(R u82 Z1319 82),(R u98 Z2154 98),Z3085⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,Z1527,(R Z2324 u111 111),Z3385⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3706,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u98 Z1841 98),Z2678⟩,⟨⟨(R Z401 u80 80),Z3874,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1190,(R u48 Z2026 48),(R Z2881 u55 55)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,Z1414,Z2205,(R Z3123 u128 128)⟩,⟨Z724,Z1547,(R u48 Z2345 48),Z3464⟩⟩,⟨⟨⟨Z288,Z3758,Z288,Z288⟩,(R Z1070 u81 81),Z1888,(R u119 Z2729 119)⟩,⟨⟨(R u65 Z441 65),Z3900,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2068,Z2947⟩,⟨⟨Z632,Z4050,Z632,Z632⟩,Z1464,Z2239,(R Z3228 u125 125)⟩,⟨(R u48 Z781 48),Z1631,(R u63 (R u48 Z2385 48) 63),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R Z1770 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z330,Z3808,Z330,Z330⟩,(R u82 Z1115 82),(R u98 Z1937 98),Z2782⟩,⟨⟨Z517,Z3935,Z517,Z517⟩,(R (R Z1285 u81 81) u91 91),(R u34 Z2119 34),Z2994⟩,⟨⟨Z660,Z4109,Z660,Z660⟩,Z1506,Z2283,Z3324⟩⟩,⟨⟨⟨Z184,Z3665,Z184,Z184⟩,(R u18 Z985 18),(R u34 Z1811 34),Z2647⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,(R Z1155 u55 55),(R Z1984 u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z563 u91 91),Z3963,(R Z563 u91 91),(R Z563 u91 91)⟩,(R u82 Z1328 82),(R u98 Z2161 98),(R Z3092 u59 59)⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,Z1532,Z2329,Z3399⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1039,Z1855,Z2691⟩,⟨⟨(R Z405 u80 80),Z3878,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1197,Z2034,(R u119 Z2892 119)⟩,⟨⟨(R Z613 u80 80),Z4032,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1436,(R Z2220 u123 123),(R Z3198 u61 61)⟩,⟨Z748,(R u63 Z1557 63),Z2361,Z3489⟩⟩,⟨⟨⟨Z300,Z3762,Z300,Z300⟩,Z1076,Z1898,(R u119 Z2738 119)⟩,⟨⟨(R u65 Z449 65),Z3906,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,Z2080,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z638,Z4060,Z638,Z638⟩,(R Z1473 u61 61),Z2243,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u48 Z787 48),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2394 63),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z793 48),(R u98 Z1735 98),(R u63 Z2402 63)⟩,⟨⟨Z310,Z3784,Z310,Z310⟩,(R u18 Z1087 18),Z1905,Z2755⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,Z1235,Z2093,Z2966⟩,⟨⟨Z647,Z4068,Z647,Z647⟩,(R Z1494 u95 95),Z2258,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,Z953,Z1789,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,Z1129,(R u98 Z1948 98),Z2794⟩,⟨⟨(R Z536 u27 27),(R (R Z3944 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3004⟩,⟨⟨Z669,Z4118,Z669,Z669⟩,Z1514,(R Z2300 u61 61),Z3335⟩⟩,⟨⟨⟨Z194,Z3684,Z194,Z194⟩,(R u82 Z1007 82),(R u98 Z1827 98),Z2656⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,(R Z1176 u95 95),(R u48 Z2013 48),(R u119 Z2855 119)⟩,⟨⟨Z590,Z3971,Z590,Z590⟩,Z1394,Z2185,Z3113⟩,⟨⟨Z717,Z4161,Z717,Z717⟩,Z1538,Z2335,Z3445⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1051,(R Z1874 u33 33),Z2700⟩,⟨⟨(R u1 Z421 1),Z3883,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1208,(R Z2058 u112 112),Z2922⟩,⟨⟨Z618,(R (R Z4040 u27 27) u91 91),Z618,Z618⟩,(R Z1441 u91 91),Z2227,Z3221⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z1573 63),Z2374,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z894 18),Z1746,(R u48 Z2457 48)⟩,⟨⟨Z317,Z3793,Z317,Z317⟩,(R u18 Z1095 18),(R u34 Z1916 34),Z2762⟩,⟨⟨Z491,(R (R Z3923 u27 27) u91 91),Z491,Z491⟩,Z1254,Z2106,Z2977⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,(R Z1498 u125 125),(R Z2270 u112 112),(R u63 Z3273 63)⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,Z970,(R Z1795 u97 97),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z343,Z3829,Z343,Z343⟩,Z1135,Z1958,(R Z2804 u114 114)⟩,⟨⟨Z545,Z3950,Z545,Z545⟩,(R u18 Z1306 18),(R u98 Z2148 98),(R Z3016 u114 114)⟩,⟨⟨Z680,Z4123,Z680,Z680⟩,Z1520,Z2311,Z3352⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3692,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),(R u98 Z1837 98),(R Z2670 u50 50)⟩,⟨⟨Z391,Z3866,Z391,Z391⟩,Z1186,(R u48 Z2020 48),Z2875⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,Z1411,(R Z2196 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1542,(R u48 Z2342 48),Z3460⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3741,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1063,Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u65 Z434 65),Z3895,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2064,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z628,(R (R Z4047 u27 27) u91 91),Z628,Z628⟩,Z1452,Z2233,(R (R Z3225 u125 125) u128 128)⟩,⟨Z778,Z1628,(R Z2378 u112 112),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3603,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z910 82),Z1763,(R u48 Z2461 48)⟩,⟨⟨Z322,Z3801,Z322,Z322⟩,(R u82 Z1109 82),(R u34 Z1924 34),(R Z2778 u50 50)⟩,⟨⟨(R Z510 u66 66),Z3929,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1268,(R Z2114 u97 97),(R Z2990 u50 50)⟩,⟨⟨Z657,Z4103,Z657,Z657⟩,Z1502,(R Z2275 u112 112),Z3319⟩⟩,⟨⟨⟨Z172,Z3649,Z172,Z172⟩,(R u18 Z974 18),(R u34 Z1801 34),Z2623⟩,⟨⟨Z350,Z3835,Z350,Z350⟩,(R Z1152 u55 55),(R Z1979 u55 55),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R Z559 u91 91),Z3957,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u82 Z1322 82),(R u98 Z2157 98),Z3086⟩,⟨⟨Z703,Z4131,Z703,Z703⟩,Z1528,(R (R Z2325 u111 111) u125 125),Z3388⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1027,Z1850,Z2681⟩,⟨⟨Z402,Z3875,Z402,Z402⟩,Z1191,(R u48 Z2028 48),(R Z2883 u55 55)⟩,⟨⟨Z606,Z4019,Z606,Z606⟩,(R Z1415 u27 27),Z2211,Z3177⟩,⟨Z725,Z1548,Z2348,Z3465⟩⟩,⟨⟨⟨Z293,Z3759,Z293,Z293⟩,(R Z1071 u81 81),Z1892,(R u119 Z2730 119)⟩,⟨⟨(R u65 Z443 65),(R (R Z3901 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2074,Z2948⟩,⟨⟨Z633,Z4053,Z633,Z633⟩,(R Z1469 u61 61),(R u48 Z2240 48),(R Z3229 u128 128)⟩,⟨Z782,Z1643,(R u63 (R u48 Z2388 48) 63),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,Z1777,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,(R u82 Z1119 82),(R u98 Z1938 98),Z2787⟩,⟨⟨Z519,Z3936,Z519,Z519⟩,(R Z1286 u81 81),(R u34 Z2122 34),Z2995⟩,⟨⟨Z663,Z4110,Z663,Z663⟩,Z1507,Z2285,Z3325⟩⟩,⟨⟨⟨Z185,Z3670,Z185,Z185⟩,(R u18 Z986 18),(R u34 Z1813 34),Z2652⟩,⟨⟨Z377,Z3848,Z377,Z377⟩,(R u119 Z1159 119),(R u119 Z1987 119),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z564 u91 91),(R (R Z3964 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u82 Z1329 82),(R u98 Z2163 98),(R Z3093 u59 59)⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,Z1533,(R u48 Z2330 48),Z3417⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,Z1866,Z2693⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,Z1199,Z2041,(R Z2911 u128 128)⟩,⟨⟨(R Z614 u80 80),(R (R Z4034 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1437,(R (R Z2221 u111 111) u123 123),(R Z3199 u61 61)⟩,⟨Z749,(R u63 Z1562 63),Z2362,Z3491⟩⟩,⟨⟨⟨Z302,Z3763,Z302,Z302⟩,(R u18 Z1077 18),(R Z1899 u97 97),(R u119 Z2739 119)⟩,⟨⟨(R u65 Z450 65),Z3908,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,(R Z2086 u33 33),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z639,Z4061,Z639,Z639⟩,Z1478,Z2247,(R u63 Z3265 63)⟩,⟨Z788,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2396 63),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z795 48),(R u98 Z1736 98),(R u48 Z2446 48)⟩,⟨⟨Z314,Z3787,Z314,Z314⟩,(R u18 Z1088 18),(R u34 Z1906 34),Z2756⟩,⟨⟨Z472,Z3917,Z472,Z472⟩,Z1241,Z2096,Z2968⟩,⟨⟨Z648,Z4069,Z648,Z648⟩,(R (R Z1495 u95 95) u125 125),Z2259,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z964 u81 81) u91 91),Z1790,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z336,Z3826,Z336,Z336⟩,Z1130,(R u98 Z1949 98),Z2799⟩,⟨⟨Z539,Z3945,Z539,Z539⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3010⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,Z1515,(R Z2302 u61 61),Z3337⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1008 82),(R u98 Z1828 98),Z2664⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,Z1182,(R u48 Z2016 48),Z2859⟩,⟨⟨Z593,Z3975,Z593,Z593⟩,Z1406,(R Z2191 u59 59),Z3117⟩,⟨⟨(R Z718 u80 80),Z4162,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1539,Z2337,Z3451⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3737,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1052,(R Z1877 u33 33),Z2710⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R Z2061 u112 112),Z2932⟩,⟨⟨Z621,(R (R Z4044 u27 27) u91 91),Z621,Z621⟩,(R Z1442 u91 91),(R u48 Z2228 48),Z3222⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1606,Z2375,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3595,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1751,(R u48 Z2458 48)⟩,⟨⟨Z318,Z3794,Z318,Z318⟩,(R u82 Z1103 82),(R u34 Z1917 34),Z2767⟩,⟨⟨Z497,Z3924,Z497,Z497⟩,(R (R Z1256 u17 17) u27 27),Z2109,Z2978⟩,⟨⟨Z653,Z4076,Z653,Z653⟩,(R (R Z1499 u95 95) u125 125),(R Z2271 u112 112),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨⟨Z146,Z3639,Z146,Z146⟩,(R u18 Z971 18),(R Z1796 u97 97),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,Z1137,Z1959,(R Z2805 u114 114)⟩,⟨⟨Z547,Z3951,Z547,Z547⟩,Z1311,(R u98 Z2151 98),(R Z3017 u114 114)⟩,⟨⟨Z694,Z4127,Z694,Z694⟩,Z1525,Z2320,Z3357⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3697,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u98 Z1839 98),(R Z2671 u50 50)⟩,⟨⟨Z395,Z3868,Z395,Z395⟩,Z1187,Z2021,Z2878⟩,⟨⟨Z600,Z3980,Z600,Z600⟩,Z1412,Z2198,(R Z3121 u123 123)⟩,⟨Z722,Z1545,(R u48 Z2343 48),Z3462⟩⟩,⟨⟨⟨Z275,Z3745,Z275,Z275⟩,Z1064,Z1886,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u65 Z437 65),Z3896,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,Z2065,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z630,(R (R Z4048 u27 27) u91 91),Z630,Z630⟩,Z1453,(R u48 Z2235 48),(R (R Z3226 u125 125) u128 128)⟩,⟨Z779,Z1629,(R Z2379 u112 112),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1764,Z2488⟩,⟨⟨Z323,Z3803,Z323,Z323⟩,(R u82 Z1113 82),(R u98 Z1932 98),(R Z2779 u50 50)⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,Z1280,(R Z2115 u97 97),(R Z2991 u50 50)⟩,⟨⟨Z658,Z4104,Z658,Z658⟩,Z1503,Z2276,Z3321⟩⟩,⟨⟨⟨Z173,Z3652,Z173,Z173⟩,(R u18 Z981 18),(R u34 Z1802 34),(R u119 Z2632 119)⟩,⟨⟨Z351,Z3837,Z351,Z351⟩,(R Z1153 u55 55),(R Z1982 u55 55),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R Z561 u91 91),Z3959,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u82 Z1323 82),(R u98 Z2158 98),Z3087⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,Z1529,(R (R Z2326 u111 111) u125 125),Z3392⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z1852,Z2682⟩,⟨⟨(R Z403 u80 80),Z3876,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1192,(R u48 Z2029 48),(R Z2884 u55 55)⟩,⟨⟨Z607,Z4022,Z607,Z607⟩,Z1432,(R (R Z2217 u111 111) u123 123),Z3194⟩,⟨Z735,Z1551,Z2349,Z3467⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3760,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1072 u81 81),Z1893,Z2733⟩,⟨⟨(R u65 Z446 65),Z3902,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,Z2076,Z2958⟩,⟨⟨Z634,Z4055,Z634,Z634⟩,(R Z1470 u61 61),(R u48 Z2241 48),(R u63 Z3236 63)⟩,⟨(R u48 Z784 48),(R (R Z1654 u95 95) u128 128),(R u63 (R u48 Z2390 48) 63),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z938 u17 17) u27 27),Z1779,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨Z332,Z3813,Z332,Z332⟩,(R u82 Z1120 82),(R u98 Z1942 98),Z2788⟩,⟨⟨Z525,Z3938,Z525,Z525⟩,Z1288,(R u34 Z2125 34),Z2997⟩,⟨⟨Z664,Z4112,Z664,Z664⟩,Z1509,Z2294,Z3327⟩⟩,⟨⟨⟨Z186,Z3680,Z186,Z186⟩,(R u82 Z997 82),(R u34 Z1814 34),Z2653⟩,⟨⟨Z378,Z3849,Z378,Z378⟩,Z1161,Z1997,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,(R u82 Z1331 82),Z2170,(R Z3094 u59 59)⟩,⟨⟨Z714,Z4157,Z714,Z714⟩,Z1534,(R u48 Z2331 48),Z3422⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3724,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1044 u17 17),Z1867,(R Z2696 u114 114)⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,Z2044,Z2912⟩,⟨⟨Z615,(R (R Z4035 u27 27) u91 91),Z615,Z615⟩,Z1438,(R (R Z2222 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨Z750,(R u63 Z1563 63),Z2363,Z3493⟩⟩,⟨⟨⟨Z307,Z3764,Z307,Z307⟩,(R u18 Z1081 18),(R Z1900 u97 97),Z2745⟩,⟨⟨(R u65 Z452 65),Z3912,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1228,(R Z2088 u33 33),(R Z2963 u125 125)⟩,⟨⟨Z643,Z4063,Z643,Z643⟩,Z1479,Z2252,(R u63 Z3266 63)⟩,⟨Z789,(R (R Z1658 u80 80) u128 128),(R u63 Z2398 63),Z3559⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
