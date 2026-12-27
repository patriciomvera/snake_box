import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2573951 : Store4 := (node (node (node (node (node (lf 155659) (lf 1360113478899384334) (lf 1777753) (lf 3350935)) (node (lf 3422773267) (lf 66524816023607) (lf 1843297) (lf 3219847)) (node (lf 17044376608787) (lf 1745097) (lf 130307900154029) (lf 105565330604086)) (node (lf 1008911880453079196) (lf 14027448519) (lf 136905641107641) (lf 138555109113976))) (node (node (lf 11208351879) (lf 132504104607913) (lf 119311441764505) (lf 3440975)) (node (lf 1237015) (lf 106115288703129) (lf 16242229475) (lf 1917034)) (node (lf 102815008776331) (lf 963883583378350214) (lf 1080992568866095278) (lf 131953878499386)) (node (lf 96218610196615) (lf 8855446076609906966728) (lf 1711436585663037532) (lf 96218610196615))) (node (node (lf 9597722763) (lf 1089971177462849682) (lf 9150562459341049888920) (lf 3473761)) (node (lf 118208171548823) (lf 12550824091) (lf 66528037642343) (lf 133051108442136)) (node (lf 1288047087694594062) (lf 15638012041) (lf 7718199347) (lf 128656685744206)) (node (lf 15637749927) (lf 1089988771796639890) (lf 3424537) (lf 15637749927))) (node (node (lf 43433863667727) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3375473)) (node (lf 7896026205551422750854) (lf 16980123805) (lf 7315742795) (lf 100066161770526)) (node (lf 35736342732825) (lf 7315497035) (lf 136905641320661) (lf 136354475212896)) (node (lf 837765199746654346) (lf 14832803989) (lf 3326247) (lf 837765199746654346)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 66526963769431) (lf 3506497)) (node (lf 14161191059) (lf 66524816023605) (lf 1585320401054597152) (lf 3383707)) (node (lf 32437673615371) (lf 47834058006599) (lf 1135037413930401964) (lf 126456051843126)) (node (lf 1417385) (lf 1712209) (lf 1121530463204868280) (lf 1417385))) (node (node (lf 13356032135) (lf 1466419) (lf 136903762043081) (lf 3293523)) (node (lf 47830836387863) (lf 136902151184537) (lf 1612345848116297766) (lf 2064508)) (node (lf 12550627467) (lf 5973352521) (lf 1657386792527724592) (lf 113262583201856)) (node (lf 100617059360903) (lf 1080987069898653896) (lf 139104597410012) (lf 100617059360903))) (node (node (lf 11476885643) (lf 7852204085) (lf 14161633435) (lf 3162467)) (node (lf 100615985488019) (lf 12953542837) (lf 136905372803303) (lf 100066027552796)) (node (lf 88521357582479) (lf 1486246156249423882) (lf 134706483585203) (lf 138552290541646)) (node (lf 12416524425) (lf 6241853525) (lf 3440927) (lf 12416524425))) (node (node (lf 96217938911367) (lf 101717107957911) (lf 15101304989) (lf 3539313)) (node (lf 101715094462613) (lf 1135012671294636188) (lf 130307900137643) (lf 117658348077086)) (node (lf 88521357631641) (lf 14027432139) (lf 139104933028053) (lf 133056342933606)) (node (lf 3288703019) (lf 1540279456911474710) (lf 3440943) (lf 3288703019)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 66526963769429) (lf 3195205)) (node (lf 12013756563) (lf 101717107974297) (lf 123709823844512) (lf 1425454)) (node (lf 10671595675) (lf 118211393167559) (lf 1974479) (lf 136351656640566)) (node (lf 1368103) (lf 62128917192783) (lf 1024059) (lf 1368103))) (node (node (lf 109962438189190) (lf 102816619602099) (lf 123709622493337) (lf 3473751)) (node (lf 47830836371463) (lf 9150449853405433594008) (lf 128108608643271) (lf 102264782405656)) (node (lf 121506572230805) (lf 14564270279) (lf 132507057660081) (lf 128655746220096)) (node (lf 1035923583082487942) (lf 1522279351851835410) (lf 3285391) (lf 1035923583082487942))) (node (node (lf 112710479093899) (lf 12148170901) (lf 14765605018) (lf 3359079)) (node (lf 118208171532423) (lf 16980074677) (lf 136905372803273) (lf 117658213859356)) (node (lf 87421510402190) (lf 13758980235) (lf 134156727763122) (lf 131955757547606)) (node (lf 1400875) (lf 14564368595) (lf 3178789) (lf 1400875))) (node (node (lf 927837191354310794) (lf 101167352135830) (lf 14832738461) (lf 3252619)) (node (lf 101715094462601) (lf 175926222913568) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 123705863954585) (lf 15906513101) (lf 1135043461982617780) (lf 133056611369066)) (node (lf 1450157) (lf 119311441748119) (lf 3277107) (lf 1450157)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 66526963769369) (lf 3211591)) (node (lf 46731190542357) (lf 136902151184567) (lf 1859683) (lf 1687630)) (node (lf 10537361547) (lf 127008023109831) (lf 1925295) (lf 117660227125306)) (node (lf 10846928735012546469894) (lf 123709085573321) (lf 1702428836518248506) (lf 10846928735012546469894))) (node (node (lf 2885804043) (lf 133603213631667) (lf 136904298930329) (lf 3244381)) (node (lf 100615582834835) (lf 3959840811) (lf 15504007335) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 7852679251) (lf 138551351017536)) (node (lf 7046832169) (lf 16309215443) (lf 3449251) (lf 7046832169))) (node (node (lf 43433863536651) (lf 16443187381) (lf 68725987057749) (lf 3539303)) (node (lf 7895918115861830975622) (lf 12953493661) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 53328528793629) (lf 1053955576194228362) (lf 68727597867123) (lf 126458870415456)) (node (lf 129205167038635) (lf 14832836821) (lf 3309861) (lf 129205167038635))) (node (node (lf 5570207763) (lf 35737953558581) (lf 139103322218701) (lf 3473785)) (node (lf 7969822186296669536392) (lf 106115221553312) (lf 68727060930605) (lf 105564793733166)) (node (lf 123708011454621) (lf 1504246261309063238) (lf 1693419988130267192) (lf 136355548954736)) (node (lf 1433647) (lf 118761685926038) (lf 3424567) (lf 1433647))))) (node (node (node (node (lf 141838208024582) (lf 1360112928808026126) (lf 53332287348821) (lf 3375425)) (node (lf 10134659219) (lf 31339772715033) (lf 1585320401323098192) (lf 3244411)) (node (lf 17044376608779) (lf 1745101) (lf 139104396091597) (lf 113261912113206)) (node (lf 1008911880453062808) (lf 13893198023) (lf 136905574121688) (lf 1008911880453062808))) (node (node (lf 13355835527) (lf 1080961229026328744) (lf 123709622509769) (lf 3457359)) (node (lf 17044108140563) (lf 136902151184565) (lf 16242262243) (lf 1966192)) (node (lf 10671579275) (lf 1035941177416278150) (lf 1974385) (lf 133053390143546)) (node (lf 100616656707719) (lf 1080978823360118984) (lf 16980549869) (lf 100616656707719))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 9150593986187708924056) (lf 3490145)) (node (lf 100615582834823) (lf 12550758555) (lf 62129454243881) (lf 136349643374616)) (node (lf 1288047087694561294) (lf 8560262142083443769480) (lf 63228563054643) (lf 131955220676686)) (node (lf 12416589993) (lf 5973385299) (lf 3490073) (lf 12416589993))) (node (node (lf 96217938911371) (lf 1396146674501828630) (lf 15101305045) (lf 3457393)) (node (lf 1253401) (lf 16979959965) (lf 15906726115) (lf 102265185058846)) (node (lf 53328528777241) (lf 6241787981) (lf 136905641320629) (lf 138553498501216)) (node (lf 1053937981860438154) (lf 1761367) (lf 3162411) (lf 1053937981860438154)))) (node (node (node (lf 9799024774) (lf 1450033) (lf 53332287348761) (lf 3522881)) (node (lf 10403111059) (lf 66524816023593) (lf 123709890961617) (lf 1245208)) (node (lf 87421711769747) (lf 56630687899719) (lf 1135039063399170220) (lf 128655075131446)) (node (lf 1482921) (lf 53331750412365) (lf 136904768684216) (lf 1482921))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 119311441666201) (lf 3342675)) (node (lf 47832447000599) (lf 136901614182553) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 7047159881) (lf 1657386792259289136) (lf 117660629778496)) (node (lf 127005875364007) (lf 1728595) (lf 3162371) (lf 127005875364007))) (node (node (lf 13624369291) (lf 7852171285) (lf 14765670602) (lf 3228003)) (node (lf 118208171532435) (lf 12953542829) (lf 136904835915977) (lf 102265050841116)) (node (lf 87971601793174) (lf 13893214411) (lf 133605898215603) (lf 123159664394326)) (node (lf 15637881001) (lf 7852466261) (lf 3473695) (lf 15637881001))) (node (node (lf 113810124955783) (lf 100617327796375) (lf 16980353237) (lf 3277173)) (node (lf 119307280507029) (lf 1581121) (lf 15772442827) (lf 123155906297886)) (node (lf 106113677910173) (lf 14832738507) (lf 139104933028021) (lf 136354877866086)) (node (lf 7315234859) (lf 1540279456911376406) (lf 3457327) (lf 7315234859)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 53332287332377) (lf 3227973)) (node (lf 14161240211) (lf 136901614297269) (lf 123709823778976) (lf 1490998)) (node (lf 102814874558611) (lf 113812943986823) (lf 1974447) (lf 138550679928886)) (node (lf 30239724216359) (lf 62128917192781) (lf 942187) (lf 30239724216359))) (node (node (lf 109962438312073) (lf 133602945179827) (lf 136903762026649) (lf 3490135)) (node (lf 47832447049751) (lf 9150418326558640242840) (lf 15638257863) (lf 105563317338136)) (node (lf 14832345243) (lf 15638012103) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 1035927981128999046) (lf 14430150867) (lf 3293443) (lf 1035927981128999046))) (node (node (lf 112161729912970) (lf 16443154611) (lf 120960373571738) (lf 3424615)) (node (lf 118209782210711) (lf 12550774941) (lf 136905372803241) (lf 123155772080156)) (node (lf 1318945) (lf 15772278987) (lf 1099011914909499570) (lf 133055269191766)) (node (lf 58827831894059) (lf 14832804051) (lf 3195173) (lf 58827831894059))) (node (node (lf 927837191354310790) (lf 101167352037526) (lf 16980353181) (lf 3375481)) (node (lf 119309428072601) (lf 1441187618644951072) (lf 1941613) (lf 133051511095326)) (node (lf 123708011454623) (lf 14027432077) (lf 2039929) (lf 136355146301546)) (node (lf 15906250925) (lf 119311441649815) (lf 3309875) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 106114751783081) (lf 103972048137830297449857048) (lf 3162443)) (node (lf 117108525703317) (lf 101717107875993) (lf 194621209395299) (lf 1753174)) (node (lf 12550643867) (lf 118211393151111) (lf 1892559) (lf 123157785346106)) (node (lf 10847144907794660253702) (lf 132506252353743) (lf 2072701) (lf 10847144907794660253702))) (node (node (lf 5033287691) (lf 133602945163411) (lf 136903761928345) (lf 3318163)) (node (lf 118207768879251) (lf 3959840795) (lf 15503777959) (lf 126454038577176)) (node (lf 1302559) (lf 14027399305) (lf 7852679219) (lf 117661569302606)) (node (lf 11879653543) (lf 14430134419) (lf 3482023) (lf 11879653543))) (node (node (lf 25840603750407) (lf 1482901) (lf 53332555767837) (lf 3211625)) (node (lf 7896026205551489900690) (lf 16980123829) (lf 1117024664621220008) (lf 133051376877596)) (node (lf 35736342749209) (lf 1679437) (lf 13724918087124272185396) (lf 128657893703776)) (node (lf 102816082649227) (lf 16443449557) (lf 3326245) (lf 102816082649227))) (node (node (lf 1812127763) (lf 31339772813337) (lf 123709890863261) (lf 3506553)) (node (lf 7969822190145161576584) (lf 696397) (lf 13429788191944845393964) (lf 113261375242286)) (node (lf 123708011454617) (lf 1504246261309063182) (lf 1693419988130136120) (lf 138554572243056)) (node (lf 26941189316623) (lf 972895731106496662) (lf 3473719) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 11879702699) (lf 66526426882133) (lf 3440961)) (node (lf 10403094675) (lf 66524279136281) (lf 1585320401323098144) (lf 3342715)) (node (lf 32437673631771) (lf 14228750536) (lf 139104396091565) (lf 117659958689846)) (node (lf 434217) (lf 13893165199) (lf 136905574121656) (lf 434217))) (node (node (lf 11208417415) (lf 1080969475564880044) (lf 136904298930391) (lf 3490127)) (node (lf 17044108140551) (lf 106115288604825) (lf 1892455) (lf 1982578)) (node (lf 12550660251) (lf 1035945575462789254) (lf 1657386792527921232) (lf 136351925076026)) (node (lf 127005875314855) (lf 1080987069898670284) (lf 16980549853) (lf 127005875314855))) (node (node (lf 11476787339) (lf 3825639475) (lf 14832787659) (lf 3514795)) (node (lf 118207768879239) (lf 102816351084699) (lf 66528037642313) (lf 138548666662936)) (node (lf 1288046537603203086) (lf 1663051) (lf 134706483716307) (lf 133054732320846)) (node (lf 11879653513) (lf 6241820755) (lf 3522841) (lf 11879653513))) (node (node (lf 113810124955787) (lf 1396146674501730326) (lf 15101305037) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 864793395117523100) (lf 15906726091) (lf 105563719991326)) (node (lf 53330676293661) (lf 7315529805) (lf 139104664576213) (lf 128658296356966)) (node (lf 1053944578930204810) (lf 48934106488855) (lf 3244331) (lf 1053944578930204810)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 66526426882121) (lf 3547567)) (node (lf 12013723795) (lf 66524816023577) (lf 123709890961569) (lf 1277980)) (node (lf 87421711769739) (lf 56630687948871) (lf 1974507) (lf 131953610063926)) (node (lf 1482925) (lf 62127843434573) (lf 1024115) (lf 1482925))) (node (node (lf 92919001325703) (lf 32439284424723) (lf 136903762043033) (lf 3359063)) (node (lf 47830836371475) (lf 7084382990303170461848) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 10805813403) (lf 7047028745) (lf 16175177937) (lf 123158187999296)) (node (lf 127005875298439) (lf 47834460741651) (lf 3187075) (lf 127005875298439))) (node (node (lf 13624500363) (lf 12416622771) (lf 120960373571738) (lf 3309923)) (node (lf 118209782145171) (lf 12953542813) (lf 136904835915945) (lf 105563585773596)) (node (lf 87971601793166) (lf 113813212455051) (lf 134156727894226) (lf 126458199326806)) (node (lf 15637749897) (lf 7852499029) (lf 3490079) (lf 15637749897))) (node (node (lf 113811198828687) (lf 828762948696850582) (lf 14832803997) (lf 3309941)) (node (lf 101715631349911) (lf 175926222979120) (lf 15772442795) (lf 126454441230366)) (node (lf 123705863954589) (lf 15906480331) (lf 1117027414004367540) (lf 138553901154406)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3506479) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 66526963769417) (lf 3293509)) (node (lf 14161436819) (lf 106115288719529) (lf 123709555343520) (lf 1523770)) (node (lf 10537361555) (lf 127008023060679) (lf 1925351) (lf 105565599039546)) (node (lf 56628003282983) (lf 62128917192777) (lf 942139) (lf 56628003282983))) (node (node (lf 1138699) (lf 133603213615283) (lf 136904298930377) (lf 3539287)) (node (lf 47832446984199) (lf 9150449853405433495704) (lf 15638257831) (lf 113259898847256)) (node (lf 14832378013) (lf 13490512009) (lf 1990771) (lf 133053792796736)) (node (lf 3288670247) (lf 133605092925651) (lf 3326211) (lf 3288670247))) (node (node (lf 1171471) (lf 1515701) (lf 14094516378) (lf 3457383)) (node (lf 118209782145159) (lf 16980074669) (lf 136904835670185) (lf 126454307012636)) (node (lf 18144022470681) (lf 13893197963) (lf 133605831098546) (lf 136353804124246)) (node (lf 10994736881380184383498) (lf 16443416787) (lf 3227941) (lf 10994736881380184383498))) (node (node (lf 1812111379) (lf 100617260679318) (lf 139103322218709) (lf 3424633)) (node (lf 6789122479188201341064) (lf 12953526449) (lf 68727060930667) (lf 136350046027806)) (node (lf 106113677893785) (lf 15906611405) (lf 66527500640313) (lf 138554169589866)) (node (lf 1417357) (lf 118211661586583) (lf 3326259) (lf 1417357)))) (node (node (node (lf 11208302727) (lf 132504104607919) (lf 123709622509781) (lf 3342667)) (node (lf 954862087250813074) (lf 136901614297257) (lf 133606435250403) (lf 1835104)) (node (lf 102815008776339) (lf 127008023044231) (lf 1892527) (lf 126456320278586)) (node (lf 10847144912192706764806) (lf 132506252353741) (lf 8389566557) (lf 10847144912192706764806))) (node (node (lf 2885902347) (lf 133603213598867) (lf 9150593986187843240136) (lf 3375457)) (node (lf 87421443301511) (lf 3959775259) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 17044242358287) (lf 15638143177) (lf 64329148424243) (lf 123159127523406)) (node (lf 12416524455) (lf 133605092909203) (lf 3514795) (lf 12416524455))) (node (node (lf 43432789794823) (lf 2007221) (lf 68725987057741) (lf 3244397)) (node (lf 7896026202252887867526) (lf 12953428125) (lf 1925227) (lf 136349911810076)) (node (lf 53328528793625) (lf 5436448843) (lf 13724936101522781667380) (lf 131956428636256)) (node (lf 129205167055019) (lf 14564368533) (lf 3211559) (lf 129205167055019))) (node (node (lf 3422740499) (lf 35737953558569) (lf 139103322218653) (lf 3539321)) (node (lf 7969822190145161560200) (lf 178126521466952) (lf 139104396091627) (lf 117659421818926)) (node (lf 864779649745649816) (lf 1504246261309030414) (lf 1693419987324829752) (lf 136355683172466)) (node (lf 1360113478899417126) (lf 118761685827734) (lf 3506487) (lf 1360113478899417126))))) (node (node (node (node (lf 1204359) (lf 96218744414351) (lf 53332287348809) (lf 3473729)) (node (lf 12013707411) (lf 35737953542169) (lf 1585320401323032608) (lf 3375485)) (node (lf 32437673615379) (lf 1630279) (lf 1080994218401956012) (lf 123157516910646)) (node (lf 160532187676712) (lf 936862535504150670) (lf 136905573990584) (lf 160532187676712))) (node (node (lf 13355901063) (lf 1080969475564880040) (lf 123709622509721) (lf 3539279)) (node (lf 30238650343447) (lf 136902151184553) (lf 1612345848116297798) (lf 2031736)) (node (lf 12550627475) (lf 1646665) (lf 1657386792527921200) (lf 138550948364346)) (node (lf 127004935774343) (lf 1080987069898670280) (lf 16980484317) (lf 127004935774343))) (node (node (lf 13624270987) (lf 7852171315) (lf 14832787611) (lf 3539297)) (node (lf 118209782161559) (lf 102816283967642) (lf 13282160193960348811304) (lf 86871887822876)) (node (lf 88521357615255) (lf 58829174300683) (lf 134706483716275) (lf 136353267253326)) (node (lf 15637815465) (lf 7852433491) (lf 3359007) (lf 15637815465))) (node (node (lf 113811198697611) (lf 1396146124410372118) (lf 16980386013) (lf 3506545)) (node (lf 84628054252200188107210760) (lf 1135009372759752860) (lf 130307900334283) (lf 113260301500446)) (node (lf 53330676293657) (lf 7315628109) (lf 139104664576181) (lf 131956831289446)) (node (lf 1417261) (lf 1540279456911474758) (lf 3359023) (lf 1417261)))) (node (node (node (lf 1543626759) (lf 62125695688749) (lf 66526426882073) (lf 3178821)) (node (lf 14161207443) (lf 106115288719541) (lf 123709823844560) (lf 1294366)) (node (lf 102815008792731) (lf 12027736550504451858438) (lf 1974503) (lf 133053121708086)) (node (lf 12081004712) (lf 53331750412361) (lf 1024107) (lf 12081004712))) (node (node (lf 110512261243017) (lf 11289920815357093109778) (lf 136904298930389) (lf 3424599)) (node (lf 47832446984211) (lf 9150449853405433594024) (lf 15638257891) (lf 100065759117336)) (node (lf 121506840682651) (lf 14027399367) (lf 16175145169) (lf 126456722931776)) (node (lf 1035927981531660455) (lf 63227757748243) (lf 3195139) (lf 1035927981531660455))) (node (node (lf 7453250302387237781643) (lf 1482931) (lf 14765670554) (lf 3342691)) (node (lf 100615985488007) (lf 16980123835) (lf 128108608430249) (lf 113260167282716)) (node (lf 87971601760398) (lf 15772262603) (lf 134156727894194) (lf 128657222615126)) (node (lf 8560118009301034123400) (lf 7852433429) (lf 3522847) (lf 8560118009301034123400))) (node (node (lf 927837190347636870) (lf 101167352135846) (lf 16980353229) (lf 3342709)) (node (lf 119307817394327) (lf 175926222979104) (lf 15772246187) (lf 128653464518686)) (node (lf 106113677910169) (lf 14832771277) (lf 1135041812513849524) (lf 131957099724906)) (node (lf 1417387) (lf 119311441748167) (lf 3522863) (lf 1417387)))) (node (node (node (lf 4765048839) (lf 62126769446957) (lf 53332287234073) (lf 3342661)) (node (lf 29139004497941) (lf 106115288719513) (lf 1013430876934635680) (lf 1572928)) (node (lf 102814874558603) (lf 118210990497927) (lf 1925327) (lf 113262180548666)) (node (lf 56628540203047) (lf 123709085573325) (lf 876603) (lf 56628540203047))) (node (node (lf 1812062219) (lf 102816619585683) (lf 123709622395033) (lf 3293529)) (node (lf 87421443301523) (lf 1531963) (lf 15504007367) (lf 117657945423896)) (node (lf 14832345237) (lf 14564335817) (lf 7852679267) (lf 136352327729216)) (node (lf 3825606697) (lf 16309199059) (lf 3350935) (lf 3825606697))) (node (node (lf 25840603750411) (lf 12416622741) (lf 1810525) (lf 3506535)) (node (lf 6715326495144419672198) (lf 16980074653) (lf 1117024664621465800) (lf 128653330300956)) (node (lf 35736342749213) (lf 15772246155) (lf 2007157) (lf 138552827412566)) (node (lf 102816082665643) (lf 14295916693) (lf 3260709) (lf 102816082665643))) (node (node (lf 3422724115) (lf 1515577) (lf 123709890928797) (lf 3449251)) (node (lf 7969714099905612644488) (lf 12953526433) (lf 68727060930637) (lf 138549069316126)) (node (lf 123705863938201) (lf 1695823) (lf 1693419988130267224) (lf 133057014022256)) (node (lf 1941677) (lf 118761685926086) (lf 3359031) (lf 1941677)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 136903762043093) (lf 3359055)) (node (lf 954862087519248530) (lf 136901614297241) (lf 15705358563) (lf 1884262)) (node (lf 10671579283) (lf 1035945575865450695) (lf 1695919) (lf 128655343566906)) (node (lf 100617059377319) (lf 132506252353737) (lf 8389501021) (lf 100617059377319))) (node (node (lf 5033385995) (lf 837769598330101906) (lf 8265118743802991411352) (lf 3440993)) (node (lf 100615985504407) (lf 12550824107) (lf 1908841) (lf 131951596797976)) (node (lf 1288047087694594070) (lf 14564270217) (lf 7718330419) (lf 126457662455886)) (node (lf 11342766217) (lf 16309182611) (lf 3547567) (lf 11342766217))) (node (node (lf 43433863536647) (lf 1499191) (lf 68725987057693) (lf 3285391)) (node (lf 7896026205551489900678) (lf 16980123821) (lf 7315742819) (lf 138548935098396)) (node (lf 53330676293663) (lf 6241755211) (lf 139104933028083) (lf 133055940280416)) (node (lf 129205167022219) (lf 16443482325) (lf 3309863) (lf 129205167022219))) (node (node (lf 5570224147) (lf 35737953558553) (lf 9298167940976408625308) (lf 3187075)) (node (lf 1269787) (lf 1679561) (lf 139104127639757) (lf 102266795671606)) (node (lf 1008894837821505688) (lf 1504245711217672206) (lf 136905641238745) (lf 138554706460786)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3522871) (lf 1360113478899417102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a443c1c2150d2d 0x1e1e1c883788f0b 0x14aa3c4c3370609 0x1a24328478b8f0a) (w 0x171a3c7c6030f1b 0x1e4630185c78d12 0x19dc2f44793827e 0x1d823cac6530bd3)) (q (w 0x1aea3cbc7590982 0x1e6e26087998832 0x1afa3cec6890c05 0x1e7e3bc875d0832) (w 0x19542bc85bb0cf1 0x182e2df860a8cf3 0x17223d0c4190d15 0x1d623d1c6530cee))) (q (q (w 0x18223ccc76b0f32 0x1e962e682f30b7a 0x18143d3c6770ce9 0x1eae21583048f53) (w 0x19ca3d6c6890bcd 0x19dc31f47af8b8e 0x1ece24487b18cea 0x57c24447b58af6)) (q (w 0x1ee626085768f6f 0x50c3ddc5c70c79 0x1efe34486728f7b 0x19d62dc86750af5) (w 0x19ca3e0c6890c79 0x1ea417947c38f1a 0x16ec32a47c58af6 0x179e3ce85e68f8f)))) (q (q (q (w 0x112a3cec7bf0bed 0x19e425447bf86a6 0x1f2619c84da8cf3 0x1e223e5c0470015) (w 0x1a2433047cd86d2 0x1f4611d82708f9f 0x19722e7c5bf0b9d 0xbf427d86130ce2)) (q (w 0x1f560cb81fc8fa7 0x172a3ebc21505e5 0xff23ecc5eb0cca 0x13043c547db818a) (w 0x1f760af869c8f17 0xbcc24485750a55 0x15d6301863d0cc2 0x5423efc23d0015))) (q (q (w 0xa0413047e181a6 0x1f9612c85708fc7 0x1f9e197833707f9 0x1ce23f4c24d047d) (w 0x1b5a3f5c72d08ce 0x1f323f6c6cf06a6 0x113c248849307a2 0x10b42c547ef88a2)) (q (w 0x1fce2af85508fe3 0x1fd617887910285 0x12523fbc2a1031d 0x3040a747f9886e) (w 0x1ff6060814a8ff7 0x2a3ffc06d0299 0x1914321480180c6 0x121c402c6091007))))) (q (q (q (q (w 0x188e3328622900f 0x1252332c22105f1 0x19143124809873e 0x63a405c5ed0c4b) (w 0x16e42fc480d85b6 0x45408c800a901f 0x1c6c16b87629023 0x20562db86169027)) (q (w 0xc1240bc5db05fa 0x11e423a88198732 0x206240dc491092a 0xe5c249481988ca) (w 0x10dc218830508f2 0x11d4182481d9036 0xa943fb481f88f2 0x11bc1a584508fef))) (q (q (w 0x108621087aa9043 0x2a3d5c3b907ed 0x119c3f74823877e 0x17ae2dd85ea904b) (w 0x2a413c6070402 0x147c37c482980ca 0xe5c18246f98e52 0x20b6091800a9057)) (q (w 0x1a242fb482f823e 0x20ce3d4857a9063 0x99441ac8310c05 0x20e62de85fc906f) (w 0x112a41dc5cd04ca 0x20f623384930f9a 0x1724317c6770c5d 0x18b2420c3eb107f)))) (q (q (q (w 0x210e339862d8d12 0x16a2422c80f0b91 0x211e182856d06e2 0x212629585bf0cd1) (w 0x212e2e6883904cd 0xc122dfc5bf0bdd 0x1024388484d88de 0x18f2427c7070e0a)) (q (w 0x16f42e648518c5a 0x17360e0818e8b7b 0x1c1c39682810ec1 0x484032814c90a7) (w 0x86610c818e90ab 0x175c11785b10be1 0x17c630782fc8b63 0x176a42bc2a5031d))) (q (q (w 0x11422dbc1870b6e 0x18c0a645db86aa 0x216e05b814a90b3 0x157c2c3485d823a) (w 0x86610d821890bf 0x161c2c585630b99 0x218640282f08b9b 0x2a431c12502a1)) (q (w 0xeec1fc486583b6 0x21a608e800a90cf 0x18c0a8486b8242 0x1b40a8486d8242) (w 0x21c61aa800a90df 0xbc2439c55f0a9d 0x47c0a54875904e 0x21e608f800a90ef)))))) (q (q (q (q (q (w 0x18f4344c6890c3d 0x123a43ec37d10f7 0x134440f8305073a 0x21fe2c3858b0ad2) (w 0x160a440c6530955 0x188c2e548838abe 0x16e62dc8880910b 0x63a2f4c5e90bf1)) (q (w 0x161c2c5825d038e 0x5ec17c843903e2 0x4dc04f45f9852e 0x50a440c25b07c2) (w 0x20c44048879082 0x222e1aa844a9113 0x164437982390dc5 0x12aa446c6f70b1a))) (q (q (w 0x1e940a1488f8982 0xf84098809e9123 0x94404f4131810a 0x224e238813884a3) (w 0x225610087d90285 0x1c7437681050da9 0x2e411b8270912f 0x226e2dd86629133)) (q (w 0xac615a818b0561 0xace0c4818d0565 0xaba15ac1690295 0xd62157c189031a) (w 0x2276227845506d6 0x20a20d7c1bd035d 0x954173489f80d6 0x228e065800a9143)))) (q (q (q (w 0x17a410148a581a2 0x22a60f781e2914f 0x19fc2d548ab858e 0x61c00185d1115b) (w 0x22c620c857a915f 0x1cc2459c3dd013d 0xbc245ac7730502 0xa45bc1ff0bce)) (q (w 0x2a2d5c5ad0b56 0x15f22d6c0cf0192 0x1b0a3cec2650f3a 0x113a45cc27f0502) (w 0x93c12048bb824a 0x22fe045800a917b 0x22c2460c2850af5 0x65c25648b1850a))) (q (q (w 0x2316035814e9187 0xbca463c5bb0bf5 0x13042be48c98502 0x14ac3e7861e9197) (w 0x16ee2dd86068c3f 0x198a3e7c5570b51 0xa0437245bb8b76 0x23360dd81b08cc7)) (q (w 0x782467c0690015 0x11ac42648d18092 0x1152469c44b109b 0x52a46ac1270776) (w 0x20d413148d7811e 0x1f3a46dc2ef11b3 0x49c22747cf89e6 0x1956463865491bb))))) (q (q (q (q (w 0x231e2d4825d0ad9 0x8fa46fc4570f9d 0xf541e048e1849e 0x14c6298850691c7) (w 0x2f4472c0b70015 0x23a609282c691cf 0x186a475c19704c1 0x5cc0a5461b8cfe)) (q (w 0x23be16f818e91db 0x125440cc4631031 0xe6c24748f18922 0x23d610a86a291e7) (w 0x153a47bc7850d45 0xa1439b48f98ae2 0xc4420e830491f7 0xc8a47ec3ff07f2))) (q (q (w 0xffc1fc88ff8662 0x240e049800a9203 0x2416211831107f9 0x14a2483c3b908a9) (w 0x19dc32944f589ea 0x242612182708ca7 0xc12485c3110609 0xa41ff490d88ca)) (q (w 0xf64182490f804a 0x244e1a583049223 0x245620e84230609 0x9dc14282730e01) (w 0x246618d83fe922f 0x128248dc4350609 0x247e278891d8a2a 0x160c2c582590add)))) (q (q (q (w 0x248e231890c9243 0x892492c40f0af5 0xb1a112c2270312 0x195413242278452) (w 0x72c26c49278956 0x162a494c5830b0e 0x7dc283492b838e 0x20aa497c5a9125b)) (q (w 0x21242f743998732 0x20ae0de81b08bdf 0x24c613a884984e2 0x183a1c0c38107ed) (w 0x183e17e8003115a 0x22b628e8519093d 0x8ae115822d115d 0x1694457c25d0ae1))) (q (q (w 0x24d6456854e9267 0x153a49bc39f0609 0x8e413a49398932 0x12541b784909277) (w 0xbfc1818441127b 0x124c3e68490927f 0x250e11c82c69283 0xbe240bc817030d)) (q (w 0xcdc248494583e2 0xf6c2d449478926 0xe7429683051293 0x252e28886988a5b) (w 0xba24a6c4d50b05 0xc824a7c5a504ba 0x218424243218662 0x199e322866692a3))))))) (q (q (q (q (q (q (w 0xfe24a9c1bd031d 0xd3c22849558772 0x10843ed495788de 0x25661ef854c8fb7) (w 0x21724adc3b7089e 0x102c242495d82e2 0x160c0e5858692bf 0xffc19883f88397)) (q (w 0x258e41a82f292c3 0xfa22d8c5b1030d 0x2a4b2c13f107e 0x12124b3c0cd01aa) (w 0x3fc22b813f0f76 0xdac22749698896 0x2a409f496b88aa 0x25be11c855492db))) (q (q (w 0xd624b8c1f70b51 0x25ce227844b0096 0x25d613188450285 0x15b24bbc1f7031d) (w 0xbba2b6c2530a92 0xe8c24748339066 0x25ee181830112f3 0x120a4bec3750a11)) (q (w 0x25fe1c8837b10f6 0x26061f588510911 0x260e21b84310609 0x24da217c42f1235) (w 0x1eec244491b873a 0x15f24c2c141126f 0x1ece26084190f66 0x25b4054840b1081)))) (q (q (q (w 0x262618c83fe930f 0x153a321c6670c85 0x4440a646678472 0x122443d83789317) (w 0x20e641c8632931b 0x2114131498f84c6 0x264e153818e9323 0xfa44cac83f0285)) (q (w 0x2106420813e932f 0x77c4a149998166 0x267613b88329337 0x267e0d1829b04e5) (w 0x17da30bc61705f9 0x5ec40e45f78f82 0x18ce32286329343 0x191c4d1c60b05dd))) (q (q (w 0x17fe30685fe934b 0xfe24d3c0470299 0xfda4d4c3f7004e 0x14a24d5c9a90646) (w 0x109449449ad8722 0x26c6212848e935f 0x9c44d9c0250361 0x62c4d949b584de)) (q (w 0x1f942b8826f04e2 0x26de059813e9367 0x157430a863b0cd9 0x18bc1f449b985fa) (w 0xa5413749bb8c7e 0x158c119854e937b 0x184e30982fc937f 0x160a4e0c2bf047d))))) (q (q (q (q (w 0xf542c149c38992 0x271e2af85a8938b 0x112a4e4c1c709b1 0x13624e5c34f08ca) (w 0xec1a449cd8382 0xfac4288482939f 0x185630a82fc93a3 0x15c24e9c34f0895)) (q (w 0x27562a6855504a6 0x1782487c90f04e5 0x24f22f0c2fd102a 0x7b43e9481582e6) (w 0x275e3d8857683db 0x12224ecc4251355 0x10cc2c3487d90fa 0x27761ec844a93b7))) (q (q (w 0x98a4efc12908a9 0xc0c1d149e18166 0x27964d2848493c7 0x15f44f3c7a905dd) (w 0x27ae23a85a893d3 0x1f0432849ed8aca 0x87e10f818e8ca3 0x16a23e0c08d0295)) (q (w 0xc343c349ef903e 0x27ce046800a93e3 0x25e24fac31907ed 0x10c0a7497987a6) (w 0x9fc17949f78296 0x27ee14c858693f3 0x23da043c08704a1 0xf7c499425185d6)))) (q (q (q (w 0x24ce061899e91ef 0x25ea48bc28d122d 0x122c296497b88ee 0x16ce2d980028a5b) (w 0xa2dac5b50005 0x17440c340038b5e 0x17462e981868b5f 0x61a2e9c5d5030d)) (q (w 0x17640c345d58bae 0xbf630882fc830f 0x16622ebc6830b31 0x19dc2e045998d0a) (w 0x170e32285c28b83 0x19222e2c60d0b89 0x19fc2f145d98cfe 0xe34080028bc7))) (q (q (w 0xbf22e8c6810ba1 0x19c432542fd8d02 0x174e33885d28c1b 0x1752308c6710c25) (w 0x18ec31445d58cbe 0x18a631d86368c27 0x18522d9c63b0b65 0x18042fa46158c76)) (q (w 0x16d630085b48beb 0x14c22b6c3d50ad9 0xe7c296453186e2 0x14b60ae8986873f) (w 0x6c2300c3890f15 0x7c06e401d803a 0x1c04789308c6f 0x2404988aa8c77)))))) (q (q (q (q (q (w 0x192630582f08c8b 0x1102325c5b30be5 0xf4c4ac465f82e2 0x153c1ea85548ce3) (w 0x19fe44281408cef 0x2a340c92d13d5 0x6b400546838242 0x20c12d809c8d0b)) (q (w 0x193a04ec14b0272 0x1140f1425b8b6a 0x1ea63d4857c92b3 0x8a449c498785e6) (w 0x8ec06482709273 0x27ae0c582e6933f 0x259c1ff49fd8446 0x27fe0dd826e92cf))) (q (q (w 0x250a500c3ab089d 0xda422548a99152 0x280e23289b10772 0xffa502c0a912c9) (w 0x10343074a07863a 0xa8e15189928c1f 0xfa2504c0a107f9 0x268c31a4a0b8156)) (q (w 0x174432d84c6941b 0x1746061800a898f 0x205a32dc2d9031d 0x88a27bc4f909ee) (w 0x2712111c2f903e2 0x63a27cc9730a5e 0x15a4497452f84aa 0x25b407f844e902f)))) (q (q (q (w 0x283e2b485a8938b 0x28461d583450895 0x284e17985bb0a55 0x18ea50ac30d094d) (w 0x8c1ff463b812a 0x28660b28950942f 0xfe2009c013061d 0x182c313430f8182)) (q (w 0xf644a44a1b85de 0xbba50ec8c71293 0x3041fe4a1f82ce 0x288e309864c9443) (w 0x4e1bd801306f1 0x9262be82490ab9 0x28962b283b50a99 0x153a124c2490aed))) (q (q (w 0x3c2da45778ace 0x289e1be83790076 0xfac03f83b10c56 0xdb41ac407f87ce) (w 0x28a60dd818e8c57 0x2a515c08f0015 0x18e42304a2d822a 0x273c1bc44618c22)) (q (w 0x354503461186fa 0x14ac1b381ec8c73 0x12120f6c4c10a4a 0x19c44ea49cf900a) (w 0x28be08c8906940f 0x4a4518c35708a1 0x28d604380f89467 0x54251bc34506f5))))) (q (q (q (q (w 0xb540f14a3980de 0x2cc46d4a3b858e 0x28fe2d28550947b 0xff24ddc9bb0909) (w 0x22f41634a41863a 0x31405d800a9487 0x114404983c0948b 0x11941a789cb148f)) (q (w 0x2441384a498606 0x293648d84929497 0x1912527c30d07cd 0x222407e4645812a) (w 0x1074248488981f6 0xd642284a51949a 0xf04004809314a7 0x9544a94a5592e6))) (q (q (w 0x296611c826e94af 0x3ec07e8083013d 0x296e16a818e8107 0x2f45154a5d85a2) (w 0x11c4236830494bf 0x29060688a4088db 0x17c6308861b0be1 0x16a230dc31707f9)) (q (w 0x9341214a618a06 0x6b4531c27504e6 0x2b41f64a65819e 0x107c18243af875e) (w 0x100c2414a678852 0x10cc1824a6988b2 0xaa417c44338876 0xf641b7878894d7)))) (q (q (q (w 0x29b609b80fc8f13 0x112a537c56f0b0d 0xaa42c54a47948e 0x15ac149858494e3) (w 0x29d6093800a94e7 0x255c27f82c309e1 0x247648e8a77869e 0x29e618083391241)) (q (w 0x9d253dc5b50c39 0x9742b74a7d846e 0x2a06021800a94ff 0x1334541c29d0b15) (w 0x13640c5856e950b 0x2a2626a818e950f 0x63a545c2370015 0x2a3e0d28a8d8462))) (q (q (w 0x1552548c1cb031d 0x21344e34a93877e 0xdd41b6844a952b 0x2a6623789c6952f) (w 0x299a32dc2dd0cb5 0xc1254dc3b9152e 0x2a6c54c4a9d86de 0x29ec1a44a9994ce)) (q (w 0x3c17d83ad1537 0xdf403f83e70076 0x18f4344862d0f0e 0x1e1e1c8848313a2) (w 0x21341828503138d 0x8e44da4503876e 0x2a7e2ec85ae93a3 0x1efa550c00501ad)))))))) (q (q (q (q (q (q (q (w 0xd2c5234aa387a2 0xc042b48928954b 0x134c26481b0954f 0x282e2058a0a9553) (w 0xc1240bc8170609 0x1622507c84d141e 0x13fc463458984ee 0xf645514aab860a)) (q (w 0x2ab646a800a9547 0x1212557c17f05f1 0xb7c40647b18f62 0x14f629e82629563) (w 0x2a559c0b30285 0x2ade0938ab58252 0x266a55cc36b1221 0x3341fc4abb8252))) (q (q (w 0x15842a64abd877a 0xb1a560c3b5157f 0xb042274ac3847a 0x15941db8553158b) (w 0x2b2630a866c958f 0x1494321c6430911 0xff404789f49597 0x22c4c44acd8632)) (q (w 0x275c24449898126 0x16a41b8892c93af 0x4e40fa8052925b 0x7d62108a2080a7) (w 0xfda510c0c90295 0x2aaa567c3b90622 0x1e242c14aab903e 0x10d440f4ad18b52)))) (q (q (q (w 0x25d2569c4950926 0xe5c2174ad5814e 0x2b66095844e95af 0x63a56dc2a70b15) (w 0xf6c2b74add8592 0x53a570c58515bf 0x7141114ae3817e 0x945154ae581f6)) (q (w 0x14dc26f849a95cf 0xd4c1df845489bf 0x2bae22f895095d3 0xb1a576c28d0e21) (w 0x77c1634aef83ba 0x2bce2c886fe95e3 0x2bd620c828d13c9 0x16d257bc5e703fd))) (q (q (w 0x16ba57cc1070212 0xff257dc20d0422 0x11dc182490b9216 0x8440c34afd88f6) (w 0x49422a4aff841a 0x2c0e12782c69603 0x2c161ed83d10a99 0x24323dbc8510f6d)) (q (w 0x24c225490d87b2 0x2a44434b0788a2 0x2c2622b8484910f 0xdea585c9470881) (w 0x2b241244b0d90f6 0x2b2615282f88493 0x261e10a84c1130d 0x1f0e2be87c30955))))) (q (q (q (q (w 0x158e11a85630a9d 0x121256ec2cb15b9 0x16442ae4b0f8c7a 0x91c2f9866d045e) (w 0xde41b085248be7 0x198432b8625071a 0x8e43af43618f1a 0xde62c8858d0e36)) (q (w 0x24a2336c84d089d 0xfe2490c921150e 0x222c0054a87917e 0x17bc1004b11811a) (w 0xc141ec844e8bdf 0x2c5612782e89627 0x9ac1634b1783e2 0x20de41b82f29633))) (q (q (w 0x115422883d31539 0x1534129823e953b 0x3cc0c14b1b8aaa 0x21de0658876963b) (w 0x155258fc3b90aa9 0x2c861dc854d04a6 0xee4590823f0aa9 0x2c960ed8a429647)) (q (w 0x20da589c96b1625 0x96c24d483784fe 0xb1c164824084b7 0x2ca61ba850a964f) (w 0xc12595c0cb0295 0x6f44844b2d862a 0x242653181b10316 0x7f413381d1044d)))) (q (q (q (w 0x178e2f185ae844f 0x7f24fcc21513f1 0x20c413045e78bce 0x13ac4ee4b2f8c06) (w 0x29fe2d28a7e9663 0xffc1fc802311fd 0x11441ba84f091ff 0x7dc2854b33869e)) (q (w 0x24240108a62966b 0x2ce610a88b6966f 0x54259dc8210609 0x114259ec11f011e) (w 0x114259fc11108e6 0x2d064ef83c107a6 0x2406e4b4386aa 0x16b40a84b45800a))) (q (q (w 0x9bc06789f2968f 0xf4c1e04b4984e6 0x253c24f854e9697 0x5a40b7851b0782) (w 0x277c5a2845107a6 0x7bc0f1800906aa 0x2d360928151058e 0x7f25a7c1970eb1)) (q (w 0xccc1924b518322 0x2d56198832496a7 0xdac12789c109e1 0x13c25abc4ff0b52) (w 0x2d662d48445057e 0x13942d382c108a1 0xcf42c287e916b2 0x153404a8b57060a)))))) (q (q (q (q (q (w 0x2d5e582855f0a9e 0x72c3f4824d14b5 0x153404a8b570b0e 0x1a3a5abc55f0a9e) (w 0x2d6e34c8b5980c2 0x2d7629583910d31 0x109406d831f0055 0x62c4e0431f8872)) (q (w 0x153404a833d09b2 0xe4456549c18a9e 0x2d3e5a787069597 0x2c361c88b0d0911) (w 0x2c1419e8b330609 0x2d8605987f496bf 0x1cb43a58b63842a 0x2d963ae86eb0e0e))) (q (q (w 0x1d445b3c30d110d 0x1d0c37887670d7e 0x2dae05983e896d3 0x2dac39589f90d6d) (w 0x17242e3862f0c06 0x65c41b4b6d8282 0x1bb435680ab042a 0x2db65b686e90dca)) (q (w 0x1b843848b670d5d 0x2da45b687030e0a 0x2d7a18fc31f00aa 0x2540c5823f0582) (w 0xcf44e084d90a9e 0x119422849c18a9a 0x72418f4b5f869e 0x13c4280818f054e)))) (q (q (q (w 0xb1409281530016 0x2d7c2498a3301fe 0x1a44217890d069e 0x145c21c8519035e) (w 0x93420083ab086a 0x2544e085850fd2 0x7262a683b90a9e 0x63c28081d909e1)) (q (w 0xbfc1a7843f0556 0x2543f48305049a 0x2841318692863f 0x188c1bf80550056) (w 0xf9c31a86310bfe 0x140613b8401061a 0x1840a9814d0dd1 0x200c1bd848900aa))) (q (q (w 0x9842fd85fd0c46 0x1d443a581970722 0x100428087050dfa 0x263c505450184ee) (w 0x1c2435d86fd8156 0x282a5b4c74d0eb2 0x1ad40cb82611072 0x1cf437d87030e76)) (q (w 0x14640d78b690a02 0x11241ab83530016 0x9dc1d58229068a 0x1bf435a4261812a) (w 0x1c0c39d85170e7a 0x1bee47586908a03 0x1e1c534845d0be1 0x1c3438387130722))))) (q (q (q (q (w 0x17fc311863d0df6 0xf9c31a86310c5a 0x1ba237ec401061a 0x115c0ae8451024a) (w 0x17f440184830912 0x1d443a586fb0722 0x140437e86b70e0a 0x98428c851716d2)) (q (w 0xc9c198843b067e 0x13741dc81c9063e 0xeac1148b570a6a 0x1fa413b8b050802) (w 0x153404a89c10b0a 0xb2c4c941c98a9e 0x226c2934261849a 0x1b9c08286ce8a03))) (q (q (w 0x117c24246fb8e2e 0x62c162823e8dfb 0xdc426c8a9d09e2 0xc7c1d08585069e) (w 0x78218fc337012a 0x124162823f031a 0x1f341b8845109e2 0xee418f848b085e)) (q (w 0x2c142a7854d012a 0x14540e485190a2e 0x78605388908393 0x1a5a0e4c50d0391) (w 0x2cc4ba42c58fba 0x1cb43c28b5c863f 0x944448448b8e66 0x50c2e5889b0916)))) (q (q (q (w 0xee42a648eb858a 0xe443c2861e9327 0x1bb437386eb13e2 0x2d6c47586e90de2) (w 0x286c4f848eb8142 0x1bc437686e70dca 0x2cc39549c18dd2 0x173c17781430e02)) (q (w 0x28f43944a1b8c16 0x29a631389f10e06 0x1cfa5b4c39106f5 0x189c5b4873b14d2) (w 0xc341bf4a699436 0x1d445b6c7430ece 0x270450d862714d2 0x3dc02a815316ca))) (q (q (w 0x19a2475c8eb0056 0x2da45ae87291346 0x122a4d1cb6d0f0a 0x1a24305866105de) (w 0x2da439d448b8c4e 0x268e24589a30ea2 0x1d2c186848b06fd 0x54c4d187590e7a)) (q (w 0x2f401580f700aa 0xb4c348808711d6 0x984247800b055a 0x8a41a2844506ae) (w 0x9340c784bf04ee 0x6be0d780950fd2 0x13c2130c2150e51 0xce44c981af03ee))))))) (q (q (q (q (q (q (w 0x24a418083330682 0x143428c85170a2a 0x1fa4126818f03b2 0x7242c381cb0b06) (w 0x6be2a7854d012a 0x27c40e4c5b90c41 0x184372424d861a 0x1a40a743418e52)) (q (w 0x216a2dcc0bd0917 0x14740d94621823e 0xb2c0c741b38412 0x233e03188ce91d7) (w 0x1f92400c8010299 0x5424d1c54f0cee 0x53a4e0c0b7023a 0x15ea079c30f01e6))) (q (q (w 0xc34395430f8f62 0x1e3425447b18e5e 0x29a643d84889437 0x1c6a5aec09104e9) (w 0x5c40a74b6590d6 0x3ce05f80f296db 0x63a0ebc1d70d21 0x16042a64b6f851e)) (q (w 0x14744804b7187f2 0x2dd61de890096e7 0x542595c11d1655 0x2de60688b7780d2) (w 0x28e25bdc02302a1 0x3445bd4a3993e6 0x2dbe14a8b6e96f7 0x1a925bec4ed093d)))) (q (q (q (w 0x127a2acc6a90ab2 0x27525bfc50d0a1e 0xc343814b81960a 0x2e1618687089707) (w 0x2ccc278850d0a15 0x3d25c3c047008a 0x2f401680fb1166 0x3d60e280f49167)) (q (w 0x22725c4c86b0299 0xbe246bc00911ae 0x26a406b4b8b854e 0xcf44e64b8d87f2) (w 0x162a5c7c5850b0e 0x15bc1ed8301139a 0x4642284b91971e 0xbfc1d34b9386ae))) (q (q (w 0xe4424343a5874a 0x2e562608526874f 0x12c0954b97842a 0x2e6e0e185329733) (w 0x123a5cec2d702f9 0x4bc0bf4b9f9236 0x2e8608d844e825f 0x2a26dc33d09b5)) (q (w 0x202c1004ba386ae 0x2e9e2658304974b 0x2ea637185910ded 0x2eae392840f0d61) (w 0x2eb6388840f0d5d 0x162a5d7c0cf0015 0x103c35c4bb18532 0x102c3b04bb38812))))) (q (q (q (q (w 0x1ada5d9cbb30d86 0x1ab23a5c74b0832 0x2d745104bb58832 0x2541214b5d8192) (w 0x278a5dbc2530a92 0x1d2c3aa49e38602 0x102c39d474b9766 0xccc4d54bb98d6a)) (q (w 0x127c2aa4bbb87ee 0x9bc0468242977b 0x67c0c74bbf84e6 0xc619d80309783) (w 0x2f0e17f89831011 0x2f161fb83330b15 0x1a3a5e3c457089d 0xe4438147dd8fba))) (q (q (w 0x11a43f74bc98e1a 0x2f3648a84949797 0x12225e7c0610e05 0x108c4864bd18722) (w 0xbfc181843e921b 0x7ce0f9853097a7 0x1a5a298c3df14fd 0x14ec2f947dd8fba)) (q (w 0x29fe2148bc48be7 0x2baa532c00714c9 0x62c4594aeb82ca 0x235e08f88d69167) (w 0x2e1a563c46b158d 0x140394b878086 0x1c06f407180e2 0x147c5b9407381b6)))) (q (q (q (w 0x37e0048b2481b7 0x2bd2459c0071165 0xb242b84af582ce 0x19dc47c4b25859e) (w 0x285e00f8a1691f3 0x2dce00280070255 0x27ea5e2c5130d21 0xc3425549fb885e)) (q (w 0x1d24186876c97ab 0x2f6600f827297af 0x2e3a5edc10b1441 0x292c5104bdd8356) (w 0x233c0a74a4b8192 0x52c540814e97bf 0x124c48884949503 0x5cc34e4be1927e))) (q (q (w 0xc04181897897c7 0x2f9605f814a92f3 0x16125f3c4b90a9d 0x22c06b4be984ba) (w 0x44e089800a97d7 0x268a5f6c0c704e1 0x69424f4bef8472 0x6ec52c4bf191f2)) (q (w 0xb2c5b74bf393a2 0x2fde1ea856e97eb 0x24825fccbad0e09 0x13042bc4bfb87be) (w 0x2ffe1dc89a897fb 0x40608181010b69 0x14aa081c11b08a1 0xd5c4ef4c019136)))))) (q (q (q (q (q (w 0x296401282709807 0x2a341384c058472 0x2442603c0250346 0x24461fc83ff0662) (w 0x162a5ecc02117b1 0x362604c339066e 0x15ba605c4250872 0x2a606c2390462)) (q (w 0x3341384c0f97b2 0x2f1e1d58bc69823 0x2a3e1388a8f04e5 0x2ec2609c4c10951) (w 0x30562698ae195c2 0x1b9a60bc0d504e5 0xc3403f4c19861a 0x161456f858a80ff))) (q (q (w 0x12440e288889837 0xbe2444c17b05f2 0x307e1528c1d82f6 0xa1420780ab0f39) (w 0x15bc1ea89a88f3b 0x9743334c2195be 0x12402689069847 0x309641382ec8093)) (q (w 0x1c0a613c6450aa1 0x802614c73f032e 0x65c34f47958f2a 0x1c8a616c6931857) (w 0x30be35085970b26 0x30ba618c55f0b09 0x30c42868c33859e 0x1a5261acab109a6)))) (q (q (q (w 0xc342964c378b2e 0xa8e1518c349873 0x30d62ca85930e3d 0x1ada61dc5950ed1) (w 0x249a35bc0b3014e 0xb7c1514927832e 0x30f60b1868a8547 0x1ac437180a90e31)) (q (w 0x1abc0548704987f 0x57434e46b78d6e 0x31060cb88948e0b 0x202e0ff880b06f5) (w 0x310e38881970ed5 0xee44b58911089d 0xccc19e87aa988b 0xcbc19b87aa988f))) (q (q (w 0x2c1aa8bba9893 0x1eac2a884b1011a 0x2ae41ef867117fe 0x31144838c47060a) (w 0x312e1dc844f12d6 0x31361d380610f79 0xc34627c06106fd 0x314e059826498a3)) (q (w 0x14de2bc85370951 0x1f8c25485571271 0x1e9c40786530af2 0x315611a85769273) (w 0x52a32ac6550951 0x8541784c57803e 0x316e116826698b3 0x2b6a62ec29904dd))))) (q (q (q (q (w 0x18439e4adb899a 0x3186030889498bf 0x1cca2fac5f50cdd 0x2342631c8f50f0a) (w 0x23462788a770a32 0x27e253bc2390aa1 0xfe2632c27f11b2 0xf6c2204c67811a)) (q (w 0x22b427681e298d3 0x31b6186837c98d7 0x5323fcc1710ff1 0x182c50f4c6f82e6) (w 0x31ce22c861498e3 0x185a63ac28d143d 0x31ca22cc45d08b2 0x256c1824c7388ba))) (q (q (w 0x216e085885a98ef 0x2a3e9c3670fa5 0x10e42c345db8bb6 0x31ee08286d098f3) (w 0x1fba42bc2dd10ad 0x2a9263ec46902f2 0x822552c30308ca 0xe5c4c14c7f8322)) (q (w 0x320e2e381409903 0x123a642c3711305 0x165c3a74c878732 0x2b260b78ac89913) (w 0x247a3d9c3910f65 0x10bc24a4c8b8a16 0x11dc23d8399191b 0x125423d842e88ef)))) (q (q (q (w 0x7c037447b8926 0x324624e8b56991f 0x324e02d80570b65 0x287264ac6b70dd1) (w 0x119c2498491190a 0x325e40f8490990b 0x8fa64cc2a918f1 0x12f264dc54d077e)) (q (w 0x10ba64ec5150946 0x268c1384c9f89fe 0x2e3c1298b909943 0x328e05c800a84a7) (w 0x217c618833d1391 0x136419e85869393 0x15da539ca730ad6 0x157224ec49d0466))) (q (q (w 0xf2e2bc857d0796 0x15de127825504dd 0x2a4a652c983091d 0x67c5df4a938476) (w 0x132410e89b4994f 0xa04177421d8532 0x32a614086c88993 0x1222325c64b045d)) (q (w 0x1ef42444cab90c2 0x32b630182ee8f7b 0x20c46564caf8b8e 0x32c62c686a4995b) (w 0x32ce16381ef05d1 0xd942d0858d0ab5 0x2bfc2db86150cde 0xd96106827d04f2))))))))) (q (q (q (q (q (q (q (q (w 0x50c2adc7d90405 0x18562c987748b43 0x1a4a325c0810c95 0x1004587466f8166) (w 0x2cc4c889b68fb3 0x2bfe13c8afe9323 0x6ba587c30d1185 0x162a65ac5490a96)) (q (w 0x260265bc30509aa 0xc261848407071e 0x1a9a65cc9b70d25 0xe443514cbb8812) (w 0x8643484cbd8d32 0x33062c7875a997f 0x98a661c58f0d41 0x163c38945f78bee))) (q (q (w 0x331e1ef8c0c998b 0x1a42664c5310b0d 0x2ac46d486590ca 0xcf421f4ccb84fe) (w 0xf662c3858507b2 0x1a4c666c27f0d15 0x2f3e5e786e0999f 0x2bb645c8aed0d5d)) (q (w 0x22e645c88fb0d65 0x1ab247dc0ab0d15 0x33461f186b70156 0x2a4669c0610285) (w 0x335e42f86a499ab 0x18f2548c55f1521 0x91c3254a1b9436 0x1d042c9874499b3)))) (q (q (q (w 0x3376140869299b7 0x13a43154cdf8d4e 0x8544d644e9809a 0x1da42c987648c57) (w 0x1bcc2c986ee935b 0x33860a0868e8de7 0x338e1d388050fad 0x121a672c58d0ea5)) (q (w 0x16443544ce788ae 0x1e542554ce98d2a 0x65c5d28c6c8f2b 0x33ae0d28bbe974b) (w 0x22dc30182bd1905 0x16443a44c8385e2 0x64413b827299db 0x2962677c20105e6))) (q (q (w 0x20d46294cf1834a 0x33ce0af82f3106b 0x26d267ac59d1065 0x32c43544cf7951a) (w 0x33e613b82ee9963 0x33ee3bd85910e41 0x162a67ecced0e2d 0x1a5267fc30509a2)) (q (w 0x6fc1394d018b22 0x33b60308cec9a07 0x2d6a641c0611905 0x2bfc1774d058276) (w 0x2c264018b0895ff 0x161a453c8a704cd 0x2d6c3484c0d981a 0x34260b2868c9a0f))))) (q (q (q (q (w 0x127a685c0c31945 0x18b403f46858d0a 0x65c5ea4d0d8d12 0x1dec2c7876e97ab) (w 0xa04204857c9a1f 0x17662ec8afa9a23 0x1d1a57dcca90db9 0x2792654c7030502)) (q (w 0x13342c24d138812 0xf141f34d158556 0x14ac330862d1a1a 0x10241c884c10f0e) (w 0x6fc00e4787861a 0x340e68180fa803b 0x161265bcaa7196d 0x5643664d178a8e))) (q (q (w 0x1b9c63686ec9a33 0x3476559868e9a37 0x347e3a985930e9d 0x1d7e3ad85930ebd) (w 0x1852690c0b30d35 0x163c3bf46158b1a 0x50230ac6150ee2 0x1a823b8c159020a)) (q (w 0x1843b84d238b26 0x1c7c3a086ef0dae 0x30de61b86a08ee3 0x349638b85970e81) (w 0x349e39285970ee5 0x34a637785970dc5 0x1ba2695c1590d19 0x173c34481411a36)))) (q (q (q (w 0x338268dc6470c7a 0xb3c61b4ce18b9e 0x34be12e854e9a5b 0x1aa42c785910e3d) (w 0x34c62cb86a08e3f 0x34ce2cb858f0e4d 0x34d637f85970e15 0x1c2a69bcd2b0d1d)) (q (w 0x1bda69cc6a909ea 0x9ca69dc6ef0b1e 0x28d45f64d3d817e 0x1843714a35818e) (w 0x117c6264d3f8e2e 0x1d443ab86d10e76 0x31c37480a1018e 0x122420487468da3))) (q (q (w 0xa8615088569a83 0x1dfe2ca85910efd 0x1dfc393858d0e45 0x1c9e082868c8e47) (w 0x31ec38c477f8d2a 0x350e1708ce898f7 0x1c626a2c0ef04e5 0x1cca6a3c7570b22)) (q (w 0x1aca6a4c6bf02ce 0x1ab26a5c15f02ba 0x1a2a6a6c15f02ce 0x5643554d4f82ba) (w 0xe4449b415982ba 0x1ac26a8ccd5126f 0x165c3904d538b2e 0xe4408289849aab)))))) (q (q (q (q (q (w 0x1afc35a86b100c2 0xc343b349858d56 0x356668d84889aaf 0x2ac26adc0610722) (w 0x10643a34d5d852a 0x7ec2554d5f8d6a 0x12ae20c872483f7 0x1e0261ecc3d0d19)) (q (w 0x1ac26b0c6c50832 0x117c36e44ab8956 0x1b3c22f87488dbb 0x353e6a7868e9ac7) (w 0x3596362840b0ead 0x2aba36ec6dd0f01 0xb760c782dd03e2 0x2b82557c2bd0405))) (q (q (w 0x62c0dd81c714b2 0xe443cf4d67852a 0x120424284871abe 0x199614a86648f3f) (w 0x2efa6b4c40b0d75 0x6d40ce4d6b8aee 0x26fe4df818e833b 0x221c3bd850f17ad)) (q (w 0x5743a480611aa2 0x34cc28b87749adb 0x1dd668086f71ada 0x34ce5ad8cbd0f79) (w 0x20362af89711019 0x5743a28d510eed 0x135421f4d6f8816 0x35c6618885f160a)))) (q (q (q (w 0x274416584b9137d 0x22a24dfc29914b2 0x22c561896f09da 0x3646b9c0090c76) (w 0x29646028271034a 0x102c3ba4d758472 0x157c1ec880c8eeb 0x1c5c6a887209aef)) (q (w 0x145c6174d518b2a 0x35566aa876e9af3 0x23aa6bdcab10ee9 0x7c49d4d7d851e) (w 0x35ee56e8d7a9aff 0x2d9a6c0c58d1add 0x1d143b48b6780c2 0x35b46c0850f0b1a))) (q (q (w 0x18526b6c40b02ba 0xefc06c4d818a2e 0x26f413885550346 0x165c3b24d83852a) (w 0x221c1868d858e3a 0x14342878d2500c2 0x2a4205815d1a66 0x121422b85a89b0f)) (q (w 0x18b4410863d0a0e 0x15b44b283e901fe 0x222c56c4d898756 0xb846c4854d0b4a) (w 0x127c6c1823b1ae2 0x361c28b851b0a22 0xf8c0ae80e30902 0xa540c480a90816))))) (q (q (q (q (w 0x35ba3bac7751af6 0x574617850d1aa2 0x1dd63ba8d790816 0xf8c07181f91ae9) (w 0x2b663ba8d7b052a 0xbe46a8c2cd02fd 0x36046b64d6f8442 0x1dd63ba82cf15b2)) (q (w 0x12044da823305b9 0x4bc22542dd8a1e 0x2b662408455025f 0xd5c00580d5121d) (w 0xee40c7894515b2 0x26d4119823b0d36 0xa4480490f8a2a 0x1e7a56cc27307fe))) (q (q (w 0x3fc22b813f0f76 0x12e42aa47bb8896 0x345a6bdcc5d1adb 0x12cc3d54d17895e) (w 0x12ec1ff4d839762 0x12f26c3c2730977 0x360c2bf826b07e6 0xee46bd8d171326)) (q (w 0x35b66b6826e9af7 0x34ca3ddc7bb08a9 0x12dc63b4d838802 0x12c6c187ab062a) (w 0x35b44f987bb06a2 0x18e46c380a11af6 0x14846a383b918ef 0x18437d4d6d83f2)))) (q (q (q (w 0x112a6c1c143027e 0x154427587e507be 0x13ac2254d899346 0x110c2368b051b17) (w 0xfe44808b73062e 0x36241348c4507fe 0x25ca6c4c3b90a2a 0xf7e3f2830307be)) (q (w 0x1dd416e890f1ad9 0xb760fc80e302ba 0x1f9614c84811b11 0xc5402589dd0885) (w 0x31141ff83f90016 0x127c11d82690c72 0x1f941ef854d0aa2 0xb7414c8d470772))) (q (q (w 0xb763ba80e30902 0x4d422783b90d35 0x88417c82e7025a 0x4b614a81890316) (w 0x1eaa110c7750d35 0x4fc19185c70fb2 0x1eec07f845714fe 0x3345d189070896)) (q (w 0x145456c80a101aa 0x18e614a83df8772 0xa540fc8c770a41 0x4b411086390772) (w 0x1dd40ae80e305ba 0xee40978906825b 0x251453f8ac11226 0x4be59083b9031e))))))) (q (q (q (q (q (q (w 0x19c43d583830895 0x4ba110c3b9160a 0x127c11089d50532 0x120428b83b90a36) (w 0xb760c489ea825f 0xee448381330895 0x275453f82dd1226 0x145c28d849f0442)) (q (w 0x1a6c09782950772 0x4b63ba80e3025a 0x4be0c58bf11379 0x14544e886391ae9) (w 0xb2c5b7850d0a2e 0x2fbc25c849e8267 0x8e4138893b0532 0x25bc1dc8d748443))) (q (q (w 0xa544de81a5093e 0x4b411c813315ba 0x4b60ae80e303f2 0x4ce4b5835112d1) (w 0x1d5a16ec58d0d51 0x16443c0438399ca 0x16343bb46398e4a 0x18458647d98ef6)) (q (w 0x243e09687228fcb 0x18ec53180291211 0x25160c58cea9227 0x25a614c82cb19ed) (w 0x4b44eec50d0c29 0x1841c887bc93d7 0x298e3a8873b0f7b 0x88a560c0a11a65)))) (q (q (q (w 0x35f424081f91aa2 0x2fc64f580e3121e 0x1364180833d14dd 0xa644da823115c2) (w 0xa540c58c1494df 0xa542408d6e982b 0x28428d8d3298ef 0xa540c48a8f19cb)) (q (w 0x2ccc5d18c8a99d7 0x33de63b8ac09917 0xafc1608c8b0a41 0x9cc13881a3046e) (w 0x128414a818919ee 0x2fc463b8ceb03f2 0x4b4071815d121e 0x1d5a63bc12d1b02))) (q (q (w 0x28dc2284c8b8b1a 0x1b742e588110c46 0x184626814308ae 0xc641fe4a378722) (w 0x35842c6877c8633 0x28dc28d874699d7 0x1d2c3bc80a101aa 0x10042408adb151e)) (q (w 0x113a51bc2950312 0x317429882c107aa 0x10042c38b910ade 0x28dc67582950316) (w 0x31dc20c8bf113d6 0x574071812d121e 0xf566448718825b 0xee4005813312e5))))) (q (q (q (q (w 0x115c1ea80d5019a 0x360c2e3863d090a 0xee456c41338142 0xb8409983d50adf) (w 0x143c2868ab1052a 0x1a9a099c2cf0a22 0x1434617490f8546 0x5743ba812d0266)) (q (w 0x243a099c12d059e 0x4ce09681330832 0x12d46bb8d7b04e5 0x2ac225acc31099a) (w 0x27ae6728273034a 0x177c101819d03fd 0xd1c32385b30b7e 0x1841c887e50912))) (q (q (w 0x1cec05180a503a6 0x1d4453187190e9e 0x289422140a582ba 0xfe41ff8331096e) (w 0xa640e9c3b9033b 0x27ac67280a50902 0x97c25285150a36 0x4cc3ba815d01c6)) (q (w 0xf7c29040a5825a 0x157c47b8b10868f 0x3541dc8b1f1326 0x2b0428b849f07aa) (w 0x4cc3ba815d07bf 0x31ea3a7c0a5025a 0xe442448d1b05c2 0x15bc3a8873b00c2)))) (q (q (q (w 0x4b4099877502ba 0x110a4f5c74f014a 0x28de1fc83ff0662 0x264c1dc8a250abe) (w 0x2e3a531c49f07aa 0x145c5314b118abe 0x1dd4071848113d6 0x27ae3a780a5025a)) (q (w 0x1d4439d87b30ea9 0xb8c5b94a638e9a 0xee44808c45031e 0x4b414a828f0e9e) (w 0x27ac13b829914c6 0x5743ba8133014a 0x28941dc8a36851f 0x145c24f83d514c7))) (q (q (w 0x1d3c4f58299051e 0x1dd40718481014a 0x12d469340a5825a 0x349a147c5150902) (w 0x1454147874f8532 0x1d2a147c41901c6 0x7e442f8347868e 0x27ae6ae84010902)) (q (w 0x145c200885f1a4d 0xa3c4f585170e9e 0x57407180a50832 0x1c62052c133025a) (w 0x1454617428f8b2a 0x14540528c2e8e9f 0xa3e147875293d7 0x2b6431d82db0485)))))) (q (q (q (q (q (w 0x2b060fc8ac104e2 0x90a5f8c28f1aba 0x7040d889b5000e 0x2ec42c3856b177e) (w 0x12ac2ca877c8ad7 0x12ac14c856a8957 0x7e45f884010832 0x4b43ba815d01c6)) (q (w 0x35e44f580a50266 0x1a3c09682cf014a 0x4b614c84b4814b 0x1a2a099cc1512d1) (w 0x145438f44ab814a 0x1df63bf81408eeb 0x9cc01480951211 0x31c5f683fd07f2))) (q (q (w 0x27ae2cb86bc9213 0x16543604bed8a1a 0x2945f686b097e3 0x127c1f18d7097db) (w 0x1364139851707be 0x100419e8b8f130a 0x30c442f855f025a 0x1ab40ac8ce90902)) (q (w 0x4b65f68d43014a 0x145428b83471309 0x1ab40ac848103f2 0x4b40528bed1a86) (w 0x2fc405286b113d6 0x33a46ae80a50d62 0x2c446a28a6a814b 0x4b614b885f1392)))) (q (q (q (w 0x1334265884d1019 0x4b614b8c31025a 0x33a4052890f0d4e 0xd1e2048a6882b3) (w 0x361a1efc50d186d 0x203614b80c70772 0x1dc43a08409126d 0x1a542cb83d50ede)) (q (w 0x350c28a851b101a 0x1dbe1ef8159014a 0x1bec65e8b5b1ab1 0x346c2df8aae8ee3) (w 0x64465e84890c8e 0x18469980a104e6 0x29414b8d430ee2 0x7b23b8c76f07be))) (q (q (w 0x5041d385cb1136 0x1d341c880611a36 0x102463d87510e76 0x166c3b88411082a) (w 0x1dbc1ef81591a86 0x7b6674851709ba 0x104614b80c70add 0x1c641c8834718d9)) (q (w 0x1c8438b8d3f0e3a 0x29428b841103da 0x34c43b783df02b2 0x5666a18d2b0d2a) (w 0xe4463641ed8e9e 0x1da43a28061068f 0x34fc1a344118eee 0x1654390871d0e2e))))) (q (q (q (q (w 0x2d6c3be44118822 0x104414744158b9e 0x243c0f684150c4e 0xa3e6748d4302b2) (w 0x105648484011581 0xa5c0fc8517051e 0x7b40528159121e 0xa3e0ac8c2f19d2)) (q (w 0x7b405282970829 0x145c0fc81590a1a 0x10246ad40a599d2 0x1b6c3a98745020a) (w 0x104220ac5950eee 0x1c641c8840914d2 0x29420a87210e2e 0x14340f68d430a2e))) (q (q (w 0x5646178159051e 0x2963478d431a56 0x29640acc1a515b9 0xa3e28a861483db) (w 0x294255829703da 0x105655d800a8823 0xbe40778bb1025e 0x2fcc44c82710382)) (q (w 0x8e452c8c0513a2 0x12ac14b841103f2 0x331c227456f814a 0x3bc063858711c6) (w 0xbe462e82730582 0x29bc0c58d671722 0xa5c0fc81331132 0x12ac2b786a7014a)))) (q (q (q (w 0x359c0c7456f8822 0x23e236dc2c90596 0x8e452c82c90972 0x14540978adc8e9f) (w 0x2d2c601476f8472 0x34ca3b8c6151466 0x145c28686d10812 0x2744138812f0142)) (q (w 0x15bc2b981f90472 0x12ac14b82cd0822 0x34aa208ccb1014a 0xb3c0528411059a) (w 0x1d42052c68f014a 0x2b82208c6bf0816 0x6b45a444ab97d2 0x292c607456f8016))) (q (q (w 0x28dc5988b048da3 0x2a3bbc3b917fe 0x1df6021806f1312 0x203600381b116b9) (w 0x34c4068b37029d 0x302428485329213 0x134c2e6843f05fe 0x25a41658c5d17e6)) (q (w 0x19dc06980bf0532 0xb245bf822111f2 0x88611c850f0a1a 0x318a284c06502a1) (w 0x97c668490f83f2 0x22261528888926f 0x305210ec4d30439 0x243b849698546)))))))) (q (q (q (q (q (q (q (w 0x25e61e889788ee3 0x2b824c2c23d184d 0xa041b249898532 0x27ae0b5898a86cb) (w 0x1a023b8c7710e45 0xcdc53c46818aca 0x234627f88d094d3 0x2d02535c7710015)) (q (w 0x8844ee4a79808e 0x7e424080a519d2 0x2abe092814a8443 0x266c02683870a41) (w 0x10fc1988c090016 0x17340f68b8f0ac2 0xb2c1638a59180a 0x2df447c43318472))) (q (q (w 0xb1c16483310e9e 0x9c44cf8149028e 0xcc617b823902de 0x2b065d18b410015) (w 0x33a411083310c29 0x2b86052848103f2 0xcc406780c91581 0x33a4240822103f2)) (q (w 0x1dc40374ac1814a 0x145c560815117b2 0x88424080a50662 0x2b065708ce903f2) (w 0x2f6429082371051 0xc0c529482984e2 0x294e44e83c107a6 0x29467481251581)))) (q (q (q (w 0x1a9c2ac87b49583 0x54c5708517197a 0xa640b7874b04ee 0x33a411083311582) (w 0xcc60fc8481014a 0x288400f8a790015 0xcc4092814d0296 0xbe22acc0a519d2)) (q (w 0x7e42ac81ed17e6 0x33a45fa833119d2 0x63c0d2882883db 0x9c411882730596) (w 0x1142198c7e101a6 0xb2c48f850b06ea 0x2c02280470662 0x8dc09287e117b2))) (q (q (w 0x7e417b80d304e2 0x7b41108ce9014a 0x7b40698ce9155e 0x2fd41384221814a) (w 0x7b406982210472 0xb3c0f6c0a519d2 0x1a542ca86a48443 0x2b92110c2210663)) (q (w 0xbe4200874b017e 0xb7c5148bbe86eb 0x20a669681ec8ab3 0x31b418681fb0f0d) (w 0x1a8c34f86990982 0x1e343538cbd0d36 0x32f4244863d0d12 0x145428b850d03f7))))) (q (q (q (q (w 0x12043a5882909ba 0x8840b781530a6a 0x138c24f4a29814a 0x35dc1ec8d71138e) (w 0x28a414c84b50abe 0x884052848102de 0xa5c1ba44e383da 0x6ec69e43758e96)) (q (w 0xb8417c8223187a 0xb7c332818e9453 0xa5c1708c3c955f 0x137429a81fb1452) (w 0x14341ba85150a2e 0x7b427182211052 0x7ee0fc8481014a 0xbe409684b51391))) (q (q (w 0x138c0fd82990546 0x4b60f684810442 0x298a0fdcc3303d9 0x2940b780d3093e) (w 0x7b409681fb0902 0x2940b780d303a6 0x7b409681fb0902 0xee43bb890083a7)) (q (w 0x145c28a822103f7 0x4b4069848103a6 0xffa0e9c0a502de 0x2543f08a39070a) (w 0x90c00380090122 0x34c14c8271059e 0x12d4588422185b6 0xa6415182730442)))) (q (q (q (w 0x12040fc816f03a6 0x29409680d303da 0x2cdc14a8a4a83a7 0x886069814f1212) (w 0xb3c1108a650ef9 0x886069814b029e 0x52c0a780430da1 0xee450b424381a6)) (q (w 0x53c021800b06eb 0x203225ac0d30296 0x88425a83bd033a 0x90c14b829501a6) (w 0x4b40e982430532 0x7e424080a503da 0x6760048a78825b 0x1a720e9c12d17c5))) (q (q (w 0x103c3454221825a 0x138e60c86ec852f 0x23aa14bc2970d4d 0x1c7c1648239025e) (w 0x2dbc6ba89d0825f 0x1c5a368c5150596 0x1b443bbc71d061a 0x18bc1f58bd70b22)) (q (w 0x145c5ad81430b92 0x4be0fc812f0a2a 0x164435e86d1187d 0x1df605486c50b1e) (w 0x1b12406ccc30d51 0x2eac2c88781081e 0x1df4097880d0da2 0x8840bd868f03f2)))))) (q (q (q (q (q (w 0x1a6c0a981d31962 0x1b460e9868e825f 0x1a523bec2cf025d 0x165435848298b2a) (w 0xcc250bc6c11213 0x1dfc502477d8efa 0x28a66a986bc8eff 0x113c225823b1731)) (q (w 0x103c3bf4a398aaa 0x24404582748eff 0x12c24f84b90016 0x113c2258a3916e6) (w 0x119c514877f0756 0x298e167869b1a4e 0x119c22584eb1471 0xc343a34ac18756))) (q (q (w 0x1dfc1f6876b15c3 0x360c2e4862f1582 0xb3c34d868b0152 0x5ec53185150a2e) (w 0x1b443be822102f2 0x4be09781d302a6 0x27ec1d18cc7091d 0x18545248517085e)) (q (w 0x29bc0e084d518ba 0xa640fc81330956 0xa3c3918221025e 0x283a255c2cf0267) (w 0x10d42d18c2f1492 0x12ac5df856b171e 0x4bc15182db0532 0x4ce0fc81330442)))) (q (q (q (w 0x4cc28a84ab185d 0xa646ba89be8267 0x7e42fc8ce90957 0x4cc1108173025e) (w 0xeac07f8a048ad7 0x28a41ea8a9708a2 0x327c283836d0d1e 0x100424685a903ee)) (q (w 0x15ac151885f0abe 0x54c0fc81330956 0x5cc09785f90532 0x292c2b7412f8442) (w 0x24fc1d18be08267 0x15ae231891a8957 0x168e24987cd148d 0x1a32368c9830929))) (q (q (w 0x29323bec68b02aa 0x16123bfc4910862 0xa64127825d043a 0x12ac55181f2843b) (w 0x12444a385a3143a 0xbe411084670926 0x124a4dfccb1025e 0x10dc218881f108e)) (q (w 0xb6c11089bf1112 0x32c4558812f1962 0x26fe2ca871a908f 0x2abc6588d5d108d) (w 0x211e0978cb105b6 0xa6417c82cf0ab1 0x4bc65882db108e 0x1d3e3a78bf28ab3))))) (q (q (q (q (w 0x211e3ad85970e35 0x156417a874f19d1 0x2fd467442f583f2 0xbd609782f505f2) (w 0xc143a7c467128d 0x268440d893f160a 0x24fe0fc849f0a42 0x278c4f785491079)) (q (w 0x124c248894703e6 0x211c49f851b08ce 0x156417c81bb137a 0x4bc17a8295059e) (w 0xbd416d88ef025a 0x1d3e3a784aa83e7 0x234c1d1854b11a1 0x119c5d184510926))) (q (q (w 0x1d3c4448933086e 0x6ec4de823b0d3a 0x4b40c4829505f2 0x15640f98517025e) (w 0x119c24941f385ea 0xb6c0f988ee8ab3 0xbd416d8aaf05ea 0x1474348412f825e)) (q (w 0xbd62ca872483e7 0x1c6638c84090e35 0x1d3e3a6840f0d75 0x1a44444c5190c29) (w 0x34dc34e493f825e 0x125401880fc9343 0x26f616488f88063 0x298e11c8691115a)))) (q (q (q (w 0x1a72537c5190e3d 0x10243ab4a978812 0x29bc3484aaf8ec6 0x24fc0978a631583) (w 0x298e2c6877a927f 0x26f2572c58d0f01 0x10524dec239093e 0xb2c5b78c051822)) (q (w 0x24fc6588239137a 0x24fe1188bc0882b 0x18524dec3071411 0x10546804a098472) (w 0xed44d544158d52 0x108c62484949663 0x272c48a89aa966f 0x62c6534b498772))) (q (q (w 0xa3e147841496df 0x112a4a2c2951289 0x1dbc3ba4b7d8772 0x27f2147c415051e) (w 0x884348441583e2 0xee45038a388edf 0x281e14a8b6e93fb 0xcc45b7c2cf051d)) (q (w 0x2e662cb875a971f 0x26d251cc4671471 0xee451c49ff93fe 0x4b40b988469473) (w 0x2eac51c88469757 0x1a44097812d093e 0x2b64063817e9757 0x362c51c417f8772))))))) (q (q (q (q (q (q (w 0x5fc5f0c3b908ce 0xbdc5d5851703a6 0x2dbc348812f05c2 0x124a0bfc28f171e) (w 0x206c1cc8423103e 0x127c2908847144a 0x2dbc348812f025a 0x74e147817f171e)) (q (w 0x4b41708be10d39 0x5fc5c781d30486 0x2dbc348812f051e 0x90e3be868e83a7) (w 0x74e1478d5d03a5 0x74c5b78519186d 0xbde2ca872083a7 0xc343bec3911301))) (q (q (w 0x2eae38d87171037 0x165c3a0881b0eb5 0x1c64392481b9756 0x86e10d82f89757) (w 0x2ac2124c7a70491 0x74c147817f0cca 0x259a0bfc1d30a26 0x113c22584b70096)) (q (w 0x74e1dc84671472 0x2dbc348812f171e 0xa3c0bf817302f2 0x12ec5ae49678ede) (w 0x74c06984b5077a 0x259c1678691025e 0xa3c5c7876f02fe 0x5fc28e828f05c2)))) (q (q (q (w 0xee41ab87ba825f 0x15441ed8a3682ff 0xef455e823b019a 0xa3e066886683a7) (w 0x1b9225ac28d130d 0x6c225dcd4b1a9a 0x1e1c3a941bf837e 0x1f642c687450ed2)) (q (w 0x7bc0f184dd0a2e 0x1aa44878127058e 0x8dc09786910012 0x474510474594d6) (w 0x1d163a287228ea7 0x12ec0a988cf1711 0x1d4e0a984bb0ea6 0x49c16381dd0c29))) (q (q (w 0x1c8c3a28a6b046e 0x24d412e88f88e8b 0x23e23c3c239115a 0x8e44cd849f1846) (w 0x8e4424893a92cf 0x36409089669093 0x1e1c4248d730016 0xd5429047458e8a)) (q (w 0x1d146744a3986ae 0x292c4158b5c8e8b 0x247c5998b349497 0x12840948a3903be) (w 0x8dc06689308943 0x2c250861494d7 0x2ac62c686c08943 0x14643a28a6b0941))))) (q (q (q (q (w 0x4a44b34abd8c2a 0x2af40e98b338016 0x1b9255ec7450902 0x1eec22b86ad15ea) (w 0xd5c05080d30896 0x74c28b800b03f6 0x4bc240871f0772 0x74e55e87450e46)) (q (w 0x12ec52580d31501 0x1d1409781d302a6 0x2f7a0e9cabd14de 0x29f20fdc153017e) (w 0x1c8e05c88991056 0x128644481d30942 0x1d160a9885d03f5 0x2cca2cec59d12a1))) (q (q (w 0x74c25087870e46 0x169422841d399d2 0x127c02686670943 0x1a5a333c99b058e) (w 0xb5c0c14723825e 0x21762c987309057 0x3e2333c2390ccd 0x208422884211102)) (q (w 0xa34345489986aa 0x1c8c348869f130e 0x15d42e381429503 0x15d610a839100c2) (w 0x2a0255ec3111675 0xb5c35547a18f42 0x74c3d0816502ce 0x32f46554a818e46)))) (q (q (q (w 0x74445b4b3380ca 0x2a2c59dc2c7166b 0x2fc0a880551666 0x2632599c691042a) (w 0x347c66d8391061a 0x2d041a2835706aa 0x31c3338b5d8012 0x1cfa5b7c1d31502)) (q (w 0x2dbc37685751686 0x1a4405080c70cce 0x74c3918a811666 0x1f3c5cb4b338012) (w 0xd4421047cf8f72 0x115c1d98451146a 0xb5c44c895115b2 0x9dc5ae8273037e))) (q (q (w 0x243488215130e 0x1c8c5408b331092 0x28cc3b241bf83a6 0x1da44a8859308ae) (w 0x8545998849037e 0x1cfa0dfc6910e46 0x2c1c8864506a6 0x113c22887cf0912)) (q (w 0x115c3d3889b1006 0x254430286070c12 0x8540e981bf05e2 0x4a40dfc6910e46) (w 0x1cea0dfc1bf14ea 0x1ba45a0857506aa 0x28406380bf0cce 0x247c29045758012)))))) (q (q (q (q (q (w 0x11c02284510b4e 0x347a3e7c15100ca 0x22660048b4106ae 0x297414d81811a05) (w 0x15d442487cf05ae 0x74c3488481025e 0x10242008a810e46 0x1eb45a841bf837e)) (q (w 0xbc414d860304da 0xb4416a81d1031e 0x328c0058237058e 0x1c8c10a81d3037e) (w 0x6fe55b8a810d22 0x74c5f282d70d8d 0x57c0b281531502 0x1b1a2bac723037e))) (q (q (w 0x1b1a3e7c121022e 0x15d43e788690226 0x1c8c0df816502be 0x179c17841bf8d46) (w 0x11cc50c868c8aeb 0x1a641aa845108ae 0xeac22b89ba8bcf 0x206a3e7c45508a2)) (q (w 0xd546c284090902 0x1a6c20487cf06ae 0x6fc05087a1018e 0x1e2c178872e8f43) (w 0x191c320860b1136 0x32f42288457090e 0x54403280470f0a 0x190c2954785825e)))) (q (q (q (w 0x190c1c885e68c87 0x244a2f3c4c1042a 0x21a61fc83fd0772 0x179c20084090d36) (w 0x115c4a845e78d22 0x1f963f2873e9227 0x244c228834506aa 0xee461d4951842a)) (q (w 0x1004204869b07f2 0x179c38e86ed12a2 0x4bc3d087850d2e 0x179e0df869103a6) (w 0x59c3ee8be50d15 0x179c0a984810d2e 0x28843ee45e7825e 0x2c4cf83308f0b))) (q (q (w 0x285c5748a288f43 0x35e24a8c00b0d6a 0x328c00586990fa2 0x9dc146839112a2) (w 0x130410a89870c86 0xa3c00547d18d22 0x1f4420084090d36 0x1c8c2f381bf0d3e)) (q (w 0x12043c2800a8e47 0x4bc2f3872302a6 0x2fc0b186b28bcf 0x54c086814f0d9a) (w 0x346437241638086 0x165c28b86a08e47 0x190c1c886950d32 0x6fc34b82150982))))) (q (q (q (q (w 0x1cfa3c2c12f0d22 0x171c28b814100c2 0x361437682f10c06 0x48c10a80ff0f0a) (w 0x4bc34881bf0d2e 0x2b3c46947858bce 0x285c514817f0772 0x21a405080c70d5a)) (q (w 0x100420484190d36 0x179c02581230f0a 0x1a6a0bfc1d3037e 0x1e16200840907f2) (w 0x35e42aa8517093d 0x116c12486048fa3 0x1b3c2ca8a1905e2 0x24404987d10e2e))) (q (q (w 0x1e8451684c10256 0x9dc1c88393072a 0x166c26089870c86 0xd143f2412b842a) (w 0x47c58387bf0dda 0x2c6c289130126 0x4ae34882150256 0x4ac45f89030f09)) (q (w 0x6fc2f3869702fe 0x1aaa095c12f03a6 0x1b1a0bfc10d017e 0x5fc0a741bf8232) (w 0x2a0dfc1bf0086 0x45436342499496 0x59c0df82490016 0x4ac0a9816502be)))) (q (q (q (w 0x1a8c09785e70d2e 0xd5440d8d848257 0x20ac34d87cf06ae 0x53405080bf0e96) (w 0x4bc03181510fc2 0x6fe09581d30902 0x8e439a851910b9 0x2972124c1db058e)) (q (w 0x31c3454395833e 0x82c1048a7904e6 0x31d417782f104ee 0x76c16382390012) (w 0xecc28388c688b7 0x2264228844f06a2 0x12241d3840908ae 0xe4422d86091006))) (q (q (w 0x29740cf851f19b6 0xb5411c82490a32 0x92609781db058e 0x223c0c88cf904e5) (w 0x165c28c873088b7 0xd5440d45078e2a 0x179e24087cf06ae 0x2e5238bc5191a51)) (q (w 0x66410b84a909be 0xa242d785dd0c9e 0x16ac00185b50516 0x226c3d387b90afa) (w 0x18f4320863f0f1a 0xd5469240038982 0xe4422b845106ae 0xa26fc489090a)))))))))) (q (q (q (q (q (w 0xd42f380b1015a 0x146451445ab89be 0x30bc4ab84208b5f 0xc1c1fe83ff0772) (w 0x1a6c2d780c708b6 0x13042be828d0b56 0x191c30581f904be 0x18fc3d3863d0f1a)) (q (w 0x14646c2445b89be 0x141c38b845b09bf 0xee428c8c2e88b7 0x1a6c2d780c70f0a) (w 0x92422d84090832 0x4ac0e9812f037e 0x9261da8550837f 0x206a22dc1290a0d))) (q (q (w 0x34922d5c51f0a32 0x2b400184890722 0x14642d58d290162 0x1a6c0fc84810a3e) (w 0x31c3dd400384be 0x30bc1dc80db0142 0x12c28f85191a52 0x6fc09581290246)) (q (w 0x1a6c2048002815b 0x4bc22d8123015a 0x4ac0df8129006a 0x4ac0df812909be) (w 0x77411b82c68007 0x23c5e08a7c815b 0x164c39a40b192de 0x164c36040db8e62)))) (q (q (q (w 0x115c57a81bf8d7a 0x2e605c808f11ba 0x2e4136827713d1 0x67c06d8409046e) (w 0xb540588d1f031e 0x2e605682d1093e 0x77624f8a93185d 0x2e626080b90a32)) (q (w 0x9b6066839514f9 0x77422a83531201 0x9b6066826d0776 0xb542c980b10ed1) (w 0x2b4168849f0eca 0x2c13680b909be 0xc09581d3025e 0x9dc24c8678815b))) (q (q (w 0x9c42aa85570322 0x1304198855104ea 0x9c42ab899c8163 0x1c742ca87690aa2) (w 0x49c3c280b10e5e 0x2c048808b0126 0xe0978003015a 0x1c8c0b2815f0d8d)) (q (w 0x1d4c3a282d7015b 0x2e6239844e8163 0x4340b281670d55 0x7ee00481fb02c6) (w 0x2002089c1130159 0x7ec43c426d9442 0x1c5a0fdc15304da 0x7ec058850702be))))) (q (q (q (w 0x4ac0e9812f0006 0x1f82001c6a70d46 0x5a45f240b180c6 0x241ab8b408257) (w 0x7ee4b3800a83a7 0x28ea136c7b10e51 0xe5611c850d0cce 0x143422dcd230d49)) (q (w 0xefc0fd44df8006 0x7ee24f871f13aa 0x7ec0018395186d 0x144c24f84df12b6) (w 0x16443bb41fb8006 0x14340fd439597ae 0x117c36641fb8006 0x24c2aa45078e72))) (q (q (w 0x2ad40fd40938122 0xeac22b844a8b27 0x18bc31e83e7090a 0x1840a085c90b8e) (w 0x3fc02581231a52 0x3614692830d0016 0x10240fd80030a22 0x164e2c986910d36)) (q (w 0x191c2e7813f1a51 0x106451445ab890a 0x244405080c70b56 0x112c4fe845708de) (w 0x25bc005804b0232 0x3fc2c983b9105e 0x7ec26f849f0126 0xfdc0030a26))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150666050926625734753),(9,827042477460455760500823244872),(14,126455515504777),(24,557138306461838825513752363142),(36,133605092581515),(41,66498447071048940483936394),(56,113261375897743),(57,963870386419859607),(63,6937411062853300203674309803769935),(65,534854176828936409132123234440),(67,116560246309013),(73,133605830647955),(78,544757696257681158551681302668),(82,869295344000442415),(86,864778000343506977),(88,7932924206644854997131),(92,139102315061402),(109,133056612008000),(111,8929066404873044705419),(121,64987511270063823201181838),(122,55617118610871343442477204),(128,1841989291971141638),(129,120959836577949),(137,475425498197522270584937652257),(149,824246153520562329),(150,106115153797167),(151,16644579511),(152,121508115734677),(153,8523224525001301680266),(172,1040437629345521831),(177,475424289308596144650454564897),(191,55314223010125689078906904),(195,222104838832168),(206,8929188004810353401995),(215,9187577560622870315190),(217,55012618834602977764950150),(223,133056611680280),(228,1508763056686546982),(229,136905573990569),(233,8929282595248149840011),(235,102815948431406),(238,1053968769125638291),(240,160949132097932079029763121166),(246,1135013221251162159),(249,1892398),(250,968386083359547545),(253,614088990132322578470288498720),(268,106114953126063),(269,869295894897696928),(270,9187564022332707479729),(271,1085473625149415592),(272,123158255820847),(273,8855306451275415355552),(274,131954281685166),(275,6288294749438710112992674367979542),(277,17833685210871661313736710),(289,86871888822305),(292,1099011914171326642),(294,279805884750272098667825020966),(296,131953072807985),(297,623997044361407791257462661287),(301,4206335084793312657414),(304,7600923311624432263215),(310,8486466157489234174016),(327,118761685704851),(331,136349643120727),(336,106115288506521),(337,139104932995265),(343,1116998273120780461),(344,1116998273120780440),(345,1116994424628682904),(346,716158662750707862),(354,123158187483167),(366,2064499),(378,136351925076083),(379,131953878524016),(382,216059672625224),(388,3579060206902842753046),(391,36574286124867380446691360),(396,1040450275608486038),(399,26296202859679909463449614),(400,977398780709625990),(408,1982650),(416,7600923336362504347663),(419,100949475365906288218857486),(432,13245271208861257801798),(434,517249968773450285720801619279105248075823),(442,133605092352135),(444,1008906933858443360),(448,972895731106586831),(449,138554707198038),(458,9298194954326089850951),(460,123709286916303),(463,1139543211977154769),(466,131956429430990),(467,12987016787981905813536),(471,12618090908207934595091),(485,931043344219167655751412285492),(490,128657223270486),(492,75264635291046463315312792),(495,1974458),(520,8855401009271242760281),(522,9298239979326644011164),(528,119311441690777),(535,136904298930380),(537,136903761952921),(556,1837537373954220104),(557,1982698),(560,4575211411229903487004),(566,14832697501),(571,9187491980133442781341),(573,1121520016233332893),(581,788217906391597191),(590,9335147005214604058805),(592,139104664240282),(597,614090803336724210853124243608),(602,299615645461891771488432029721),(605,864778000075071521),(611,33853797224871843798024232),(612,1441218405574565920),(621,1117024664621359272),(625,8486430102296889712670),(628,130305953980587),(634,13577366650333239574576),(635,37783101318056363772248104),(636,5050916749138479476598237398941900),(640,1914091971288039472),(641,9335174031211086110920),(643,9298023790046486437952),(644,932332544376094859),(662,3579060201952221806617),(663,12416549032),(664,16443654365),(667,931039112868091513011654033446),(670,93696068076206599713513494),(684,139103322112160),(685,1292558934397468686),(689,1121529913046163637),(693,132506252452049),(694,136355885244595),(695,8523224525001234464906),(698,2398292928205697630240),(699,12282405030),(708,1121530463204868153),(716,1837536825339363386),(718,37783248837967956473675808),(720,14206428078128464511811598),(721,73148314112429463764107424),(726,100615985488010),(728,34456525915544702910005266),(729,222652312666118),(730,224851335921670),(731,224853617901608),(732,788217906391621767),(733,3023169),(734,3514655),(735,3547439),(736,3449113),(737,3514649),(738,3547417),(739,3383583),(742,9187573042176412975271),(743,3547423),(744,824242854582960266),(745,218256548134952),(746,220455571390504),(747,1783493629810917434),(748,1598813605334491183),(749,990905727810945158),(752,162183602864200),(753,164380478373928),(756,2548015),(757,3481903),(759,34155991687194967395319822),(760,826975985876267147094949167174),(761,1819518576525467666),(762,3055923),(763,1589801458478759958),(764,1121520015226888345),(767,3547447),(768,111228887008355488753393767),(773,3547457),(774,3252579),(775,299608391316660265001536274438),(776,100957481266335730660638790),(777,3318099),(778,16913416426),(779,224306009833544),(781,972895730502123655),(783,1508768004556062768),(784,87971601784979),(785,3481935),(786,3514703),(788,3318105),(789,111225344855148633803726895),(790,3383639),(791,3449175),(793,3514711),(795,7896026202252887867535),(796,138555109621880),(797,1035943925054292115),(801,34155991763778153507848224),(802,1053958323832209555),(804,238048629882912),(805,34456525915544701768908806),(808,2941281),(809,3449191),(810,1400676665629884454),(813,12953387165),(815,614086269569752754112901161119),(817,7084261359569871495198),(818,1085473625350676640),(819,76473524244175849056845963),(822,139102315413658),(823,100061396852759),(824,133605831188693),(826,1896081971361808440),(827,133605831123122),(831,1508723469435748366),(832,76473524289237686672859340),(833,842260551895761030),(834,8634098644228005576842),(836,3383631),(859,963870386016215063),(872,1013424279059169433),(877,9298280515572252205233),(878,9298275991627162722397),(889,133056611729438),(892,105558351282222),(893,7600896314770914394139),(894,12987070831177165439005),(898,123147517157401),(908,8265105217604838694970),(911,16913350842),(915,85765866643483),(933,1117015867252736089),(935,8486466127797655748697),(943,133056612270176),(951,123158255820974),(952,138554707198091),(954,16913326266),(958,279803768576640410460558196758),(959,1085491220019675289),(961,105560699969583),(963,9298276039460415529135),(964,14832836817),(965,111228259737963051740880976),(966,3383655),(967,2941249),(968,2629919),(969,1445673074652561430),(970,31435871654537908059422734),(971,9150621011627119288416),(972,9150621011629736509529),(973,69518842983037269615321177),(974,4464580488031405129753),(975,871584749913088801011032358944),(977,2941215),(978,1292568830941724704),(979,3449209),(980,1445722007819452472),(981,133605160050886),(982,3383599),(983,3088671),(984,8486466149785069477952),(985,299615645461932311582263738393),(986,36574286124865180886564896),(987,12654903332112488210463),(988,13872496542763753201752),(990,279803768576604364068803043350),(992,806232304901111955),(993,36573843430029008950460454),(994,36574286084320138245832736),(995,3481959),(996,1117024664621293736),(997,111610229284998),(998,119311240405195),(999,61056435924611024069853206),(1001,37480722275694266527842348),(1002,11142297321521979711530),(1003,11806425149669892284448),(1004,138554707411056),(1005,968386083359498375),(1006,123158188507169),(1007,1094477525801844870),(1009,11437526296992653131814),(1011,118211527385238),(1012,837771247731761298),(1013,995401079087431744),(1014,914316493377355804),(1015,123709823385754),(1016,1121523864993988761),(1017,1139547611231568050),(1018,2398292919958622093326),(1019,106115288629401),(1020,1013424278857834649),(1021,968361891486441614),(1022,968361891486449817),(1023,932341340871843994),(1025,3514721),(1026,2892097),(1027,1445708812874547232),(1028,1085491219751575712),(1029,24181431311148993462222862),(1030,2064618),(1031,3449143),(1032,10537361542),(1033,1008892636516057146),(1034,1013428677173059743),(1035,76473745650166570851860680),(1036,123709890896079),(1038,1139534414675706009),(1039,139103322218696),(1040,139102114128026),(1041,133604823875718),(1042,139103321718938),(1043,1445681871819423758),(1044,1523827),(1045,9335061413179231051928),(1046,87421577478278),(1047,10671579270),(1048,3383607),(1049,4464634531777360625696),(1050,11843201539279130247199),(1051,19647073926779507122053142),(1052,2810167),(1053,1292563883072208918),(1054,9335065930524431892640),(1055,2810143),(1056,26599578080260235488083990),(1057,3088727),(1058,2547999),(1059,128657894359136),(1060,73450729886136376067539078),(1061,1292563332980850710),(1062,16980353224),(1063,9150593984536427307062),(1064,2892119),(1065,9150593972441799458873),(1066,932347937941610635),(1067,869296444988956825),(1068,788217906391629963),(1069,720663362091032723),(1071,1139547611231617208),(1072,194068164771872),(1073,102815008735374),(1074,842267148361449518),(1075,118761685434515),(1077,102815008776326),(1078,842269348257251467),(1079,932341340804694166),(1080,113813077770374),(1081,1139547611231699122),(1082,2398292928205429145614),(1083,118208238706835),(1085,2892111),(1086,29319698112943135964528654),(1087,9335174030110500782264),(1088,14832279698),(1089,1139547611231748312),(1090,2744607),(1091,26599578080260235488075790),(1092,16913416367),(1093,120960373612683),(1094,1135007723425087518),(1095,13208413754460270542886),(1096,19647110820264355939139598),(1097,7563885732483294199948),(1098,14508844000472858901004302),(1099,8486340030308973068315),(1101,3481969),(1102,1053957775351300234),(1103,113810124980367),(1104,1135009373095297180),(1105,968361341193633926),(1106,118208171532426),(1107,16624574905800796888285198),(1108,73450877460088965743984778),(1109,8633918497494601515146),(1110,1859759),(1111,138555110105300),(1112,13872496542762679066649),(1113,55616823422433217888854151),(1114,9150639008432972570679),(1115,2398292928205697581070),(1116,1116998270905163831),(1117,120960373448863),(1118,133053122240658),(1119,85222285721734),(1120,13872496542762075086873),(1121,13208332681418425950255),(1122,932333094467453063),(1123,9335169527061367455956),(1124,11806461178466844147744),(1125,13872496541113814548536),(1126,1035925232752582790),(1127,96217938935951),(1128,76473229078266168074403995),(1129,139102315430088),(1130,118211057508499),(1131,1053955573241077907),(1132,1445686270402904086),(1133,2398328961401299927062),(1134,120960373448851),(1135,139096073543773),(1136,102266796662930),(1137,1103514963975757970),(1138,716156463526002822),(1139,87421443301514),(1140,102816283967647),(1141,106115422912680),(1142,1013416029702013078),(1143,139101174399144),(1144,123709555335328),(1145,1085491220020134095),(1146,131945757810735),(1147,16645005533),(1148,9298276039463032750258),(1149,83568722632727),(1150,8302003222551797006486),(1151,8486470663288824971407),(1152,8486470663288824971398),(1154,1013428127551529110),(1155,133605092835482),(1156,102264782872600),(1157,7969961830324536705174),(1158,123709890961623),(1159,131954280636463),(1161,8153897778126350843936),(1162,123709622509772),(1163,7084297404314104045593),(1164,968389382498336903),(1165,132506252378321),(1166,1139543762403958971),(1167,1090000867967975594),(1168,623997044361407791259610415304),(1169,15101305032),(1170,13872496542762007986201),(1171,31435871654542306642878486),(1172,9187577558973267247304),(1173,1121515066820534441),(1174,9335151511563212128465),(1175,9335151511563212128460),(1176,8486326530506415587462),(1177,100616656593031),(1178,134156727500975),(1179,711652309847171095),(1180,8539496118570289373311757392994342),(1181,1094477526070509718),(1182,123709555318944),(1183,6899906540717217251495),(1184,1013430876666159264),(1185,1094477526070542490),(1186,8929264569304701395113),(1187,123709823721632),(1188,139104060383445),(1189,1974350),(1190,1121530462131003561),(1191,1103503417626951836),(1193,101716906573991),(1194,133605160050838),(1195,139103993176218),(1196,1053937981860438159),(1197,133605831123098),(1198,1013412731167121555),(1199,12986944727638752886809),(1200,118211594494102),(1201,1400655221998616608),(1202,26599578134303431016529942),(1204,9187568552321285021865),(1205,14094540954),(1206,10551929440923711389721),(1207,1094498968359362743),(1208,139104597278893),(1209,1053963273178300620),(1210,16926990841650492131688462),(1211,15906275496),(1212,1080987619922960590),(1213,8855450584058294812829),(1214,1135037413930541228),(1215,34155733486843123370377230),(1216,29319698144468883111936022),(1217,123709622419609),(1218,9003105611335123452051),(1219,299615645461891771489036132384),(1220,76171514204269011489185972),(1221,87971601817742),(1222,29319698112943136233275424),(1223,1544765462205054998),(1224,26296202859679909463449626),(1225,134156727894231),(1226,1544752266454679566),(1227,26599578134303431016497166),(1228,26599578080272879938953242),(1229,8966176068551893532811),(1232,123155906789409),(1233,9298276039463032791218),(1234,194068164837408),(1235,914318695958003851),(1236,118761685926023),(1237,8486475169637500305608),(1238,133056612319334),(1239,75264635363109005894017224),(1240,1121520017039089872),(1241,623996742240588306150480822446),(1242,8486331036855090659496),(1243,10551929453568162258970),(1244,37481017459623294560436276),(1246,118761684787223),(1247,123157785501792),(1248,842260551761551502),(1249,1121530463808970968),(1250,86446313615642170845552665),(1251,1139547611231781084),(1252,76473745663680668939780273),(1253,129207717478605),(1254,1080992019110232231),(1255,1445708812874612768),(1256,73450729886136926427529384),(1257,129207381934285),(1258,9298276039463033012434),(1259,36574286156395326617550880),(1260,75264118786712700272099528),(1261,1121530461929537689),(1262,16913416433),(1263,115462278439051),(1264,11437373169657520209951),(1265,131955691233486),(1266,3579082729848245256224),(1267,207262304370720),(1268,4464580488581832179744),(1269,106113543676046),(1270,1139544312227045589),(1271,1139544861982859464),(1272,100949475365906288218857546),(1273,98416425255046),(1274,1040450275608510671),(1275,87971601760395),(1276,96718234826095207838384153),(1277,9187577550725185020087),(1279,8486331036855090684078),(1280,14765211731),(1281,1121529912979284173),(1282,26599578134303431016529945),(1283,8929093428670369226921),(1284,1135035761508671667),(1285,12618009843415447429145),(1286,188570606698528),(1287,1139547610761756872),(1288,14764630091),(1289,34155991687204313848217632),(1290,13208337187768711700559),(1293,1589827849979445286),(1294,9335169527061367455961),(1295,1441205211435040793),(1297,2908499),(1298,1139544311555875029),(1299,123624987840968476690931730),(1300,128655343943704),(1301,116008611299462),(1303,1094492920508293259),(1304,129207381475467),(1305,129207381745803),(1307,74961665925842512922214550),(1308,1080990368030638219),(1309,76473192009122789901680778),(1310,26296534905579585849786399),(1311,1139544311220289714),(1312,1040450275608092807),(1313,8929066404872709161106),(1314,118207768879242),(1315,1089992070465749194),(1316,1090000317541171405),(1318,1085491220020101280),(1319,12618036865563303231567),(1320,1085491220020125856),(1321,73148646126795141430788234),(1322,73148646153821141134328012),(1323,12416549031),(1324,1094477526137757862),(1325,139100771745960),(1326,16980074664),(1327,950346942818476170),(1328,1139544862318362829),(1329,138554572169328),(1330,8929264565456209174663),(1331,136903762043084),(1332,1135044011537080521),(1333,69521167570066619963170950),(1334,66801121355898407332552840),(1335,16912957615),(1336,1121523865061171353),(1337,626472924366146514227314466984),(1339,1099011913835569335),(1340,73147908135406415270502539),(1341,181970382438406),(1343,1121514518809747640),(1345,1121523865061089449),(1346,1121523315305275561),(1347,7969961829221534875782),(1348,1121524413810245804),(1349,842273747645841542),(1350,842273747646120104),(1351,8523238036351483216022),(1352,9335174031209408135340),(1354,1139547611231781064),(1355,123153423212631),(1356,1139547611231625431),(1357,3911052058430999183366),(1358,114912522731674),(1359,195166803951656),(1360,6715326495144419672203),(1361,129207180632271),(1362,1089994819244777677),(1363,9335174029561080512725),(1364,9187564044322335940742),(1365,76473708765686172778922184),(1366,968384983109550214),(1367,9298167937122211668057),(1368,133051108532248),(1369,10551929453568162258958),(1370,102814740267142),(1371,12550627462),(1372,121510599155912),(1373,1094503914618151051),(1374,9335020891779043483802),(1375,1121529913046376658),(1376,16912957486),(1377,1094477525197996179),(1378,120960373448883),(1379,1139544311555858619),(1380,869291496448450713),(1381,34156139369260888915304480),(1382,1040450275608486035),(1384,9335174031760506552529),(1385,1139547610023592096),(1386,16926990841650492131713038),(1387,1121520016837714127),(1388,69521167673662056447795350),(1389,1121523315305357481),(1390,12953542824),(1391,1135041812513890484),(1392,9150512868060786516039),(1393,824246703410585742),(1394,138555109081203),(1395,116009685147786),(1397,4612122915974116933661),(1398,1116992773347090489),(1399,1058448728716075162),(1400,1058448728715903115),(1401,102266796220470),(1402,544988887400325145),(1403,1445681871819456526),(1404,1842004685268148230),(1405,9150404801458388541468),(1406,123709890822301),(1407,122113313990048936395923488),(1408,115462278439071),(1409,102816485294234),(1410,133605831155925),(1412,1932165742687092768),(1413,614086269680446730454357508248),(1414,34155733468823776722681870),(1415,108202661326189092844003375),(1416,76473745663680668939780263),(1417,119311106113690),(1418,1135012671227527324),(1419,1135012671227568284),(1420,6899906535768877908119),(1421,8966135548799832473746),(1422,8265118731706551247004),(1423,133605831139506),(1424,133605831139509),(1425,8966135551548611543186),(1426,1117027411990945979),(1427,73147133372170714242826386),(1428,1135039063399309484),(1429,968376734960574611),(1430,1040449725651321031),(1431,1445686270402904102),(1432,73450730016758360065032392),(1434,6309079233575879180302),(1435,1094498418939207840),(1436,4169256920475479834638),(1437,463043377573595008880301309966),(1438,116009148244110),(1439,139101778206877),(1440,73147908202978552159813771),(1442,963870386017198219),(1443,824246153319137418),(1444,73450914547254989636092104),(1445,1089992620221554834),(1446,38884259824927671001538078179396411534),(1447,8486511180284925698087),(1449,1049465171377447046),(1450,1035947225669755014),(1451,9335174031210683580598),(1452,86866720579599),(1453,113260301246479),(1455,129207717437594),(1456,26296534901072136723750926),(1457,279800745413397013714170011662),(1458,8264857502583775559738),(1459,255042247670909137507758366745),(1460,12322934001327489499150),(1461,12617969311018801094687),(1462,1013397337601654926),(1464,75264598406562216347639958),(1465,837756402579759239),(1466,73450730012249808406995078),(1467,788217356300238983),(1468,968370137823658119),(1469,968383331963191431),(1470,133605428486346),(1471,1974499),(1472,9298276039463033053394),(1473,7600878270131204579382),(1474,8486321976872633163830),(1475,9298217483318403915915),(1477,1121502421899878560),(1478,65289927304997658451706002),(1480,623997044361407791257462669479),(1481,129207381500043),(1482,13577348635934797389872),(1484,128657893621819),(1485,8892393620597372297385),(1486,9334917295240631271576),(1487,1085491220020134100),(1488,120960373448861),(1489,129206240559238),(1490,255041945181199821217651351566),(1491,1121524415823773900),(1492,138550948642846),(1493,9150593984536695742522),(1494,9150404799260976144438),(1495,824246153117843594),(1496,1121523865061171383),(1497,1117015863091470423),(1498,5829855740962542395422),(1499,134704335896755),(1500,7896134288640320413774),(1501,8597218685024632193230),(1502,1094503367748239538),(1503,8929061902373466046630),(1504,824257699600760999),(1505,1085491218744606873),(1506,1974318),(1507,10335526995),(1508,8855364996965891448886),(1509,123705796829338),(1510,1013428127618662560),(1511,7600878300365559554063),(1512,12987016787981637378080),(1513,1008925627905581208),(1514,108202698242195238399959087),(1515,9298194954321929101383),(1516,101167351849095),(1517,824246703410618515),(1518,75264635363083714307678375),(1522,824246703410593945),(1523,1099011915244781735),(1524,136904768422069),(1525,6715326496793754263686),(1527,76171477315281164759933111),(1530,106115422953655),(1531,1135041812513841332),(1532,9150548930945954291766),(1533,5111783788315420822729688700616904),(1534,13872496542763753201720),(1535,133605160050823),(1536,1914091971019407408),(1537,129206710657163),(1538,1094477526137757831),(1539,6899911046515666509959),(1540,136903225057464),(1541,75263934283211826116313222),(1542,623997043402050974995499638963),(1545,13208413754460270772262),(1547,968375087236694151),(1549,9298280542513306992820),(1550,1013416031379914905),(1551,1013416030842986649),(1552,9298262528113656627335),(1553,1094498966815826101),(1554,2398328957552807952398),(1556,8486430115490425069607),(1557,126447528566823),(1558,126456051392551),(1559,16242262202),(1560,1139547611231748280),(1562,15704998003),(1563,1917114),(1564,31133418915283601272815641),(1566,85772108308513),(1568,255032272593907155633241767950),(1569,9150620988537844391975),(1570,133605092442262),(1571,133606300901577),(1572,133605092892873),(1573,133606300901530),(1574,279803768724178316658479456278),(1575,12322780866295170981919),(1576,100949106358957323512569887),(1577,11437373169657520111647),(1578,1139544311555645621),(1579,720663361889624199),(1580,1441214007527989280),(1581,11437247068317056942099),(1582,1121502422369714342),(1583,8265069139324829949967),(1584,23878056036510077672480790),(1586,279794095952431733781381193750),(1587,972895731106341011),(1588,9150688561780017922200),(1589,124806113878154),(1590,12322888959833724805134),(1591,1013416029702013070),(1592,1950111969327906841),(1593,1824026575072108616),(1596,1121530462734844057),(1598,123708011421850),(1599,792729753094307879),(1600,1013429227197423769),(1601,23878683279857277890461727),(1602,9335169527060628766873),(1603,1013430876934668495),(1605,138552827338838),(1606,1121520016233693344),(1607,927837190884548746),(1608,9335174031210683621558),(1609,1823983689688825871),(1610,7896026205551489368087),(1611,1139534415280013472),(1612,1121530462734917785),(1613,73753441132027985081565363),(1614,1089998668676251814),(1616,76171477315281164491440278),(1618,1013430876397731993),(1620,9150512902143969075257),(1621,3579064711051689197600),(1622,170978420654112),(1623,157784281120800),(1625,76169411027718040785748122),(1626,9187573052623585460403),(1627,626472924366146531820909822121),(1628,10552357313124948500506),(1629,136345952133207),(1630,131955220553809),(1631,106114953125934),(1632,128657893859424),(1634,138550679789622),(1635,9298262516566905512115),(1636,1121529362955043000),(1637,3210026233041166532633),(1638,83567246254135),(1639,100065759207481),(1641,10551893420373096783894),(1642,86441406191725022686732313),(1643,1139547609419415666),(1644,35365286342613526883942406),(1645,133056612122702),(1646,100063678832697),(1647,136351656190009),(1648,1950145502217715726),(1649,279803768724178326555694850080),(1651,1585388571379499040),(1652,2064570),(1654,9298086787111599726607),(1655,6491118844266153468700924303376398),(1656,8966158054153451397289),(1657,240186664156269352916145717279),(1658,37783396393906147640672288),(1661,138554572750960),(1662,138552291049550),(1663,9187564034979037544632),(1664,1523837),(1666,113252852031503),(1667,113261375897615),(1668,85768417058849),(1669,100615582834826),(1670,1022572930636008767783925579855),(1671,138554573144176),(1672,113643491624268673533354039),(1673,36573585126071831024304160),(1674,1121530463137374361),(1675,9187573050425635963059),(1678,10552249226735435120654),(1679,133056612188246),(1680,117651435413527),(1681,1917043),(1682,128656686399566),(1683,136355146842232),(1684,128655343992862),(1687,133605830860978),(1688,1916987),(1690,128655344189494),(1691,86871888371745),(1692,911200039874571547719789625392),(1693,138554169868318),(1695,7600896314764337471503),(1696,871584748658219275904130596896),(1697,12953534621),(1700,8855301930079440609313),(1701,864774697848676383),(1703,86871619936289),(1706,131957100331120),(1707,8855473044873370263623),(1711,9150512885652569923662),(1713,9298086840441269624910),(1714,9298122867041077305433),(1716,8486186877131357364311),(1717,1089973376754573478),(1720,5132066197314019215469570044534936),(1727,8965959893569615552647),(1730,128658297012326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573951,get4 s2573951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ee0fd850d0005 0x137e5d48ced1a7d 0x2fc2c9c1670d15 0x1f740a9814b0d2e) (w 0x16ae0fd8481025e 0x53c0b2816702fd 0x58e0a9804302c6 0x44e05681170225)) (q (w 0x42c08bcd090d2d 0x16ac3ee81630016 0x58e0fd8481025e 0x10ba0b2c16d029d) (w 0x208440b417f8696 0x12065f78c0483f7 0x16ae17f84ff13dd 0xb1a284c1230a11))) (q (q (w 0x159412445af83b6 0xe641da88fc8493 0x238c49743b5872e 0x240948b408bbb) (w 0x19e61a8844a8bcf 0x5f2360ca690745 0x4a42284717818e 0xccc191472386a2)) (q (w 0x1f5c10a88268647 0x1d161dd88dc8e6b 0x149a33cc67912e5 0xdc450e4753842a) (w 0xe623b4c425122a 0xd2c48a47778766 0x1e86543844e8f0b 0x32523ddc3550bcd)))) (q (q (q (w 0x1a041cc47bf926e 0x2fec4944397872e 0x1f865af89148fa3 0x2aac48a83b91395) (w 0x103c35a47e5883a 0x206e0b0868c9003 0x542413cb2b0015 0x2f4462485d968a)) (q (w 0x21e60918a3090d3 0x1a6a44cc445091d 0x21a400548c58156 0x240e59687aa91fb) (w 0x1242488c1710921 0x2bf4248495182e6 0xcbe19783f692cf 0xace17c82b31141))) (q (q (w 0x344450c06b02a1 0x3ec12b809e933b 0x7bc278499f81ee 0x206e40d868a9377) (w 0x1c0245cc8b90e01 0x1b941a0872f1882 0x8c00f83fc93df 0x285e0ab868c93fb)) (q (w 0x353c35c87050dd5 0x1d6c0af87308e0b 0x1b92377c6ef1433 0x1b3636686b302aa) (w 0x1a72355c15b0d55 0x12c42a645938b26 0x29c62644b18b06 0x5e423d4a2182ba))))) (q (q (q (q (w 0xa9c4958b8a88f7 0x28b628c86909257 0x86a355c1570d55 0xc5c3ed421b854a) (w 0x1b4c0ab86ea862f 0x1bc2056c0ad0e5a 0x186a3edc6e70722 0x164c34b461b81aa)) (q (w 0x28d610a82ec9463 0xbca525c423103d 0xe446a44a6995da 0x1ab40b086c694eb) (w 0x1a5a366c6cd0d56 0x319c5c64a7d9036 0x2a1e3ef88aa9503 0x1ad40b389cf13f1))) (q (q (w 0x1cf439487430e06 0x2a4e0538cd2939f 0x1a2a567c803074d 0x2c1e3498ae9814e) (w 0x1c3249cc2811271 0x854596c767032e 0x20ee41d8cd29667 0x53a5a0c5c10c09)) (q (w 0x20ea47fc0c111fe 0x183432e4b43814e 0x286a27dc49b09f6 0x65c5a1465d8932) (w 0x70e0e189c89437 0x1a3a3c8c79118b1 0x1efc37049c9942e 0x65c45346b78d6e)))) (q (q (q (w 0x229e03088868f7f 0xfb250bc83f07d9 0x641a14b51861a 0x2d6c18f43438046) (w 0x123c18184f896bb 0x13e62868511173e 0xdf25b7ccc9091d 0x105c30b49bd937a)) (q (w 0x105e1af84138826 0x133454283210979 0x2e26030837c8643 0x76c0948b190411) (w 0x2e2e4428b689633 0x2e3e002800901b1 0x2d063eb8b4101c9 0x1ec00a803d0b69))) (q (q (w 0x334c0a0820103fe 0x5603085c70f5a 0x4fa03dc87b090d 0x1d605180e500ea) (w 0x28e30585bf19dd 0x3da0ffcbb1025d 0x2bc2098c4910262 0x292430a45b58242)) (q (w 0x92c1c989b890f7 0x1214262859d079a 0x200c2be857b0912 0x2d0430286090f4e) (w 0x92e10a828d0fae 0x32aa1c9c39110f9 0x8ba1e6c391042a 0x52a117c55d0bea)))))) (q (q (q (q (q (w 0x203c62944c582de 0x494228455d8b92 0x17d6456896e8b3b 0xb1a43ec3ab14ed) (w 0x2272578c2370116 0x1cda5a0c127011e 0x4d42284b9782c6 0x19e2333c66705d2)) (q (w 0x5b417484670bba 0x21f62ab887c8bbb 0x6941904ba987d2 0x9c40f78a5697bf) (w 0x295e11c893b1286 0x6ca437c86f1139 0x6ce58a8b170312 0x9c25f0ca9910bd))) (q (q (w 0x2ac3804be38522 0x2bb445c4bed8d66 0x29562338a549173 0x270c576cbbb0b05) (w 0x20264048c969387 0xdfa33fc67f06f5 0x18bc31183ed1422 0x2acc05985c90b96)) (q (w 0x2fc6177872c9777 0x2fce61e85930e59 0x1ca25fdc2151425 0x2a41f44c0f9952) (w 0x55c36740a9881e 0x1dfa608c2d305de 0x338a57ecbc315fa 0xf8404f4c1584ee)))) (q (q (q (w 0x180c57f87f487c3 0x2fa257fc1430b8e 0x256442e4be984aa 0x18457b485d83c6) (w 0x89a57bc2150fae 0x217a113c5bf0bfe 0x49441245bf8866 0x205c5518586904b)) (q (w 0x11ac18183010ad2 0x205e04a824088d7 0x2bf20dcc1b9098d 0x2dfc69744c782ee) (w 0x232c3844aa3846a 0xee41204afd8e22 0x289c30e4c198776 0xf9c17d83ad0c22))) (q (q (w 0x165c344862d1a1a 0xbee18684890c7a 0xbba1d6c4230fc9 0x9745ee47938f26) (w 0x1c9414087148fcb 0x2f766a5872c944f 0x113a613c8bd0b69 0x169c4be4c3391ee)) (q (w 0x8540fe497d83ee 0xa6436d82f883fb 0xea619b83a88db7 0x320a2ddc5bb0c55) (w 0x1e440a04c3b842a 0x10841a788d2987f 0x49c322889c9883 0x16ec62c46458012))))) (q (q (q (q (w 0x23c04480f88b77 0x10cc15587f10782 0x135418082ff005e 0x3e60b689468113) (w 0x1fc610a8861074d 0x1f8a0f0c27f03c1 0x2b52430c28112c6 0x31924b1c27f02b6)) (q (w 0xe341a44c638156 0x2cec07f8c3e8693 0x10dc5554b3b842a 0x19f429b44318862) (w 0x285c55945378cb2 0x31e406c4c3f8166 0x247c30a4c67884a 0xc0c4f9850b008e))) (q (q (w 0x13541678921057e 0x8e40c48969150a 0x8c44758bb1003e 0x23ae11888ea8a17) (w 0x7b41bcc3790ec5 0xb3c56f8c670d22 0x7c28582690462 0x22220f6c239046e)) (q (w 0x7b611c81ed059e 0x1a72285c2391111 0xcf46064889997a 0x8e460d84d90602) (w 0x56c5ee49218462 0x12ee25d86b90dd6 0x1d5c3628bd7114d 0xddc3b186f71aca)))) (q (q (q (w 0x25a666383d8914f 0x2fdc1e083d10b0d 0x243c65e852a95bf 0x1f642e585171136) (w 0x4b4446813f0c2a 0x12fc06787050142 0x2b7c22780ff1836 0x25a411c82370462)) (q (w 0x9a454580c301aa 0x336a30ac23913ba 0x26b468f81bf1872 0x143452980ff0de6) (w 0x2b124eec5110a1e 0x171c31e895f08ae 0x16941ec4ac5827e 0x2b1407f844f17bb))) (q (q (w 0x11ac1e08d1f037e 0x16a2235c1f90a42 0x113c22888e309ca 0x294a562c2c117ba) (w 0x1bca5eec51b0582 0x27745628bdd08d6 0x8dc11c87050c2a 0x35406182690142)) (q (w 0x1b12235ca8b019e 0x11ac34e46159562 0xc34296875e88d7 0x26b468f81bf19b6) (w 0x147452986f301fe 0x30c11b82390a3e 0x33c348851901aa 0x8220dfca8b08d6))))))) (q (q (q (q (q (q (w 0x113a10cc219057e 0x2b7c16084d51246 0xb2c167818f1312 0x8dc118826901aa) (w 0x11ae11c8a8b037e 0x14b61cc8ad7154d 0x119c2478aa5085d 0x296a296c5210a5a)) (q (w 0x22723afcc9d099a 0x26b618183c10582 0x26b42178aa714a9 0x28243af852d0a3e) (w 0x9ac11882370472 0x2a2c0df802701aa 0x3024233848e8a5b 0x1d7e2178aa7060a))) (q (q (w 0xb5c48f817d1281 0xc0c23c84ff057e 0x145443d817d8ebe 0x30c06a846b0a5a) (w 0x6fc11c8a8b019e 0xd0433f475f84d2 0x85407f83450e52 0x1a443ec844f0896)) (q (w 0x25ec366823715be 0x1f442478389060a 0x5f460d892109aa 0x14b428c85150a2e) (w 0x33c06180d508d6 0x1d7c21782390462 0x1f665458269037e 0x1f6437882150dc9)))) (q (q (q (w 0x11ac29685190d22 0x18523ecca8b019e 0x173c4468383138a 0x1f64351852b0cd2) (w 0x1f44366848f0712 0x1d7c217830512f6 0x2b7c49084bf09aa 0x145428b817d1836)) (q (w 0x8c411b82390a5a 0x9a40df80d50186 0x5f654580cf08d6 0xe0e0be850d1411) (w 0x21fc1cf8b9d15a5 0x6fc235817d0706 0x9a454580cf0186 0x36c30182f082fb))) (q (q (w 0x116a06dc1430b8e 0x3620dfc50d0472 0x1d721c1ca670866 0x864290439f8822) (w 0x9ac11886db0292 0x144758bdf037e 0x34c11c84a302fa 0x20ac60d4411859e)) (q (w 0x74c208446b838e 0x8e406987bb0242 0x248c4b4441182fa 0x306c56f84cb1176) (w 0x8dc51c832114ba 0x1413582690462 0x74c25180bf037e 0x34c3dd85e70242))))) (q (q (q (q (w 0x11aa190c17d0472 0x2c640f8818f0bba 0x1eec1a884110642 0x74c53c85e7029a) (w 0x8e406980bf0242 0x5f41348231046e 0xfc44a641d3837e 0x277c52e884d0b4a)) (q (w 0x4a4023850b08a2 0x14c4391432182fa 0x71c2c585850706 0xc8458c81f1031e) (w 0x1411882370472 0x36413481d302fa 0x8dc0e9817d000a 0xb044b543218d22))) (q (q (w 0x162c2c2838311c6 0x1411b8239038e 0x9a452e8321018e 0x74c348850b02fa) (w 0x104453c82088823 0x9ac11b82390582 0x5f40ed8321018e 0x73404140c78d22)) (q (w 0x31e421c85690b16 0x277a041c1530d9a 0x85439c41cd87e2 0x9843a143218ef6) (w 0xdac0e685e684c3 0x1429885870706 0x161c52e8bf6839b 0x113c2908383150a)))) (q (q (q (w 0x73400287231466 0x74c06381f90582 0x8dc118817d037e 0x161a063c2690472) (w 0x334c37241cd98ce 0x104630585cf05e2 0x11ae6698885189d 0x128e313888906f5)) (q (w 0x7346058cc70921 0x74c00282370fba 0x142e134817d02a6 0xb5c52e80830159) (w 0x9a40e982310a16 0x142e16786da8107 0x362041c1530106 0x17e45b78bf70702))) (q (q (w 0xde21c0c1cd1816 0x141c08691014a 0x74c0f68219018e 0x8e411b826b02fa) (w 0x296167823104d2 0x7b600281290bb5 0xe1a10cc3f30649 0xd3410c804f06e6)) (q (w 0x13e002838305fe 0x13c2c3853103d9 0x31c15f82c10a36 0x8dc134817d03a6) (w 0x36c379404f8472 0x19c348890f0a2e 0x28411c804f00aa 0x20c06381bf02fa)))))) (q (q (q (q (q (w 0x306a027c1d3014a 0x94a033c29d09a6 0xa740338273151e 0x13c1188239031e) (w 0x20e1648bc080cf 0x2963ad858f0ec5 0xe4a063c23317c5 0x16443b640db861a)) (q (w 0x70c5df417d8e3a 0xa7467841bf8376 0x1f5c09f86f083a7 0xfaa10cc60b0b9e) (w 0x9a620582378156 0xc9602686670299 0x24fa1a6c789070d 0xde613982710596))) (q (q (w 0xe0628f85191a49 0x1a740b981dd1815 0x26d417c81c103fe 0xa6428b851b119a) (w 0x94348812d025e 0x2dcc22841dd84d6 0x217c0e6848d02fe 0x5e40b9871f0abe)) (q (w 0x145c046812f0532 0x4b414c8d6b0d3a 0x1a440ee812f18ba 0x145c618871e83ff) (w 0xbe41118d6b038e 0x4bc14c81dd03fe 0x30bc28d8b1083bb 0xa640ee82730532)))) (q (q (q (w 0x1a6428b812f0e3e 0x5cc60541dd8702 0x88c3f2857683ff 0x77628881dc84d7) (w 0x1a621c0c39b0ab1 0x87410f41dd83ba 0x87614c866505f2 0x330210fc2cf03b9)) (q (w 0x1a4409687630a2e 0x87c348812d0e7a 0xfce041826e8737 0xa641cd82cb00ce) (w 0x87e0ee821f025e 0xb2c1bc804f07e5 0xde60ee812f0532 0x31741cdc04f04e5))) (q (q (w 0xb3c5c843f38532 0xa6434c851b0592 0x134e0ee812f07e6 0x2e3c04585171155) (w 0x173421281ff0d32 0x8e460282cb04e2 0x17e40b983f309a6 0xde409782990a16)) (q (w 0x1d020eec1dd043e 0x143410fc7490b1e 0x4bc0ee82a30a22 0xa4013893a83bb) (w 0xde60108d7e8053 0x2bc21f9c3ab12c9 0x103c41944d383de 0x1260248b8e8a5b))))) (q (q (q (q (w 0x15a639c858f0e61 0x1aca2e6cc23031d 0x180c1778737124a 0x176e2e485c70f4e) (w 0x23c2698c6b12dd 0x21222eec00915e2 0x295c04988ad0972 0x8e400385dd04ea)) (q (w 0x30940928b5a8bbb 0x145c3a18729042a 0x22b425c8691093e 0x9dc0c8894b03ba) (w 0x295c11c827504e2 0x1a342058aea8bcf 0x1a7434b868b0d52 0xe1c1cc890f0d36))) (q (q (w 0x112427885210bf3 0x12042c0829f07fa 0xb0c16a82d303ee 0x1a444b7867714ae) (w 0x63c0d683790052 0x9c40de854f04b2 0x2ad412cc23904ea 0x295c2ee894b03ba)) (q (w 0x6a455b44818bce 0x8e413a8a570902 0x2adc13b8c048903 0x4fc2e386031822) (w 0x1ca436786e702ae 0x8e41698cb301fe 0x179e0ee818d05aa 0xde406a84490bf1)))) (q (q (q (w 0x25bc11c86770052 0x2fbc14f8ab5093e 0x146c348849f136a 0x17742f3851f0a2e) (w 0xb4c65981890142 0x7740c682d50472 0x179c0908bae8bcf 0x63416a82d31966)) (q (w 0x179e2ee823903ba 0x15dc49a8be70361 0xc920d8c18b04ba 0x1a6212ec943008a) (w 0x43c005825d0a36 0x179c2ee81dd05d2 0x120406781b11296 0x119c39e43258472))) (q (q (w 0x103c026824b08a2 0x4840b087471286 0x2c39d86b503a6 0x1d0c394818f0d9e) (w 0x77428e851b0d22 0x179c05085dd0a6a 0x6c405f80d31296 0xb5c11c8481019e)) (q (w 0x9740054161864a 0x33c0d881610d06 0x179c2ee823903ba 0x2a0b0c94b0902) (w 0x92e09481d38bba 0xa7412ec0030d39 0x1a5c2ba819114b2 0xe1c1cc890f0e0a)))))))) (q (q (q (q (q (q (q (w 0x3f2192c0d907ea 0x253c44084710706 0x29640f6801d11ee 0x63c192829b0cce) (w 0x14844b7854f0cee 0x266c0ed849f0d22 0x7440058045009a 0x17740ee824b1286)) (q (w 0x5844a584810bce 0x250a0f6c2390362 0x171c09f80ff0092 0xbb435a860302b6) (w 0x69452c82770536 0x63c373800b042a 0x146c34887430e52 0x7740d881ed0a3a))) (q (q (w 0x179c05085dd0472 0x6c60b0894b0902 0x20cc054c87d0151 0x1d1c301840f0c5a) (w 0x85414e815b05da 0x63c37386b50e76 0x9dc0ee87430e52 0x18d41f4875483db)) (q (w 0x1caa125c2191066 0xbb637286b3140a 0xa741cc874b0496 0x11240c786cd070e) (w 0x3fc1d585570236 0x22a44b7854f0cee 0x7b428b851b093e 0x1411c81dd0d22)))) (q (q (q (w 0x301413b83790052 0x56c296874683db 0x1ad439d8557053a 0x24d437c818f0dce) (w 0x9540f681f90a3e 0x301406180d504ee 0x7742f381610362 0x1204050894b0472)) (q (w 0x86409f86e482c3 0x1c401541b18b9e 0x86620487b883db 0x1f5a125c0611675) (w 0x146c3224325965e 0xe0e204848486f3 0x9ba296c4090911 0xecc336439b8736))) (q (q (w 0xc345dd45778602 0x1a406781508bcf 0x299c30d45f9824a 0xa741cd4615860a) (w 0x1da42d146658346 0xf6e248855907b6 0x3642ce81351315 0x168e22d82e90772)) (q (w 0x6ac57884d303c5 0x2b9c4b7849f0016 0x12e42e644d388b6 0x116c0f78a59034a) (w 0x162c2468450834b 0x4b417c8b250ec6 0x29b2246c691059e 0x114409a846d0876))))) (q (q (q (q (w 0x2417489b30b46 0x25bc00e804503de 0x27440e0848d1846 0x27fc24f854f0cee) (w 0x134c0ed804d034a 0x9c460282c314b2 0x1284350858f08b6 0x1340d2849f0a9e)) (q (w 0x296413884d30586 0x250a00ec45b180a 0x9c4269801d0252 0x7622d8c0514b2) (w 0xa742ed80a90e6d 0xbbc0c786b30e56 0x17242e3862f0c06 0x15ea054c277027e))) (q (q (w 0x103c31687a71752 0xbbc37a86030c0a 0x63c37486e5053a 0xb5436680a90d5a) (w 0x1ce2054c277059e 0x171c30182ef17ea 0x1d5c362815512da 0x116c0548d3b0dbe)) (q (w 0x7413b86a10b1e 0x35406180cf0236 0x95457880ff156a 0x28400e845b1286) (w 0x63c14e87868153 0x2a20aac00503c6 0x1ed435341a58586 0x20cc3b0448d8722)))) (q (q (q (w 0x123c3a5848d0e5a 0xd6417f83690882 0x155c2d284510d46 0x147c28981610d9a) (w 0xb5c2a7867710e6 0x7bc0aa88ad059e 0x33c0d282551156 0x116c00280d50186)) (q (w 0x556054801d04ee 0x116c0aa81db03a5 0x12445541a58152 0x116c05482c3034a) (w 0x696250854e8093 0x116c2a285a51175 0x18b41f4869a83a7 0x1f3c396448d8c06))) (q (q (w 0x1d2c24682ef0e56 0x11440a6846702a6 0x6940e98a770756 0x3240058045009a) (w 0x9dc167804901a6 0xa6c14e82c30142 0x55412a81ef031e 0x12600e845b0152)) (q (w 0x11402685a313bd 0x3260f780c90b5a 0x6961df83b901b1 0x23dc455804d08a5) (w 0x3240d28a770bea 0xa7414d8049052a 0x95416181ef031e 0x7422d80a902aa)))))) (q (q (q (q (q (w 0x96427c88a68093 0x111c2c0829f0902 0x25bc2a78ca1163e 0x6b40ab8691093e) (w 0x2c69d87390352 0x49c0928bf50dbe 0x1a842c7811b0252 0x12452b893b003a)) (q (w 0x315452d40a988b6 0x295c09481270d0a 0x116c024893b037a 0x1cc200ec0a9003a) (w 0x2eaa024c7150b2e 0x119c24840a99732 0x102405440c982e2 0x2fc2054c5730d36))) (q (q (w 0x132c426415592be 0x69605c80ac82af 0x156200ec01d186d 0x6f6233848f01de) (w 0x74e36585970dad 0x256400587ff11ad 0x52c0a68045003e 0xb540568125058e)) (q (w 0x1a5a0f7c153059e 0x7bc41282599392 0x30dc16b8153059e 0x57c3b141ef901a) (w 0xa5650c858f0e72 0x1a02161c55f0a99 0x1c53544538606 0x12360b4885a8903)))) (q (q (q (w 0xc5a250c88b0cf1 0x245a0431785fe 0x7860ad81e089a7 0x10c227cc34f11a1) (w 0x2461344318872 0x168e0af87f08b03 0x29ca0b1c57302c5 0x4a40ce45cd8526)) (q (w 0xeb621283ac833b 0x127a2edc42717fd 0xee458f83ff063a 0x26dc09f869b0142) (w 0x2ffa2fac1ef08b6 0x33143854667885a 0x15ec0088cd88cef 0x4601b8c5313c2))) (q (q (w 0x1e0233cc0bd16ed 0x116a340c7730b1e 0xbfc26b4685926a 0x147c1028359039e) (w 0x63c28e85130b3a 0x1a140ed82d50b4a 0xb1c168801d0562 0x6c012880d059e)) (q (w 0x31ac439420582a2 0x203416a845b040a 0xf8c06e82c703b6 0x2ef2102c151003a) (w 0x544102808f0a3a 0x208c44e420588b6 0x116c102806d00d2 0x8ba036c2c703b6))))) (q (q (q (q (w 0x98c12383cf00ee 0x2ac14288c101ca 0x18d42ff85c5081e 0x1b203bc62d0ce6) (w 0xb5442e406d824a 0x740368125058e 0x1a72036c3e3101a 0x180c31683e91976)) (q (w 0x10243e7420585de 0xac639b87eb045f 0x217c1588cdf0409 0x5c407780ed0756) (w 0x53458084510142 0x28ec4ac804d02a2 0x166c0f7801d08b6 0x203416782d500da))) (q (q (w 0x21ba026c125058e 0x19e400580b7077e 0x494163804d03b6 0x127a026c06d08b6) (w 0x44415a406d899a 0x1360268c36840b 0xad60cb84c10f39 0x20321e7c409061d)) (q (w 0x297226bcc37059e 0x203422d855f0396 0x10043538685986e 0x16be09485ae8d97) (w 0x1c0a36bca0d16d5 0x1b6e36b870d0496 0xd045b580b31329 0x1baa36dc6db0e02)))) (q (q (q (w 0xfa45e889370872 0x180c304862d1006 0x1b9437386f10fae 0x30c413b86db0dc2) (w 0x2dfc257851b0d22 0x1a1424f8873115a 0xeac36586a710e6 0x20340f7801d08b6)) (q (w 0x1a1661b84d7009a 0x1a1440687f30d4d 0x2e2c0a1468588b6 0x6f401681ec8d97) (w 0x69c25b848f0882 0x112c0c7800b06d2 0x1474094812705fe 0x127c227897305aa))) (q (q (w 0x2840d884a2834f 0xb40e780f704ee 0x15ea016c37716b6 0x2ecc45c84110cfa) (w 0x894487802d0d6e 0x1a442b983e30302 0x2c07f834514ba 0x2e8422584a1013e)) (q (w 0x12e4257837912d6 0x7bc00e88ad16fe 0x10f424f855709ae 0x30dc1bb8567034e) (w 0x20342b28305009a 0x1a142b983e30aa2 0x1a4a016c45b0aaa 0x69e140809f803a))))))) (q (q (q (q (q (q (w 0x334a0d8c6630dc1 0x32e20dec0b3195e 0xbfc4b941ed995e 0x116c51f8377005a) (w 0x6f4383402d901a 0x19ac1e54225879e 0x8543d385d50372 0x17241238193041a)) (q (w 0x2acc18f883b1122 0x166c11286930166 0x6e603084a5064e 0x89638080b30561) (w 0x115c2b9859b0372 0x344c37541b988ce 0x115c0dc82478dca 0x6e629a81f308ce))) (q (q (w 0x1d64158c0b316a1 0x18b440183830e0e 0x89218fc6030c12 0x15cc123831f05de) (w 0x7422d81b908ae 0x135c026859b03de 0x119c22383ab0d0a 0x6e60168445101a)) (q (w 0x133c01784b9039d 0xb542d2818f0a9e 0x1c24178820b05a2 0x18b438083e7061a) (w 0x191c31e80b30c16 0x6c420483830f9e 0x6e413b88b910a6 0x1340f7801d08b6)))) (q (q (q (w 0x1a142b98c3709ae 0x119c22384570756 0xc140168445101a 0xb41db880d08de) (w 0x44559402f88b6 0x173c2ff86730023 0xfa44b286350c5a 0x177c186819a8373)) (q (w 0x16cc0c28c5307da 0x20432588310c5a 0x17417788db0c06 0x334c55989b7006e) (w 0x66a02ec0b3056e 0xc141ad81bd0bc2 0xbcc00b830d036a 0x18bc3018c5307da))) (q (q (w 0x1742e485c7101e 0x1b5c20684050166 0x135c0f785350d2e 0xedc1d58685186e) (w 0x74349845b005a 0xd6407f8450802f 0x1a442e785af136e 0x30fc1f680610c6a)) (q (w 0xeac1bb8c3703de 0x5c17f802f005a 0x1a42040c09f0166 0x12f428e81911076) (w 0xc1c05984bf0d3e 0x1743d84185861a 0x173c66986910a3a 0x2040c285790cfa))))) (q (q (q (q (w 0x14d449785570a8a 0xf8c40681ef08b6 0xeac3428c3709ae 0x5c17f802f005a) (w 0x1d6200bc09f0166 0x172040c30d0a1e 0x2041f686350b9e 0x14d400b8b9f0e5a)) (q (w 0xeac61b84d703de 0xbc22d802d076e 0x1024200809f0166 0x27c05981b90d0a) (w 0xadc0f7845b0a6a 0xb41d58685186e 0x1a1466e804d0d1e 0x5e26b8697003a))) (q (q (w 0xb64798397091d 0x1a12017c4d70d2d 0x2034200802d152e 0x5e00b869908b6) (w 0x3fc2bd87af136d 0xeac2a8844f0aae 0x1a140f7845b0dae 0x743498017005e)) (q (w 0xbc342801d19ba 0x173c2ff8010802f 0xeac5b589650c6a 0x14d42bd85570aa2) (w 0x30dc15b81ef08b6 0xbc04f82810166 0xa040f789e70d0a 0x2a5c342802f013e)))) (q (q (q (w 0x5c40684670d0a 0x1542008c04d0d1e 0x5e2bd85570772 0x5a017c1ef05dd) (w 0x1a6c01786050f4e 0x22fa00bc45b0022 0x240c33688d306a2 0x1eac1fc849f062a)) (q (w 0x9241dc8b1f17fe 0x116c008869b101a 0x69c00b8401005f 0x136250800a802f) (w 0xee42a882491649 0x203422d80110d36 0x172445c867480bb 0x2c1ff85f5018a))) (q (q (w 0x12843a284b70dca 0x127c40685a51176 0x155c0178401163e 0x4434d83b90aa2) (w 0x15cc02e870108b6 0x5e61b8017003a 0x1bd43a3824b0ef1 0x22ec28d850f0d22)) (q (w 0x17439b85a50a3a 0x1fcc2a8849f1a4e 0x20340f783b9163e 0x5c22d80110d36) (w 0x1fcc6198550802f 0x1a6c00b80ff0772 0x5e22d880d0022 0x1fba00ec1790921)))))) (q (q (q (q (q (w 0x25ca017c12502e6 0x29341ce83d10a1a 0x138c447405d8ab2 0x1ba437a86f10dda) (w 0x4bc14c81be8103 0x67c348409f8316 0x13346188944830b 0x27c0cdc12f0532)) (q (w 0x7941048520813f 0x27ec0028bd90b56 0x2efc046855f039a 0x7741bb8c5d04e6) (w 0x63c0cd81730532 0x69e09782df05b6 0x3bc19e8be1087d 0x217c6188b0504e6))) (q (q (w 0x66c503819f093e 0xa6416f8519031e 0x14742e6419f825e 0x63a0dac12f0316) (w 0xa6417c81f104d6 0x272c21741b9825e 0x71c2c28bb70e3e 0xa6417c81bb18ba)) (q (w 0x4bc28581b91256 0xa640ac839a8373 0x7fa0accce9025e 0x70454182710bba) (w 0x2b7460380671722 0xe6c0ac82cb0592 0x4bc14c81b919d2 0x69c588833082b3)))) (q (q (q (w 0xa640ac82cf05f2 0x173447741a7825e 0x69c167812f013e 0x66c0c741a782b2) (w 0x69c16d82cf05be 0x66e3b7815982b2 0xbe416d82cf033e 0x67e0ac812f0532)) (q (w 0x27c16f81b5031d 0xb3c0ac876f033e 0x27c0968ac0813f 0x20a04fc1590d3a) (w 0x27c1cd819b0596 0x31b2041c12f0532 0x2f1204fc30d0392 0x20a096c0830442))) (q (q (w 0x87409741598a26 0x143438f419b8106 0xa8c1658066833f 0xa8c0cf812f0106) (w 0xb9a033c12f0106 0x2fa44c481ff0bba 0x5e404182a31762 0x9bc012812d0336)) (q (w 0x4bc14c806704e2 0x4b42898aa8825b 0x9c413780250106 0x96097829900ce) (w 0x940c481591369 0xa6404180670a1e 0x15842584025825e 0x20e332818e80cf))))) (q (q (q (q (w 0x4b61de823d0aa9 0x99c13282450c95 0x5664bb89c6825f 0x1bfa0cdc1b10de9) (w 0xa043bc419f944e 0x1cca0d3c70d0e66 0x1cbc39b86b30f66 0x1d720d8c72d0e52)) (q (w 0x6d6375873d15ee 0x1a720dcc1f7138d 0x317c37541bb96d2 0x1d1c6af84b4837b) (w 0x6fe39f87430d6a 0x1d0a0e0c6490c4d 0x1eca0e3c6f100c2 0xa0446d41c9850a))) (q (q (w 0x73e28f8690839b 0x7763f182811959 0x7962288b4b08a9 0xfb20f7c2d91341) (w 0x1d0a0ffc2671072 0x2cc376421d9aae 0x165438742218e12 0x26944af42258dfe)) (q (w 0x211c51483d502ce 0x143421d84290092 0xa8c233888304ee 0x134422b83311862) (w 0x9165798712847b 0x33a2124c43314e1 0x2134674423d847a 0x1274648423d847a)))) (q (q (q (w 0x9ae0c58be909b2 0x9be2428a750905 0xfa438480ab0d75 0x11cc1724299949e) (w 0xb6612a818f054e 0x200c173c4850d39 0xc5621a84010c12 0xc7e1c882fb07d5)) (q (w 0x18b4397872904da 0x1c5431e85150a2e 0x2fc40aa87330092 0xcc429a831505de) (w 0x1a6c21a840104ee 0x279435c41558852 0xb7c5f981550d66 0x10ec21a82d905c6))) (q (q (w 0x213411e84570802 0x338c348415584ee 0x28a428b85190d32 0xb6635f86b30d72) (w 0x129c293838d09f5 0x1a44186821517f6 0x165c28b85190d32 0x1c6c423875d0eb2)) (q (w 0x1e3444d880312be 0xbbc30186070c12 0x220c25f859b0a6a 0x18b418f43158662) (w 0x145c31e869904da 0x1c54397895f0816 0xc5439987eb0092 0x115c29a8bf305b2))))))))) (q (q (q (q (q (q (q (q (w 0x132c13b859b047a 0x63c16f82e303ce 0x119c12a855f0396 0x220c4268c470d36) (w 0x129a0f3c33102aa 0x1a6413683a70ca2 0x1cbc5ab85170932 0x115c39987eb0092)) (q (w 0xcc444184bf0b36 0xc5628b888885b3 0xcc400b849f1935 0xc5618a8486863f) (w 0x200c18a8a150eb1 0xbbc30186090f1a 0x220c25f845705b2 0x2d5c24c869b08ce))) (q (q (w 0xb6628b86990662 0xb6408bc1170d39 0x311c0f3829f063e 0x132c13b823d08ce) (w 0x63c16f82e31106 0x9542af81550396 0x217a0aac331109a 0x55461881e7867a)) (q (w 0x1ac20aac331109a 0x33a211ec6c50b22 0xf0c20d415582aa 0x1ccc1c8872885b3) (w 0xc7e1ab8a2e862b 0xee44d483570f41 0xd7c2f8432796fa 0x1ab463886ea86b7)))) (q (q (q (w 0xfa44b282ed0c6a 0x12ec35b80ff0756 0x139c59f84510896 0xa9c14e82e516ae) (w 0x10040c581b904ee 0x299c34d842f0866 0x271c61b84ff0396 0x33a40aa83310abe)) (q (w 0xc141e8844a854f 0x30c46b8833d09ce 0x10cc533842f054e 0x30dc27f855f0396) (w 0x5541988ce9138e 0x2fa40f3826a854f 0x13f4153818f04aa 0x33a40dc89c7186e))) (q (q (w 0x8820aac33102aa 0xfa41f38b6b1706 0x1d1a0f3c3e709c6 0x14a41c8873f172a) (w 0x2f444288a4e84ab 0xa9e0b4898a84d7 0x1214244838f08b1 0x1ab414686f485db)) (q (w 0xcf660288488663 0x10042048bff0d35 0xde608d8bca86bf 0xe36260861f18d9) (w 0xe3e18680b3124d 0x1a4c34f8ba50d31 0xe765fc8afc872f 0x1cc438588c90ee5))))) (q (q (q (q (w 0x11e423a8ba68787 0x3ec12b80f68797 0xf3e2af81ca84af 0x2d9a1eac229002d) (w 0xcec07e440d881e 0x106e10e89988823 0x125221ac0250d25 0x1ab221ec4db0f92)) (q (w 0x1a2a21fc6f5081e 0x1c5ba445982b6 0x12760578c5a88eb 0x18b4418853d07d1) (w 0x3264c180c88947 0x8d622d8235002d 0x129e42f83cf0a5d 0x2a6a257c7df15dd))) (q (q (w 0x129a01fc03f06ba 0x262c3ee435d8372 0xf62253c153022e 0x157c2df885f085e) (w 0x56c263868a8963 0x315c4c5415b8d2e 0x9434b44b78222 0x11dc56b84908973)) (q (w 0x1dac296875888ef 0x12d435c44cb8e9a 0x5c11c8c36896b 0x85432144cd88b6) (w 0x136628b84cc899f 0xa3420787a90fad 0xb964b882e489b7 0x26a227dc517186d)))) (q (q (q (w 0x272c48a450b9702 0x1f5c4028bd08a5f 0x124c64084908a9f 0x238447b85508acb) (w 0x131606084c48aa3 0x107e180841f1661 0xfda197c32f1355 0x19e533830500ce)) (q (w 0x2f6a2b3cd690eb1 0x5c45f245af82da 0x1ae43ce87608b7f 0x184c1d845d58e0e) (w 0x15ac5e645e18be6 0x8a456a456b94a2 0x248c3bf45f1850a 0x10241f545f59786))) (q (q (w 0x1ec1bd4613861a 0x1154227834508ae 0x18f4673844a80f7 0x50433f85c7068a) (w 0x216203dc07b01fe 0xa14132410d821a 0x8de20782368c3f 0x9c2321c17b0ac9)) (q (w 0xf941be429f853e 0x6a40d5816287cb 0x6ae0bd86d08353 0x1ef2325c46708a1) (w 0x2b3424046518816 0x198e4fe800b00de 0x220a332c9071485 0x248a1e5c35d0796)))))) (q (q (q (q (q (w 0x11f4248466b9892 0x19d645689928cdb 0x1a9233fc66b0d81 0x2c7c352468596ae) (w 0x1d7426085d48d63 0x17563b08b4f0eb2 0x1c32360c7bd0439 0x113a368c6bf0156)) (q (w 0x93c11f8091012a 0x80204ac01708ce 0x203c0c98c53036e 0x64e2e585eb0b92) (w 0x119c1c0805d1011 0x31bc5a28c8e80bb 0x113a0dbc02511da 0x1554352438188ce))) (q (q (w 0xeac24c85430aab 0x8ae107822a8a87 0x216236bca67196d 0x306461946db8246) (w 0x1f7c22d46f39326 0x116e0048007002e 0x1a9237ccac30d49 0x163c362447588ea)) (q (w 0x163c3b246bd8d7a 0x87c1868bd70dff 0x164e2c986b28e1f 0x1bd222cc4590d1d) (w 0xee43524731976a 0x8ce11986a48773 0x1a922a6c54d0d49 0x1f7c35245538aa6)))) (q (q (q (w 0x151e2a386a48ebf 0x1a922a5c54b0d49 0x14d412045458a8a 0x157e2af86a48483) (w 0xf021dbc3b70d49 0xefc35243c18a6a 0xef61de86a4877f 0x1a922a4c5490d49)) (q (w 0x158435242398472 0x8ee11d86a48ac3 0x238a3b2c9070d49 0x256c35247698a6a) (w 0x1dce4ea86a48edf 0x1a923bfc9c70d49 0x27b435247879276 0x114e22986a48f3b))) (q (q (w 0x231a3d0ca030d49 0x289435247a98a6a 0x19c633886a48f5f 0x29923d5c7ab0d49) (w 0x2a6435247b18a6a 0x1ed629a8a468f67 0x1a923dcc5351239 0x274435245038a06)) (q (w 0x1f2629a8a488f77 0x28723e8c5351555 0x2b1c35247d98a6a 0x1f9659186a48fbf) (w 0x1a923f5cb210d49 0x158c35241af835e 0x1fc629a8b268ac7 0x14c206fc53501bd))))) (q (q (q (q (w 0x2dc435245318a6a 0x20164d186a48fe7 0x1a92404c8730d49 0x2ffc352482391f2) (w 0x20ce4c986a49057 0x1a9241ccc050d49 0x14d4610485194b2 0x217661886a490b7)) (q (w 0x1a9242fcb1b0d49 0x312c352486f952a 0x21ee62486a490e7 0x1a9243ecc450d49) (w 0x14d448f487f930a 0x222e29a8c84910b 0x94a446cc910d49 0x2d2435242538a6a))) (q (q (w 0x22a659b86a4914f 0x1dc245fcd710d49 0x345c35247718a6a 0x67629a819c918f) (w 0x1a92424c8490d49 0x24c35243b5876a 0x23265be86a48127 0x1a9245ec5351179)) (q (w 0x24e435248cd9206 0x238e65a86a491a3 0x1a92475ca870d49 0x250c35241c38386) (w 0xb0e16186a491e7 0x1a92441c8830d49 0x14d42c048f99546 0x22629a80888b03)))) (q (q (q (w 0x1a920b0c1610d49 0x295c352402d805a 0x241e29a8a429207 0x10c21edc53507b5) (w 0x199c35244318a6a 0x17762ee86a48ccf 0x1a92014c0290d49 0x14d40f2491d957e)) (q (w 0x6e60dc86a483cb 0x1a9248fca910d49 0x5643524327864e 0x89629a822482b3) (w 0x1a921e7c3cf0d49 0xc7c352435f86be 0x4b609686a4863f 0x1a9219ec33d0d49))) (q (q (w 0x154435244b18962 0x19e03386a48aa3 0x1a922edc5db0d49 0x12bc352435d86ba) (w 0x248655d86a4895f 0x205a492c9550d49 0x142c35245358a6a 0x107e20f86a48a17)) (q (w 0x1a921bac3750d49 0x19d435243cb8796 0x19ae33586a48ceb 0x1a92379c6f30d49) (w 0x337c34b40c7818e 0x205e0f587d48d4b 0x2de2085c10b022d 0xcfc0154935824a))))))) (q (q (q (q (q (q (w 0xcfe51b844307de 0x147424f86f31045 0xb3c28c80250592 0x209a1f7c5191a46) (w 0x19fc24a444390b2 0x5cc21288150922 0x110e49a84428cff 0x22ea379c5191a45)) (q (w 0xee4005835108fe 0x127c09689350eca 0x1bcc28e816b083e 0x144c1f7867f0886) (w 0xd4628f82cf0a32 0x47608e89350d05 0xee444e435186a2 0x2c28c845a87df))) (q (q (w 0x169433a4443926a 0xee445d81350366 0x21640318351126a 0x76c16380b101be) (w 0x512058c11d0886 0x62c2e640df9096 0xd461c8898c823b 0x1f42221c7b91a45)) (q (w 0x147618182ff084a 0x1ed22e6c2150c91 0x1a4233ac44b07a2 0x19fe005806980d2) (w 0x1a0e0b981711171 0x27618283730139 0x10741ee8b4500a5 0x124c0a5809d0606)))) (q (q (q (w 0x5b4088846901f2 0x107428683a086e7 0xda44b98305064e 0xe86464887b0772) (w 0x23221eec1111795 0x5b41ee47b5869e 0x5e423b847a87bb 0x11ee1a7810288ef)) (q (w 0x84c26181950bdd 0x14cc1c48482832b 0x1f0c2fe84bf1006 0x122261c2810fc6) (w 0x4411484c305aa 0x65c204850d08ae 0xc3428285130d22 0x130e16a8d248093))) (q (q (w 0x130c02482d51b09 0x143c35382df0d3a 0x1a6c0f8850d0a22 0x23dc419404988ce) (w 0x113a024cb7f0092 0x1a6a261c85f0126 0x130c2b683b90022 0xb544b8850d16fe)) (q (w 0x14ca024c04904be 0x7c450784d115a2 0x1240dc855f08de 0x143469140498a0a) (w 0x15e2024c0490373 0x303c3a3872913ce 0x130e0f787dc83e3 0x119c282cc3d0d39))))) (q (q (q (q (w 0xb3c414451388e6 0x692299c467022e 0x140430341a58702 0x293a280cc59042a) (w 0x18b41c88d0d078e 0x24c046887c8af3 0x1ee63f285ef8d62 0x1cf23f1cbb90e79)) (q (w 0x5bc42c47e586f6 0x209e4368121168a 0x149242cc1eb03a9 0x11a45d045258712) (w 0x21ee22b83a690bf 0x24d612c81ab0485 0x15f249bc08f113d 0x1a5a421c3e91086))) (q (q (w 0x11a42b2493988b2 0x24ee12882f08acb 0xe6449fcd23076d 0x11141a58ca49287) (w 0x145c0398943070e 0x23c070801f004e 0x634120494389b2 0x251648388ab03c6)) (q (w 0x1c7a4a5caaf0f01 0xf4c029494d859a 0xd2c029494f8606 0x1fa4402405388a2) (w 0xcdc07e82cd0492 0x11cc23883870672 0xf04029844508da 0x24ac4114053929e)))) (q (q (q (w 0xb3411188e105c2 0x26c07480eb0782 0x238400b409b811e 0x26c029811b01d3) (w 0x1cc25389a10986 0x147c4a1801b000a 0x9c28b849f0a22 0x146c04780e1003e)) (q (w 0x5a00dc15309b2 0x24bc40640538a92 0x111404dc0170a92 0x310c11342238a22) (w 0x1f3c61b86470812 0x115c2238693090e 0x220c00b8549125e 0xe241d48339101a))) (q (q (w 0x145c1828223070e 0x243c28d869b0d3a 0xedc288851f0d22 0x203402985a88447) (w 0xd2c1c3837106de 0x14e28b8d230446 0x163c47082cf0d51 0x145c02986a1002e)) (q (w 0x9c05089430036 0x136404780e1003e 0x14e3db83e88037 0x6c111cd230771) (w 0x30b4097401b8a2e 0x147c348869300b6 0xe1a01ac2b7006a 0xecc1cc82279132)))))) (q (q (q (q (q (w 0xdbe1db83988493 0xdbc1b8c5171a45 0x1fe4491849286df 0xea604780dd02e2) (w 0xfd424a81490491 0x5261b7801b07e2 0x1acc38080770e6d 0xf0c534858f0b2e)) (q (w 0x31bc0a9860b121e 0x11241e089410c6a 0xf440bf83e9088a 0x1a4428882270802) (w 0x9c05e851f070e 0x52434d83a900d6 0x6c04783ab0142 0x1ae26c851706de))) (q (q (w 0x24fc1e085110135 0x23c222834b06a6 0x34404788708137 0x6a04dc09b0036) (w 0x102c3e7414994be 0x34434d88471452 0x1ac05081491456 0x52628b809b0036)) (q (w 0x160c3a587cf0ba9 0xe1c54e87890672 0x152434d8027017a 0x251445583b911d6) (w 0x1ac04780a10292 0x144428b801b08a2 0x26c28d851f0d22 0x32ec3e7402789b2)))) (q (q (q (w 0x15242c3869d0d36 0x7945a680ef01da 0x1ac04780a101ba 0x147c28b801b029a) (w 0x9c00284d90136 0x349a013c5170446 0x1a6c4238155045e 0x28428b80270446)) (q (w 0x23c44f809b00d6 0x145c07440278036 0x6c09284d9011e 0x5a40864027804e) (w 0x26e49b801a80d7 0x26c0a6812501d1 0x9c0a9801b011e 0x224a00dc4d90a2e))) (q (q (w 0x464210805102ea 0x1406b80e101d6 0x8243484027804a 0x5d40e282f880a3) (w 0x9400280d701e2 0xa8407e409b8cb6 0x1406b81750136 0x5a013c027004a)) (q (w 0x238401381371726 0x187a013c2cd004a 0x214c4f0409b8156 0xa4c603839a81c3) (w 0x6c18c40eb831a 0x14e44eb40f193ea 0x25e41e0411984d6 0xe442608118826f))))) (q (q (q (q (w 0x1d8c167872c8233 0x20e07580828293 0x5020b4c47f12e5 0x11a424b41758f4a) (w 0x121429d85f682ff 0xa14053815d061e 0x154431882882bb 0x88e28b8b5a8413)) (q (w 0x348c28c86910412 0x49c5778d068413 0x27cc55683530016 0x82445182091a46) (w 0x26fc20c815c844f 0x894371890908ae 0x32c05d844f0702 0x2c1dd808b019a))) (q (q (w 0xb742ca815505ea 0x341a045c209044e 0x145c06880cd8a32 0x22e69182090116) (w 0x77c51985a71109 0x22c0aec3571052 0x1d92045c2dd1a46 0x1b442e420986a6)) (q (w 0x14bc193406d917e 0x145400b42258772 0x89e40782630452 0x4a402588d30e3d) (w 0xffc048831d0016 0x5c1dc887d12c2 0x2461dc83fe8097 0x1a42117c0a10f9d)))) (q (q (q (w 0x13a43d442498162 0xa86205848884d7 0xbd605d842d10cd 0x115c23383830eb9) (w 0xc6621387dc861f 0x9be3ae839f04dd 0x159204dc1970135 0x11e4249431d82ee)) (q (w 0xe641d1436f979a 0x125449e8c090ac2 0x5ec21c82a91932 0xe7e05d83f88553) (w 0x23b21d4c11b11e5 0x2401343c181a2 0x44e4358112804f 0x23821e1c0250fe1))) (q (q (w 0x9441343f1804a 0xace01282b287eb 0x56e3ee815b04b1 0x26da223c9051245) (w 0x1bd2224c0b3142e 0x1142123c19b048e 0x1b9223cc35508c6 0x30b40ff449798b2)) (q (w 0x19dc00880b30452 0x1424223869b1a76 0x11441d5801b08ce 0xe1c183851b08aa) (w 0x13641aa84790732 0x11e628b851f0d22 0xe1a261c5171019 0xf4c00d8abd0fce)))))))) (q (q (q (q (q (q (q (w 0x1f3a297c45108aa 0x267c35b85d51766 0x2d4c19a85399106 0x11cc22a83d316aa) (w 0x17de0f2869b08a2 0xcdc19d83390a71 0x1a6c0f285f7070e 0x11cc42681810a5e)) (q (w 0x114428d801b07a6 0x2400284c308aa 0x147c34884d906aa 0x11520c0c479094e) (w 0xd540c085090036 0x2d541a641818a22 0x24a41998582866f 0xe0c1c486a7070e))) (q (q (w 0xd45594333890e 0x2cc61b8035936e 0x173c2ff86930d1e 0x442a483330c8e) (w 0xee434d83370d3a 0x144428b800506e2 0x136428d845108ae 0xd5422a801b0a12)) (q (w 0x2684239894c8667 0x11440c085170666 0xd5422a801b0a12 0x173c2ff80348667) (w 0x18d469d871f0cee 0x79418386b707da 0xe1c0d589350d36 0x20642348465088e)))) (q (q (q (w 0x6c284833308ce 0x1154228851b0756 0x145c26c83550012 0xb3467440358302) (w 0x26843ee818185c2 0x2c2a166c03500ca 0x4e400e847707ae 0x15942348939089a)) (q (w 0xd4032804106aa 0x6aa020c2cd02a6 0x90c321881908ca 0x194166804104b2) (w 0x119449a4041806a 0x124a09cc4691032 0xb3409c844d0eee 0x1941aa81530082))) (q (q (w 0xdc43b24041806a 0x30b444a413986aa 0x1a4c48780550166 0xb3c288851b0d1e) (w 0xd4032851f0d22 0x4e426c869b0082 0x30fc33b4035986e 0x145c01a880c8083)) (q (w 0x136400480e8806b 0xd628b80350252 0x1ee2032c3b9089d 0x15fc2a640e9825a) (w 0xa0429e857a825b 0xfa45e384848273 0x180c304862d1006 0x1d1c14286b4859b))))) (q (q (q (q (w 0x1c540af86e28667 0xaac21980fc82bf 0xaae1c8807a81fb 0x221a19bc0a104cd) (w 0x1fd21a6c30d0816 0x19a429543558142 0x1f2c22a43d38c92 0xee408889eb096e)) (q (w 0x353c0a98c3d10ee 0xf5c17082dc87af 0xb721ebc69d187a 0x125433584478a66) (w 0xaca226c15312a2 0x147469842b3882a 0x292c1b787cd1192 0x107421289150566))) (q (q (w 0x7e40a98523089a 0x15aa159c69507ae 0x1a8c528890d102a 0xace1eb81530566) (w 0x721b9c02506e5 0xf5c159837308d2 0x4941e0800a803b 0x11c1e187648567)) (q (w 0x4940a682b3008a 0x54c1eb801d1656 0x29bc28c8094803b 0x7434880250162) (w 0x17a4132401d87ae 0x1c1423482428163 0xb7446442b3803a 0x124c48a836905c2)))) (q (q (q (w 0x90c38282b30922 0x2a00ec153003a 0x11a42484027804e 0x19ac24842b3884e) (w 0x111c1b9c427092a 0x7421384910566 0x2ec01343c182a6 0x7be1e081ee804f)) (q (w 0xf044d080270039 0x196a013c01d018a 0xf044d082f9038a 0x740a9802701f6) (w 0x1a8423687b4804f 0x10ac2cd82dd0b1e 0x268400e80270842 0x7bc00e88570782))) (q (q (w 0x2682013c3c11342 0xf0401386a905c2 0x2c1de83fe804f 0x3043fd8869070a) (w 0x7161ba806e81f7 0x13143fd804301f5 0x3ee0a9801d004e 0x71409288ad0f71)) (q (w 0x1fec021802501f6 0x9c00e84c502a6 0x2b2415280f481f7 0x23f2042c085031e) (w 0x3d626287fb0086 0x1fdc0c782e11165 0x30404280f500de 0xb7c26287fb0086)))))) (q (q (q (q (q (w 0x54c00e802705b6 0x16e4042800a81eb 0x10c06080f505be 0x9c16d84c50ff6) (w 0x1a4200ec153003a 0x109c0984027919e 0x7416e80fa810b 0x45c0688204803b)) (q (w 0x6404280f5803a 0x2160a980d10296 0x21412b842701e9 0x53c00c80d102a6) (w 0x12a042c15301a2 0xeb4518404b8a2a 0x290402582dd1a46 0x3d604280d1003a))) (q (q (w 0x144c07dc3ad0921 0x74518815305ba 0x23220e2c0851a46 0x29443f383a306d2) (w 0x71406883b50cd6 0x54c00e80851462 0x107424f877283df 0xee44868225084a)) (q (w 0x28c40f7836f124a 0x34404280f5038a 0x1f72042c01d02a6 0x12543ee40f5803a) (w 0x716042801d02a6 0x2140f7c01d1271 0x57e0af871a840b 0x714042801d0631)))) (q (q (q (w 0x716042801d1272 0x1f7412c842712cd 0x21400e81531272 0x8120e2c1c50676) (w 0x1242159c1530566 0x95c07b82b307c2 0x54c10280c5084e 0x2143ee81c5000e)) (q (w 0x6943544085803a 0x7405683bb022a 0x456042882e81ef 0x1a5c0a987fd1035) (w 0x269c22841c5803a 0x4540e2800b08d2 0x4560a98877010a 0x1a5a0e2c9610609))) (q (q (w 0x6c1fb4205803a 0x2ee05d847484af 0x74518811503dd 0x214417887c822b) (w 0x7be41481150182 0x19b438f8469064d 0x7bc00e815304b2 0x2a08ac115084e)) (q (w 0x165c07b86ef063e 0x96408a815f0b22 0x21400e81ef1052 0x7416b825881ef) (w 0xb74335401d81ee 0x11642138491092a 0x7410280f502a6 0x34c5958664803b))))) (q (q (q (q (w 0x740a980f70296 0x4840a68047008a 0x2c07b801d02a6 0x740a98b2b010a) (w 0x9fc132401d81ee 0xfc408f87c0810b 0x3de062891881eb 0x233208ac0a10095)) (q (w 0x19e53380670602 0x25c19683631371 0x1bf4460857d0132 0x3940738489090a) (w 0x20c42e188030ce6 0x348c11482630bfa 0x25e20c8285002e 0x2661ae81571105))) (q (q (w 0x2c3c13382290a85 0x334c34840e7832e 0x55e17d89808243 0x57e1468cf515e9) (w 0x9a20f7c4730da5 0x2602102c229131e 0x482159c4e30fb6 0x4e41f441218a32)) (q (w 0x4e63d3880f0c5e 0xbe635e82cf1451 0xd6a17dc3b71239 0xe9c1c88403080e) (w 0x1d1a18cc9f1061a 0x7c218fc3a70706 0x7c639f87470982 0x10ec21984ff10dd)))) (q (q (q (w 0xcee2ae8ab2865b 0x1a4a0adc13b02b5 0x1174243435b8992 0x104c176436f8716) (w 0xa1e1b782870b6e 0x94634882511905 0x2332176c87d0d35 0xdbe2318465121a)) (q (w 0x15621c2c515186d 0x119c02e83db125a 0xe2e3c288c880bb 0x24e2078c0f106de) (w 0x31fc348431d863a 0x123c2798524876b 0x15f42ab84010b52 0x181c3d3889b17fa))) (q (q (w 0xef626082ef0c0a 0xf061c080b90da5 0x9ca0f7c46703dd 0x3540b141a98352) (w 0xe4c09e898084e7 0x24ba1c9c4090722 0x15242d4836d86da 0xf5e139887c8787)) (q (w 0xbc445b813d0599 0x30ec51643f781fe 0x349c3a387790827 0xc341c9441589b2) (w 0x4ec44b86fb0db2 0xe4409e80528727 0xa2c0cc4053961a 0x1f1c1778c51095a))))))) (q (q (q (q (q (w 0x18c424d860b0c46 0x293c32785df0c6a 0x1d9c10e8af90b66 0x14e083810900a6) (w 0xa340d480c30d69 0x85c1fb413d84ee 0xa2c09e81870d22 0x13042d989e90512)) (q (w 0xd1402987430e7e 0x11cc05c84510756 0xd7c006869b0726 0x41407f816307ae) (w 0x14e12f81070212 0x2e63b384131b09 0x28a209ec5191aa9 0x25041de8177051a))) (q (q (w 0x94409e8519108e 0x2e60f7868d0172 0x1a4426d81770d69 0x1cf428c84c11796) (w 0x34943a1873f0d9e 0xedc228869b0172 0x14c1e081ef0772 0x4142cb80ff082a)) (q (w 0x33f2029c4d9057a 0x14c3bd871f0826 0x20a41c284d907be 0x2cc17640538d2a) (w 0x4f646d80b98142 0x4f20c3cafb0d92 0x4f63c082450502 0x18f42648bc90a59)))) (q (q (q (w 0x79c31a862d0c16 0x73434941998812 0x19434d86a70cde 0x14c0c3813d08e6) (w 0x3fc34a81050576 0x119c11240539052 0x2b2c2708350827b 0x165c28686a0830f)) (q (w 0x180c28c893a8353 0x136406681410b8e 0x165c1ef86a10276 0xd6a066c0530d2a) (w 0x34820f7c5c70c06 0x143424f8d350f72 0xe1435381ef027e 0x7be06680531052))) (q (q (w 0x1d8210bc5170e8d 0x180c1ad87790556 0x8961dc81410b8e 0xe9c2008457064d) (w 0x184516424597a2 0x1e4a112c13d044a 0x94602980cd19be 0x10243098bd10ecd)) (q (w 0x1a6c33782508513 0x20a40668053044a 0x310435a41ef83de 0x284053892512c2) (w 0x1a4c28b82810f26 0x303c0f642258772 0x85c112869b0a2e 0x20a4066805303de))))) (w 0x3db 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150666050926625734753),(8,15704932439),(9,827042477460455760500823244872),(10,124836680667673518697349151),(11,1917106),(13,14161666199),(14,1761313),(18,1581239),(19,87420973473838),(20,896319142465953906),(22,76473192180282668304949362),(23,1013430875390959775),(24,557138306461838825513752363142),(26,1695883),(31,3911074576429740081158),(32,5111746631067941400071467524415502),(36,139104395567159),(37,127008022642802),(38,1053963273177809030),(39,1121499123834839191),(40,792727004046802990),(41,74960263563384518854565915),(46,1139539363685990515),(50,120960708722802),(51,9187518998432873807986),(52,87420772081710),(53,788217356501590155),(54,5132066194593862289307869608345714),(56,113261375897743),(57,963870386419859607),(58,708186330525489717430808944659),(59,6957173539756478022558477596229657),(61,63472184558449734371762190),(63,6937411062853300203674309803769935),(64,7261716728910819203424703360581662),(65,1121499123834781831),(66,11437274089914821189654),(67,116560246309013),(68,9187428918740993122419),(69,14429347855),(72,118210788769906),(73,124255217016946),(74,1139539363686203574),(75,579392511970517377058615795734),(76,1139547610426310770),(77,93696215596118192817561625),(78,4462655062553777987662172801679512),(79,31435871731116696058249230),(81,1072111387911702669827462397966),(82,138554170409056),(84,8634085150472828559449),(86,1008911880251736097),(88,1364621477110136854),(92,693617018469081111),(93,8486470661086244921458),(99,824258247879999602),(100,1139534414474371225),(102,74960263829129334677045279),(109,279805582297415733729370046478),(111,16624574865262352122691598),(112,51512615428902368443526764086327394335),(115,7261870192064704909931283600498710),(116,1017931725500735602),(117,1121499123834855559),(120,1040455223410810994),(121,64987511270063823201181838),(122,869296994677686431),(123,968389382498361479),(124,1013430875927601309),(125,9335110970919289020576),(126,75263159303789047847223432),(128,1841989291971141638),(129,120959836577949),(133,8265006123571911745569),(134,788217906391654539),(137,7084391982655930638369),(138,127008022347799),(139,123158188490785),(140,2454456322406842629050850762940448),(142,9335174029561080242357),(144,10552595999507152625686),(149,824246153520562329),(150,9187528011679912312946),(151,6287829244992428595538186706436102),(152,557138306314228841378277933192),(153,8523224525001301680266),(155,72543851175597252340236403),(156,1042382087327481035551121268758),(158,1139539913442254962),(164,1008909129190473792),(170,2039994),(171,18943588268311194510422012579210027040),(172,9335174018562608398450),(173,132504036319263),(174,139103992635507),(175,37783396411920546149957657),(176,102816619053134),(177,1035928528602734689),(178,1013397337870090382),(180,623992510225375337961307603100),(186,19647110820264355939172366),(190,138553901662310),(191,1013428677374115997),(192,1581213),(194,100616656707630),(195,279806791481530298336880934944),(201,86743637538542289527496718),(202,4169428075403597389838),(204,326709291727606777539764017081365815631904),(205,9150449851754554531870),(206,963873134192189555),(207,9150449853955188408377),(210,9334998362782501650465),(211,9150666030035837517881),(212,1974331),(213,1013424279059439769),(215,9187577556224219463794),(216,41210936217157393979016444960349552672),(217,5111642644108036047927687804731526),(218,39881383643377746458808254021031510048),(219,557137702810698355130053640344),(220,1974387),(221,12323433909682220646414),(222,8265069173412978876431),(223,41210936217151951820151936521968410656),(224,184172560121888),(225,76473745650164368942637170),(226,968390482211733654),(227,8855364983772758269967),(228,299615645461932311582196629529),(229,136905573990569),(230,4464404830053416042518),(231,1695790),(233,128655343976476),(235,102815948431406),(238,4464404830053416091680),(240,2398324453952106733582),(242,963881381267652723),(243,846820507706706249576388157522),(246,5132063719014834455696477796958239),(248,5030607096390449619661990321045536),(249,1892398),(250,968386083359547545),(253,626472924366164548418644017306),(254,11142342363015744405542),(255,26297162157928486757777430),(258,443211853725340544760767782934),(260,1058464123824849010),(268,113643491678320666228826199),(269,869290946692645017),(270,8855473096552094556231),(271,138554170261582),(272,8486322015906839584791),(273,129203219849231),(275,1896142440474533910),(277,2292058378761886241077369967296518),(279,61056436167810351817744416),(281,100617462112370),(282,15705006261),(283,12618117929805699014681),(284,102816619585650),(285,100617327632498),(286,138550948593688),(288,819754100241612915),(289,86871888822305),(290,871580819981423497174542049312),(291,5030592236878368783466428287418398),(292,118210050646062),(293,463043376061025054576750100511),(294,279805884750272098667825020966),(297,623997044287575753677247668339),(298,911198830801286066893874798640),(299,972895730905170071),(300,105563720744993),(301,4206335084793312657414),(302,9150666050929377599622),(304,8855365002462174257199),(308,12618009843414642122777),(309,626472621396740794924316057715),(310,8486466157489234174016),(311,7140002459411986941418864359735375),(313,8486470648441726771297),(323,58488567355921001171205125268318715929),(324,58492968992901483835211836577024311318),(327,118761685704851),(330,9298212978620606193695),(331,136349643120727),(332,846820506821127387566534443087),(335,1121496924475826326),(336,12986944724889504055321),(337,139104932995265),(339,87421711753358),(340,9187559536325937012850),(341,63472774930821286742712334),(343,1116998273120780461),(344,103366957998188231465033759),(345,39881505337835368405827885684811350038),(346,36574175471421784959868953),(353,1139547610090717298),(354,123158187483167),(358,97021979058146242017361942),(364,103972048137830297382748184),(366,2064499),(370,76473561092630749182853276),(371,1585390220311461920),(378,136903627317395),(379,131953878524016),(380,128655813705752),(381,136904366006386),(382,216059672625224),(388,3579060206902842753046),(391,871586261070430856250487660576),(394,8855365002463449587776),(395,118210990121095),(396,58492806419150407278871016116725604384),(398,8301967183855884673057),(399,871584748658291338996532043808),(400,9298239982621621100591),(401,1049465170840576134),(402,279794095989347741577211330592),(406,9335174026811428511858),(407,8486475169637500330190),(408,9150296712868308394014),(409,9150512885651294593079),(411,1396198901304148006),(413,26296202859673312393682958),(414,69520134538887693346193522),(415,41210611666414574669019477041283711111),(416,7600923336362504347663),(417,8560262142083443318919),(419,100949475365906288218857486),(420,99740549559793661296336906),(422,255044967754003262176997089294),(426,5571209470626490474510),(430,1139547609688113266),(432,13245271208861257801798),(434,517249968773450285720801619279105248075823),(438,76473561182727483963441355),(439,1040455223813529714),(440,1695859),(441,1013428124397019250),(442,118207097659506),(444,123707608793245),(448,139103322128538),(449,12987052816778924843040),(450,1892538),(453,8302025744398761451634),(454,299615645461887276137289482254),(455,257522661221303457866307723295),(458,9298194954326089850951),(459,569514684465991779837639254030),(460,123709286916303),(461,1121499123901980838),(462,7626800098753644282063944331755574),(463,972895731106128019),(464,990910129548935282),(466,131956429430990),(467,12987016787981905813536),(468,842273747042017394),(470,1139539913442271447),(471,12618090908207934595091),(474,792727002435403815),(475,14295916658),(476,14430134386),(479,14161174642),(481,626470204061646431275632189554),(485,9335174024612942643314),(486,34155733468823776118824992),(487,1139547609419292786),(489,4169432579004432777248),(490,1916979),(492,75264635291046463315312792),(493,9335156006915562274931),(494,15100797085),(495,1974458),(496,995394484165582994),(498,100948589850123809736286222),(503,8634044613675988369522),(504,106115355795602),(505,63774084003459423694700566),(506,7896075761091853148299),(518,299612622557006382263531986969),(520,65289705903537476936605844),(523,15052980064444113051673),(525,39881505337821465426856402930716893210),(527,9187514494833447780466),(528,119311441690777),(535,136904298930380),(536,9335110970919087186035),(537,136903761952921),(538,1581110),(542,9150666052578712027296),(543,9150296712869919252510),(545,139101979762803),(548,26297162157928485549760538),(553,9335133493865563725938),(557,15705006227),(560,4575211411229903487004),(565,23879015370789649801011222),(566,14832697501),(573,1058466872469971101),(576,8486470650642897944723),(581,788217906391597191),(582,87421711753363),(587,96721149830525505130201118),(590,11437373171306787553299),(592,128657626120331),(593,1022573837773095336522956595222),(597,614090803336724210853124243608),(599,71031291772857637833588850),(600,76473745564587181741637746),(602,37221467107853044957138850601087918112),(603,87971601817735),(604,1499200),(605,1008911880251703329),(609,2064591),(611,132506251927705),(612,1441218405574565920),(613,871584749544235018415329902624),(614,1917111),(615,279805884528870633537433624608),(617,1053955575052951699),(619,1917121),(620,1695927),(621,299615645498780756036223762457),(623,9298086856938037305359),(625,8486430102296889712670),(628,130305953980587),(634,13577366650333239574576),(635,37783101318056363772248104),(636,9335110971468037849243),(637,1695930),(640,4169450606597081784352),(641,9335174030109561127026),(642,123155772538913),(643,9298023790046486437952),(645,76171477238713925323776114),(662,12987052816778589241376),(664,16443482227),(666,950359589014364275),(667,130568453148416927244681254),(674,134705409843314),(675,134705409581170),(676,134704335839346),(677,124808731189362),(678,134155586912370),(679,279803768576604373966018437152),(680,74961555222845776997793906),(681,1099002567986659442),(682,124258908258418),(684,139103322112160),(685,1292558934397468686),(687,139104933027954),(688,136905641074802),(689,1121520564580032626),(691,8486511163792654278743),(692,138554170146880),(694,136355885244595),(695,8523224525001234464906),(698,2398292928205697630240),(699,139102651064474),(700,8376924878735887951176224853385295),(704,8670811987840037118067),(708,1121530463204868153),(713,1008911879848075288),(716,1837536825339363386),(718,120959836577951),(720,14206428078128464511811598),(721,34155733486838174628306975),(725,1139544861915750605),(726,100615985488010),(727,1013410532143898771),(728,34456525915544702910005266),(730,1058448728715944075),(731,224853617901608),(733,34156139337725794375295008),(734,3514655),(735,1013410532143874201),(736,3449113),(738,3547417),(739,3383583),(742,1950120765420855328),(743,3547423),(744,824242854582960266),(745,218256548134952),(746,5030631862445970836595770831593519),(747,1783493629810917434),(748,1598813605334491183),(749,1013428123927109746),(750,102816619323506),(752,4317051569790614134802),(753,164380478373928),(755,544724750335511681091605094414),(757,3481903),(759,124259243548786),(760,54103894787536067051593742),(761,1819518576525467666),(762,132506251952281),(764,842273747377578119),(767,3547447),(768,111228887008355488753393767),(773,3547457),(774,3252579),(775,299608391316660265001536274438),(776,100957481266335730660638790),(777,103367622153040725921095702),(778,9187446939189165613191),(779,224306009833544),(781,972895730502393991),(784,87971601784979),(785,3481935),(786,3514703),(788,3318105),(789,111225344855148633803726895),(790,3383639),(791,3449175),(793,3514711),(795,7896026202252887867535),(796,138555109621880),(797,1035943925054292115),(802,1053955575053140115),(804,238048629882912),(805,139103322063002),(808,2292152471877311495547977237471254),(809,3449191),(810,1400676665629884454),(814,1589895470011703334),(815,614086269569752754112901161119),(817,65289927201415417851666570),(819,1121514514984001650),(821,1013431426623348850),(822,1139534415279685789),(823,100061396852759),(824,124259646742642),(826,990911229396074611),(827,138554170064950),(828,788217356300263559),(831,716152614698434606),(832,138555110015096),(833,9150598470542459920441),(834,9335174026812032729202),(836,3383631),(850,136352328237113),(853,702645109115854879),(856,124259243802738),(859,963870386419859479),(862,138554169819160),(864,2676402517830830543467554402369686920184979478),(869,279803768244540444497489870862),(870,864778000343957537),(872,8855256894083166822423),(875,626472924366146531271154008233),(877,96218006151307),(878,9298275991627162722397),(889,1433715),(892,842266599142613106),(894,12987070831177165439005),(895,128658296512614),(903,9298212981920081043527),(907,64986847178257875707592855),(908,8265105217604838694970),(911,16913350842),(913,120960037904523),(915,85765866643483),(920,9150296712870456139806),(922,34154552733070276633559054),(930,120960708993171),(933,1117015867252736089),(935,8486466127797655748697),(937,13577312604388730609711),(943,842271545871089778),(946,118211057238130),(948,1103499570611110003),(951,124259109388402),(952,138552827535475),(953,9298276030116244635762),(954,16913326266),(958,279803768576640410460558196758),(959,1139547610761887858),(961,105560699969583),(963,842273746773524594),(964,14832836817),(965,111228259737963051740880976),(966,3383655),(967,2941249),(968,1292595219824762912),(969,2398328948755641090070),(970,31435871654537908059422734),(971,9150621011627119288416),(972,9150621011629736509529),(973,69518842983037269615321177),(974,1139540463198052466),(975,871584749913088801011032358944),(976,1121520016703463538),(977,2941215),(979,3449209),(981,118761685827698),(982,3383599),(983,1139534964968824946),(984,8523233532200489115763),(985,1139547609486778482),(988,1017931725769457778),(989,69520134538887693346340978),(990,279803768576604364068803043350),(991,31131869222130632009891854),(993,36573843430029008950460454),(994,36574286084320138245832736),(995,3481959),(996,1058469621853167731),(999,61056435924611024069853206),(1000,76473708734155476956676211),(1001,37480722275694266527842348),(1002,11142297321521979711530),(1003,11806425149669892284448),(1004,9335169523761758806131),(1005,8855364983771751915550),(1006,123158188507169),(1007,1139534964834394226),(1008,1058469622054576282),(1009,8265105228602035347534),(1010,100953571006960863132860430),(1011,118211527385238),(1013,124259243827314),(1014,914316493377355804),(1015,123709823385754),(1017,75263971167721363864731762),(1018,2398292919958622093326),(1019,106115288629401),(1023,932341340871843994),(1024,7600743172038122463310),(1025,3514721),(1027,1445708812874547232),(1028,1139547610090455154),(1029,24181431311148993462222862),(1030,2064618),(1031,3449143),(1032,10537361542),(1033,1008892636516057146),(1035,91277921235013572783104045),(1037,85772108046369),(1038,1139534414675706009),(1039,139103322218696),(1040,139102114128026),(1042,1139534413333528735),(1044,1523827),(1045,118761685311602),(1046,87421577478278),(1048,3383607),(1049,134155586953330),(1050,11843201539279130247199),(1051,19647073926779507122053142),(1052,842274297670066290),(1053,195611453197918226425913270294),(1054,9335065930524431892640),(1055,2810143),(1056,26599578080260235488083990),(1057,36573843362474465589395478),(1058,2547999),(1060,69520134534379144305754226),(1061,1292563332980850710),(1062,16980353224),(1063,9150593984536427307062),(1064,842274297670320242),(1065,9150593972441799458873),(1066,932347937941610635),(1068,10994750418568285085706),(1069,9298262513267900473459),(1071,123709152518301),(1072,36572404367797585294180384),(1073,102815008735374),(1074,842267148361449518),(1076,932333094467477639),(1078,842269348257251467),(1081,128107534303346),(1082,2398292928205429145614),(1083,118208238706835),(1084,129207381516427),(1085,12987503185538090393632),(1086,118207835979890),(1087,9003065053099081228402),(1088,14832279698),(1089,1139547610493419634),(1090,1062978718233084019),(1091,26599578080260235488075790),(1092,131956429406289),(1093,9335169517710417797235),(1094,9335174026812368273522),(1095,13208413754460270542886),(1096,19647110820264355939139598),(1098,14508844000472858901004302),(1099,8486340030308973068315),(1101,3481969),(1102,1053957775351300234),(1104,932332544376094855),(1106,118208171532426),(1107,71032878418061497892143218),(1108,1013428127148540018),(1109,8633918497494601515146),(1110,1859759),(1111,138555110105300),(1112,13872496542762679066649),(1113,55616823422433217888854151),(1114,9150639008432972570679),(1115,2398292928205697581070),(1116,1116998272919207993),(1117,120960373448863),(1118,100067571810419),(1120,13872496542762075086873),(1121,13208332681418425950255),(1122,117651435364375),(1123,9187519005028198539378),(1124,120960709116018),(1125,13872496541113814548536),(1126,8523368657785053610098),(1128,1042382087290659613793833115686),(1129,139102315430088),(1130,118211057508499),(1131,1053955573241077907),(1132,1445686270402904086),(1133,2398328961401299927062),(1134,120960373448851),(1135,139096073543773),(1137,9187537010630480781426),(1138,716156463526002822),(1139,87421443301514),(1140,102816283967647),(1141,70729060313450380912541810),(1142,1013416029702013078),(1143,139101174399144),(1144,123709555335328),(1145,842273747041992818),(1146,131945757810735),(1147,16645005533),(1148,132503701987442),(1149,83568722632727),(1150,7637672709877576908938),(1151,69521167673662054836986009),(1152,8486470663288824971398),(1153,842273745968218226),(1155,6899902032168378056819),(1157,7969961830324536705174),(1158,123709890961623),(1159,131954280636463),(1160,1013430876934234265),(1161,8153897778126350843936),(1162,123709622509772),(1163,7084297404314104045593),(1164,968389382498336903),(1165,132506252378321),(1167,9335174016363585175666),(1168,1058448729051324530),(1169,15101305032),(1170,118761685434482),(1171,31435871654542306642878486),(1175,9335151511563212128460),(1176,8486326530506415587462),(1177,100616656593031),(1180,105563720712225),(1184,1013430876666159264),(1187,123709823721632),(1188,139104060383445),(1189,9298276029016866521177),(1193,101716906573991),(1195,139103993176218),(1198,1013412731167121555),(1199,12986944727638752886809),(1200,118211594494102),(1201,2398324455051618361358),(1205,14094540954),(1208,139104597278893),(1209,1053963273178300620),(1210,16926990841650492131688462),(1214,15906717917),(1215,34155733486843123370377230),(1216,29319698144468883111936022),(1217,123709622419609),(1219,299615645461891771489036132384),(1221,87971601817742),(1222,29319698112943136233275424),(1223,1544765462205054998),(1224,26296202859679909463449626),(1227,26599578134303431016497166),(1228,26599578080272879938953242),(1230,968387730009702535),(1232,123155906789409),(1236,118761685926023),(1239,75264635363109005894017224),(1240,1121520017039089872),(1243,10551929453568162258970),(1245,1062978719843958957),(1246,100953275899579284265820174),(1248,842260551761551502),(1249,75264635367604908268863694),(1253,129207717478605),(1254,1080992019110232231),(1255,39881383643388025501506792008601681967),(1257,129207381934285),(1259,36574286156395326617550880),(1260,75264118786712700272099528),(1261,1121530461929537689),(1263,115462278439051),(1264,11437373169657520209951),(1265,131955691233486),(1266,3579082729848245256224),(1271,38219483530618670629929661365341126678),(1272,100949475365906288218857546),(1273,98416425255046),(1275,87971601760395),(1276,96718234826095207838384153),(1278,118761685377159),(1280,14765211731),(1285,12618009843415447429145),(1286,188570606698528),(1287,1139547610761756872),(1288,14764630091),(1289,34155991687204313848217632),(1293,255039526444008785631066185753),(1295,1441205211435040793),(1296,279803768724178321057532600345),(1297,2908499),(1300,128655343943704),(1302,1925166),(1304,123158188458017),(1305,129207381745803),(1306,1441214007528063023),(1307,74961665925842512922214550),(1310,26296534905579585849786399),(1314,118207768879242),(1319,12618036865563303231567),(1326,16980074664),(1328,1139544862318362829),(1329,138554572169328),(1331,136903762043084),(1332,96723215973969593341706272),(1341,181970382438406),(1342,105563586494497),(1343,1121514518809747640),(1344,65289927304997659861041304),(1345,1121523865061089449),(1348,1121524413810245804),(1349,842273747645841542),(1350,842273747646120104),(1353,86441110935733452277014553),(1359,195166803951656),(1360,6715326495144419672203),(1363,9335174029561080512725),(1369,10551929453568162258958),(1371,12550627462),(1372,121510599155912),(1380,869291496448450713),(1383,15827815375333176762400),(1386,16926990841650492131713038),(1388,69521167673662056447795350),(1389,1121523315305357481),(1392,9150512868060786516039),(1393,824246703410585742),(1394,138555109081203),(1396,83566574952471),(1397,4612122915974116933661),(1398,75264635318065312367788238),(1403,279798327561762288056119066655),(1407,1000275198816509534727385038862),(1408,115462278439071),(1409,102816485294234),(1411,100065758928919),(1412,1932165742687092768),(1415,108202661326189092844003375),(1417,119311106113690),(1418,1135012671227527324),(1419,1135012671227568284),(1422,8265118731706551247004),(1428,1135039063399309484),(1430,8855473083357954695207),(1433,72544035498842526474166311),(1434,6309079233575879180302),(1436,4169256920475479834638),(1437,463043376060961994285355622414),(1438,116009148244110),(1441,195611453197918226425913270297),(1442,963870386017198219),(1443,824246153319137418),(1447,8486511180284925698087),(1452,86866720579599),(1453,113260301246479),(1454,4178567593700861147179912358264863),(1455,129207717437594),(1456,26296534901072136723750926),(1457,279800745413397013714170011662),(1458,8264857502583775559738),(1460,12322934001327489499150),(1461,12617969311018801094687),(1462,1013397337601654926),(1465,837756402579759239),(1469,968383331963191431),(1471,1974499),(1474,8486321976872633163830),(1475,9298217483318403915915),(1476,12322785372643577421855),(1478,65289927304997658451706002),(1483,74961887183172657987985472),(1485,8892393620597372297385),(1487,1085491220020134100),(1489,129206240559238),(1490,255041945181199821217651351566),(1491,1121524415823773900),(1494,9150404799260976144438),(1497,1117015863091470423),(1506,1974318),(1507,10335526995),(1509,123705796829338),(1511,7600878300365559554063),(1512,12987016787981637378080),(1513,1008925627905581208),(1514,108202698242195238399959087),(1515,9298194954321929101383),(1522,824246703410593945),(1525,6715326496793754263686),(1526,7084369463005371957271),(1529,1008911880117485601),(1536,1914091971019407408),(1537,129206710657163),(1539,6899911046515666509959),(1543,9150512907648506642489),(1545,13208413754460270772262),(1546,458071970269077539887304269856),(1547,968375087236694151),(1548,968389930576674995),(1550,1013416031379914905),(1551,1013416030842986649),(1556,8486430115490425069607),(1557,126447528566823),(1558,126456051392551),(1562,15704998003),(1563,1917114),(1567,26297162157928485549760526),(1569,9150620988537844391975),(1574,279803768724178316658479456278),(1575,12322780866295170981919),(1576,100949106358957323512569887),(1580,1441214007527989280),(1584,23878056036510077672480790),(1585,279800745413397015364444094489),(1586,279794095952431733781381193750),(1588,9150688561780017922200),(1590,12322888959833724805134),(1591,1013416029702013070),(1593,1824026575072108616),(1596,1121530462734844057),(1598,123708011421850),(1603,1013430876934668495),(1605,138552827338838),(1606,1121520016233693344),(1609,1823983689688825871),(1625,76169411027718040785748122),(1629,136345952133207),(1630,131955220553809),(1631,106114953125934),(1637,3210026233041166532633),(1638,83567246254135),(1639,100065759207481),(1641,10551893420373096783894),(1642,86441406191725022686732313),(1643,1139547609419415666),(1648,1950145502217715726),(1649,279803768724178326555694850080),(1652,2064570),(1657,240186664156269352916145717279),(1658,37783396393906147640672288),(1661,138554572750960),(1663,9187564034979037544632),(1664,1523837),(1666,113252852031503),(1669,100615582834826),(1671,138554573144176),(1672,113643491624268673533354039),(1674,1121530463137374361),(1678,10552249226735435120654),(1681,1917043),(1682,128656686399566),(1683,136355146842232),(1684,128655343992862),(1688,1916987),(1690,128655344189494),(1691,86871888371745),(1692,911200039874571547719789625392),(1693,138554169868318),(1696,871584748658219275904130596896),(1697,12953534621),(1713,9298086840441269624910),(1714,9298122867041077305433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a414089910d35 0x349c00b8d350f72 0x115c4f241ef893e 0x10843b1834f1192) (w 0x1b144928401084e 0x28405980a70d36 0x1e0438982810f26 0x14c06681ef03da)) (q (w 0xdfa029c829070a 0x14a01fcc6d007e 0x108448540539a02 0x14e0298696819b) (w 0x7b61dc8961114d 0x1aaa0f7c2c500a5 0x54c09d881d063a 0x54c5e58258842f))) (q (q (w 0x946200817e844b 0xa2e2d5854509f1 0xb8c4f18305107a 0x15644a382250cda) (w 0x11a40a98c3719d2 0x7bc0ad882904b2 0x33a20adc0530276 0x14c0f7815b042e)) (q (w 0x56e14589ca80a7 0x554029c0530d2d 0x173c4de814283df 0x85e31e86890c8e) (w 0x2332112c7b30131 0xa2e17f83010852 0xee42af87b31385 0x157c3d98aec851b)))) (q (q (q (w 0x25438f42c58772 0xee43d08066812b 0x2cc025869a80cf 0x5ec47842e38142) (w 0xc062b089da85db 0x1d1a18ec17b0be9 0x251c1d143279002 0xae42ad43518926)) (q (w 0x34c20a2c0df028a 0x84c115435b8a32 0x824122873e8427 0x84e10987d48457) (w 0x8aa1afc0ff0171 0x1efc2e387670c7a 0x11cc3f6422b8286 0x824115806109be))) (q (q (w 0x137409d80650eca 0x18bc31e82888413 0x17242e3876b0e7e 0x1952115cab30f7e) (w 0x1d1c12d82670982 0x16c0e3873f1852 0x145c09d822b00c2 0x3fc0aa82090d36)) (q (w 0xaf41af82bb020a 0x13742ca8109020e 0x1efc28b81bc820b 0xaf41af81050eb2) (w 0x4162ca813b0576 0x274c21082e10d89 0x2402083c3b908da 0x25840838b730a2e))))) (q (q (q (q (w 0x4ec05c83b9124a 0x1a6c05080a7070a 0x34c42c885950166 0x2cb41228c28820f) (w 0xae4109873e8213 0x18402d8057038e 0x424104c14504ce 0x172440785950276)) (q (w 0x171c31e85cb0bd6 0x30a2084c517027e 0x4ec1048c430512 0x17ac2e4862f101e) (w 0x4fc2e3863d0b96 0x1a44084869b0a2e 0x8b412d410982aa 0x99c254805b00ae))) (q (q (w 0x1d745a78797028a 0x194c08485950eb2 0x41c09f85c9101e 0x34c426e8025020a) (w 0x5541c2835b0d22 0x2682082c0250d26 0x416082813b1a86 0x512083c13b0445)) (q (w 0x4ec0be84df032e 0x1a540d481048213 0x65c02d812e820b 0x95c0664037806e) (w 0x16e18283110842 0x17fc09f80370285 0x109c17640cd8b9e 0x4140598ae90d36)))) (q (q (q (w 0x1a6a097c0250d26 0x4bc050866f03da 0x4be0828385004a 0x1a542ca813d19d1) (w 0xb841ca4143820a 0x124407f84011332 0xe140bc846918fa 0x272a0bcc727020a)) (q (w 0x12441a8840107e6 0x6a423386a88353 0x5e4082859102f6 0x4bc28b81430d36) (w 0x154a0d4c6950b2a 0xc9c465420989ce 0x1d0c39f87470666 0xc3414b88408427))) (q (q (w 0x17243d382130d3e 0x1a6c0bc81a9027e 0x4bc0aa83850286 0x1a4c28b86950b2a) (w 0x1a52097c50d004a 0x31f417080ff0212 0x94349869b0166 0xe14097801d0a2e)) (q (w 0x1efc44b4109820a 0x51209fc2bb057a 0x42434a813f185a 0x145c28c869116b6) (w 0x1a6c05983850276 0x940978693003a 0x42404a81048213 0x4263478105804a)))))) (q (q (q (q (q (w 0x3d628b80f5002d 0xd5c0f2412f8212 0xe7a09dc0090246 0x19743dc413f8776) (w 0x15444644143848a 0x1ee41dc887709d6 0x15e410c4145804a 0x1e42f041798812)) (q (w 0x1e61e380e504c6 0xa6405588c1050a 0x48c11740e58d76 0x22cc0058ba313ee) (w 0x23bc31082a505c2 0x5e4072840905b6 0x17142ff862d0f4e 0x2f44323863d0c7e))) (q (q (w 0x55a072c409004a 0x1c843b3821d1112 0x51434d840901ca 0x4bc41481090d32) (w 0xee447f40e58d4e 0x275c2bc863c82f3 0x5e434d84090a5a 0xe4426081c9047a)) (q (w 0x39431c8cfb02fa 0x424414812f0d32 0x143428a81550d3a 0x4160828d2881cb) (w 0x41446b83f1002d 0x9434980e5025e 0x2ac25188b081cb 0x16da082c6b50666)))) (q (q (q (w 0x51c4b0412f84f6 0xee4275845511a6 0xc340ab41478f72 0x2ac03c88b082af) (w 0xa6435d876b050a 0x18b43d3821302ae 0x18f431f85c50bfe 0x1a6c3a584890c8e)) (q (w 0x5bc0128695028e 0x145c07281091112 0x33a428a81551052 0x143403ccc370d3a) (w 0x5e60558096828f 0x5f650582990d69 0x28a404b87b91189 0xa8c6918d2703a6))) (q (q (w 0x51c24f8079004a 0x394084816b02de 0x1e428781470e3e 0x119c07d40798d3a) (w 0x19d2072c10902e6 0x12441ed85a909ca 0x4240b980e508ce 0x4240b9814481cb)) (q (w 0x82422540fb81ca 0xc14634894907a2 0x47c0ad823f1306 0x12444a387ef05be) (w 0x5cc012846705b6 0x39608480e501f6 0x1a4207dc0550299 0x7e4037411f8342))))) (q (q (q (q (w 0x5160fc81e280df 0x1a420a3c1db0d21 0x81c348406380c6 0x6860fc852082d7) (w 0x1a420d4c1f90f15 0x7e430041d3915a 0x78e0fc863a83b7 0x1c2103c1f90f75)) (q (w 0x7e443f407183f2 0x8ae0fc88488427 0x1202116c1f91261 0x21b4348422f83f2) (w 0x8fe0fc88aa847b 0x1a4212bc1f911d5 0x86c34841b38366 0xa5e3ff86908437))) (q (q (w 0x1a42151c1f90c89 0x19e434842a58bf2 0xaf60fc833c8577 0x1a4216fc4af0d21) (w 0x7e40db410d821a 0x7e60fc8662836f 0x1a42035c06b0d21 0x1bcc34842ed87ea)) (q (w 0xcce24586908623 0x1a6a19ec6db0d21 0x2b24477435b803a 0xb8428242db85b6) (w 0x1541058ba485c3 0x2c05e814f05b6 0x54c310835b0d32 0x1541058396829f)))) (q (q (q (w 0x53c091814d05b6 0xb841ad8153004a 0x145c08480791112 0x1434674869f145a) (w 0xb6e246800a829f 0x42170c8e70295 0x3d21afc8d707e2 0xd7c084807902a6)) (q (w 0x42403c835b02a6 0x1e428a814f00f3 0x52c31b814c80f3 0x1a4a07ac01d02a6) (w 0x39403cc02500f2 0x9404a815519d2 0x14c347407980f2 0xf14527405380f2))) (q (q (w 0x2f44241835b00fe 0x19ec344862d1006 0x1fe260857d0ce6 0x181204ac0790d2d) (w 0x67c38a87d711a2 0x1c94260807904be 0x42c0a540e5832e 0x10240ab40b7816e)) (q (w 0x65c0a1872b0213 0x1ccc18a87290982 0x1e438a872f0e5a 0xae4192410b84be) (w 0x8540cb80e50faa 0x3963eb86030f5a 0x1cfc1c882450995 0x1f5c304880301ca))))))) (q (q (q (q (q (q (w 0x1a8c51685171052 0x145c414810b0502 0x3943ae4143945a 0x42c14081430eb2) (w 0x39651685171052 0x1894308849d14f5 0x196432b83610bfe 0x27c447803b00be)) (q (w 0x9b42608197049a 0x1cb439983150e52 0xee03c87150e5e 0x344433e860b1469) (w 0x1a7c35182810982 0x39400e835b0076 0x17e26e8517145a 0x1641b084050c1d))) (q (q (w 0x2f543e180af016a 0x85418689270f2a 0x1d745a7873d0f2e 0xec140805f0eb2) (w 0x97c072801d06b6 0x1a9c516851709ba 0x2841ff403b8a1a 0x1e3413288c3060e)) (q (w 0xec202fc1971062 0x126c05783c71446 0x2c3c1f583e70af6 0x20c43e386330ce6) (w 0x96204fc5fb0bfa 0x304a072c1530cda 0xe403e872104b6 0x80413282b9001e)))) (q (q (q (w 0x1eb40cb87d510c2 0xbcc301878d1062 0x182c29b400f8502 0xe617b84c10fae) (w 0x65c01c88f5001d 0x1a7c04a828109ba 0x26ea007c50d145a 0x272c1a7815b0a8a)) (q (w 0x82201cc5ab09fe 0x1e74172844b049e 0x3241828c6907a2 0x1fbc24889470072) (w 0x54c03c846707ba 0x3c4148039803a 0x1a9c674803b00a6 0xee36b818e801f))) (q (q (w 0x1f607284391271 0x33fa007c155001d 0x4e2064c4330602 0xd4c0f240e58156) (w 0x4e61b284868217 0xbc2007c515001d 0x180c31e86870272 0x9c05b8a308273)) (q (w 0x21340fd40b782a6 0x200c43d877e8287 0x31642dd860909e6 0x3e0078c36829f) (w 0x1bac378814f0dcd 0x11f407c414f8dca 0x740a9881b0956 0x67e007869282b7))))) (q (q (q (q (w 0x1d743ac874b0969 0x7be0f7868e83f7 0x7ba104c3b90555 0x28b461b41ef80f2) (w 0x1b41ec8158849b 0x93e2a781be80db 0x2b64079840104ee 0x34c1dc892506ea)) (q (w 0x20a40cf80950006 0xe27d824d03de 0x100424f891313a5 0x249456c87f3038a) (w 0x13ec20f80d30772 0x67c0018095042a 0xe126882903de 0xc5439781090e6d))) (q (q (w 0x13ec03c87150e52 0x130444484ce81e7 0x4263a3873f0812 0x1c6438e84c1099d) (w 0x32ec0ab41c58e4a 0x173432341578722 0xe440e281570996 0x93441480f30212)) (q (w 0x554001869b09f6 0x3ce069804a8007 0xc41481ef033e 0x1c0c42783cc8213) (w 0x25408484fb001e 0x13ec6924157849a 0x48c0a841c58a2a 0x9dc051856f00aa)))) (q (q (q (w 0x14b42a7823b0c8e 0x145469380a90022 0x7bc10a869b1052 0x2540ab81c50722) (w 0x2a612680030212 0x2a405f8bb30799 0xc0f78157038a 0x93404a81090d36)) (q (w 0xe34e86a302aa 0x124c2df83030139 0x11a4088835101f2 0x10e41ae409d82da) (w 0x2c06781648153 0x5b42d7810d004e 0x426067833281f3 0x10941dc832f1361))) (q (q (w 0x34c0f681a0821b 0x1144023806e81a7 0x11a4088898b096e 0x136c345412382da) (w 0x156435441578982 0x6a40ab838902e2 0x1e4303889b0d4e 0x16440f7800318b2)) (q (w 0x25434a869f049a 0x67c41480d30d36 0x13ec001824d03de 0x4ca069c1550d46) (w 0x5c42df8ae30086 0x55e28a8c348267 0x123a0b2c51501a5 0xbfc1b489410cbe)))))) (q (q (q (q (q (w 0xb942a489730896 0x119c0798233013a 0x59438f801708a6 0xc03c805302ae) (w 0x554069819f09f6 0x2760378b468007 0x15405b87830719 0x1a9c34f888915c6)) (q (w 0x13ec03c86991462 0xc349835b02a6 0x17205bc053001e 0x176001880d02a6) (w 0x16fc4fb80930015 0x3e404a881b017e 0x424516849f00ba 0x14c007869302a6))) (q (q (w 0xa02ec0b70006 0x2dc4148ce90072 0x13ec02e81a100a6 0x28c4088812a8073) (w 0xc3498079022e 0x25c202ec053001e 0x10dc25e881f0a8e 0x145438f8131087a)) (q (w 0x8c00c818f04ea 0xa6c14887b1035a 0x2b8c099804300de 0x13ec0a980bf0b7e) (w 0x14c01c805d03e6 0x3e001800f0d26 0x3c04a815b0ee9 0x13ec029803900ba)))) (q (q (q (w 0xe0aa86a30006 0x3e22a81e303c9 0xadc001c3df0005 0x8e16780028033) (w 0xa01cc2d70005 0xb2400140438462 0x176168800280a7 0xa03cc1d90005)) (q (w 0x1d7c001409383be 0x2de0948002812b 0xa069c1270005 0x49400140f38236) (w 0x426160800281f3 0xa087c10f0005 0x640ea4111858e 0x49611c80028237))) (q (q (w 0xa093c1d70005 0xb2c0014129828e 0x4c615f80028257 0xa099c2d50005) (w 0x64409414785a6 0x55e4ae800282ab 0xa0adc7870005 0x642eb41659466)) (q (w 0x6a600c8598833f 0xa0d6c2070005 0x237400141c58fbe 0x75e37c800283ab) (w 0xa0ecc9df0005 0x645b241df8ac6 0x7b64e0800283c7 0xa0f7ca8d0005))))) (q (q (q (q (w 0x301c00142079806 0x8ce42880028463 0xa109c2130005 0x29740014239956e) (w 0x6760ce80028477 0xa115c22b0005 0x1c8c001422f845e 0x8f611e8002849b)) (q (w 0xa12fccb30005 0x95c001423f847e 0x40e081800284af 0xa13ac8f30005) (w 0x22ec001429b8b6a 0xae62698002856f 0xa15fc59d0005 0xa8c00142c1904a))) (q (q (w 0xb1e47c80028547 0xa164c5810005 0x2c0400142cb8e8a 0x5860b08002859f) (w 0xa152c2a50005 0x13c00142d18736 0xb4e4818002809f 0x16c216ac9070005)) (q (w 0xbc00142d78032 0xb9659d8002805f 0xa03bc01900ed 0xa4001424b8496) (w 0x8d611a80028053 0xa178c3790005 0xb7c00142bd857a 0xbde490800285bf)))) (q (q (q (w 0xa180c45b0005 0x23a400143039606 0x44e08980028667 0xa1a8c8390005) (w 0x219400141f983f2 0xd8600c885886bf 0xa1b2c4430005 0x924001437990be)) (q (w 0xbb617680028493 0xa1bfc8550005 0x3ac001438588f6 0xe36545800281d7) (w 0xa0a4c1490005 0xea400140838106 0xe5646a80028727 0xa1cdc8630005))) (q (q (w 0x6401b40038bba 0x6600c80cc806f 0xd7c04a83bf0aa9 0x163c1408738819b) (w 0x28b40988016873f 0x3a4285800a8747 0x4241f740e98772 0xea42d284a08753)) (q (w 0xc4424f83b91066 0xea65168017039e 0xc344f88a110891 0xc7c14484570ed6) (w 0x303c31786230c7a 0x17242e585c7034e 0xa2605989b71322 0x213c260830d030d)))))))) (q (q (q (q (q (q (q (w 0x1c4438487030e16 0x1fa0c3c69b0e1a 0x1bd43ed819b0812 0x1fe37886e70dda) (w 0x1ca418a826d1319 0x10243e781cd068a 0xa2405980ff0d4e 0x5c114818700fe)) (q (w 0x2cc0e6419b8d36 0x1c1c37587610e5a 0x1a6c00b82290336 0xa261b684508337) (w 0x18f424284570efe 0x247c20081e70c5a 0xb0c1d5855f0266 0x1541da431f893e))) (q (q (w 0xc34200899703fe 0x1cf448f81c30166 0x8ec38386eb0eb2 0xeac084831f0266) (w 0x1a6c011819b0586 0x8d400b82290752 0xe8c1888a2d093e 0x19c4250419b839e)) (q (w 0x20cc1dc80e90ae2 0xcd407e41c38fd6 0x51c09a87ab031e 0x22040b48a67060a) (w 0x1944b5800501ae 0x35e1dc83ef10fa 0x3f6516819b1019 0x8c0a3c03904b1)))) (q (q (q (w 0xa540c08d368337 0x3f40cd80a51a76 0x3f651684cd145a 0x61614e818505a1) (w 0x1bd43b582b10e8d 0x1a6c0f3884f0812 0x3f65e280fc8337 0x2f420f3c109002d)) (q (w 0xa4c16842958632 0x614093816b031e 0xe6c11e867e824f 0x2844c7416b8142) (w 0xaec1cd88b902fa 0x227404a83ab00d2 0x3e451682490d36 0x9b44c0417d8452))) (q (q (w 0x28416688890992 0x61c0be823d0d4e 0x5c0e78023178a 0xc4407c8a2d1976) (w 0x5f607e82490d36 0x18f45e88bc51a1d 0x1c3c1d583e70c5a 0x32ec0be821f0ee6)) (q (w 0x127c124869b0ede 0x3f418880f9145a 0x9a0bec69d039e 0x6160a6802791ae) (w 0x28b40be8153052e 0x8da0bec0fd01f2 0x44c0f1407780ee 0xa945e2825c8227))))) (q (q (q (q (w 0x335a0bec17d01fa 0x1ac0d980ef01da 0xbb4031833d168a 0xc0404a835f047a) (w 0x5f412480171a46 0x60a031ca2d01fa 0x53415d80230072 0x1df2035c0f900d2)) (q (w 0x87c35e8d0f0816 0x2f14050806b0e1e 0x18c03482bb0736 0x92434d81cf145a) (w 0x18e34e80fd01f2 0xa5c0a68a2d004d 0x18c0a980fd01f2 0x49c2d6839a804f))) (q (q (w 0x8f41c640638252 0xa940318333009e 0x9e07e817d004e 0x18e233826b08a1) (w 0x1ae23183b7089d 0x1dcc24f820705bd 0x1941c0890d1352 0x3be013806b0772)) (q (w 0x24ba066c1290199 0xe04126856d178a 0x7fc33b40fd88ce 0x307c0c886b70e1e) (w 0x4ac65f818f00a2 0xc0c077869b039e 0x2c07e83ab0452 0x127c066811103ae)))) (q (q (q (w 0x49e0138311145a 0x5dc35b81cd0d2d 0x49c0d9869305e2 0x3f411486a701de) (w 0x33408881d70016 0x9c1888a2d093e 0x34ec3878040824f 0x1a6c1d5812700aa)) (q (w 0x2c07e81cf01de 0x127c066811103ae 0x15340138311145a 0x44400580fd115e) (w 0x9c03580cd03ae 0x1061888a2d093e 0x2f14066c2890b51 0x103c44340fd88ce))) (q (q (w 0x15469d870f024f 0x47c60f80510d7a 0x1a6c0958cbf031e 0x15a208fc3030d4e) (w 0x34ec33b80b3039a 0x8a42b680fd023e 0x22741d186a70222 0x1a6c5168041000a)) (q (w 0x9c18881cf01de 0x3be1cf88b48083 0x10408fca2d03cd 0x63c10d82428083) (w 0x962094c0530302 0x4ac094417781e6 0x2f2c013412982a6 0x104094825902a6)))))) (q (q (q (q (q (w 0x29fc4ec4041823e 0x424404411f8772 0x28b42af80fd0253 0x3b4540417d83a6) (w 0x1ac408f866b191a 0x10943d083b910fa 0xeac0ff40ed821a 0x1440028191113a)) (q (w 0x14658b82290366 0xc44516817d1019 0x90a020c0270082 0x54c17882590552) (w 0x61607c81848367 0x3f61c0854901f9 0x1af411b80ab131d 0x3f434086770e1e))) (q (q (w 0x5c434180170452 0x92434d8027030a 0x3e41888a2d039e 0xe7438640fd8082) (w 0x9c0b88184839b 0x8f20e9ca2d0082 0x1420ebc249168a 0x1c3c034816b0262)) (q (w 0x5c0be80950cee 0x5cc0b68d230602 0x1a6c0e981d7030a 0x9c07e80410492) (w 0x10407c81cf145a 0x10605b800a804f 0x9e51684cd004d 0x1de2028c25305a1)))) (q (q (q (w 0x1a638687330992 0x1c1a013c1f3004d 0x20d417740e181c2 0x5ae140833a81fb) (w 0xb720b6c5151a45 0x1354589417d8046 0x75429885850396 0x1a5c0458b38830b)) (q (w 0x79418b800a8397 0xd040cc8746839f 0x2cc5598121037a 0x18bc0cd80e08333) (w 0x1c02070c69b101e 0x18142e48c590332 0x38634d824701c2 0x1a5c0da8ce3037d))) (q (q (w 0x3841ca81cf1172 0x11441d58457109a 0x24c28b84ef08aa 0x38601381d1028e) (w 0x184380826d187d 0x72c34d82470496 0x14ec22881f108ae 0x145c07084ef0a82)) (q (w 0x9c0e88131028e 0x119c277845081c3 0x22c10140e181c2 0x180c07e87ad0d36) (w 0x2cb40348733034e 0x51c07086f10e1a 0x1a60be81d1004e 0x9b43728c3f0e01))))) (q (q (q (q (w 0x348a070c69b0682 0x1a5a034c2dd00d2 0x30ac39a413182fa 0x21d20a3c0270502) (w 0x9c10a81471886 0x9c098851716b6 0x4c669186a30d26 0x4c40d285350221)) (q (w 0x1a616e806902fa 0xc140998089031d 0x1a6c219857707f2 0x28405380b30d66) (w 0x2263808d2312ae 0x150407081330075 0x172413b880f04ce 0x1ca40448cd31076))) (q (q (w 0x1cbc38081970a2e 0x1a40be80270dca 0x2aca01dcd2312ae 0x9dc36b869b020e) (w 0x1eb42de86030fae 0x8544ab87d50bda 0x18445b4089804e 0x63c04483710e7e)) (q (w 0x348c03481d100f2 0x226013803b042a 0x8546828875004d 0xbd416a4107804e) (w 0x78435d8b610d36 0x41c614819700c2 0x348c03480890a2e 0x1a4c013803b042a)))) (q (q (q (w 0xdf41a48c4e8113 0x541fe861d060e 0x5d430180a1007a 0xf610a87d71122) (w 0x41e013821510e9 0x4c60f585e306c1 0x65c28b8b5b020d 0xec04486ed0dc2)) (q (w 0xb7435180271a46 0x22601c80ac8077 0x1634354807d80fa 0x6e40be80690076) (w 0xec02e82dc8077 0x1a607383ec8077 0x2b60e38c590681 0x39e0cb890f0401))) (q (q (w 0x1cbc125805d0481 0x34c01387670e7e 0xb7428680230a2e 0x14fc58740d38076) (w 0x65c10080df04c2 0x8c28b802701a6 0x194c05982dd0a1a 0x26dc2e585eb0b92)) (q (w 0x180c056803b01fe 0x3fc01389b70b8e 0xb7428680230a2e 0x39c06940ad8076) (w 0x22c0a085cb0bd6 0x8c28680ad0d36 0xb7401d80ff004e 0x200c14a40ad8d1e))))))) (q (q (q (q (q (q (w 0x2b434940d38c4a 0x1f5c35140ad9a46 0xd5c049888481bf 0x348c28a80ac81cf) (w 0x1ef420b86ca815b 0x100c09c41079442 0x115c08186c88273 0x2da41d3845f068a)) (q (w 0x5920a3c6470c4e 0x66600583a708ae 0x59407381f71651 0x85c30a819881cf) (w 0xd9403d8a670766 0x1ca41a0872d062a 0x145411780250e66 0x8ea03dc0ad004e))) (q (q (w 0xff430a83231506 0xb94533804f154e 0x9c04586a306ca 0xb74056851500f6) (w 0x9dc1188916809f 0xc1418b81b10d66 0x58c13982ab0766 0x9439487370e5a)) (q (w 0x15dc038833e80f7 0x5d457b80ff007a 0x28c60b862704ee 0x2c06a81a31266) (w 0xf60138215045e 0xf449981bf0e79 0xd9403d82e503de 0x2c04584dd0266)))) (q (q (q (w 0x13c013822f02ba 0xb743518515015a 0xb4426a89cc807b 0x63a027c29d1506) (w 0x1094027811d0266 0x186c42d89ae80f7 0x39c005842501d6 0x1ee013822f00f6)) (q (w 0xecc3e887170fcd 0x119c2478491065e 0x1ec0128039075a 0xb7428a80ad007a) (w 0x23c14e8184807b 0x20c005818f0472 0x20c1c6822d015a 0x474013815d0266))) (q (q (w 0xd1a03dc515015a 0x1d5c03086490c4e 0x1d2439c83210ec6 0x163403d876d0ef6) (w 0x14540568025004e 0x102408c407b807a 0x1ca439b872d0e56 0x1d82051c72f0e66)) (q (w 0x24cc3a583cd03f6 0x92c021838d031e 0x10e013815d0266 0x121412a88df0431) (w 0x102432386690cfa 0x1cf43a3873b0c92 0x9c10a80430e7e 0x2b435180250146))))) (q (q (q (q (w 0x10e03d803d0a2a 0x1d244a581190ec5 0x298c5728c8b0eda 0xf403d80430b1a) (w 0x13c0c740438a2a 0x4cc08e87c9085e 0x10c28a803d015a 0xebc01f8174809f)) (q (w 0x189c31a800d04ee 0x92c324838d00a2 0x1ce41908bd700c2 0x322c3b8876d0e92) (w 0x9c012858d14c6 0xf426e80ad009e 0x19d4247403f8a2a 0x314463683450712))) (q (q (w 0x10c40ed848e809f 0x173c3308cd50d66 0x1cac02786270d12 0x1cbc39483410e6e) (w 0x119c0568025004e 0xe243ec848e80a3 0x19a43a9852b09e6 0x1d543a684c10c92)) (q (w 0x704027407b842a 0x119c030807b0d3e 0xf4a03dc027042a 0x1ad4218848f0712) (w 0x1d1c39d84c109b6 0x14410a807b0e7e 0xfc01e8515004e 0x192201fc04308ce)))) (q (q (q (w 0x1d9c027862711ea 0x71c3a187330ea2 0x2b40128467007e 0x10c01e8515004e) (w 0xf6691868f05ba 0x834108828705dd 0xf201fc6030c7a 0x20fc309403d8372)) (q (w 0x136401e404399a6 0x2e5c396403d815a 0xbc4366404f804a 0xf40a980231116) (w 0x2682028c03d0112 0x1f4028407b8302 0x5dc01e4051807a 0xee0be816d0076))) (q (q (w 0xec012805105b9 0x52c00f806e8077 0x2dec037403d829a 0x9c06081f502a2) (w 0x57401e81830d36 0x348c07c803912ae 0x2602028c03b004e 0x2fb418a807d8816)) (q (w 0xf8c396826d0d66 0x2d3c5678c288113 0x2cd419940a38c12 0x31640518574815b) (w 0x7b40c140a3842a 0xf4037800b0072 0xd0a060c0270076 0x17450781511512)))))) (q (q (q (q (q (w 0x60c27480bd0866 0x1e401c895703ca 0xf4060800705aa 0x348c01d80270592) (w 0x3e41d2805107c6 0x13bc08840d58076 0x9c0ae800f071a 0x20a007c0270342)) (q (w 0x35407c800f0266 0xec02883e302da 0x9040c68144801f 0x542028c23f05aa) (w 0x9c037800b0196 0xb72065c03b0592 0x1afa007c371001e 0x356177827f18b2))) (q (q (w 0x45a075c2c90015 0x239451841198072 0x43c08b411d86fe 0x2c1648d22828b) (w 0x32c15141638076 0x30439c416d804e 0x412060c0090b1a 0x18143a387030f4e)) (q (w 0x22e4534854f0c06 0x7b2082c2151766 0x1ae2004c00900de 0x18143b0870701ca) (w 0x8545d98a69020a 0x24351800f0182 0x1a6a060c0270076 0x3060b180c102da)))) (q (q (q (w 0x9c04588bd0159 0x1a62072c0070076 0x22240a880551016 0x1a5c10a8105017a) (w 0x1a6c0f283450d3a 0x1a5c013821501ca 0x1c16a81d1001e 0xdc4351803b0182)) (q (w 0x12e4060c03b01f2 0x5741c680ac81cb 0xec01382dd0116 0x1545a3408b9a46) (w 0x22c09d838d015a 0x23d4691803b004e 0x22e06080e5004e 0x27f460b80391639))) (q (q (w 0x1cea010c02105ba 0xdec24487470812 0x189c3f286270c8e 0x840f283450b9a) (w 0x1540a588a1000e 0x228444480cf02a2 0x22c35180cf0d2e 0x304007803b004e)) (q (w 0x552010c03b01f2 0x115c4e7897f0b1a 0x1d2c16782b7068a 0x2c004808f17e6) (w 0x740078027033a 0x52c0a6801f00aa 0xec0108153028a 0x3e010811914c6))))) (q (q (q (q (w 0x22e0a98be51461 0x7c045811d001d 0xec0a2814b029a 0x1ad2007c02102a6) (w 0xea010cc29010a 0x1434007408581d6 0x27cc11f400f9a46 0x1a2045c027006a)) (q (w 0xb6c518408f861a 0x52c0a6801f022e 0x3a056c15306fe 0x594005400f82fa) (w 0x39c00540c18596 0x119c065828f0a1a 0x3c5af89150182 0x1be0378b3c8183))) (q (q (w 0x214037838105b9 0x30409d800f004e 0x30409d809d0076 0x1be28b803b004e) (w 0x1a4a042cc2d04c9 0x1bc691409d81aa 0x30621289fc80df 0xfec1d9806305b9)) (q (w 0x2dec4ce8b5f122a 0xb54013800500a2 0x3440a880c1000e 0x146037800f0076) (w 0xe02031c1370701 0x13f423385a90ed2 0x1c028806380c6 0x42c16e800f00de)))) (q (q (q (w 0x348c028806f000e 0x9c3f081f880a3 0x30601d8151001e 0x14060806305b9) (w 0x14406788a1000e 0x348c01d800f00de 0x1fd2002c03b01f2 0x12ec0a78b5b121e)) (q (w 0x1adc0448005004e 0x12ec44682c50d36 0x3641154007800a 0x4cc00182c50106) (w 0x3e00280270a2a 0x1a01dc3cf0475 0x10ba003c00f0a1a 0x157c01d80070b56))) (q (q (w 0x5439f4007800a 0x183424d805f0dda 0xee4349819f0352 0x1f5c3018005004e) (w 0x1a8c28a81b1042a 0x1c45c859b09ba 0xcea007c0270976 0x1bc40e3870d165a)) (q (w 0x6c42ea81bf0a9e 0x1d2c28a84bb1172 0x1c013800f0d36 0x286c397400f8a1a) (w 0x5637287010e52 0x3e00780050279 0x224200ac0150d65 0x2eb4030883b1666))))))))) (q (q (q (q (q (q (q (q (w 0x82028c43f064e 0x22444188bcf00c2 0x17e3eb82150c06 0x1de43868b2d02d5) (w 0x1bd202fc05f038e 0x17c37886ed130e 0x143445c801500a2 0x3c34d86b71272)) (q (w 0x3e00380270a2a 0x13c0d8827706a1 0x1bac398854e809f 0x74407f827480a3) (w 0x1440308af702ea 0x9c10a800502c2 0xaf4030835480a3 0x85402882770662))) (q (q (w 0x1a8c0028161004e 0x13e00284bb009e 0x50405080ff05a5 0x140b0802719a6) (w 0x140b0802700c2 0x145409e804e80a3 0x1c00780050a1a 0xd04093872a809f)) (q (w 0x1b94359826d0e6e 0x1d44206876680bf 0x18417287790d7e 0x9c0028161024a) (w 0x1bd4198898680c7 0x1bc437686e9087e 0x24e4027805f00c6 0x1c007850d0a2a)))) (q (q (q (w 0x9fc3814007804e 0x89c386400f8d6a 0x334c44885c9042a 0x912027c02700c2) (w 0x31842e38b4f0c7a 0x17e002802719a6 0x20dc1328831007d 0xb5c000811a807f)) (q (w 0x203c2e982670bca 0x27bc2e485a103d2 0x2ba413d8a93032e 0xd0439780150506) (w 0x1b9438087290d66 0x20ea000c027000a 0x9c5838693185a 0x333c34785150d32))) (q (q (w 0x24e426e85150002 0x80c0e883928003 0x62c0c4819105d2 0x9c00281ad0466) (w 0x5413b80de802b 0x172c2e385eb0c06 0x584013806100a2 0x16412d4015800a)) (q (w 0x1a5c00a868e80c7 0x428680070a2a 0xf5463240019272 0x562af806c800f) (w 0x2a82036c0050449 0x1be43e83ef0572 0x1a6403083d512c5 0x9c00086970d26))))) (q (q (q (q (w 0x1332041c68f0d16 0x2292000c0830002 0x3e41dc887d040e 0x21f411483368107) (w 0xd72044c0f90d62 0x157c2338a61085e 0xee41c040c1800a 0x16b416940cb81f2)) (q (w 0xafa067c00501f2 0x15459a40d188ae 0x35601381510222 0x36600280830001) (w 0x3e422a88e30665 0x37e34284eb09da 0x16ec166859f1ac9 0x1a6c01380a318b2))) (q (q (w 0x39e0b3859281cb 0x74407c869701ca 0x7f2072c0010666 0x1c1c5a7827f0162) (w 0xccc0e880e50d72 0x2c634b8001004e 0x102c6328b851301 0x1a6c013868b0722)) (q (w 0x1ae4632870681cb 0x8a404680f501ca 0x3e401386970162 0xfa046c0a10002) (w 0x234351403f84fe 0x3941f28bd0811b 0x191c313869b0722 0x2c601381530b9a)))) (q (q (q (w 0x2c435c8c630e0d 0x9c10a80d50452 0x54c1cd80550d36 0x1dea058c0f90296) (w 0x1afc3688b2d007e 0x54c058870d0eba 0x1a5c013808d0296 0xfe00080f90d36)) (q (w 0x2ac0b382cd13f1 0x1ad438187e30e86 0x3e428a803f0e7a 0x37c34d8697004e) (w 0xfe002800101b2 0x1e6c3e988170e21 0x284c3cc83c90656 0x1e7c1c8854f04aa))) (q (q (w 0x226c30187ad042a 0x1f5c30488030c0e 0x1d843cb88d0811b 0x9c3838b4f0eb2) (w 0x1404140b1800a 0x87403b877881ab 0x6fc046870d0d7e 0x1de01385d5000a)) (q (w 0x93c35f815f0ef1 0x14542ea80e700ee 0x22e406c869b0e96 0x9c34b84dd007e) (w 0x15842c48ce2807f 0x25ac18284571572 0x1d94145806510e6 0x1401380f90772)))))) (q (q (q (q (q (w 0x1a5c34e86a3003a 0x32f427a40778002 0x1d044fc86071136 0x1cf435a87030e92) (w 0x7401f806d00ee 0x9c34b86a3042a 0x5a409a814c80db 0x1941f7896b008e)) (q (w 0x1de07c83b90eca 0xfc013806d0341 0x236055800680db 0xe9c06cc6b90e0e) (w 0x18244e7880304de 0x2f4c49782ef08ae 0x9dc15683cf0802 0x9c2af805d002a))) (q (q (w 0x28c434d80050d2e 0x34e206fc03f00da 0x153c320827f1136 0xe4410a840b0542) (w 0x343c052821f0d7a 0x1a5c01f8a3101be 0x1b6036869b004e 0x18640098345057d)) (q (w 0xd9c1e4832b05fa 0x18ac5e88a1308ae 0x8541f1839119c6 0x182440186030d12) (w 0x743eb86071136 0x37e08a80068027 0x7400286b90e0e 0x37c38140e5804e)))) (q (q (q (w 0x129407280130d6a 0xfc01386970002 0x1a8c00e806d1172 0x65c00940df800a) (w 0x2c40df86930112 0x181441880df093e 0x7435187d70c06 0x9c34b8001000a)) (q (w 0x4e03688b9007e 0x153c35a808d0e05 0x25c36c408981b2 0x1b4468787790072) (w 0x224386875d0d7e 0x4c34d8a310e96 0x9c01f806d1172 0x107c03b40138d2e))) (q (q (w 0x14287850d051a 0x10045068298807f 0x9dc15683ab079e 0x5634d80150586) (w 0x2ac008870f0409 0x5433b86bd04fe 0x28c434d82c716fe 0x143c34b803f0a1a)) (q (w 0x560008013000a 0x844188603143d 0x1ad4381800f0156 0xfc34d8027002a) (w 0x4009850f0d2e 0x2941d582c2801f 0x9942fe863307da 0x1d64055827f061a))))) (q (q (q (q (w 0x1ae439e8707169e 0x2dfc01f869b001e 0x14013850d0a1e 0x3e00986970002) (w 0x12c11480a111b5 0x1a4c00e8005002e 0x4c00788b90a1a 0x23dc15b40158d2e)) (q (w 0x5c11a8c191066 0x143400a849f0043 0x3c0098001000a 0xfe2868012802b) (w 0x1d6404d830d013d 0x9c35c873d0ec2 0x8a4665406d800a 0x65c0ee40898022))) (q (q (w 0x9c04486c30d76 0x143c34d80110452 0x3c00a803f1462 0x3e34986970026) (w 0x23ec6668085004d 0x27430188310d26 0xf740418a7d0d36 0x3c28a8697004e)) (q (w 0x4e00080050a1a 0x142af84670199 0x1af41148c62802b 0x1a6c00a80111a1e) (w 0x3d434b81a100ce 0x3e401380130546 0x5600780050002 0x21cc4be8b9b0559)))) (q (q (q (w 0x143c07c810d023e 0x332c35e403f858e 0x8a401f869b010b 0x246c06082c704be) (w 0x3d40358697002a 0x3e401380130546 0x3c002800107ba 0xf0c00840158d26)) (q (w 0x119c32583810d36 0x4c00780050196 0x19201fc00101f2 0x42032c00506de) (w 0x1a5c01f80850452 0xa8c07c869b01ea 0x22601380010026 0x4c044803f0ced))) (q (q (w 0x21f40508006807f 0xfc34586930d46 0xa8c07a8697000a 0x407c80270026) (w 0x2d14023839a807f 0x2e7c22082ff06b2 0x1ac06584670c96 0x212044c00501f2)) (q (w 0x1a6c00886770452 0x143c24f80890386 0xa8c07a8015007e 0x1a5c000800501f2) (w 0x3e0138013001e 0x14092829b019d 0x60078001099a 0xad439b400f8a2e))))))) (q (q (q (q (q (q (w 0x1acc38087330e5e 0x1d464985f28023 0x1aec1f483c71122 0x65c3a787c50dda) (w 0x73413182651886 0x20c431687a70b82 0x1f5c30186050b8e 0x22e400886b7042a)) (q (w 0x146c00040138d36 0x127c2af8832802b 0xfe002800f002a 0x130420c867d0af9) (w 0x1cbc39b80a70032 0x1b9435987010e5a 0xddc0b088b9004e 0x98a03ac0050002))) (q (q (w 0xee44188a370142 0x5c30182290d26 0x22e401380750fae 0x14000837702c2) (w 0x119c1c58a8080eb 0xfc03a80170772 0x1a8c00a849f0f5e 0x3c000837702c2)) (q (w 0xfe0008511000a 0xf3c20087cf0d39 0x119c2588445055a 0xb0c0948821125e) (w 0x1adc34d805d0abe 0x58400a800f093e 0xfc002800106ee 0x1c3459680fc80eb)))) (q (q (q (w 0x22e400880130de2 0x1a6c013801500ea 0x41bb8161007e 0x14440004011800a) (w 0x4649c80110027 0x1e01380071a1d 0x161c2c58561174d 0x1c35e403f800a)) (q (w 0x232203ac693000f 0xdd41a583870f12 0x2e3404a8a670636 0x5841dc85ef0d62) (w 0x21601a800506ee 0x1adc03a80110ad1 0x584007849f010a 0x44002800106ee))) (q (q (w 0x1d60008511002a 0x44007849f0385 0xddc0b08075002a 0x1a03ac0050002) (w 0x1adc00786770a22 0x58434b801100ea 0x1e002800106ee 0x1a008c9190015)) (q (w 0x228400540079272 0x6c03ac0f9006a 0x9c2af82c30426 0x343a042c005093e) (w 0x22633b86bd18ca 0x8fc45082290142 0x58407c803504ae 0x14288802706ee))))) (q (q (q (q (w 0x540078697010a 0x252042c001000e 0x5c07c8035133a 0x2c242ea408d800a) (w 0xe0415b85fd0e96 0x1d4050801b04c6 0x5c180822901f2 0x1c013808d0d36)) (q (w 0x58400a80851172 0x3c002800106ee 0xddc0b086930026 0x222009c0050002) (w 0x8a434d80ab0a22 0x9c35e80170386 0x41bb8161010a 0x127c0098697000a))) (q (q (w 0x5843498015001e 0x4e002800106ee 0x3c18080f901e9 0x14000837702c2) (w 0xaaa000c013000e 0x1cfc3ac800780c2 0x2007c0270dda 0x13ac2f740138046)) (q (w 0x20ac5c68beb0eca 0xee40008025124a 0x191c1734015800a 0x9c00280a70032) (w 0x274c22b868f0d16 0x3c00a840114ce 0x143435185150772 0x83c097401b800a)))) (q (q (q (w 0x17c5a18107032a 0x29c013839100c2 0x9400d869280bf 0x17c3a3401b8002) (w 0x196425484c10f2e 0x65c00280a70032 0x3a424c868b004e 0x941dc8207001e)) (q (w 0x143435185150026 0x17e00d80050002 0x1bb437a81c90dd5 0x145402f86ad0dce) (w 0x1a4c00d850d0d46 0x9a200dc001004a 0x1724317840b0d82 0x23c3ac405f99aa))) (q (q (w 0x203c317865300be 0x1a640138cd50b92 0x115c2f3405f8d36 0x1aec35c8061189a) (w 0x9c02f86b50d7e 0x1f6c03e405f8d36 0x1f635684e30dd6 0x1abc384834d0e0d)) (q (w 0x1f402f8bcf0e06 0x1adc34d80270a1a 0x145400080250036 0x229c21180148037) (w 0x5600d8515000a 0x1a7c00dc08f004d 0x1724407862f0ca6 0x6a02fc02719aa)))))) (q (q (q (q (q (w 0x1aec407862f0ca6 0x1a64090805f0b92 0x9400a86b70d36 0x1a4c34780010a2a) (w 0x29200ac001004a 0x143c00986a30412 0x540138061000a 0x343c32880a480bf)) (q (w 0x4c013805f0d36 0x17e053850f002a 0x13203ec00500cd 0x119425980330056) (w 0xfc2c5854905fe 0x40028adb0b0e 0xeac09684bc8057 0x10044438997060e))) (q (q (w 0x64446380710056 0x8a456a826704ee 0x1a6c03980170602 0x1724407805f00fa) (w 0x94013806119a6 0x29c0028001002a 0x1a3c349868b0d32 0x1ac2015c001004a)) (q (w 0x4012806f0212 0x1db2019c49f000a 0x1a6c00d805f8dfe 0x203c31786530066) (w 0x9c5748cd30b92 0x87c01580150026 0x9434980150026 0x1af2015c68f0002)))) (q (q (q (w 0x18434080170be2 0x540098693004e 0x87c00080250056 0x5634780150026) (w 0xe1c13b805512e9 0x8a42a484450b0e 0x4e009880c8057 0x135a00ac0150a2e)) (q (w 0x52019c0010a2a 0xada037c0050106 0x6bc23f83330a92 0x13ac1a784ef05f6) (w 0x1f8c186856680e3 0x18b447d87cf07da 0x222434e84870c7a 0xafc16784570756))) (q (q (w 0x540c080f900e2 0x8c002850d0a2e 0x1bc00080250d36 0xb1403b40718066) (w 0x1424f82fb011a 0xfa45e3895e80e7 0x99c2fe86331006 0x359402f80ab032e)) (q (w 0x8c34d82f90292 0x3e4114858f00e6 0xcc03880170d42 0x400a82eb004e) (w 0xa1404f809a8067 0x9c6b186dd061a 0x2b841f54071800a 0x18f42ff862d0136))))) (q (q (q (q (w 0x1a7c038895f0c8e 0x13740c080270156 0x434d80230a2a 0x1a2c019806f0e96) (w 0x1d84142806c80e3 0x145426e80710d72 0xcc037874b0d36 0x25c36f406d8a2e)) (q (w 0x8c35e80a50d02 0x140c0804b0142 0x1b4350858f0066 0x5e436f406f8002) (w 0x1a6c17c81490d02 0x1a842c782eb0046 0x84037849e80e3 0x94019806d00e2))) (q (q (w 0x400280150302 0x20c07c81b68067 0x400280270a2e 0x7c45480dc80db) (w 0xbc4768c6f1246 0x5cc036830101f2 0x1400a80250066 0x5600084350002)) (q (w 0x400a81810485 0x540c08504803f 0x4c00f806d0002 0xcb4002803a8003) (w 0x2912009c001000a 0x10b41dc8925040e 0x230a00ac0050002 0x138c37884970f1e)))) (q (q (q (w 0x225200fc0b30442 0x2d3c0de875d042a 0x3132019c6eb0e5a 0x30a201dc7290a0e) (w 0x1b6679889100c2 0x1d9c55987a31185 0x1be37881c7043a 0x8543678aeb0e91)) (q (w 0x3162038c03b0f7a 0x13dc28040738c06 0x12fc3c88cd30e92 0x9dc13e82790b16) (w 0x854203840300da 0x201a01dc03b00e2 0x1b1c24b87db08be 0x176201dc03b0dee))) (q (q (w 0xcec44a849b04f2 0x1ccc0e38b2d00de 0x14019803b0de2 0x1645d2403b804e) (w 0x1b9c3ed825b042a 0x7c37286eb0de2 0x2cc11080af016a 0x106a00fc005004e)) (q (w 0x1f3c07f82b300e2 0xec2008433069e 0x4013801f0066 0x4c00a869b09ba) (w 0x117c2d1401f8a2a 0x1c1c389870d0e06 0x7c37087010d92 0xaaa00fc013004e)))))))) (q (q (q (q (q (q (w 0xd0439480e10756 0x30042e5403b804e 0x28a02cc1210722 0x19a4293859f0262) (w 0x1d2444a801900ae 0x12fc02c8c290e7e 0x9dc13e82790b16 0x9c01d821500da)) (q (w 0x1a6c009800509ba 0x34c32b40578a2a 0x162c6398c1480b3 0x2f5424d84bf0c9a) (w 0x1b9c1848059161e 0x15c37286f70dda 0x9c00284dd0066 0x145400980150d36))) (q (q (w 0x2e940318b0e80af 0x1b9c3ed821500b2 0x2bc05a86e50dd6 0x1402b80b30442) (w 0x1a6c28a802709ba 0x9e454f4057802a 0x318441d849b03d2 0x2cc55981930b42)) (q (w 0x71c3a18b2d00de 0x9c00286f10e66 0x18e238838480b3 0x1a6c26e805700b1) (w 0x18c2198515002a 0x51a00fc001003e 0x1c345e787030b9a 0x7c38087070e26)))) (q (q (q (w 0x7e28b8013004e 0xa7c17b80030ba1 0x15e0028001024a 0x1a2037c2070015) (w 0x172431a8659101e 0x1cbc1368ab30032 0x1401383410e52 0x4e417740698166)) (q (w 0x1db436a845f0dfa 0x194c301863d0036 0x17242e3880f0c5e 0x2cc01383090242) (w 0x5434d85110d32 0x30b441d869880e3 0x9c03180c904ee 0x2cc2888001000a))) (q (q (w 0xb6203bc0150d36 0xfac5c486290652 0x2bfc3138635187e 0x6f439e8019061a) (w 0x1a403b80710eb2 0x38c00280270166 0x1a6c28885730002 0x7c009868f002a)) (q (w 0x15c349851500ae 0x45228924803f 0x15e00283b9040e 0x125c0a084850379) (w 0x195c30585cf1006 0xffc18388c30cb2 0x3a40058499018a 0x25ac469845701fe))))) (q (q (q (q (w 0x1084215834f13a6 0x81c00780570802 0x141dc86a30176 0x1454013801f0002) (w 0xa046218c6080d3 0xec10a806d181e 0x1a6c01380b30066 0xcc03f86ea8067)) (q (w 0x14034869b00b2 0x1a4c00f851509ba 0x10c39740338a2e 0xca01dc7290e6e) (w 0x33d44f240338a1a 0x1ccc28383a68087 0x180c31e82ef0e5a 0x144048808080b3))) (q (q (w 0x4cc02c85c70f1a 0xb4c0c7819101e6 0x24cc13b829102b6 0x2c01483510186) (w 0xbdc001850d0a2e 0x145400f803302c2 0x26da001c001000a 0x9c2e38831006e)) (q (w 0x316200fc0b3000a 0x10a014c45f100e 0x88c44a40338812 0x65c2868027121e) (w 0x145401380b30d3e 0xde00a869b0d26 0x18d466988450035 0x9c05980190cb2)))) (q (q (q (w 0x4fc037401b800a 0x142ed84270772 0x5ac35340438002 0x9c5ad869f032e) (w 0x10c34d85170d26 0xdc00185150d2e 0xde1408c428007 0x1a5a001c0030d1d)) (q (w 0x6440ad80a10fea 0x1442e585eb0402 0x243c002816116b2 0xc286868f004e) (w 0x2021c7dd0007 0x31c4a940519a16 0x1e4028815b04e2 0x1409283930126))) (q (q (w 0x2e9434f40518002 0x145434c8b59121e 0x260c1a9817f0712 0x9c23480630206) (w 0x131c349835b02a6 0x96400080510086 0x11bc0ac40038006 0x2642af84331a2a)) (q (w 0x10e000800500ba 0xae44183390055 0xb0c48f843b0a05 0x140ef80010092) (w 0x1e00380268093 0x2032028c8d905e5 0x68401340438086 0x24bc189802a80b3)))))) (w 0x50c41080950876 0x142af8001006a 0xb0c09480b900b2 0xae24f80051012))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,15772156062),(2,115),(3,7748141471047520354335),(4,7600774714831592800303),(7,569520125665733685037633421344),(8,7933045821426375999626),(9,16980582635),(10,16712032471),(11,1917106),(12,1072090532207275337998464704534),(13,3800421135786149412895),(14,1761313),(15,124825391296333052754780175),(16,74962034910265230402773106),(17,2072769),(18,1581239),(19,46),(20,309519165554777856006091440157),(21,626472924366164553906000232479),(22,76473192180282668304949362),(23,123709823656095),(24,557138306461838825513752363142),(25,37783396411919996394340384),(26,1695883),(27,614087779435084065673339854887),(28,2072733),(29,337598327469101548734004435763791925600278),(30,7600779221730224848943),(31,1121523315305447608),(32,10403070086),(33,16712024295),(36,1139547611097481271),(37,127008022642802),(38,1053963273177809030),(39,4868350288183590418228381514719254),(40,19647110851799450076315670),(41,1581237),(43,15772352727),(45,968390482010407065),(47,138554170458214),(50,127008694263962),(51,1121523315909517426),(53,123709353574514),(57,1855545173246074912),(58,113810125013138),(61,123158255616033),(67,116560246309013),(69,1053956122594173062),(73,15771984011),(74,98415552807026),(82,138554170409056),(84,9335174021314071699570),(86,8265073695708532654113),(91,1269899),(92,693617018469081111),(93,8486470661086244921458),(104,13557293149),(106,15772344479),(107,23021427549280456207412550386527619550665038250098),(109,279805582297415733729370046478),(116,76171477238713923444752498),(118,41376886882631254195701503049010987122),(119,76171477274730071985692727),(120,1040455223410810994),(121,1286299),(123,968389382498361479),(124,1302683),(125,87971601793039),(128,1841989291971141638),(132,1466523),(135,10671595675),(136,11946770586),(137,8265006123571911639073),(139,123158188490785),(140,139103254872097),(145,1013423176527618095),(149,1581229),(171,123705729687699),(192,1581213),(195,337599989572097870612158911638599652261920),(208,1080992568866095151),(211,9150666030035837517881),(213,1013424279059439769),(217,9187559536323587883041),(221,12323433909682220646414),(225,76171477274748769992622194),(226,139103389261938),(236,14094516363),(238,4464404830053416091680),(239,136904365744242),(255,26297162157928486757777430),(259,15772303499),(271,138554170261582),(275,1896142440474533910),(296,1013424276106354777),(299,8633769856713981050927),(300,105563720744993),(333,129204562944139),(339,87421711753358),(340,9187559536325937012850),(343,1116998273120780461),(352,139103321718943),(353,1139547610090717298),(359,14094516383),(361,100615649935474),(368,720663361889706122),(369,1040394189776609303),(378,136903627317395),(381,136904366006386),(384,1917075),(391,871586261070430856250487660576),(398,132506252222617),(402,279794095989347741577211330592),(407,8486475169637500330190),(409,11946770591),(429,704545),(441,1013428124397019250),(444,15101214877),(447,113810192195723),(449,12987052816778924843040),(455,257522661221303457866307723295),(459,569514684465991779837639254030),(460,123709286916303),(461,10671538318),(464,990910129548935282),(475,14295916658),(476,14430134386),(485,9335174024612942643314),(496,995394484165582994),(520,65289705903537476936605844),(528,119311441690777),(560,4575211411229903487004),(565,23879015370789649801011222),(609,2064591),(611,132506251927705),(614,1917111),(641,9335174030109561127026),(662,12987052816778589241376),(676,134704335839346),(677,124808731189362),(692,138554170146880),(734,3514655),(739,3383583),(742,1950120765420855328),(749,1013428123927109746),(759,124259243548786),(779,224306009833544),(793,3514711),(819,1121514514984001650),(821,1013431426623348850),(827,138554170064950),(832,138555110015096),(850,136352328237113),(856,124259243802738),(903,9298212981920081043527),(946,118211057238130),(970,31435871654537908059422734),(976,1121520016703463538),(981,118761685827698),(1006,123158188507169),(1019,106115288629401),(1025,3514721),(1030,2064618),(1032,10537361542),(1040,139102114128026),(1046,87421577478278),(1048,3383607),(1057,36573843362474465589395478),(1061,1292563332980850710),(1063,9150593984536427307062),(1065,9150593972441799458873),(1072,36572404367797585294180384),(1076,932333094467477639),(1084,129207381516427),(1089,1139547610493419634),(1092,131956429406289),(1098,14508844000472858901004302),(1104,932332544376094855),(1121,13208332681418425950255),(1150,7637672709877576908938),(1159,131954280636463),(1160,1013430876934234265),(1169,15101305032),(1205,14094540954),(1210,16926990841650492131688462),(1217,123709622419609),(1224,26296202859679909463449626),(1243,10551929453568162258970),(1264,11437373169657520209951),(1280,14765211731),(1306,1441214007528063023),(1310,26296534905579585849786399),(1314,118207768879242),(1418,1135012671227527324),(1453,113260301246479),(1454,4178567593700861147179912358264863),(1455,129207717437594),(1457,279800745413397013714170011662),(1461,12617969311018801094687),(1462,1013397337601654926),(1475,9298217483318403915915),(1490,255041945181199821217651351566),(1543,9150512907648506642489),(1550,1013416031379914905),(1556,8486430115490425069607),(1558,126456051392551),(1569,9150620988537844391975),(1596,1121530462734844057),(1603,1013430876934668495),(1641,10551893420373096783894),(1648,1950145502217715726),(1671,138554573144176),(1678,10552249226735435120654),(1693,138554169868318),(1696,871584748658219275904130596896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1340ec836b08fd 0x433383b90016 0x136180800505f6 0x7e44a801f00e5) (w 0x854026869b0166 0x127c02f8d0f032e 0x166021802b004e 0xd1402d846b043d)) (q (w 0x1eac3b2896b060e 0x9c000842d0772 0x176002849f05f6 0x343c0cb8215003d) (w 0x1a6c00fc02700be 0x16407980b900ba 0xae02180050056 0x204404a803501ad))) (q (q (w 0x199c17a86b1009a 0x127c17d81df0002 0x6c10f404d800a 0x13434d851100be) (w 0x10c24f802b0092 0x220a015c0030d2e 0xb0c281843b09a2 0x1a4a024c001000a)) (q (w 0x303a015c68f0056 0x1c0288095006a 0xee410a80a1018a 0x1401386a30096) (w 0x2d8a003c2290002 0x8540288c0f00c2 0x12e05980170452 0x12c3a181a7009d)))) (q (q (q (w 0x146c025c0b3004e 0x1e00b80070d36 0x214c10a82e300a1 0x5c11480070eba) (w 0xac34b8005004e 0x2d72003c6930006 0x143c003404d981e 0x13e0778680800f)) (q (w 0x2e202cc84b19a5 0x9c02c805d8212 0x42031c229000a 0x18c3948035148a) (w 0x4013872f032e 0x25d2008c0050772 0xde0308059006e 0xdc6078b5b12e9))) (q (q (w 0x143588229004e 0x1ac402e8003093e 0x44001849f000a 0x127c00285ef0d62) (w 0x4600380030056 0x4401a80f70129 0x400283b90d62 0x460018007093e)) (q (w 0x185c2de8101136d 0xc2c1b185fd08c2 0x14b4133800d078a 0x2c5b583eb0706) (w 0xd431a86470452 0x65c00c80170602 0x1cdc397803b0812 0x2cc00280270e5a))))) (q (q (q (q (w 0x30a40ee8746801b 0x9c00b8229006e 0x20c403940198166 0x9c3bc8c4304ce) (w 0xee00b82290166 0x200c5b5830f1401 0x17f407f82150c66 0x10244f0899100a2)) (q (w 0x2cc013803b0502 0x1a7428880170452 0x4434d800d0032 0x166c01580070006) (w 0xcc354400d8d26 0x15a434080a5009e 0x340e1869b0cee 0x1c001849f000a))) (q (q (w 0x1332003c68f0056 0x1f74003800d8006 0x1421c83ca800f 0xe8424740118002) (w 0x4002842701e2 0x12c349401988ce 0x6434d851b0a1e 0x1a5c00380110006)) (q (w 0x321c197848e8023 0x400284270772 0x400280a88033 0x260c08488208057) (w 0x2cc01b804d005a 0x400b8229004e 0x71400c869b0d2e 0x440028003093e)))) (q (q (q (w 0x1a4c00384670056 0x112c1b4848e8023 0x31e401f854908ca 0x143c487805104ee) (w 0x10e4033869b0166 0x141148001004e 0x1942ed80408033 0xae1808001000a)) (q (w 0x13c0158a3d0d35 0x5c11480070032 0xc00885690cee 0x2c05b80ec8033) (w 0x43d0866700b6 0x1424f82fb0602 0x87c288801e8057 0xac34d80b30036))) (q (q (w 0x6402f8569000e 0x6e00180110cee 0x2cc01b8511043d 0x70c192869b1a1e) (w 0x17c0cb801b009e 0x19dc2b48019093e 0x8a400280270022 0x463478003002e)) (q (w 0x412c84c70365 0x660028011000e 0x15a411386051469 0x1a4c013804f1a1e) (w 0x4412c84c70072 0x6400180070002 0x441ad86930166 0x210c1cc82508033)))))) (q (q (q (q (q (w 0xedc0ff84c10e1e 0x65c02786810756 0x17c11481b306f2 0xc01380171a1e) (w 0x1412c8039098e 0x2cc000800702a6 0x64008835b0d26 0x4412c80391a76)) (q (w 0x342001c00d0006 0x191c0dd8487068a 0x2282003c5cd0c4e 0x1454021400d817a) (w 0x6ec27085288023 0x1c31386690eb6 0x14200cc2150b9a 0xe6c34986a50142))) (q (q (w 0x5c114801900aa 0x222434c8019842a 0x4428a8697004e 0x22a008c6a30006) (w 0x3e40088075017a 0x145418080030002 0x3412b40118a1e 0xdfc47e400d806a)) (q (w 0x9c07c800c8037 0x44a006c001000a 0x7e0a980ad10d2 0x145440681190021) (w 0x4c00681a08023 0x4e0088003004e 0x2a015c0d50005 0x2601380010012)))) (q (q (q (w 0x24c2a585a709e1 0xa6c103835710f2 0x1c3238d40805b 0x2f41cd80550b9a) (w 0x14013802d0012 0x1a5c44480030002 0x4c015869b0d3a 0x2182003c5170d46)) (q (w 0x61c00c87471852 0x84114869d0d46 0x144448697002e 0x243c008849f0006) (w 0x340138013000e 0xe5a003c003000e 0x1a34153800980aa 0x1a7401380290002))) (q (q (w 0xc015869b0d52 0x222434b8027121e 0x145c3518011000e 0x3ea003c007101a) (w 0x1a644448ba5021e 0x7c34f890f022e 0x1c0a9835b0d26 0x440018001004e)) (q (w 0x2032006c50d000f 0x1c006849f0092 0x30b40ee40078022 0x1c34b86930d4e) (w 0x5c11480270022 0xeac1674007801a 0x114088822903fe 0x53418680a1008e))))) (q (q (q (q (w 0x65c34c814b007a 0xd6c349801f021e 0x1c34f811702a6 0xc00080270022) (w 0x53405e882c800f 0x40b8815716da 0x1c0b882c0801b 0x32008c0010006)) (q (w 0x19ac487869b0012 0x143448884950712 0x40b880050872 0x9c00180070a2a) (w 0x62415780308013 0x2f414d8b15010e 0x1ac0a5803d1306 0x9c07c8b5f0246))) (q (q (w 0x1c0008171000a 0x2600880090006 0x6c00480111019 0xc003817102ae) (w 0x3e416940078002 0x140018007017e 0x1e01180038002 0x3628a8009901a)) (q (w 0x18f4346845f090d 0x465ad8d1d0b8e 0x222434d869d0d26 0x1ec28680150d52) (w 0x1c00180250302 0x19644614013804e 0xffc07f830719c2 0x108424c80c512d6)))) (q (q (q (w 0x3c02b80e90016 0xee405d86a3040e 0x4002801d0d26 0x4c0138b5b000e) (w 0x2e0018025001a 0x1a7444481810021 0x36a007c003004e 0x1c0c3868709109e)) (q (w 0x2d6c00386a9001e 0x2c34d869d0026 0x340018025004e 0x24286800300f6) (w 0x5bc07c82e08013 0x2032005c0010006 0xccc167854b170e 0x4ac0058045008e))) (q (q (w 0x1400380f9029a 0x24000800302de 0x1e00384c28013 0x82c60e40098012) (w 0xc341c7879504ee 0xaa435386990982 0x5ec1b9869b063a 0xc00080050012)) (q (w 0x9c5ad8027032e 0xc7435180250d26 0x24000800d0d3e 0x16003868f0006) (w 0x1fdc0d589830821 0x119449183e10256 0x604029817b005e 0x2400281570006))))))) (w 0x2 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h61 h72 h94 h95 h109 h111 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573951 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1154 u31 31) u55 55),Z2223,Z3613⟩,⟨(R u1 Z423 1),Z1401,Z2435,Z3868⟩,⟨Z619,(R u98 Z1736 98),Z2789,Z4035⟩,⟨(R Z827 u72 72),(R u119 Z1990 119),Z3113,Z4167⟩⟩,⟨⟨(R u65 Z126 65),Z1226,Z2253,Z3683⟩,⟨Z512,Z1432,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨Z658,(R Z1794 u97 97),(R u119 Z2855 119),Z4061⟩,⟨Z949,Z2058,(R (R Z3203 u30 30) u64 64),Z949⟩⟩,⟨⟨(R u65 Z221 65),(R Z1285 u81 81),Z2273,Z3761⟩,⟨Z545,(R u94 Z1479 94),Z2652,Z3937⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1841 98),(R u61 Z2931 61),Z4109⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),Z3434,(R u82 Z1000 82)⟩⟩,⟨⟨Z320,(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3826⟩,⟨Z564,(R u94 Z1542 94),(R u61 Z2708 61),Z3964⟩,⟨Z789,(R u34 Z1911 34),Z2994,Z4139⟩,⟨(R Z1070 u81 81),(R u98 Z2161 98),Z3506,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1176 u95 95),Z2229,Z3618⟩,⟨(R u65 Z441 65),Z1407,(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨Z632,Z1751,(R Z2804 u114 114),Z4044⟩,⟨(R u82 Z906 82),Z2011,(R Z3121 u123 123),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2257,Z3704⟩,⟨Z519,Z1439,(R (R Z2616 u55 55) u59 59),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u109 Z664 109),(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z4067⟩,⟨Z960,(R Z2063 u72 72),(R (R Z3224 u125 125) u128 128),Z960⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u109 Z2320 109),Z3765⟩,⟨Z550,(R u94 Z1527 94),Z2678,Z3944⟩,⟨Z755,(R (R Z1877 u33 33) u45 45),Z2948,Z4113⟩,⟨(R u82 Z1010 82),(R u34 Z2128 34),Z3463,(R u82 Z1010 82)⟩⟩,⟨⟨Z343,Z1370,(R u109 Z2359 109),Z3832⟩,⟨Z594,(R u94 Z1552 94),Z2736,Z3970⟩,⟨Z804,(R u98 Z1932 98),Z3003,Z4155⟩,⟨(R u18 Z1077 18),(R (R Z2193 u47 47) u59 59),Z3539,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,Z2235,Z3633⟩,⟨(R u65 Z449 65),Z1423,(R (R Z2484 u111 111) u128 128),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u109 Z648 109),Z1777,(R u127 (R u119 Z2840 119) 127),Z4048⟩,⟨Z917,Z2019,(R u63 (R u61 Z3128 61) 63),Z917⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1262,Z2262,Z3721⟩,⟨Z530,Z1443,Z2623,Z3924⟩,⟨Z704,(R u98 Z1827 98),Z2901,Z4074⟩,⟨(R Z966 u81 81),(R (R Z2089 u33 33) u45 45),Z3324,(R Z966 u81 81)⟩⟩,⟨⟨Z282,(R u82 Z1322 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3784⟩,⟨Z556,(R u94 Z1533 94),Z2690,Z3950⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z1887 109),(R (R Z2961 u123 123) u125 125),Z4120⟩,⟨Z1023,(R u98 Z2145 98),Z3488,Z1023⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3854⟩,⟨Z599,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2751 u125 125),Z3977⟩,⟨Z810,(R u98 Z1943 98),(R Z3017 u114 114),Z4159⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2200,Z3559,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,Z2242,Z3644⟩,⟨Z472,Z1427,Z2488,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u109 Z653 109),Z1789,(R u127 (R u119 Z2847 119) 127),Z4054⟩,⟨(R Z938 u17 17),Z2042,(R u61 (R Z3149 u45 45) 61),(R Z938 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2268,Z3745⟩,⟨Z541,(R u61 Z1465 61),(R u119 Z2633 119),Z3931⟩,⟨Z719,(R u98 Z1837 98),(R u61 Z2918 61),Z4078⟩,⟨(R u18 Z983 18),(R u109 Z2102 109),Z3333,(R u18 Z983 18)⟩⟩,⟨⟨Z316,(R u82 Z1329 82),Z2341,Z3792⟩,⟨Z560,(R u94 Z1538 94),(R Z2696 u114 114),Z3957⟩,⟨Z781,(R Z1901 u97 97),Z2966,Z4135⟩,⟨Z1058,(R u98 Z2154 98),Z3495,Z1058⟩⟩,⟨⟨(R u1 Z415 1),Z1395,Z2369,Z3862⟩,⟨Z615,(R (R Z1657 u95 95) u128 128),Z2768,Z4019⟩,⟨Z819,(R (R Z1979 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),Z4163⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3575,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1155 u31 31) u55 55),Z2224,Z3614⟩,⟨(R u65 Z434 65),Z1402,(R (R Z2456 u47 47) u64 64),Z3869⟩,⟨Z620,(R u98 Z1739 98),Z2793,Z4038⟩,⟨(R Z829 u72 72),(R u119 Z1996 119),(R (R Z3118 u123 123) u128 128),(R Z829 u72 72)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1231 u72 72),Z2254,Z3684⟩,⟨Z513,Z1433,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3914 u8 8) u72 72)⟩,⟨(R u109 Z659 109),(R Z1795 u97 97),Z2859,Z4062⟩,⟨Z951,(R Z2060 u72 72),(R u94 Z3221 94),Z951⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),Z2275,Z3762⟩,⟨Z546,(R u94 Z1481 94),Z2654,Z3938⟩,⟨(R (R Z749 u31 31) u47 47),Z1850,Z2932,Z4110⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3437,(R u82 Z1007 82)⟩⟩,⟨⟨Z340,(R (R Z1364 u31 31) u59 59),(R u109 Z2356 109),Z3829⟩,⟨Z565,(R u94 Z1546 94),(R u119 Z2727 119),Z3965⟩,⟨Z790,(R u34 Z1916 34),Z2995,Z4140⟩,⟨(R Z1072 u81 81),Z2170,Z3517,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1182,Z2230,Z3619⟩,⟨(R u65 Z443 65),Z1412,Z2472,(R (R Z3895 u8 8) u72 72)⟩,⟨Z645,Z1754,(R Z2805 u114 114),Z4045⟩,⟨(R u82 Z907 82),Z2013,(R (R Z3122 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨Z139,Z1236,Z2258,Z3706⟩,⟨Z522,Z1440,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z665,(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z4068⟩,⟨Z961,Z2064,Z3317,Z961⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1308 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3769⟩,⟨Z551,(R u94 Z1528 94),Z2681,Z3945⟩,⟨(R (R Z773 u95 95) u111 111),(R u109 Z1880 109),Z2958,Z4115⟩,⟨(R u82 Z1011 82),(R u34 Z2131 34),Z3464,(R u82 Z1011 82)⟩⟩,⟨⟨Z344,Z1381,(R u109 Z2361 109),Z3847⟩,⟨Z595,Z1606,(R u119 Z2738 119),Z3972⟩,⟨Z806,(R u98 Z1936 98),Z3004,Z4156⟩,⟨(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),Z3540,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,Z2236,Z3635⟩,⟨(R u65 Z450 65),Z1424,(R (R Z2485 u111 111) u128 128),(R (R Z3901 u8 8) u72 72)⟩,⟨Z650,Z1779,(R u127 (R u119 Z2841 119) 127),Z4049⟩,⟨Z922,Z2025,(R u63 (R u61 Z3135 61) 63),Z922⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1265,Z2265,Z3722⟩,⟨Z531,Z1444,(R u119 Z2626 119),Z3925⟩,⟨(R u94 Z707 94),(R u98 Z1828 98),(R Z2911 u128 128),Z4075⟩,⟨(R Z967 u81 81),(R u109 Z2091 109),Z3325,(R Z967 u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1323 82),(R (R u109 Z2327 109) u125 125),Z3787⟩,⟨Z557,(R u94 Z1534 94),Z2691,Z3952⟩,⟨Z777,(R u109 Z1892 109),(R Z2963 u125 125),Z4121⟩,⟨Z1038,(R u98 Z2148 98),Z3489,Z1038⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z1392 u95 95) u123 123),(R u109 Z2365 109),Z3858⟩,⟨Z610,(R (R Z1631 u31 31) u64 64),Z2753,Z3978⟩,⟨Z813,(R u98 Z1944 98),Z3071,Z4160⟩,⟨(R u82 Z1115 82),Z2205,Z3560,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1213,Z2249,Z3661⟩,⟨Z498,Z1428,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u109 Z654 109),Z1790,(R u127 (R u119 Z2849 119) 127),Z4056⟩,⟨(R Z940 u17 17),Z2045,Z3177,(R Z940 u17 17)⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2269,Z3756⟩,⟨Z542,(R u61 Z1466 61),(R u119 Z2639 119),Z3934⟩,⟨Z724,(R u98 Z1838 98),(R u61 Z2919 61),Z4103⟩,⟨(R u82 Z997 82),(R u109 Z2103 109),Z3335,(R u82 Z997 82)⟩⟩,⟨⟨Z317,(R u94 (R u82 Z1331 82) 94),Z2342,Z3794⟩,⟨Z561,(R u94 Z1539 94),(R Z2699 u114 114),Z3958⟩,⟨Z783,Z1905,(R Z2989 u50 50),Z4136⟩,⟨Z1063,(R u98 Z2157 98),Z3496,Z1063⟩⟩,⟨⟨(R u1 Z417 1),Z1397,Z2370,Z3863⟩,⟨Z616,(R u34 Z1723 34),(R Z2778 u50 50),Z4022⟩,⟨Z822,(R (R Z1982 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),Z4164⟩,⟨Z1135,(R Z2220 u123 123),Z3577,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u119 Z1159 119),Z2226,Z3616⟩,⟨(R u65 Z437 65),Z1404,(R (R Z2458 u47 47) u64 64),Z3872⟩,⟨Z621,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z4039⟩,⟨(R u18 Z891 18),(R u119 Z2003 119),(R (R Z3119 u123 123) u128 128),(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1232 u72 72),Z2255,Z3686⟩,⟨Z517,Z1437,Z2594,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u109 Z660 109),(R Z1796 u97 97),(R (R Z2880 u55 55) u64 64),Z4063⟩,⟨Z952,(R Z2061 u72 72),(R u94 Z3222 94),Z952⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R u109 Z2307 109),Z3763⟩,⟨Z547,Z1490,Z2664,Z3939⟩,⟨(R (R Z750 u31 31) u47 47),Z1852,Z2946,Z4111⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),Z3439,(R u82 Z1008 82)⟩⟩,⟨⟨Z341,(R (R Z1366 u31 31) u59 59),(R u109 Z2357 109),Z3830⟩,⟨Z588,(R u94 Z1547 94),(R u119 Z2729 119),Z3966⟩,⟨Z793,(R u34 Z1917 34),Z2997,Z4153⟩,⟨(R Z1074 u81 81),Z2179,Z3521,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1184,Z2231,Z3620⟩,⟨(R u65 Z446 65),Z1413,Z2474,(R (R Z3896 u8 8) u72 72)⟩,⟨Z646,Z1763,(R u127 (R u119 Z2834 119) 127),Z4046⟩,⟨(R u82 Z910 82),Z2014,(R u63 (R u61 Z3125 61) 63),(R u82 Z910 82)⟩⟩,⟨⟨Z175,Z1247,Z2259,Z3716⟩,⟨Z525,Z1441,(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R u94 Z700 94),(R u34 Z1815 34),(R u119 Z2888 119),Z4070⟩,⟨Z963,Z2068,Z3318,Z963⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R (R u109 Z2324 109) u111 111),Z3773⟩,⟨Z554,(R u94 Z1529 94),Z2682,Z3946⟩,⟨(R (R Z774 u95 95) u111 111),Z1882,(R (R Z2959 u123 123) u125 125),Z4118⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),Z3465,(R u82 Z1012 82)⟩⟩,⟨⟨Z346,(R Z1388 u95 95),(R u109 Z2362 109),Z3848⟩,⟨Z597,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u119 Z2739 119),Z3975⟩,⟨Z807,(R u98 Z1937 98),(R Z3015 u114 114),Z4157⟩,⟨(R u18 Z1089 18),(R (R Z2196 u47 47) u59 59),Z3542,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,Z2240,Z3639⟩,⟨(R u65 Z452 65),Z1425,(R (R Z2486 u111 111) u128 128),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u109 Z651 109),Z1780,(R u127 (R u119 Z2843 119) 127),Z4050⟩,⟨Z924,Z2028,(R u63 (R u61 Z3137 61) 63),Z924⟩⟩,⟨⟨Z194,Z1268,Z2266,Z3724⟩,⟨Z532,Z1445,(R u119 Z2627 119),Z3928⟩,⟨(R u94 Z713 94),(R u98 Z1829 98),Z2912,Z4076⟩,⟨(R u18 Z971 18),Z2093,Z3327,(R u18 Z971 18)⟩⟩,⟨⟨Z300,(R u94 (R u82 Z1325 82) 94),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3789⟩,⟨Z558,(R u94 Z1535 94),Z2693,Z3955⟩,⟨Z778,(R u109 Z1893 109),(R (R Z2964 u123 123) u125 125),Z4122⟩,⟨(R Z1048 u17 17),(R u98 Z2151 98),Z3491,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),Z2367,Z3860⟩,⟨Z612,(R u94 Z1643 94),Z2755,Z3979⟩,⟨Z815,(R u98 Z1948 98),Z3091,Z4161⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2211,Z3561,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1217,Z2250,Z3670⟩,⟨(R Z509 u66 66),Z1429,Z2525,(R (R Z3909 u8 8) u72 72)⟩,⟨Z656,Z1792,(R u127 (R u119 Z2850 119) 127),Z4059⟩,⟨(R Z941 u17 17),Z2051,(R u61 Z3183 61),(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2270,Z3758⟩,⟨Z543,(R u61 Z1467 61),(R Z2644 u123 123),Z3935⟩,⟨Z735,(R u98 Z1839 98),Z2922,Z4105⟩,⟨(R u82 Z998 82),Z2106,Z3337,(R u82 Z998 82)⟩⟩,⟨⟨Z318,(R u94 (R u82 Z1332 82) 94),Z2343,Z3813⟩,⟨Z562,(R u94 Z1540 94),Z2700,Z3959⟩,⟨Z784,(R u34 Z1906 34),(R Z2990 u50 50),Z4137⟩,⟨Z1064,(R u98 Z2158 98),Z3500,Z1064⟩⟩,⟨⟨(R u1 Z420 1),Z1399,Z2371,Z3864⟩,⟨Z617,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z4023⟩,⟨(R Z824 u72 72),(R (R Z1983 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z4165⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3578,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1167,Z2228,Z3617⟩,⟨(R u65 Z440 65),Z1406,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨Z630,Z1746,(R Z2802 u114 114),Z4041⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2006 u111 111),(R (R Z3120 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1233 u72 72),Z2256,Z3688⟩,⟨Z518,Z1438,(R (R Z2615 u55 55) u59 59),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u109 Z663 109),Z1799,(R (R Z2881 u55 55) u64 64),Z4064⟩,⟨Z953,(R Z2062 u72 72),(R u94 Z3223 94),Z953⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R u109 Z2309 109),Z3764⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R Z2670 u50 50),Z3940⟩,⟨Z751,Z1868,Z2947,Z4112⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3460,(R u82 Z1009 82)⟩⟩,⟨⟨Z342,(R (R Z1367 u31 31) u59 59),(R u109 Z2358 109),Z3831⟩,⟨Z590,(R u94 Z1551 94),Z2732,Z3969⟩,⟨Z796,(R u34 Z1922 34),Z2998,Z4154⟩,⟨Z1076,(R (R Z2191 u47 47) u59 59),Z3536,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1186,Z2233,Z3632⟩,⟨(R u65 Z447 65),Z1421,(R (R Z2482 u111 111) u128 128),(R (R Z3897 u8 8) u72 72)⟩,⟨Z647,(R Z1770 u33 33),(R u127 (R u119 Z2837 119) 127),Z4047⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2016,(R u63 (R u61 Z3126 61) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z187,(R Z1260 u17 17),Z2261,Z3719⟩,⟨Z528,Z1442,(R u119 Z2621 119),Z3923⟩,⟨Z701,(R u98 Z1826 98),(R u119 Z2891 119),Z4073⟩,⟨(R Z965 u81 81),Z2080,Z3319,(R Z965 u81 81)⟩⟩,⟨⟨Z244,(R u94 (R u82 Z1319 82) 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3774⟩,⟨Z555,(R u94 Z1530 94),Z2683,Z3949⟩,⟨(R (R Z775 u95 95) u111 111),(R u109 Z1886 109),(R (R Z2960 u123 123) u125 125),Z4119⟩,⟨Z1021,(R u34 Z2137 34),Z3467,Z1021⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1389 u95 95) u123 123),(R u109 Z2363 109),Z3849⟩,⟨Z598,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u119 Z2742 119),Z3976⟩,⟨Z809,(R u98 Z1942 98),(R Z3016 u114 114),Z4158⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2198,Z3543,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1197,Z2241,Z3641⟩,⟨Z471,Z1426,(R Z2487 u128 128),(R (R Z3903 u8 8) u72 72)⟩,⟨Z652,Z1781,(R u127 (R u119 Z2846 119) 127),Z4053⟩,⟨Z935,Z2039,(R u63 (R u61 Z3139 61) 63),Z935⟩⟩,⟨⟨(R u1 Z205 1),Z1273,Z2267,Z3730⟩,⟨Z539,Z1447,(R u119 Z2632 119),Z3929⟩,⟨(R u94 Z716 94),(R u98 Z1836 98),(R u61 Z2917 61),Z4077⟩,⟨(R u18 Z981 18),(R u109 Z2096 109),Z3328,(R u18 Z981 18)⟩⟩,⟨⟨Z314,(R u82 Z1328 82),Z2329,Z3791⟩,⟨Z559,(R u94 Z1536 94),(R Z2694 u114 114),Z3956⟩,⟨Z780,(R u109 Z1898 109),Z2965,Z4123⟩,⟨Z1051,(R u98 Z2152 98),Z3493,Z1051⟩⟩,⟨⟨(R u1 Z414 1),Z1394,Z2368,Z3861⟩,⟨Z613,(R u94 Z1644 94),Z2767,Z3980⟩,⟨Z816,Z1958,(R (R Z3092 u59 59) u64 64),Z4162⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2217 u111 111) u123 123),Z3572,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,Z2252,Z3680⟩,⟨(R Z510 u66 66),Z1430,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u109 Z657 109),(R Z1793 u97 97),(R u127 (R u119 Z2852 119) 127),Z4060⟩,⟨Z948,Z2054,(R u61 Z3185 61),Z948⟩⟩,⟨⟨(R u1 Z212 1),(R Z1282 u81 81),Z2271,Z3760⟩,⟨Z544,(R u94 Z1478 94),Z2647,Z3936⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1840 98),(R u61 Z2930 61),Z4108⟩,⟨(R u82 Z999 82),(R u109 Z2109 109),Z3339,(R u82 Z999 82)⟩⟩,⟨⟨Z319,Z1341,Z2345,Z3823⟩,⟨Z563,(R u94 Z1541 94),(R u61 Z2705 61),Z3960⟩,⟨Z787,(R u34 Z1910 34),Z2992,Z4138⟩,⟨Z1069,(R u98 Z2160 98),Z3505,Z1069⟩⟩,⟨⟨(R u1 Z421 1),Z1400,Z2381,Z3866⟩,⟨Z618,(R u98 Z1735 98),Z2787,Z4034⟩,⟨(R Z825 u72 72),(R (R Z1984 u47 47) u55 55),Z3111,Z4166⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3579,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
