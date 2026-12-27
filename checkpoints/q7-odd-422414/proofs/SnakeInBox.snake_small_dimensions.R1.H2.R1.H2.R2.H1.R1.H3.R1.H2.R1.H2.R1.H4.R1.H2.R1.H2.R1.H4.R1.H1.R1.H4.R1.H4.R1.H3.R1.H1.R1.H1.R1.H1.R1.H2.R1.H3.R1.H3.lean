import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 1515577) (lf 1941613) (lf 12482953274)) (node (lf 3422740499) (lf 106115557105825) (lf 7986896999) (lf 16241279066)) (node (lf 10805797007) (lf 62128917192783) (lf 8658034785) (lf 10805797007)) (node (lf 129205167022219) (lf 139103053652125) (lf 10201374744) (lf 129205167022219))) (node (node (lf 11208351879) (lf 16711622809) (lf 7449960527) (lf 128655746220096)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 136904835801273) (lf 133056611369066)) (node (lf 53328528744465) (lf 133055068520594) (lf 3350935) (lf 53328528744465)) (node (lf 96218744414351) (lf 106994141370980030466244642) (lf 10469769244) (lf 96218744414351))) (node (node (lf 11476770955) (lf 35738222026797) (lf 132506990739632) (lf 15704342595)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 8255135803) (lf 6789122479188201341064)) (node (lf 811043) (lf 531472590289027094) (lf 3187075) (lf 811043)) (node (lf 132503030849681) (lf 127008828350631) (lf 11677491246) (lf 132503030849681))) (node (node (lf 9731956875) (lf 138551150198940) (lf 1099011914909499570) (lf 16643981390)) (node (lf 12550627475) (lf 15906480331) (lf 1056891) (lf 12550627475)) (node (lf 1450151) (lf 67626206978131) (lf 131951059927056) (lf 1450151)) (node (lf 133053390676114) (lf 16712081641) (lf 13087719478) (lf 133053390676114)))) (node (node (node (lf 1204359) (lf 66524816023605) (lf 139104396091627) (lf 128655343566906)) (node (lf 10403094675) (lf 106115489988768) (lf 7986798647) (lf 15435874400)) (node (lf 1319055) (lf 132505178579089) (lf 8657838145) (lf 1319055)) (node (lf 1053944579064422538) (lf 138553297830044) (lf 133051108442136) (lf 1053944579064422538))) (node (node (lf 13356032135) (lf 4501284810151336165402) (lf 7449731119) (lf 138551351017536)) (node (lf 10268893331) (lf 1679561) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 10805813393) (lf 16443416787) (lf 3293509) (lf 10805813393)) (node (lf 96218677297294) (lf 133056612294850) (lf 133051376877596) (lf 96218677297294))) (node (node (lf 11476885643) (lf 35738221977629) (lf 1990771) (lf 16241942642)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 4722929499901061333084) (lf 7969822190145161576584)) (node (lf 10847144912192639614982) (lf 53332287348809) (lf 95667175669776) (lf 10847144912192639614982)) (node (lf 132504104607889) (lf 127558852591782) (lf 11677679662) (lf 132504104607889))) (node (node (lf 11745239183) (lf 4362592303) (lf 139104933028083) (lf 827478)) (node (lf 33537051025429) (lf 14027432077) (lf 1007735) (lf 33537051025429)) (node (lf 1515697) (lf 549489738181656650) (lf 85772107743256) (lf 1515697)) (node (lf 4353710855362368127014) (lf 1925227) (lf 12214599734) (lf 4353710855362368127014)))) (node (node (node (lf 1597587) (lf 106115288719513) (lf 131957302051020) (lf 138550948364346)) (node (lf 14161207443) (lf 680003) (lf 66528440164409) (lf 16643981408)) (node (lf 87971266216078) (lf 1728595) (lf 3326211) (lf 87971266216078)) (node (lf 61026184060967) (lf 576514084792107088) (lf 100066027552796) (lf 61026184060967))) (node (node (lf 10268778631) (lf 103916399583387) (lf 4722875450107926216784) (lf 1597526)) (node (lf 100615582834823) (lf 1630279) (lf 8389615723) (lf 138555109113976)) (node (lf 12953329809) (lf 16443482325) (lf 3260771) (lf 12953329809)) (node (lf 62126769446959) (lf 1892455) (lf 12214255651) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 68723570810909) (lf 4501537041969656250418) (lf 16913031292)) (node (lf 50031738724379) (lf 1663051) (lf 139104664527069) (lf 50031738724379)) (node (lf 12282290311) (lf 66526426882073) (lf 9664225296) (lf 12282290311)) (node (lf 92487031319405306755432466) (lf 13282160193960349040712) (lf 128654538260526) (lf 92487031319405306755432466))) (node (node (lf 1187857) (lf 1581121) (lf 138555110105330) (lf 16241279062)) (node (lf 103914386137229) (lf 61028331806795) (lf 974911) (lf 103914386137229)) (node (lf 1908921) (lf 1810525) (lf 102264782405656) (lf 1908921)) (node (lf 101717107957927) (lf 4501501009324950503466) (lf 131953610063926) (lf 101717107957927)))) (node (node (node (lf 4764852231) (lf 136901614297241) (lf 7584211047) (lf 12885606464)) (node (lf 86321931657363) (lf 1728707) (lf 4722911483302723125304) (lf 133056342933606)) (node (lf 35736342732817) (lf 50033618214931) (lf 3326245) (lf 35736342732817)) (node (lf 4058562945234340462606) (lf 576514084523606048) (lf 13087506460) (lf 4058562945234340462606))) (node (node (lf 900803498022609030) (lf 103366643761306) (lf 132507057856721) (lf 1597536)) (node (lf 1253401) (lf 127007083520135) (lf 8255332443) (lf 1253401)) (node (lf 106113677861009) (lf 48934106587207) (lf 3244397) (lf 106113677861009)) (node (lf 11879702673) (lf 4353927053985891008550) (lf 786467) (lf 11879702673))) (node (node (lf 112160656171146) (lf 139100906021021) (lf 133605898215603) (lf 15435874382)) (node (lf 10537361547) (lf 1679437) (lf 139104597410012) (lf 10537361547)) (node (lf 127005875364007) (lf 136354006204616) (lf 9664413712) (lf 127005875364007)) (node (lf 133603213598867) (lf 16175145191) (lf 138550143057966) (lf 133603213598867))) (node (node (lf 7674566190327676371080) (lf 4722659250934311747616) (lf 8121147507) (lf 827482)) (node (lf 8117288054694580748428) (lf 495439394686681102) (lf 8658067569) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 68725987057749) (lf 10201186328) (lf 58827831894059)) (node (lf 101167352135846) (lf 129758144512202) (lf 105565599039546) (lf 101167352135846))))) (node (node (node (node (lf 548875) (lf 35737953558553) (lf 68727060930667) (lf 12482986042)) (node (lf 5570224147) (lf 869298094524989600) (lf 7986896983) (lf 16643981402)) (node (lf 1319067) (lf 53331750412305) (lf 8658034753) (lf 1319067)) (node (lf 102266259726474) (lf 138553297895628) (lf 126454038577176) (lf 102266259726474))) (node (node (lf 13355835527) (lf 1531963) (lf 7449960495) (lf 131954281152576)) (node (lf 1237015) (lf 1646787) (lf 136905574121688) (lf 136355146301546)) (node (lf 53330676293657) (lf 1744981) (lf 3178821) (lf 53330676293657)) (node (lf 96768768688294) (lf 133606435250403) (lf 126454307012636) (lf 96768768688294))) (node (node (lf 10403045515) (lf 35738222026781) (lf 132506990543024) (lf 15705071722)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 2072701) (lf 7969714099905612644488)) (node (lf 1315106070263595042) (lf 1777753) (lf 3219847) (lf 1315106070263595042)) (node (lf 12953460881) (lf 127558852821190) (lf 13087653934) (lf 12953460881))) (node (node (lf 96216999387275) (lf 138551351550108) (lf 133605831098546) (lf 16912449614)) (node (lf 12550627467) (lf 13758980237) (lf 1056887) (lf 12550627467)) (node (lf 1515687) (lf 51133398278171) (lf 133050571571216) (lf 1515687)) (node (lf 1499191) (lf 16175145161) (lf 12214452278) (lf 1499191)))) (node (node (node (lf 1597575) (lf 66524816023577) (lf 132507057873101) (lf 131953878499386)) (node (lf 12013707411) (lf 106115221553312) (lf 7986667575) (lf 15704342624)) (node (lf 1269911) (lf 132505178546321) (lf 3162371) (lf 1269911)) (node (lf 7315365933) (lf 53332555800657) (lf 136349643374616) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 4501284809600976371738) (lf 1974385) (lf 639043)) (node (lf 100615582834835) (lf 1745097) (lf 136904768684216) (lf 138554572243056)) (node (lf 12953329821) (lf 14832836821) (lf 3293511) (lf 12953329821)) (node (lf 1450033) (lf 827491) (lf 136349911810076) (lf 1450033))) (node (node (lf 13624369291) (lf 68723839311925) (lf 4501537042520553046098) (lf 16643981379)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 4722929499901061333052) (lf 7969822190145161560200)) (node (lf 12282355879) (lf 66526963769431) (lf 100065222246416) (lf 12282355879)) (node (lf 1080969475564880016) (lf 127008761233574) (lf 11677728814) (lf 1080969475564880016))) (node (node (lf 11745222795) (lf 4228341815) (lf 136905641320661) (lf 15435874390)) (node (lf 103914386186389) (lf 15906611405) (lf 1007727) (lf 103914386186389)) (node (lf 1450121) (lf 549489738181656602) (lf 10200834072) (lf 1450121)) (node (lf 4353710855362368126998) (lf 59930565173323) (lf 12214640694) (lf 4353710855362368126998)))) (node (node (node (lf 106662426919046) (lf 136902151184567) (lf 138554371817676) (lf 12885450816)) (node (lf 12013756563) (lf 811075) (lf 4722911483303528562776) (lf 16912449632)) (node (lf 1318945) (lf 50033618231379) (lf 3350935) (lf 1318945)) (node (lf 4058562945784431853606) (lf 436899747296051232) (lf 102265050841116) (lf 4058562945784431853606))) (node (node (lf 10268844169) (lf 102816351084699) (lf 4722875450107926216752) (lf 737347)) (node (lf 12282159251) (lf 56630687948871) (lf 8389615707) (lf 12282159251)) (node (lf 88521223381137) (lf 14832803989) (lf 3309923) (lf 88521223381137)) (node (lf 62125695688721) (lf 4353927054535982596166) (lf 548899) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 134706483716307) (lf 704590)) (node (lf 50031738707987) (lf 58829979639883) (lf 139104664527037) (lf 50031738707987)) (node (lf 15503646887) (lf 66526963769369) (lf 13087408144) (lf 15503646887)) (node (lf 102816619585683) (lf 13282196226605860028488) (lf 131953073193006) (lf 102816619585683))) (node (node (lf 44532435656719) (lf 35738222010401) (lf 136355885498580) (lf 16643981398)) (node (lf 121508719730837) (lf 495439944778072134) (lf 909375) (lf 121508719730837)) (node (lf 1908873) (lf 68725987057755) (lf 105563317338136) (lf 1908873)) (node (lf 101717107957911) (lf 4501501008774590709802) (lf 133053121708086) (lf 101717107957911)))) (node (node (node (lf 9597689991) (lf 12953526425) (lf 7584211023) (lf 12885639232)) (node (lf 117108525703317) (lf 1859779) (lf 136905641238745) (lf 136354877866086)) (node (lf 53328528777233) (lf 102158438020455122562727954) (lf 3162407) (lf 53328528777233)) (node (lf 97318524510375) (lf 1859683) (lf 10469621788) (lf 97318524510375))) (node (node (lf 5033287691) (lf 102816283967642) (lf 132507057660081) (lf 827459)) (node (lf 2066179465188917542920) (lf 126457260597442) (lf 8255332411) (lf 2066179465188917542920)) (node (lf 864779649611399312) (lf 531473140380483654) (lf 3342701) (lf 864779649611399312)) (node (lf 16174686383) (lf 128108608643271) (lf 100067235512366) (lf 16174686383))) (node (node (lf 1171471) (lf 139101174472861) (lf 134156727894226) (lf 15704342606)) (node (lf 12550643867) (lf 7315497035) (lf 139104597409980) (lf 12550643867)) (node (lf 127005338427527) (lf 119311240331416) (lf 9664462864) (lf 127005338427527)) (node (lf 102266796662930) (lf 136904835915977) (lf 102266795671606) (lf 102266796662930))) (node (node (lf 7674638256168252850316) (lf 4722659250934311682080) (lf 8121147495) (lf 15435874394)) (node (lf 8117414157133615939732) (lf 1712209) (lf 8658067553) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 68725987057741) (lf 10201251864) (lf 102816082649227)) (node (lf 101167352135830) (lf 129758144512170) (lf 12482797626) (lf 101167352135830))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524816023607) (lf 110016382146554406048989228) (lf 12483035194)) (node (lf 5570256915) (lf 106115490054320) (lf 7986896951) (lf 16912449626)) (node (lf 10805764239) (lf 62127843434513) (lf 8657969249) (lf 10805764239)) (node (lf 128654538793098) (lf 121510263619740) (lf 128653061865496) (lf 128654538793098))) (node (node (lf 11208417415) (lf 4501284810151336230954) (lf 7449927759) (lf 133053792796736)) (node (lf 30238247673863) (lf 1679555) (lf 136905574121656) (lf 138554169589866)) (node (lf 53330676293649) (lf 14564368595) (lf 3195205) (lf 53330676293649)) (node (lf 96768768688270) (lf 128658297348290) (lf 128653330300956) (lf 96768768688270))) (node (node (lf 11476787339) (lf 68723839311931) (lf 132506722107568) (lf 16107044931)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 68727732084797) (lf 7969822190145161576596)) (node (lf 1368103) (lf 53332287348821) (lf 83572547584016) (lf 1368103)) (node (lf 16174817457) (lf 127558852821158) (lf 11677581358) (lf 16174817457))) (node (node (lf 9731956871) (lf 4362592315) (lf 2007157) (lf 737366)) (node (lf 837755303000948874) (lf 14832771277) (lf 1056879) (lf 837755303000948874)) (node (lf 1368201) (lf 67626206978123) (lf 136349106503696) (lf 1368201)) (node (lf 34638441930775) (lf 16712016073) (lf 12214517814) (lf 34638441930775)))) (node (node (node (lf 1204363) (lf 11511308765289750364184) (lf 139104127639757) (lf 133053390143546)) (node (lf 10403111059) (lf 581699) (lf 2039929) (lf 16107044960)) (node (lf 1269903) (lf 131955422757064) (lf 3187075) (lf 1269903)) (node (lf 1433647) (lf 53332555800609) (lf 138548666662936) (lf 1433647))) (node (node (lf 13745036271623) (lf 103916399648939) (lf 62129856946225) (lf 1597518)) (node (lf 10268893319) (lf 1745101) (lf 1121530463204868280) (lf 136355683172466)) (node (lf 10805780625) (lf 16443449557) (lf 3342675) (lf 10805780625)) (node (lf 35737416622125) (lf 860261) (lf 138548935098396) (lf 35737416622125))) (node (node (lf 13624500363) (lf 35738221912093) (lf 4501537042520553046066) (lf 16644595832)) (node (lf 1269787) (lf 15638143177) (lf 4722929499901061201980) (lf 1269787)) (node (lf 11745419399) (lf 53332287348761) (lf 102264245534736) (lf 11745419399)) (node (lf 1466419) (lf 1908841) (lf 11677769774) (lf 1466419))) (node (node (lf 11745222791) (lf 4228341807) (lf 139104664576213) (lf 15704342614)) (node (lf 121506572230805) (lf 14832738445) (lf 1007679) (lf 121506572230805)) (node (lf 1908913) (lf 549489738181591066) (lf 95667712540696) (lf 1908913)) (node (lf 4353710855362368028694) (lf 4501501009324950700106) (lf 126456051843126) (lf 4353710855362368028694)))) (node (node (node (lf 1543626759) (lf 12416639129) (lf 138554573168844) (lf 13087801408)) (node (lf 14161436819) (lf 1630403) (lf 4722911483303528562744) (lf 128658296356966)) (node (lf 35736342732825) (lf 63228026200147) (lf 3178789) (lf 35736342732825)) (node (lf 4058562945784431853582) (lf 576514084792107040) (lf 105563585773596) (lf 4058562945784431853582))) (node (node (lf 110511187435657) (lf 103366643826858) (lf 4722875450107926020144) (lf 1597530)) (node (lf 12282159239) (lf 47834057990151) (lf 8389615675) (lf 12282159239)) (node (lf 106113677893785) (lf 16443416725) (lf 3211625) (lf 106113677893785)) (node (lf 62126769446929) (lf 4353927054535982596134) (lf 704547) (lf 62126769446929))) (node (node (lf 85771571798154) (lf 106115557187741) (lf 134706483716275) (lf 737358)) (node (lf 50031738707979) (lf 129206375243915) (lf 139104664395965) (lf 50031738707979)) (node (lf 15503515783) (lf 136903762026649) (lf 9664315408) (lf 15503515783)) (node (lf 133603213631667) (lf 136905372803303) (lf 133052584837166) (lf 133603213631667))) (node (node (lf 114910844559497) (lf 35738221944865) (lf 138554908754132) (lf 16912449622)) (node (lf 121508719730829) (lf 495439944778072078) (lf 576527830432464958) (lf 121508719730829)) (node (lf 1044936280432230536) (lf 53332555816989) (lf 10201096216) (lf 1044936280432230536)) (node (lf 100617327796375) (lf 130307900334283) (lf 136351656640566) (lf 100617327796375)))) (node (node (node (lf 11208302727) (lf 16711688377) (lf 7584210991) (lf 12885688384)) (node (lf 85772108734610) (lf 598083) (lf 136905641238713) (lf 138553901154406)) (node (lf 53330676293661) (lf 133055135768770) (lf 3277107) (lf 53330676293661)) (node (lf 97318524510351) (lf 63229100089443) (lf 10469687324) (lf 97318524510351))) (node (node (lf 9597722763) (lf 1548349) (lf 132506789224625) (lf 15435874371)) (node (lf 3246771085906328846344) (lf 109964519030918) (lf 8255266907) (lf 3246771085906328846344)) (node (lf 319523) (lf 531473140380483606) (lf 3285391) (lf 319523)) (node (lf 106114751783057) (lf 128108608643239) (lf 102266258800686) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 105565801365660) (lf 134156727894194) (lf 16107044942)) (node (lf 102814874558611) (lf 14027432139) (lf 139104597278908) (lf 102814874558611)) (node (lf 127005875298439) (lf 136354006204568) (lf 126453501706256) (lf 127005875298439)) (node (lf 133053390700723) (lf 16712016103) (lf 105565330604086) (lf 133053390700723))) (node (node (lf 7674638256168252850312) (lf 4722659250934043246624) (lf 8121147479) (lf 15704342618)) (node (lf 8117414157133615939724) (lf 53331750412365) (lf 8658067521) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 68725987057693) (lf 10201284632) (lf 129205167055019)) (node (lf 101167352037526) (lf 129758144315562) (lf 13087752250) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 66524279136281) (lf 110016824881924623227781164) (lf 126456320278586)) (node (lf 10134659219) (lf 106115490054304) (lf 7986798679) (lf 827488)) (node (lf 1319063) (lf 62128917192721) (lf 8657969217) (lf 1319063)) (node (lf 128655344099466) (lf 138553297895580) (lf 131951596797976) (lf 128655344099466))) (node (node (lf 13355901063) (lf 4501284810151336230938) (lf 7449927727) (lf 136352327729216)) (node (lf 47832447000599) (lf 1745091) (lf 136905573990584) (lf 133057014022256)) (node (lf 10805813401) (lf 14832804051) (lf 3227973) (lf 10805813401)) (node (lf 96768768655502) (lf 133056343859394) (lf 131951865233436) (lf 96768768655502))) (node (node (lf 13624270987) (lf 68723570860061) (lf 1085497268139327664) (lf 16107724912)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 68727732019293) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 66526426882133) (lf 85771570872336) (lf 56628540203047)) (node (lf 16174686353) (lf 1044962122311188646) (lf 11677646894) (lf 16174686353))) (node (node (lf 96216999387271) (lf 4362592311) (lf 68727597867123) (lf 786518)) (node (lf 1286173) (lf 15906513101) (lf 1056831) (lf 1286173)) (node (lf 1908903) (lf 50033349713947) (lf 138548129792016) (lf 1908903)) (node (lf 65424633258023) (lf 1117024664621465800) (lf 12214550582) (lf 65424633258023)))) (node (node (node (lf 1597579) (lf 12953526455) (lf 139104396091597) (lf 136351925076026)) (node (lf 12013723795) (lf 614467) (lf 66528440393785) (lf 16241279072)) (node (lf 1237135) (lf 114912656949392) (lf 3293443) (lf 1237135)) (node (lf 61026184060971) (lf 53332287299617) (lf 95667980976156) (lf 61026184060971))) (node (node (lf 84122371432583) (lf 103916399648923) (lf 62129856716849) (lf 704579)) (node (lf 12282175639) (lf 116561924391106) (lf 8389615731) (lf 138554706460786)) (node (lf 12953329817) (lf 14564368533) (lf 3318163) (lf 12953329817)) (node (lf 35737416622097) (lf 893029) (lf 11677319203) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 68723839311901) (lf 4501537042520552914994) (lf 16912449603)) (node (lf 50029725442059) (lf 14564270217) (lf 4722929499900524331068) (lf 50029725442059)) (node (lf 15503581351) (lf 66526426882121) (lf 105562780467216) (lf 15503581351)) (node (lf 63225878470707) (lf 66528037642343) (lf 126455514972206) (lf 63225878470707))) (node (node (lf 783705509597364358) (lf 4228309039) (lf 139104933028053) (lf 16107044950)) (node (lf 121508719763613) (lf 15906480269) (lf 974959) (lf 121508719763613)) (node (lf 1515657) (lf 549489187821797402) (lf 100065759117336) (lf 1515657)) (node (lf 4353710854812276670486) (lf 4501501009324950700074) (lf 128655075131446) (lf 4353710854812276670486)))) (node (node (node (lf 2617368583) (lf 16711622839) (lf 7584211051) (lf 12885540928)) (node (lf 7748434236364146507923) (lf 1663171) (lf 4722911483303528431672) (lf 131956831289446)) (node (lf 53328528777241) (lf 63228026216531) (lf 3195173) (lf 53328528777241)) (node (lf 4058562945784431820814) (lf 576514084792041504) (lf 10469531676) (lf 4058562945784431820814))) (node (node (lf 13490069641) (lf 103366643826842) (lf 4722875450107657584688) (lf 786499)) (node (lf 819738705199775878) (lf 98531217821732469624815622) (lf 8255332459) (lf 819738705199775878)) (node (lf 106113677893777) (lf 9003002018649834406036) (lf 3309929) (lf 106113677893777)) (node (lf 12953460911) (lf 4353927054535982366758) (lf 737315) (lf 12953460911))) (node (node (lf 112159850864778) (lf 139101174472891) (lf 134706483585203) (lf 786510)) (node (lf 10537361555) (lf 112163810721930) (lf 139104127525053) (lf 10537361555)) (node (lf 100617059360903) (lf 136903761928345) (lf 9664380944) (lf 100617059360903)) (node (lf 133602945163411) (lf 132506789404873) (lf 136351119769646) (lf 133602945163411))) (node (node (lf 6493974569610265067656) (lf 4722659250934311747632) (lf 138555110105300) (lf 786522)) (node (lf 6936696433977169445004) (lf 495439944778039310) (lf 8658067577) (lf 6936696433977169445004)) (node (lf 1400875) (lf 68725718605853) (lf 13087473688) (lf 1400875)) (node (lf 828762948696850582) (lf 130307900334251) (lf 138550679928886) (lf 828762948696850582)))) (node (node (node (lf 10134610055) (lf 136902151184537) (lf 7449960551) (lf 126456722931776)) (node (lf 116558434312338) (lf 630851) (lf 136905641107641) (lf 131957099724906)) (node (lf 35736342700049) (lf 116562394103954) (lf 3211577) (lf 35736342700049)) (node (lf 97318524477583) (lf 106994141352965631956762658) (lf 10469720092) (lf 97318524477583))) (node (node (lf 10403029131) (lf 35738222026805) (lf 132506990739664) (lf 15436636262)) (node (lf 119307280507029) (lf 1646665) (lf 8255266875) (lf 119307280507029)) (node (lf 417827) (lf 531473140380385302) (lf 3252619) (lf 417827)) (node (lf 132504104607919) (lf 128108608413863) (lf 105564793733166) (lf 132504104607919))) (node (node (lf 43433863536647) (lf 138551351550138) (lf 134156727763122) (lf 16241279054)) (node (lf 102814874558603) (lf 14832738507) (lf 139104060407996) (lf 102814874558603)) (node (lf 1035927981531652230) (lf 136354006106264) (lf 128652524994576) (lf 1035927981531652230)) (node (lf 133053122240658) (lf 136905372803273) (lf 12214362166) (lf 133053122240658))) (node (node (lf 7674638256168252833928) (lf 106115557171361) (lf 8121147447) (lf 16107044954)) (node (lf 8117414155484147122316) (lf 53331750412361) (lf 8658034801) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 139103053717661) (lf 10201333784) (lf 129204361715851)) (node (lf 100617260679318) (lf 129207784521898) (lf 12482887738) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ace2ad81b30b95 0x1ad60d981b50b7d 0x1ad42a481b10a9d 0xc0420d82f28d6b) (w 0x106420d86588d6f 0x1aee16482ae8d73 0x173a35ec47b0765 0x174a35fc697083a)) (q (w 0x1afe35f8419084e 0xee2360c1af04f9 0xf3c34846c3828e 0x1af434846c58d12) (w 0xe8c1e146c78d12 0x172c0be86048d93 0x124a365c26904ca 0x16ea366c3cf08f6))) (q (q (w 0x13d2367c26904ce 0x58c0fd46d18982 0x13d236ac1ff0da7 0x8140f446d78832) (w 0xa6c1fc46d984ce 0xb7435d46db852e 0x1b7e09283988dbb 0x1a2436284190d8d)) (q (w 0x1b860be81a88d8f 0x7ea371c1470325 0x55c0fe46e583aa 0x6c413e46e78162) (w 0x19fc1ba85a68dd3 0x1bb605181fa8dd7 0xc1c377c1210731 0x1bce13685be8de3)))) (q (q (q (w 0x1bd625e84bf0c05 0x1bde13282670bb5 0x1be623d847d0cd5 0x1bee20b841f0d2d) (w 0x1be434d84870ce5 0x175c23e85c68dfb 0x11f424585f48dff 0x19cc23f85e48e03)) (q (w 0x11fc2f647038e02 0x122434d470588f6 0x17c2382c7050bea 0x652383c69702a6) (w 0x9942de470982f2 0xd2c1cc470b84d2 0xdd4093859c8e1b 0xd2c1a986650af6))) (q (q (w 0x1c3e0898399072e 0x9da388c1d90025 0x6c40c94713848a 0x1c5e1e784988e2b) (w 0xf1238cc409087d 0x11a422f471b82b2 0x1c7e20483f88e3b 0x1c8631482550c21)) (q (w 0x1c8412d82590bf1 0x1c8e31880128e43 0x1784392c06b0025 0x1c942ec47278b76) (w 0x99413d47258ca2 0x1cae0e2828a8e53 0x1cb630184b30c21 0x1cbe30282590d25))))) (q (q (q (q (w 0x1cc62fc85090c09 0x186a399c4fd0d25 0x4a39ac6770a12 0x194400947378c6a) (w 0x1cee30a80128e73 0x4a39ec6390025 0x984143473f8bfa 0x1d0e0ac81a28e83)) (q (w 0x1ac23a2c1cd044d 0x17723a3c67508fa 0x4a3a4c6190916 0x814339474b8bc2) (w 0x17da3a6c6190bca 0x5640ff474f8916 0x17941a585f48ea3 0x5b425247538bd2))) (q (q (w 0x187410286908eab 0x150c28b47578bd2 0x1a4228bc1430a3e 0x7ea28fc66708fa) (w 0x6dc2dd47598432 0x1d760db85c68eb7 0x183a3afc4af0999 0x185a3b0c60108fa)) (q (w 0x1d9631187638836 0x144e0a185130a31 0x12aa28cc469094d 0x95c11b476782ce) (w 0x8dc02482348ed3 0x1db612b82868ed7 0x1cda3b7c06b0b89 0x68a3b8c0e301c2)))) (q (q (q (w 0x9bc2df477382fa 0x185c13385e28eeb 0x1de60be83fc8eef 0x1dee30e82670bd1) (w 0x1df631384790c49 0x1dfe2ee847f0c4d 0x1e062f4847f0d21 0x1e0e30c84830c49)) (q (w 0x11723c2c1bf0509 0xe8c1fd478788d2 0x1e2e1d184628f13 0x1e3634e83d50d55) (w 0x19aa3c7c4690945 0x1a423c8c66f07aa 0x1a423c9c4fb09ee 0x110a3cac4ff0a0a))) (q (q (w 0x14043134797881e 0x140c34847998c3a 0xf223ccc7990a12 0x17d23cdc14f07b2) (w 0x174a3cec5e90a02 0x2823cfc5cf07aa 0x19f2079c33301e6 0x1bd637a86090982)) (q (w 0x6a23d0c1590791 0x90c2d647a382b2 0x12bc27a47a5848a 0x16fc21486168f4f) (w 0xa5414d83ca8f53 0x83628b820c8f57 0x28228bc5c30025 0x3b6044833301da)))))) (q (q (q (q (q (w 0x1eb632984250cd5 0x1a2a3d7c62d0025 0x140434d47b1873a 0x106434f47b38d12) (w 0x6dc0d347b5883e 0x19c23dcc14b0f6f 0x1aa23ddc4870902 0x1e563ca868d0a02)) (q (w 0x2ac3dec1d303f5 0xb2416684448f7f 0x1a7c21185d28f83 0x107420b85d08f87) (w 0xd2c2eb47c38f86 0xddc33b47c58b8e 0x7b23e3c5a10d26 0x119c24b47c9814e))) (q (q (w 0x1f3612782788f97 0x1da3e7c1cf044d 0xfba3e8c041008a 0xb9c20947d38806) (w 0x1f5e22284410fab 0xf3c21847d982e2 0x1f7608e82788fb7 0x19ea3efc00901c9)) (q (w 0x125a3f0c5e7028e 0x73411a47e386a6 0x1f9e0d984348fcb 0x142a3f4c1790331) (w 0xf3424a47eb8a82 0x1fbe19780a08fdb 0x123f8c16b0181 0x4a285c50d0a16)))) (q (q (q (w 0x1fce05a850d8166 0x1fd6142823d099d 0x132a3fbc403099d 0x81c0f647f988ca) (w 0x1ff63a682788ff7 0x7aa3ffc1ab04f5 0x8f413c4801839a 0x20160a281ec9007)) (q (w 0x162a403c1ab04f9 0xfca404c203040a 0x984142480b873a 0x183c0bc85d6901b) (w 0x16ec10285be901f 0x204e10384969023 0x66240ac37d0999 0x12c1ff4817828e))) (q (q (w 0x4bc2bf48198092 0x1a440f18757040e 0x11402383fe9037 0x2076102827c808f) (w 0x7a240fc40907f5 0x102426c4821839e 0x209602d81949047 0x209e30a82050c99)) (q (w 0x65a414c4010869 0x119426e482b828e 0x5840d2482d86e2 0x81c097857a905f) (w 0x15fa418c1e30e9a 0xf5c21f47fb8ff6 0x20d611e827a9067 0x7aa41bc33109bd))))) (q (q (q (q (w 0x29c2bf4839814e 0x20f623386629077 0x137241fc3cd0931 0x11bc26e484184ae) (w 0x211622286229087 0x211e2e981af0ac1 0x211a424c18d0362 0x119424a48478d6a)) (q (w 0x21360bc81929097 0x10d2427c0a303dd 0xf3c24a48518806 0x10fc0b68442892b) (w 0x215616182ae90a7 0x128a42bc327055d 0x51c1da485988ea 0x73c227485b879a))) (q (q (w 0x217e1e7843290bb 0x21862518171094d 0x6a2431c16d0955 0x100c218486582fe) (w 0x21a62bb801290cf 0x1ea435c465092d 0x148a436c0610386 0x148e15080050fd6)) (q (w 0x1fae1448169050d 0x10da437c1d503fd 0x6cc0cb4871879e 0x75411d41b38aae) (w 0x21d623284cc90e7 0x167243bc32d09b1 0x133a43cc66501a2 0x1354131487b86ee)))) (q (q (q (w 0xde01b82ae89ab 0x21f627d85090c51 0xe2243fc2c30579 0xe621c3c387055a) (w 0xcc422d4389860e 0x220e12187289103 0x221627684e104f1 0x1384443c34d0729)) (q (w 0x222e26e85d89113 0x19fa446c4c10cfd 0x754231488f897a 0x224e23c84f49123) (w 0xdaa44ac4fb09e9 0xb041e44897862e 0x13f43e648998596 0x226e28182788f9b))) (q (q (w 0x1b3c44ec50709e9 0x22862328492913f 0x228e2f383170bc9 0xbd2452c1c50881) (w 0xfb2453c41b0602 0x22a625884170806 0xa1a455c3d50889 0xc4c29148ad826a)) (q (w 0xb4c1f943138632 0x148e1a984988633 0x20bc0d448af879e 0x22c621484f4905f) (w 0x1052459c47b09e9 0x58411c844509a6 0x116c231815303b6 0xb14160831f078a))))))) (q (q (q (q (q (q (w 0xe8c1fd82bd0556 0x22de1808430916b 0x22e61e181670795 0x12cc26448bb8746) (w 0x22d445d48bd86e6 0x170c1ff82d50096 0x76a45ac00d0746 0xe8c45a84630302)) (q (w 0x29c19f48bf801a 0x11fc461c56d1183 0x442462c5c70b76 0x232603088c7825a) (w 0xe6418180330a91 0xcfa465c48d0f8a 0x11fc46488cd8146 0x16fa467c5c70b76))) (q (q (w 0x1524092816b0516 0x23144658113119e 0x172c2e387c50566 0x12342e288bf0b9e) (w 0x200422f48c582de 0x232e1a888c09003 0x173c2b685c70566 0x233e2dd847f117e)) (q (w 0x1dc03c843b0619 0x234e18182f491a3 0x163c10d809b0181 0x44c092811b0b7e) (w 0x23242a483030732 0xacc3e288cd0b96 0x231446785c70b96 0x12342e288bf0b9e)))) (q (q (q (w 0x1762462c5bb08fe 0x122419f48cf8812 0x29c2b648d58b76 0x171c15988d506aa) (w 0x16ec23588610686 0x174a46bc5cf11ab 0x13fc27b88cf919e 0x235c2eb88c511b3)) (q (w 0x233a462c8bf0b8a 0x234246dc50509f6 0xd5446148dd8066 0x122423588610686) (w 0xe52461c5bb0b9e 0x17242c788df86ea 0x23742a448e181b2 0x15b406c858f0236))) (q (q (w 0x10c01f80a711bb 0x3642c748e38226 0x238c19f48e5822e 0x238e2e387c511c2) (w 0x1af425983cf119d 0x12cc2ec48e789ea 0x230c47185ca91d3 0x122415685c70566)) (q (w 0x173c2e288c50b76 0x23542eb48c3917e 0x173c2e288c311b2 0x60443948bf917e) (w 0x23161ec83c49187 0x11b420a88d582a6 0x238e15683a308b6 0xa2a475c3730729))))) (q (q (q (q (w 0xf341d948ed8386 0x1c2c2df8213094a 0xacc212848709ea 0x1724477c5bd0982) (w 0x11ac22d839b11e3 0x171446185c70b9e 0x442479c8bf11c6 0xe6247ac0610262)) (q (w 0x23d42a488f78606 0x1c2c2df833f0146 0x16f424384c109ea 0x171c2e282b3084a) (w 0x172c3e285c911f3 0x23f60b081fc91f7 0x4842b682110516 0x23d608988f50a92))) (q (q (w 0x21b40b780750515 0x15242c7804f11a2 0x43c2b68121022e 0x1c2c2df88f5015e) (w 0x16f424384c109ea 0x173c2e385c5084a 0xab42e4886d8226 0x230c47988fb0b96)) (q (w 0x234645f88e30b9e 0x23c2479c25b050d 0x173c235845f03aa 0x1f1447048e391c6) (w 0x239446e48e18b96 0x172c0898043007e 0xe6c2e288e311c2 0x171c468804907fe)))) (q (q (q (w 0x172a01fc8bf055a 0xfe01f88bf91b6 0x8e4468c23d0995 0x21b447c48db83b6) (w 0x23642e782ad0f8a 0x236c46185cb0bae 0x175c2ec88d90966 0x118c232846b08da)) (q (w 0xfd42e488b508b6 0x3401f804d0096 0xacc19f403f8802 0x15b405385c50097) (w 0x122c2e7834306aa 0x116c2e383a310c2 0xfdc11d43f588d6 0x1722436c71108c6))) (q (q (w 0x9ac2e284250da2 0x11fc2e1886d0b7a 0x1322436c5cf0bae 0xdf41ca48db86e6) (w 0x172c45e85c891bb 0x117c232846d0bb2 0x10044368093117b 0xfd42e1803f0026)) (q (w 0xffc388818287eb 0x75c45e486d88c6 0xe8c45f83f50b76 0xfc009840110da) (w 0x109427a43f58b86 0xfd245ec5cf10db 0xab42e1803f05ae 0x176412c858e807f)))))) (q (q (q (q (q (w 0x222c1fac37306ea 0x23bc2e3488b86e6 0x117c0ea85c90b8a 0x171446b845b0736) (w 0x176246bc5cf08d6 0x2386232846d11b6 0x544471c21503f9 0x11b447488e091cb)) (q (w 0x222e1b8888a91d3 0x21ba477c2551159 0x109445948f182a2 0x23d610781fc9167) (w 0x23e623d83b9028a 0xe641b98301119d 0xe6c47c48cf872a 0x1c2c2df88e108b6))) (q (q (w 0x23c42de84c11166 0x10042e185c90fe6 0x171c1598425000e 0x13d2459c5bb0b8a) (w 0x11ec47348e1896a 0xa2a478c2b3084a 0x724032807d02de 0xc0418185d30a92)) (q (w 0x233c1c8811305f6 0x222c47882670b7e 0x239a445c40111d2 0xe6c44585bd04d6) (w 0x10042e488e908b6 0x171c159842508f6 0x96c456488b8b8a 0x1f1444588b2915b)))) (q (q (q (w 0xfc46b85cb0bae 0x170c16b488b8b9e 0x10540aa88c49167 0x233e01483c4918b) (w 0xe8c22d846d1189 0x22fc44548c5855a 0x174a01fc03f118a 0xf3c35e46cd8d9a)) (q (w 0x222e2e986bf0d7b 0x12cc232840111b5 0x222c2e748bf8bb2 0x231609182789117) (w 0xbec1cb48d7848a 0x23a621c84a291cf 0x13d2478c3730721 0x60438848f98966))) (q (q (w 0x76c006818291f7 0x24061cd888a91ff 0xbca366c6cd0b9d 0x81c0f549038566) (w 0x91c0688226920b 0x24260918394920f 0x129a485c2fb0721 0x4741ca490d8432)) (q (w 0x24461a88812921f 0x172a489c1c50509 0x13ec2e549158a0a 0x132248cc5d9122f) (w 0x13e422d891b88ca 0x9c0fe491d8bb2 0x246c22f491f8052 0x248618084349237))))) (q (q (q (q (w 0x2184491c3430721 0x24943ed85d6924b 0x247422a85c50602 0x1afc2e785d309f2) (w 0x1f6e2ec83730966 0x1f6a48ec3cd0861 0xabc206840b0802 0xdcc48d85c3007e)) (q (w 0x102c2e984f90802 0xabc20685d90966 0x1f6e2e585c3007e 0x246e110891d0955) (w 0x23fa3edc7db0b91 0xf14014815311f6 0xffc23b83dd0786 0x1f6c1d1845b08c6))) (q (q (w 0xfc15782e1081a 0x141445b403f8b86 0x22de159833a8fb7 0x246c2b648ff8b8a) (w 0xb441b4491b869a 0x173c24385c6923b 0xd0c48d87c4924b 0x171418082b30676)) (q (w 0x173c01f83110802 0x174c28289250d7e 0x7f248dc5cb0b8e 0xd34484492782d2) (w 0x24ae2b685bf1253 0xca4496c32510c1 0x170c48d840b055e 0x1f1447f491b807e)))) (q (q (q (w 0x171c24383111236 0x7e247fc5cf007e 0x23fc2e5491b841e 0x24be21285c491ff) (w 0x1714498c3010721 0x105249ac3731267 0x12aa49bc31f055a 0xf741e2893982c6)) (q (w 0x24f60a983c49277 0x24b4157493f87ba 0xa82496c40d08d2 0x24b445f45278a4e) (w 0x24da45fc5c3007e 0xe8c45f845d012a 0x170c01f892d11fe 0xaf245fc5c90b96))) (q (q (w 0xa61e183c50052 0x171c37f87c50675 0x22e4158803f0622 0x172c47f83a3117e) (w 0x24de1ea84a2917f 0x22fc1d183d90051 0x246245fc8ff0b86 0x22fc46c85d7125a)) (q (w 0xda201fc03f0b86 0xdc41c848bf86e6 0x23fe23484d891b3 0x152248cc1170729) (w 0x5b4145492d824a 0x87c09789418956 0x25163b381fc9287 0x227a4a3c219015e)))))))) (q (q (q (q (q (q (q (w 0x250c2df8947090e 0x24c41a1834d0ada 0x174c2e785cb06e6 0x171425985c70d7e) (w 0x17242e98915113f 0xd0c49985ca9287 0x11a447f886106e2 0xfc48a89430bb2)) (q (w 0x14a415049158ba6 0x251e1b985c89287 0x116a4a4c47708b5 0x11ec27f839b1142) (w 0x22862e985cf079e 0x222a4a5c11504f1 0x1f142e282b31142 0x172c2e385d70b9e))) (q (q (w 0xc24221488b922a 0xf4e1e983b29143 0xb9448ac3e1087d 0x242c48a494d91fe) (w 0x172c1b984fb129f 0x170c157894d0bb2 0x864372494d807e 0x1b96367870b015e)) (q (w 0x14cc29b83a107a5 0xd1415085290a5e 0x121c159894d0692 0x172c2e284250b8e) (w 0x11242e685af0b82 0x10ac16c85cf07d2 0x170c157888b091a 0xd2627e84f4868b)))) (q (q (q (w 0xbd21e9c373072d 0x14041c8436586ca 0x80437688108a53 0x1c2c092889b067e) (w 0x96c22a823d0b7e 0x163c26c84df04b2 0x14a41b983750bb2 0x15242e387c50566)) (q (w 0xc242e283f90b96 0x11ec17d82dd05ca 0xfc1a285d710a6 0x222c2e182af0b9e) (w 0x14de1a18394868b 0x16fa1a2c3450b91 0x129c2b6821f0dca 0x13d44a78343069a))) (q (q (w 0xd14235803f113e 0x12cc2e785c7090e 0x172c2e7892f06e6 0x1304068836c8b5f) (w 0x23fc19588608dcb 0xfc2d786ed8bb2 0x1bb22d7c34508d6 0x1722376c46b122e)) (q (w 0xd1401f86ed0b5e 0x1b3448588528b5f 0x1bb60bb82248d9b 0xfec1fc804d05ad) (w 0x222e28085ca9023 0x173c159890108b5 0xdcc26c85d8913f 0x242e294890186e2))))) (q (q (q (q (w 0x227c42982fb0b92 0x175c2e285cb0f8a 0x227e01f85af0b8e 0x1f142e483730d99) (w 0x119423685d90b96 0x16bc2eb888b113e 0xe5a1a2c03f068a 0x95411b45af86e2)) (q (w 0xbec48546cd81b6 0x8b40c1488b90a6 0xab402688b2913f 0xfc1d183f90f12) (w 0xf7401448b3868a 0x13444f84df1292 0xabc16f878908c6 0xe8c1fc85c31166))) (q (q (w 0x10fa1a2c345007e 0x80c13e48b387aa 0x7ec01281f89217 0xe9e14d83a6922f) (w 0xc7a497c08b0141 0xa5415d431f8532 0xaf614a82bc8577 0xc7216bc29705ad)) (q (w 0xa64190431d8532 0x1b7614b86dc8643 0x21fa423c271108d 0xeb41e8487f852a) (w 0xade14682b687a3 0x101a09fc13f03a1 0xebc20241d1875e 0xc6e148831a875f)))) (q (q (q (w 0xe7a09ec13d0291 0x5041d041498282 0xe7e03588648283 0x1bc21d0c0b111c9) (w 0x99438944058a0a 0x1bc64188672880f 0x22521c4c5050711 0x9ac0f747138966)) (q (w 0x219625983689063 0xc4a472c5090729 0x141421843138522 0x253e20c8430929b) (w 0x2302457c501115d 0x122c27a4951869a 0x235e13288d692a7 0x12294c34b0a51))) (q (q (w 0x1444002450f8a1e 0x50e28a8142800b 0x146a150c5250541 0x150c15045118a82) (w 0x145629f85268543 0x14aa28dc53d0a61 0x14bc28745258a5e 0x149e29789428a1f)) (q (w 0x522002c5210009 0xa4c0a041498526 0x5261d581488283 0xe920a0c3ab0281) (w 0xa6c00943ab8536 0x14ae31f80128a43 0x4a297c6490025 0x166400945318c8e)))))) (q (q (q (q (q (w 0x14fe32680128a7b 0x4a2a0c6430025 0x13f420345438aa6 0x1b6623f86d8880f) (w 0x23aa387c5010e1d 0x11ec45748eb89f6 0x250e2458950915f 0xd1e1a783470a4d)) (q (w 0x240a1a7c095063d 0x13d2293c41f05a6 0x12f427a4903883e 0x255e169836892ab) (w 0x8ea4acc0490309 0x914394495b830a 0x257e169836e92bb 0x22024b0c0a70679))) (q (q (w 0xca42314881864e 0x10844aa496388ba 0x259e21084f492cb 0x13d24b4c6ff09e9) (w 0x104c21f496b88fa 0x25be105827892db 0x21ea4b8c0db046d 0x259c2e8487b848e)) (q (w 0x25d6235893692e7 0x25de05a80b30a41 0x7f24bcc091063d 0x93c13d497b82ba) (w 0x25fe403844292fb 0x7ea4c0c31108bd 0x11124c1c1d70166 0x137a4c2c3d50ffe)))) (q (q (q (w 0x12c427a498784ae 0x219616988649313 0x262e26784010885 0xda422583eb0991) (w 0x2636068836a87d7 0x10c24c7c4b909e9 0x2cc28b49918836 0x96426e4993816a)) (q (w 0x265e20d84f4932b 0x173a4ccc4790b8a 0x84009499b9172 0x267e23c87ca933b) (w 0x112a4d0c4b91125 0x102440849a388ca 0x269e18b88b6934b 0x266a4d4c4b709e9))) (q (q (w 0x174a4cdc2b10566 0x12ec27a49999332 0x108416982f29357 0x26be23385d8935b) (w 0x253a4d8c8930bad 0x265c2e9494f879e 0x112e18b844a9367 0x13624dac48309e9)) (q (w 0x26e623789b78822 0x265a4ddc3d50051 0xda24dec4790972 0x11cc26c49bf8972) (w 0x171420d89689383 0xb7c1fc49698ba6 0xc2449687289387 0x24b6220843f0356))))) (q (q (q (q (w 0xfea4e2c9730b89 0x137c22983f50306 0x222a4e3c3711202 0xd1401f85d708a6) (w 0xb544e3891c9117 0xc44445881107f2 0x170c4e2803f068a 0x176437f85d50b92)) (q (w 0x16fc1ec892c85ab 0x8f41fa825b0b7a 0x163c1b8840f09be 0x474472488b86ea) (w 0x214c1728822938b 0x24741fc49c788a6 0xb5616a8968923b 0xfd61b883f509bd))) (q (q (w 0x214a4b4c9310ba5 0x20444e4c3f905ba 0x208a4e5c03f0b86 0x272c22989c710ae) (w 0xfc1a283f512d2 0x130425e85bd0ba2 0x17242e285c305aa 0x266216ac5d50bb2)) (q (w 0x10244b944538972 0x10fc0e3830e90af 0x173c4b4c3d90882 0x270415684f5084a) (w 0x12e442b844906e2 0x215e2e285d708f2 0x13d41b482f10721 0xc5c22988571333)))) (q (q (q (w 0x11e42e285cb0b8e 0xada229c4b90bae 0x106c17a86b70032 0x26f42eb40198602) (w 0x215e25c89b0856f 0x17624b4c2ad12d1 0xc5c4cc445388a6 0x172c22982d49363)) (q (w 0xe0415742d58b92 0x26f626f845386fe 0xd141d183111239 0x172c3e282d4923b) (w 0x238e0a988e285ab 0x21da4e3c2ad06b1 0x272e1ac88778656 0x13243af818b075d))) (q (q (w 0xebe0e482888317 0xbec21f83d705a9 0x174c2ec84090722 0x174421285cf056e) (w 0xb563e288570842 0x14e428a831506d1 0xbc417f82fd0316 0xb541c884670842)) (q (w 0xadc2eb85c10b9a 0x25a20c5c7c510ae 0x174420489c10556 0x215c21284210b9e) (w 0x62c1b883730bb2 0x62e22482b70ba6 0xade22182cb0881 0x252216ac7c51261))))))) (q (q (q (q (q (q (w 0xfc15588bd0746 0x174c0c585d50812 0x1f144cc831105aa 0xe8c2e742d592e6) (w 0xd14154881110da 0x266418885d50b86 0x1f140c582d512e6 0xe8c1fc42d58dfe)) (q (w 0x14560d58728862b 0x10842e883a31349 0x170c2e7888b09ea 0x62c4cb85d30baa) (w 0x21b416a83730bb2 0xb5608983988317 0x120c5c6ff0315 0xbdc179803b002a))) (q (q (w 0xcfc041831b0a5a 0xf4424940058676 0x172200ac2a10a6a 0xb141e2403b8316) (w 0xc041cc40838796 0xa8612b82388317 0x1c62162c20104f1 0xbec18085d307c6)) (q (w 0xf46274833a8637 0x124e2e483f50a51 0x55428b88fb1169 0xe8c231808303b2) (w 0x173a296c3450b86 0x10242e9852d129e 0xd1418d84930802 0x173c1d1899a8637)))) (q (q (q (w 0xc6c18883d10566 0x16f43e285c70bae 0x176425c85d50982 0x172425e85d10966) (w 0xb7c408403b8076 0x8ea18dc3a3062a 0xb3438c449383be 0xb4435b452d8592)) (q (w 0x14e606f82388a6b 0x3343a245cd8302 0x1d1615988c08dff 0x173a408c959046d) (w 0x10541fc48578d92 0xaa41eb896c9117 0x253e0ea81f8916b 0x32406580870141))) (q (q (w 0x25a616982f492b3 0xe5a01dc03b0b95 0x334113496d86fa 0x26960e4828a9337) (w 0xe5a4c2c8e71309 0x120443649cd8602 0x84c14249cf8b9e 0x5740f081fe93a3)) (q (w 0xb0c01449d3816a 0xd5415749d58786 0x87c14549d786ae 0xcac17286ba93b3) (w 0xaac1ef88588d77 0x11040b484aa93b7 0x277e20483d513bb 0x77a4f0c21f0955))))) (q (q (q (q (w 0x278e11a82390126 0xf544f2c2210955 0x109420d85cf0ba6 0xd342b6803b09ea) (w 0x120c2ec83731362 0x172c2ea85c90972 0x27a60e981fe93cf 0x26ca4f3c9e70b8d)) (q (w 0x12e401d848313be 0x277e4f385d50b92 0xf744f3c2170955 0x277e4ef85c693d7) (w 0x277620483e113b9 0x273a4f6c0330191 0x17542e484b913be 0x109420d879e93bf))) (q (q (w 0x27be05385ba8f3f 0x17442ea84b912cd 0x171a4efc9df0b92 0x17544ef89f18906) (w 0x12e44d885c693bf 0xdcc4ef83430baa 0xef40fe49f38b92 0x27de1a188e493eb)) (q (w 0x27ce2ea89f113e5 0x27d24f8c9f10ba9 0x1e7c27a49f58942 0x17542e484b90f3f) (w 0x9c43f49f98076 0x27f6066811093f7 0xabc2de892d0b7d 0x21dc1fa823d04b6)))) (q (q (q (w 0x170c296840909be 0x26cc1ba858f06e2 0x172425c85c71362 0x17644ef83430baa) (w 0x27521fac9f913e6 0x27c44fc83f50752 0xfd62e589df0b86 0x273a496c481134d)) (q (w 0x17542e484b907ea 0x247601f891c87eb 0x13a41b989a7924a 0x27524d8c5c9059a) (w 0x24944d9c5c30746 0x26c61fa89b1139f 0xdcc27483db1239 0xfd401d89250bb2))) (q (q (w 0x277e1d1893a923b 0x85c2dd84890b9e 0xfd401d891d0956 0x172c2e485d91362) (w 0xfc48089a6923b 0x11a44e784e9059a 0xfc18d88fe9203 0x249401fc5c307b6)) (q (w 0x11a42e589010946 0xec1fa891d0b92 0xc04201894c9203 0x174c1ea8924923b) (w 0x13bc01d83cd123a 0xdcc498491d8ba2 0x25361228984924b 0x8642df89090ad9)))))) (q (q (q (q (q (w 0xdcc01d84a50426 0xd6c16488b4934f 0x127c22a81fb015e 0x122c2dd89a708d6) (w 0xd0c49285d313aa 0x173c01d83f5123a 0x24042ec85c7090e 0x173a45ac5c30b96)) (q (w 0x129248ec48707ba 0x16ec48e8925842e 0x22d423485c70916 0x264245ac03b07ea) (w 0xf542e983010806 0x247624385cf079a 0x12ac10c82131255 0x16ec48e83730076))) (q (q (w 0xec2ec85c70916 0x11a4430491d8ba2 0xfd445a891d1257 0x22d648085cb0076) (w 0x8da480c0b112f5 0x22d42e4491d83aa 0x12cc3cf803a916b 0x26cc45e479f916a)) (q (w 0x25cc45ec8b507ea 0x172445a84b30f3e 0xc4445b479f8bb2 0xb3401f83450b9e) (w 0x13d201fc5c70686 0x7544f748b7916a 0xd1422f83570ada 0xf442de833f0622)))) (q (q (q (w 0xacc45e83430982 0x22d401f89b30b9e 0xfd43cf803b08d2 0x255201fc5c90b8e) (w 0xfc2e88421116a 0x12cc45b403f8b92 0x173c4ef85d087a3 0xfd41e884250842)) (q (w 0xf462ec803f0076 0x1e7e15882b310ad 0xfc49583d10b91 0x117201dc03b07ea) (w 0x13d201fc45b069e 0x102c157434f8912 0xfd618b833a87a3 0xaba42bc1210ad9))) (q (q (w 0xd344b048b588de 0x22f64dc82ae916f 0xc1c4b9c11b072d 0x240e25b890292f7) (w 0x2646204852d1395 0xe124d3c4670ebd 0xc9c47f49b18556 0x14b443b82ae9367)) (q (w 0x5a4222452d8812 0x271e15489c69373 0x8ea4e5c3d91149 0xac419f49cf83b2) (w 0x27be0e6845093bf 0x279205ec02d0179 0xf7449249f187ba 0x27e6156841093e7))))) (q (q (q (q (w 0x17124ffc3170679 0x1bf427a403b8076 0x280e38882369403 0x23e2409c4671025) (w 0xd442eb4a0588f2 0xf840e28444940f 0x14042eb85090b7e 0x1292504c5050ba6)) (q (w 0x103c157821d065a 0x170c16483e1114a 0x14042eb85090b7e 0x13ec2ec85050ba6) (w 0x134c1424a0b9412 0x229421d821d095a 0x16fc5048a0b07c2 0x174c28085d70a12))) (q (q (w 0x172c27d85d90a0a 0x136435d84a28877 0x282e1ba836c9413 0x128a506c31706d1) (w 0xdd41c944a389a2 0x284605181ea941f 0x10fa509c21d0955 0x285620784d90936)) (q (w 0x11d201dc43b0075 0x285e252843b865a 0x78250cc4e705a9 0x286e0fc81fd0166) (w 0xa1a3cfc79f067d 0x24d42e44a1d8256 0x24d62e9803b09ce 0x287e1a185cb0bb2)))) (q (q (q (w 0x215e05788570711 0x1f2a510c39b0769 0x24ca511c4f109ce 0xe5a499c03b09ce) (w 0x289e2a48a25860e 0x251c49989410f89 0x139c1ca49338ba6 0x28ae1a685c69453)) (q (w 0xec2738131144d 0x287c49985d30226 0x17644a385d90b96 0x8743e249338b96) (w 0x172c2ec8933126a 0x9404880129267 0x69c0ad83a4926b 0x9642c843a582fa))) (q (q (w 0x251e1b983750bee 0x178a50fc4bd0bdd 0x2392513c5ef0842 0xdd44724a2d86e6) (w 0x28c60bd8238945f 0x652519c0d70e95 0xd341cc4a3582ee 0x28e61be88e4946f)) (q (w 0xe5a51dc20b0be9 0x5f411d4a3d86ea 0x29061cc85e8947f 0xe62521c35311d5) (w 0xdcc2f34a45822e 0x292620b8850948f 0x8ea519c0d91465 0xd342f24a4b8302))))))))) (q (q (q (q (q (q (q (q (w 0x293e0da827a949b 0x1fda528c4b50bb5 0x6c413d47f78962 0x29561ba89c494a7) (w 0x26aa3cbc3090f2d 0xc0c2a54a578902 0x1f040e0839114b3 0x10a42dd84e50686)) (q (w 0x296e20d85f10bd2 0x17742a5812311ed 0x17a43e081bf0382 0xd0c2f089d70ade) (w 0x106c2f882a909ca 0x5252ec4290b76 0x13bc272837b06f2 0x177c2f4841b084a))) (q (q (w 0x296c15f83430bd6 0x17dc52e85f508ce 0xb2420d85f10e32 0x10842f786c90be6) (w 0xb3416184250bda 0x26642f140158bc6 0x13cc27283731146 0xd0c2f484ef09d6)) (q (w 0x208a1bcc5e70be6 0xf5424d83a71386 0x1c64204852d1322 0x289c2f083790bee) (w 0xdee21285e286f3 0x2666196832508b5 0x16ea1bdc37b0bd9 0x1e242f1819b0852)))) (q (q (q (w 0x2664157840b0886 0xde41bd83a30796 0xde651380150bc2 0xde42f8841b0bc5) (w 0x19e03381a686f3 0xbec1bdc4e511e1 0x66c22048f18bce 0xf541ac49c38792)) (q (w 0xb9c16e83fd1386 0x17b41bc8015055a 0x16ec20d85f1084a 0x23c42fb49c38852) (w 0x1aec1a188230bd2 0xcb420d85f106f2 0x178400a89c3055e 0x23c60e081a486f3))) (q (q (w 0x25724e1c17d0471 0x178a52dc125035e 0xe8c4cc437986f2 0xef421e81a694bb) (w 0xde61bc8a26877b 0x6a221ec325063d 0x61c0d14a27830e 0x29860e081a694bf)) (q (w 0x17742a583030dbd 0x111436fc1bf0382 0x106c2f884e50686 0x298e2f184290b76) (w 0xa2532c14f0789 0x70403481a70782 0x542f08a63061e 0x17c421285ed06f2))))) (q (q (q (q (w 0x178c21485bb0836 0x298e011887e802b 0x5436f83bf034e 0x17b41bc84e50686) (w 0x16ec20d85f1084a 0x110a00ac5e30852 0x17bc20d85f10816 0x16ec27286df0842)) (q (w 0xefe20d85f10852 0x1b7c22083bb07f1 0x102c1bc83bf05ba 0x17c421485bb002a) (w 0x17bc21285ed0836 0xd0c27285e30842 0xc944bc40158bd2 0x38c070874a86f3))) (q (q (w 0xfec17082d68777 0xaac1af43bf87fe 0x86c145435d86ba 0x8da36fc1c306bf) (w 0x142427a497983b2 0x275416682ae94cf 0xa2a52ec3a314ba 0x53c0d14a698262)) (q (w 0x8e4049823494d7 0x29be51a823a94db 0x16ec2f1806914b1 0x29c618085e294b3) (w 0x3e24ffc48313fd 0xc142a54a7380ae 0xb4c1b64a758be2 0x29e60bc83ee94ef)))) (q (q (q (w 0xf2a53dc39b07e5 0x27bc0ff4805900a 0x29fe16e830e94fb 0x8ea540c20304f1) (w 0x23c0094a8383ea 0x2a1e0ed8462950b 0x124a544c39d0771 0x5640fe449382f6)) (q (w 0x2a36091857c9517 0x220a547c1790d15 0x2a4e2d08a918232 0xffa547ca8f0c09) (w 0xb341e44a958306 0x2a663a6827c952f 0x136c54dc2eb0709 0x6c43944a9d89ba))) (q (q (w 0x2a860d8890a953f 0x65a551c147076d 0x5e41124aa580ba 0x8401183ca954f) (w 0x2d405987229553 0x1c00680b69557 0x220e441859c955b 0x2a12557c1771049)) (q (w 0x2ac60fe81f9016a 0x1cda559c1470d11 0x65a55ac0a9015a 0x6bc13d4ab780b6) (w 0xf463e083d09573 0xfa21fc3df087d 0x21844cc8abb88d2 0xb841ff4abd88d2)))))) (q (q (q (q (q (w 0x13e447042e187f6 0x2b064cc803e957f 0x198c561c8eb0ca9 0x2b1e15982f6958b) (w 0x1772564c3010aa9 0x98a3bac6cf0eea 0x186a565c0f90516 0x2acc2f44acd91d6)) (q (w 0x2b3e282818a9567 0x1f6a45bc48b116d 0x5a425247db8836 0x179c245866495a3) (w 0x2b5624588f895a7 0x185a560cac110c1 0x10c421983010362 0x14d629a83fe8863))) (q (q (w 0x179a505c4ed1415 0x69256bc60304d6 0xe5a56cc17b00d6 0x10c4ce4adb89ce) (w 0x282a4cec1a50346 0x38c11c4a0b85a6 0x8e4536899c95bb 0x2b8618b844e95bf)) (q (w 0x2b8e27383051491 0x2b9622e896308ed 0x2b9e035806d0e75 0x2ba630c834b0c39) (w 0x185c30d892d0c49 0x13c415983b895d7 0x38c39d4aed89e6 0xc0c1cb4aef81c2)))) (q (q (q (w 0x25a6181896895e3 0x1bcc2fc4af389e6 0x7fc0eb83a88de7 0x17742df8ae70796) (w 0x2bd630a826b04da 0xaf257bcaf10c2d 0xf2c0118af98106 0x2bf610a877495f7)) (q (w 0x186257fc3a30795 0xf12580c61f0566 0x5a40d34b038746 0x18641598616960b) (w 0x2c260b18b04960f 0x5a4585c1630345 0x17e4587c17d161b 0x86c10a85dd04d6))) (q (q (w 0xbe257ec21b15fa 0x13b444b4b1185a6 0x16c57987769627 0x1ddc4b4854e962b) (w 0x1dd4279805b00d2 0x2bf43108b090c3a 0x25a610d82150eea 0x137422f8327063d)) (q (w 0x86c4b4861a95fb 0x20de41b847292d3 0x2c261be83730b3d 0x1a143318af30d49) (w 0x2c661ba85c8962f 0x152a58dc37515e1 0x16c03485ef15e6 0x58c0d181a702fa))))) (q (q (q (q (w 0x9942ed86cf02d2 0x25a413385e70bc6 0x99c10a85e9042a 0x5a40d246cf92d2) (w 0x20de41b847092d3 0x2c7618183070cb9 0x2c7e1b983750b59 0x181407180e10e79)) (q (w 0x2c4e1ba8b129643 0x139c1c48ac90731 0x163c08b856c9593 0x1a0c1a9857c9647) (w 0x1bce38586f2964b 0x23da593c30505ed 0x9ac2ee4b2989ce 0x164a595c6f70bf2))) (q (q (w 0x1102596c60506ea 0x8c41444b2f8812 0x1a403585429663 0x139c46f4b3380da) (w 0x2b6e1818ada966b 0x2cde31082670bdd 0x1b457382670e4d 0x237c2ca4b39831a)) (q (w 0x195c58886769677 0x179a588c4f30d16 0x17a259ec5c904de 0x1a1259fc5cb04de) (w 0x2d0658f859f06fa 0x125a41ec83d0cbd 0x288a5a1c4f109ce 0x139c4094a2386a6)))) (q (q (q (w 0x174a409c35109e2 0x171a5a2c5f104de 0xa225a3c5e504de 0x11a426d4b4982d2) (w 0x2d3602e82f69697 0x17b25a7c39d0bd9 0xba402c4b518566 0x16425a9c07700fa)) (q (w 0x5a414482551232 0x2cfc1a6877509ce 0x251c5a386cf0ade 0x2cfc3ba81690512) (w 0x1e7c2ea49478bce 0x204c22282e70826 0x175c0b88169114a 0x13c42ec8933043a))) (q (q (w 0x15b42e5834d014e 0x2d223cfc6cf04de 0x1dd42e2879f04ae 0x1e7e4a3826f168e) (w 0x204e27984e7086d 0x16442a58a7112e5 0x2cfc4998b1f04de 0x1dd412b825509ce)) (q (w 0xa2c0e281c3168a 0xa1c3ba8b3d0f3e 0x152a3cfc79f0eea 0x3024a3c54904de) (w 0xc43f7c0c90fde 0x6dc1454973815a 0xa2a5a2c21b14e3 0x2d560db8b49843a))))))) (q (q (q (q (q (q (w 0x10425abc0310191 0x282c2c24b5985d6 0x15f42b4857f0af2 0x29da5adc2870d9e) (w 0x186c30b862106ea 0x2d6c276861d0b2a 0x2d6e066817d0462 0x1b45ad814d0351)) (q (w 0x15ca5adc79f04ce 0x9405681a7036e 0x1b41338b5b0222 0x1d6c1454b5b8f3e) (w 0x6a400e87ee96bb 0x245058b3702fa 0x178c08880cd0d9e 0x2b42f485910bce))) (q (q (w 0x1b3c5ae879f00da 0x1e7c0c68b5b0ade 0x17a458a85e68fdf 0x1b3c5ae80690a96) (w 0x1d2a5adc79f031a 0x44405481a502f6 0xe9a5afc3bb0f3e 0x273c1df8b6194d6)) (q (w 0x1c9c5ad8b3702fa 0x1b3c5ae8b5f00d6 0x2d6e3cf818d0776 0x2d7611d808b0fe1) (w 0x6340ce87270152 0x1c9e1dd86cf0f3e 0x1d2c0bd81610351 0x2d6c39381110152)))) (q (q (q (w 0x1fbc3cf83bb0ade 0x2d6e0bd882e8e4f 0x29c439d4b5f8f3e 0x4425b1c79f16be) (w 0x2d8c5b2c0e10152 0x1db43924b638d9e 0x14c41df854115c6 0xa2c0d581bf033a)) (q (w 0x2ce459985210f5e 0x1e7c03586cf031a 0x1db60ce8b5c8e4b 0x185c2a7811b1635) (w 0xa2c2ca861d0c36 0x1c9407080a90eda 0x139c3678b6300d2 0x2bcc2be47258f3e))) (q (q (w 0x8ec0be85850afe 0x1514070857900b6 0x8b45854b5d80d2 0x6dc1458b5d0512) (w 0x15cc3cf806b10d2 0x1fbc39382670e4a 0x2d760b181a69617 0x1541c381b71596)) (q (w 0x21c047823704ae 0x15600680e10222 0x99c3928b5f10d1 0x2b2e58587ef0e4e) (w 0x6f45b1cb5d0515 0x15cc5858acb00aa 0x1fbc39382670e4a 0x6dc14447258f3e))))) (q (q (q (q (w 0x1fbe12a879f0e4f 0x1c942b782670ae6 0x2c2e18185269597 0x186430d854f0c3e) (w 0x4945944b678eee 0x2cdc5b382670a96 0x5cc0d183c902fa 0xa2c3bd877702ca)) (q (w 0x3143b6834310fe 0x1b3c05480990182 0x1b439280db1596 0xa0a3b6c79f00d2) (w 0x1db459c81b704aa 0x2b2c36787250f3e 0x2d9e18383d28edb 0x4c53882670c29))) (q (q (w 0x4445af80ad0e96 0x1b3c3b680db16ca 0x1c963cf87251596 0xf2430f8b07067d) (w 0x1db630c834d02da 0x5b41e48b51067d 0x99c2f285e3069a 0x9c01281a70eda)) (q (w 0x4443bd80a3016e 0x2e43cf84f11672 0x8e23b6c0db0e4a 0x1db2565c289033a) (w 0x5f41df476d8fde 0x1cdc57985410fdf 0x2ccc3d785210e7a 0x1e7c02d806d00d6)))) (q (q (q (w 0x2dc01287b696a3 0x2e43cf8b510222 0x99c2f64b518e4a 0xd345144b5f8c3e) (w 0x17925b5c61916d3 0x1dec5b5826716d2 0x1644133859496d7 0x2dbe1ba8b6a96db)) (q (w 0x179a5b8c77b0c36 0x45c5b8826716de 0x2d445b7c77b16da 0x237a5a8c76d0e4a) (w 0x139c3bd8b71869a 0x17942f385dd022a 0x45c5b84b738e4a 0x186430d877b16e3))) (q (q (w 0x139c5b68b7304ce 0xffa5b9c76d0e4a 0x6dc4ce4b7582fa 0x18e45bcc17d16ef) (w 0x2de42d24b7b8d16 0x2de433645998b32 0x2c5bb4b798c62 0x2dc43b8867d02fa)) (q (w 0x16665bd859916f2 0x26025b8c0250dc1 0x139c2cc4b7788ca 0x2d443b687250f3e) (w 0x6dc5b9459996e6 0x2cc44ce4b798f3e 0x2c5b98b5116f2 0x282c3164b318f3e)))))) (q (q (q (q (q (w 0x166406680130c72 0x2cc439b876d0a7a 0xa2a2cccb5101c6 0x99c30d476d82c6) (w 0x1e7a5a8c5e71663 0x6f402a4b7396c6 0x2dbc3cf859916e6 0x99c2fb40558e4a)) (q (w 0x4845b54b6f8c52 0x99c2a74b738ef6 0xdcc5984b798a96 0xd3419f4b31948e) (w 0x2dac0918619160e 0x6e40d3814f16be 0x2dbc5988b7316f2 0x15436682590ef6))) (q (q (w 0x444051808f046e 0x384392879f09e2 0xf4c5b740558b32 0x1ddc1818b5109ce) (w 0xf4e0348b790242 0x8e412c8a3d16d9 0x2cc65a884e702fa 0xf4c5988b15166d)) (q (w 0x1dec5a883030242 0x384392877716f2 0x1e7c02a80690b32 0xa840ce828887a7) (w 0x384565477784ae 0x1f1e5a087c69597 0x1a2c34687f70d25 0x19fc3cd867a962b)))) (q (q (q (w 0xcfc3fb82b10566 0x179c33280a7069a 0x139c33e86550d0a 0x1f5c32e4b3189e2) (w 0x139c57981710fee 0x2dac5b4866c96d7 0x158258bc121162e 0xb4c45381710fae)) (q (w 0x2cc458b855f0aaa 0x5c43eb8b14914f 0x16c39284e7114e 0x2b2c11e877700d2) (w 0xa2c2cc80e102fa 0x1e7c02a819d07a6 0x95407087770f8e 0x1e7c2cc80551596))) (q (q (w 0x1db40d1459987a6 0x6dc2cc83d30f3e 0xfba1e9c3d30f3e 0x2d6426e43ef8736) (w 0x534033459989b6 0xb2c21c830c8e4b 0x940d3477785ce 0x7e43cfca85003e)) (q (w 0xb941c248a783fa 0x1292565c33108a6 0xcb43b34b1582ce 0x10da58bcb1508ea) (w 0xab41874b31883a 0x69c022818696b3 0x5a40b18b0d16d3 0x109c0d8885e96d7))))) (q (q (q (q (w 0x2dee22a83a696e7 0x9f25bec2570509 0x258c1574b7f8a12 0x136c56584de9703) (w 0x2e0e1ea84409597 0x2df24c6c4c11319 0x14244624b85843a 0x2e1e20484da918b)) (q (w 0x22225c4c21d0949 0xc2c1574b8b8246 0x219e27c8866971b 0x13d25c7c3dd0789) (w 0x5b40d34b91883a 0xdc426f4b93878a 0x1a4c28086b0972b 0x1ccc30e47938f26))) (q (q (w 0x1f142e5473390fa 0x183c1a885708f8b 0x17d41a8856e90fb 0x9ac52685e8972f) (w 0x14fa526c26b0ade 0x12aa5ccc86906a2 0xd442bf4b9b8426 0xd343484b9d8696)) (q (w 0x15ea5cfcb9d0b16 0x19cc5d0c66706a6 0x83c1454b9f973e 0x2e9652681b71747) (w 0x15cc30c834d0c39 0x2e961328ba5174f 0x115e22b809503c1 0x2e9a1dbc2b3076d)))) (q (q (q (w 0x84c5cf4ba784ca 0x26361ba898c9753 0x194a5d5c5ab0d22 0x16125d6c579069a) (w 0x1a3a5d7c68b069a 0x25125d8c589069a 0xd0c5d48b9f020e 0x25165d38ba5149a)) (q (w 0x172a022c0450345 0x9b44a2856d1456 0x3240b5828a928b 0x1bcc2dd812f015e) (w 0x7f2526c6cf0686 0x2e9e0578ba58296 0x29c25d4c6cf1656 0x2ea45d9c6cf025e))) (q (q (w 0x9ac1368223149a 0x1140d34945928a 0x29361778056808b 0xf4252dc4fb14b5) (w 0x12ac3eb84a5065a 0x5b40b381a687a3 0x2ed61f087d69753 0x28c23dec0b30f79)) (q (w 0x66c11c4bb781c6 0xd340254bb9850a 0x4bc4348631014e 0x53c2f080550a56) (w 0x4c39e862d0296 0x12ac5cf405589e2 0x59c5148bbb8686 0x2efe0a783aa977b)))))))) (q (q (q (q (q (q (q (w 0x199c32b8bbb0e89 0x59c2f4857f0d12 0x95c3e3814f177a 0x2ee4089812b025e) (w 0x13c407087bd0222 0xa0456c405580aa 0x1d160718bb70222 0x1563a2816300a9)) (q (w 0x1b3c062892f03f5 0xfd41a1834d0aee 0xa6415388910c92 0x148439187af0566) (w 0x38429580130e7a 0x56406d80e30ee2 0x1d1627883d30222 0x1854133814b0e95))) (q (q (w 0xacc5444bb78022 0x13c42f285e30be6 0x2a243124bb989e6 0x2cdc5dc8267160e) (w 0x53c0d28b5f02fa 0x13cc278871102c2 0xc042934bb9828a 0xfc420084410c46)) (q (w 0x13cc2768b5f02ce 0x185c16986190ef6 0x66c0bb814f16a2 0x1ef411d817d166e) (w 0xc0422285f0977b 0x59c5af852705f6 0x99c2f285e3029e 0x66c5a8877b177a)))) (q (q (q (w 0x1ef411d817d166e 0x2edc00987bd1772 0x1563a2810300aa 0x15602a816115b1) (w 0x190a3a2c4ed12bd 0x192418b87450fde 0xa6431683bb1122 0x4c290872304ce)) (q (w 0x38c3b880e115de 0x58c02a43bb819a 0x1794133861880ab 0xe4426384f492bf) (w 0x131e1808505086a 0x2cde10f8255050d 0x26aa263c41d098d 0x1c0c27a49ab88f2))) (q (q (w 0x2ee621184f4976f 0x9ea384c4230e11 0x2f061218bbd823a 0x2f0e05480ad0e95) (w 0xbbc029825d09bd 0xaa4156835a978b 0xea614d83a8978f 0x1b7a49ac2991269)) (q (w 0x2e745d04bc98272 0x2cde09a8b369743 0x25725e1c0af1785 0x13e45244bcb89fa) (w 0x269e27b89a69493 0x1dd25e6c4f90fed 0x12cc4834b399672 0xfd624183f4920f))))) (q (q (q (q (w 0x29e24e6c5051399 0x13fc5b94a79897e 0x235e27d88d696e7 0x21ea4cfc4f7133d) (w 0x244e9487b896a 0x2a861338aa093a7 0x244251cc11d1471 0x13dc44949118916)) (q (w 0x2f3e28289969127 0x10da5e8c4fd0999 0x14044b74bd389f2 0x2f5625e83f292df) (w 0x6525ebc4fb1029 0x14142184bd984d2 0x2f6e133890a8863 0x1fda470c26511c1))) (q (q (w 0x14041cc47f78a0a 0x2f7e13486e897bb 0x20125f0c50312fd 0x9944a6480588fe) (w 0xfec02682d6929b 0x108c53c4be387f2 0x124e006849294f3 0x25ca550c5071541)) (q (w 0x12bc44949738012 0x2f9621083189127 0x25724b6c4fb12d9 0x48c4b7495d8a12) (w 0xe9600583a492df 0x2382218c41d0861 0x120448148e189fa 0x2f7e2838bde9207)))) (q (q (q (w 0x25325e2c2ed1789 0x14244c2494d8a12 0x2f9e28284f4930b 0x2d325f4c4831351) (w 0x1af25a6c2b30606 0x44c52046bd8832 0x2906135894509ce 0x4842b786cf14e1)) (q (w 0x29044a284e70732 0x16ec034854b1656 0x2fae135822304da 0x2cac135826d0eb5) (w 0x16ec5958b630446 0x2fac135822304da 0xaf23adc26b0bd2 0x1b2636483a3119e))) (q (q (w 0x1d6a3efc0070fbd 0x6fc53a475b9482 0xc042f448cf837a 0x1112520c26b0eb6) (w 0x233c52085f11752 0x88c13685bb1656 0x178c3ad82fb04d6 0x29642f448cf84d6)) (q (w 0x9ac136875b119e 0x23723adcba304d7 0x251451448cf89ce 0x44c2e5858f1632) (w 0x2906136875b0256 0x1ee40a5806b14bd 0xc0c2b34a598812 0xc0c2cd4a5f8cc6)))))) (q (q (q (q (q (w 0x297c4678a758a8e 0x21ec33b4b19928a 0x100434985a109ce 0x296458c82fb0886) (w 0x4c409584431482 0x44c17d826b0446 0x2da40d1475b8eb6 0x3c008873a90f7)) (q (w 0x153c0348ba89483 0x99430e86170606 0x1d6e111875b0de6 0x1d6e3ad82fb0889) (w 0x186a52cc3e10889 0x187c5838b1987ea 0x5c422083f7078a 0x7fc0eb86190c4a))) (q (q (w 0x9944a281a31562 0x3400882230de6 0xe425b4c26b0166 0xb7416b4beb89ce) (w 0x1bcc0a58b6897db 0x186a5b4c26b0446 0xf341da4bef925a 0x2fce0a581a697e3)) (q (w 0x2fd613582230de6 0x1d6c2798ac70c3d 0x9945fa861700b6 0x75c1d4808297ef) (w 0x56457a81ff057a 0x1bcc1328bf517ee 0x9ac05980090446 0x2bd6132861916d2)))) (q (q (q (w 0x44408983990c39 0x2334132894509ce 0x1d6c4a284f10566 0x12430c81590c3e) (w 0x6940d381570e76 0x1bcc57a8ae704d6 0x99430b82650446 0x2da6083828a95eb)) (q (w 0x2fde57a87b904d5 0x139c08882d50b95 0x286216ac26d128a 0x9b42e5875b128a) (w 0x1b3c59183989433 0x1d6c4a284e70516 0x172c50c826d15ea 0x4ac5d1475b84da))) (q (q (w 0x9ac5fb875b8eb6 0x4241454a1995ea 0x198c159869c9647 0xa2c08281fc97ef) (w 0x2864135820f0296 0x2bd4135875b15ea 0x1d6e00f81fc820b 0x205627684e71029)) (q (w 0xa2c50cc12b04c1 0x18625fcc21315eb 0x2fe412f4ac7958e 0x2fe6135822308d2) (w 0x2b9a492c92504d5 0x24940b88ba91306 0x9ac11186f317f2 0x41c0fe492584ca))))) (q (q (q (q (w 0x1294145816717f7 0x9ac5fc89250426 0x260c5738bf2924b 0x2cc0eb81fe97f3) (w 0x2fe25ffcae717fb 0x274411186f3042e 0x2496132826b124a 0x88c49282171435)) (q (w 0x13cc5634bf984d6 0x16c0ac861f04ca 0x185c034854f060a 0x88c379862304d6) (w 0x2b1e0828bf904ca 0x187c5838b190c31 0x189456381a702b2 0x9944a282230de6))) (q (q (w 0x227a563c92504d6 0xb5244fc00d0f72 0x174c2a485c5060a 0x7ec0f0889f034a) (w 0x88c0988103020e 0x2494082826b04da 0x9ac109828b13a2 0x84c1458109158e)) (q (w 0x158216ac26b158e 0x139c1cc8ac9163a 0x152420285ca913f 0x45c2ca49258ada) (w 0x187c1e783b693a3 0x13cc278814502b2 0x88c379826b04ca 0x15cc0908b28876f)))) (q (q (q (w 0x18741db88a70d9e 0x189c13589450c32 0x2b9c008806b05aa 0x185c5fa80690a9e) (w 0x99431182230de6 0x9ac47a83b7820a 0x23d400f850c91eb 0x9ac3d581a7008a)) (q (w 0xf9c01c81748a1b 0x2a141518069015e 0x69c0fe81f9003e 0x1c5c2954039808a) (w 0x139c036853f0a62 0xb54082894509e2 0x41401c8bfd0402 0x143402281a705aa))) (q (q (w 0x139c38b403984d6 0x83c13542d589e2 0x88c01c8a1b076e 0x13c4025403984d6) (w 0x1a741e786b087cf 0x69402481108a1b 0x52c01c471780d6 0xc1432b403984d6)) (q (w 0xdd42ac48f58ab6 0x2b264968676958f 0x2492583c881007d 0x25145d1812f0262) (w 0x4142e983b704d6 0x60a01cc26d0072 0xfec1fc804d809a 0x1e240268314820b))))))) (q (q (q (q (q (q (w 0x60e09588f2809b 0x7f21dbc94517d5 0x2514107816110ae 0x9ac01c82650b7e) (w 0x27a42bc26d0a92 0x70c42b48f3866a 0x9b413285bf0072 0x129242bc26d0ba6)) (q (w 0x215c2e5492587aa 0x16fc0e2803890af 0x9b442b826d04ca 0xe40d5881284db) (w 0x2ac40ab80129027 0x2c66132861690af 0xc0458c81bd0aa9 0x2e8e1368039060e))) (q (q (w 0x23d25fac0b50a85 0x6f430e4bf99746 0x9b401c826517f2 0xc5c1b74ba39746) (w 0x1052600c4ed17f3 0x204a170c3fb05c2 0xe2434448139746 0x2be657c83ca9807)) (q (w 0xe2602cba30a4d 0x2e8c1db4c0782d2 0x1d562348754876f 0x7f455880b51481) (w 0xe9a520c19b02fe 0xdcc31485350eaa 0x188452082b3076e 0x9b41d88619180a)))) (q (q (q (w 0x1874132826b0072 0xede132861b1632 0x13b41698a7b15f1 0x9b4135815909e6) (w 0x185c0bb82650c42 0x2d4035839f0f46 0x5643d58a8b1562 0x99430d83b70c3e)) (q (w 0x994313826d04d6 0x2c39143b7980e 0x19dc4ff86668a6b 0xeda58cc68f1483) (w 0xede1368039036e 0x301601c81b704d9 0x139c54588710c3d 0x6ac135826509e6))) (q (q (w 0x30145d1826d0072 0x21c601c8169076e 0xf3c30f89df0f41 0x25142788813079a) (w 0x186413683b70146 0x6dc132826b10e2 0x188a135c26d0072 0xe4136826b0376)) (q (w 0xe413681b704ca 0x9961a98b428073 0x148a135c86b09b9 0x162136c4f109ce) (w 0x23411b405985de 0x148e1a58a28876f 0x1102409c409130d 0x754572487187ee))))) (q (q (q (q (w 0x2b940a983aa928b 0xf9a5a1c1d5129e 0xc145244ba386a2 0x301e0b0894e980b) (w 0xa12604c39d08a1 0x303610e8c0b836e 0x222a607c17d15bd 0x304614d8297054a)) (q (w 0x25ea609c3731799 0x93c5e6497b89ce 0x305e0a983a6982b 0x7ea60cc1d50469) (w 0x306e0ea894f004a 0x20fa60ecb9f0729 0x136a41fc4f109ce 0x27e42394c1f906e))) (q (q (w 0x1d6a4fcc599183e 0xb24255475b8042 0x75423a4c218596 0x308e08b88ce88eb) (w 0x267a431c8630345 0x5640fc499f86a2 0x309e0a981fc984b 0x1332614c15315f1)) (q (w 0x2e6a5bbc36b16ee 0x6dc5354b9b942e 0x1615980049857 0x12aa616c34b0729) (w 0xf74617c4a50876 0x5f46154c31843a 0xe41e985709867 0x2cc05a8868986b)))) (q (q (q (w 0x30e620d8578986f 0xc3a61dc2151749 0x30f62208445081e 0x1102114c0390451) (w 0x8aa61fc4a509a6 0x108c34a4c4181a2 0xe42de4c43884e 0x134c45245bd8076)) (q (w 0x244e48983e1094a 0xfc2622c4690949 0x311e25f81790846 0x164c3028a0f0c05) (w 0xe413785da941f 0x1f3e25d87ce9893 0x244a625c2570469 0xd344ff4c4d843a))) (q (q (w 0x12dc3044c4f814e 0x122434c4c518976 0x73c24281ea98a7 0x315e28084f498ab) (w 0x14f439e83750e6d 0x46c08b854498b3 0x208601c882098b7 0x46c2ff8303141d)) (q (w 0x2afa507c5930a9a 0x4c41444abf8072 0x317e01c822698bb 0x284a630c1770325) (w 0x2cc42b4c6387ba 0x319e214865698cb 0x22c432b4c698b96 0x1872636c5cb18d7)))))) (q (q (q (q (q (w 0x2a4e09781271526 0x19c242ec31710b9 0x1a52637c4850916 0xbdc17a82b305a6) (w 0x212435a862298e3 0x10a4211865a8d6b 0xa6415389489093 0xf4c2ff49498536)) (q (w 0x75422f4c738072 0x31de0228ab098eb 0xbda63cc06911e1 0x214263dc2b3084a) (w 0xdb2428c4f9060a 0x82413b436d8982 0x82627884e3047e 0x69a63ecbc10b39))) (q (q (w 0x2b40884c7f829a 0x9ea641c06d1903 0x12e43324c85824a 0x32261b98664990f) (w 0x4f238dc16d0e35 0x5e0c98195002e 0x5a09ec083055d 0x19aa00bc1430a22)) (q (w 0x122463785118746 0x11e41d186709917 0x1992646c6730dfa 0x5fc0d24c8f8966) (w 0x324e20b8abe9923 0x9545e6837d0b39 0x7345c04c95847a 0x123e24782789703)))) (q (q (q (w 0x123e24784e90999 0x1ff264bc1a100a9 0x53c5c74c998072 0x9e264dc3a3171f) (w 0x91427e8c9d8072 0x1f4e3e9866e993f 0x2b02650c03909e9 0x1e241d184010ff2)) (q (w 0x328e27e82788ff3 0x1194333837317a1 0x1eb41d1845d0cca 0x12aa5e8c245096a) (w 0x1862652c79113aa 0x26143374bd197a2 0x1994333841b06e6 0xe464e874d0ca6))) (q (q (w 0x327630c824509fa 0x19bc2ab86ed18f1 0x194c333841b024a 0x73c12284b50072) (w 0x2f443d68c9d0ce2 0x2f4630c85e50cda 0x2f4464ec4210ca5 0x118c4b1831e97a3)) (q (w 0xe41a7866a88c7 0x186427e84b50bca 0x442653c60117a2 0x19ba654c0a901ae) (w 0xfcc454817711e2 0xe6c1d1866d05a6 0x16740348ca908c6 0x4742bd88a98aae))))) (q (q (q (q (w 0x328c0898123024a 0x194c12284b50072 0x19ba478c6650cce 0xe44c28ca3939a) (w 0x22a2655c373048a 0x32ac0898125023a 0x23c43a682030af6 0x329c33286530cce)) (q (w 0x2f4430c84b50bca 0x238430c48a98c02 0x22a430085e518de 0x194a454c60117a2) (w 0x2f4633788f18836 0x19941b987ad130a 0xd7a653c2450072 0x199a656c1b7026a))) (q (q (w 0x1bb40d24caf912a 0x32b42bd46ed8072 0x6dc4544cb18b3a 0x32d65cf8bdc9967) (w 0x125a65bc6670ce6 0x13e45b34cb9973e 0x32ee27c84f496cf 0x32f625a887918bd)) (q (w 0x69c0b182610f09 0x23c4337812b0212 0x22941fb8ae4997f 0x8745b58b0d02e2) (w 0x23c43378cbf0516 0x1bb265fc8a90986 0x4ac2ce82470212 0xaf2660c1cf096a)))) (q (q (q (w 0xfdc1e38cc38582 0x2c340b889cb088a 0x106c336866f02c6 0x1b432987ad0842) (w 0x19c4660828b16ba 0x22a42f28601197e 0x21e45bb4b5d9966 0xdf427d84b50cca)) (q (w 0x199c5bbc59d048e 0xc0c65b4cbf8256 0x13dc27a4cc18cce 0xe410e86730e06) (w 0x2d7465f828b096a 0x22a64548cb30c02 0x180425a8039195d 0x17945ae88a918de))) (q (q (w 0x275c4ba82ae9153 0x25d645583090616 0x13f401c8ca70ff9 0x15ea5aec619048a) (w 0x2d743334ca79502 0x1a40e086ec96bb 0x73425a81250aae 0x23c43378619048a)) (q (w 0x199c30088a916ba 0x199465586528ddb 0x238438184890cd6 0x180433386190bca) (w 0x32a40ed46ed8dda 0x16742bd855700d2 0x22a408e8123024a 0x199c37681130c32)))))))))) (q (q (q (q (w 0xd2625a83488ddb 0x194c470ccc10aad 0x23c049811100d2 0x32b40ed81b71692) (w 0x2d7637688a90256 0x91c45481cd1979 0x2d765ae86010b3a 0x155c090811b1961)) (q (w 0x24c088866700d2 0x2d7408981db011e 0x1452376c8a90dda 0x2cba454c6670a12) (w 0x53c3354b5d87b2 0x1024336887b083e 0x32be01c88349957 0x32ce0d58cb18a12))) (q (q (w 0x2d2c26e82eb13ad 0x8043a68469094e 0x18c40d58cb304fa 0x1bb433a86010072) (w 0x1eb2659c6190a12 0x2f44655844107b2 0x13742348a989957 0x32f630c85070356)) (q (w 0x275c0b3840d10f5 0x32fe1108861188a 0x9ea660c4c10cc9 0x33046504cc58a12) (w 0x12244ba866a998f 0x33262f286310e06 0x21ea4c0c4691301 0x107c3364ccb977e)))) (q (q (q (w 0x19ac20c866f165e 0x1b42666c14f02ce 0x141c13e4ccf8072 0x1064288866c99a3) (w 0x90c64c4511882e 0x334e2848bc09933 0x106c66ac1bb0cdd 0x12ec6378ca099af)) (q (w 0x107c3354cd98ce2 0x337664e866c99b7 0x33642f24cdf8812 0xf844eb84aa99b3) (w 0x19ba670c221081e 0x4cc5264cbd997a 0x24c04580fb01fe 0x115422b8a87001a))) (q (q (w 0x3fe0ee84dd09be 0x137c20d8cdf0cdd 0x73c65986708267 0x115e33386010bca) (w 0x29362348cbf11fd 0xe46558bb70c62 0x73c33886ed0cea 0x115c659c6010bca)) (w 0x115e33286010982 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1315899153751596966377522700900042364508717090),(10,119309226336310),(11,149741191130553662853720022738592449511458),(12,807171061532044739993320112200),(20,1044962122311205058),(27,954875284208885897),(28,516155),(29,11677450286),(31,134156727894228),(34,96768768655499),(35,129207784038539),(37,4353895520541424082966),(38,8966180598543021457582),(42,56523739179593322934091839),(44,130302598029450),(51,792729752825897095),(65,127008761258150),(94,26597548735744645909323783),(118,14832328853),(121,121508719665298),(127,626464157735294765016619917465),(130,1062978719843827886),(153,9335043396576597426255),(158,8523413692131522920614),(159,11289920815357093109778),(160,194621209395299),(161,1747451634491162658),(164,194621209362531),(193,139101174431901),(197,4722875442959758254112),(217,356560887527264672317203333134),(232,13429788193594314162220),(260,4464648029931456340016),(262,297135834677153679078179749912),(276,549472143847800858),(306,4464634536725028732953),(309,626464157735033522699033575480),(310,4464580493529500287001),(336,1139516821147566234),(347,132506990485680),(349,15436677319),(350,13423403142),(354,6825871803763126665248),(362,4464621029226359283768),(363,13691871370),(368,1135039063265132714),(393,2028466291749516060052333485178886),(394,1094504467595583690),(396,36876296263881448235851818),(397,8966180598543021744322),(398,16242082003),(399,14228807826),(400,16242073746),(418,8966176081197418266670),(419,122408203798455938494070850),(420,4612217503660919734331),(423,4722915982504236662839),(430,16644776088),(431,106114684551321),(434,37178527655730861717446670),(438,414381198463688730),(444,14564352151),(445,4612185971318447603792),(451,16913244316),(452,508960090112655377),(463,129204361674891),(464,12282175623),(466,68613440138143526198296711),(467,16242229475),(468,16242262243),(469,15705358563),(471,1085473625686147217),(475,846779546229465235),(477,7084391993652456505407),(478,72846377854976078946623630),(479,129207784259722),(488,623997044324500793411344203952),(489,102816552321087),(499,3800425643785434161174),(501,21270183535852147602737922894746837074),(503,8375371309099063795754),(506,517963990832963654),(514,508960090112598033),(515,562985691509096496),(536,7084058690442968703023),(541,138554908754137),(542,14564352146),(543,1121528814205796553),(549,36876591452328370553708631),(553,1139532215182966941),(555,36557664567297794821579566835726442528),(561,133605830836370),(570,9298262511619103187123),(583,2596457950851631942132952361041952),(585,8929066404873044705419),(586,38690090871222506590363704),(593,9335174027911947329752),(611,2535593388461463621562058521575471),(618,1103503417627091100),(645,14351864145614343323654),(646,9298276032309361516649),(647,14942159955973048975366),(648,1094499511604994134),(649,1842027226665943074),(650,6530723898583639613472),(651,783706608773414958),(652,1139547611231617208),(653,3285347),(655,16643973216),(656,124804368777350),(657,4464548965584940294176),(658,3318087),(659,3948067152569081397327),(660,544988887400505424),(661,1035908187906162790),(662,9335137998014409965762),(663,1089951383434608754),(664,1080944184179867760),(666,107212182732886),(667,977351494393888800),(668,846779545692643467),(670,702641815480746012),(671,1116972981198831736),(672,1053922586415644778),(673,657604719695413264),(716,1139544862251368636),(727,995365892903272480),(734,12483674158),(742,1058449279075721355),(857,783705507583754289),(858,8855301942176215605295),(859,508960089509019718),(860,15435964527),(861,121510599205058),(862,544997684231815238),(863,131956831797359),(864,38688024583651682209234961),(865,35667370426252419142180911),(866,1117019159009239136),(867,9150620950603217240134),(868,1094503917638443208),(869,1058439927119224895),(870,106115422896285),(871,12416393279),(872,4722897968104921874491),(873,100617260687510),(874,12282380438),(875,4722915986902954598462),(876,544971292731129894),(877,15839617219),(878,119311240405195),(879,106113610752145),(880,1058448728514674830),(881,33249260347934903160397866),(882,414381198463688733),(883,828762948495417479),(884,38689795484596856347287584),(885,1080949679992873053),(886,837769597994115158),(887,4722803380417380687889),(888,1116981224045748279),(889,105565599940671),(890,15704998011),(891,102266795728959),(892,15436030071),(893,131956831281259),(894,16644882551),(895,6604632503404632440891),(896,136351656632407),(897,16644489335),(898,136354878374007),(899,1080955727306866742),(900,3947882487389555646478),(901,102266258858047),(902,4722911471756710117408),(903,88518807003216),(904,8965991420966902775942),(905,4612217503663067455550),(906,34156212980577554080808998),(907,792729752423284875),(908,1139543212648366288),(909,1040455771018895535),(910,1139547611231568050),(911,1139543212648317130),(912,851266649557827642),(913,80273610948694),(914,96768768483463),(915,106115489980576),(916,4722659249834732945440),(917,132504104665248),(918,138550948356154),(919,851266649558089786),(920,105565599572026),(921,16913006721),(922,12885958746),(923,80273610948698),(924,1134987379708313724),(925,864771402066083904),(926,80273610948704),(927,837749804301860922),(928,9298028310144627245212),(929,1040432131049119914),(930,3948013104425213616154),(931,138555109113975),(932,105565331054656),(933,819735405792378934),(934,1116998272918667321),(935,1135007169977966679),(936,1040432131183337622),(937,136351656386614),(938,1139547611231355057),(939,1116998272918749241),(940,1121496924475826326),(941,101167351849095),(942,106114751053870),(943,4722929496602459209788),(944,136351925067834),(945,105560700477504),(946,131954281144384),(947,136903694680231),(948,1139516821147631770),(949,103366643826827),(950,106114684608672),(951,78624410157102),(952,102814740168794),(953,1058448728581857446),(954,105565331505215),(955,15906709713),(956,1062978718233223343),(957,105565330866239),(958,1117025761380720704),(959,1116998272918937664),(960,136351656632416),(961,133053792837696),(962,1085473625686343855),(963,1139547611231699122),(964,1094504467595583658),(965,1094503917571162290),(966,9298280537558256320614),(967,1139547611231748312),(968,1121524407836917846),(969,16913465473),(970,16644964481),(971,1139543210634641553),(972,16644571265),(973,132506654916783),(974,136351656714294),(975,7158142941701373878410),(976,1044962120432017583),(977,1040432130981970062),(978,1134992872366907451),(979,4722929497701970985022),(980,105564794118208),(981,15503745190),(982,15435948118),(983,80273610948686),(984,1053905541636317280),(985,136354877939814),(986,131957099716711),(987,106114617491598),(988,106115154436238),(989,16241320039),(990,102816686727315),(991,842274297670213779),(992,132505715417264),(993,131957100232815),(994,136351119515694),(995,16912711773),(996,35666521691354353029660697),(997,38690238458686994794610744),(998,4611978786491785805853),(999,4243030393119402549274),(1000,6494024117452704669832),(1001,594249002290346497887880003626),(1002,138554371817681),(1003,1135039612953886896),(1004,1135039612953501872),(1005,508966138500882511),(1006,38689205188786497910145053),(1007,102265051635847),(1008,1035927975893524519),(1009,38690090871222505516236825),(1010,103366643761203),(1011,38689795687284129957011473),(1012,33249407921889691792883726),(1013,12953551008),(1014,8596759265629327753272),(1015,1058470169796796554),(1016,6789199044230358679700),(1017,106664910053514),(1018,477900472245689502478828929116),(1019,4612194984015663169596),(1020,5050921701201273694180298158194748),(1021,376370346302662927150102134806),(1022,5030513005691547397458282919985184),(1023,6530723898583773839392),(1024,604188189162971132675796426774),(1025,6973445756352803045408),(1026,571996609764109536384279568406),(1027,6530723898583773806624),(1028,1116976274834137143),(1029,36876480744837932821069866),(1030,9298028310144627376284),(1031,9150422825756194070571),(1032,8633923006042299809963),(1033,9335137998014611202235),(1034,4612208489314705178653),(1035,33249260347934903093248014),(1036,129207784136843),(1037,1116981224716836919),(1038,38690090632502035633012768),(1039,1139543212648317098),(1040,4353949547791953354790),(1041,1139544862318485724),(1042,5276264235128024588330),(1043,1116999922856960055),(1044,8744333213820420489264),(1045,33249260347934903160397838),(1046,139100838338653),(1047,11745443982),(1048,4353697344013394558998),(1049,1085497268072218825),(1050,6973445756352802979872),(1051,1117027414004564156),(1052,35666521691354353029759001),(1053,684599925757370391),(1054,1135040155125456974),(1055,1049405239536902200),(1056,1139544860908855483),(1057,1139547609688088764),(1058,8560226104488653357120),(1059,1080959577744744497),(1060,15704383535),(1061,9039481123398356893752),(1062,33249407921889691860066342),(1063,5571448169104866164774),(1064,37783101322572608253067281),(1065,16175169744),(1066,977397681063780546),(1067,7158165463547801387146),(1068,9298280542513307254996),(1069,70424282919606135317520431),(1070,302093037177474007727421743159),(1071,38690090848701209583083568),(1072,16712106200),(1073,9187451427393683931302),(1074,4612167954171159003215),(1075,4612194985665601798224),(1076,684627416971264024),(1077,9039481123398356762680),(1078,4722915986902283313214),(1079,1094477526070509718),(1080,8892389116999019921579),(1081,1094477526070542490),(1082,9039481125597648486460),(1083,139104060383445),(1084,85767678812187),(1085,1053944579198673062),(1086,9150422813659485626426),(1087,14564253830),(1088,133605831188693),(1089,47152829718798713500336160),(1090,553978492321464352),(1091,4722803382616873762841),(1092,4538335941879778246681),(1093,9298240006267967471818),(1094,131949650640955),(1095,131949650641003),(1096,1094498968359362743),(1097,563016481593212990),(1098,4612235522460495913022),(1099,4501523518525920698394),(1100,127007620407462),(1101,4464404833902378024992),(1102,4501537040870949789758),(1103,8855085727059146170400),(1104,1085497266327126161),(1105,100063276326966),(1106,132506990739649),(1107,58639691477384140665700490),(1108,6530534747399290052640),(1109,1121528813870252208),(1110,1139516820946133145),(1111,4464621029226963206169),(1112,4722915986900672561199),(1113,1121528814205984976),(1114,9335174032308114620610),(1115,436896998114123801),(1116,15503999174),(1117,133606435250374),(1118,626472924366164548418442690754),(1119,4612235510914348630090),(1120,4353827965996116664345),(1121,8966176068551893532811),(1122,3578961118364319547417),(1123,693638465322098830),(1124,693638465322098827),(1125,4464643538427195088921),(1126,680108420825276486),(1127,4612122915973982584861),(1128,6973445789342178902124),(1129,4058720588815631785998),(1130,132506655146167),(1131,4612122903329330626585),(1132,995365892903338064),(1133,38690238463189494440665179),(1134,4722929486155286315037),(1135,4722803382067185057821),(1136,9150269686873907126304),(1137,127005875183766),(1138,436899747295928352),(1139,941322697374924832),(1140,9187577559523492823249),(1141,563003285842886688),(1142,106115221422225),(1143,869297544769020057),(1144,7584211030),(1145,134700376170642),(1146,79172421288017),(1147,4722803380417313636369),(1148,4722929497701635285054),(1149,73450914385104509913620614),(1150,101167352127638),(1151,1139547611231781084),(1152,1040432681274515591),(1153,576523981403512894),(1154,36574359754197344811425814),(1155,4612095880082298912797),(1156,4722803382616941142041),(1157,38688024583651132520529945),(1158,1121530462130856089),(1159,4722803382616941142045),(1160,4722911482202070376473),(1161,1139547611097211064),(1162,136905372827856),(1163,101167352135815),(1164,4722803382616940847129),(1165,106115154460838),(1166,1094478076094898330),(1167,109413756493959),(1168,38689795687284131098124336),(1169,977351494393888848),(1170,1121530463808970936),(1171,100617193570454),(1172,4722803382616874033177),(1173,139104933011672),(1174,4243215057748501389391),(1175,116560246309013),(1176,4722875442960026763343),(1177,1135039060446134318),(1178,116009685147786),(1179,1121530463808970968),(1180,136904768684199),(1181,136904701657304),(1182,127558852821175),(1183,136904701657271),(1184,1121515067424571552),(1185,436896997308817433),(1186,9298276039463032807607),(1187,819750799357239312),(1188,138555110088899),(1189,38688024583653881836445721),(1190,5050916748228279694518374927654944),(1191,1094477526137757862),(1192,4353868498392762998809),(1193,4722915982503162921015),(1194,4722897968105995853886),(1195,4501487489728901693519),(1196,65289816507427531120648328),(1197,8633918497494601515146),(1198,4612122903329330561056),(1199,105565330784319),(1200,4353827965996921970713),(1201,133605831123122),(1202,4722897966455654572094),(1203,4722915986902551748670),(1204,101716571013262),(1205,4722915988552020582462),(1206,563003285104230429),(1207,4464548950739855573017),(1208,103366643826845),(1209,828750302836629639),(1210,616567590700032047328494035089),(1211,124806851911818),(1212,1094478076094660755),(1213,4169401060403976577041),(1214,38690238206454624839532573),(1215,596758433233332586776451547168),(1216,1139547611231305811),(1217,133603012305043),(1218,5050916748227246654317405447618592),(1219,1139540462862344379),(1220,4722929497701635416126),(1221,596749969572003696644192960572),(1222,436899197137412125),(1223,4722897970854976249918),(1224,1139547061341741273),(1225,824254399454986286),(1226,1139544860908806301),(1227,4722915986902954401854),(1228,133605831155925),(1229,5719040136093387677746),(1230,7158129430352400441490),(1231,4612231017210057261081),(1232,4722911481653858361406),(1233,9039454100151123853394),(1234,1085473625417711761),(1235,563016481593065532),(1236,4722897970854976380990),(1237,4722911481653858123835),(1238,481935193277063238),(1239,9297942706013082640430),(1240,121509726724252),(1241,9335174031210750582995),(1242,4722915985253485699134),(1243,9335151511563212128460),(1244,132506722107577),(1245,9187564043226314244290),(1246,9335115460773275992221),(1247,517964540790063178),(1248,9335169527061367455956),(1249,1058449279075868826),(1250,436899747295928349),(1251,16644776141),(1252,1085497268340801741),(1253,132506990731457),(1254,508960090381475872),(1255,1094477525197996179),(1256,7084252339176946802713),(1257,1089998115900416135),(1258,1044962122311344322),(1259,1121515617918664857),(1260,1121502421899804825),(1261,9298280542513911234761),(1262,1139547611097555160),(1263,896281202939060246),(1264,1121523865061171353),(1265,1089974476467519658),(1266,136904768684185),(1267,136904768684215),(1268,842273746773524627),(1269,136904701575351),(1270,7969822190145161576593),(1271,6604483882421463040082),(1272,136904701575321),(1273,136905574113463),(1274,75264229494205337832972438),(1275,977334451627892768),(1276,9335169527061636006076),(1277,14564253847),(1278,87970997714971),(1279,517963990832963606),(1280,9150620958851165175870),(1281,73449401725068866288173190),(1282,38690238458685345191649342),(1283,9150368735829206351897),(1284,76473745668182069678317762),(1285,32342344752912631104512026),(1286,4501523518525920698442),(1287,6862891436133170479162),(1288,5571448169104933314610),(1289,136904768684225),(1290,76473745654662473696542925),(1291,9298280542513307263160),(1292,1135013221654544545),(1293,1089973376754573478),(1294,106115490054301),(1295,1053942376617959478),(1296,8375353294700285845542),(1297,37783396492990287110930457),(1298,4722875442960026304529),(1299,8633913992245169733770),(1300,436899747295911968),(1301,783679667449479193),(1302,4612122917624928018464),(1303,3579078226248617689117),(1304,846779546028163211),(1305,819741454247182390),(1306,6309281903255759478798),(1307,4722803379867624931353),(1308,563003285641371677),(1309,9150404751430072582169),(1310,4722803382066648186909),(1311,1058448728716075162),(1312,63228361768982),(1313,4612231007314720849945),(1314,4722803380417380720665),(1315,819723858168487990),(1316,563012083009585200),(1317,1058448728715903115),(1318,5132066197313797719417303009190041),(1319,38689795484596856615600145),(1320,837769594638655542),(1321,38689795484596856615723040),(1322,436899197540114461),(1323,4722884457306845069371),(1324,136905372598448),(1325,4612122903329330552849),(1326,8966176092743431454914),(1327,1134986279256858705),(1328,1085463728604979342),(1329,14564253839),(1330,127558852821167),(1331,4501537039220809932862),(1332,106115221553297),(1333,127005405601962),(1334,103366643761299),(1335,463043377573797678560181608462),(1336,106115221545120),(1337,544755278406032920444406988938),(1338,702640713217220636),(1339,4501487489728901668890),(1340,486447590205251631),(1341,8375371309098996416554),(1342,453136230334535913870138818642),(1343,114912589840528),(1344,38688024583653881769361433),(1345,6899906535768877908119),(1346,873796744135131270),(1347,8966135548799832473746),(1348,35667554925223303646330918),(1349,1040432681274695830),(1350,684600475714592801),(1351,1053944573828915243),(1352,4722659249284238778385),(1353,48664909519688912226091025),(1354,8670987639222433071242),(1355,1040450824424702118),(1356,5030513005691547397458282919886880),(1357,130306960687260),(1358,1139544860371943580),(1359,38689795484595757036986400),(1360,4169256924873861890073),(1361,35667370430758767548620847),(1362,33248374904215516744040465),(1363,36876185380734129878220847),(1364,127008760782983),(1365,100615448510550),(1366,100065759912075),(1367,6309430548432681304111),(1368,873799495061913738),(1369,1035927976296177703),(1370,84122774093914),(1371,5276264235128024588326),(1372,38688024583653881232490513),(1373,1139547611231699156),(1374,139104933011682),(1375,563014832191553595),(1376,136905574211810),(1377,563003285641478176),(1378,1134960438317531168),(1379,648571678896660496),(1380,4243215060497280458831),(1381,9335115465721481019580),(1382,7084112727590109184032),(1383,508960090113040416),(1384,136905574121649),(1385,12214788186),(1386,38690238409132553607299127),(1387,102266795933759),(1388,102816149790859),(1389,3579082724900308516881),(1390,103366643761291),(1391,7158183480145401471146),(1392,36876591452328370083913778),(1393,37783101309046415134425105),(1394,1135043461848514738),(1395,864787345521631296),(1396,105561237168192),(1397,8929088879434633240640),(1398,3800470679781707866150),(1399,864793943195304000),(1400,4722803382616336891921),(1401,32342344752912631104413710),(1402,9298028311794029101232),(1403,58033162144884815716155409),(1404,127008760971398),(1405,127008760971407),(1406,9335151513209392218258),(1407,1094503917571063974),(1408,1035933472713662528),(1409,1094503917638443174),(1410,101716570980494),(1411,134156727894237),(1412,85770296369245),(1413,32342566140869712064143377),(1414,12416573610),(1415,129205167136943),(1416,1053895094060965902),(1417,34760196392146287500435482),(1418,136905573728423),(1419,1135044011536875687),(1420,133047350132758),(1421,38689205305889432191344657),(1422,131947905556497),(1423,1134992874514653275),(1424,85221144526906),(1425,106115221553295),(1426,1116976276981891161),(1427,4169459600052776476686),(1428,3579064710501799034897),(1429,105565600006207),(1430,837755298839748666),(1431,1139543212648366256),(1432,4722875446807511826479),(1433,96217066496016),(1434,3579078226248483471389),(1435,1121502422637977753),(1436,864791193812328511),(1437,475416127915354378166262562848),(1438,100067235807295),(1439,100067235856447),(1440,138548934877277),(1441,76171477315285562806436023),(1442,106114617442457),(1443,100067235774527),(1444,136902151110816),(1445,1139547611231781052),(1446,33249260505578484384784401),(1447,8486321992267675230262),(1448,105565330817087),(1449,53198639723788536736989320),(1450,136902151102624),(1451,7969822190145161576583),(1452,117112015749264),(1453,102816082411659),(1454,1139543212648358064),(1455,1035933479626129471),(1456,1089995916206006442),(1457,869291496851112078),(1458,842261101517365390),(1459,4612194978517701885969),(1460,106115221553303),(1461,128655344214191),(1462,864791194482761756),(1463,1135012671428460607),(1464,8670811983991209574535),(1465,4464621031976145002543),(1466,1058470170803527855),(1467,73448811285109230820573243),(1468,864791193677455376),(1469,134705611301043),(1470,1139516821147680944),(1471,3578961118364051046432),(1472,8966135545502237212723),(1473,1121528814205984944),(1474,1139547607875936432),(1475,1139544862318485692),(1476,136905574121665),(1477,4538335941879778517017),(1478,8892285521561663324305),(1479,136904701657263),(1480,4722915986902954262575),(1481,1040455770481934478),(1482,139104060145757),(1483,9150404799260976144438),(1484,74959009283906837427200087),(1485,76171514204269011489194167),(1486,83571004612695),(1487,16644243545),(1488,10201538649),(1489,36573806464478319221088278),(1490,101167352111254),(1491,101167352111257),(1492,15637799054),(1493,9150287688078612643899),(1494,83569393999950),(1495,1053925882802675799),(1496,1089954680358510679),(1497,106114617385023),(1498,1135044011470176432),(1499,9150404786069051392062),(1500,4722915986902551609391),(1501,127555698098265),(1502,38689205188786497910079517),(1503,128658095595687),(1504,38689205188786497842970653),(1505,84122774093878),(1506,9334975844786243772557),(1507,14564303000),(1508,12953264273),(1509,562985691509030944),(1510,563012083009683516),(1511,4501537040870077489214),(1512,16107036758),(1513,4612194985665400274992),(1514,4058765635258407272490),(1515,4612235521360111566877),(1516,4058576456583313965070),(1517,4722659247085215547417),(1518,544988887132012576),(1519,508942495779250208),(1520,596758433233301061579059953696),(1521,129758144512204),(1522,4501487493027436552234),(1523,4501537040870950051902),(1524,4722884457307113709630),(1525,436899747296051263),(1526,14027415690),(1527,58032682556558299552669760),(1528,8596714223584733315110),(1529,100617126535310),(1530,6752188454795442470928),(1531,1135033558256771143),(1532,4501523517975896342554),(1533,101167352037537),(1534,133602945056915),(1535,73449327915567977048694848),(1536,4243161012353009967130),(1537,8486011236745285468177),(1538,4612194984014454849553),(1539,1094477526137757873),(1540,36876591447820373215297586),(1541,106115490054319),(1542,136902151209135),(1543,8670843516337842946223),(1544,138554573152451),(1545,4612194984015663161404),(1546,4612194984015327404061),(1547,133056142172327),(1548,1094478076094898346),(1549,1094477526137757831),(1550,9150269678078552408096),(1551,1139547061408858300),(1552,136903225057464),(1553,4612122915973982560281),(1554,1040432681274720431),(1555,127005942538390),(1556,127008761110662),(1557,127006546452650),(1558,4722911471757045719072),(1559,1135044011537268920),(1560,1135044011537260737),(1561,1058472918978617519),(1562,819743103312715800),(1563,824242304827080728),(1564,83570467921944),(1565,100617059246230),(1566,9335137996364001443984),(1567,76473745654669068887064752),(1568,36875595084923220812709917),(1569,128658296397871),(1570,1139547611231748280),(1571,486447588594638895),(1572,102266795712559),(1573,1139516821147631786),(1574,139104932995265),(1575,4243188036150669795353),(1576,128655343706227),(1577,1089997561647743031),(1578,4243030392569445408790),(1579,4501550554418611232830),(1580,702641815480746077),(1581,684626314707345437),(1582,106115489988753),(1583,549472143847866394),(1584,6309281903255759478822),(1585,136904701575361),(1586,7158165463547801428106),(1587,7449870383),(1588,11677851744),(1589,4722915986901813411887),(1590,6420043465481356312638),(1591,16241319991),(1592,579425455678879381446652977166),(1593,100066296184895),(1594,1099011913835569335),(1595,7158165463547868733606),(1596,132502896590993),(1597,463918595744325646),(1598,386275981462322009508013367344),(1599,96768768458887),(1600,720660613043437703),(1601,788217906056077447),(1602,38689205188786497910079505),(1603,8255332438),(1604,68725987057750),(1605,1058470714988478519),(1606,1117021915438833750),(1607,8389615702),(1608,1058442681200525451),(1609,563014832191529019),(1610,477901983808778872989948846166),(1611,56523739197617067829280831),(1612,5030513005691547397458282718429213),(1613,1121529913650503855),(1614,7449960534),(1615,562985691509096480),(1616,576527830432464955),(1617,8854874055127746600992),(1618,616563963369004242541617135702),(1619,376372460742116020445633765408),(1620,720662262310920334),(1621,9334890267596492234838),(1622,106114617417881),(1623,6973445756352601653280),(1624,6973306144764153167904),(1625,36557542862934839208544559011679879219),(1626,9150269674230261612576),(1627,1116976276243611680),(1628,74959009202832697212174392),(1629,4612235522460697346110),(1630,344406135492684748373637161955061278425120),(1632,8255094843),(1633,14027382918),(1634,3578961118364319481888),(1635,576525630872141883),(1636,601711703588734155495815700566),(1637,1053967119858139311),(1638,9334845231049925845078),(1639,576525630872182843),(1640,4169256928722756698144),(1641,3578961118364252373021),(1642,97318524026966),(1643,797233348761796687),(1644,8929043857183731269691),(1645,126451287154774),(1646,15704383574),(1648,9335174030111305908377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c3c38c8b1995 0x32fe37686750bca 0x180401c8457194d 0x331a22bc6190bca) (w 0x180430c85151956 0x1c0a655c6ed0cea 0x19d43188cab149a 0x180437686190a2a)) (q (w 0x5dc66681a2949b 0x19942608039044a 0x186422b85150cea 0x31bc27a86010dda) (w 0xe433284c1149a 0xe465385e50c02 0x115e30c85e50c02 0x199a28ac5090ccd))) (q (q (w 0x6e42ab4a4d824a 0x13046594ca7949a 0x145422b8ca70cca 0x5dc11286010c32) (w 0x19942608039034a 0x329c526855700d2 0x180430c851508ae 0x15ec09186669957)) (q (w 0x145422b8cab1967 0x6ec65e44578c32 0x115c11e86010072 0x13d2655c6ed0cea) (w 0xe46558c6f19ae 0x130430c85150bca 0x32ae32986650c02 0x145401c8cbf09e9)))) (q (q (q (w 0x180426080ff0c32 0x8f465581330cca 0x1bb433a865308ae 0x19d4329813319b2) (w 0x115c11e85150dda 0x201a655c6190c02 0x32e2403c5150072 0x119423486730e06)) (q (w 0x32e6376867509ba 0x1bb433a81330ca5 0x3282099c457047a 0x31bc0998cbd8976) (w 0x15ec1018cb90ce2 0x8f428a85e51956 0x4ce300861908ae 0x145623183f7177d))) (q (q (w 0x14543388c6f1041 0x137c0d381a5028a 0x19d42f280ff1952 0x329c65986010dda) (w 0x2934139855700d2 0x115c11e81330226 0xe43e740ff8c32 0x9ce08e86668267)) (q (w 0x137222bc4bf0cd9 0x142464c451588d2 0x317a3e7c619023a 0x32663388821839e) (w 0x3262653c0ff04b9 0x13043e78ca70a2a 0x90c33288790cce 0x179430080ff0b3a))))) (q (q (q (q (w 0x3fe30c86ed0cea 0x9f264cc7fd0c31 0x19ba653c509149a 0x155c0e08cab979e) (w 0x32ce33381ab194e 0xadc20489670cd9 0x32ac30084c10072 0xe431884531966)) (q (w 0x199c28486010982 0x32cc3e7859c9967 0x1bb433a87030e9a 0x199c32980ff0c32) (w 0x14623e7c6010cca 0x80c637857b06ae 0x155c65384f50402 0x6ec337841b0372))) (q (q (w 0x6ac284863108a6 0x130401c81ab18fa 0xada63ec5090cca 0x128e1ef87c10946) (w 0xd403e82211841 0x48c2ab857b00d2 0x19bc4e68113149a 0xdc431884530946)) (q (w 0x19c40e68980806b 0xe40998227131a 0x167443c82430982 0x199c3e78c7d006a) (w 0x186407f86530cca 0x1bb433a85e50c02 0x3fe51e8664806b 0x128e0b88b2f16d5)))) (q (q (q (w 0x1f3e33684bf1941 0x59c22282fb196d 0xa2c089882310f6 0xd437686750946) (w 0x4bc3788b9f10d6 0x199c28084a30516 0x19d401a87030ce6 0xd7a4c0c5e50dda)) (q (w 0x13fc24a4a4d825e 0x2e7c48c449588ca 0x96c2ce8a4d0af6 0x3fc2ce491986e2) (w 0xe44c08caa81ff 0xd438181b70cce 0x180433284c10ca6 0x31f62608be69303))) (q (q (w 0x194c3328ca78836 0x19bc38180390cce 0x140448c4cab837e 0x238248cc6730cce) (w 0xa2462e8113025e 0x260465586531232 0x18043768675006a 0xd0c1c4866691c3)) (q (w 0x26061ee8c449233 0x32ae2448c6f0cd6 0x331a5e8cc4d17a1 0x141410e8bd11956) (w 0x17943338c4d0cde 0x1bb433a803511c2 0x6c45e540358c02 0x64c0f382248ddb)))))) (q (q (q (q (q (w 0x238601c82c483cf 0x19bc3c883d11705 0x29e25e8c66b0c62 0xe40f34cab8736) (w 0x311e1698c4683cf 0x171c659c4290ca5 0xe438184f5196f 0x186427e84b5006a)) (q (w 0x19d265cc6750c02 0x22ca1a4c0390692 0x12ac4eb840b0612 0xec4318866f0f22) (w 0x13f425a84cc997f 0x2b042328c89048a 0x32dc1a48c6f1916 0x79a27ec5e50cea))) (q (q (w 0x19ba644c245096a 0x6ac663c1b1176a 0x13f433681791912 0x199c65c8cb70692) (w 0xd42e385e50c02 0x7a21a4c6190cea 0xe411244fd8072 0x13d265cc1cf1913)) (q (w 0x12d41144ccd98de 0x4ac013811099af 0xf2c43c82bd0046 0x336606683a30106) (w 0xe466fccb309e9 0x12d4671c0350b8e 0x19d433384fb0c02 0x2d22673c70319cb)))) (q (q (q (w 0x2f343378ce9838a 0x21e2675c66506e6 0x5845a448798256 0x1794244866b19b2) (w 0x21e4675866c99b3 0xd2466c860099d7 0x8f410e828699b3 0x21e466c8ceb19db)) (q (w 0x19d433383490c02 0x2dda66ccce519ce 0x16741238227039a 0x2dde25a80390256) (w 0x5dc0bc87f90cd9 0x13ec25a85c719ae 0x33b42f284890cd6 0x18046728cd916ee))) (q (q (w 0x199c1a48675006a 0xe45dc47f999ce 0x19bc20e8abe96ef 0x31bc43c8abf99d2) (w 0x2afa43cc6710266 0x21e4123859d0256 0x180467387f918de 0x19d401a85c70bca)) (q (w 0x142465043498692 0x330421384890ff3 0x21e62f286190cce 0x122455fc7f90ccd) (w 0x21e43004cd9884e 0x32da43cc0350b8e 0x338c3004ce5806a 0x339e333850919c7))))) (q (q (q (q (w 0x33ae01c819104ed 0x18643818cc119cd 0x103c1574ce78c02 0x24dc5c187c1064a) (w 0x79c0d581b10cde 0x117c645866d02f2 0x11a431881cd0f0e 0x17946458abc83cf)) (q (w 0x117c553866c88bf 0x179401c8ca103ce 0x199c2848ce50cd6 0x180401a85c70692) (w 0x117e6378cde83cf 0x1794300803903ce 0x199c28480350b8e 0x2a9e1d18abc83cf))) (q (q (w 0x12fc25d866d0ce2 0x21e43358ce703ce 0x79e30c83490c02 0xe6c1d18a790cd9) (w 0x1454200837f007e 0x21e633584691696 0x142401c8cd908be 0x90c2ce823d0cce)) (q (w 0x18640f38ce71982 0xd42e385e50c02 0x1c0c67141e78692 0x117e33386730a02) (w 0x11a466cc3dd1711 0xab444088bc99cb 0x315c33948818556 0x109c24486670072)))) (q (q (q (w 0x33b604a81da99cf 0x339c6268be70cdd 0x199c1a486010072 0x1794213848903ce) (w 0x180201ac0350b8e 0x33941a44ce79942 0xd4335845f03ce 0x19bc2828ce2806b)) (q (w 0x79c1a4845f189a 0xd463741e78cce 0x180466085e503ce 0x79e2048442806b) (w 0x4f61d1846d0279 0x30ea1a4c23d0265 0x25bc2bd845f815e 0x180412286670072))) (q (q (w 0x2afa671c0350ce6 0x1943914ce5896a 0x266c677c1111192 0x323457281cd03ae) (w 0x180433a84b50072 0x2f924cdc035015e 0x33c60eb8ae50736 0xb4c1b680cd19de)) (q (w 0x155c4cd866d02f2 0x33942478113024a 0xdcc4b7857b015e 0x171c65986530cca) (w 0x142401a803919c6 0x19d412284b50cce 0x269a247c6730c02 0x914338866506e6))))))) (q (q (q (q (q (q (w 0x19d424786010cce 0xe8c57c448f8ce6 0x338e12289a69337 0x2382184c3091719) (w 0x19d412286670a12 0x142439448e18c02 0x262c28488e6971b 0x19941b9895d0356)) (q (w 0x91425a86670a12 0x155a4c5c6010cea 0x2f6402e8ce5838e 0xe843914cf38356) (w 0x2bc4c18cef01b2 0x16742bd85570432 0x44c08e8123024a 0xd424786671316))) (q (q (w 0x33d60a58c769317 0x9e45e582010356 0x91428480390c62 0x19d433380350c02) (w 0x33dc37685c699ef 0x262c33786750c02 0x33e606c88569317 0x260c0fd86ff19dd)) (q (w 0x15ec2ab8219015e 0x262c0898123024a 0x91425a86670072 0xd424786010cea) (w 0x19d412288a88dff 0x85c67a48a98c02 0x33de67b85c69317 0x2a2c0fc80450f3d)))) (q (q (q (w 0x295c335479f82b2 0x22a6454861899f7 0x23845e8842714ad 0x199c28480391152) (w 0x1bfc338848f0c02 0x142454f861919ee 0x180433a82450cce 0x295a454c61919ee)) (q (w 0x1eec5bb48e18072 0x32a467c811097a3 0x33ea67bc0af00d2 0x18042848039197e) (w 0xd410c86670ce2 0x1eec652866a997f 0x32fc33683a916ee 0x12d433385090c62))) (q (q (w 0x329601a82190c02 0x65c113805b13f9 0x12d40d882278072 0x171c65b8ca5048a) (w 0x7f40e6814519ee 0x155c10c80af03f6 0x48c092859d0af6 0x1bfc4548113023a)) (q (w 0x18043188675091e 0x123e3338619006a 0x1bfe28487290c01 0x33d2251c1bb0945) (w 0x329631888a98376 0x201e3008201100d 0x123c2518ca50069 0x85c01a4ca58cde))))) (q (q (q (q (w 0x32fe3dd84f4996f 0x116c4cc81d7063d 0x33d6234845d0a32 0x315a67cc4790ce1) (w 0x13d267dc6730dfa 0x69c0368af9191a 0x106c2608cfb02b2 0x180401c86530cca)) (q (w 0x201c01a86670a12 0x33ee0558722900f 0x280628480391401 0x33f620b8601097e) (w 0x329430c880716d5 0x33043fc48078b8e 0x33fe37e86010ff3 0x323433884bb157d))) (q (q (w 0x33fc3cf871b0746 0x199c300863111e2 0x199a38dc0350b8e 0x12441c44cfd99fa) (w 0x1f3c0dc855704fa 0xe4318879f0356 0x105c33985090c02 0x19b467e80350cda)) (q (w 0x199c30c88070e36 0x339a248c5c7194a 0x1eec25d88f10a12 0x19ac30087550ce2) (w 0x145416684528e37 0x229a3e7c519188a 0x2fcc31880470296 0x11a458a8c76900f)))) (q (q (q (w 0x1c6c40383a7114f 0x1c6e65b80350c62 0x1c6c0ac8c9b1435 0x1c6e01a8667196e) (w 0x1d54403ca570ce1 0x19ac20b86010072 0xe465f866a91e3 0x18c447888a70c02)) (q (w 0x105c30084bf006a 0xd0c1c48556914f 0xaf2478c5190372 0xea404183cb004e) (w 0x564545879f11e2 0x1c6c3368cb7114e 0x18c42e38ca50922 0x18643338509006a))) (q (q (w 0x5c449e4491891e 0x142465786008e37 0x330462b48a78cce 0x109c33386010072) (w 0x1bf433984910cd6 0x18c4229888291e3 0x20ce18588329107 0x337a49ec4090099)) (q (w 0x11e425d86670a12 0xe4478893d0ce2 0x1244339818d0c02 0x229a478c619091e) (w 0x1bf43fc48a78362 0x199c3378601083a 0x1fe647884910c32 0x137c26e840d0279)))))) (q (q (q (q (q (w 0x8f4121859d08a6 0x18c40a9808304f6 0x6c428486010072 0x20e33780350746) (w 0x1fe404189ab0ce1 0xe4478866f083a 0x186433385090c02 0x20e3398491091e)) (q (w 0x199a09ec05d0ca5 0x108c30084bf1402 0x2afa478c66d0ff3 0x24f62118601097e) (w 0x29e41f982db03a1 0x2e34120801683a3 0x16d4334893d0412 0x19cc33381e30072))) (q (q (w 0xec430081790846 0x10046554209806a 0xf640a98441078a 0xf5c185844485b7) (w 0xd416d860087af 0x23c433682090356 0x108c01c80168413 0x8fc12081b102f2)) (q (w 0x19bc28483b1153e 0x16d4300803503c6 0x19b447882090cd2 0x124433386190106) (w 0x18046578b4a802f 0xe440384090a12 0x20e33585090c02 0x6ac104c3e1165d)))) (q (q (q (w 0x20e33584270106 0x90631882170f9d 0x8f4121859d197e 0x109c01a80390e52) (w 0x33d2478c601097e 0xd43008039058a 0xb1630084bf17a2 0x14ec338839d03a1)) (q (w 0x8fc2ce85130482 0x6b4162823d0486 0xeac25f817911e2 0x19ac21380830cda) (w 0xd430085b50cd2 0x20e21584c30a12 0x5dc25586dd07f9 0x6b63298cf3042e))) (q (q (w 0x6b20e8c5af09bd 0x1c645978a0908de 0xf5465986310812 0xb6a0d6c0350106) (w 0xd430087290356 0xea449f423f8cda 0x906121859d10f2 0xec40d6823f047a)) (q (w 0x199c28486010106 0x229c3374083806a 0x124430c80170106 0x1f3c40341ad891e) (w 0x85c5c682430b3a 0x142430080390c62 0x107433580350cce 0x8fe041866f0362))))) (q (q (q (q (w 0x27ac162c2c30791 0x137c44183db02a6 0xd6a16dc601006a 0x11bc4eb8153058a) (w 0x85c31884a50956 0xabc2298842858b 0xb6c20682c507b6 0x18c413d82430b3a)) (q (w 0x142401a86010072 0x6c437f42c58cce 0x6b4162823e85b7 0x5c041866f0362) (w 0x6b62488619091e 0x8fe30081b11961 0xfa162c039100d 0xeac16284691102))) (q (q (w 0x19bc20e86310cd6 0xec412082da858b 0x20c337823f058a 0x18043338509006a) (w 0x18642488017035a 0x3ac6774017891e 0x85401980c10132 0x6e40d34083815e)) (q (w 0x3643918157035b 0x2bc0348ca90222 0x114c0e382b6847f 0x18c4120c40909be) (w 0xb6e1e78b30858b 0xe40828c8d179d 0x1304162866f0ca6 0x10a441486010cca)))) (q (q (q (w 0xb1433783010b8e 0xb1433781b10ca6 0x8fc2e380830a12 0x1fe42e34491806a) (w 0x14ee41989bc8a27 0x114c33782bf0031 0x14cc26f853b0a4a 0xfc423c81490802)) (q (w 0xec431884f507e6 0x12fc0bc851305a6 0xe433984910cda 0x10a404185090c02) (w 0x1994329823f0b8e 0x48c2bd81250aae 0xd4089811d0b3a 0x1eec5f340198cce))) (q (q (w 0x1f3c30080390cd6 0x19bc31880350432 0xf6c1ab84aa857f 0x54c15f43db8432) (w 0x194c2148035058a 0x1e442008430857f 0x114c01484df079a 0xb4c405866b07b6)) (q (w 0xafc33683a902f2 0x8643e781fd0ce2 0x10a433280190982 0x194c041823f0b8e) (w 0x16742bd8557015e 0x44c08e8123024a 0xd43008631002e 0x5e24786190cce)))))))) (q (q (q (q (q (q (q (w 0x286a00cc24519ad 0x100462340838296 0xafe02e8bd8847f 0x5a162c3d10881) (w 0x5c4768035041e 0x1bec3da869487a3 0x123e10282788863 0x124635084210cbd)) (q (w 0x144e25884b30cf9 0x1642292cacd0c51 0x2bc433045af840a 0x1ccc2dac3950696) (w 0x12bc34046698f8e 0x11f424186ac8dbb 0x1bfe21488f88df7 0x179a334c1130cd1))) (q (q (w 0x6bc40e479191d6 0x14e60bd85388f6b 0x1562334c1270cd1 0x15941a5811311d6) (w 0x8da334c6690ace 0x4b433447f984c6 0x201e2118be88cd3 0x18743bd87570f99)) (q (w 0x7544d3868e8f9b 0x40c3e387cd0ff2 0x44c09385a1049e 0x19a434986910c3a) (w 0x1f361f085f08cd3 0xf84218817d0d7d 0x1332405c4ab13e2 0x17ca414c3730966)))) (q (q (q (w 0x1b72419c48b0906 0xacc36146dd8966 0x210e1f082c48d87 0x108434e83a30d49) (w 0x5f42ec4879884a 0x220621084290d4a 0x8e2441c17b0a79 0x23c60be88a784c6)) (q (w 0x169401d814f0dc1 0x109421084290b46 0x122c084859b09ea 0x11945eb493d84ce) (w 0x261432e49ab894a 0x26f6213841d0cb2 0x13d44d58ba90076 0x280612782670916))) (q (q (w 0x10a401d8ba91355 0x93c27a81091402 0x44c399848b04ce 0x26f249ec733127a) (w 0x2bc432a49ab8852 0x12cc09681130ab2 0x49c3348733127a 0x167a49ec6690442)) (q (w 0x152a4decb1f06fa 0x24f409685e315e2 0x49c3998113137a 0x220644088a6927b) (w 0x297c453c7c7072d 0x1ccc089893d025a 0x22c401d493d824e 0x1efc37388829403))))) (q (q (q (q (w 0x220e0ea87f88dcf 0x295e34c89850d4d 0x16a437384831401 0x8f412782390b36) (w 0x2d9c2b146e78e66 0x121c241868114ae 0x30ec01d89ab09ea 0x1ccc0898107137a)) (q (w 0x86408188830dce 0x2bc42a446e7825a 0x4b44de8c3b0b8a 0x44c3738269020e) (w 0x220c34046e78e66 0x1b9c25984af0206 0x280625c86848dcf 0x9a42ec4a578d5e))) (q (q (w 0x198c61d888109ea 0x1abc2418733020e 0x24f437381031106 0x1abc5008669024e) (w 0x24f437381031106 0x153a334c669024e 0xdf4399811315ee 0x4b431481270b2a)) (q (w 0x23c434546698cd2 0x19dc458803b12ca 0x1ccc09381030cae 0x19a42f4848b0ef6) (w 0x220625986768dcf 0x1b9e33486930dce 0x1a3c2e584831161 0x41c32b88831876)))) (q (q (q (w 0x1b9c39981270206 0x19a434988810cd2 0x41c61d85ca9103 0x1874373888104d2) (w 0xd2c2b246698cd2 0x19722dac5b5072a 0x1c32373c421082e 0x1c32440c5ab14ea)) (q (w 0x22041be86b114be 0x714421470d8b6a 0x155418085609107 0x1b7452b493d963a) (w 0x280621386588dbb 0x4bc3344a578852 0x29e61ee83c88cd3 0x1a3254fc20503d5))) (q (q (w 0x121c2f64abf89f2 0x22c45004af78916 0x2ae45664a0189ea 0x80c4424ab98076) (w 0x2c761818654959b 0x129419582cd06b5 0xd6c2554b1f894e 0xf9460882ae96cf)) (q (w 0x71c2224b8d87c2 0x2b3c2f84bd187c2 0x202451d856e97af 0x28ee42484f49013) (w 0xf542554bd98076 0x12ac196847497cf 0x15b223ac3d5124a 0x2fca5f4c57304d2)))))) (q (q (q (q (q (w 0x249c0d34bf38372 0x2a6c5a54c578296 0x12f43504a9b8a2a 0x329627a8c8d8972) (w 0x2e42655c0a1018d 0x28bc2d485a70972 0xc5c25c844e945f 0x20ae213882a889f)) (q (w 0x1a8a51aca350471 0x1ab2657c6a90812 0x8143744cb1931e 0x32fe10a81fa996f) (w 0x29b2660c4bd0d15 0x339e0ef800d030a 0x1102679c8110469 0x248267ac3e1038e))) (q (q (w 0x10344eb49218362 0xfc1d58cfd8536 0x2184622835507ba 0x197267fc4690442) (w 0x10a4424841d0812 0x196c403865e9a03 0x340e49e8398900f 0x444308ce10686)) (q (w 0x19fa682c4d303be 0x263c3534d07886a 0x1ad468384351a13 0x34146738409127a) (w 0x341601d8d010802 0x1894683c98f0c35 0x33fc4198d049a17 0x109c55386589a0b)))) (q (q (q (w 0x2182686c4291092 0x2182687c8e50686 0xa6c16f8d1193ae 0x23fc2348abd07fa) (w 0x186c4aa86209a27 0x34346898d0f0e92 0x2d2c47f822d06e2 0xdd429b4d0f88d2)) (q (w 0x166c32e89dd1a2b 0x10a4424841d0caa 0x19f425b88b09a2f 0x201c6528d198d02) (w 0x742403c8330076 0x156418181af106a 0x14dc4f841d18caa 0xe1416f83f9074e))) (q (q (w 0x137c26d83710662 0x22cc1a18a2e9a37 0xb5c1d382dd13e2 0x346c11683fd07f6) (w 0x34419880703a2 0x34146878d1703be 0x20cc68b8d0b0076 0x74601d8d051a1e)) (q (w 0xd0c25283e11a05 0x201e26988610442 0x23fc49583710a6d 0x345440545378226) (w 0x10a432a859b0442 0xafe0d782be9017 0x197a517c6550ab2 0x32344584d05931e))))) (q (q (q (q (w 0xafc4c785629a1f 0x342c01d8a2f1a0a 0x201c29b88331016 0x74411b823b02ee) (w 0x49c01d86690226 0x1a2a0e8c12d0206 0x344c660453792ca 0x33fc26d822d1162)) (q (w 0x254a403c67708d2 0x201c347880b8972 0x17a424584290cee 0x8ec0bb82be900f) (w 0x195c2ad8429100e 0x40c09681d10c3a 0xe4a0e8c03b0cd2 0xf8425583938686))) (q (q (w 0x188c18183750442 0x141430b854f0b2a 0x119457048078a12 0xf8462284a50d1e) (w 0x1a3453781cd0442 0x156c28381af00ba 0x4b4403861d0cae 0x44c39a81270206)) (q (w 0x138c270803b0cd2 0x33d20e8c1d109ca 0xdd4440480799c2 0x1ed42ac45b58b6a) (w 0x22062da86830bce 0x107432e4a2f8076 0x1e645174a6f8852 0x342e2da861a945f)))) (q (q (q (w 0x156a517c799145e 0x28bc30e87570d82 0xec0898127025a 0x263a0e8c1d10f32) (w 0x195432f87578906 0xd5c61e8d02945f 0x5840b384ab0686 0x1742a74d138432)) (q (w 0x6bc5524d158c2e 0x195c2ad84291a2f 0x51401d8d130c3a 0x58467084409a27) (w 0x18543118d1b87c2 0x1a3268ec5090a0a 0x18e430e85071a36 0x4b40fe8d131a3a))) (q (q (w 0x19a40898219020e 0x24842984d1383a2 0x100401d89f90302 0x1f046554d1b983e) (w 0x346c655cc3d0556 0x5440b2816102ce 0x8e460f8d01145e 0x7543df87990076)) (q (w 0x1962517c1fd03f6 0x346e2148427184e 0x9ea682cd050ca9 0x346268ec03b0d6a) (w 0x102468e4d0f9a1e 0x347661383a69a33 0x34146878d1907f6 0x28bc11e822d1a36))))))) (q (q (q (q (q (q (w 0xec0fd81d50df6 0xfee3cc8d0b0f32 0x195c34784291341 0xfec0ea86770d22) (w 0x41c096821503f6 0x19a408981270206 0x344c3cc81d10076 0xfee0e38b5c83a3)) (q (w 0x21242138a6f0cb2 0x240c2a04a2f8852 0x172a481c52f0a56 0x1cea682c61d04d2) (w 0x227a685c51704d2 0x12ac1a18357187a 0x1b3c0fe816102ce 0x189a61ecd050eea))) (q (q (w 0x34141a587c504d2 0x175449685ce8f8b 0x227a687c5c90b8a 0x5840b38cab0f8a) (w 0x7f46828c3d02ca 0x1efc0938107025a 0x19a40e886cf0eea 0xcd405041d18226)) (q (w 0xdcc33f40a18112 0xdcc2ac46698d56 0x12bc33847c58ace 0xc0c09380fe913f) (w 0x74408986530aae 0xd961b284f481ff 0x74407f85090c31 0x30f631c8ce081ff)))) (q (q (q (w 0x3fe0e880ff0ccd 0x3fa0e8c7b50d21 0x9a430c40ff825a 0x93c4c24cab8b8e) (w 0x18442c9860b0c0e 0x10a447c860299c3 0x176c2ff86110916 0x49c4de894c9a27)) (q (w 0x109c53786630cb2 0x22c24dec1130852 0x1b4432a8685096a 0x152c52d85f69a33) (w 0x26f64de8d190916 0x12d452dc42912a5 0x26f434986570bd2 0x26f600b87331a26))) (q (q (w 0x49c2c98a3d0c05 0x17fc2a68303147b 0x166a68cc1130c0a 0x155409381af1782) (w 0x2a442cf4d1f8852 0x122c0d784f50982 0x2a4436885589523 0x2f02548c5bd0916)) (q (w 0x2a442a58591035e 0x346468f85bd024e 0x3fc2de86f3002e 0x156c0d78a929523) (w 0x3fc2de8d191522 0x2a4e1598aa29523 0x1c6445983cd0d12 0x4cc3474aa38812))))) (q (q (q (q (w 0xbec63d8689154e 0x344384868b1546 0x1740d782430cee 0x17a42ad868d0b42) (w 0x142428381270cae 0x2a4427184e50e62 0x5c37985bd137a 0xdf44d5470981fe)) (q (w 0x1cc621486630b36 0x1b0a4d5c3d70d91 0x4b438449bd8736 0x22040e8855a8e13) (w 0x179a0e8c113024e 0x1d4c093859114aa 0x1bcc2de81d10bd2 0x1c243cc80ff002e))) (q (q (w 0x333c30d41d1825a 0x1892384c5f90f52 0x2206232846910ba 0xe4c49b8b4d0c3d) (w 0x165439a83751102 0x188c30b8303024e 0x139439987990a0a 0x44c2a7870909c2)) (q (w 0x1d2430e80170b7a 0x3fc0e885f90bba 0x44c51e41d1825a 0x3fc2a685ff0606) (w 0x924126820c8727 0x3382106c27b04fa 0x18441be824f14a6 0x4b41c942498b26)))) (q (q (q (w 0x13bc2758ae0849b 0xd5414d803e8727 0x1c2628c84690f9e 0x347a39ac3430711) (w 0x2a942cd47cf825a 0x1ca639482430a8e 0x90c440c0d118bd 0x1ca40d785470ab2)) (q (w 0x7f40fd8145039a 0x1f3c0898127020e 0x1bcc0e8824d0432 0x832394c0ff0b7a) (w 0x19e42db8559035e 0x1ca426081270b3e 0x12340f181130172 0x16f437981d1049a))) (q (q (w 0x345a126c12d01fe 0x156c2148679828a 0x41c096865703fa 0x1bcc2de8219049a) (w 0x1a12126c1d101fe 0x54c50d4729896a 0x28f61a58a548f9f 0x1b42548c6f509e9)) (q (w 0x79c2d24aa388fa 0x295432a4aa58b4e 0x19841a581270b36 0x4b42da860294ab) (w 0x1562570c113024e 0x28f62b28547147a 0xc0c3878bc10b55 0x2b8452a8127147a)))))) (q (q (q (q (q (w 0x3fc3798017049a 0x16d42ac470f825a 0x6bc0968113024e 0x3fc00b85bd0e1e) (w 0x10a436845b5849a 0x147c30286570cee 0x1bcc2de824d0b6a 0x19e42ad424d81fe)) (q (w 0x41c096865703fa 0x13943cc85090432 0x3fc37985bd049a 0x2c6c2a7424d83a2) (w 0x4b430b85950c36 0x93430e8113024e 0x19e660b8a1a8b6b 0xff40f382b714fd))) (q (q (w 0x5e4310470f8812 0x65c0bb81ab0e1e 0x153c0a2805d0332 0x41c096861703fa) (w 0x1e6428282190c46 0x17e42da84e50e66 0x16f40e8824d0c3a 0x148207fc0ff0de6)) (q (w 0x75460d84630ed6 0x9362458a6683a3 0x31d22dac153129d 0x28f62348519087a) (w 0x295614d82950785 0x29fe28c83551535 0x12ac1ab86c90875 0x198a21dc3d5124a)))) (q (q (q (w 0x1cc62cd8731049e 0x1f403b82e91719 0x12ac253816d08d6 0x306c290846295c3) (w 0x12dc3404b1b83aa 0x24ba5a6cc8d0cfa 0x2e3606480c1065e 0x2f0611b85cd0e21)) (q (w 0x245c0fe801d1719 0xe8c3e149178162 0x23ac2fb4c178d7e 0xabc1ef84aa98bf) (w 0xf842554c8d93ae 0x2a1c45c890299c3 0x3c0088297152a 0xa6c0058299052a))) (q (q (w 0x14c4eb80ca9207 0x345e04c80f90066 0x22d268cc09b055d 0x275c25584a707ca) (w 0x59c50d48b58432 0x311268fc4ab0a32 0x7f40f08d2182ce 0x14407c80bf03f6)) (q (w 0x86468f83a10026 0x59406040518702 0x14404c80ab03fa 0x7860b281fc80a3) (w 0x1ca2028c21900a1 0x203c35147298982 0x197c11085189a47 0x349625984b90cc6))))) (q (q (q (q (w 0x349e355892b0d4d 0x27b2694c1d5197d 0xd941cb49ed842a 0x34ae14d8be286cb) (w 0x32da696c34313fd 0x2ac2314cb78a06 0x1e6427a4d2f83f6 0x1a344ba855a9a63)) (q (w 0x18e40d581b1035e 0x34d61d18c289a67 0xf1269bc4c10ced 0x137a69cc17102c6) (w 0x245c28b4d3b8636 0x34f63df80db01c6 0x2bcc2e88d1d008d 0x1d6c68580610a92))) (q (q (w 0x75469e811100b6 0x1efc0fd85c50b92 0x16f43678775015e 0x9a4533475b8076) (w 0x25f269ec4291a3b 0x2ad40884d3f823a 0x167a6a0c0db0b9a 0x19f46a08d439a7e)) (q (w 0x9a42848d3d0962 0x24ea6a2c68500b6 0x2b4c6a24d4793aa 0xcc0604d458c06) (w 0x35166a286549a93 0x13d26a5c1470db1 0x10a4134850915a6 0x353607f875b0caa)))) (q (q (q (w 0x36c6a08aa91781 0x167a6a7c3a30c6a 0x31ec33d8d4f12fa 0x9a428481250606) (w 0x1945e0497d8d0a 0x353e31a80db1a82 0x19f44be85591a86 0x180c34286dd0962)) (q (w 0x353413485090cca 0x3fc3ad8d450caa 0x1c0c69e865492fb 0x351613489529a87) (w 0x173408880ad0f5d 0x1cc26a6cb6501b6 0x17fc6a6859b023a 0x1cc613484291092))) (q (q (w 0x16c39882690499 0x13c05f80f6849b 0x8e40c28d5193e2 0x354e5b280db19de) (w 0x354c6aacd3f0b39 0x142453384890cd6 0x33bc05687229aa7 0x354c6aa80db0b9a)) (q (w 0x934329805d0aae 0x2d9439882690a12 0x254c33a424d80b6 0x1cc41348509049a) (w 0x35445e1424d80b6 0x16426a8c0db0222 0x299c57b8d511a7e 0x1742a585f70a12))))))))) (q (q (q (q (q (q (q (q (w 0x9a412685e50bc6 0x176a126c05b0e62 0x1cc4126801712a6 0x3fc3ad82690a12) (w 0x28e42cd424d80b6 0x198c3308d4d0696 0x28e621488490ca6 0x347269fc26909e9)) (q (w 0x16c51c8d518e06 0x355e45885fe9aa7 0x142412687031aa6 0x93607f875b04d2) (w 0x4446a9c0ad0e71 0x17365b280db0b9a 0xe541a182210191 0x42c0718739005e))) (q (q (w 0x16b408e8b410a12 0x4440c08d529ab3 0x1ac26a9cb650472 0x4746a98d59185a) (w 0x159c2e68b410b5a 0x1a945b2866300ba 0x12cc25e86750c22 0x1d6c284805b049a)) (q (w 0x3472126c97d01fe 0x36c51a4d5b8966 0x356c2458d551abb 0x2f026aac2690a12) (w 0x357e06d8111015a 0x10ea6aac7311aa9 0x29bc6b0c6590442 0x6542148d639092)))) (q (q (q (w 0x3554086823902ee 0x356a6aac2691056 0x10a46ae4d658852 0x4741064d678bc6) (w 0x142405c8d670b22 0x16c42f5848d04d2 0x16c60868a34841b 0x356a106cd550419)) (q (w 0x23ea2f5c7031472 0x197a51ac3a31552 0xd2c1028a350f96 0x18b42f186590cc2) (w 0x10a421388490ca6 0x8e427a87030a12 0x1c0c2f5810d046e 0x9a428484b3041a))) (q (q (w 0x9344be80ff0eb6 0x142425e8d44841b 0x297c1b245eb8852 0x354c2d6811d1ab2) (w 0x9a42848b650b9a 0x17ac35284290916 0x16c433a85f70cc6 0xd96331842904d2)) (q (w 0x16b22d8cd3d0cc5 0x17ae2848b41121e 0x28d452f8c7b0d39 0x2f0411b823900ca) (w 0x25242f580db0b9a 0x16c425e86dd0d4a 0x198c1b286b10696 0x83433a85f70916))))) (q (q (q (q (w 0x9344be80ff0eb6 0x122c2598d56841b 0x83400b85db0c22 0x1d6c134850912fa) (w 0x4745bf420d81fe 0xd9667f8b4a849b 0xefa2d8cb4d1a79 0x19ec1d3814718c2)) (q (w 0x1e22e6c42904d2 0x103426f8acb05da 0x17344f8835713ae 0x18d40718771005e) (w 0x173602d805d0ab2 0x8e408881811569 0x16c1b285b10b9a 0x73450845b195a6))) (q (q (w 0x167c06d82370222 0x1a0c1028b7f023a 0x1d6c1348ad30b62 0x16c602d865501fe) (w 0x2d2c28a82eb1a21 0x18d469e8b4d08d2 0x17ae11089728b9b 0x35040ef82370ee2)) (q (w 0x352403747cb96ca 0x604004808b0442 0x43c11b823903be 0x17341b287cb021a) (w 0x35742cf45cd95a6 0x1a0c1028b7f023a 0x10a42f385b10b9a 0x3fc3ad82690caa)))) (q (q (q (w 0x47409285468b63 0x14244248ca48b9b 0x17ac3d747cb84d2 0x13d45b284291a9a) (w 0x36c2f5497d8302 0x25f22f5c0ad0222 0x2d942f5852f0972 0x1aec4f845eb8302)) (q (w 0x18b432c88b309be 0x10a42138a6f1a02 0x2c008852e92fb 0x16c4be81949423) (w 0x9a428487cb0bd6 0xd944f18c6f02ee 0x17ae07f875b0b62 0x1a8c2d282050499))) (q (q (w 0x9a428480db12aa 0x212469f4a399092 0x12f454f86a2956b 0x16c08880a3156a) (w 0x5dc0ca82690a12 0x28e411b8239039a 0x30a51cc2691092 0x3b41c280310656)) (q (w 0x115426d84dd05d6 0x36c07183bf0a42 0x8d411c8a6d0216 0x18b469d865881db) (w 0x2a7e21484271a02 0x3534102824d0b35 0x2dcc2984ab58cc2 0xfe429584010812)))))) (q (q (q (q (q (w 0xa5414b864d1172 0x2d946af829b0016 0xe144e380c29683 0xfdc29084df0062) (w 0x2bf4231846d0142 0x3b40c0810b0466 0x14f4413824c8143 0x8dc08880ad11f6)) (q (w 0x9a45b28b410142 0x1c0c51c80ed0302 0x3fc3ad85b10bd6 0x13741fb8b06904f) (w 0x209441348fb89b6 0x28e40768177153e 0x3fc3ad85b104d2 0x16a2413c5eb0e06))) (q (q (w 0x81468e84b9049a 0x9a428480db1962 0x2b44c7852e849b 0x2ad4214824d0222) (w 0x604134850916ca 0x93638187cb13c6 0x16c60f8d010329 0x209c4f18177049a)) (q (w 0x3fc3ad82690bd6 0x20cc4c7424d8b62 0x9a428483650be6 0x178c21485e50b62) (w 0x17ae07f875b049a 0x178c3e5c42912a9 0x36c07080a0904f 0x28441281108143)))) (q (q (q (w 0x3b40bb81811786 0x17ca412c5e30852 0x209c2f788251342 0x10a42f587030bea) (w 0x14242d8824d0bc6 0x93607f875b04d2 0x11a45a5840d1a21 0x1024490860a8b63)) (q (w 0x17ae21485090802 0x2a442d8898f0c19 0x176c24582690a12 0x2a42412c4290c06) (w 0x17fa413c5ff0852 0x26f45f145eb8bd6 0x137c18d83810c0e 0x142448184290bd6))) (q (q (w 0x176c24585ff04d2 0xe0425c860c8703 0x4742c988271a7a 0x2094307820516fe) (w 0x122c2ff86031206 0x83412680170bb6 0x3fc3ad82690a12 0x120c6138698841b)) (q (w 0x19aa126c0af0432 0x7443dd824d184e 0x93610c87bf015e 0x109c53784750cb1) (w 0x14841df43818852 0xe0427a4475922e 0x2bc0e881fb0dba 0x142410c87bf049a))))) (q (q (q (q (w 0x2abc08841d184d2 0x212468e43818472 0x1bec67c86728bd7 0x2bc10a8d1a904b) (w 0x9a428484f5104f 0x245e0578d290dba 0x7440578d29104a 0x9345a684f483a3)) (q (w 0x744134850906ca 0x74607f875b1092 0x118c1d5815d0a41 0x8dc3b589bd81c2) (w 0x17aa3b5c1d510de 0x2bc3b58a39969a 0x2bc0e8876b104a 0x11d20e8c0ff0eb6))) (q (q (w 0x1efc06d80e30466 0xe0423ac0af03f6 0x2bc0e88215104e 0x74607f875b04d2) (w 0x14242c9811d0491 0x2bc613424984d2 0x181c413c2190703 0x3fc3ad8d3d090e)) (q (w 0x74437a85ff002e 0x1d8427a4aaf841a 0x9a42848aaf156b 0x1bd407f875b0852) (w 0x2abe10681d10bfe 0x183453fc70914fd 0x864548848315fb 0x11c0884b41956a)))) (q (q (q (w 0x24044c1873f01b2 0x181c124860d0746 0x86437f84870906 0x17fc05782690a12) (w 0x12cc55a86030c22 0x180c13485090c22 0x2bf2124c5ff0852 0x180c10c8d3d0972)) (q (w 0x2dce69e85fe8dff 0x318606c83a10e7d 0x31842c98b2d121d 0x442487c6030a12) (w 0x260c0a2890f156e 0x10a4057826903fa 0x12e430682150bfe 0x1bfc307834b16e6))) (q (q (w 0x1bfe12485ff0c06 0x1d84241821915f9 0x5c55782490dfe 0x3fc3ad820d03a2) (w 0x8361108ce083a3 0x12124c40b1141 0xbec18582af0646 0x1624c83cd088a)) (q (w 0x197433f848b12c9 0x14242f8869f0cde 0x155a191c1b104d2 0x1bfe2458c6f1992) (w 0xc8e0d58bb50645 0x144c34284bd0d49 0x2d3466685f09143 0x18c44038556921f))))))) (q (q (q (q (q (q (w 0x20cc5a68a3a955f 0xc8c1b2890f155e 0x6bc0d882690a12 0x74407f875b1092) (w 0x243e2848bb68647 0x22842f5c7030bd5 0x223e447869e955f 0x11b417d88d909b9)) (q (w 0xf5c1ec82af088a 0x7346a5867b11b3 0x15641a5879719e6 0x2d3428486350d06) (w 0x352c46c8694956f 0xd2c3cb8cf3039a 0x12f432186a30abe 0x23665a68509156e))) (q (q (w 0x19b250fca1f0bcd 0x287c46c8665097a 0x6ac55785eb111e 0x3fc3ad81af0362) (w 0x212419187031522 0x1d6c0e882690a12 0x122c361432381fe 0x17c44a9866e8bd7)) (q (w 0x6c4134850914de 0x8e41fb80288d87 0x4341ea8b8307ae 0x1cc431685550cb2) (w 0x5d2398c429084e 0x26aa0afc00b02be 0x2bdc2a5888f87aa 0x6ac68e86ff1066)))) (q (q (q (w 0x299a46cc6c3035e 0x1cc446c85e50dfe 0x6bc0d582690d86 0x1aac259867e8d87) (w 0x26ae4eb820c91b3 0x2abe31a85590492 0xf84019815f0589 0x12cc2b3888f0442)) (q (w 0x1b0c36e88d9155e 0x57e0d781b10356 0x29bc361c8d909e9 0x1c0c0d882690a12) (w 0x2ade1ec86c8911f 0x119c13ac2750ebd 0xf5c55b865f1586 0x155432c83730696))) (q (q (w 0x109c32986630cc2 0x223c0d785090852 0x350c487875f8356 0x47446e490f84d2) (w 0x15646a7834b0b3e 0x142434286650d06 0x2ade1eb8ab69587 0x11041fb80e108c5)) (q (w 0x7341e68235046e 0x2adc34e8d4b0932 0x159c35882050696 0x2b0c25986750bee) (w 0x1c0c447890f0dba 0x6bc0d5850902be 0xc8c07f875b03a2 0x19fc40586a682bf))))) (q (q (q (q (w 0xd944be85f10cde 0x29bc68e42098412 0x2b4032811086cb 0x2844bc81810a62) (w 0xd9425c86a701da 0x82438188470cfe 0x142413481ab0362 0x2b2c1728d2a8143)) (q (w 0x1024165820989be 0x284172cb2f03ce 0x6ac07f875b02be 0x2b2a050c32303a2) (w 0x2cbc0f384090596 0x1bfc6b2861102bf 0x17f430585ff0c06 0x6ac19180a10bb6))) (q (q (w 0x1d6c0e881af0362 0x93427a40a181fe 0x34a44da86a68597 0x29bc305866f11b2) (w 0x2bc0d882690a12 0x1bec5a68a668647 0x19cc50286709017 0x2ed440586650cea)) (q (w 0x2bc0d585090ed6 0x1bd45da8ab49017 0x9a428488491016 0x74405083230356) (w 0xb2a405c0ff0eb6 0x1b7413485090e62 0xe52165c0af1a52 0xdcc233834b04ea)))) (q (q (q (w 0x1954331865f0cc2 0x9d628484290ca6 0x1b74134850909ea 0xb2c41280af1a52) (w 0x6ac05781af1a52 0x129c19a80c48597 0x1cc610c89d7191a 0x92421484b3156a)) (q (w 0x15342ff86030c22 0xc8c40582cb0bfa 0x6ac1348509015e 0x3fc3ad81d1035e) (w 0x1d5c35342cb8142 0x182c337867f1a52 0x2bc0d8826914de 0x4c0718cee8647))) (q (q (w 0x155c65f83a103a6 0x1bea405c0af0c62 0x1dac4058a39049a 0x2d02126c0af035e) (w 0x212412680170dea 0x74405082cb04d2 0xb9407f85090eb6 0x142405082cb0646)) (q (w 0x7440d580ff0eb6 0x74610282768143 0x93659883cd13c9 0xc041268343098d) (w 0x9a428484b30caa 0x3212126c8d90eb6 0x322165c2690a12 0xcc1108ae1021e)))))) (q (q (q (q (q (w 0x1aec68b80128647 0x1dc03f806100ca 0x275c02980330442 0x2fc35d80f8898f) (w 0x31ec02d811100f2 0x131c0b686c90d3a 0xc8c1ab89d700a6 0x14e33180db0066)) (q (w 0x159c0298bbd0b59 0xc043528c110596 0x9343428663097a 0x14241b288d90dba) (w 0x1e63ad823d04d2 0x1e433288f90ce9 0x1d6c53782690a12 0x1e40d886c280f3))) (q (q (w 0x1d6c134850914de 0x109c6b0884880f3 0x9a428484f50852 0x9365de859e817f) (w 0x71c2ac81251571 0xf8410682c50686 0x12cc31a85090442 0xb2c2b34323847a)) (q (w 0x14c17d8bd08d87 0x1b0c13186510cea 0xc8c34284bd0d4a 0x1d6c13480bf0dba) (w 0x131c1064053847a 0x1d6a191c65101b6 0x2abc28940bf817e 0xc8c13144c78966)))) (q (q (q (w 0x6bc05f84c70ace 0x1d6c03c80530356 0x1e62d785aa80a7 0x2fe2f382050d05) (w 0xc8e2f182050cc1 0x12cc263c0bf04ed 0x1b0e13485af8a12 0xe8c170822d15c9)) (q (w 0xd2c24c86a50a1a 0x1a1435884bd040a 0x1b7436186750bee 0x1424447836511b2) (w 0xc8c13b450d847a 0x13d413485090852 0x1b0e11e82690a12 0x1ac22d7c23d0b5d))) (q (q (w 0x1b0c2d785f703a2 0x16be11e82690a12 0x32a361c75f1091 0x1b0c27a46fb8136) (w 0x1d7e13485091a86 0x9241a580050cf5 0x1a0c05f8559156e 0x195433285b70c66)) (q (w 0x12cc25785131292 0x14243af84eb0dba 0x3472002c1ab035e 0x1f1a289c6850d86) (w 0xfdc294823b01b6 0xbec18582af12c6 0x7341e68441088a 0x92434e8d4b0932))))) (q (q (q (q (w 0x1b7425e86a5156e 0x159c102834b0a26 0x17dc34286510d62 0x6ac0d780050cea) (w 0x1424029850d0b5e 0x1605080ff0eb6 0xd5c5e686c90bdd 0x2bdc2f883dd13e2)) (q (w 0x14e38188330916 0xf744f883570d91 0x12245e6866b0cda 0x14c33785e518de) (w 0x14e11e83730e06 0x1792185c74f0ce9 0x143657b866b0912 0x104c17382ef00fd))) (q (q (w 0x33d401981c70876 0x1bfa289c54b0442 0x494289848b19ca 0x1434381823d130a) (w 0x2b4c185837300a6 0x3fc3ad8269000a 0x344c00b40058142 0x1d6c1348509000a)) (q (w 0x1424126400581fe 0x27da126c26900a7 0x144e2cd8d25023a 0x294c08e892b0b51) (w 0x130c13485091a4e 0x24c42d345af8972 0x16bc1a188e5023a 0x144e1b285090a26)))) (q (q (q (w 0x11a455e8cfd09b1 0xdd42d285a90b5e 0x12f425c851306e2 0x96411e824d06ca) (w 0x142403c8276849b 0x1e61348509177a 0x93612c823d049a 0x14e12c823d00a5)) (q (w 0x884622898f0b51 0x14242cd842907c2 0x8321b2c25904d2 0x4741ba88e50686) (w 0x14e134805306ca 0x14c12c823d00f1 0x14e07f875b049a 0x14241a1892b1a11))) (q (q (w 0x4741348509072a 0x1e6375867f0b4e 0x29bc03c848f0d51 0x14242f885a7023a) (w 0x30fa03cc1b104d2 0x6ac126c3e10442 0x166c19187dc86cb 0x2fc3ee45138a12)) (q (w 0x8f413485090b3e 0xbec29445af84b2 0x299c25e8aa50a53 0x2d7415985a28b6f) (w 0x12f41b085a50676 0x16ac1a585b71162 0x10a40d581b10a12 0x162289c2690a26)))))))) (q (q (q (q (q (q (w 0x110c03f807d007a 0xd2c2b2803311ce 0x4741ba83950a12 0x6bc28485af0a26) (w 0xf611e82590356 0xf42ce874d0fb9 0x964029807906ca 0x3fc3ad82690a12)) (q (w 0x17ac303403d847a 0x183455e8aa70736 0x180c2ed86f50972 0x9a428484f50852) (w 0x74430740538852 0x8f4134850900a6 0x2712029c5ff0bb6 0x79a02cc593165a))) (q (q (w 0x1e653386f50a52 0x2d7419d82b30c0d 0x1e445886f506c2 0x182c126860f0696) (w 0x10a402981ab0362 0xf400b85ff0c06 0x3fc3ad82690a12 0x129201ec0050142)) (q (w 0x14e234822107ba 0x14c419407998de 0x143438180790bca 0x1d6a002c005007a) (w 0xf600280ff122e 0x8540fe81651719 0xf412c80af197e 0xf600280a101fe)))) (q (q (q (w 0x17fc2148d5b0c05 0x144086807680a7 0x22d40b08033178a 0x8f4165854d04ba) (w 0x1d6c02986110bfa 0x2bc10c81fd01fe 0x1460508005007a 0x182c2a687970e61)) (q (w 0x1440d581b1035e 0x14c30880af0bfa 0xf407f875b000a 0x3ac464801280a3) (w 0xcc0fd80c10116 0x153402c82150742 0x2bc2fe823d0596 0x1f0468c40598c06))) (q (q (w 0xcc4f6825d0182 0x182c2a68797042a 0x1640d581b1035e 0x1844028860f0696) (w 0x5c2fe80af00a6 0x28407f875b007a 0x120c34c403d800a 0x309c028c7bb0cd6)) (q (w 0x8640fd81d500a7 0x238c37e4059815e 0xf400280af00b2 0x864613860680b3) (w 0x2bc00b8761090e 0x16002803d00b2 0xf61aa809b0189 0x16621484271ac5))))) (q (q (q (q (w 0x1d6c134850909ea 0x1e6002872901fe 0x26e122850904ed 0x13f412483d71701) (w 0x9d40c885550746 0x196404d81ab035e 0x18b42f186630646 0x10a4213884914de)) (q (w 0x1ca46a840a184d2 0x74618b84508323 0x1ca427a42cb839e 0x1e4050819086cb) (w 0x1e607f875b000a 0x136c0c8c46510b9 0x340432a85e30cbe 0x144e27584291a1a))) (q (q (w 0x3fc294cd1d0eb5 0x18d42d886808b5f 0x16bc26084bb0dea 0x5c07f875b0a26) (w 0x144e03c80050446 0xc8c26d834b10d5 0x14242148d010cc2 0xdc413545af9a3a)) (q (w 0x9ae1a585091262 0x156413582410cfd 0x2dfc08e81250b3e 0x90631a865504d2) (w 0x6ac0d8815f0cfd 0x1a0c05f824102bf 0x16bc26086f50c6a 0x3fc3ad80790a26)))) (q (q (q (w 0x1e60028223002e 0x2124537843b0cb1 0xd9410c8429084e 0x3fc3ad82690a12) (w 0x309a05fc079000a 0x26e057809b0402 0xe8c11281cd15c9 0x91404d8275031e)) (q (w 0x109c42486630cb2 0x26e39482690852 0x142405f872909ea 0x1407f875b04d2) (w 0xc0416d40bf80f2 0x22cc1ed8aca831f 0x196426d8a9f106e 0x34044248a6f0c5a))) (q (q (w 0x3474112c429084e 0x12ec53f868084d7 0x9ae10c826b0982 0x9d60c781530cf5) (w 0x19fc4c881650191 0x90410081fd04ea 0x57c34186550a12 0x347426086f50c6a)) (q (w 0x2fc057822504d6 0x5c07f875b00f2 0x28203cc0050446 0x1ca427a80590136) (w 0x3fc3ad82690a12 0x33ac27e4059800a 0x17aa04dc205039e 0x119422540a18736)))))) (q (q (q (q (w 0x282432f80bf8736 0xf54459804d020a 0x212468084eb0446 0x109c32c862d14de) (w 0x26c2f1404d8852 0x58432f81691436 0x88c08283a316ba 0x29bc4248d01047a)) (q (w 0x198421484270cb2 0x14242148655009a 0x19ea026c223002e 0x2af4553839b0bd6) (w 0x1bd432a85e70d02 0x1d6c29484c10976 0x3484340409b8446 0x34fc0fe84c10976))) (q (q (w 0x142404d80af0432 0x13411180170eb6 0x33b422e409b8eb6 0xdfc12e415f88b6) (w 0xadc157846d1046 0x156434084090492 0x12ec37a86350cfe 0x6c40d78d1d0982)) (q (w 0x1d6c02682230356 0x3fc002807900b2 0x90613484c6844b 0x31422a80f31045) (w 0x854057898303f6 0x10244c881050482 0xe8469a40f3847a 0xe8c08284d302be)))) (q (w 0x3cc33f818f0cf6 0x1bd432a86830d02 0x89468e84c10976 0x1e402c804d0136) (w 0x88c07f875b0a12 0x4d800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,7084333434758779904058),(10,119309226336310),(11,12886425686),(12,562985691508981786),(20,1044962122311205058),(26,12483739734),(27,954875284208885897),(28,516155),(29,11677450286),(30,75263491412736369298186390),(31,134156727894228),(34,96768768655499),(35,129207784038539),(37,4353895520541424082966),(38,7084333434760189452353),(40,16242229367),(41,1089972277175566455),(42,56523739179593322934091839),(51,792729752825897095),(65,1089973376754573487),(80,68610599010745017442951215),(94,26597548735744645909323783),(95,74055081822709534530691159),(118,626471110792760502010502185113),(127,105564794527897),(130,1062978719843827886),(153,517946946456313882),(158,47282154250255),(159,11289920815357093109778),(160,194621209395299),(161,1747451634491162658),(164,194621209362531),(175,1099011914909302966),(193,139101174431901),(197,4722875442959758254112),(200,606627495841284146276619214903),(214,96218408689806),(217,356560887527264672317203333134),(232,36876591447815424607707186),(240,101167351906441),(243,1139543212648169648),(260,9335115480015736209596),(262,136905372663961),(275,26587602579229482468186951385163882534),(276,549472143847800858),(287,8744238626131537256495),(292,1085496716571312273),(294,9335174030108084535449),(306,4464634536725028732953),(310,4464580493529500287001),(313,47283362340893),(336,1139516821147566234),(347,132506990485680),(349,15436677319),(350,13423403142),(351,4058639516323945988113),(354,76171514199765411928932528),(357,302093037140503958386337341495),(362,4464621029226359283768),(363,13691871370),(368,1135039063265132714),(370,1139543212648005808),(388,1085484072456175761),(389,138550679928951),(393,2028466291749516060052333485178886),(394,1094504467595583690),(396,36876296263881448235851818),(397,8966180598543021744322),(398,16242082003),(399,14228807826),(400,16242073746),(401,1116992768381034553),(418,8966176081197418266670),(419,122408203798455938494070850),(420,851243555451494426),(423,4722915982504236662839),(430,16644776088),(431,106114684551321),(438,414381198463688730),(444,14564352151),(445,4612185971318447603792),(448,127005942538393),(451,16913244316),(452,508960090112655377),(457,4280162600086766542898),(463,129204361674891),(464,12282175623),(466,68613440138143526198296711),(467,16242229475),(468,16242262243),(469,15705358563),(471,1085473625686147217),(475,846779546229465235),(477,7084391993652456505407),(478,72846377854976078946623630),(479,129207784259722),(488,102265319989334),(489,102816552321087),(491,1085494517279621265),(499,3800425643785434161174),(501,21270183535852147602737922894746837074),(503,8375371309099063795754),(506,517963990832963654),(509,1139543212648358033),(514,508960090112598033),(515,562985691509096496),(536,131957100691567),(542,14564352146),(543,1121528814205796553),(551,4353954082180255375410),(553,1139532215182966941),(555,128651115544635),(559,12282355865),(561,133605830836370),(570,71031291813405978875093145),(583,38690090632502035968614432),(584,133056611369071),(585,8929066404873044705419),(586,9039449596551362306104),(593,1139543209359646895),(618,1103503417627091100),(645,14351864145614343323654),(646,15436529783),(647,14942159955973048975366),(648,1094499511604994134),(650,1139547611231649980),(651,783706608773414958),(652,1139547611231617208),(653,3285347),(655,16643973216),(656,124804368777350),(657,4464548965584940294176),(658,9298023757610289201184),(659,3948067152569081397327),(661,1035908187906162790),(662,9335137998014409965762),(663,1089951383434608754),(664,1080944184179867760),(666,107212182732886),(667,70726883345416215060930622),(668,846779546028187787),(669,626470506366937841476809498769),(670,702641815480746012),(671,1116972981198831736),(672,1053922586415644778),(673,657604719695413264),(716,1139544862251368636),(730,1094501715594903735),(734,12483674158),(742,702640713217089569),(757,33249260510082084012220463),(820,1135039055009685597),(828,1089995916877168823),(857,783705507583754289),(858,8855301942176215605295),(859,508960089509019718),(860,15435964527),(861,121510599205058),(862,544997684231815238),(863,131956831797359),(864,38688024583651682209234961),(866,1117019159009239136),(867,9150620950603217240134),(868,1094503917638443208),(869,1058439927119224895),(870,106115422896285),(871,12416393279),(872,4722897968104921874491),(873,100617260687510),(874,12282380438),(875,4722915986902954598462),(876,544971292731129894),(877,15839617219),(878,16913416315),(879,106113610752145),(880,1058448728514674830),(881,33249260347934903160397866),(882,414381198463688733),(883,16107036779),(884,38689795484596856347287584),(885,1080949679992873053),(886,4612194960923368480800),(887,4722803380417380687889),(888,1116981224045748279),(889,105565599940671),(890,15704998011),(891,102266795728959),(892,15436030071),(893,65289853400915678606860424),(894,16644882551),(896,136351656632407),(897,16644489335),(898,136354878374007),(899,1080955727306866742),(900,76473745663652078550229145),(901,102266258858047),(902,623996738956680505276966297632),(903,9335137998011658223760),(904,8965991420966902775942),(905,4612217503663067455550),(906,34156212980577554080808998),(907,792729752423284875),(908,1139543212648366288),(909,127008761127095),(910,1139547611231568050),(911,1139543212648317130),(912,851266649557827642),(913,80273610948694),(914,96768768483463),(915,106115489980576),(916,16912441403),(917,132504104665248),(918,138550948356154),(919,851266649558089786),(920,616566984871896539324799459478),(921,16913006721),(922,977343248056188945),(923,80273610948698),(924,1134987379708313724),(925,864771402066083904),(926,80273610948704),(927,837749804301860922),(928,9298028310144627245212),(929,1040432131049119914),(930,3948013104425213616154),(931,138555109113975),(932,105565331054656),(933,819735405792378934),(934,1116998272918667321),(936,1040432131183337622),(937,136351656386614),(938,1139547611231355057),(939,4722884457306039967806),(940,1121496924475826326),(941,7084333438610828959790),(942,106114751053870),(944,136351925067834),(945,105560700477504),(946,131954281144384),(947,136903694680231),(948,1139516821147631770),(950,106114684608672),(951,78624410157102),(952,102814740168794),(953,1058448728581857446),(954,105565331505215),(955,15906709713),(956,1062978718233223343),(957,105565330866239),(958,1117025761380720704),(959,1116998272918937664),(960,136351656632416),(961,133053792837696),(962,1085473625686343855),(963,1139547611231699122),(964,1094504467595583658),(965,1094503917571162290),(966,9298280537558256320614),(967,1139547611231748312),(968,6715177846115918069792),(969,16913465473),(970,16644964481),(971,1139543210634641553),(972,16644571265),(973,132506654916783),(974,136351656714294),(975,8523269561548874842287),(976,1044962120432017583),(977,1040432130981970062),(978,1134992872366907451),(979,4722929497701970985022),(980,105564794118208),(981,15503745190),(982,15435948118),(983,80273610948686),(984,1053905541636317280),(985,136354877939814),(986,316949222461456675905573486609),(987,106114617491598),(988,106115154436238),(990,102816686727315),(991,842274297670213779),(992,132505715417264),(993,131957100232815),(994,1134986277444886544),(995,16912711773),(996,35666521691354353029660697),(997,38689980141204722254594095),(998,1121524412534620214),(999,1089998115900424375),(1000,6494024117452704669832),(1001,594249002290346497887880003626),(1002,138554371817681),(1003,1135039612953886896),(1004,1135039612953501872),(1005,508966138500882511),(1007,102265051635847),(1008,1035927975893524519),(1009,38690090871222505516236825),(1010,103366643761203),(1011,38689795687284129957011473),(1012,33249407921889691792883726),(1013,12953551008),(1014,8596759265629327753272),(1015,1058470169796796554),(1016,6789199044230358679700),(1017,106664910053514),(1018,477900472245689502478828929116),(1019,4612194984015663169596),(1020,9298023807094353002650),(1021,376370346302662927150102134806),(1022,5030513005691547397458282919985184),(1023,6530723898583773839392),(1024,604188189162971132675796426774),(1025,6973445756352803045408),(1026,571996609764109536384279568406),(1027,9335174030108419891345),(1028,1116992773347090489),(1030,9298028310144627376284),(1031,9150422825756194070571),(1032,8633923006042299809963),(1033,9335137998014611202235),(1034,4612208489314705178653),(1035,33249260347934903093248014),(1036,129207784136843),(1037,1116981224716836919),(1038,38690090632502035633012768),(1039,1139543212648317098),(1040,4501523500931586908186),(1041,1139544862318485724),(1042,16644980855),(1043,136904701304985),(1044,4722929496601251242044),(1045,3800308532600855977998),(1046,139100838338653),(1047,11745443982),(1048,4353697344013394558998),(1049,133053121749079),(1050,6973445756352802979872),(1052,35666521691354353029759001),(1053,684599925757370391),(1054,1135040155125456974),(1055,1049405239536902200),(1056,1139544860908855483),(1057,9298280541961001042096),(1058,8560226104488653357120),(1060,15704383535),(1061,9039481123398356893752),(1062,33249407921889691860066342),(1063,5571448169104866164774),(1064,37783101322572608253067281),(1065,16175169744),(1066,977397681063780546),(1067,7158165463547801387146),(1068,9298280542513307254996),(1069,70424282919606135317520431),(1070,302093037177474007727421743159),(1071,38690090848701209583083568),(1072,16712106200),(1073,9187451427393683931302),(1074,4612167954171159003215),(1075,4612194985665601798224),(1076,684627416971264024),(1078,4722915986902283313214),(1079,1094477526070509718),(1080,8892389116999019921579),(1081,1094477526070542490),(1082,9039481125597648486460),(1083,139104060383445),(1084,9298253512661957206095),(1085,1053944579198673062),(1086,9150422813659485626426),(1087,14564253830),(1088,4501415414540529975325),(1089,9298280541961001115832),(1090,553978492321464352),(1091,4722803382616873762841),(1092,4538335941879778246681),(1093,9298240006267967471818),(1094,131949650640955),(1096,1094498968359362743),(1097,563016481593212990),(1098,4612235522460495913022),(1099,4501523518525920698394),(1100,127007620407462),(1101,4464404833902378024992),(1102,4501537040870949789758),(1103,133049296576598),(1104,16913350779),(1105,100063276326966),(1106,132506990739649),(1107,9297861645066738204704),(1108,1085474175173714095),(1109,1121528813870252208),(1110,1139516820946133145),(1111,4464621029226963206169),(1112,4722915986900672561199),(1113,1121528814205984976),(1114,9335174009767455023257),(1115,436896998114123801),(1116,15503999174),(1117,133606435250374),(1118,626472924366164548418442690754),(1119,4612235510914348630090),(1120,4353827965996116664345),(1121,8966176068551893532811),(1122,3578961118364319547417),(1123,693638465322098830),(1124,693638465322098827),(1125,4464643538427195088921),(1126,680108420825276486),(1127,4612122915973982584861),(1128,6973445789342178902124),(1129,4058720588815631785998),(1130,132506655146167),(1131,4612122903329330626585),(1132,138554572234864),(1133,38690238463189494440665179),(1134,4722929486155286315037),(1135,4722803382067185057821),(1136,576523981604839483),(1137,127005875183766),(1138,436899747295928352),(1139,941322697374924832),(1140,9187577559523492823249),(1141,563003285842886688),(1142,106115221422225),(1143,869297544769020057),(1144,76170997470230226033410202),(1145,134700376170642),(1146,79172421288017),(1147,4722803380417313636369),(1148,4722929497701635285054),(1149,9335151513212546416811),(1150,101167352127638),(1151,1139547611231781084),(1152,1040432681274515591),(1153,7195067958344652161086),(1154,36574359754197344811425814),(1155,4612095880082298912797),(1156,4722803382616941142041),(1157,38688024583651132520529945),(1158,1121530462130856089),(1160,4722911482202070376473),(1161,1139547611097211064),(1162,136905372827856),(1164,977343247317991441),(1165,106115154460838),(1166,1094478076094898330),(1167,109413756493959),(1168,316946806270231601955834699823),(1169,977351494393888848),(1170,1121530463808970936),(1171,100617193570454),(1172,4722803382616874033177),(1173,139104933011672),(1174,4243215057748501389391),(1175,116560246309013),(1177,1135039060446134318),(1178,116009685147786),(1179,1121530463808970968),(1180,136904768684199),(1181,136904701657304),(1182,131951059804241),(1183,136904701657271),(1184,1121515067424571552),(1185,436896997308817433),(1186,9298276039463032807607),(1187,819750799357239312),(1188,138555110088899),(1189,38688024583653881836445721),(1190,5050916748228279694518374927654944),(1191,1094477526137757862),(1192,4353868498392762998809),(1193,4722915982503162921015),(1194,4722897968105995853886),(1195,4501487489728901693519),(1196,65289816507427531120648328),(1197,8633918497494601515146),(1198,4612122903329330561056),(1199,105565330784319),(1200,4353827965996921970713),(1202,4722897966455654572094),(1203,4722915986902551748670),(1204,101716571013262),(1205,4722915988552020582462),(1206,563003285104230429),(1207,4464548950739855573017),(1208,103366643826845),(1209,828750302836629639),(1210,616567590700032047328494035089),(1211,124806851911818),(1212,1094478076094660755),(1213,4169401060403976577041),(1215,596758433233332586776451547168),(1216,1139547611231740088),(1217,133603012305043),(1219,1139540462862344379),(1220,4722929497701635416126),(1221,1121502972125511855),(1222,436899197137412125),(1223,4722897970854976249918),(1224,1139547061341741273),(1225,824254399454986286),(1226,1139544860908806301),(1227,4722915986902954401854),(1228,133605831155925),(1229,1094503917570801798),(1230,7158129430352400441490),(1231,4612231017210057261081),(1232,4722911481653858361406),(1233,9039454100151123853394),(1234,1085473625417711761),(1235,563016481593065532),(1236,4722897970854976380990),(1237,1121528812058198169),(1238,481935193277063238),(1239,9297942706013082640430),(1240,121509726724252),(1241,9335174031210750582995),(1243,9335151511563212128460),(1244,132506722107577),(1245,9187564043226314244290),(1246,601709588153048809574619111562),(1247,517964540790063178),(1248,9335169527061367455956),(1249,1058449279075868826),(1251,16644776141),(1252,1085497268340801741),(1253,132506990731457),(1254,508960090381475872),(1255,1094477525197996179),(1256,7084252339176946802713),(1257,1089998115900416135),(1258,1044962122311344322),(1259,1121515617918664857),(1260,1121502421899804825),(1261,9298280542513911234761),(1262,1139547611097555160),(1263,896281202939060246),(1264,1121523865061171353),(1265,1089974476467519658),(1266,136904768684185),(1267,136904768684215),(1268,842273746773524627),(1269,136904701575351),(1271,6604483882421463040082),(1272,136904701575321),(1273,136905574113463),(1274,75264229494205337832972438),(1276,9335169527061636006076),(1277,14564253847),(1278,87970997714971),(1279,517963990832963606),(1280,8486078801736825815087),(1281,73449401725068866288173190),(1283,9150368735829206351897),(1284,76473745668182069678317762),(1285,32342344752912631104512026),(1286,4501523518525920698442),(1287,6862891436133170479162),(1288,133053994319986),(1289,136904768684225),(1290,76473745654662473696542925),(1291,9298280542513307263160),(1292,1135013221654544545),(1293,1089973376754573478),(1294,106115490054301),(1295,128655075270710),(1296,8375353294700285845542),(1297,37783396492990287110930457),(1298,4722875442960026304529),(1299,8633913992245169733770),(1300,436899747295911968),(1301,783679667449479193),(1302,4612122917624928018464),(1303,139097952608303),(1304,846779546028163211),(1305,819741454247182390),(1306,601709892007866736262862168207),(1307,4722803379867624931353),(1309,8633652754326502228015),(1310,76473745663651528794628242),(1311,1058448728716075162),(1312,63228361768982),(1313,4612231007314720849945),(1314,4722803380417380720665),(1315,819723858168487990),(1316,563012083009585200),(1317,1058448728715903115),(1318,12953452697),(1319,38689795484596856615600145),(1320,837769594638655542),(1321,38689795484596856615723040),(1322,15571148995),(1323,15435948079),(1324,136905372598448),(1325,38690127625078721172922415),(1326,8966176092743431454914),(1327,1134986279256858705),(1328,1085463728604979342),(1329,14564253839),(1330,127558852821167),(1331,4501537039220809932862),(1332,106115221553297),(1333,127005405601962),(1334,103366643761299),(1335,16107036719),(1336,106115221545120),(1337,544755278406032920444406988938),(1338,702640713217220636),(1339,4501487489728901668890),(1340,136904701427878),(1341,8375371309098996416554),(1342,453136230334535913870138818642),(1344,38688024583653881769361433),(1345,6899906535768877908119),(1346,873796744135131270),(1347,8966135548799832473746),(1348,35667554925223303646330918),(1349,1040432681274695830),(1350,684600475714592801),(1351,1053944573828915243),(1352,8633913966403424993342),(1353,292187098568775833105761493039),(1354,8670987639222433071242),(1355,1040450824424702118),(1356,5030513005691547397458282919886880),(1357,9335174031209139765404),(1358,1139544860371943580),(1360,4169256924873861890073),(1361,38690090835179963930886203),(1363,1139547611231772903),(1364,127008760782983),(1365,100615448510550),(1366,100065759912075),(1368,873799495061913738),(1369,1035927976296177703),(1373,1139547611231699156),(1374,139104933011682),(1375,131950053400672),(1376,136905574211810),(1378,1134960438317531168),(1379,648571678896660496),(1380,4243215060497280458831),(1381,9335115465721481019580),(1382,4538191809097368862745),(1383,508960090113040416),(1384,136905574121649),(1385,12214788186),(1386,38690238409132553607299127),(1387,102266795933759),(1388,102816149790859),(1389,3579082724900308516881),(1390,103366643761291),(1391,7158183480145401471146),(1393,37783101309046415134425105),(1394,1135043461848514738),(1395,864787345521631296),(1396,105561237168192),(1397,8929088879434633240640),(1398,3800470679781707866150),(1399,864793943195304000),(1400,4722803382616336891921),(1401,32342344752912631104413710),(1402,9298028311794029101232),(1403,126456051982423),(1404,127008760971398),(1405,127008760971407),(1407,1094503917571063974),(1408,1035933472713662528),(1409,1094503917638443174),(1410,101716570980494),(1411,134156727894237),(1412,85770296369245),(1413,32342566140869712064143377),(1414,12416573610),(1415,129205167136943),(1416,1053895094060965902),(1417,34760196392146287500435482),(1418,136905573728423),(1419,1135044011536875687),(1420,133047350132758),(1421,8965959894120512241802),(1422,53332354408465),(1423,1121530462466408600),(1424,85221144526906),(1425,106115221553295),(1426,1116976276981891161),(1427,4169459600052776476686),(1428,3579064710501799034897),(1429,105565600006207),(1430,837755298839748666),(1431,1139543212648366256),(1433,96217066496016),(1434,3579078226248483471389),(1435,1121502422637977753),(1436,864791193812328511),(1437,475416127915354378166262562848),(1438,100067235807295),(1439,100067235856447),(1441,76171477315285562806436023),(1442,106114617442457),(1443,100067235774527),(1444,136902151110816),(1445,1139547611231781052),(1446,16242262139),(1447,8486321992267675230262),(1448,105565330817087),(1449,53198639723788536736989320),(1450,136902151102624),(1451,7969822190145161576583),(1452,117112015749264),(1453,102816082411659),(1454,1139543212648358064),(1455,1035933479626129471),(1456,1089995916206006442),(1457,869291496851112078),(1458,842261101517365390),(1459,9187523500382562484376),(1460,106115221553303),(1461,128655344214191),(1462,864791194482761756),(1463,1135012671428460607),(1464,8670811983991209574535),(1466,1058470170803527855),(1467,4722915986902551584815),(1468,864791193677455376),(1469,134705611301043),(1470,1139516821147680944),(1473,1121528814205984944),(1474,1139547607875936432),(1475,1139544862318485692),(1476,136905574121665),(1477,4538335941879778517017),(1479,136904701657263),(1480,4722915986902954262575),(1481,1040455770481934478),(1482,139104060145757),(1483,9150404799260976144438),(1484,74959009283906837427200087),(1485,76171514204269011489194167),(1486,83571004612695),(1487,16644243545),(1488,10201538649),(1489,36573806464478319221088278),(1490,101167352111254),(1491,101167352111257),(1492,15637799054),(1493,9150287688078612643899),(1494,83569393999950),(1495,1053925882802675799),(1496,1089954680358510679),(1497,106114617385023),(1498,1135044011470176432),(1499,9150404786069051392062),(1500,4722915986902551609391),(1501,127555698098265),(1503,128658095595687),(1504,601709890642780653209114591366),(1505,84122774093878),(1507,14564303000),(1508,12953264273),(1509,562985691509030944),(1510,563012083009683516),(1511,4501537040870077489214),(1513,4612194985665400274992),(1514,4058765635258407272490),(1515,72542264228618128427761696),(1516,8633859923208165048382),(1517,4722659247085215547417),(1518,544988887132012576),(1519,508942495779250208),(1520,596758433233301061579059953696),(1521,129758144512204),(1522,4501487493027436552234),(1523,1121528813870317752),(1524,864786796167815192),(1525,436899747296051263),(1526,14027415690),(1527,58032682556558299552669760),(1528,8596714223584733315110),(1529,100617059180686),(1530,6752188454795442470928),(1531,1135033558256771143),(1532,4501523517975896342554),(1533,101167352037537),(1534,133602945056915),(1535,73449327915567977048694848),(1536,4243161012353009967130),(1537,8486011236745285468177),(1538,4612194984014454849553),(1539,1094477526137757873),(1540,36876591447820373215297586),(1541,106115490054319),(1542,136902151209135),(1543,8670843516337842946223),(1544,138554573152451),(1545,4612194984015663161404),(1546,4612194984015327404061),(1547,1094506666081501295),(1548,1094478076094898346),(1549,1094477526137757831),(1550,9150269678078552408096),(1551,1139547061408858300),(1552,136903225057464),(1553,4612122915973982560281),(1554,1040432681274720431),(1555,127005942538390),(1556,127008761110662),(1557,127006546452650),(1558,4722911471757045719072),(1559,1135044011537268920),(1560,1135044011537260737),(1561,1058472918978617519),(1562,819743103312715800),(1563,824242304827080728),(1564,83570467921944),(1565,100617059246230),(1566,9335174030111305572448),(1568,36875595084923220812709917),(1569,128658296397871),(1570,1139547611231748280),(1571,3984978655114472939567),(1572,102266795712559),(1573,1139516821147631786),(1574,139104932995265),(1575,4243188036150669795353),(1576,128655343706227),(1577,1089997561647743031),(1578,4243030392569445408790),(1579,100617059221646),(1580,702641815480746077),(1581,684626314707345437),(1582,106115489988753),(1583,76169041687463665823301664),(1585,136904701575361),(1586,7158165463547801428106),(1587,7449870383),(1588,11677851744),(1589,4722915986901813411887),(1590,6420043465481356312638),(1591,16241319991),(1592,579425455678879381446652977166),(1593,100066296184895),(1594,1099011913835569335),(1595,7158165463547868733606),(1596,132502896590993),(1597,463918595744325646),(1598,35667481138241510444613691),(1599,96768768458887),(1600,720660613043437703),(1601,788217906056077447),(1603,8255332438),(1604,549472143847866410),(1605,1058470714988478519),(1607,8389615702),(1608,1058442681200525451),(1609,563014832191529019),(1610,477901983808778872989948846166),(1611,56523739197617067829280831),(1612,614076294640081469416092958752),(1613,1121529913650503855),(1614,7449960534),(1615,562985691509096480),(1616,576527830432464955),(1617,8854874055127746600992),(1618,73148645739437192012062782),(1619,35667481079691415948607547),(1620,720662262310920334),(1621,105564793913407),(1622,106114617417881),(1623,9335169524304802873450),(1625,7449788463),(1626,9150269674230261612576),(1627,36574175300271255224442912),(1628,4501523500931586908202),(1629,4612235522460697346110),(1630,576525631207882811),(1632,128651115626587),(1633,14027382918),(1634,3578961118364319481888),(1635,623997044065971576529133903919),(1637,1053967119858139311),(1639,576525630872182843),(1640,4169256928722756698144),(1641,3578961118364252373021),(1642,97318524026966),(1643,562982942729912346),(1644,136905574113473),(1645,126451287154774),(1646,15704383574),(1647,4722915986901142323247),(1649,4612231017210392879163),(1651,73148646009691107638010030),(1652,136905372475552),(1656,41875712506500728483569499857993981994),(1657,1053945679448522926),(1658,136905372827793),(1659,480376352582726368486849978513),(1661,6752197464743073595478),(1664,139104126623791),(1665,8855085744102180585504),(1666,105564793995327),(1667,58033162239473055361925182),(1669,7084333430913241235519),(1671,8929260055253136105518),(1674,864770297587687439),(1679,9335174016363987927223),(1680,1139547611231355047),(1681,9150639005139001606187),(1684,1094477526070403222),(1686,977344347165614102),(1687,8966135534505979953305),(1688,9150449818766521778238),(1689,616567590330745831199848407087),(1690,1094503917570941062),(1691,8255176763),(1692,15503999161),(1693,76473524271223838321688764),(1699,1121523866068074690),(1711,4929207424145659111090716201394318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc2a5890312e9 0x116a02cc48b0a1a 0x14644c189f5087a 0x2bc10c8469188a) (w 0x17c4353869700f3 0x2e0c5a580508137 0x28443848a9a81e7 0x103c45a82a7001e)) (q (w 0x93402c821901e6 0x120c243848b0136 0xdb406885aa8137 0x1362079c37106fe) (w 0xb4c23680f3047e 0xc6c41140f38cc2 0x1a0c07986a3195e 0xf5c3cb82af08da))) (q (q (w 0x209432686a90aca 0x88c134809b0dfa 0x6bc0d881ab08fa 0x3c14b8a948137) (w 0x2e0c2ae40f38536 0x3cc398840b0492 0x121c02c80af176a 0x86438381fc81e7)) (q (w 0x9a407985f1015e 0x6c40d584870916 0x88c00b809b035e 0x14243ad8005009a) (w 0x33c429f40f381fe 0x33408888c900ca 0x1a0c0bc82d306da 0x23520c7c0af0cc2)))) (q (q (q (w 0xdcc0c786a30746 0x209434186a90aca 0x3cc38187470dfa 0x6bc0d8847d09d2) (w 0x13411180170136 0x3fc284875b000a 0x3ce1108c448137 0x5e41698a7b02bd)) (q (w 0x178c2348aa70bde 0x88c28688330bce 0x63e24584e909de 0x3484057821900a5) (w 0x63c057821903fa 0x152c0e3805880a7 0x88c284894d024a 0x2b0202cc50d0916))) (q (q (w 0x2f342f783a310ea 0x9141b980590be2 0x143418588330bce 0x16624584e90a12) (w 0x51434e8245044d 0x7f40fd81cd02a6 0x14c02c80af0432 0x121c27484ef04d2)) (q (w 0x16610a838080a7 0x26c02987030dfa 0x1d6c0028223002e 0x201a002c04d01fe) (w 0x156c0d8868d0c72 0x143a026c5cb035e 0x134698405381aa 0x130432b84291a0a))))) (q (q (q (q (w 0x13600285cb0cee 0x10a42f5839b02bd 0x1304636409b88d2 0x10a4426418f8cee) (w 0x102408241af8cae 0x51c0d7868b044b 0x88c2e58689074e 0x9061ea8d46847f)) (q (w 0x8fc120839b0595 0x130433386390d1e 0x26c32b423f8cee 0x22ca04dc5e90446) (w 0x24dc4eb840f1412 0x11a404d868907aa 0x63c283868d047e 0x17a433385cb0c72))) (q (q (w 0x195c2148d051a62 0x1433b84c10b96 0x6bc345409b809a 0xe9c08241af8b96) (w 0x6be2078223035e 0x6bc11fc3e11889 0x7f43988145104e 0x1e6428382190d1a)) (q (w 0x13404d80af031e 0x14682863901fe 0x1a2403c868e809b 0x122c24384830bd2) (w 0x14333804d0a3e 0x10a468284f4809b 0x19dc26085cb0cae 0x1e6002804d0e66)))) (q (q (q (w 0x7f40e68145044d 0x2bc10c8d3303f6 0x120c2f486890d1e 0x1e428f848b090e) (w 0x13040268693048a 0x10a433b866701fe 0x13600285cb0cae 0x1e6333848b18d5)) (q (w 0x10a433b898f0d1d 0x199c2f4848b0cae 0x63e24587ca8137 0x2a9c56080a10d11) (w 0x26c234818f0d16 0x195c21486770cce 0x884492409b8bd2 0x6be47c8692831f))) (q (q (w 0x195c21486770136 0x199c2f4848b0b96 0x89e1ce85ea8137 0x30f44d9424d8852) (w 0x1a3c234845b007e 0x199c34483ab049a 0x3cc1d4424d8d16 0x934079c24107aa)) (q (w 0x93632b85cb0c72 0x9ae20489c917c5 0x63a13ac221047d 0x1a3c1d383171346) (w 0x934135839b04ea 0x138439985070d1a 0x122c33b8d050136 0x26e00286670bd2)))))) (q (q (q (q (q (w 0x10a433b89550d15 0x1e64333848b0cae 0x9ac346418f8bd2 0x17ac549839b0d8a) (w 0x1a2452d84b30d26 0x122c32b84290cee 0x34ec60f424d8cce 0x1e42f442db8c72)) (q (w 0xf6438c40798b96 0x102418a8be305ba 0x34e44ac431b8746 0x96415689c702e6) (w 0xb6e1d182db17c6 0x34e457c80ad0191 0x103452e816702e6 0xb6e1d1863905b6))) (q (q (w 0xfc4ac84d31781 0xaa41558b2117c6 0x1b240b2815502c6 0xe8c16d83c513aa) (w 0x18e403c84b90d1e 0x18142f4824d0cee 0x1e640c781af0b96 0x3fc2f4848b0136)) (q (w 0x10a433b86671a0a 0x1402685cb0cae 0x26e2418c0880f3 0xd0c10a81e10191) (w 0x1a24694868f125a 0x2bc33b86570cce 0x181403c80af11c6 0x1607f8005009a)))) (q (q (q (w 0x186a026c46902bd 0x9d4312407992aa 0x1e642828623044e 0x187430f80790e66) (w 0x185c3a486190bba 0x34c02941558c42 0x1414079862280a7 0x185430e87330f32)) (q (w 0x188425e815509ea 0x1ea43a487750b7e 0x1772069c0050c36 0x3ce30b861914b6) (w 0x18a431280a11579 0x177407984b30972 0x3ce30d86170c32 0x9aa0aac3cf1525))) (q (q (w 0x18a40aa86230142 0x3cc31384f50966 0x186c3a486190bba 0x832079c6170c3e) (w 0x2f8c16e82df142a 0x2840aac40907f2 0x1ccc3cc85050c46 0x16fc30e861f01e6)) (q (w 0x185c30c85dd0eea 0x28606980050f52 0x1dd4079c6d10bf1 0x63e30d87a90e92) (w 0xf542048a090e31 0x7863908594835f 0x130c1b8837509ba 0x1d243ba84f4844f))))) (q (q (q (q (w 0x2a9c312424d8f52 0x93425984b90c52 0x28d411b42758c36 0x36c12c8d5f01da) (w 0x932076c3750b2a 0x3b41c8424d800a 0x189418d86230602 0x93425984b90c52)) (q (w 0x63c13a862715d2 0x185c30a861d01fe 0x28406980050c36 0x90405f81ae81db) (w 0x141455386230c4a 0x3b427087330f32 0x1d2430d80d30142 0x1430a861d0c32))) (q (q (w 0x2fe25e861a8143 0x186a069c77f09e9 0x73404d40ed8972 0x186430d81fb062e) (w 0x140c7c4b7015e 0x13d20d7c0a10432 0x75425e824d8de6 0x1864697861b090e)) (q (w 0x189413ac5bf084e 0x187c0508219035e 0x6be00283ab0c42 0x185c5748bef0c31) (w 0x9d4367807885b7 0x189423d85bf084e 0x2840d7862705b6 0xeac00286210c3e)))) (q (q (q (w 0x109c2408d06835f 0x189430f80050b7e 0x7540794275800a 0x186430d81fb090e) (w 0x1292079c427015e 0x85407942db88aa 0x16fc050861f04ea 0xe9c02340f3800a)) (q (w 0x7f401081d51a16 0x1efc057811103f6 0x3cc37986cf08ea 0x3ce05080ff035e) (w 0x86430f818f0c49 0x1407980a10f32 0x11a41aa803e81ff 0x86439980ff0a32))) (q (q (w 0x188407980a10f32 0xe9a07fc3ab000a 0x3fc10c8155047e 0x187428286230e66) (w 0x2840798799000a 0x3cc41380a081e7 0x5561ba859481ff 0x63e3128783131d)) (q (w 0x3cc48083a91851 0x75412641af8142 0x186c25e80af03f6 0x16fc21187990142) (w 0x3fc313861908fa 0x1431081af000a 0x11f42118078835f 0x1e640d786cf0c32))))))) (q (q (q (q (q (q (w 0x16fc31080ff0c4e 0x1ea46834079800a 0x3fc3be86250f32 0x24046144005800a) (w 0x3cc00283a30142 0x16050821500f2 0x3cc00286cf0701 0x4bc14340058142)) (q (w 0x121424085ec80f3 0x28462985f28143 0x1a8207fcbd901e7 0x6be628860d097e) (w 0x19b2126cb4d01fd 0xc6213ac671096e 0xe7432e831b89c2 0x182c33f850502f2))) (q (q (w 0x95c03c43658a0a 0x1a5c34f836506ff 0x14144248c4d0d4e 0x140418d866086cb) (w 0x14044078683073a 0x1ecc35186ad06fe 0x2124002850106ca 0x181218dc24d0076)) (q (w 0xc6432b436586fe 0xd9433b8179073a 0xc6c345868f0d12 0x2124002824d09c2) (w 0x936002821b0076 0x1a9218dca1713c1 0x1aba1b2c4af096e 0x3fa1bfc6a11312)))) (q (q (q (w 0x21241bf824d06ca 0x3fe12680f30076 0x51c1ce8bf10635 0x1a7435786a50637) (w 0x3cc42484fb0bee 0x1a221b2c793043e 0x1a2c2f4868f0636 0x3fc3c9821f06ca)) (q (w 0x212400280f3049a 0x6bc5ec40f38076 0x3fc419803481ff 0x95c10d828681ff) (w 0x1418dc12f049b 0x12143d340ff81fe 0x26a442485ef0d4a 0x3fe01d884901fe))) (q (q (w 0x3fc41984850bc9 0x31bc652868081ff 0xec42480ff0be6 0x1a7c62686a281ff) (w 0x86c0c143658d4a 0x1bac372860a86ff 0xdd41b643818b4e 0x183c2d583db81a2)) (q (w 0xdfc1c0c381189a 0x10ee00285010a0a 0x19443c9878d1a8d 0x112e27d85050762) (w 0xb4c32e8c4d0cc1 0x1414002844b0876 0xd9407983a90a02 0x3fc282850109f6))))) (q (q (q (q (w 0x313433f443b800a 0x1404282844b0d06 0xea407980ff0876 0x31042d0443b800a) (w 0x138433b817906fe 0x1a3223ac68f039e 0x1a4c3c984f90482 0x17a430284750483)) (q (w 0x1421d86390d16 0x3fc07983a90076 0x3fc18d844a8877 0x141d480f30876) (w 0x18e418d82408897 0x3cc07f843b0896 0x2a42079c0050752 0x134382803b1092))) (q (q (w 0xcfa07fc0f30756 0xe02120c2b30696 0x19841bf868305a6 0x3fc28285010d46) (w 0x3cc00283ab009a 0x3fe10f8980809b 0xaf443f82ab12b1 0x5ac0b681610792)) (q (w 0xe06097828b12e6 0x212400280ff176d 0x10ee02680f30076 0xf12225c21b0e55) (w 0x1bd421d447582c2 0x112c07f87948877 0x14026843b025e 0x12f4341404d81e6)))) (q (q (q (w 0x17463d40ff8d46 0x1418d804c8877 0xc6e0e289d8809b 0xec42487031521) (w 0x4bc002831b098f 0x4bc18d44fd800a 0x13400284fd0f26 0x13f60ed84628637)) (q (w 0x24006806f1951 0x27640e184fd0a1f 0x304075811089fb 0xf2415e8023004e) (w 0xf740b5816106ae 0x276427e83ab13e2 0x14079821f050e 0x1410f828704c2))) (q (q (w 0x13ec35544fd809a 0x10f437d45138a0a 0x13f4263443d863e 0x131e026831b0a26) (w 0x13f630581790d3d 0x4e449e8513114d 0xc6c2638113026a 0x293209ac04d000a)) (q (w 0x112c0024139838a 0x278218dc005025e 0x5b449e84c79246 0x144c59b87c70386) (w 0x21244508bb7149a 0x144c27a45298a26 0xec29480048b5f 0x136026831b026a)))))) (q (q (q (q (q (w 0x1a443ca847f1475 0x12fc10d816d188a 0x1a2c302812f06be 0x324c2458666826b) (w 0x16c647a8a488a53 0x1a3409a85290d25 0x14302812f0896 0x17a434580f30076)) (q (w 0x1acc42840f3809a 0x1a4c32b86df0ab6 0x112c3468005049a 0x1a2c01d8849000a) (w 0x1409780f3009a 0x58405781fc809b 0x4bc10880f38516 0x136002804d026b))) (q (q (w 0x3ca126c12f0515 0x31242de40f3825e 0x4bc294c3d30897 0x16dc36780f28b6f) (w 0x12026c005009a 0x122c65340f38e56 0x15342a585610ab2 0xe0645683808d87)) (q (w 0x19ea362cc7b0b45 0x31ec30346c998f6 0x141463d86968dd7 0x17436486eb199e) (w 0x31f432a46c38d86 0x143436185ff0cba 0xd436f893d0702 0x16dc01d80f314de)))) (q (q (q (w 0x31ec34446c3800a 0x156c02e8381006a 0x1b7c47a86570dbe 0xec07986c30d1a) (w 0x14321c0c0050b6e 0x1cb2361c8330f16 0x1b0c27a86c98e52 0x5ac287843d03b6)) (q (w 0x13401a82610dbe 0xec537828b050e 0x3cc28980050b6e 0x254c01a443d8702) (w 0x142db803b14de 0x13e430284b50bd2 0xe0421e868d0d26 0x3ce002812f01e6))) (q (q (w 0xe0625d84b50d5d 0xe0430884af0c19 0x1410d80f28703 0x10f6259855881e7) (w 0x19ea287c11b1399 0x1bc5b246c38966 0x131a037c1810026 0x23bc3e38a4d02da)) (q (w 0x86c14382570a26 0x131e09786df127a 0x1b1221ec43d0acd 0x19d2287c05d0a1e) (w 0xe8c21e850f191e 0x1c0c2d788d90dba 0xd2c08d8bdc8a1f 0x19842cd85550ca6))))) (q (q (q (q (w 0x29bc49e84c70a1e 0xb8447787c70dbe 0x86c097828704ae 0x19dc27c8ad4898f) (w 0x17a434686930cce 0x95c608806f098e 0x4bc4b982870dbe 0xec18d8a6f009a)) (q (w 0x3cc10d88ef0b6e 0x11f4330404d800a 0x1409a804c80df 0x13658f84dc800b) (w 0x3ce2c381230c45 0x4d625c84c10c19 0x4d430184bb0d01 0x15f42608570826b))) (q (q (w 0x15f425c85888637 0x179c26085da898f 0xf746228a1a8a1f 0x10244e545af82a6) (w 0x15e41a986608d8b 0x10a44e586588dbf 0x1bae5378d01084e 0x183a37dc4bd14ed)) (q (w 0xd4c2a246ff86a6 0xe5c36f83030aca 0xc044224705872a 0xd34507470785f6) (w 0x23f2384c6010ae2 0x83c1438285020e 0x1cb609888ec8e53 0x194c2ff8aa30cc1)))) (q (q (q (w 0x2b1c53a47318caa 0x1cc438283990606 0x1cb439482570306 0x63400286eb041e) (w 0x1bac4898d028dd7 0x2e7a375c20f0e5a 0x95c37583431a3e 0x634002820f0e52)) (q (w 0x1cb412b87088dd7 0xe410787290306 0x1bae0c680050dd6 0x1c262bd81210aad) (w 0x316c2b481210a8d 0x83c0c1872d0e63 0x1bae0c680050dd6 0x25c23a7c08b013d))) (q (q (w 0x12e42fc862503aa 0x45c2ca84f50982 0x11f41a6861b0732 0x1b44390475b8c32) (w 0x1d6c1cc81170b2a 0x5c4313870708fa 0x185c261821702d2 0x15cc1a6861b0f52)) (q (w 0x1bac30c818d000a 0x41c087807c8da3 0x1c1c0b3817303fa 0xc0c311854f038e) (w 0x1c8630b82fb0602 0x306c58d8aef1185 0x130425e85f90c42 0x16ba3adc9830c36)))))))) (q (q (q (q (q (q (q (w 0x121c313861f147a 0x260c3ad84f508fa 0x63e30c861b031e 0x8dc07d81d311e5) (w 0x1b440c7475b81b6 0x63e375818d0f52 0x342a368ca370c31 0x74c3e8811100ca)) (q (w 0x36c11b823903e6 0x45c09085950a9e 0x142b986d10226 0x5c4383816f0de6) (w 0x1652368c61702d2 0x1b443afc259148a 0x185c0b481710e0e 0x18640028573069a))) (q (q (w 0x1d6c2ca46d18de6 0x44c08b8371044e 0xd3430d83990722 0x1d7c39086190ae6) (w 0xe437986d10e42 0x15cc30c834d031e 0x63e0c680050dd6 0x89e2c683530d61)) (q (w 0x16aa1a9c6ff0ae1 0xdf433146d186fa 0xdcc52f46eb8b36 0x19a237fc399072a) (w 0x19a61ca87c50712 0x89e3828373044d 0x1d6e2c6834d0ce9 0x1bfa368c6d10d61)))) (q (q (q (w 0x1f1c4d34227844e 0x70c09b8b488dff 0x70c09b828a8ebf 0x5b44a78b9a8ed7) (w 0x1caa3bec20f02c2 0x1dfe095872b841e 0x19ea037c06f0ca5 0x19a23c5c665090e)) (q (w 0x1cb4145816d1776 0x14095877f041e 0xd342c14669831a 0x1a0c23e86648f1b) (w 0x195402e85588f2f 0x7ec0ea8b168f4f 0x1df45a4810703fa 0x98460e877d841e))) (q (q (w 0x1433487c70e52 0x45c2cd4669831a 0xdcc2c647bb8af2 0x1efe3e281210afa) (w 0x169a3e2c93d0722 0x8e23e5c587022e 0x2eec1c847dd81b6 0x1efc0e2816d127a)) (q (w 0x44c107872d0516 0x19a60c680050cd2 0x3dc07e8333013d 0x5a40b8870681fb) (w 0xd341c886170e42 0x15cc30d861906e6 0x140c786690c52 0x4dc4d2418f831a))))) (q (q (q (q (w 0xebe09b83ae8667 0x14644cc83e506b5 0x7c4374669988a 0x11e423d86988e0f) (w 0x1c8624086ac88f3 0x1efe32f83030ac5 0x201e35588930d4d 0x202e30881790d49)) (q (w 0x11e623c87210d35 0x1aa2390c9cd0d4d 0x4dc1414807900e 0x100c46d413784aa) (w 0x115e22b86008507 0x203e3378acf0ca5 0x208e2ff84c10ca9 0x180a413c88d0c15))) (q (q (w 0xf643eb4833965a 0x15e2422c1c5106f 0x26406048478602 0x21461ba8680909b) (w 0x54c435c16d0789 0x297c1be8a7490eb 0x161c1a6866e911b 0x229e5d7866c911f)) (q (w 0x22b634b84870cdd 0x22d62d184870b39 0x230e2b8834d0c01 0x23262b4834d0b39) (w 0x2ac246dc34d0af9 0x269a471c01302ba 0x2f3c3dd48ed86fa 0x1cfa3e5c3950f96)))) (q (q (q (w 0x288c30748ef9942 0xe42b886110c1a 0x23f6138818e91e7 0x1982223c413088d) (w 0x1ad2480c56500ba 0x2bc61b46b5831a 0x243e2458c8a9207 0x8aa2dbc5b70ee9)) (q (w 0xe4483422b8072 0x14d60078534920f 0x2f92489c1271951 0x23c1db4917897a) (w 0xede27f885e811f 0x17aa360c2690d81 0x12e442e45eb884a 0x217e25f8b7690bb))) (q (q (w 0x1ed2490c4291241 0x9bc41547b584d2 0x248e21482be9057 0x16ba498c26f196d) (w 0x12e416545af842e 0x256628084968597 0x33da40ec2671039 0x108c3f44963825a)) (q (w 0x25d61098b9a8fd3 0x220a04dc4b70135 0x4429a4883989a 0x25f601c8c548a6b) (w 0x20a21dbc419076d 0x122c42e482989f6 0x2486283892090bb 0xb2a3dac5030f69)))))) (q (q (q (q (q (w 0xe466942cb8916 0x2076281881c9303 0x2d624c2c0a313fd 0xdd42a349a38556) (w 0x2b2432b49a58ab2 0xfae25783ea9353 0x12be30382b30bfd 0x26ce2c284bf0ae1)) (q (w 0x18024dac29908b5 0xddc2c9487d90fa 0x1bfc34949c58c06 0x25d237fc6910d1e) (w 0xacc33d497582da 0x27861828c7a9393 0x27b62d180d10cf5 0x1dca4f8c9a90d11))) (q (q (w 0x74c00949f58296 0x18041a5860493ef 0x1a5c212865c8c03 0x1eac3cf46b98d72) (w 0x336c3364a0582b2 0x1a242128656941f 0x285e21286629423 0x288e349834b0ce9)) (q (w 0x1a2a51ac3730cf5 0x108432c45b18b62 0x285e50b869c9473 0x28ee30384c10cf5) (w 0x1aa4337834b0d19 0x1806300860e947b 0x1a2a522c3750d05 0x1e7a52dc605097e)))) (q (q (q (w 0x52c022479f836e 0x29de0318c9094bf 0x27a253dc1210a9d 0x4945994a7f8166) (w 0x9144144a9195ce 0x17e409185709053 0x14c420c852a9527 0x188c13485d29537)) (q (w 0x26b618089ac953f 0x2a8e0e986d313d1 0x1882552cb130b29 0x27dc11b40bf817e) (w 0x197c25c8654955f 0x29ee53d8572956b 0x2ade39f84c10e6d 0x8ea55cc4c10c35))) (q (q (w 0x9f2561c17d03a6 0x17e2217c399085e 0x55430d4ab99572 0x10be21784f482ab) (w 0x2b1e30784c10d05 0x2b2607080e30a7d 0x68a52fc1bb14bd 0x2b860dd8ad58296)) (q (w 0x17fa518ca31155d 0x31a57ec607084a 0x185a063c2c3058e 0x28e434a42c79602) (w 0x227e44f86749473 0x28e420f84250cb5 0x28e658e8558883f 0x2c4e09281230a89))))) (q (q (q (q (w 0x153a58ec11d0a79 0x17362e685950236 0x1b02590c8eb0d61 0x5ec11d4b2d8416) (w 0x26be4d785d49663 0x22025a0c23d1501 0x38c2984881847a 0x7344824b5981c2)) (q (w 0x25f6053897c920b 0xa6c14c8011150d 0x15c408a8592950f 0x1b9c20d869e96e7) (w 0x185c09285548d3f 0x49430d4b778cae 0x4942af4b7f8ab2 0x15f408a859e9703))) (q (q (w 0x2a36546861a971b 0x2e6e31081230b09 0xe0a5d7c2071009 0x1a2a5dec2a90556) (w 0x47c2ad4b819702 0x1882589cb130afe 0x19525e2c6170842 0x187a5e6c67d0842)) (q (w 0x19ea5e8c617084a 0x279a5ecc655084a 0x1a7c32d49e787c2 0x1b9e27a869f8dce) (w 0x150a4a0c21d1281 0xc0433f4be580ba 0x2e6c3454bef8caa 0x195c210868a9737)))) (q (q (q (w 0xf5e0e083d69813 0x26c2608c409056d 0x4742cf49b18552 0x14243114c1d8c36) (w 0x29ec30e4c298a0a 0x5e448b4a7b9626 0x195c2808660986f 0x348c280868a987b)) (q (w 0x30fe11185bd02f2 0x310634185010ced 0x294a628ccd90755 0x2a842c64c5384d2) (w 0x315631486ab0bee 0x132620184f90991 0x19a501c5391405 0x1c444ad406782b6))) (q (q (w 0x31860928af098b7 0x31ae32b84fb0cc5 0x4a53cc14f14f1 0x14e450180dd81ba) (w 0x280e0918aa08a73 0x185c32e85e30af2 0x54c0fc4c6d8cae 0x37263ec1d5042e)) (q (w 0x5ec00940dd81be 0x6ac11e8ade81bf 0xb7c3bc4c8584f2 0x51c2f842eb85d6) (w 0x2afc3494c8b8d2e 0x47431045138a26 0x321413e4abf8b4a 0x14de29b8676990b))))))) (q (q (q (q (q (q (w 0x1662592cb2512b1 0x12f42be4c8d84ae 0x86c3c24c8f8b0a 0x6dc56f4c9184ae) (w 0x1d52649c25702fa 0x12f44ab4ca582d2 0x24740248c18994f 0x20f641e86609833)) (q (w 0x32a633084210d45 0x32be33184210d49 0x32c60a58b0d03f9 0x7d4009801f0351) (w 0x3341b7401f83a6 0x1a9c62686ae996f 0x284a65fc50509f6 0xa6c4da4a1387c2))) (q (q (w 0x1b961bb86e4936b 0x1b92664c3110679 0x59c0d146e585a6 0xb4c638866c999b) (w 0x334e1bb8ca698e3 0x19d266cc25713c5 0xdcc3404cdb970a 0x33961b98af099c3)) (q (w 0xec324879f00a1 0x13c434784e311fa 0x31bc2f986250426 0xbec1cc479f904a) (w 0x48c057858899d7 0x1e7c3478c6f0be6 0x1abc12c85ae99db 0x13c07e88e519c2)))) (q (q (q (w 0x1e7c34780d90252 0x2ec40288c6f0be6 0x2392670c8250ce2 0x1e7c34785a910a2) (w 0x2bc3388bb119da 0x1a3a3cfcc6f0be6 0x1e7c67083990f7e 0x14bc676868f09c6)) (q (w 0x19c45d880b3016a 0x1e7e63785f3015e 0x31bc2f98217184d 0x1e7e02888250f3e) (w 0x214609180050b11 0x197a670c79f09e9 0x2a42974ced9162 0xf4c3064cef815a))) (q (q (w 0x38c5254cf18072 0x33de17383fc9497 0x3e602780d901f1 0x227267cc96f0c49) (w 0xe4670489d84d2 0x2d765ae83a699c3 0x33aa67ec41d1139 0x32fc3564ceb8686)) (q (w 0x7c0fe4cbf8a02 0x33fe0be814b03f2 0x32c40a5810f0dc1 0x340e09a8b4d02fa) (w 0x13840c789210cbd 0x1a9c3478d030baa 0x341e2008b4d0812 0x2a92428c8510d1d))))) (q (q (q (q (w 0x185a552c0cd01b6 0x7545754d098a4e 0x964094823707a6 0xdbc3148595019a) (w 0x13b41c5837306ea 0x187416980390bf2 0xb4c27683691a12 0xe2e02d82f886df)) (q (w 0x153a575cb0b0c39 0xbca1b7caeb06de 0x5f46584aeb85f6 0x1b82585c18f0b7e) (w 0x63c08685bf02ae 0x342630e8aef09ce 0x153a686c3890c45 0xd3419e4d1195e6))) (q (q (w 0x23411d4d13862e 0xc5c1a04d1783a6 0x34661a8833e8683 0x27da68dc31706dd) (w 0x34760fe81fb02ae 0xc5c1b787ef0c41 0x347e30b80390bf2 0x1872611c34d1845)) (q (w 0x41c1e94d2586e6 0xe42fc80b31a4f 0xe469385f89a53 0x63c5ad85be9a4f) (w 0x17e4273810f0c3a 0x34a405a873b0072 0xe6c18c4d279a4e 0x34a610b81fa8633)))) (q (q (q (w 0x234e27988d30c39 0xe42fc84e71615 0x4244174b0b8c3a 0x1dd41e98d2b82fa) (w 0xb4c3108d271616 0xe42fc861b11a6 0x300403489fc91a7 0x18840c782d30b7e)) (q (w 0x349c2738b0b0c3a 0x2e7459d49fd8c36 0x44c09681290c3a 0xf4a585c61b09ce) (w 0xe42fc8b0b13fa 0x188402a839e93fb 0xe9c68d8d1f000e 0x349c01c85f90c3e))) (q (q (w 0x152585c4490c36 0x2ba419d4b3b82b6 0x1b841d483cb0562 0x34542df8b0b1676) (w 0x27f42a788d300b6 0x349c01c85f909e2 0x185c30d83170892 0xe455285f891a7)) (q (w 0x63c2df49fd8c36 0x1dd42738aa58c3a 0x27f64fe861c95d3 0xe9c585806b1a3d) (w 0x185c224861b0c3e 0x1fbc57986209617 0x16c30d80390bf2 0x185c034854f00d6)))))) (q (q (q (q (q (w 0xea44f78a3e973b 0x13c42768b9d0736 0xc5c22480390bf2 0x2ba44fe861d0c36) (w 0x1b841d48b8e93fb 0x2ba458589fd1676 0x112469380390bf2 0x1872469c8d30c4e)) (q (w 0x55c02a418f831e 0x152585c86f13fb 0xe42fc8d27029a 0x18a41418622973b) (w 0x116c28a81bb08ca 0xdbc2318311045a 0x13b4273861f0756 0x69c37086210c36))) (q (q (w 0x2e740d480390bf2 0xa0e469862515d2 0x5dc1418319171d 0x186c27984ed0352) (w 0x2ba45ce86e10c42 0x24141c0390bf2 0x34941ba81e08633 0x6e42a741e18072)) (q (w 0x25e40d381e115b6 0x2e7418c8aef0506 0x17e458583d30226 0x2ba430d8d270072) (w 0xa0e30e88d30c4a 0xf4c08981e115b5 0x273c4bc81a110de 0x1a4573854f01c2)))) (q (q (q (w 0xe42fc861d0506 0x1894574861b1a4e 0x2e7437041e191a6 0x273a141c0390bf2) (w 0x5f41418b390202 0xa0e01c85f90eea 0xc660ea86d310dd 0xf4a1b7c0390bf2)) (q (w 0xe42fc836f0506 0x6844e742839a4e 0xe42fc8b9d1672 0x1a468846d38eea) (w 0x153a56dc77500b6 0x165409481bb1a1a 0x2b6c0d38a2906ea 0x18741a5861b0da6))) (q (q (w 0x78414186210c4e 0x1dd408988d30c4a 0x36c59a85948507 0xa0c08980390bf2) (w 0x18741a5836f07a6 0xe42fc81e10c4e 0x234c312861b1a4e 0x52c55241e18c2e)) (q (w 0x139c0c7428389ce 0x16fc5738b0486df 0xa0c4f481fd06de 0xa0e69380390bf2) (w 0xb5c3bc84d704c5 0xbac24989c301de 0xe42fc83d303c2 0x1882175c2830eea))))) (q (q (q (q (w 0x189418b82eb12ae 0x7841b8861b09da 0x4241e942eb8c2e 0x189c291861c86df) (w 0xf4c08981e106e2 0x135e01c85f90506 0x1b3c0938519070d 0x28a41a1834d0ae6)) (q (w 0x7841b884d70c3a 0xbac14183d30226 0xf4a141c0390bf2 0x2b9c58582eb8206) (w 0xe42fc8d2701c2 0x34243ba44d78506 0xa0c01c85f909ae 0x186c37d861689af))) (q (q (w 0xa0c06681e106e2 0x189226bc4d70c42 0xa0c06684d7112e 0x13b430d81e106e2) (w 0x3745e041e18c32 0x12ac610835a81bb 0x5a42378283800a 0xf842208a090376)) (q (w 0x185426bc7330f32 0x30a448a861d1852 0x1e62291c7990c3a 0x1424283868d122a) (w 0x18e426b46d38a46 0x142436985070d1a 0x5a414144d78a46 0xa0e1f084410376)))) (q (q (q (w 0xac415983c90d11 0xd0c271833f0a47 0x85c2f480a702c6 0x15fc3338439094a) (w 0x1a3420788e913ae 0x18e4399861d0a0e 0x1b4e32b879909ae 0x1a2433385270ced)) (q (w 0xea432b82c10786 0x1b4c2378469055e 0x18e43cc82fb0872 0x1a34204868b081e) (w 0x1ccc26b861d0a0e 0x11be49686888873 0x5840b483c51776 0x1a3c1d483e1088a))) (q (q (w 0x1b4e33b866708d2 0x225e1f08ad10889 0x141c34680b90da6 0x234e31c89aa8da7) (w 0x15fc21c84090da5 0x141c346840f11a6 0x1e6439984d70c3a 0xf0c58044398cae)) (q (w 0xc9440046d38562 0x17743e080a7055e 0x8040b4821710c2 0x139c2718c4508d2) (w 0x1ccc1f08615081e 0x1e64614850909ae 0xd341fa48018872 0x10e428488010c4a))))))))) (q (q (q (q (q (q (q (q (w 0x234c369861691a7 0x102430d88010752 0x30a426b873307c2 0x10e428486190f32) (w 0x103c30a89ab0ae6 0x135c21c8c290a12 0xb5a21cc7990e66 0x29c4ff44d785be)) (q (w 0x1cce1ea8a548da7 0x1e662b980a70bb9 0x8aa400c2590a29 0x295401448d3839e) (w 0x24ec4ee83a891d3 0x13d248ac3e10f1e 0x10241044957890e 0x27763ba803a8413))) (q (q (w 0x28261fc82dd17c5 0x3212361c6c30d39 0xb041e14a2982fa 0xc8c30b40298052) (w 0xf0e0da881c8647 0x17fa552cafb1725 0xe8c35c485d90ba 0x31c417a4ad18d3e)) (q (w 0x2ba61078c0a95b7 0x2bbe0fe89fb0955 0x29aa580c11d072d 0x2ce60be8b0b8376) (w 0x86c2bd81170ccd 0x2e7614582550b3a 0xf42139c2730c31 0x23e433243d18226)))) (q (q (q (w 0x70c5ce82889783 0x9cc1e8c11307a2 0x2b45ad872284e7 0x36c03481111226) (w 0x199c091857b000a 0x5c30c82730b3a 0x12139c11307a2 0x1c2430c859d195a)) (q (w 0x155c33381250236 0xf64222427384e6 0x19b424585ee87a3 0x14485857a8e13) (w 0x17940c684f109c6 0x239c455490b84e6 0x1672473c2730376 0xdcc1ba86751002))) (q (q (w 0x239c651480186e2 0x9cc56986531002 0x242c01d870309c6 0x31bc286803509e2) (w 0x225a473c6670bca 0x9cc234878f19d6 0x2e7601182bc9217 0x29e46318a630f6d)) (q (w 0x23446794a63829e 0xfa431889d508aa 0x220c337840308ca 0x298c27484e30c62) (w 0xc2c2868c63006a 0x12942f28c6f188a 0x1cb2600c703043a 0x2bc42ab8c0b843a))))) (q (q (q (q (w 0x2b4c33386531002 0x179463784e304e6 0x239c30c80350e06 0x30a6002835a91cf) (w 0x31bc31883a31a8d 0x143438183dd0bca 0xf743188d4698e3 0x1e3c66386189947)) (q (w 0x331e1ee81ab18c6 0x19bc0d88c010c31 0xf740d58c290f82 0xec6388cc70e12) (w 0x179463788e709e2 0x20da600c50d0e06 0x18640d8866f1216 0x300423586671712))) (q (q (w 0x6ac2f28c6f09c6 0x143438183dd11ce 0x2e2663884f10076 0x1e3c1858bb50fa5) (w 0x5dc0d3802310fe 0x2efc53c87090736 0x2e2464d8b8f14d6 0x143427484ef07ba)) (q (w 0x6ac2f28c6f0e06 0x1a40d344ef91ce 0x239e20b89888fa7 0x31141618b9d1609) (w 0x29e447386750f1e 0x10e433683dd029e 0x5f417048e794c6 0x239c1d18aa71313)))) (q (q (q (w 0xd42778a6312be 0xe8c65148e78856 0x2e262588cba94c7 0x1862600c2570cea) (w 0x19b4600843918a6 0x2d1c2e3841d14c6 0x13bc139823d11ce 0x11a42cc48e7806a)) (q (w 0x19b425886751803 0x10ac531889d18df 0x326c63784f4913b 0x2276215889d0076) (w 0x10742888b8f0075 0x10e44af8619113a 0x194a288c8e709de 0x70c3368557180a))) (q (q (w 0xa1453186750356 0xf74288821d188a 0x13bc5c4451191ce 0x239e27784f4913b) (w 0x41c0848b3b0f6d 0xd44af83d3168e 0x25564aa866494c7 0x105c33984ff09de)) (q (w 0x298e2888a630cda 0x199c0028b9f0315 0x19cc27f82730ca6 0x21ac53545118a22) (w 0x1444435c17d029e 0x144601a8a630746 0x298e30c874d1909 0x2af4649843912be)))))) (q (q (q (q (q (w 0x9cc318817d05c2 0x2a62602c42b006a 0x18644af843904e6 0x31bc48c84aa98df) (w 0x6dc0b4816d0aae 0x246613981ab0372 0x31c6277895f09e9 0x19d427c84b10832)) (q (w 0x2b6463f8012990b 0x76444e83d30212 0x19ac20c80350c62 0x227633a85111232) (w 0x1174606846511a1 0x13e4642889d15ca 0x19ac33a84b10806 0x22762888c050cda))) (q (q (w 0x8042cc84950ce5 0xd45be8257170a 0x166224ac42b09de 0xf3c401842b1096) (w 0x13bc13986730e9a 0x125430c895f0872 0x19ac6028919113a 0x34840d144958a22)) (q (w 0x16641168b0d1097 0x31ba468c4690f0e 0x1252637c619036a 0x301448c889d11a2) (w 0x28fa24ac0350856 0x1b842528455021a 0x6dc0b0816d18de 0x5f40dc8557161a)))) (q (q (q (w 0xd428884950756 0x106427c8bc0913b 0x10e453144f98cd6 0x13e433a8c931a42) (w 0x58c27782730c62 0xeac0be889d0346 0xdbc2888035092a 0xeac0be889d034a)) (q (w 0xdbe2888035092a 0x273445788010ce5 0x186224ac2730406 0x15ec2ab84950e5a) (w 0x1994333800500ba 0x179401a85c70ca6 0x13e64c78664892b 0x10745a3850509de))) (q (q (w 0x199c400c6710b8e 0x275c28c4495892a 0x22761398bde8a33 0x179430c81b11055) (w 0x6cc24a872d0b8e 0x2d1c2f28147092a 0x20020d9c5c7083a 0x199c0d9866b0a22)) (q (w 0x80444e85c68367 0x22bc33344958366 0x15ec10085110cd6 0x268433245118ce6) (w 0x19cc27f85110ce2 0x140d9841d168e 0x125430c821d0b8e 0xdbc33841b38366))))) (q (q (q (q (w 0x106c27c44958366 0x194c4af843909de 0x105c47344f9892a 0x199a25bc66d096e) (w 0xdf451245118a0a 0x992400c51104e6 0x336c3398c8d08ca 0xa1410088010cea)) (q (w 0x15ec095859d0856 0x199c0988557025e 0xd40d983d3036e 0x95c64a867484cb) (w 0x144425b866704ca 0x125433684f9006a 0x125620b8b8884cb 0xe9a1b7c36f0365))) (q (q (w 0x5f412b82e11866 0x1c9c08189c285c3 0x144659d81a8896f 0x9941b782e1096d) (w 0x13e401a842b0366 0x99660689f88367 0x207a170c2731039 0x26c4187436f82fa)) (q (w 0xf3423284451082 0x199c5d0826d12b2 0x15ec14481310256 0x307c20782011922) (w 0x6fc12b848d050a 0x32741b7827509ea 0x13e62808666896f 0xdbc33684ef096d)))) (q (q (q (w 0x13e401a81b30cde 0xf1c1608b9c896f 0xf640a783d1034e 0x13bc4b38652878f) (w 0x19bc1b782750cda 0x257c27c80350366 0x283c27a44b7896e 0x257c21c84ef0e4f)) (q (w 0x2e3c0d9866f189a 0xdbc13a84b70ce6 0x9d60d9866f006a 0xf5431889d5126d) (w 0x276c4dd436f8ce6 0x12de3398631093e 0xdbc25b89d517cd 0x19cc1ea82750c62))) (q (q (w 0x18621b7c1b30cde 0x6ac0df895f1532 0x19bc27b848d04e6 0xd40be8a6b0366) (w 0x6fc40e8618896f 0x19bc2f282730356 0x2cec0d348018366 0x12dc4008836903b)) (q (w 0x19d40d9866f06de 0x1fb43eb436f84ea 0x6fc33a84f702fa 0x6945868b22896f) (w 0x23b433347ed837e 0xa1411e82550b3a 0x6fc3f684b70402 0x6cc337803509de))))))) (q (q (q (q (q (q (w 0x283c63844b78cea 0x19d427b803502fa 0x333451487d69003 0xd413986311002) (w 0x19d427b81b30cde 0x12343a6861912be 0x12340d582e0891b 0x19c42f284b70c32)) (q (w 0xb861b78275113e 0xb4432987ad05e9 0x111402d83ff05f6 0x19bc66681a5176a) (w 0x5f439342f58366 0x257c66a82f585ea 0x6cc01a84ef0872 0x19cc1b78275113e))) (q (q (w 0x5f45da43ff85c2 0xffc246c7ed037e 0x19bc01a82e10ce6 0xd2170c2750366) (w 0xffe0d9866f091a 0x10e427782f50069 0x119c33983ff12be 0xdbc17081bb0cea)) (q (w 0x6cc3378275113e 0x2ce41d342758ce2 0x19bc01a82750752 0x1aec48a42758366) (w 0x1c6420484df183e 0xb861d483a707b2 0x155a17ac2051135 0x13bc66f436f8f6a)))) (q (q (q (w 0x321c13a85c7168e 0x13ec33342758ce2 0x313427c867287ff 0x6cc33783ff0cea) (w 0x199a13ac2750872 0xbec3398273196a 0x5c410d8c4d088a 0xd412b81c5050a)) (q (w 0x1992246c1b30cde 0x19b421c865312ca 0x18c40dd8adf02fa 0x12344af803509de) (w 0x199a25bc1b30cde 0x1ff421c83e11216 0x257c21c827504e6 0x19bc11e848d0c32))) (q (q (w 0x200a25bc4b70366 0xc241b744f784e6 0xdbe139863112fe 0x155c0d583090889) (w 0xabc1f187b504fa 0x19cc3a6836f081e 0x9cc318846908da 0x9d40d9866f0bca)) (q (w 0x123430c895f0872 0x25521b7c4b70b8e 0x136c204866d0846 0x257c30c84f70b8e) (w 0x6cc337848d0872 0x8fc3a643e389de 0x19bc1b783e30402 0x12dc24682750366))))) (q (q (q (q (w 0x9cc1f087fc847f 0x19bc11f867507fe 0x14721b7c6190366 0x20409f81410a36) (w 0x51c0f481ed076a 0x4fe2588bb88103 0x23720f4c23d06dd 0x9cc5268667173e)) (q (w 0xf8411f867507fe 0x16740d9866f038a 0x7a601a81e904aa 0x199c33986f104d9) (w 0x1d7452683e10af6 0x7a44af83d304de 0x6cc33780350bca 0x4fc2e341e9879a))) (q (q (w 0x9cc64c413f968e 0x9b611f867507fe 0x257c5a381710f09 0xdbe0f481b30cde) (w 0x18c456f87851001 0x19cc0f48035047e 0x5c40d9866f07b2 0xffc21384f487c7)) (q (w 0x13bc1b7823f0cea 0xf6433583e30b8e 0x2021f1c1b30cde 0x303c2e3826d0496) (w 0xf8c27584b10cda 0x19ac14286190e9a 0x179431883d902e2 0x9d422484ef0446)))) (q (q (q (w 0x6cc337823f0cea 0xdbc0f483cd006a 0x7a65108ac08103 0x6cc33783e10101) (w 0x109c371408182da 0x9b60d98cd48497 0x8fc33a83ff027e 0x11d209fc66d09de)) (q (w 0x20413a866b0746 0x4f42ab413f827e 0x171c09f81c71056 0x19bc2f281ab04da) (w 0xffc5e0413d8366 0x9bc11f867509de 0xa209fc5e5084e 0x111431887d70746))) (q (q (w 0x20409e813f0cd6 0x6cc3378275047e 0x9b6070899c827f 0x9b451f8ad90e21) (w 0x5f40d181a50042 0x9d411f80810fae 0x4f40d9866f0c62 0xd601a813f0b8e)) (q (w 0x1e6c0d388991739 0x176a09ecbbf0103 0x189209fc03907a6 0x2bc42f440ed81da) (w 0x8fe27d88dc8367 0x9b62c881170add 0x50a13ac3130675 0x32c20a1c25104a6)))))) (q (q (q (q (q (w 0x1b4582425182f6 0x52c0fe89e90a62 0x2d64598425384a2 0x94c05980b50a62) (w 0x7a1b7c25303e6 0x7e0fa81a90086 0x31921f1c17b0fe5 0x94e1b782530c8e)) (q (w 0x5ec035814b0351 0x24c4356425384a6 0x32821b7c5f30c4a 0x2ccc0d443ff890a) (w 0x52c0fc81d302f6 0x7e40fe81d317ea 0x29fc2a1440f8296 0x2c34582817b00da))) (q (q (w 0x15c2207c14b081e 0x1c62236c605146e 0x250a246c1e702da 0x4ac3f544b78566) (w 0x58437044ef84b2 0x29aa27bc17d034a 0x29b41d3823d0ffe 0x158c00987ef024a)) (q (w 0x13dc034806b00da 0x1a3c32484ed09c2 0x13e609a8b4d02fa 0x19c455a8bb10315) (w 0x1a3c270800510a2 0xdd4580418b89f2 0x137c17d82590b52 0x62c3538409091a)))) (q (q (q (w 0x2d3436e813509c2 0x2ad20c5c68f0d02 0x9643ee44f98602 0x102421a86a68a37) (w 0x1b7427584e10802 0x2c467d4435969a 0x3b421a89868163 0x10d609a86dd0316)) (q (w 0x10d418381310ac5 0x1fac40986a70d1e 0x2d340c580ed04ae 0x1ab2183c1350dba) (w 0x86c2638b850fc6 0xc1c0d582850402 0x3b412b884108ca 0x4d427484e10316))) (q (q (w 0x31720c5c68f0dba 0x13e4353430784ae 0x2d3436e82fb03ce 0xe5c0d584358d1e) (w 0x62c1b8868f09c2 0x1a3c27083968a3b 0x2ad22f2c18b06e2 0x100420486a71242)) (q (w 0xec3478b4d0dba 0xb8439046e389da 0x192455a84d707f2 0x2d340c083710d1e) (w 0x62c36e86e3026a 0x13b427088348dc7 0x138421a83968de3 0x10d60c583710d1e))))) (q (q (q (q (w 0x1a9c0e18a250ac5 0x10d40c58371038a 0x1c66076868f09c2 0x1c6227cc4f90bc9) (w 0x1c6428e86f10dc6 0x71c4d1848c8bcb 0xff416f851b070a 0x10d40c581350bca)) (q (w 0xb7e36e8b4d0812 0x8e44f180e31561 0x5a432481350dc6 0xe1621a871902c2) (w 0x135447283430959 0x1b7409a838504b2 0x5a40c583710d1e 0x10d438c827102da))) (q (q (w 0x8f46838c1e8317 0x1a9c0c5827b06de 0x13b4270803b05be 0x1c64138851d0dba) (w 0x6ec27c86a68317 0x62e21a868f0316 0x131c08b84ef0b51 0x4d4428800501da)) (q (w 0xb7e0c5868f0dba 0x3b408e851b0b51 0xb7c0be8d0319b2 0x1b7409a868f0316) (w 0x146c2cf418b969a 0x12e436e8677023a 0x4d45a6817d0316 0xa1c10889e285bf)))) (q (q (q (w 0x44c16f80ed04ae 0x4d45a6817d0dba 0xb7e31a8c928423 0x77c0b0801f03f9) (w 0x13b4270827d0402 0x1b7410882df01da 0x5f453682351386 0x18d45a68c0f0356)) (q (w 0x7e0c584b9026a 0x18c53583a70fdd 0x18e27b817d0372 0x59c5978a4f0cfd) (w 0x5f427684e10346 0x8f410882df01da 0x1b7400f80630ab2 0x62c25c8135169a))) (q (q (w 0x138400f823d0ffe 0x84416f80ed09da 0x1b745a6818b0972 0x6d433f401f826a) (w 0x3b40318b2f0ab2 0x303c0d1825702ce 0x12e431a86dd0356 0x4d45a6817d0316)) (q (w 0x5f45868cfe8423 0x8f44e1804313c6 0x18c2ac811f04f6 0x18d427684e109ee) (w 0x2d340be818b0972 0x84400f84c7026a 0x7c64980ec803f 0x18d45a686dd026a)))))))) (q (q (q (q (q (q (w 0x19da00fc18b0972 0x2f7c33f4043951a 0x47e00f800480c7 0x207a108c25912e1) (w 0x6ac0d8867f16ba 0x1384021827a85bf 0x8c416fc2df047a 0xec09a825701da)) (q (w 0x62c25c84ed003e 0x7c00286dd169a 0x13b42708a5286df 0xe9c1fd8558870b) (w 0x12e432a8a091246 0x13b400f803b0316 0x102409a825701da 0x19fc36e8b4d091a))) (q (q (w 0x5dc0028043070a 0x62c25c836f0476 0x8f4276801f0076 0x1b7409a825701da) (w 0xdbc11682de86df 0xec09a825701da 0x62c25c84ed003e 0x7c00286dd169a)) (q (w 0xdbe0c08adc85bf 0x8dc0fb81510ee1 0xfee0a88ab0870b 0x1fcc1c28233155e) (w 0xdbc0c584b90c6a 0xe1609a8b4d05be 0x29b439b863507f5 0xdbc0c584b9070a)))) (q (q (q (w 0xe1609a8b4d05be 0xfee27684e10dd1 0x137c21ac4d707f1 0x10a26ac36f0812) (w 0x135e08f818b0972 0x13e616f8113050e 0x7142ac84050cfd 0x822202cb7d0386)) (q (w 0x10242468c1f1842 0x10140768aa10cfe 0x13e433b8665069a 0x2d3436e83850bce) (w 0x7c01d818b0972 0x131c16f813509da 0xb8426a4385823e 0x3b426b80630c6a))) (q (q (w 0xec0c584b90dba 0x2d3416f84ed003e 0x18e1c28201026a 0x119410e8b250d05) (w 0xe14100811f09d2 0x62c25c80630cee 0x19fc20087e681db 0xc0c0768b8709b6)) (q (w 0x138409886770ab2 0x62c25c8b4d09d6 0xb7c276801f0076 0x1fac55a86dd00c6) (w 0x1cf200fc2df00c6 0x14bc24187371a26 0x240c0e981d50146 0x7c27a40639556))))) (q (q (q (q (w 0x47e3d8868881db 0x13d409ac4830f3d 0xb7e15983408317 0x18a16ec2dd19ed) (w 0x5ec5704063816a 0x171c4ff85c88683 0x9a40f043858baa 0xe1425cc4f5080b)) (q (w 0x34142028a2a898f 0x135e27a84d597d2 0x7cc0ea83e1185d 0x10e400f84c689f3) (w 0x207c20f8051098f 0x28c4fd83c9074e 0x12e228ec343189a 0x14400f83851886))) (q (q (w 0x8b40c082e111aa 0x279c21c83430a3a 0xd0427c8c4d07c2 0x3c0fa80a303aa) (w 0x10e425c434180c6 0x13e6447868c870b 0x1df428ec2570e51 0x14434f84c68bcb)) (q (w 0x2d6c57c805109ae 0x2bc00380a3021e 0x10e434f83a9003e 0xd040fa81d50bca) (w 0x12e42e944c780c6 0x13544ff44b98872 0x17542e485c70076 0x4d41398c5289af)))) (q (q (q (w 0xdbc11e801f19fa 0x48c42346dd8872 0x135e36e84d68dc7 0x1e0c2df841d0709) (w 0x12e226bc01f09ae 0x19bc2e9813514de 0xe7c2f2801f09ae 0x7d405181d5098e)) (q (w 0x18e03180af0682 0x1a321a0c13501d9 0x7f225cc93d11ea 0x18c0ea8217162e) (w 0xc5c6538540898f 0x174e26a839489af 0x7542f2c8fd0dfd 0x95411e851d0f26))) (q (q (w 0x175c4d788148dbb 0xec2ec85cb0b1e 0x8f428e81d50dba 0x1b761168ae104aa) (w 0x24ca374c1b715a9 0x95436e86e90bca 0x754394823d045a 0x1474263851d0f26)) (q (w 0x7e40b08b688a3b 0x1faa28ec51d03f6 0x83c28e45e58206 0x31dc36d81868a3b) (w 0x52c10780450346 0x31da36ec51d036e 0x52c1078083136a 0x19fa374c4d3036e)))))) (q (q (q (q (q (w 0x1ba457446f193fe 0x69236ec6dd0a3a 0x252463b46e98212 0x6dc0a5820f0106) (w 0xc0435546dd8dba 0x1b5e23d86d68603 0x13d229bc5370cad 0x147436e447988f2)) (q (w 0x1ee408781fc8dbb 0x1b7636e82130296 0x84c28e8a190509 0x1bfc14087288dff) (w 0x1bfe42f868a8503 0x1a2420a8487020a 0x181433388750552 0x11ac47e845506b6))) (q (q (w 0x25d4289891b094a 0x2d24395816102da 0x14742de82811282 0xa0610986dd000a) (w 0x1c660b08ca51435 0x147438c8bfb0515 0x2da2390c2810426 0x47c22647278426)) (q (w 0x47e28e81af0d1e 0x141430584fd1911 0x34a40e6811f11fa 0x1b742de80510e4e) (w 0xa1411e85af189a 0x41428e81af0426 0x348423284d30cf2 0x1c641428721162a)))) (q (q (q (w 0x84c28e86dd0502 0x47e3bf8260820b 0x6be47e86ff0c09 0x156c345805d0fd1) (w 0x240463d42138c0a 0x30f41098bdd0ce6 0xbec0d784e70f66 0x54c59784450dfa)) (q (w 0x41c0fe814502ce 0x714395872d0226 0x2e7c28e85bd023e 0x41436e820f000a) (w 0x333c33b411f8e52 0x1e5447e86050a3e 0x1b742de811f14de 0x26a082c1050a3a))) (q (q (w 0x1404302411f862e 0x31aa0d7cd23187e 0xe52107cc3d189a 0x1ccc32342139186) (w 0xcb43e0835a84c3 0x2302140c92517ce 0x782226c5711186 0xe5a28ec267170a)) (q (w 0x139c0db851d0dd6 0x4ac08980390bfe 0x31cc32b8131127a 0x147613381e103c6) (w 0x24f428e86df0731 0x195c098811309ce 0x7840f18c73025e 0x2374331451d84ce))))) (q (q (q (q (w 0x17fc27382570c8f 0x139c32346798072 0x25642328a9c8c8f 0x191c41f84451346) (w 0x198436f82070cf2 0x166c098811309e2 0x4bc2bc86570256 0x7840df81e318e6)) (q (w 0x1952323c51d04ce 0x31345da467993fe 0x99c0f081bf0c8e 0x5f437446478a3a) (w 0x17fc28e81bf0c8e 0x7840f1803918e6 0x147613785c504ce 0x191e0318a0713fd))) (q (q (w 0x195a36ec15313d1 0x178c20284e711fa 0x17c22e2c51d0b8a 0x14742f146df982a) (w 0x1ba64fe86e08a3b 0x1bae28e8c570b89 0x17fc2e281a10475 0x3840e981ff0072)) (q (w 0x1ebc28e80390bfe 0x9442e286eb00da 0xe42ff851d0b8a 0x17fc0bd81a884a3) (w 0x2cc3d7876f0072 0x63428e8251016a 0x38c0bd8a830b8a 0x94405a80b30f5e)))) (q (q (q (w 0xe42e2851d0bfe 0x14760a5887a84a3 0x17162ad85010ac9 0x1c1a031c06303f9) (w 0xa6444840218042 0x23c14cc0130a42 0x18e03181f8811f 0x123e27684e1091d)) (q (w 0x1bae0a8821700c5 0x169237fc1b5076d 0x161445082591296 0x54c4a78201042a) (w 0x2d3411e84ed09c2 0x3423147078c42 0x1c1c5a683ab12b6 0x95c45047078462))) (q (w 0x252c2c247078e0e 0x13b42708201042a 0x345c07185408e33 0x169438c8c1b03f6) (w 0x228412b82590c42 0x8f45a6870710e6 0xe0f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(10,119309226336310),(11,12886425686),(12,562985691508981786),(15,1982587),(16,1094477526070321287),(20,1044962122311278786),(26,1491030),(27,954875284208885897),(28,516155),(29,11677450286),(30,75263491412736369298186390),(31,134156727894228),(33,105563317551137),(34,96768768655499),(35,129207784038539),(37,4353895520541424082966),(38,9335174031757284933784),(40,16242229367),(41,122407096840672632358789126),(42,56523739179593322934091839),(44,15503646873),(49,1121499123901980838),(51,1040428282691068039),(55,16643973198),(60,106115490054297),(64,8892371089952704159910),(65,1089973376754573487),(71,73449180359634182921601158),(77,4243233078744013488178),(80,126456051982451),(88,824242854582894678),(94,26597548735744645909323783),(95,128655746359360),(99,7416487435122425118868),(105,614076294640081489210523516990),(110,73450914385105060206190726),(111,7158178969948368552070),(118,1089941486487584830),(121,8855301930079440609313),(124,8117288054694178070667),(126,56825417187140972361957516),(127,136355146326136),(130,1581239),(143,4243233078744281964594),(153,517946946456313882),(154,16241320023),(155,7121285486749087408273),(156,16174817433),(158,72846414748464226365735087),(159,100066296062006),(160,194621209395299),(161,14315236406131708674077),(164,194621209362531),(170,864776896872423488),(175,1099011914909302966),(193,139101174431901),(197,8928800659505318387774),(199,864791742359535663),(200,606627495841284146276619214903),(214,96218408689806),(215,9150639005139001679915),(217,55010847573323097145868305),(232,36876591447815424607707186),(240,12885426239),(243,1139543212648169648),(244,616567893004764974338412437542),(260,9335137998013873062076),(262,136905372663961),(263,132504104214606),(264,139100771729565),(265,56220658998792749119389728),(274,9335137998015013798062),(275,623996738809106552687289917472),(276,549472143847800858),(277,549471593488007194),(287,563003285641101341),(288,36574359938868021761269782),(292,1085496716571312273),(293,3800308532600855978026),(294,106115221553305),(296,639039),(297,1080966727188471920),(304,136904701403248),(306,76473487395749537106067631),(309,139104396075234),(310,6715317487941540298785),(313,704545),(314,160629894382547443879281153818676974141446),(320,9187564043223495475352),(321,1121528814205829329),(332,8965959893568273334406),(336,1139516821147566234),(347,132506990485680),(349,15436677319),(350,13423403142),(351,4058639516323945988113),(354,76171514199765411928932528),(355,126456722677824),(357,4243192539750297198647),(362,4464621029226359283768),(363,13691871370),(365,9187573050975391776947),(366,129206643695786),(367,35667554893689309088047126),(368,9335142504913243226300),(370,1139543212648005808),(373,102816552280127),(378,4464404833902378016800),(384,9298239945236414079055),(387,1139516821147615377),(388,1085484072456175761),(389,138550679928951),(393,2028466291749516060052333485178886),(394,1094504467595583690),(396,133603213631638),(397,102264782938136),(398,16242082003),(399,14228807826),(400,16242073746),(401,1116998272918601785),(409,1085473625417687185),(416,1089941485950525502),(418,8966176081197418266670),(419,122408203798455938494070850),(420,851243555451494426),(423,4722915982504236662839),(425,9150422813660022513722),(430,16644776088),(431,106114684551321),(434,8633945489401927565418),(438,414381198463688730),(439,129205234262155),(444,14564352151),(445,4612185971318447603792),(447,139101174210713),(448,138554706968699),(450,864758206584176687),(451,16913244316),(452,508960090112655377),(453,644075225155715142),(457,4280162600086766542898),(463,129204361674891),(464,12282175623),(466,68613440138143526198296711),(467,16242229475),(468,16242262243),(469,15705358563),(471,1085473625686122641),(475,544997684567400496),(477,7084391993652456505407),(478,72846377854976078946623630),(479,129207784259722),(481,4464621008333423509521),(483,1085494518957342895),(488,132506654998704),(489,102816552321087),(491,1085494517279613073),(493,436899196600541213),(497,7158178974346683703447),(499,3800425643785434161174),(501,2596457949944827000563421409927250),(503,8375371309099063795754),(506,517963990832963654),(509,4538407984628328947744),(511,4722915985253485469751),(514,12885418031),(515,562985691509096496),(519,842273747377455120),(527,15705358447),(535,21270122678718304475071195484671901728),(536,131957100691567),(538,1062978719844114570),(540,1572993),(541,3800421136337515962385),(542,138548129783824),(543,1121528814205796553),(547,76171219020335036124201136),(549,102266796621887),(550,460559638149175316563876069431),(551,4353954082180255375410),(553,1139532215182966941),(555,128655343706198),(559,12282355865),(561,133605830836370),(566,56220658998787250755944480),(567,69517477811373728655401039),(570,127558852821169),(572,74962330076136975482339390),(582,139104396075216),(583,4538444013425616412704),(584,133056611369071),(585,8929066404873044705419),(586,563014832191529022),(593,1139543209359646895),(599,1035930174715650106),(603,3800466176182080430105),(604,16107307089),(611,1135044007845879987),(612,4612235521361185693788),(618,864786796168028223),(619,4746445367458847232324928822501455),(631,139101174456477),(635,129205167054990),(636,131951596798041),(638,8855491099955487432747),(645,14351864145614343323654),(646,15436529783),(647,102266796204086),(648,69822365953251805557276735),(649,16913399937),(650,1139547611231649980),(651,783706608773414958),(652,76473745663660875314561177),(653,139100771664029),(654,1053944579668443311),(655,16643973216),(656,124804368777350),(657,8560036900521772703815),(658,9298023757610289201184),(659,3948067152569081397327),(660,100067236380735),(661,1035908187906162790),(662,9335137998014409965762),(663,1089951383434608754),(664,1080944184179867760),(666,1597526),(667,1053912689468506174),(668,73449401725068867697614982),(669,626470506366937841476809498769),(670,702641815480746012),(671,1116972981198831736),(672,1053922586415644778),(673,657604719695413264),(716,1139544862251368636),(727,1139547610426065079),(728,8633724813569472331824),(730,1094501715594903735),(731,100067236323391),(734,12483674158),(738,136349106577424),(742,864776900026572833),(745,475421568967125974422859014176),(754,12953551003),(757,3800470679781707800623),(768,136351924822074),(803,254561620178247718449710050632291886243862),(820,9335174031210079256728),(828,517962341498339350),(847,16108044399),(857,783705507583754289),(858,1080969473349263407),(859,508960089509019718),(860,16108011631),(861,121510599205058),(862,544997684231815238),(863,131956831797359),(864,4722659247634904252433),(865,138553901146214),(866,1139543212648358081),(867,9150620950603217240134),(868,16912957563),(869,1058439927119224895),(870,106115422896285),(871,12416393279),(872,9298275991627162722397),(873,4243161012903638130713),(874,12282380438),(875,4722915988552222040126),(876,544971292731129894),(877,15839617219),(878,1040434330541932691),(879,594266229593942951748442701853),(880,1058448728514674830),(881,5608319158497346854945),(882,4612167953620597694493),(883,8855491068070321897534),(884,71031291808897980530016319),(885,136901748514951),(886,4612194960923368480800),(887,4722803380417380687889),(888,8854955130916289830934),(889,105565599940671),(890,15704998011),(891,102266795728959),(892,15436030071),(893,481935743771074586),(894,16644882551),(895,4464621031976145002513),(896,136351656632407),(897,16644489335),(898,74959009274894138131316768),(899,579413067030441300048688930922),(900,128655075237994),(901,102266258858047),(902,623996738956680505276966297632),(903,9335137998011658223760),(904,8965991420966902775942),(905,4612217503663067455550),(906,34156212980577554080808998),(907,792729752423284875),(909,127008761127095),(910,1139547611231568050),(911,1139543212648317130),(913,80273610948694),(914,96768768483463),(918,12953518225),(919,851266649558089786),(920,702645114417979425),(921,136905372786883),(922,977343248056188945),(923,80273610948698),(924,1134987379708313724),(925,864771402066083904),(926,80273610948704),(927,837749804301860922),(928,9298028310144627245212),(929,1040432131049119914),(930,3948013104425213616154),(931,138555109113975),(932,105565331054656),(933,819735405792378934),(935,116560246276245),(936,1040432131183337622),(937,136351656386614),(938,1139547611231355057),(939,4722884457306039967806),(940,1121496924475826326),(941,1134990677303369817),(943,136902150955153),(944,136351925067834),(945,105560700477504),(946,131954281144384),(947,136903694680231),(948,1139516821147631770),(949,106115221397649),(950,106114684608672),(952,102814740168794),(953,1058448728581857446),(954,105565331505215),(955,15906709713),(956,1062978718233223343),(957,105565330866239),(960,136351656632416),(961,133053792837696),(962,1085473625686343855),(963,1139547611231699122),(964,1094504467595583658),(965,15436013658),(966,8486186877131357364311),(967,1139547611231748312),(968,6715177846115918069792),(969,16913465473),(970,16644964481),(971,16643973210),(972,7084369463005371957271),(973,132506654916783),(974,136351656714294),(975,16241320050),(976,1044962120432017583),(977,1040432130981970062),(978,1134992872366907451),(979,79170877382671),(980,105564794118208),(981,15503745190),(982,15435948118),(983,80273610948686),(985,136354877939814),(987,106114617491598),(989,702645111263707169),(990,102816686727315),(991,1089950282312065105),(992,132505715417264),(993,131957100232815),(994,623994320957467323428940480545),(995,16912711773),(996,35666521691354353029660697),(997,39880004305818107918220651356184313918),(998,1121524412534620214),(999,1089998115900424375),(1000,6494024117452704669832),(1001,96768768655505),(1002,138554371817681),(1003,1135039612953886896),(1004,1135039612953501872),(1005,508966138500882511),(1007,102265051635847),(1008,1035927975893524519),(1010,103366643761203),(1013,12953551008),(1015,1058470169796796554),(1016,6789199044230358679700),(1017,106664910053514),(1018,477900472245689502478828929116),(1019,4612194984015663169596),(1020,9298023807094353002650),(1021,376370346302662927150102134806),(1026,571996609764109536384279568406),(1027,76171477310785256680177726),(1028,1116992773347090489),(1029,9298212957725321977899),(1030,9298028310144627376284),(1031,1080917242789150752),(1032,8633923006042299809963),(1035,33249260347934903093248014),(1036,129207784136843),(1037,1116981224716836919),(1038,69822365957758153963716671),(1039,1139543212648317098),(1040,4501523500931586908186),(1041,12483256398),(1042,16644980855),(1043,131953878589552),(1044,4612208489316584267835),(1046,139100838338653),(1047,11745443982),(1048,4353697344013394558998),(1049,102265051127866),(1051,1135039612953878704),(1052,35666521691354353029759001),(1053,684599925757370391),(1054,1135043461780512846),(1057,9298280541961001042096),(1058,1135039612953878721),(1060,15704383535),(1061,76473745663649878990250154),(1062,55616491367525793297227912),(1063,5571448169104866164774),(1065,16175169744),(1066,977397681063780546),(1067,7158165463547801387146),(1068,9298280542513307254996),(1069,70424282919606135317520431),(1070,56219330774669348005593143),(1072,16712106200),(1073,9187451427393683931302),(1074,4612167954171159003215),(1075,4612194985665601798224),(1076,684627416971264024),(1077,1058472921193210031),(1078,4722915986902283313214),(1079,1094477526070509718),(1080,8892389116999019921579),(1081,1094477526070542490),(1082,127008761110705),(1083,139104060383445),(1084,9298253512661957206095),(1085,1053944579198673062),(1086,1116994972370542650),(1087,14564253830),(1088,6973418749048488607773),(1089,1121528811387101368),(1090,553978492321464352),(1091,4722803382616873762841),(1092,4538335941879778246681),(1093,9298240006267967471818),(1094,9297861653862831333457),(1095,1080947480969617497),(1096,1094498968359362743),(1097,563016481593212990),(1098,4612235522460495913022),(1099,136905574195408),(1100,127007620407462),(1104,16913350779),(1105,100063276326966),(1106,132506990739649),(1107,128653061865561),(1108,1085474175173714095),(1109,1121528813870252208),(1110,131956831346800),(1111,4464621029226963206169),(1112,4722915986900672561199),(1113,1121528814205984976),(1114,126454307151900),(1115,436896998114123801),(1116,15503999174),(1117,133606435250374),(1118,626472924366164548418442690754),(1119,4612235510914348630090),(1121,837753100084912186),(1122,3578961118364319547417),(1123,693638465322098830),(1124,702645111263797276),(1125,4464643538427195088921),(1126,680108420825276486),(1127,4612122915973982584861),(1129,4501523500381562552346),(1130,132506655146167),(1131,4612122903329330626585),(1132,138554572234864),(1133,684600475714789463),(1135,4722803382067185057821),(1136,576523981604839483),(1137,8523269561548874596490),(1140,127558852821192),(1141,563003285842886688),(1143,460557825498482313298187305070),(1144,76170997470230226033410202),(1145,623996742129709650333498073144),(1147,4722803380417313636369),(1148,4722929497701635285054),(1149,9335151513212546416811),(1151,1139547611231781084),(1153,100615448510488),(1154,54103895071279337860964374),(1155,562999985160208413),(1156,4722803382616941142041),(1158,1121530462130856089),(1159,129207850950711),(1160,4722911482202070376473),(1161,86321931640974),(1162,1139547611097522392),(1163,481939042305957930),(1166,1094478076094898330),(1167,109413756493959),(1170,1121530463808970936),(1171,100617193570454),(1172,4722803382616874033177),(1173,139104933011672),(1174,4243215057748501389391),(1175,116560246309013),(1178,116009685147786),(1180,136904768684199),(1181,136904701657304),(1183,136904701657271),(1184,136903694753952),(1185,436896997308817433),(1186,9298276039463032807607),(1187,819750799357239312),(1188,138555110088899),(1189,38688024583653881836445721),(1190,5050916748228279694518374927654944),(1191,1094477526137757862),(1192,4353868498392762998809),(1193,4722915982503162921015),(1195,4722915982504236867646),(1196,4464643554371925901368),(1198,4612122903329330561056),(1200,4353827965996921970713),(1201,58639691477383589701820561),(1202,4722897966455654572094),(1203,4722915986902551748670),(1204,101716571013262),(1205,4722915988552020582462),(1206,563003285104230429),(1207,4464548950739855573017),(1209,828750302836629639),(1211,124806851911818),(1212,1094478076094660755),(1213,4169401060403976577041),(1214,4243142982560129671193),(1216,436884901942657053),(1217,133603012305043),(1218,680106771759169623),(1219,1139540462862344379),(1220,9298240006267967332527),(1221,1121502972125511855),(1222,436899197137412125),(1224,1139547061341741273),(1225,824254399454986286),(1226,1139544860908806301),(1227,4722915986902954401854),(1228,133605831155925),(1229,1094503917570801798),(1231,4612231017210057261081),(1233,14295900304),(1234,702640713217318928),(1235,563016481593065532),(1236,517970588439609431),(1237,1121528812058198169),(1238,4169446099150908809286),(1240,14832705692),(1241,1053944577587634200),(1242,16376553667),(1243,9335151511563212128460),(1244,132506722107577),(1246,601709588153048809574619111562),(1247,517964540790063178),(1248,9335169527061367455956),(1249,1058449279075868826),(1250,837755300987248698),(1251,16644776141),(1252,1035877398157582407),(1253,132506990731457),(1254,508960090381475872),(1255,1094477525197996179),(1256,7084252339176946802713),(1257,1089998115900416135),(1258,1044962122311344322),(1259,1121515617918664857),(1260,1121502421899804825),(1262,105565331505198),(1263,896281202939060246),(1264,4169428079254035374094),(1265,1089974476467519658),(1266,136904768684185),(1267,136905372663991),(1268,842273746773524627),(1269,136904701575351),(1270,1035913683047768091),(1271,6604483882421463040082),(1272,1035891142656983127),(1273,136905574113463),(1274,1058448729051627695),(1275,7158178974346951868550),(1279,517963990832963606),(1280,8486078801736825815087),(1281,4169401045560032878617),(1282,1040432681274704047),(1284,129758144512209),(1285,32342344752912631104512026),(1286,4501523518525920698442),(1288,15435948128),(1289,136905372664001),(1290,76473745654662473696542925),(1291,138553901154415),(1292,1135013221654544545),(1293,1089973376754573478),(1294,106115490054301),(1295,128655075270710),(1297,138546787590233),(1298,4722875442960026304529),(1299,8633913992245169733770),(1300,4766846634117124281080467765526560),(1302,4612122917624928018464),(1303,139097952608303),(1304,58639839069354977142194310),(1305,819741454247182390),(1306,1035896640617848925),(1307,4722803379867624931353),(1308,79171347497041),(1309,126456320450662),(1310,136355548889177),(1311,1058448728716075162),(1312,63228361768982),(1313,4612231007314720849945),(1314,1116958684795871261),(1315,819723858168487990),(1316,563012083009585200),(1317,129205167079563),(1318,12953452697),(1319,38689795484596856615600145),(1320,837769594638655542),(1322,15571148995),(1323,15435948079),(1324,136905372598448),(1325,128655343706208),(1326,8966176092743431454914),(1327,132503433502859),(1328,1085463728604979342),(1330,127558852821167),(1331,4501537039220809932862),(1332,106115221553297),(1333,127005405601962),(1334,103366643761299),(1335,16107036719),(1336,106115221545120),(1337,544755278406032920444406988938),(1338,702640713217220636),(1339,1058442681200550027),(1340,136904701427887),(1341,105563317993505),(1342,453136230334535913870138818642),(1343,102816619479187),(1344,38688024583653881769361433),(1345,6899906535768877908119),(1346,873796744135131270),(1347,133603750527158),(1348,35667554925223303646330918),(1349,1040432681274695830),(1350,864774697849143329),(1351,1053944573828915243),(1352,7084337934513203847201),(1353,7084387477404552478753),(1354,8670987639222433071242),(1355,1040450824424702118),(1357,8855473063568490938479),(1358,1139544860371943580),(1359,1080969475363045439),(1360,4169256924873861890073),(1361,102816619348115),(1362,127008761045158),(1363,1139547611231772903),(1364,127008760782983),(1365,100615448510550),(1366,100065759912075),(1368,873799495061913738),(1369,1035927976296177703),(1371,837749804301860987),(1372,105565599522880),(1373,1139547611231699156),(1374,139104933011682),(1375,8633941003393546592289),(1376,136905574211810),(1377,8670811988390866796691),(1378,1134960438317531168),(1379,136351925100664),(1380,1116995522328051832),(1381,9335115465721481019580),(1382,4538191809097368862745),(1383,508960090113040416),(1384,133606770761839),(1385,12214788186),(1387,102266795933759),(1388,102816149790859),(1389,70730646445175705273229326),(1392,132503433502890),(1393,37783101309046415134425105),(1394,1135043461848514738),(1395,864787345521631296),(1397,941312800562167878),(1398,3800470679781707866150),(1399,9187523493234663153830),(1400,4722803382616336891921),(1401,32342344752912631104413710),(1402,9298028311794029101232),(1403,126456051982423),(1404,127008760971398),(1405,127008760971407),(1406,126456320352314),(1407,1094503917571063974),(1409,1094503917638443174),(1410,101716570980494),(1411,134156727894237),(1412,85770296369245),(1413,132506654728362),(1414,12416573610),(1415,129205167136943),(1416,1053895094060965902),(1417,83572547919905),(1420,133047350132758),(1421,8965959894120512241802),(1422,47153494035810483368894497),(1423,1121530462466408600),(1424,76171476761267485650124832),(1425,106115221553295),(1427,4169459600052776476686),(1428,3579064710501799034897),(1429,105565600006207),(1430,38690090632493787752112145),(1431,1139543212648366256),(1434,3579078226248483471389),(1435,1121502422637977753),(1437,69822365953250156289835071),(1438,100067235807295),(1439,100067235856447),(1440,57126467636042162480873497),(1441,76171477315285562806436023),(1442,106114617442457),(1444,136902151110816),(1445,1139547611231781052),(1446,16242262139),(1447,8486321992267675230262),(1448,105565330817087),(1449,53198639723788536736989320),(1450,136902151102624),(1451,7969822190145161576583),(1453,102816082411659),(1455,1035933479626129471),(1456,1089995916206006442),(1457,869291496851112078),(1458,842261101517365390),(1459,9187523500382562484376),(1461,128655344214191),(1462,864791194482761756),(1463,1135012671428460607),(1464,8670811983991209574535),(1465,6862891440529069260833),(1466,1058470170803527855),(1467,105562780581921),(1468,864791193677455376),(1469,134705611301043),(1470,1139516821147680944),(1471,864770299802632225),(1472,1053921484755968033),(1473,1121528814205984944),(1474,1139547607875936432),(1477,4538335941879778517017),(1478,702645110793838625),(1479,136904701657263),(1480,4722915986902954262575),(1481,1040455770481934478),(1482,139104060145757),(1483,9150404799260976144438),(1484,74959009283906837427200087),(1485,1053947876122378273),(1487,16644243545),(1489,36573806464478319221088278),(1490,101167352111254),(1491,101167352111257),(1492,15637799054),(1493,9150287688078612643899),(1494,83569393999950),(1495,571996609764109536384212213782),(1496,1089954680358510679),(1497,106114617385023),(1498,1135044011470176432),(1499,9150404786069051392062),(1501,127555698098265),(1502,16913244361),(1503,128658095595687),(1505,84122774093878),(1506,128655746261056),(1507,14564303000),(1508,12953264273),(1509,562985691509030944),(1510,15704383578),(1511,4501537040870077489214),(1512,126456723005504),(1513,4612194985665400274992),(1514,4058765635258407272490),(1515,72542264228618128427761696),(1516,15435948122),(1517,4722659247085215547417),(1519,508942495779250208),(1520,596758433233301061579059953696),(1521,129758144512204),(1522,44131105699797614385815567),(1523,1121528813870317752),(1524,864786796167815192),(1525,436899747296051263),(1526,14027415690),(1527,131947905630289),(1528,8596714223584733315110),(1529,100617059180686),(1531,1135033558256771143),(1532,4501523517975896342554),(1534,133602945056915),(1535,73449327915567977048694848),(1536,9335174031211019190460),(1537,8486011236745285468177),(1539,1094477526137757873),(1540,15704383584),(1541,16711688337),(1542,136902151209135),(1544,1139543212648112304),(1545,4612194984015663161404),(1547,1094506666081501295),(1548,1094478076094898315),(1549,1094477526137757831),(1550,864776896872398881),(1551,1139547061408858300),(1552,136903225057464),(1553,4612122915424226746393),(1554,1040432681274720431),(1555,127005942538390),(1556,119311240331438),(1557,127006546452650),(1558,4722911471757045719072),(1560,1135044011537260737),(1561,1058472918978617519),(1562,819743103312715800),(1563,3948044634570407501871),(1564,83570467921944),(1565,100617059246230),(1568,16644055130),(1570,1139547611231748280),(1571,3984978655114472939567),(1572,102266795712559),(1573,1139516821147631786),(1574,139104932995265),(1575,4243188036150669795353),(1576,1121530463339176129),(1577,4722875425365692899360),(1578,623994322433377999307495825440),(1579,100617059221646),(1580,702641815480746077),(1581,601709588411321238805166506118),(1582,106115489988753),(1583,76169041687463665823301664),(1584,4722803382616337162257),(1585,136904701575361),(1587,7449870383),(1588,11677851744),(1590,8855301946574799224879),(1594,1099011913835569335),(1595,7158165463547868733606),(1596,132502896590993),(1598,1121529913381707959),(1599,96768768458887),(1600,720660613043437703),(1601,788217906056077447),(1604,549472143847866410),(1605,8855473083357954695207),(1607,128653062004760),(1611,56523739197617067829280831),(1613,1121529913650503855),(1615,562985691509096480),(1616,576527830432464955),(1618,139104933011633),(1620,136355146301551),(1621,105564793913407),(1622,106114617417881),(1623,138554169589871),(1624,100617059385494),(1625,7449788463),(1627,698125018559299658),(1628,4501523500931586908202),(1630,576525631207882811),(1631,1089977221353717857),(1632,128651115626587),(1633,14027382918),(1634,3578961118364319481888),(1636,950324398467506198),(1637,1053967119858139311),(1639,576525630872182843),(1640,4169256928722756698144),(1641,4612167953620799184925),(1643,562982942729912346),(1646,15704383574),(1648,8928800659505587011643),(1649,4612231017210392879163),(1650,38690238350585757914365969),(1651,73148646009691107638010030),(1652,136905372475552),(1654,73144735002671968091095087),(1655,1089955232597753970),(1656,1089971176120139839),(1657,1053945679448522926),(1658,136905372827793),(1660,599221011918091084777268936729),(1664,139104126623791),(1666,105564793995327),(1669,7084333430913241235519),(1671,8929260055253136105518),(1675,842273747041968275),(1676,4464643538427194843158),(1678,58639802162356030840946826),(1680,1139547611231355047),(1681,9150639005139001606187),(1684,136901480038550),(1685,129205167055009),(1686,977344347165614102),(1690,1094503917570941062),(1691,8255176763),(1692,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c5a6814b129d 0x150401089688e33 0x8c438c80e301c2 0x21ca118c707169a) (w 0x8c418c83e387c6 0x8c63218b4d0e0e 0x1fca383c7f310dd 0x1c665a68c190c86)) (q (w 0x21ba390c3ab08c5 0x306448e8719137a 0x23a118cb4d0462 0x61468b408f9832) (w 0x22441d5852102b2 0x2d3238ccb4d126a 0x1c6400687210b6a 0x2d3460d894f03f6))) (q (q (w 0x323c4a5861a8b6b 0x96427684e10b3e 0x80411884bd04ae 0x2d40478215047a) (w 0x23e45085b5169a 0xc62118c34b12b1 0x1882047cb4d011e 0x1bd22dac5f9097e)) (q (w 0x12f455f408f811e 0x330433b4621983a 0x1bd410886208e33 0x95c3f546218e32) (w 0x1bd408986210e43 0x32fc21c46219142 0x1ca608284388e4f 0x10e222dc46908b5)))) (q (q (q (w 0x141c629420f841e 0x3e609480f88a0f 0x2892125c26f0495 0x1ca40c7472b8a0a) (w 0x1ca620d8b26831f 0x9423a6ca0b04a1 0x2ca4128475d95e6 0x9a613487148edf)) (q (w 0x94238aca5513a9 0xf9c128477d95c6 0x1dfe5d1825087cf 0x13323d8c21d1105) (w 0x109c40b44cd89f6 0xa652a80288f6b 0x21b23dcc483067d 0x1d1412847dd890e))) (q (q (w 0x126627f84988e8b 0x10ba1e3c1bb078d 0x10e4069442f8a12 0x1f8e54d88ee81a7) (w 0x13d2132c17d04c9 0x5f40d245038a06 0x9a620e82688fcf 0x1ed227fc4ff0dad)) (q (w 0x1ac5ad46d784de 0x34e0f080d28f6b 0x1f565c187d51155 0x323c3f4ca81017d) (w 0x8dc11e8257143e 0x188404784ed09c2 0x5ac01547ed9142 0x56c0d389430562))))) (q (q (q (q (w 0x118c38c83ab0a42 0x23c0868a1f0216 0x1fb40708c8f01c6 0x12f42a047ed969a) (w 0x8d45a080be8ffb 0x1fb40c247ff9896 0x188427087ff01c6 0x23c50f84ed1142)) (q (w 0x95c3f447ed991e 0x287c3f68237047a 0x23c27684e1191e 0x1dc23f4c8a10c42) (w 0x20ba3f6c0e10ffa 0x38c3f687fd80da 0x5a44b947ff8476 0xe9445082110206))) (q (q (w 0x2423187ff00da 0x9ec05f4801969a 0x200411b87b7047a 0xeac1d2815b0356) (w 0x1384004806d08c6 0x2d343f4862109da 0xf741d5427b8ffe 0x1e1c1108c45074b)) (q (w 0x95c05f848f01fe 0x9ec3f68237047a 0x18845a687ff02f6 0x23c50f87e91142) (w 0x17ea13dc7e9000a 0x1bd2247c641097e 0x12f4321427b84f6 0x2b3c2f444bf8c6a)))) (q (q (q (w 0x6d466846218be2 0x23c13d8034836b 0x66602e819884f7 0x268a3f4c0d10b41) (w 0x272433247ed8262 0x1bd217bcadb05ee 0x169a047c08f03aa 0x27823ffc5a1159e)) (q (w 0x22543ad480180ba 0x22341ca48038732 0xd3447548138732 0x1d6c1b9857c902b) (w 0x205e1cc8397069a 0x13da415ca930c09 0x5641e54047808e 0x11e02387ee906b))) (q (q (w 0x235a41fc41517c5 0x12cc2fb48418416 0x214612f80fa908f 0x217e2b8820b0c1d) (w 0x159a29cc2590a71 0x21b62a6854f12ba 0xb8e17782e307f1 0x14da177c161124d)) (q (w 0x2b3c35443f98a26 0x220e33086910a6f 0x1c92436c86d0ab5 0x5a44a747258372) (w 0xb6a446c14b13ea 0x85c4c581f902da 0x198a16dc14b0536 0x6dc665489b86e6)))))) (q (q (q (q (q (w 0x227e1a188ea913b 0x6e00e801b034d 0x184200ec9170c11 0x1e963d28593049e) (w 0x1b0c0a388470fc1 0x226e44d8654908f 0x230633084250d35 0xe9c22881cd0ea1)) (q (w 0x2542468c4490736 0x12ec31248d789d2 0x2e2c22b44bb8bf2 0xd5c2da8a5b1366) (w 0x7c626878f0a5a 0xf7c15482a306e2 0x1e3e52885f688af 0x5e00b81050069))) (q (q (w 0x221242dc39b10b5 0x3d455c807f1626 0x8740b4825d01de 0x156a077c201047a) (w 0x17342d0861d0232 0x2c1c1d186f481eb 0x46600f86c908d2 0x146615482210a31)) (q (w 0x46600b8119095d 0x2c7c10b88d70a1d 0x2762257c0170636 0x114c54e825d025e) (w 0x329430284af06ae 0x11a42fe88610656 0x46608c801f0d92 0xec55c8a8d07f5)))) (q (q (q (w 0x13042768b0d043a 0x2d2c1fb82010232 0x7c2348b070dea 0xb3c33f8b1f01de) (w 0x19dc22984570a32 0x26d435d81190982 0x2932077c01f08d2 0x26c41ad825d194a)) (q (w 0x11a419580ef153a 0x7c2348861003e 0x6ec52c40ef8d92 0x2b4036802a8233) (w 0xecc159882287f7 0xe6c27484eb1476 0x10344eb83cd0cd2 0x128400b89b511fe))) (q (q (w 0x11a4077886107ba 0x195a1d9c01f0d92 0x51c09183b90a46 0x28ec2878ab9159a) (w 0x8f427484eb0636 0x10344eb80170a2a 0x87423489b510c2 0x68c01d839b1606)) (q (w 0x23fc10b8abd07ee 0xecc622816902c6 0x13b400f86c901de 0x34dc41540ef8dea) (w 0xece55c831b0246 0x1262229c0ef158d 0x81427483cf879e 0x28ec55c8453104e))))) (q (q (q (q (w 0xcd43a744578a1e 0x245a19ac0fb046e 0x13445f1449982ee 0x12be21085a48943) (w 0x166a069c0bf01a5 0x4f422244af895e 0xec1ec8a650376 0xb2a09ec849083e)) (q (w 0x53c55242cb8736 0x148e0e283d08a33 0x1a7a2e6c25b0fd5 0x80c30d413d827a) (w 0x5c41e446bb8afa 0x5a3a7c153129e 0x221609a882500c6 0x235e34881250ac9))) (q (q (w 0xe6453a83751471 0x4a42b248dd872a 0x4c453a48e58b56 0x122c2ab48e78256) (w 0xe541a6855691db 0xdf427d812f0a8a 0x259a477c1130ab6 0x13ec1e988ed0962)) (q (w 0x4142a5855b11de 0x12c4372854c8963 0x2e0c17388aa8963 0x75c046875091db) (w 0x23be0368012811b 0x4742b948f5834e 0x168247ec5690afe 0x2d3c2f748ff822a)))) (q (q (q (w 0x242e5e284f49203 0x28fa48cc4291125 0x109c1dc491b8e22 0x32945c2491d828e) (w 0x30e04c80c29243 0xe4e23381cf0725 0x1bba491c00d013d 0xe6c4f746ef8606)) (q (w 0x24c61a5833a924f 0x1a32047c08f003d 0x10742c3866f146e 0x19be128803b01da) (w 0x181434686ed0d25 0x1a142138cce8ddb 0x34dc30249338d3a 0x24de12e84dc926b))) (q (q (w 0x224423180910631 0x12cc2c6489183aa 0x1b741d3493d8afa 0x140427d83648dbb) (w 0x29bc1c243658872 0x254621483849297 0x151a4aac2b11285 0x10641a7454795e2)) (q (w 0x2aa40ad8b92869f 0x57438d81fc92b7 0x257e0b883c492bb 0x259e05980b50a79) (w 0x10b627d842d099d 0x78c4b8c48b0069 0x36406b853e92eb 0xf844dc84aa92ff))))))) (q (q (q (q (q (q (w 0x1e363c68688931f 0x17bc60981bb0be1 0x1dec59d88f1034e 0x93c0818109020e) (w 0x2cac1e9877516da 0x93e0f082670986 0x1e8c0bb817b0039 0xe405a852100d6)) (q (w 0xea45fe839b04a2 0x21bc5b5401d82b2 0x5641d4801d1516 0x18345878ab0803b) (w 0x56400e83a3073e 0x7614d824f0072 0x21bc4c980e30ff1 0x267637981d5080a))) (q (q (w 0x38c439817717a9 0x268612882d309e6 0x268428b80e118b5 0xe8c2e8899d02ba) (w 0xe6c00e86f30baa 0x93c20284c30536 0x1bcc44885d4803b 0x1c6c48f499d880a)) (q (w 0x20d40ac89a195f2 0x93c00e899d106b 0x93e4d083ca803b 0x171c18b88650ba1) (w 0x1fe22c7c58f06ee 0x2196525851701c2 0x93c0ae81f10b1e 0x130c00e88350de6)))) (q (q (q (w 0x2be2127c251080a 0x31a1e5c3cb123e 0xf2a063c2ab125e 0x7ea127c24f02a6) (w 0x7c4432458f93de 0x29f4379840502ba 0xe6c27884b30b1e 0x93c2e383170752)) (q (w 0x7420284c30892 0x15b43238a4a83e3 0x7c405180af1326 0xea420286f30b8e) (w 0x7c600e8449049e 0x12cc00b831711a1 0xea41cf897709e2 0x1b4290458f8892))) (q (q (w 0x25dc2c786e113d2 0xea40f88159073e 0x7c600e8449049e 0x5f408481070a21) (w 0xb4c5068034849f 0x2db41bb824f0bde 0x7c459583d30eea 0x99c12884b3003a)) (q (w 0x33945bc401d83c2 0xf4c08981290ef6 0x9442738b2b03e3 0xea441a4511803a) (w 0xe7c47786e08b1f 0xf8c43746479586 0x1eac06d86470b1e 0x1b451343e382b2))))) (q (q (q (q (w 0x12643d148658a42 0x20d41cd886500d6 0x944304858f17fa 0x20d2477c03902b2) (w 0x25dc468492f8746 0x24bc3068835062e 0xf8c00b88ef073e 0x20d6278803902b2)) (q (w 0x139c68284d51211 0x10142b681e111df 0x341241ac835000a 0x20d22e9c4e70ba6) (w 0x20d6288801d0966 0xdcc68283e30c09 0xe400e8511106a 0xf8e05a8c56803b))) (q (q (w 0x35c39f851180da 0x1cfa41ac03901b2 0x33942a643e387c6 0x44408981290c0a) (w 0x94427383e30166 0x3182094c8350072 0x181412884e706e6 0xe409480690a9a)) (q (w 0x84a094c1e10dee 0x84a1f1c113024e 0xf8c08880af1056 0x4a4035860506e6) (w 0x139c01c86f7106a 0x7d402a412983c2 0x1ac003823b0352 0x20d606d83e382f6)))) (q (q (q (w 0x2aac39e83731251 0x139c05980b51206 0x135e26b82509213 0x8ea494c06d18ad) (w 0x26860e989e9192e 0x14bc39e837309ad 0x1fbc49489a10e46 0x20d44848319074e)) (q (w 0x4a406d801d03c2 0x94427381f089af 0x942094c4d70252 0x55c1dd41f199a6) (w 0xc5c0f844d783fe 0x1fbc44885410a5e 0x2d405989771556 0x38c1318a3083e3))) (q (q (w 0x259a41ac0b5001e 0x4a4261883503e2 0x14bc08f854083e3 0x7340e9852b0e46) (w 0xc641d387ef0ff2 0x130c094801d0776 0x47e0f8892903e2 0x47c0f8c0e307c5)) (q (w 0x1b7a175c2eb023f 0x1fe43888c7f0376 0x17841e984c30212 0x17bc0f0826716da) (w 0x78413384c311e2 0x17cc45189be8777 0x94416981e104ce 0xeec1d387ef0bde)))))) (q (q (q (q (q (w 0x784133801d05d6 0x4a408f8b6d06ee 0x5ec02a81a8803b 0x41c00e800700d6) (w 0x84a00ec11f07a6 0x7845b989c509ce 0x181401c801d0252 0x2e9208fc039003a)) (q (w 0x47c37b80af0d9e 0x1fca00ec1e1003a 0x21cc18c83ab0302 0x170c4ee85d5133a) (w 0x341208fc6f3080a 0x15b4477801d06e6 0x784202801d000a 0x1f1c5788946803b))) (q (q (w 0x44c0958131167e 0x94426184e70a52 0x221a094c01d020a 0x442109c4e7022e) (w 0xbae03680ad0fbe 0x1d021bbc24f07a5 0x84c2b886cf025e 0xdcc00e84c30072)) (q (w 0x4a400e8c3301ce 0x4bc109858281cf 0xe4073860707a6 0xd41b9801d020a) (w 0x168a073c01d020a 0x4141e9812b06ee 0x125c0f289fe8427 0x139c307860108ce)))) (q (q (q (w 0x4142ed803509e2 0x18346188039003a 0x796261801d0072 0x181c0f283a30a31) (w 0x4a400e80390426 0x4c45b140e781ce 0x11320f2c1bd00d2 0x2762109c4f10072)) (q (w 0x2fac3008377836e 0x15341818213025e 0x176c1b9812903ca 0x41401a82b30072) (w 0x79612880e7003a 0x246a109c1b70fcd 0x1fbc1d381010536 0xf4c109806b00da))) (q (q (w 0x41407383b103ca 0x2d82073c129003a 0x1fbc39e89cf036e 0x5f4035806d0202) (w 0x79608283d30426 0x18121ddc0a707cd 0x7401c80e703ca 0x87400e40e78252)) (q (w 0x6dc57a8c0c83cb 0x74261812903ca 0x11360df87d683cb 0x18142c98353119d) (w 0xa2c089812b025e 0x79400e83538072 0x6f43be854c88cf 0x4a400e84670356))))) (q (q (q (q (w 0x119e01c80e70c12 0x119c30581bf06a5 0xe40f2801d0252 0x4a40738b6a83cb) (w 0x292434541e583ca 0x4c421584b901ce 0x7408281e507a6 0x1f1c08981ab139a)) (q (w 0x7941e982510256 0xd4e00e84c3020a 0x142c052802d0175 0x21406780e90286) (w 0x18dc37d8369099e 0x156c2d085e90b72 0x229c1698403139a 0x94427384b3075a))) (q (q (w 0x4bc098811301ce 0x7941e9812b0f8e 0xb600e84c3020a 0x10ac25c84f310cd) (w 0x4140f283d30262 0x25ec2af40bb803a 0x2ec233c5a50d16 0x1f1c09880e70177)) (q (w 0x4140f283d30256 0x1fd224bc01d0986 0xb445382010806 0x39c27384b3092e) (w 0xf4c09587c7025e 0x74261810503ca 0xe5c2bf402d86a6 0x1f1c097811309ce)))) (q (q (q (w 0x4c421584b90256 0x130c08281e507a6 0x29405e4353803a 0x33c07481430a16) (w 0x1bec1b484cf010a 0x16842f485b90c6e 0xb4c20189cd0ab6 0x44c12884e70966)) (q (w 0xf4c09587c70262 0x74261810503ca 0x119c1d68353005a 0x4c409587c701ce) (w 0x130c08281e507a6 0x4c407380bb003a 0x7941e9812b0f8e 0xb600e84c3020a))) (q (q (w 0x157a042c0a70069 0x4c407382510962 0x7408281e507a6 0x44c12884e715e2) (w 0x7941e9812b0f8e 0x151c00e84c3020a 0x4c4089825109ce 0x7941e9812b0f8e)) (q (w 0x29600e84c3020a 0x1a2402d82b31621 0x1f5c12888451752 0x29434680e7037e) (w 0x74094802d0986 0x7600e8105006a 0x89a052cc0909e9 0x29205dc1130986)))))))) (q (q (q (q (q (q (q (w 0x12cc3c980bb0f02 0x29342618105003a 0xa2a052c4c3176a 0x4c405240bb82e2) (w 0x29626187d70176 0x12cc26184fb1005 0x265c35340bb803a 0x56c03681a8817b)) (q (w 0x1a0400e86ae819f 0x14443248a3081cf 0x3a631282670be6 0x7c402a89e90a5d) (w 0x1abc01686808253 0x52c3f981fe805b 0x99c2ea85f302f6 0xb412b8625080a))) (q (q (w 0x183432482370476 0x3a42ea41438072 0x7fe01c860d080a 0x17cc132826f0ba9) (w 0x10ac11681ff020a 0x7fe0a180390c1a 0x89e036806b0a5d 0x2bc356877f0b11)) (q (w 0x25a409480630146 0x163c34c82270a22 0x74c0a586710c8e 0x101413385d50be6) (w 0x19240ff82a10c4a 0xb40a180390c1a 0x1a041ba872a805b 0x4c434785a90ac6)))) (q (q (q (w 0x41467881130256 0x17cc288852e8253 0x101413380e30baa 0x183404981290c4a) (w 0x135a094c02d0072 0x17542f9852f016a 0x101413380e301c2 0xb401c860d0c4a)) (q (w 0x5f462541438252 0x1d3400e86a10d5e 0x175434785a90d02 0x17cc678826f0256) (w 0x3340948143020a 0xb601c860d005a 0x1a043f3874d0d41 0x183434780cd0202))) (q (q (w 0x33c409585a90072 0x17cc13785d5037e 0x40601686a7020a 0x1834080876901cd) (w 0x1fcc36a40e78072 0x99c2f986490f6a 0x175401c860d0c4a 0x17ca073c0e7080a)) (q (w 0x101413385d515c2 0x183408082330c4a 0x39c01686a70072 0x3a411681a48203) (w 0x4140e982270376 0x40407380390c1a 0x1a62074c02d0d4e 0xf1c3388b9f0776))))) (q (q (q (q (w 0x5f43c283a9043a 0x4bc2c480e7045a 0x99c31280390c1a 0x1a9c0748cf10be6) (w 0xdf4578402d805a 0x158c01682a10d5e 0x4ac098868f0b52 0x33c413381130c4a)) (q (w 0x94427380e90be6 0xb608080390c1a 0x9bc20281050be5 0x1a3a016c02d0baa) (w 0x7c67640e78e4e 0x39c2ea802d0f3e 0x4060918b2c81d3 0x292094c06d16e1))) (q (q (w 0x33e435640a5837e 0xbec3df88b30262 0x133c2008397005a 0x16a4347837d0226) (w 0x1a9c27a84250d32 0x162432f802d0f3e 0x7fe20d88948287 0x50c09687bf072d)) (q (w 0x1e7c347837d03fe 0x16a41238113005a 0x39c357860d0cbe 0x88c144812b0702) (w 0x6fc05e41438986 0x189466b823d0286 0xb43cf865f0032 0x6607384b501d2)))) (q (q (q (w 0x8220a1c1e70921 0x8f40a184911822 0x50c0dd80e88287 0x338400c86af0452) (w 0x59c43d401981ce 0x6600f801881cf 0xf1c58583d910e1 0xb43cf89968287)) (q (w 0x1a3c32f8727003e 0xd2c10686ac83ff 0x1a3c33883431762 0x50e0dd81428413) (w 0x932113c0af1515 0x8241cc4247837e 0x1a3c32f83030e4e 0x16240df835e8413))) (q (q (w 0x44c09281210c4a 0x2f434780e90412 0x1e7c34787270cbe 0x29a2104c01f005a) (w 0x1a453081c102c6 0x93607482090ac6 0x79c132c9650d41 0xe6447582fb0d5e)) (q (w 0x1a0432f802d0f3e 0x7043388bb10e4e 0x48c104856301d2 0x7fc353824d0c4a) (w 0x620f3c5890d1e 0x33bc3068111019a 0x4b40348a770fce 0x31e40bb81c103ce)))))) (q (q (q (q (q (w 0x994104856301d2 0x1a0432f802d0f3e 0x1c9c05e868f0e4e 0x1e7c32f801f0d1e) (w 0x2c346124019805a 0x1b840e98ae6805b 0x5f4016810502b2 0x41457387a2817b)) (q (w 0x1fca074c7510166 0x1d44074817f0c2a 0x74430d40e9820a 0x56450d895f0736) (w 0x12ec00c80e9039a 0x186408285bf017a 0x16fc49781050f06 0x10e448540bd820a))) (q (q (w 0x2d340e8c1e101d3 0x4143c18105017a 0x79c0828bfe83cf 0x7fe08285bf02b2) (w 0x1ca2104c1bb1409 0x5b43d086170562 0x7fc0d3854f0c46 0x6ec08285bf02b2)) (q (w 0x16fc0ac81ff034e 0x1c1c51341ff820a 0x93602d81050c2a 0x9340bd85b503a1) (w 0x16c3d1815903ce 0x11f405e85bf03fe 0x21d20e8c1050c32 0x79c0e8862705b6)))) (q (q (q (w 0x5640ff805b034e 0x16fa0e8c1050b7e 0x7fe0e881050372 0x186410b896b0c4d) (w 0x1cec5e281d704f6 0x7fc502804500ce 0x56405e81e703a2 0x4140f084390b7e)) (q (w 0x746082818e817b 0x75e2bc841b0b0d 0x79e2c6801d0af9 0x7fe3bb83bd17c5) (w 0x1f40ff887111d1 0x704530824902ca 0x161c03483d718f2 0x106c2c2803b0b06))) (q (q (w 0x15e42108429084a 0x53c53041ff89e6 0x149c2c2424d80d2 0x20ac1d98ca084cb) (w 0x160c243826502fa 0x7fc28482fb049a 0x15ec1388a8d0226 0x2c4c2bf8c790af2)) (q (w 0x11140b9807c849b 0x1a408981c1049a 0x59403e424d9626 0x2c4c0348113034e) (w 0xd4e0dc8b1285b7 0x323a1afc3b309e9 0x122c27a83b30252 0xb6a094c56f186a))))) (q (q (q (q (w 0x2da16dcb130372 0x2de589806917e6 0x9943ee817d0765 0xd4c0d2814f0b06) (w 0x15ec1388a8d0a12 0x9342c386e30af2 0x2cc61a8b1300d2 0x6b4089857f016e)) (q (w 0x21a205bcb1300d2 0x2dc08880d901ae 0x1a413888fd0226 0xb9c18a40b79626) (w 0xffc18682bb0032 0xbbc015856f0582 0x1a40d38a2700ea 0x13d2015c00717da))) (q (q (w 0x55c0ad80758a1a 0x20ac1d980390056 0x7fc284811101b6 0x1a4138811311fa) (w 0xb6c2bf824d1626 0x2d4094402b816e 0x7fc28480b70056 0x15ec13881131626)) (q (w 0x134421a402b8afe 0x23ec57f833516f6 0x7c10882590a36 0x44c27a893d191e) (w 0x9408580070a12 0x2d42b7848b004e 0x15bc245835f0af6 0x23f40ff8509016a)))) (q (q (q (w 0x15fc2bd81131626 0x96138802b17d2 0x162c2b7821703f9 0x142427a847d0916) (w 0xac5f481ff0af6 0x9408880db0766 0x23f458980650226 0x15ea013c57f04e2)) (q (w 0x254c2b740b792ae 0x2dc2c1815d0253 0x44406d83b3004e 0x7fc2848065004a) (w 0x15ec0898b1311fa 0x9c40158be90afe 0x2c4c0ff8a66804b 0xac5f4857f0226))) (q (q (w 0x96406e402784e2 0xecc49e8c8f003e 0xdb205bc8fd0aee 0x34d409a40dd86e6) (w 0x2dc013848b0ade 0x6b62bd8271004a 0x20ac06e85af0b19 0x122c2b7847d0b16)) (q (w 0x15ec01280b7004e 0x15e40d6858505a6 0x31f4138857f151a 0x11f4245858b0ade) (w 0x2dc2bd8027026a 0x4a2013c271004a 0x9c45f4857b18fa 0x3744b5858a81bb))))))) (q (q (q (q (q (q (w 0x15ec0ff857f0a12 0x14240c5827117d2 0x15ec0898b1303fe 0x9405b802b17d2) (w 0x3762c182710afe 0x4a62bd85090315 0x15e461b88bb0b09 0x14cc0a482b10ada)) (q (w 0x15d42b582b500a6 0x11242c185790af6 0xc4c02f82f880a7 0xd8c1c882ff05fa) (w 0x14242c0856b06ce 0x15e42bd8271151a 0x4440fa8aac80bf 0x2a54006806108c6))) (q (q (w 0xb4c2c2899b0746 0x15ba0a4c57905a2 0x11f4245858b0b5e 0xda41b9858d0676) (w 0x3542bd805300be 0x15b45f481290292 0x9c45468583019a 0xce41b440538226)) (q (w 0x14c1c7838d05e6 0x37441581290292 0x7fc2c18027019a 0x15ec54681131626) (w 0x2dc0158be90af2 0x255c138857f004a 0xac5f48025016e 0x9c40ff85090af6)))) (q (q (q (w 0x960898b130afe 0x9e07c832f1245 0x14142c58c4d0b0d 0x2f3c2bc402b8a02) (w 0x13ec015858c80a7 0xa6c14b8b7480bf 0x58c08481a6816f 0x95c0db82850512)) (q (w 0x17c428285e881ab 0x17e02f857e81bb 0x3e62a581b30bc5 0x12b2094cc4f0cfd) (w 0x2e140b4816d0656 0x52612b84ef153a 0x5b419889b116cd 0x13bc0a48b8502d2))) (q (q (w 0x19fc28286768293 0x15141c48586835b 0x4a609485f08367 0x7fe12b85e5046d) (w 0x1a242ad843b0cad 0x2f3a11bc4b90b96 0x14141c4866f128e 0x12e411b81b30252)) (q (w 0xd409a80191776 0xfdc1e28113003e 0x7fc0ef800d030a 0x5a40b681610386) (w 0x261c4f187eb170a 0x41462689210292 0x17c2006c0d504ae 0x251a094c587014e))))) (q (q (q (q (w 0x41459f81310ede 0x237c2be41358226 0x2e7c08985690056 0xae39084ef001a) (w 0x13bc2c888df0bcd 0xac053879d020a 0xd40068b9f0226 0x17a2015c721020a)) (q (w 0x41401a802b1076 0x2acc3fd85e88057 0x4d401d87030d22 0x4140068b9f0e42) (w 0x19820a4c02b01aa 0x51c02581ed040e 0x2e7c09a803b0e06 0x3540828035001a))) (q (q (w 0x196209ac7210056 0x4d43d9855d0dde 0x345cf87210262 0x12c2bc41358292) (w 0x4d42c1802b0e06 0x41401a800d173e 0x17b402585e2826b 0xd45cf802b026a)) (q (w 0xae082800d0e06 0x23da025c1050bc5 0xd45cb85e90f3a 0x44c0258105001a) (w 0x95c082854b0fd6 0x12c09887208097 0x58c44c830e8097 0x148c4e5828505ce)))) (q (q (q (w 0xac0988257038a 0xe244d28394826b 0x15fc0538b188293 0x7fe09486f08367) (w 0x640ff81310291 0x4d40068b9f0f2a 0x52608280350226 0x172c59f841d12a5)) (q (w 0x7c27781ff0292 0x12c08280d5006a 0x4d40068795173e 0x5b4581404b8032) (w 0xe8c69c8b7d02c2 0x5840038af88293 0x34e41508b7d030a 0x166422a80d50206))) (q (q (w 0x95c025814919e6 0x1c8409a802b01aa 0xac10d80788057 0x1414547402b84ae) (w 0x16f40d78c4d09fa 0x1a2c28283648097 0x181427d880a80f3 0x5e40c684390096)) (q (w 0x33a421c404b80f2 0x354390879281ab 0x30044f141498872 0x524289879504ae) (w 0x5dc21c81050096 0x10e401585128293 0x1a720d7c04b030b 0x156a0ffc68909f6)))))) (q (q (q (q (q (w 0x1e4a10dc56709f6 0x93621c804b0056 0xd6c15482c9088d 0xf8450984a5065a) (w 0x10e4626823904fe 0x12c0bb81030473 0x6bc1268149025e 0x17c21c404b8872)) (q (w 0x10e40e281ae80bf 0x13ec2fb404b8096 0x40e21c81050bd2 0x144c0a4c1c50871) (w 0x10e40828ce6835f 0x1e5460081dd1802 0x5240c68439020a 0x20e402f4149835e))) (q (q (w 0x1e7427384e3025e 0x10e408280350402 0xa1414481cd189a 0x116a0d7c1490872) (w 0x6140ed809507de 0x13942708b4b0802 0x10e43ca810500f2 0x61401581dc830b)) (q (w 0x10e40258105035e 0xa1410e8792830b 0x5260c281490872 0x61662283a508b5) (w 0x6be30285010c1d 0x93630284fb0c21 0x2542348c5108b5 0x144c12b81db03ba)))) (q (q (q (w 0x99621c81050f2a 0x95c6268c89035d 0x10e411e81cd09c2 0x1384644824c84ff) (w 0x8e2126c23d039a 0x8bc06a81c5149a 0x9fc3c9824d045a 0x12c21c814904ca)) (q (w 0x1e4c0e28bb481ab 0x32e400c41498872 0x8e60d5824a845f 0x93631c85010c99) (w 0x10e213fc31112c1 0xadc56542a18056 0x6642e242b58886 0x93427384e50612))) (q (q (w 0x10e4082879d028e 0x6643f6828a8333 0x714452844302e2 0x12c10789cb0f66) (w 0x66621c8149189a 0x93627284e107e1 0x12c12682d31881 0x6642008079041e)) (q (w 0x52621c8149189a 0x18120ccc8111895 0x1682126c60b0a0a 0x1a5a15bc5a70a0a) (w 0x6b2160c6890a0a 0x127450e42d181a2 0xb4415b85990872 0x63406a8199049a))))) (q (q (q (q (w 0x11d411581490872 0x9340e7824b0582 0x640d5804b09c2 0x6640a48c010752) (w 0x66621c818d01aa 0x1c7428a83271539 0x4ac4be801908d2 0xa8412680350872)) (q (w 0xa14100821f00be 0x10e408281990512 0x18fa0ccc14901aa 0x66406e421f94aa) (w 0x6660a48439020a 0x10e40a4810501b9 0x1e1c2348c508457 0x1384126822f05b7))) (q (q (w 0x8f40a480d50096 0x8ac21c819904ae 0x52428981490f2a 0x35638e80188097) (w 0x1ccc5f388550791 0x40c0a2814703fe 0x19da0a4c439189a 0x83a0ccc68509f6)) (q (w 0x139c272819700ba 0x18e427d865080bb 0x83e10e8438832f 0x172115c3e10956) (w 0x6ac0e4821b0292 0x127c196849b058a 0x10e462681970456 0x102c1f088a480bb)))) (q (q (q (w 0x17621c804b00ba 0x52602e820f0949 0x51c27284e303d1 0x174107892503fe) (w 0xf3421c8c4d0206 0x34b40cc41e98292 0x10e462681e90032 0x66621c8105006a)) (q (w 0x5241ef82ad1851 0x29c02f4149831a 0x6640a489d7006a 0x31340cb8103020a) (w 0x17410784a70872 0x645dd89fe80bb 0x17c0b680a7188a 0x41401a80dd025e))) (q (q (w 0x17410784390a26 0xadc44082868207 0x73c27081830206 0x93410787550032) (w 0x17406e85130056 0x372081c439020a 0x34411e81050266 0x40c142825b056e)) (q (w 0x144c015824d041e 0x40e02e81ad0872 0x2af4622885b0581 0x138c0818019154e) (w 0x41402580dd09ca 0x17410784390a26 0x12c362879480bb 0x40e02e87930872))))))))) (q (q (q (q (q (q (q (q (w 0x4143ce823905c9 0x5dc08187b30872 0x1743c98795103e 0x95c11241498096) (w 0x12c0c684390292 0x52602e87930f2a 0x13942718bf11149 0x1e5402587930812)) (q (w 0x1743ce87b3028e 0x5241cd8439020a 0xa84251404b8206 0x12c01d87950f0a) (w 0xea02ec43909ce 0x174273804b181a 0x4245d4405d8872 0x1e545d48b2e8207))) (q (q (w 0x526273804b0076 0x5243ca84a31645 0x139c025803b04ae 0x212a0a4c43900ba) (w 0x4cc114801902ee 0x37412682b705a2 0x13840a48c4d043a 0x95c12d823d020a)) (q (w 0x12c01d843900ba 0x12c01d81b709ce 0xea099c43909ce 0x10e4273804b036e) (w 0x60e1a4805c8293 0xfb422883671881 0x13840e7839d0306 0x100403c84e509c6)))) (q (q (q (w 0x110443d814f0f66 0x10e412b879501ce 0x12c01d81490266 0x118203cc05d09ce) (w 0x29c41881cd1992 0x138c123805f173e 0x2efc0a284d30946 0x95c073844110f6)) (q (w 0xd4099805d0292 0xec3ca80790032 0x10e408284e70096 0xb6c1a480188097) (w 0x1740258c4d04ca 0xadc16884390266 0x17412d804b189a 0x313406e404b8872))) (q (q (w 0x12c21c81050f3a 0x12c626824c8097 0x6bc21c805d04ae 0x10e402e82570096) (w 0x210a02ec7930097 0x1740258197041e 0x12e0a4804b0a26 0x1e9c4f0405d976e)) (q (w 0x12c27a405f8caa 0x234010853e80f3 0x38c37e87a3104a 0x21cc41240218e06) (w 0x1c42010c0210e06 0x193411d87b50ffa 0x77c05a8cb0811b 0x278a06ec009011a))))) (q (q (q (q (w 0x37429f81d3011a 0x230401084f481cf 0x4ce046801f0096 0x4bc34886d10e09) (w 0x44c098825504ae 0x4cc13383d303c2 0x14fc0e985f501ce 0x124a06ec04b01ba)) (q (w 0x37604680dd03e2 0x230406e802101d9 0x23611d804b011a 0x3b206ecca909e9) (w 0x193432385f504ce 0x2c0c61986270042 0x1aa420d814f02da 0x19840468a6b1616))) (q (q (w 0x2b22010c04b02fa 0x1a0a010c02100da 0x1a8c02d86910eba 0x23601080690aca) (w 0x9ec18c875108f1 0x32a404681d30166 0x1ac036853f0042 0x259434140e78096)) (q (w 0x1a8c07385f512ea 0x12c0108661011a 0x2364e780188043 0x37602580ff01b9) (w 0x187a073c04b11f1 0x1d24243818f017a 0x70412441338c32 0x60e02588b08293)))) (q (q (q (w 0xf420cbc3a312b5 0x2af4450419982c2 0x80441c8c8e835b 0x287c45081850442) (w 0x13a427681ad08b2 0x3bc0ea8035039a 0x108c4a941ad84f6 0x9cc0d685850ade)) (q (w 0x44c0ea83d30076 0x1f2a0d7c04b000a 0x1644584848b19d2 0x7541e982730b5a) (w 0x1faa0efc04b0226 0x6b40ef81e984aa 0x9cc1a680050226 0x15ca0d7c1af022e))) (q (q (w 0x4cc27a41df804a 0x108c0ef812303ff 0xec00281af1736 0x44c0ea83d3035a) (w 0x1c942a741af8096 0x1ed409181210e76 0x83e0898b5503be 0x1b40358b370a79)) (q (w 0x3204388421b9522 0x3d430a87b501b6 0x1c4092811b0436 0x44c0ec820f06ee) (w 0x444119882e80e3 0x14c210dc113015a 0x11941b98cf50992 0x18d432186510826)))))) (q (q (q (q (q (w 0x6b400782a5136a 0x3c3da8710801f 0x1ed42a1400f83b2 0x1c4548821b001e) (w 0x6bc0ec820f06ee 0xf2417b400f8226 0x31425c817310fe 0x4f45da8b770182)) (q (w 0x1a40d083d30132 0x1fe40ce822100b6 0x273c5b280a90632 0x1c6089800901c2) (w 0x2c1408880db12e5 0xeac290815b015a 0x1ed403884631522 0x44c5a2800f0226))) (q (q (w 0x1cc40de8b4880e3 0x2ed20d7c1130d9a 0x153c5e780f30382 0x48430b81e10266) (w 0x1c40d781df0246 0x7fa038c00f035a 0x77c0918bc503c2 0x1cc2079c04b000a)) (q (w 0x3cc00286cd1816 0x3e0d6800f00e2 0x25043af83430f89 0x1c6025811319d2) (w 0x6b427a40f3800a 0x1b942ed41af8096 0x1c24569830b0b22 0x3cc3dd84f50916)))) (q (q (q (w 0x6b408285291092 0x3c2de82730226 0x2592079c04b000a 0x7fe30b861b0266) (w 0x2e6c0ef86f30246 0x12c007800501e6 0x48c01c81fe81e7 0x12c5cd81df1056)) (q (w 0x7960f2861083ff 0x1132107c03915ae 0x86e20f869f07aa 0x6bc038848b04d9) (w 0x7fc082820f0436 0x1c6079800f04e6 0x1f520d7c1131689 0x91460985f10382))) (q (q (w 0xc2c2ed85e70a96 0x122c007870915ee 0x6bc099812504e6 0x15720ffc0f300e2) (w 0x89c45a863f12c6 0x49408e81ff0432 0x9cc24381af0266 0x3ca0ffc07101e6)) (q (w 0x2dfa112c07108be 0x9c45c08b7712ca 0x3c112820f03fe 0x86c27a42298096) (w 0x6b4107822901d2 0x8940ff80f3001e 0x6f44ec40e98096 0x107c3ea869e8437))))) (q (q (q (q (w 0x6b40e086e68453 0x3a410d8b2b03fe 0x3c08980f300e2 0x13d2115c04b044a) (w 0x86c595822b0452 0x1c40ff822501d2 0x44c0d6800f01e6 0x12c03a400f8096)) (q (w 0x1d6025895280e3 0x10da074c04b12ad 0x265a079c04b0836 0xe8c41241ff8096) (w 0x2f943d7421b8dfa 0x8a63c48018844b 0x15e2115c04b1979 0x2802042c085000a))) (q (q (w 0x20f44ac422f8096 0x93622e80188473 0x11ca12bc3a30031 0x1c4400c42658892) (w 0x9c622483a884db 0x62150c4550031 0x12c13e42a588b2 0x9de025827684fb)) (q (w 0xe52156c04b0731 0x11a400c42b78096 0xb46224831c8583 0x10ca16dc4490641) (w 0x12c26542f38096 0x7560ea801885ef 0x77217cc44908e1 0x11ac00c41dd8892)))) (q (q (q (w 0x7660ec801885fb 0x10da13cc04b04f1 0x11241d342ff8096 0xc4e2248858861f) (w 0x270218ac86f0031 0x12c4b2431d8892 0xc9e4c180188643 0x3282197c04b1221)) (q (w 0xd1400c43398096 0xd2622489d2868b 0x238201fc03f0031 0x266400c43538096) (w 0xd8e560801886bf 0x124a1b2c04b17b5 0x25e400c43678892 0xdde4a2801886db))) (q (q (w 0x621becae50031 0x306c00c4381980e 0xe3e4a78018871b 0x621c8cb430031) (w 0x112460f43959292 0xe662248c30872f 0x621d1cc750031 0x145400c43a7988a)) (q (w 0xeb623180188753 0x333a1decaa70031 0x326c00c43c58096 0xf7e58d801887af) (w 0x1b021f6c8790031 0x112468743ef8096 0xffe60b801887e3 0x2092201c04b0e19))))))) (q (q (q (q (q (q (w 0x11244f1440b8892 0x14622480508867 0x620afc15f0031 0x23ec00c44359a6a) (w 0x10e622488f2886f 0x1f8a21dc449100d 0x19a400c44438096 0x11466908018888f)) (q (w 0xfaa22ac04b0f95 0x11243e743eb8096 0x20e224808288b3 0x6222dc04b15e1) (w 0x316c00c445d950e 0x118e224883c88c3 0x62233cca50031 0x12c3ab446998fa))) (q (q (w 0x11c6439801888d7 0x62239cabb0031 0x12c2364479936a 0x1246581801888db) (w 0x1f72249c04b146d 0x12c51444978096 0xb8622482e0893b 0x62a256c04b1859)) (q (w 0x205a0c5c4490096 0x112400f44b18096 0xa6614c8018803f 0x2d3218cc3190031) (w 0x12c40944b58892 0x130e22488848977 0x2372265c74f0031 0x14e400c44cf8096)))) (q (q (q (w 0x134e495801889a3 0xd02270c04b149d 0x621a0c04b0892 0x12c49944e3911a) (w 0x139e497801889cb 0x163a277ca5d0031 0x12c08044f58892 0xd3e025834e8203)) (q (w 0x221a27dc04b1721 0x112436e44fd8096 0x141648d80188a03 0x3b2284c8910031) (w 0x62076c04b0892 0x266c00c450b97fa 0x12e02580f88a27 0x6207cc4490365))) (q (q (w 0x1d5400c4185830a 0x65e0cb80188367 0x620d6c1ad0031 0x2b4400c400f801e) (w 0x8e622482388033 0x1e9413c84390d95 0x2c4c1548bbd14e6 0x1e2154c109057a)) (q (w 0x1bb430e443994de 0x1aac516867e8893 0x1456224841d0c46 0x1cf4291c0b31545) (w 0x2c4a293c06d00d6 0x6d4346452f842a 0x181401c852f0946 0x41430e82010a4e))))) (q (q (q (q (w 0xd4c30241b58ab6 0x1ef419386891422 0x1cf405981b51516 0x199a0dac06d00d6) (w 0xada074c68901d2 0x745b743538f8e 0x74349452796a2 0x99c0f0452f8cee)) (q (w 0x14e6522869084cf 0x2dc07080e30025 0x30cc18785048a7b 0x14f629e80b70f6a) (w 0x17da29fc6b900f1 0x1e22a3c5e7003a 0x108403c40a18142 0x159e475858c8ac7))) (q (q (w 0x20ba2b5c45b0bc5 0x2be22c0c06b02fe 0xeb22c4c17f04e2 0x69a2c7c1db177e) (w 0x4fc08485a98376 0x240457685ec8b5b 0x4242d681451676 0x176c0be8035020e)) (q (w 0x16b601c8251027e 0xea2d7c4830641 0x17222dac4f30846 0x16e62ec803b003a) (w 0x79601c81e50c05 0x2eac30745c380f2 0x12b61ba84ac8b8b 0x922eac2431041)))) (q (q (q (w 0x2b3c2ff45d98246 0x178a2f2c60b0c0a 0x17ce2f785f1135a 0xada300c46b0bcd) (w 0x24b42f6460d8686 0x18961ba82b68c3f 0x44c1a185e70bd2 0xab2321c591027e)) (q (w 0x5430046478606 0x1e2300c0350c86 0xac2fb4643827e 0x48c3af85dc8c93) (w 0x53c0dc87d28cbf 0x19be4c085908cd3 0x19c62c881170bd1 0x164412d81c30511))) (q (q (w 0x48408b85dd0a96 0x15bc2f481130246 0x152c08d85e88513 0x17a2340c2891792) (w 0x1a042ee411d823a 0xdfc2ee4681823a 0x16442f48289024a 0x6e403b42898d02)) (q (w 0x1a40888bc3009e 0x13c3928a32809f 0x13e0898033000a 0x164408e8bc90bb9) (w 0x19c42b7404f809e 0x70c62e437f809e 0x48c2f4467184b6 0x13c2b786710bba)))))) (q (q (q (q (q (w 0xa242a5404f86fe 0x2f242a5404f809e 0x17a408b811b0ade 0x4742ee411b8b22) (w 0x3ca08dc5910236 0x120c11540f3879a 0x6e43e8874a823b 0x244c0198725105e)) (q (w 0x1774092854b00d2 0x44c2f48005035e 0x13ec2dd41af8236 0x4fc27f85ed0cd2) (w 0x9543c785f50e06 0x4842a5865f0fd6 0x17a409185dd0226 0x13c08d81af0ade))) (q (q (w 0x1e3c38186428457 0x197c3f5804f04aa 0x46c08981210a96 0x15bc2f481230bba) (w 0x12442f64289835e 0x13c14484250fb2 0x8ac2f885e302c6 0x152c0e1828b02e2)) (q (w 0x48c2ee81130242 0x8ae0d7856f0bd2 0x8f41158a47134d 0x152c32f87eb0bea) (w 0x17a409181210bba 0x46c02785f70226 0x16ea027c1af0ade 0x1e208dc5f117be)))) (q (q (q (w 0x95c2f641af884a 0xa2612b89888457 0xdfe5e68375095d 0x1e2257cc0900f1) (w 0x3bc03c44ff8e32 0x16ee46b86268b23 0x19da321c2b70c71 0x9bc03c465f8fd2)) (q (w 0xe401586068ce3 0x1a3e1618a968d03 0x187234cc12311fd 0x1a860ef869913a2) (w 0xab2353c01f0871 0x120c01a46ad85f6 0x4fc093835c8d5f 0x10445ca46c18c02))) (q (q (w 0x146c27e89c30b5a 0xd42b7877501b6 0x96436089d7001a 0x13c01c85470bb6) (w 0x1e42f486010bc2 0x3600f86af002a 0x17dc2f4804f0f21 0xbec50a85f6802b)) (q (w 0xab447585f106e2 0x179c2f18acf056e 0x13c2f4800d138e 0x2a4439e400d8686) (w 0x12aa208c06b00da 0x122c1fc44fd9752 0x14bc1fc45ad8bd2 0x223c20d8bac87f3))))) (q (q (q (q (w 0x120c00f8079056e 0x10e42de45e1806a 0x53c3db44398896 0x1abe68089ca8c03) (w 0x1e2360c0f90bd1 0x7c22585bd0d5e 0xac08280350906 0x180421c46af8c02)) (q (w 0xd4241801f0d5e 0x10e60158109020a 0x27fa1a0c3410069 0x21632a85e3010a) (w 0x1a42300c4bb0bd1 0x1a4c40d857f133e 0x41401a860106a6 0x4bc098812b0226))) (q (q (w 0xd4e21c83990872 0xd4c1a18c63173d 0x9bc2a34353825e 0x17a407c80348873) (w 0x151e5cf82b681f3 0x12300c3d303c9 0x9c428c46af968a 0x1b3605387b88a33)) (q (w 0x188602786210bc5 0x1b3409480530afd 0xf2415886210f72 0x6dc5cf828b02e2) (w 0x7c1cc8143029e 0xd4c35786010906 0x14e28c8105006a 0x27fc34288930d05)))) (q (q (q (w 0x24642c546d1814e 0xcba36ec5790b1a 0x1b44214866108c6 0x1b7e62f85e88da3) (w 0x2e7c36e86d10029 0x20542fb4015806a 0x1b4602785e70bd2 0x16e435783990029)) (q (w 0x4141a9860100a6 0x14e0828340802b 0x29bc01d8b4503ad 0xd4c029813d0d8a) (w 0xac43664053802a 0x5c436283c90c42 0x8745cf813d02c6 0x14c05c8105006a))) (q (q (w 0x29bc2de4053802a 0x14c14581c5036e 0x1e400a802b06a6 0x41401a8483003e) (w 0xd4c45b813e80a7 0x41401a8ad7062e 0xac02980390c0a 0x29c43678571002a)) (q (w 0xac02980390a52 0x560828353002a 0x14e241801f03fd 0x182a0ebc483179d) (w 0xc8430481d70286 0x18142b880050d9e 0x120c00f86030bfe 0xbc41bd4353802e)))))))) (q (q (q (q (q (q (w 0x11ac178c31706d2 0x244c0094369803e 0x6ac034806714ee 0x193464f84070b76) (w 0x73c48385ab0d46 0x541b4834b0ea6 0xe42418321000a 0xd2c178889280cf)) (q (w 0x5400f80670c4e 0x50c34640678072 0x1874671869086d3 0x854110801500ce) (w 0x62a033c0170402 0xda4604437b8072 0xdcc08e83698836 0x19e002801700ce))) (q (q (w 0x32bc20d81430d55 0x120c00f806700f2 0x19e0028039002e 0x106c5e681430cfd) (w 0x7c03383390733 0x19e00280170906 0x4741c982210cc1 0x19c32a85e30cc6)) (q (w 0x161a033c017042a 0xbc420d8b9f129a 0x15e42be837300f2 0x77c2b9858d0afe) (w 0x120c00a801f00ce 0x19e1a98039002e 0x106c01d84a30b0d 0x7c03c83938852)))) (q (q (q (w 0x88401c80170906 0xe5a203c06706a6 0x34e45358b6b07ee 0x4c43f80c288d7) (w 0x1141e4806d021e 0x5bc093829b034e 0x97469c816302e2 0x1400a846b000a)) (q (w 0x140c2c540c382d2 0x101c06185730726 0x5c2418015003e 0xd4e03383530072) (w 0xd4c2bc82210185 0x5f4138406780ce 0x30e0b48d3914d6 0x19c2bc8353800a))) (q (q (w 0x1d4411987a28727 0x15b45f48182880f 0x11ae241801f0186 0x15ea0c5c41b0315) (w 0x19c1c9835308d6 0x2f9c5cf4067802a 0x75c2c388eb0686 0x15fc00f81e70b1a)) (q (w 0x2eea0ebc57b0afa 0xf7425541e787ba 0xb84567858686a7 0xd4c026849b0e2a) (w 0x15e42bf81df03ce 0x29b447142e18aee 0x9c41fb836f0866 0xe5c13282ab11d2))))) (q (q (q (q (w 0xf643ed858686a7 0xdc426e8353079a 0x2e7c1cb8401056e 0x75c2bb857f05c2) (w 0x19c00a81df0af2 0xdd40ef854685c3 0x79c15b43538afe 0x9642b4837506a6)) (q (w 0x15e42be81d705c2 0x19c00a81df0afe 0x50c13883c683af 0xb86071836683cf) (w 0x256c0ad86e104e1 0x4243f8435380da 0x140be86e10346 0x2a411d808b029e))) (q (q (w 0x5f43f7852101c2 0xb841a98519000a 0x1cea170c005044e 0xb840eb4353963a) (w 0x213c08842e180ce 0xb2e1658af88727 0x1952219c83306d5 0x1e400283998732)) (q (w 0x5c2418b2b003e 0x1411382e1002a 0x234a235c0b900ce 0x7c30285e90cbe) (w 0x16940a185a689bb 0x14662cd84210836 0x17fc20d81e70c15 0x5c18b8519131a)))) (q (q (q (w 0x7c0bb84dd00f2 0x19c00282271656 0x5c2358483002a 0x20bc09380b905c2) (w 0x1228cc0050212 0x7c03c865706d2 0x19c1138b2b0906 0x1405c82e1002e)) (q (w 0x3cc1304547802a 0x1ebc0098303043e 0x3641c940f38762 0x244c0a2815b01e6) (w 0x141138b2b0352 0x5c241801500ce 0x6ac28c80b905c2 0xf416840f38a8e))) (q (q (w 0xf60548099012e 0x1ac0cf852115f1 0x514427426180da 0xf413081a90222) (w 0x146400b84831656 0xb84002822703ba 0xf600a80b900ce 0x6a4079815b0a85)) (q (w 0xf408680d901ae 0x20bc002403d800a 0x3cc0cf82ca81e7 0x5c235800505d6) (w 0x3ce28c80b905c2 0x43c13080990fe1 0x1b6439d419f800a 0x56c1c980d912fe)))))) (q (q (q (q (q (w 0x67c0d48913028a 0x2cac0e780f3007a 0x540338005044e 0x2e417080170906) (w 0x67c417403d8a32 0x19c002851901b3 0xf42ee866f0172 0x19c0028227002a)) (q (w 0xf62a381ab0172 0x182c2e2860d17cd 0x164c419841b095a 0x120c595801f00f2) (w 0x153409285ff062e 0xf406c80f38bf2 0x1411380170a8e 0x2e4170801500ce))) (q (q (w 0x4a01ec51908d6 0x30206cc7ab0b12 0x3ae26f80eb0062 0x184407583f71549) (w 0x61c0cd837106e6 0x444066836b000e 0x3cc48980d9015a 0x89c00a801f0c0a)) (q (w 0x5c235831700ce 0x66c28c80b905c2 0x3ae002803d033a 0x362079c8d30019) (w 0x3cc062808916ae 0x89c00f8111019a 0x66c0bb80b900ce 0x362079c005033a)))) (q (q (q (w 0x3ac07980a9015a 0x1464002803d0336 0x30241a58ca8807b 0x2b40a780d881d7) (w 0x322054c0050152 0x19c255851902e6 0xd2c2e240d98172 0x1c5c009809909ba)) (q (w 0x3140648173043e 0x89c1d88519007a 0x11ac18b8067000a 0x5dc05c82e1002e) (w 0x32206cc0a901b2 0x69c01e812d005e 0x19c002806d02b6 0x234c39f402f8172))) (q (q (w 0x2240728a3301e7 0x231c06280cd0092 0x1400f812d00d2 0x133c26e408982ee) (w 0x4c04c80e581ea 0x32438b8173043e 0x146401e80d9018a 0x19c00282270762)) (q (w 0x5dc05c82e1002a 0xbc04480a9005e 0x19c002822705c2 0x10ca017c0a90172) (w 0x12407980d711a6 0x5dc18b801f019a 0x3040b983c88093 0x49c48980990342))))) (q (q (q (q (w 0x1a44634089800a 0x36607a84ce81af 0x12406b817701c9 0x11ac0178343001a) (w 0xb840338227002e 0x1405480150172 0x1c5c044852081cb 0x4440d08afb01ca)) (q (w 0x12406b8519007a 0x11ac170801710fe 0x89c017800d0152 0xbe05c8067000a) (w 0x69c024c1b90079 0x14017806d02b6 0x17a42ea85a0805f 0x197c044c61d0c0a))) (q (q (w 0xbc02481a48153 0x26340444049800a 0x1ffc2cd408981a2 0x23b415740898112) (w 0x29aa068c3590e66 0xbc0248069007a 0x7c054402f800a 0x23241ba85e0807b)) (q (w 0x2cac00f8089007a 0x179201ec035062e 0x19fa024c6051186 0x12401e865500a6) (w 0x231201ecb2b006a 0x15f435d859f0486 0x124a024c5e70c36 0xc5c4c6856914ea)))) (q (w 0xd453d86c10092 0x268c48a83128093 0x2265cf83d51156 0x18142a6830308d9) (w 0xf404480490bfe 0xf601a8a7b1656 0x29c15689ff1471 0x93)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1425561),(6,119309226369078),(7,9298280538107340922913),(10,15503728755),(11,1523798),(12,131956629979247),(13,96768768417927),(14,8389353535),(15,1007731),(16,1116995523670302840),(18,83567246057496),(19,8117544759873206624395),(20,127558852821201),(21,16980123835),(22,1040432131183337642),(23,15503401075),(26,1491030),(27,954875284208885897),(28,516155),(29,11677450286),(30,38385839854189031442514669426562957427),(31,134155586928754),(33,105563317551137),(34,96768768655499),(35,129207784399023),(36,356561491510568154659029254169),(37,819734303193088032),(38,9335174031757284933784),(39,12214255649),(40,15436013683),(41,517976085393694782),(42,56523739179593322934091839),(44,15503646873),(46,1116992771334193214),(47,43525498934207554129354769),(49,1121499123901980838),(51,127006009090072),(55,16643973198),(56,1035927978041524286),(58,549499633517707319),(60,67078129041470),(64,8892371089952704159910),(65,837770698043023475),(66,6715398532393264144462),(68,596756922371422194285708992601),(70,842266599142613106),(71,15704973435),(77,4243233078744013488178),(80,8486321996116502888510),(82,8892384591955425730651),(88,824242854582894678),(91,129205704024239),(93,376371555228545611417929777184),(94,127005874454574),(95,128655746359360),(97,1040434330676355187),(99,60755865068537200627622038),(103,127005338452103),(104,8892371094353166794928),(105,9150639008438073278528),(106,1139547609016713330),(108,864776900026572888),(110,1117021358502363198),(111,7158178969948368552070),(115,563014831990071358),(116,1035894991887269950),(117,1117021357898145879),(118,64878904459326),(119,16711630971),(122,105563586428961),(124,819738702783447128),(126,56825417187140972361957516),(127,136355146326136),(128,4464548950738848653329),(129,15637799073),(130,1581239),(140,136905372598447),(141,72542264575382653808066592),(142,63229301284923),(143,8486367060702696194111),(148,8855256894083166822423),(153,12885876800),(154,9335137974922652164248),(155,7121285486749087408273),(156,16174817433),(158,15704383550),(159,100066296062006),(160,194621209395299),(161,132506923622575),(164,1085496716571304081),(170,864776896872423488),(175,1099002566376079474),(193,549504031027347503),(194,9335174026261203189874),(197,4501523530070524289086),(199,105565397712943),(200,606627495841284146276619214903),(203,1058472917770231922),(204,132506654998695),(214,136904902140018),(215,549504032638099518),(217,1139547607271874674),(218,9334876756245774196832),(232,12281446447),(234,102816619585650),(235,1040434328461271064),(236,102816350888050),(239,105563317084184),(240,12885426239),(242,16912957503),(243,132506654728307),(244,106115422748829),(248,842273747377414207),(255,549504033309188158),(260,1085494516138827951),(262,136905372663961),(263,138550948839487),(264,139100771729565),(265,1058452027854938254),(269,136355214286967),(274,5387097863744825712655),(275,1040432681274695833),(276,1062978720179241074),(277,8670992131822111735862),(279,1035894992423862319),(280,4464643554371925893176),(283,8855473078962056069207),(284,5111781274954066488362274646507576),(287,563003285641101341),(288,36574359938868021761269782),(291,1085473625417834649),(292,1085496716571312273),(293,463901001410535466),(294,134155586650226),(295,8671010148973494411327),(296,639039),(297,1080966727188471920),(299,129208120270962),(304,1040428832446890127),(306,136355885252723),(307,12885418039),(308,508942495175229478),(309,139104396075234),(310,7158178972145177116786),(312,15705333875),(313,704545),(314,160629894382547443879281153818676974141446),(315,292768064666533936),(316,292768064666533920),(317,15704932475),(318,292768064398032928),(319,7785057472245811044377),(320,9187564043223495475352),(321,1121528814205829329),(324,76171182131349937167130738),(332,6899906522572792053874),(336,134705409581170),(338,124808731189362),(340,12656157509982143886111067373794191669097169319877840984350776),(342,53332220182560),(346,9335137998562622144688),(347,53332488683552),(349,15436677319),(350,13423403142),(351,4058639516323945988113),(352,139104933027954),(354,76171514199765411928932528),(355,126456722677824),(362,4464621029226359283768),(363,13691871370),(365,14161166451),(366,129206643695786),(367,35667554893689309088047126),(368,127006143307800),(369,129207784546445),(370,1139543212648005808),(375,12282372246),(376,20771662172870716324128207566990401615),(377,508967238281003056),(378,4464404833902378016800),(379,563017031416119356),(380,138555110105203),(382,136905641074802),(383,508967238012370992),(384,9298239945236414079055),(387,1139516821147615377),(388,1085484072456175761),(389,138550679928951),(391,15436898419),(394,842273746773524594),(396,102816619348082),(397,102264782938136),(398,9335169523761758765171),(399,14228807826),(400,531483586009358398),(401,1116998272918601785),(403,101167351881842),(407,544999332425162777),(409,1085473625417687185),(410,606657117106733172121756975256),(412,67078129041467),(416,100063276548158),(418,8670915580528077717550),(419,122408203798455938494070850),(420,1040433780785995891),(423,549501283858890807),(425,58034195383254618657792033),(430,16644776088),(431,124259378307186),(433,136905574072434),(434,292764215570333721),(435,6899902034917157068915),(436,1040427728639885391),(438,846779544618819698),(439,129205234262155),(443,9298276030114566692978),(444,14564352151),(445,549502383840485435),(446,1135043460707270770),(447,1053928082161541213),(448,842274297670410354),(450,864758206584176687),(451,16913244316),(452,508960090112655377),(453,644075225155715142),(454,842274297670066290),(455,842274297670320242),(456,76171477274727327435513970),(458,138555109695602),(459,1139547061005811827),(460,127005337968730),(463,129204361674891),(464,12282175623),(465,1098993770350174322),(466,136904903041251),(467,1139547610493157490),(468,1139547609687883890),(469,15705358563),(470,124256760512626),(471,1085473625686122641),(473,864793393238073377),(475,544997684567400496),(477,3800425643784360353817),(478,1139547610694869106),(479,129207784259722),(481,4464621008333423509521),(482,64878568759355),(483,132506655146159),(485,1040455771086053542),(487,4464643552723061112888),(488,132506654998704),(489,102816552321087),(491,1121525515335098482),(493,436899196600541213),(495,6899911046513921441906),(497,6899906538516784439359),(499,463919145969770518),(501,309520677413186298173245317202),(502,9298181398442399359055),(503,292764765259038737),(504,8486285963469381099566),(506,517963990832963654),(508,1135039063197139040),(509,7305698874393506152583),(511,1080988716816547951),(513,76171476923422911161360416),(514,12885418031),(515,69822365989283351690920078),(517,16643973235),(519,842273747377455120),(520,864787345521631265),(527,15705358447),(534,309521886228307428464094838833),(535,2474746159650508610282520186388512),(536,131957100691567),(538,1058472918307094642),(539,9335151508811345649778),(540,138550679429167),(541,76171477301709337948700734),(542,138548129783824),(543,1121528814205796553),(545,594280738954456769969970430070),(547,9335174021861411586162),(548,76171181937670408070619168),(549,102266796621887),(550,9298244509318241591471),(551,4353954082180255375410),(552,1139547607271792754),(553,12483256440),(554,4868164588112340622781091123232830),(555,72544035543945052127453272),(556,1040433780853497971),(557,436899746691678225),(558,107214867447922),(559,12282355865),(560,579414578187675272741955616882),(561,1135043453391888462),(563,139104932470898),(564,1121523313359118450),(567,69517477811373728655401039),(568,842273747041992818),(569,1139547610090733682),(570,127558852821169),(572,16376160370),(582,139104396075216),(583,128655343706179),(584,1058473471284396146),(585,436896997979717657),(586,563014832191529022),(587,549495785227149374),(588,770174366729855055),(590,581890458266250487958012887072),(592,9335156012413523566796),(593,1139543209359646895),(599,1053909390933622846),(600,9297843613625127403552),(602,15704481907),(603,3800466176182080430105),(604,16107307089),(605,9297861653862831292448),(607,15705071739),(609,828762947891159155),(611,1135044007845879987),(612,4612235521361185693788),(613,1040440378124591218),(614,4612235521360111829052),(615,702640713217277984),(616,76471716269595242729095282),(617,139104932790386),(618,864786796168028223),(619,475425499119963077404219588671),(624,4169256928723025002513),(625,1058448729051619442),(626,9298194909241549479983),(627,1058472918307430514),(631,8671010165468115255410),(634,1053969318680060019),(635,129205167054990),(636,131951596798041),(637,549504033309048879),(638,1121515066820518030),(639,1053907191373496382),(640,8375664083209836191859),(641,4501550554418610970686),(642,581890458266250536891381235826),(643,508942496047685664),(644,124257364795506),(645,100616455217266),(646,15436529783),(647,102266796204086),(648,12282355847),(649,1058472917166243954),(650,623994322433395991163601018912),(651,783706608773414958),(653,139100771664029),(654,1053944579668443311),(655,16643973216),(656,124804368777350),(657,12550856851),(658,9298023757610289201184),(659,138551351492671),(660,100067236380735),(661,1035908187906162790),(662,9335137998014409965762),(663,16912220223),(664,1080944184179867760),(666,1597526),(667,74962255793747676921192480),(668,136347495669789),(669,626470506366937841476809498769),(670,8670992137874325233798),(671,1080990362594361406),(672,1053922586415644778),(689,549504032906534974),(691,76167934882819243250024472),(693,6715051742575290744849),(704,15772016779),(711,70729023456002577330749554),(712,1121498569716383806),(716,1139544862251368636),(724,132502896558222),(726,76171182126819393397252158),(727,4243233072146943696958),(728,8633724813569472331824),(730,11677851755),(731,100067236323391),(732,16912859182),(734,12483674158),(737,1135009368866996334),(742,139101174235293),(745,7084333434208688529440),(748,83569393803297),(757,3800470679781707800623),(761,72544183072812711155384374),(768,138550680223807),(783,569507428439228404984684601398),(784,131953609867318),(786,436899197539844125),(801,107208558444576),(803,436897547668422673),(804,869297544634531894),(820,15503581329),(824,549504033107664943),(828,517962341498339350),(832,1139537162514776127),(839,127008157278374),(844,85766269313049),(847,16108044399),(848,105563586494497),(851,1080928789472985135),(854,114905475383328),(857,783705507583754289),(858,1080969473349263407),(859,508960089509019718),(860,16108011631),(861,864774697379110967),(862,544997684231815238),(863,131956831797359),(865,138553901146214),(867,9150620950603217240134),(868,16912957563),(869,1058439927119224895),(871,12416393279),(872,1135007167494406169),(873,4243161012903638130713),(874,12282380438),(875,463901001343385614),(876,544971292731129894),(877,15839617219),(879,9297978718315480530976),(880,1058448728514674830),(884,71031291808897980530016319),(885,136901748514951),(886,76171181910599330202771488),(890,15704998011),(892,15436030071),(894,16644882551),(895,4464621031976145002513),(896,136351656632407),(897,16644489335),(901,102266258858047),(903,9335137998011658223760),(905,4612217503663067455550),(906,127558852821209),(908,15704481888),(909,127008761127095),(911,1139543212648317130),(913,80273610948694),(914,11745239175),(918,12953518225),(919,851266649558089786),(920,702645114417979425),(922,977343248056188945),(923,80273610948698),(924,1134987379708313724),(929,1040432131049119914),(930,481935193411149850),(931,138555109113975),(933,819735405792378934),(936,1040432131183337622),(937,136351656386614),(940,1121496924475826326),(941,1134990677303369817),(944,136351925067834),(945,105560700477504),(946,131954281144384),(947,136903694680231),(949,106115221397649),(950,106114684608672),(951,436897546594680849),(952,102814740168794),(953,1058448728581857446),(954,105565331505215),(956,1062978718233223343),(957,105565330866239),(959,4464575984432314523670),(965,15436013658),(966,1035911484024758359),(971,16643973210),(972,7084369463005371957271),(973,132506654916783),(976,1044962120432017583),(978,1135009371148263485),(980,105564794118208),(981,15503745190),(982,15435948118),(983,80273610948686),(984,136905372483777),(986,12550791307),(989,702645111263707169),(990,102816686727315),(992,132505715417264),(993,131957100232815),(995,16912711773),(996,35666521691354353029660697),(998,1121524412534620214),(1004,1135039612953501872),(1005,508966138500882511),(1008,1035927975893524519),(1010,103366643761203),(1011,1058448728581857422),(1015,1058470169796796554),(1017,106664910053514),(1019,4612194984015663169596),(1024,4169428079254035619857),(1026,571996609764109536384279568406),(1028,1116992773347090489),(1030,9298028310144627376284),(1031,1080917242789150752),(1034,4612122917624860639257),(1036,129207784136843),(1038,69822365957758153963716671),(1039,1139543212648317098),(1041,12483256398),(1043,131953878589552),(1044,4612208489316584267835),(1046,139100838338653),(1047,11745443982),(1051,1135039612953878704),(1055,1135039063265132748),(1056,4612231007312976240665),(1057,9298280541961001042096),(1058,1135039612953878721),(1059,9298194941127722131495),(1060,15704383535),(1062,55616491367525793297227912),(1064,623988277804297944960393756820),(1065,16175169744),(1067,7158165463547801387146),(1070,56219330774669348005593143),(1071,9150422813657874776121),(1072,16712106200),(1073,9187451427393683931302),(1074,70730536107031019956355210),(1076,684627416971264024),(1077,1058472921193210031),(1078,76169411023194641223909392),(1082,127008761110705),(1083,139104060383445),(1085,1053944579198673062),(1086,1116994972370542650),(1087,14564253830),(1089,1117024657037000736),(1092,4538335941879778246681),(1093,9298240006267967471818),(1095,1080947480969617497),(1099,136905574195408),(1100,127007620407462),(1101,138544975421518),(1102,1053967120327983279),(1103,977349845126438944),(1104,16913350779),(1107,128653061865561),(1108,1085474175173714095),(1109,1121528813870252208),(1110,131956831346800),(1111,4464621029226963206169),(1115,436896998114123801),(1116,15503999174),(1118,626472924366164548418442690754),(1119,4612235510914348630090),(1120,136354877866095),(1121,837753100084912186),(1122,3578961118364319547417),(1124,702645111263797276),(1125,4464643538427195088921),(1126,680108420825276486),(1128,562080092648846046909522927698),(1129,4501523500381562552346),(1130,132506655146167),(1132,138554572234864),(1133,684600475714789463),(1137,8523269561548874596490),(1138,1116981226327212048),(1139,869283245278765084),(1141,563003285842886688),(1146,7158129430352131932298),(1153,100615448510488),(1154,54103895071279337860964374),(1158,1121530462130856089),(1159,129207850950711),(1161,86321931640974),(1162,1139547611097522392),(1163,481939042305957930),(1166,4353895526037841174575),(1167,109413756493959),(1170,1121530463808970936),(1171,8375628020875564834898),(1174,4243215057748501389391),(1176,4464643543925894299718),(1178,12483256416),(1179,9335151500565276999836),(1180,136904768684199),(1181,136904701657304),(1182,138548666654744),(1183,136904701657271),(1184,136903694753952),(1185,436896997308817433),(1189,1080969471873433647),(1192,864758206583922735),(1194,896269657999597593),(1196,4464643554371925901368),(1197,127008761045127),(1198,1040455771018674311),(1199,127008761127078),(1200,4353827965996921970713),(1206,563003285104230429),(1207,4464548950739855573017),(1208,12214788151),(1210,974903),(1211,124806851911818),(1215,1116979029653635192),(1218,680106771759169623),(1220,9298240006267967332527),(1221,1121502972125511855),(1223,136905372664016),(1224,1139547061341741273),(1225,824254399454986286),(1226,1139544860908806301),(1233,14295900304),(1236,517970588439609431),(1237,1121528812058198169),(1240,14832705692),(1243,9335151511563212128460),(1253,132506990731457),(1259,1121515617918664857),(1262,105565331505198),(1263,896281202939060246),(1266,136904768684185),(1267,136905372663991),(1268,842273746773524627),(1269,136904701575351),(1270,1035913683047768091),(1271,6604483882421463040082),(1272,1035891142656983127),(1273,136905574113463),(1275,7158178974346951868550),(1279,517963990832963606),(1281,4169401045560032878617),(1282,1040432681274704047),(1284,129758144512209),(1288,15435948128),(1289,136905372664001),(1291,138553901154415),(1292,1135013221654544545),(1295,128655075270710),(1297,138546787590233),(1303,139097952608303),(1306,1035896640617848925),(1309,126456320450662),(1310,136355548889177),(1312,63228361768982),(1313,4612231007314720849945),(1317,129205167079563),(1318,12953452697),(1323,15435948079),(1325,128655343706208),(1327,132503433502859),(1328,1085463728604979342),(1330,127558852821167),(1335,16107036719),(1336,106115221545120),(1340,136904701427887),(1341,105563317993505),(1343,102816619479187),(1345,6899906535768877908119),(1346,873796744135131270),(1348,35667554925223303646330918),(1349,1040432681274695830),(1350,864774697849143329),(1354,8670987639222433071242),(1359,1080969475363045439),(1360,4169256924873861890073),(1362,127008761045158),(1365,100615448510550),(1368,873799495061913738),(1369,1035927976296177703),(1371,837749804301860987),(1372,105565599522880),(1378,1134960438317531168),(1380,1116995522328051832),(1382,4538191809097368862745),(1383,508960090113040416),(1385,12214788186),(1388,102816149790859),(1392,132503433502890),(1397,941312800562167878),(1399,9187523493234663153830),(1404,127008760971398),(1405,127008760971407),(1406,126456320352314),(1410,101716570980494),(1412,85770296369245),(1414,12416573610),(1415,129205167136943),(1423,1121530462466408600),(1424,76171476761267485650124832),(1425,106115221553295),(1427,4169459600052776476686),(1429,105565600006207),(1431,1139543212648366256),(1434,3579078226248483471389),(1437,69822365953250156289835071),(1438,100067235807295),(1442,106114617442457),(1448,105565330817087),(1449,53198639723788536736989320),(1450,136902151102624),(1455,1035933479626129471),(1461,128655344214191),(1467,105562780581921),(1468,864791193677455376),(1470,1139516821147680944),(1471,864770299802632225),(1478,702645110793838625),(1479,136904701657263),(1484,74959009283906837427200087),(1487,16644243545),(1491,101167352111257),(1492,15637799054),(1494,83569393999950),(1495,571996609764109536384212213782),(1497,106114617385023),(1498,1135044011470176432),(1501,127555698098265),(1506,128655746261056),(1507,14564303000),(1509,562985691509030944),(1510,15704383578),(1511,4501537040870077489214),(1512,126456723005504),(1513,4612194985665400274992),(1515,72542264228618128427761696),(1516,15435948122),(1519,508942495779250208),(1520,596758433233301061579059953696),(1521,129758144512204),(1523,1121528813870317752),(1524,864786796167815192),(1526,14027415690),(1527,131947905630289),(1529,100617059180686),(1531,1135033558256771143),(1532,4501523517975896342554),(1537,8486011236745285468177),(1540,15704383584),(1541,16711688337),(1542,136902151209135),(1552,136903225057464),(1553,4612122915424226746393),(1554,1040432681274720431),(1555,127005942538390),(1556,119311240331438),(1557,127006546452650),(1564,83570467921944),(1565,100617059246230),(1571,3984978655114472939567),(1572,102266795712559),(1574,139104932995265),(1578,623994322433377999307495825440),(1580,702641815480746077),(1585,136904701575361),(1587,7449870383),(1588,11677851744),(1590,8855301946574799224879),(1595,7158165463547868733606),(1596,132502896590993),(1599,96768768458887),(1601,788217906056077447),(1605,8855473083357954695207),(1607,128653062004760),(1620,136355146301551),(1621,105564793913407),(1622,106114617417881),(1623,138554169589871),(1624,100617059385494),(1625,7449788463),(1627,698125018559299658),(1633,14027382918),(1634,3578961118364319481888),(1637,1053967119858139311),(1646,15704383574),(1652,136905372475552),(1657,1053945679448522926),(1664,139104126623791),(1666,105564793995327),(1669,7084333430913241235519),(1676,4464643538427194843158),(1678,58639802162356030840946826),(1681,9150639005139001606187),(1684,136901480038550),(1685,129205167055009),(1692,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec2f7817d0e1d 0x23ac21484210bee 0x29ec02485e70bc6 0x124310813b07a6) (w 0xd453d834101f2 0x195a024c13b07a6 0x2241a684f903fe 0xf40eb83d30092)) (q (w 0x4ec00f80350906 0x195a01ec02f002a 0x63c05e4049975a 0x2f64f58b9e8153) (w 0x1b2a06bc2ad0b95 0x35c3a184f50ede 0x101412880a9060a 0x128c30540e5802a))) (q (q (w 0x1d0c27a817d03ca 0x35a079c039140a 0x39407985cb0606 0x35e00a840504a2) (w 0x35c2a6840f0a91 0x2f453d8039080a 0x35e00a802f007a 0x1e8412e83970551)) (q (w 0xfdc0b880c30116 0x2bec36a801304e2 0x8043f9806d021a 0x1d0c02281a70f56) (w 0x2a40178159140a 0x145421d40e5802a 0x226413283d1126e 0xf2415e82ab1362)))) (q (q (q (w 0x11641a4817109f6 0x540178a7b003e 0x56e0a980e50076 0xfd416e83d10cfd) (w 0xae415781110466 0xb6c00983370046 0x25dc36a8501013a 0x98c1c382f906de)) (q (w 0x54c3d5802f002a 0x1a32011c2b104e2 0x2cbc44185610202 0x13ec13883c90046) (w 0x4ec53d8d3902e2 0x54c072803b0152 0x2f406b815b03ae 0xf4241801f002a))) (q (q (w 0x133c5204023805e 0x29ec0118c270146 0xf400a802f017a 0x116a011c03d13d6) (w 0x199c2ab865306ea 0x29ec011859d0cca 0x2812011c015005e 0x27ac339403d8186)) (q (w 0x155c01e85c70202 0xbc333857b002e 0xfba04ec0150152 0x30e2ad86910416) (w 0x15e42aa81010cc1 0x2a400f80790852 0x15fa06bc4050906 0x2a453d80d70186))))) (q (q (q (q (w 0x20b44ac40c393d6 0x175c2e982590416 0x3cc3858be90b72 0x35e00a80a9005e) (w 0x10ac06b81e70075 0x35e00a802f14f6 0x29ec06b84b90559 0x35e2418015005e)) (q (w 0xda401e81b50b85 0x195c2e58159034e 0x27ac241801f01ae 0xbc04e80bd0186) (w 0x2072011c023002a 0x2cac1e98109020e 0x1240ff888e807b 0x27601a84830112))) (q (q (w 0x152a05ec6470a89 0x2f432385590da6 0xc5c4b040bd806a 0x2f432a85790bc6) (w 0xbc53d801f013a 0x8c01e80350906 0x7fc27c40bd802a 0x2f432b80f90112)) (q (w 0x54017801f007a 0x22601180350906 0x17a42ad820307dd 0x2f653d861d0afe) (w 0x22ac2b285030a9d 0xab417d84b90606 0x2740428a7b0852 0x2244ee8775017a)))) (q (q (q (w 0x7c01180350906 0x12e2011c015005e 0x3e2042c2fb1156 0xd0c00a8a7b055a) (w 0xbc011835d010a 0x22ac4d180d08113 0x85c502409d8f82 0xd0c53d82ac8187)) (q (w 0x8c017835d010a 0x120c3534085802a 0x21433385cb1a0a 0xd74044809d0186) (w 0x8e00a802f0046 0x120c00f81830cad 0x268c141831c810b 0xdc444d848d1a02))) (q (q (w 0xe142148849056e 0x21453d8483003e 0x5a40b084c2810b 0x7c01a86530306) (w 0x5a45f340898046 0x2240428343173e 0x54017818d0396 0x27ac01a40858046)) (q (w 0x1240dd84f90316 0xbc00f8343173e 0x226042803b0046 0xbc53d880f0ccd) (w 0x1a3204ec0150112 0xab432b40c3855a 0x12e404e80c300a6 0x22400a802f14f6)))))) (q (q (q (q (q (w 0x226181849280a7 0x21401d81bb00a5 0x2aac65840538046 0x56427a839f02fa) (w 0x101401a80170b8e 0x2ac2042c01500a6 0x5641cf87ab02d2 0x1522011c02309ea)) (q (w 0x8c5f48d050112 0x1014128802f14f6 0x8e042801500a6 0x93c59d82711549) (w 0x2cac09f8109020e 0x99c202802313ba 0x19a4011c01500a6 0x120c00f894a80a7))) (q (q (w 0x5402989dd006a 0x195421480ec810b 0xe12044c0350906 0x27fa04ec0350906) (w 0x2742148657175a 0xd400f80a70112 0x2492044c77513ba 0xb842be85710322)) (q (w 0xbc00f808900ce 0x5402980350906 0x24543684067810a 0x214033856f001a) (w 0x140a006c035005e 0x178c2ee85f50852 0x120c00f838480cf 0x2142148678810b)))) (q (q (q (w 0x120c00f8067014e 0x2e7c3ba89dd006a 0x15c4214837a80cf 0xd400f82e10af2) (w 0xbc00a805313ba 0x54029800d00ce 0x28bc1c2400d805e 0x8c2033c40b003e)) (q (w 0x195c33084630416 0x102c03380ed0852 0x19c0c1865280cf 0x194a033c01f0816) (w 0x54c261408592a2 0x7c042800d042e 0x8c00680a900ce 0x18c22c4085802a))) (q (q (w 0x2a4033816902c2 0x22600a8023001a 0x2244a582170501 0x7c03380850906) (w 0x340548023005e 0x10a408e4023802a 0xb842bc857b0ae2 0x14c017803b0046)) (q (w 0x19e4c285c88047 0x309c69c89270da9 0x10142e4831700ce 0x8c26a8cab09e2) (w 0x54017800d00a6 0x105c03c400d803e 0x150416987ae802b 0x334070877117f2))))) (q (q (q (q (w 0x106403c4023896a 0x14e51186b0805f 0x1e2033cbcb0c09 0xca443040858d92) (w 0x2260488379063e 0xf040f781cd0499 0x7c0504091828a 0x25d401c84ae813b)) (q (w 0xa2a050c1050bd2 0x1812061c12b16d6 0x17a2050ca5b0142 0x1a32068c10512e2) (w 0x29433b4015802a 0x296068869307f2 0x286052802b0141 0x1a2a052c3c50ced))) (q (q (w 0x1c642574015802a 0x122c015877b077a 0x18ca068c5e9006a 0xac42240d7897a) (w 0x108431540e587d2 0xfa4247807901e7 0x3942fd89750072 0x406245862e81cb)) (q (w 0x39413380d70ac6 0x8f417240e58c56 0x81413e82f50356 0x12cc135864e823b) (w 0x124209dc2570c66 0x95c1ec80290332 0xa600680e50c82 0x396148828f117d)))) (q (q (q (w 0x56e148828d1261 0x18dc1a581190c95 0x2bac14682910676 0xa34317862b084a) (w 0xa431e8489051e 0x61c48e85c0830f 0x18f42448293051a 0xa3448e40298052)) (q (w 0x308c2cb41878526 0x18dc317864f0aea 0x62e015812f0256 0x1b620c8c6bd0c95) (w 0x35c03c41998fca 0xa4322826f083a 0x1074338419b8202 0x12140148645033b))) (q (q (w 0x18f20cfc5c1003e 0x12cc3194187830e 0x19040cf83bd0c9e 0x17040c385c10336) (w 0xa3435e418789d2 0x6d601486450526 0x51424883cd05e5 0x6640148645083a)) (q (w 0x6c40bb82290802 0x6d431e80290c8a 0x66611e85c10c82 0xbec039807d0aa1) (w 0xf340b9816d05fe 0x6540a2805b0922 0x107413781990326 0x18f401486450362))))))) (q (q (q (q (q (q (w 0x19042e0864b036a 0x6c413782770226 0x192c10280290c8a 0x192c102827d0b82) (w 0x184c0d8826f030e 0x17040cd80290c8a 0x6742e04073833e 0x61e08080290c8a)) (q (w 0x35c320407380e6 0x64e073863281af 0x656147828d0d6d 0xac24581930c9d) (w 0x170420e826f0c5e 0x1ce03980290c8a 0x61c0c9c4c10c65 0x642039c0730bf6))) (q (q (w 0x106419c418781de 0x61c01486450c7a 0x18f4149828d0bf6 0x18f20c3c0290c8a) (w 0xbe0148645005e 0x1cc147838b0dc1 0xee40a281870c56 0xa4c01486450832)) (q (w 0xf4a0c8c63d051a 0x62e0f182670316 0x62c017819101ad 0x61e006802f830e) (w 0x17ea0c8c25710d5 0x35c03981910326 0x17ea017c02f030e 0x18aa039c0390316)))) (q (q (q (w 0xa432280790836 0xa6080802f00e6 0xbe148828d0675 0x18da039c1950c6d) (w 0x35e32784b301ca 0xa42ef813b011d 0x177c12b88d481cb 0xa3c1f941018052)) (q (w 0x40432080e50526 0x19040bb80f30277 0x2c3410440f38202 0x11c20c3c0290bbe) (w 0x4ec0bc85fb196e 0x3cc0c385c10b6a 0xa42ef8291051e 0x404320863301ca))) (q (q (w 0x3ce243815a81cb 0xd0c1a6890d0ae9 0xb0413a80290bbe 0xa7c14680f30c96) (w 0xc00085b30c76 0x18f42438633053a 0xd7c01f400181ca 0x18dc000862e8007)) (q (w 0x1912000c63301ae 0x6315800100e6 0x43178483005d 0x1d6400f89ee805f) (w 0xd343258575015e 0xa44149802f0696 0x18bc24180290bbe 0x1872000c6370002))))) (q (q (q (q (w 0x22e2014c6930056 0x53c2d4402f852a 0x226c1b9830080e7 0xfe415682b717de) (w 0x396129860a81af 0x3ce0c081510025 0x1812080ca030c51 0x2b3c32a40a5814a)) (q (w 0x134c09dc6770686 0xc9c0798a8282b7 0xe3c0fd87710756 0x11a43758509042e) (w 0x19f2079c635098e 0x2c2411e87e70fee 0x4ac0db8c0d0212 0x3cc5a88b3d0c02))) (q (q (w 0x1e433b868503ca 0x56e0ad86550836 0x54c4f982a103f1 0x2b4c3c58217127e) (w 0xe3c22880f282f3 0x3ce0bc815b01de 0x58c0b3813b0955 0x61e1ee84908277)) (q (w 0x14940e1805f0ab1 0xb3c0ba81ab06ca 0x16e40028c290afa 0x179c1a1867b0cca) (w 0x8f4270405f8cee 0x6e411a861b0ab2 0x26240d182a1036e 0xbf4215805f02fa)))) (q (q (q (w 0x13b407983a7094a 0x6b409d818701de 0x179a02fc17902b6 0x2c3c01d818b9542) (w 0x85c110861b0afa 0x17c2554193843a 0x13b407781ad0326 0xed202fc17902b6)) (q (w 0xe6c33d803b0fc2 0x3cc275849b06c6 0xf3427681870326 0x4ec02f816d0ee6) (w 0x5e40ad80ef035a 0x4dc11f859e832b 0x62c1c4861b0ab2 0x19dc002857d069a))) (q (q (w 0x134c342803b0cca 0x17c0b68773032a 0x6b409d819301e6 0x5e40ad84ed01de) (w 0x1f8435d87c880bf 0x3ce2be84050bce 0x6ac1c08bcb0c05 0x85c1d38685058a)) (q (w 0xf840bc866501e6 0x17c33f87b10c36 0x24ea079c5c90c6a 0x4de1f082570e2a) (w 0x1e2079c00501e5 0xab209dc137035a 0x108c09d415b91b6 0x101407981370cfa)))))) (q (q (q (q (q (w 0x19fc3d881790b92 0x56a079c63500be 0xbec17386771356 0x3cc0dd81190882) (w 0x18d402f867f07c2 0xd54184405f8cca 0x1ec45468b7f041a 0xc32079c6770c6a)) (q (w 0x6e4019807705d2 0x2d146108b7f00d2 0x3cc33b81130442 0xcc034807c81e7) (w 0x3cc33b8b7f0372 0x17c0898b550086 0x1564090867681e7 0x10c10e828b0386))) (q (q (w 0x44c07980050afa 0x3bc5e7405f80be 0x1c4c12a86630d56 0x1a3c53782370e62) (w 0x9cc027848b1852 0x44c08285290076 0x5b41d384a505fa 0x70c1438b5502c2)) (q (w 0x87467489410516 0x9fa079c11300be 0x222c0278097121e 0x2144230831904da) (w 0x25e16b82730226 0xdb402780ef00e9 0x25c04580f11a52 0x77c35082730706)))) (q (q (q (w 0x434087807f0686 0x1f403280610026 0xb240898bc7006e 0x1f04537840514f6) (w 0xdb203fc0f31852 0x13c03a80ef04b2 0x29bc03f83a7042e 0xb343508273080a)) (q (w 0x184009810d0f82 0x2f1c01b807d00ca 0x29ec61482c90226 0x48c2df403781e6) (w 0xa8c01b40658b96 0x3cc0ef80651852 0x85c03a804e806f 0x25e1ee80e880ff))) (q (q (w 0x2654077807f074e 0x3a632b842904e6 0x25e32b8429012d 0x12cc04b807f0949) (w 0x195c21480e90d26 0x2654314407f84e6 0x4cc03c80ef0966 0xcb403f81230f52)) (q (w 0x1a8402f80370656 0x3cc0ef8065080a 0x1fe0998384806f 0x122c34489eb0bd1) (w 0x1fc2ec8385090e 0x4dc52b407f84e6 0x18a2074c13d14de 0x1fc25986930246))))) (q (q (q (q (w 0x3a402f803709a6 0x3cc0ef8065080a 0x23640808692806f 0x13c28683850966) (w 0x9c151868f1562 0x2f1c17e83831852 0x71c25584a5074e 0xdc0b0816902da)) (q (w 0x77c032840501d2 0x3cc02f86a114f6 0x308417e835a804f 0x5940b1807d094a) (w 0x6e40348ba9034e 0x9c079811314f6 0x2ea449c81a6806f 0xdc53d81b900d2))) (q (q (w 0x69a013c0f3004e 0x32404380050822 0x12ac0b9816d0196 0x88408989410ece) (w 0x11c5da4037804e 0x275c186829b08ba 0x1f403b83a705d2 0xcc0348ba917e6)) (q (w 0x44c00283570442 0x154a032c027006e 0x1fe31c8615024a 0x44c208810f1099) (w 0x5fc2c74087800a 0x244c0a680df0026 0x3da065c1a7105e 0x3a612f885105da)))) (q (q (q (w 0x3a43b9800f07f1 0x5cc0b283a7058a 0x104408680870132 0x262c027848b0196) (w 0x19407a807f055e 0x2d541ab822104e6 0xdc1aa8113000a 0x2bc1774065804e)) (q (w 0x9cc00785ac81e3 0x4a007c1130c02 0xf5c2c082bb07f6 0xe9c48980f1001e) (w 0x5b407a807f010e 0x5840dd81b902d6 0xd5c0028b5500ca 0x44c0138221006e))) (q (q (w 0x13dc0868504801f 0xaec1fd8591016e 0x12ac293850d06ae 0x5b4078839f0d72) (w 0x5840dd81b702d6 0x9e00283d70442 0x1b4086808d0025 0x2dc3f3803782fa)) (q (w 0x1fe35c859080cb 0x1a409680cb16a5 0x42406440338066 0x69c043c173021e) (w 0x23611087670956 0x19422e884300fd 0x88429385810a1a 0x140138a4d07ae)))))))) (q (q (q (q (q (q (q (w 0x136c04c825c804f 0x42420680130182 0x293403283fb021e 0x59c5d482bb13ae) (w 0xd5c23c817302da 0x9c26982c1074e 0x145d383d70b02 0xe9401f40278442)) (q (w 0x134c16083a706aa 0xeac01f40c98442 0x35a01fc3dd0936 0x3c65da800f0a1a) (w 0x29e40ba801b10fd 0xd5401f80f1029e 0x8845d3808d0686 0x6e00280270192))) (q (q (w 0x122c1b9856b0a95 0xd406b85ad0616 0x5b425583430a4e 0x6c0dd81b70372) (w 0x17c5d380270192 0x6e0028221001e 0x52c0fc81d50a39 0x54c57783c8804f)) (q (w 0x236201fc3dd042e 0x236361843d1002 0x1f043d882a706b5 0x8da064c1c51426) (w 0x35e396812b099e 0x8741458035001e 0x1b6c27781050686 0x3240c68bc7082a)))) (q (q (q (w 0x23433140f18036 0x63406b408d91d6 0x12e405d875a81af 0x1afc39680d7046e) (w 0xa2c0788c630a1a 0xd410e800f00be 0x63400d80c9020a 0x8dc04680788177)) (q (w 0x14340c686bf0872 0x5b40e181871776 0x3c02f80bb02c2 0x3240828035043a) (w 0x133c04b408d8036 0xd0c0778c490e5a 0x1340d98b7d04b6 0x23426982c1074e))) (q (q (w 0x6c10e8105001e 0x13641fb81a2809b 0x6cc5be8b1f0b7a 0x874160844708a2) (w 0x303450c8b54811b 0x13400d808d0b72 0x2342dc8b551a56 0x12a026c01b009a)) (q (w 0xd400787c700ea 0x3243e18c0b035a 0x16e421c804d0036 0x11d4038404b820a) (w 0x33cc0b684a50542 0x10e40258255050a 0x87408285b90f86 0x1340d6801b0192))))) (q (q (q (q (w 0x15428684548097 0x69c63f8bbb029e 0x1f1c08381091752 0x6dc5aa8c0d04aa) (w 0x874082804b0142 0x1340d6801b0192 0x2e3c21880708097 0x7940648105113a)) (q (w 0x1a3435985b0811b 0x1cd42f840978d26 0x14342458c630a96 0x2343e1809700f2) (w 0x7940648105006a 0x70c3b5880c811b 0x6c007804b011a 0x12e02681ad043a))) (q (q (w 0xb045e38b1f136d 0x324026804b09a6 0xe9a025c01b043a 0x342026c447074a) (w 0x21fc00481db055a 0x22f406a889705f6 0x1a3c1ad832b064a 0x2f1c1a1800f0792)) (q (w 0x85c160847909a6 0x6c026816302e2 0x2361af8472809b 0x134c046804d0755) (w 0x15cc0aa8888809b 0x3bc4ca82790c3a 0x14343ba83ff00f2 0x80410b8b0d006a)))) (q (q (q (w 0x13bc296804b001e 0x6c5e382c108f2 0x234026887707ee 0x134c19583a9047a) (w 0x161c56687cc812f 0x1f6c63640bb8a0e 0x75405d861d0c46 0x1004025800f01de)) (q (w 0x35419583a9047a 0x68c1a283a7079a 0x14b4233809708a2 0xb0423c801b178e) (w 0x134046887707ee 0x2ee15584d3064a 0x1972038c40500e1 0x5c2838697092e))) (q (q (w 0x2ec03883a3031e 0x68c1a283ff080a 0xfdc11e809708a2 0xcac19288770752) (w 0x234025800f0556 0x13429684ef08ce 0xb0423c801b178e 0x4a40f6407189a6)) (q (w 0x352046cc8b0be2 0xcf40f58311039a 0x2345ef87990bba 0x2362868035080a) (w 0x2c3c0778b2b0a7d 0x85c286808d13ba 0xd6c16683a70402 0x13429684ef00e2)))))) (q (q (q (q (q (w 0xb041a18bc708f2 0x12c00d800f09a6 0x1c6286807e809b 0xffc03c84b318a9) (w 0x17c0388b0f0b72 0x12c0268527001e 0x11e4277850d06c6 0x1c600d8bc7093e)) (q (w 0x24f442387c90bed 0x68c2dc822f0966 0x1434038844107ee 0x2f1c02f836309de) (w 0x13429380350036 0x58c0b882010096 0x1c624f847902d2 0x17a2046c13d00f1))) (q (q (w 0xac4046848b0be6 0x6b43ec83ab0792 0x149c01a805f00e2 0x58c0b8804b009a) (w 0xe24f800302d2 0x227a038c3430dbd 0xb12046c05f001e 0x277434683e10376)) (q (w 0x1e431c84270832 0x25e24585270d12 0x2ee53c84fb0b71 0xb2421f82c30d1a) (w 0x129420982fd06b6 0x18e404b83dd09de 0x122c5e384b3011a 0x12c293800300e2)))) (q (q (q (w 0x17c007801b009a 0x2ec355408d806a 0xd6c164843f0586 0x12940d6841305fa) (w 0x122c5e383dd09de 0x1c40468651006a 0x13402585270006 0xe02f800f0036)) (q (w 0xc04bcbf71285 0x1c404686930b1a 0x6c007805f006a 0x3bc0c14003809a) (w 0xb1445483810b72 0x198c56786ab07c2 0xc10b8343001e 0x1a7424386510d26))) (q (q (w 0xeaa038c04d0cea 0x14240ea83df1496 0x1c40f2808d864e 0xfc0018217009a) (w 0x23ac37640718006 0x121c66286888177 0x63c03f86b50f4a 0x1f042dc807d01f6)) (q (w 0x52c085810f020e 0x85c0fc86d502c2 0xb3c164825f003a 0x2ee05d818e81a3) (w 0x1fc2438c031159 0x9c0d581b910da 0xd0c41f80bb0b72 0x27c06882a1003a))))) (q (q (q (q (w 0xbf41ad8383064e 0xfc10b808d002e 0xc038801b178e 0x17c007804b009a) (w 0x1e942668066804f 0x41c0c780fb0f8e 0x6ac17785b90216 0xa8c01382c51152)) (q (w 0xbf41ad8383013e 0x12cc00784a508ca 0x97c193805f00e2 0x6c5e3803f011a) (w 0x12c0268003042e 0x12e45e988ac804f 0x1f42dc807f0d6a 0x11e4087810718ee))) (q (q (w 0x126c18686b903fa 0xf840b9816d02ce 0x23401383cd07ca 0x85c038801d007e) (w 0x6c02f8bc70006 0x1942001c04d0096 0x762bb8639102a 0x230a013c0bb0b71)) (q (w 0x13e40d886ed1796 0x9e2dc818f004e 0x1a74308848709c9 0x744c585b9004e) (w 0x1d9c0b6838f002e 0x85c4f589e70956 0x12c00d800f00be 0x1a9200ec003009a)))) (q (q (q (w 0x106420b869d07ae 0x9e27d807913ba 0xfe4c782e70505 0x3bc18580270d55) (w 0x1a2c1eb8688804f 0x19e4ee8495069e 0x3bc47585e90892 0x17a441485da80e3)) (q (w 0xd403881330916 0x10b43894071804e 0x15bc122848b198a 0xdcc461834d0ae6) (w 0x13ec033407d806a 0x1c403e85e90916 0x19e01380ef006a 0x1a3431188290c15))) (q (q (w 0x1a22013c02700ce 0x19e4758657092e 0x19c02481af0f19 0xab2033c50d006a) (w 0x226403386930eb6 0x12ac17d82af02c6 0x9c1f0898f007e 0xbf423280ef08ba)) (q (w 0x61c5fb402790c2 0x12ac20981631286 0x218417e83e1007e 0x1aac567866280cf) (w 0x17dc01a806700e3 0x1c4141898e80cf 0x1d6c43082fd00ce 0xc00e86930b1a))))))) (q (q (q (q (q (q (w 0x19e007801b009a 0x2772038c8150069 0x106420e85830512 0x13242c287130b0e) (w 0x1c42b785870916 0x12cc01a886108ca 0xbec258407186e6 0x9c01a8071131e)) (q (w 0x134001801d0a4e 0x19c007801b0096 0x2f42dc407180be 0xa0c1848413161e) (w 0xf844c7803f0956 0x1d9c431403f8c72 0x277400a8b0f02fa 0x122c01f868d09f6))) (q (q (w 0x19c25980710bd2 0x7401a8527004e 0x134001886105fa 0x17c007801b0096) (w 0x228429380148007 0x1ac4482837c801f 0x29c00f84e90006 0x25c33a40158cea)) (q (w 0x7c45082570d26 0x2a7a00ac4ed002a 0x6e01c810501ca 0x91a00ecad900c9) (w 0x1e6c34040278d9e 0x29c4a182410562 0x15c412884f1006a 0x3134013860f0bb6)))) (q (q (q (w 0x41401c86050072 0x9c064403f83ca 0x11c081844c804f 0x12e015800d061e) (w 0x12c00e84030141 0x44c01581bf004e 0xd41e9812b0262 0x16e2013c105007e)) (q (w 0x414013803f8872 0x112c29485b7026a 0xeea013c105004e 0x29342b88605069a) (w 0xe42ed80350d02 0x340db81050056 0x12e082802b0896 0x1360828bb30895))) (q (q (w 0x181425c88c30559 0x19601381130262 0x19e0258105041d 0x4bc25c84b10a5d) (w 0x19c1e981130262 0x9c08280350096 0x23244b6875a8097 0x4ac0978113055a)) (q (w 0x4c401384b90056 0x14f2033c10507a6 0xac4c4821300da 0x1c403380a080e3) (w 0xac01f4027804e 0x192013c027020a 0xf9a01fc0270072 0x9c107406590fa))))) (q (q (q (q (w 0x13401f4067820a 0x95c69c403f804e 0x176c1dd803480e3 0xe430288c30ae2) (w 0x1360138105009a 0x134340807116d5 0x19c01f8a710096 0x9e08280270896)) (q (w 0xf3a01fc3170e89 0x13c401c860f10be 0xf22025c02703c2 0x28c00b887d13be) (w 0x1474545822702da 0x176c0a584f116d6 0x9c0f0870b04ce 0xc5c301404d8072))) (q (q (w 0x1c6c12b801700cf 0x17f4026839f1562 0x176c0f0870b0296 0x1f601382670072) (w 0x247c43f82a10951 0xf7453c8083184a 0x176c03e8b8f042e 0x78438582670072)) (q (w 0x6140f2407d804e 0x85c0418ab1073e 0x99c2ed814b0bfa 0xe401381e10e16) (w 0x2bc032801680ff 0x176c0a581fd0146 0x9c0f0870b04ce 0xe430380658072)))) (q (q (q (w 0x27e025801a812f 0x19e00b803900cd 0x52c2fe8a5f11e9 0x1c2c13380390bb6) (w 0x27c050c02703c2 0x5a443e80670a16 0x181c03f8097042a 0xe42ed814b00fa)) (q (w 0x9c0f0870b04ce 0x142c248844280cf 0x2dac0b884f109da 0x5a40d3806d008a) (w 0x99c01c85db0296 0x1f601381e10e16 0x12c30388d115f1 0x114036807d0fe6))) (q (q (w 0x8540b4887d034e 0x17f427884ed042e 0x6c0f0870b0296 0x9c13380390bb6) (w 0x13443f84a88097 0x5b427382a10792 0x281422c80b510ea 0x176c0a58a8b184a)) (q (w 0x78438582670072 0x1fc032404d804e 0xe4025804d0c0e 0x1c2c454804d80ce) (w 0x17f413385db03c2 0x792033c0270072 0x134033807d8946 0x13601381e10e16)))))) (q (q (q (q (q (w 0x1fcc04a807d03ed 0x17f452f81bb0142 0x99c01c85db0296 0x13401381e10e16) (w 0x19c025806480cf 0x7f2032c04d0622 0x52c30380650112 0xe42ed81e10e16)) (q (w 0x19c025802704ce 0xf2a032c04d0622 0x1946128459054a 0x13418880670096) (w 0xe42ed870b0296 0xe601381e104ce 0xe40068153071d 0x18459385488097))) (q (q (w 0x101412884f300b6 0x1354567404d804e 0x44408980051a0a 0x60440f801b009a) (w 0x172418b809b0ba2 0x10142e785c70566 0xe4071830f04a2 0x12c36a81cd004e)) (q (w 0x13601384050b72 0x7d45258a890ba1 0xe427984f1009a 0x10142e785c70566) (w 0x514128804b004e 0x1340a88d0a809b 0x34645f4404d804e 0x7f42eb80a3015e)))) (q (q (q (w 0xe4278804d00c6 0x10142e785c70566 0x136128804b004e 0xe3428b80e3023d) (w 0x12c01c8027080a 0x13601c8523009a 0x150404d83170c69 0x18fc05b81cd03aa)) (q (w 0x34740fd800b0c62 0x1343de804b03e2 0x52c026400b8072 0x240c3bf852a80b7) (w 0x12c0718ac91556 0x2c05a80a30f7a 0x12e02d803900c6 0x2aac5cc89ff0c69))) (q (q (w 0x2d405187bd150a 0xe3c031800b015e 0xf8c02d81f90072 0x2e02680390096) (w 0x25dc3b882df0a11 0x94427880a3016a 0x8a025c03901c6 0x229a011c03901c6)) (q (w 0xfc1fa800b0d9e 0xc3c3f782b3019a 0x94401c80e30762 0x15f41a68676807f) (w 0x19da026c00b0d9e 0x29842ac405b855a 0x19dc128830317de 0x1340ab806d00b6))))) (q (q (q (q (w 0x1fbc011803f171a 0x2c36781e1061e 0x9c01c80db01c6 0x75426b40238762) (w 0xe4013804b0046 0xfe0b183148047 0x1352025c0390016 0x24b4013800b0d9e)) (q (w 0x264c2e4804b009b 0x38c20282510046 0x173a011c0270072 0x8c0138405001a) (w 0x45459a86888097 0x101c2c1867b0b46 0x1b3c0f080b500da 0x9c01c80db0016))) (q (q (w 0x38c006852a80b7 0x1e32031c03901c2 0x2d4036805b080e 0x1b3c01c804b00c6) (w 0x173a025c0230016 0x25dc18a84d702ba 0x12c0ea85090a42 0x38407184050046)) (q (w 0x6a2011c0270072 0x19ac1ce82510932 0x1ba420383150cda 0x2aac332806d02ae) (w 0x38401185c70e46 0x9c01c840501c6 0x12e4f487228047 0x144401c81f100aa)))) (q (q (q (w 0x16e01384050b8e 0x2cc0f980df0475 0x18c4011803900b6 0x2c20285c70a22) (w 0x1444025405b804e 0x171c02d806b1556 0x12e0138039080a 0x1ac4fb80230475)) (q (w 0x144401c863100b6 0x18e01384050b8e 0x16c03181a10095 0x12e01384050b8e) (w 0x5ec288850b0531 0x245c39b405b8072 0x9442a0852b073a 0x14440068a7f02ee))) (q (q (w 0x16c01c817d02f6 0x28c4ef84ca80b7 0x12c278800d0632 0x80416a40638072) (w 0x19602583510016 0x12c01c83f10631 0xacc4668027080a 0x13c41a880630b9e)) (q (w 0x1b3c5f4804b04a2 0x16c01384050016 0x18c10b85d680c7 0x16c0058027080a) (w 0x94402685c880b7 0x11c401384050096 0x173c02d80230072 0x11c40068027080a))))))))) (q (q (q (q (q (q (q (q (w 0x12e01c802300b6 0x14ac03282170c99 0x6c4fb8869001a 0x8ec0e98ae103e2) (w 0x16c238800b0d9e 0x12c28880230072 0xcfa005c00b02c6 0xacc13384f10ea6)) (q (w 0x9440058027006a 0x6e013800b16be 0x1d4c01e81bb17ad 0x13c128801b0ef6) (w 0x9c133800b0eea 0xb7c5af401b8006 0xd412884f1001a 0x9c133800b0bce))) (q (q (w 0x99c3a9401b8036 0x152011c0270016 0xc0c5bc8a610e4a 0x13c56782ad0be2) (w 0x1dec011801b0146 0xe43ba813f0212 0x2c013826704a2 0x344968b5e8037)) (q (w 0x179c01a82510006 0x6c01382670016 0x15bc36784fc8047 0xd0c084877b069a) (w 0x4fc01a801b0046 0x9c133800b0eea 0x113a00dc5af0017 0x8840e784a708ca)))) (q (q (q (w 0x1a6c2c087ef0c0e 0x3418785830d2a 0xd0c0d780350906 0x6c241834d0696) (w 0x6e0058035003e 0x120c00d81af0bd9 0x2c01a800d003e 0x8e00584968037)) (q (w 0xc07f802109ed 0xd41a5802308a6 0x53c57c40218036 0x374013c257032e) (w 0xd41a5869b0e06 0x8600580210036 0x107c01cc00b00f1 0x6c0018020807b))) (q (q (w 0x122c07584fe8037 0xb641a340218016 0xe6c0a08be30a66 0x1ea000c00107d2) (w 0x28245f182e30372 0x28f2025c069025a 0x1e2026c6c70292 0xb5c3bc8055926a)) (q (w 0x160434482b3009a 0x402582571422 0xd42f4848b0d0e 0x60058b9f0d22) (w 0x31e40d583b71479 0x95c1fb8689034a 0x12e20080690d22 0x1e4026c3691421))))) (q (q (q (q (w 0x40258047126a 0xd42f480210916 0x24d403a40018016 0xd42f48021008e) (w 0x1e2025c04d0016 0x5f402a404d9422 0x214c51e40558016 0xff202dcbed0d8e)) (q (w 0xacc508805b00aa 0x2c07340558d12 0x102437f8a3c80b7 0x154200805b00a6) (w 0x95c50885810d12 0x42ad804b0736 0x187400186910042 0xd400d85e90916))) (q (q (w 0x3400f804c8003 0x6c2f4848b0002 0x7b2000c00b006a 0x1874101848b1566) (w 0xd42f4857f014e 0x34001401b8016 0x2e7c4ee801b0043 0xa00dc001000a)) (q (w 0xd342b7848b01da 0x142148b9f0036 0x2c01a800113ba 0x198411080488003) (w 0x6e01a86570696 0x2172025c3eb0cb5 0x226c02585810fde 0x178c24586570cc6)))) (q (q (q (w 0x341878035062e 0x6c0438ba88097 0x141a5866113ca 0xd0c00080490cae) (w 0x6bc33d4001806a 0x1954569800d003e 0xd2c341805f0016 0x601a80010cee)) (q (w 0xadc00dc003173d 0xdcc08280a90bb2 0x14e3c6866a809b 0x1563f7881906cd) (w 0xc3c214841f0076 0x32b4000405f8016 0x234c4f682f100a6 0x160433583bf02ee))) (q (q (w 0x10a401d801f0bda 0x285c1b9805f0c0e 0xc3c20f86b904d6 0x27202fc00b0cf6) (w 0x2c0f540638016 0x19e0de862280cb 0x144a03ac1590a15 0x1ae4004869f029e)) (q (w 0x24537803a8013 0x2c5e740098016 0x1ee005832080f3 0x25ba03ec00b17c1) (w 0x2c01d407f8016 0x21e00588048077 0x10ba044c00b1189 0x2c28140958016)))))) (q (q (q (q (q (w 0x26e0058bae812f 0x4f204ec00b0939 0x2c076409f8016 0x24600580908143) (w 0x47202ec00b00b9 0x2c04240a38016 0x21606d84708017 0x192057c69f0071)) (q (w 0x3841b64065839a 0x2a608280a88167 0x8c205ac47d1195 0x11ec12040bb88fa) (w 0x33623e8038817b 0xe2038c00d00e1 0xfc30840d180a2 0x16d43a38038807f))) (q (q (w 0x3560ea827b0d4a 0xb40bd87f30ea1 0xeac0ea865101aa 0xfa016c61106ee) (w 0xddc0168a4b12ee 0x232016c61103aa 0xb201fc38f02a6 0xb6111803f042e)) (q (w 0x160a01fc01f01a1 0x2992046c55d0242 0x5c461589cb07ee 0x16142c181bf0516) (w 0x10a421084250076 0xa2c0b8844481a3 0x161c068803881ab 0x162c23f811300f2)))) (q (q (q (w 0x35e49e81df009e 0x23206ac1bf01a9 0x2e42aa8425029e 0x19a45e840dd8242) (w 0xccc34b40df8246 0x37406f8163029e 0x19a06fc41b084a 0x1c414540678382)) (q (w 0x37c2ca85a30b4a 0x1084212841b00ce 0x37409181170226 0x185c0de876c80e3) (w 0x48c08980dd00e2 0x6f43b1806680e3 0x1552033c069034e 0x48c03880670242))) (q (q (w 0x6fc04080d481bb 0x109420d808d0ac2 0x1c40338a7b01ba 0x48c09080b90226) (w 0x198c23182f680cf 0x58c4e584910802 0x96c10e883702e2 0x7241d78333047a)) (q (w 0x107421484eb0cba 0x109c21486590076 0x10a405c87bb0076 0x48c3d480670076) (w 0xec214855500ce 0x14c2033c12100ce 0x29ba038c7af0836 0x2065a2803b0272))))) (q (q (q (q (w 0x30e42bc80d10b0d 0x20603381130102 0x4942b0841b0aa9 0x1572046c0810eca) (w 0x1084212855f0286 0x10a42aa40b996ee 0x23404080b90076 0x2f140a187a88173)) (q (w 0x23405c812517a2 0x53400940818102 0x20bc0d3891302fe 0x2a540c4408d8376) (w 0x4c290802e8173 0x34625f8038805f 0x28206ac3070c29 0x14ac240803b084e))) (q (q (w 0x109c06840dd805e 0xa643a584890076 0x148400982970172 0x346017852b01ba) (w 0x1c7c298826901a9 0x1ce206ac2970a42 0x92c0d580d500b6 0x34439b86d7044a)) (q (w 0x51c244842702ee 0xa5c05c82990e96 0x14ac06e85210026 0x12fa02dc03b005e) (w 0x14d205bcab7016e 0x109401c852b090e 0x2dc017852b0f5e 0x28d2017c01300b6)))) (q (q (q (w 0x16e44d8a17084a 0x167a05bca570075 0x1bd401c40b983d2 0x3560338c6681a3) (w 0x228206ecab90071 0xada06fc6f50056 0x6fc01580c306fe 0x38615880b48187)) (q (w 0x7c01c800d00a1 0x284200dc01b003f 0x50c45340e3801a 0x108427c803b00a6) (w 0x12420d8429084a 0x102c050401b8036 0x48c23786568093 0x10c00683f5058e))) (q (q (w 0x25c30c40538036 0x187c2f340e58ce6 0x18942ce40e78bc6 0x12400688c081d7) (w 0x102417d807c81db 0x210450b40ef8926 0x2bf45e8826b01e3 0x34187841f0d72)) (q (w 0x3ce07681050092 0x107c07dc0470075 0x3cc006830f14ae 0x3ce02480e30092) (w 0x40608280a917a1 0x8e402fc42500bd 0x1ae4073826b040e 0x3b4006830f083e))))))) (q (q (q (q (q (q (w 0xd4024840b0036 0x3cc00d80f901e6 0x19d410880ea8093 0x19cc00d86f9009a) (w 0x1b52073c01703aa 0x3940478a4b1556 0x5c33281d501ce 0x10d2072c1050092)) (q (w 0x7d457c40e7800e 0xe6c0308111075a 0xafc48b856511ca 0x25fc351803b1a46) (w 0xc9c47180070b56 0x14da003c64d0402 0xf6c00340618412 0x80435182d300c2))) (q (q (w 0x80419388e301ce 0x1d8403786fd0f2e 0x10d2003c47d0c9a 0x86c07387f312ba) (w 0x182075c64d0dfa 0x14ea030c01b16d6 0xafc62385650802 0x8f404440ed8c9a)) (q (w 0x348c5ef86a901da 0x16ac35180610076 0x3ac35182d307b6 0x1bc37e879708fa) (w 0x41409980070ec2 0x2c8400d804901ca 0x39400d847d0f2e 0x123403d86a2800f)))) (q (q (q (w 0x23ac15686b105f6 0x18634188830cc2 0x2b3c42b8a5f0c45 0x74430a86170076) (w 0x414100820b064e 0x1d455b406f80c2 0x1fcc5ef895d0076 0x95c073826b104e)) (q (w 0x1ab403e407b811e 0x22bc413807d8812 0x17f403dc07b1476 0x37404b808f0982) (w 0x1c030810500de 0x23a037c01b0092 0x186c105809700f6 0x184082806f0c6a))) (q (q (w 0x2c00d8049000e 0x18942d54007800e 0x134005c02d0422 0x6c23e87970dfa) (w 0x25dc36a406183aa 0x23ac005406f9496 0x2e0ea801b0d06 0x1424037c1d500dd)) (q (w 0xeac04b80a880f7 0x14240ea807b04f6 0x39400380610016 0xf1c01d40078092) (w 0x220c005c42904ae 0x18646086611952 0x1c2044c20b01dd 0x29bc073803b12b6))))) (q (q (q (q (w 0x22400486b90032 0x21043314009813e 0x3c457e40718bfe 0x2f340268cae8113) (w 0x10a401d808909ce 0x23e00b800900e2 0x1eb404bc4e70075 0x2f32054ccb319ba)) (q (w 0xb4037841f009a 0x23c28480a90012 0x6c00380610202 0x131405d40078092) (w 0x11f401c820b00fe 0x1ec28f80a48013 0xe2016c0070092 0x147c016804d8e32))) (q (q (w 0x139c634402d800e 0xb40248a111812 0x1a45f94007800e 0x41453d81d10076) (w 0x18628f8038805b 0x35460480971421 0x1bc1d9806080df 0x1c082802d0246)) (q (w 0x5a403b40618092 0x604020839102de 0x84418c810f0fe6 0x18e403081d5010a) (w 0x29ec350802d0246 0x12408280070226 0xb62298038800f 0x209a020c00700b9)))) (q (q (q (w 0x1b2428780a3159e 0x6c01680cd1046 0x17600380350e02 0x14e42d588e70b99) (w 0x23ac15b82ad0d62 0x18600d86830c4e 0x1be12b89550135 0x95c0434077814e)) (q (w 0x2f41588a3b00ff 0x208c10380a71286 0x184020850f010b 0x1c01a804900ba) (w 0x1c01a870101a2 0x230412b826a8083 0x23ac3588ca91106 0x104024801b0d06))) (q (q (w 0x186070809a80bb 0x178c13580230455 0x182043c0350c42 0x21c05186b90032) (w 0x8aa043c4eb006a 0x4a42f1826b084a 0x25401a8087014e 0x182043c4eb0036)) (q (w 0x1c404483ed014e 0x6c47580870bee 0x1bc33d4061806a 0x19542f38425014e) (w 0xd4380804900c2 0x17400388090082 0x230202ec041013e 0x2e33088830016)))))) (q (q (q (q (q (w 0x109401d81430bd9 0x18631085e30852 0x1be003801b040e 0x2cbc5d481711645) (w 0x290c50b4071837e 0x1ae45e8803b00e2 0x250c158807f14ae 0x19ea044c035014e)) (q (w 0x10a4212803b0732 0x1bc03080890caa 0x1c024801b0016 0x32ba005c05d0082) (w 0xec15b80c306e6 0x2f3434f8849178a 0x6c020805d0016 0xec5ef86a88017))) (q (q (w 0x1a6a020c04704d6 0x1ac40208257096e 0x1a0c2fa866111d6 0x9ac08d4041806a) (w 0x1f42f8405d808e 0x17412b85ed115e 0x2601a80090bee 0x2445b83611111)) (q (w 0x2600d8035019a 0x2f4158807f0cf5 0x19542f380a71286 0x12400d80410012) (w 0x1c404800b006a 0x10a412b80fa8013 0x17b2020c6611182 0x10a4212803b0322)))) (q (q (q (w 0x1fc05b405d8bc6 0x250c1ca82b1013a 0x1044048701010e 0x2c004805d014e) (w 0x2600380350092 0x10638080ff0071 0x287c13d80a700c9 0xd43808041019a)) (q (w 0x27c00480071012 0xac35840098012 0x1a0c020c62711d6 0x18632485dc80bb) (w 0x1fc163802b17ed 0x29c10389430562 0x19601a88eb00c2 0x29c03b80bd0cf5))) (q (q (w 0x12403286550bce 0xd4005800900ba 0x34a02ec01b000e 0x4ac0f440658056) (w 0xadc03285250f8e 0x6c003800b0012 0x23ac030405d80ba 0x2400580070036)) (q (w 0xec0df801c80c3 0x1fc52b86b917a2 0x29c10389430562 0x12400d804100c2) (w 0x240058007006a 0xac657401d80ba 0x7415b8373178a 0x174004800b0036))))) (q (q (q (q (w 0x12403b8bd88013 0x1c2f38683006a 0x2602e8009179a 0x1fc34482b30cad) (w 0x81c38c80b50562 0x38403f400b814e 0x29c00580391422 0x30242f48207006a)) (q (w 0xd42f4800b0072 0x1c0402480090d22 0x250a004c007006a 0xb2005c02b058e) (w 0x1c042d5862703d2 0x19c00380350226 0x760048123022e 0x1c01a804f00ee))) (q (q (w 0x2a016c0090092 0x2e4021400b8246 0x13c08980150966 0x560048117000e) (w 0x21400a802d0015 0x1c04024801d0072 0x19c0038035009e 0x37c05f400b8012)) (q (w 0x19c091800b0072 0x1c01a80090e02 0xcd417684a08017 0x2cc21b80fd0542) (w 0x1cbc10880db0a36 0x12cc34980290d32 0x19dc08989350982 0x244232832e802b)))) (q (q (q (w 0xec03f81970a26 0x5401c80d51422 0xd405387010092 0x13c0058691040e) (w 0x132004c0070012 0x1c0400580091812 0x160a003c007006a 0x15ec00d892d001a)) (q (w 0x160a004c57d0af2 0x161c13582570046 0x6c03d831b159e 0x15cc012857f0af6) (w 0x159c00380090af2 0x15cc012857f0036 0x161a005c0070afa 0x162c00d8acf0146))) (q (q (w 0x15e42b980250afe 0x159c00580070ade 0x15cc2bf80250afa 0x160a005c0070036) (w 0xe6c12b803b0bd6 0x1e42c3826b00e2 0x162c23e831b0012 0xac082856f0af6)) (q (w 0x15e4003857f0016 0x35c4754015800e 0x41400d857d0afe 0x1c00a858d0016) (w 0xe2005c0070af2 0x162c23e8421191e 0x1c00585850af6 0xada003c0070af2)))))))) (q (q (q (q (q (w 0x1ae4071826b00b6 0xc3c00d801f083e 0xc003400b801a 0x1a005c00b002b) (w 0x14c139401b8042 0x2e00380030016 0x6c28680a10005 0x76003800b020a)) (q (w 0x2c00380c90d71 0x54004801b003a 0x1c0588c3a800f 0x284401c4009806a) (w 0x1c31689aa8017 0x1c22f8004802b 0x7602f80628037 0x7433083230471))) (q (q (w 0x6c000826b00a2 0x44f8800d061e 0x8600d8017001a 0x1c00282190105) (w 0x9ac00e8ac48047 0x8c00089f1061e 0x760108017001a 0x1c002845f00a9)) (q (w 0x76006830f003a 0x74010c6b9007d 0x14401e401d801a 0x7600e84b5001a) (w 0x12c23182490029 0x17c32a826b0382 0x1400f80810d72 0x74006830f000e)))) (q (q (q (w 0x107c00f40158036 0x26a200ac00d002a 0x6c00e82730002 0x5600680150d12) (w 0x1400a81bf1499 0x340104015800e 0x2ac017400d802a 0x30ec1d08a5f15c2)) (q (w 0x332c1e34015800e 0x1c00281430376 0x7e37a80ae803b 0x219402282611609) (w 0x564113807512be 0x86006800709ce 0x1c0400f800d004d 0x1c002801d0042))) (q (q (w 0x3d425d4017802e 0x42c082e50066 0x97400a81bb08ba 0xf40038005001a) (w 0xad200ec0170dfa 0x102412e829b0376 0x7e36486f504d6 0x1400f801d0015)) (q (w 0x2e00b86fd000e 0x3140b2899110f5 0x43c00980990182 0x1174065806d00d6) (w 0x3400a81bb0946 0x760038127000a 0x26407b80e900ad 0x1ac08680690026))))) (q (q (w 0x49c046825f00da 0xcc4428401f800e 0x11dc0ed80930116 0xeac00a815f06fa) (w 0x49c00e8395003e 0x1c002800d0016 0x115c01c400b802e 0x2c00b86fd0d72)) (q (w 0x6e4019400b8002 0x2e00d800a802b 0x560068015000d 0x2c00bc12f1689) (w 0x340018007000a 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,12886392921),(1,2039922),(2,1425561),(3,152),(4,11745181782),(5,186),(6,115),(7,76171182126824896727007328),(10,873798395013243018),(11,12953444505),(12,131956629979247),(23,94018043199622),(27,71031550081329410503426162),(28,8188248174),(35,129207784399023),(38,128650780196960),(44,15503646873),(57,132506654728334),(99,60755865068537200627622038),(103,127005338452103),(108,864776900026572888),(122,105563586428961),(236,102816350888050),(299,129208120270962),(310,7158178972145177116786),(317,15704932475),(336,134705409581170),(349,15436677319),(425,58034195383254618657792033),(446,1135043460707270770),(458,138555109695602),(469,15705358563),(470,124256760512626),(481,4464621008333423509521),(488,132506654998704),(509,7305698874393506152583),(616,76471716269595242729095282),(625,1058448729051619442),(635,129205167054990),(642,581890458266250536891381235826),(644,124257364795506),(653,139100771664029),(655,16643973216),(716,1139544862251368636),(801,107208558444576),(820,15503581329),(896,136351656632407),(973,132506654916783),(981,15503745190),(986,12550791307),(1104,16913350779),(1288,15435948128),(1362,127008761045158),(1410,101716570980494),(1580,702641815480746077),(1601,788217906056077447),(1633,14027382918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076594 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1e6c1e8806d1985 0x1c00280730376 0x7602c80068037 0xa84067822d0b31) (w 0xe4450827b04da 0x6412b801d0e02 0x53c00487ab154a 0x14006801b0f6a)) (q (w 0x34001800b000e 0x142427183aa8013 0xdc27b4019801a 0x7e006829b0756) (w 0x4c1a98c590c85 0x2400c80010f6a 0x8600380050016 0x4008801501b1))) (q (q (w 0x2c00487b50032 0xaea000c007000a 0xc458283fb018e 0x84056806d029a) (w 0x1ed400f8001075a 0x2c0038005001a 0x13441be40018012 0x1a008c01103b2)) (q (w 0x146c1ca40159906 0x440068013005e 0x1ed4001801f002a 0x24000812701b6) (w 0x2c0038005001a 0x17a41e1868c8003 0x6c34880f50ab6 0x340018669003a)))) (q (q (w 0x430e8007000a 0x147c00d800e8013 0x13442828003003a 0x49c06d80150f6a) (w 0x1c002800d0012 0xe00086390016 0x284400f80470099 0x43338689090e)) (w 0x1400580030f6a 0x1c0028017000e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h79 h84 h90 h95 h109 h111 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u140 := (R Z3436 u212 212)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1394,Z2753,(R Z4054 u107 107)⟩,⟨(R u1 Z420 1),Z1646,(R u63 Z3029 63),(R Z4130 u109 109)⟩,⟨(R u79 Z752 79),Z2019,(R u63 Z3270 63),(R u79 Z752 79)⟩,⟨Z1069,Z2375,Z3932,Z1069⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1440 84),(R u63 Z2820 63),Z4074⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z3117,Z4159⟩,⟨Z795,(R (R Z2116 u107 107) u109 109),Z3613,Z795⟩,⟨Z1167,Z2513,(R Z3952 u112 112),Z1167⟩⟩,⟨⟨(R u65 Z226 65),Z1502,(R (R Z2907 u119 119) u128 128),Z4093⟩,⟨Z612,(R u98 Z1826 98),(R u63 Z3140 63),Z612⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2196 u47 47) u171 171),Z3866,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1218,Z2636,Z4020,Z1218⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1551 u86 86) u90 90),(R Z2963 u125 125),(R Z4112 u103 103)⟩,⟨(R u79 Z656 79),(R u98 Z1937 98),(R u63 Z3232 63),(R u79 Z656 79)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2282,Z3914,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u84 Z2691 84),Z4037,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1407,Z2781,Z4060⟩,⟨(R u65 Z437 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3036 63),(R Z4135 u112 112)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2053,(R u63 Z3274 63),(R u111 (R u79 Z759 79) 111)⟩,⟨(R Z1075 u81 81),(R (R Z2379 u109 109) u112 112),Z3937,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1471 u157 157),(R u63 Z2826 63),Z4078⟩,⟨(R u79 Z539 79),(R u98 Z1735 98),(R Z3121 u123 123),Z4163⟩,⟨(R u79 Z805 79),(R u98 Z2151 98),Z3639,(R u79 Z805 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2539 u81 81) u114 114),Z3958,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1512,Z2912,Z4098⟩,⟨Z616,(R u98 Z1836 98),(R Z3198 u190 190),Z616⟩,⟨(R Z941 u20 20),Z2228,Z3900,(R Z941 u20 20)⟩,⟨Z1228,(R (R Z2645 u119 119) u123 123),(R Z4024 u109 109),Z1228⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1562 63),Z2992,(R Z4116 u107 107)⟩,⟨Z677,(R u98 Z1944 98),(R u63 Z3237 63),Z677⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2297 u47 47) u173 173),Z3918,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1363 u155 155),Z2700,(R Z4041 u112 112),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1426,(R (R Z2802 u86 86) u114 114),Z4064⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z3081,(R Z4139 u112 112)⟩,⟨(R (R u79 Z771 79) u95 95),Z2064,Z3327,(R (R u79 Z771 79) u95 95)⟩,⟨Z1136,(R (R Z2456 u47 47) u176 176),Z3944,Z1136⟩⟩,⟨⟨(R u84 Z175 84),Z1481,(R Z2880 u184 184),(R Z4082 u107 107)⟩,⟨Z546,Z1746,(R u63 Z3126 63),Z4167⟩,⟨(R u79 Z811 79),(R u98 Z2160 98),Z3771,(R u79 Z811 79)⟩,⟨Z1191,Z2594,Z3983,Z1191⟩⟩,⟨⟨Z282,Z1519,(R Z2938 u185 185),Z4102⟩,⟨Z628,Z1852,Z3220,Z628⟩,⟨(R u84 Z951 84),Z2233,Z3904,(R u84 Z951 84)⟩,⟨Z1260,(R Z2670 u20 20),Z4029,Z1260⟩⟩,⟨⟨Z353,Z1606,(R (R Z3013 u90 90) u114 114),(R Z4121 u107 107)⟩,⟨Z714,Z1961,(R u63 Z3243 63),Z714⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2329,Z3924,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1369,(R Z2724 u181 181),Z4046,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1430,(R u63 Z2811 63),(R Z4068 u107 107)⟩,⟨Z486,(R u98 (R u65 Z1694 65) 98),(R Z3096 u188 188),Z4155⟩,⟨Z791,Z2077,Z3496,Z791⟩,⟨(R Z1155 u151 151),(R (R Z2460 u47 47) u176 176),Z3948,(R Z1155 u151 151)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1497 u95 95) u125 125),Z2897,(R Z4086 u112 112)⟩,⟨Z565,Z1782,(R u63 Z3136 63),Z565⟩,⟨Z820,Z2172,Z3813,Z820⟩,⟨(R u84 Z1214 84),(R Z2620 u179 179),(R Z3999 u112 112),(R u84 Z1214 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1536,Z2958,(R Z4108 u103 103)⟩,⟨(R u79 Z646 79),Z1905,(R (R Z3224 u125 125) u128 128),(R u79 Z646 79)⟩,⟨Z961,(R (R Z2270 u107 107) u112 112),(R Z3908 u109 109),Z961⟩,⟨Z1280,(R u84 Z2680 84),Z4033,Z1280⟩⟩,⟨⟨Z401,(R Z1629 u160 160),(R u63 Z3019 63),(R Z4125 u109 109)⟩,⟨Z719,(R (R Z1984 u47 47) u167 167),(R u63 Z3266 63),Z719⟩,⟨Z1038,Z2341,(R Z3928 u103 103),Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z4050,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1400,Z2755,(R Z4055 u109 109)⟩,⟨(R u1 Z421 1),(R Z1653 u95 95),(R u63 Z3030 63),(R Z4131 u109 109)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2020,(R u63 Z3271 63),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2376 u109 109) u112 112),Z3934,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z127 65),Z1447,(R u63 Z2821 63),Z4075⟩,⟨Z512,(R u98 Z1730 98),(R (R Z3118 u123 123) u128 128),Z4160⟩,⟨Z796,Z2117,Z3632,Z796⟩,⟨(R (R Z1177 u95 95) u119 119),Z2525,Z3955,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1503,(R (R Z2909 u119 119) u128 128),Z4094⟩,⟨Z613,(R u98 Z1827 98),Z3177,Z613⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2223,Z3868,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1225 84),(R (R Z2641 u119 119) u123 123),Z4021,(R u84 Z1225 84)⟩⟩,⟨⟨Z329,(R (R Z1552 u86 86) u90 90),(R (R Z2964 u123 123) u125 125),(R Z4113 u103 103)⟩,⟨(R u79 Z658 79),(R u98 Z1938 98),(R u63 Z3233 63),(R u79 Z658 79)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2283,Z3915,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1341,(R u84 Z2692 84),(R Z4038 u103 103),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1413,Z2782,Z4061⟩,⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3037 63),(R Z4136 u112 112)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2056,Z3317,(R u111 (R u79 Z763 79) 111)⟩,⟨(R u18 Z1094 18),Z2446,Z3938,(R u18 Z1094 18)⟩⟩,⟨⟨Z139,(R Z1473 u157 157),Z2859,(R Z4079 u103 103)⟩,⟨Z541,(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),Z4164⟩,⟨(R u79 Z806 79),(R u98 Z2154 98),Z3649,(R u79 Z806 79)⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),Z3959,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1513,(R Z2933 u185 185),Z4099⟩,⟨Z617,(R u98 Z1837 98),(R Z3199 u190 190),Z617⟩,⟨(R u84 Z948 84),Z2229,Z3901,(R u84 Z948 84)⟩,⟨(R Z1232 u86 86),(R (R Z2646 u119 119) u123 123),(R Z4025 u112 112),(R Z1232 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1566 63),Z2994,(R Z4118 u107 107)⟩,⟨Z703,(R u98 Z1948 98),(R u63 Z3238 63),Z703⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2299 u47 47) u173 173),Z3920,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1364 u155 155),Z2706,Z4042,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1427,(R (R Z2804 u86 86) u114 114),Z4065⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),(R Z3092 u188 188),(R Z4140 u112 112)⟩,⟨Z777,Z2065,Z3328,Z777⟩,⟨(R Z1151 u151 151),(R (R Z2457 u47 47) u176 176),Z3945,(R Z1151 u151 151)⟩⟩,⟨⟨(R u84 Z184 84),Z1490,(R Z2881 u184 184),(R Z4083 u109 109)⟩,⟨(R u79 Z550 79),Z1763,(R u63 Z3127 63),(R u79 Z550 79)⟩,⟨Z814,(R u98 Z2161 98),Z3773,Z814⟩,⟨Z1192,(R Z2615 u179 179),Z3989,Z1192⟩⟩,⟨⟨Z288,Z1520,Z2946,(R (R Z4103 u103 103) u107 107)⟩,⟨Z637,Z1866,Z3221,Z637⟩,⟨(R u84 Z952 84),Z2242,Z3905,(R u84 Z952 84)⟩,⟨Z1273,(R Z2673 u20 20),Z4030,Z1273⟩⟩,⟨⟨Z362,Z1618,(R (R Z3015 u90 90) u114 114),(R Z4122 u107 107)⟩,⟨Z716,(R (R Z1979 u47 47) u167 167),(R u63 Z3245 63),Z716⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2332,Z3925,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1370,(R Z2726 u181 181),Z4047,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u84 Z1437 84),(R u63 Z2814 63),(R Z4069 u109 109)⟩,⟨Z498,(R u98 (R u65 Z1695 65) 98),Z3111,Z4156⟩,⟨Z792,Z2089,Z3498,Z792⟩,⟨Z1156,Z2488,(R Z3949 u103 103),Z1156⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),Z2901,Z4087⟩,⟨(R Z586 u140 140),(R (R Z1793 u103 103) u107 107),(R u63 Z3137 63),(R Z586 u140 140)⟩,⟨(R Z829 u112 112),(R (R Z2191 u47 47) u171 171),Z3817,(R Z829 u112 112)⟩,⟨(R u84 Z1215 84),Z2623,Z4017,(R u84 Z1215 84)⟩⟩,⟨⟨Z300,Z1542,(R (R Z2959 u123 123) u125 125),(R Z4109 u103 103)⟩,⟨(R u79 Z647 79),(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),(R u79 Z647 79)⟩,⟨Z962,(R (R Z2271 u107 107) u112 112),(R Z3909 u112 112),Z962⟩,⟨(R (R Z1282 u81 81) u90 90),Z2681,Z4034,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z403,(R Z1630 u160 160),(R u63 Z3023 63),(R Z4127 u109 109)⟩,⟨Z720,Z2011,(R u63 Z3267 63),Z720⟩,⟨Z1063,Z2343,(R Z3929 u107 107),Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z4051,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1401,Z2776,(R Z4056 u112 112)⟩,⟨(R u1 Z424 1),(R (R Z1654 u95 95) u128 128),(R u63 Z3031 63),(R Z4132 u109 109)⟩,⟨(R u79 Z755 79),Z2021,(R u63 Z3272 63),(R u79 Z755 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2377 u109 109) u112 112),Z3935,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1469 u157 157),(R u63 Z2823 63),Z4076⟩,⟨Z520,(R u98 Z1731 98),(R (R Z3119 u123 123) u128 128),Z4161⟩,⟨Z797,(R u98 Z2145 98),Z3633,Z797⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2537 u81 81) u114 114),Z3956,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1504,(R (R Z2910 u119 119) u128 128),Z4095⟩,⟨Z614,(R u98 Z1828 98),Z3184,Z614⟩,⟨Z917,Z2224,Z3895,Z917⟩,⟨(R u84 Z1226 84),(R (R Z2642 u119 119) u123 123),(R Z4022 u103 103),(R u84 Z1226 84)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1557 63),Z2965,(R (R Z4114 u107 107) u109 109)⟩,⟨(R Z669 u109 109),(R u98 Z1942 98),(R u63 Z3234 63),(R Z669 u109 109)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2284,Z3916,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1347,(R u84 Z2693 84),(R Z4039 u107 107),Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1418 u20 20),Z2787,Z4062⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),Z3071,(R Z4137 u112 112)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2058 u103 103) u112 112),Z3318,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1129,Z2448,Z3939,Z1129⟩⟩,⟨⟨Z146,Z1478,Z2863,(R Z4080 u103 103)⟩,⟨(R u79 Z543 79),(R u98 Z1739 98),(R Z3123 u128 128),Z4165⟩,⟨(R u79 Z808 79),(R u98 Z2157 98),Z3706,(R u79 Z808 79)⟩,⟨Z1184,(R u34 (R u18 Z2557 18) 34),Z3960,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1514,(R Z2934 u185 185),Z4100⟩,⟨Z618,(R u98 Z1839 98),(R Z3200 u190 190),Z618⟩,⟨(R u84 Z949 84),Z2230,Z3902,(R u84 Z949 84)⟩,⟨Z1235,Z2647,Z4026,Z1235⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1568 63),Z2997,(R Z4119 u107 107)⟩,⟨Z704,(R u98 Z1949 98),(R u63 Z3240 63),Z704⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2300 u47 47) u173 173),Z3922,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z1366 u155 155),(R Z2721 u181 181),Z4044,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 Z1428 84),(R (R Z2805 u86 86) u114 114),Z4066⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1689 65) 98),(R Z3093 u188 188),Z4153⟩,⟨Z789,Z2070,Z3488,Z789⟩,⟨(R Z1153 u151 151),(R (R Z2458 u47 47) u176 176),Z3946,(R Z1153 u151 151)⟩⟩,⟨⟨Z185,(R (R Z1495 u95 95) u125 125),(R Z2883 u184 184),(R Z4084 u109 109)⟩,⟨(R u79 Z555 79),Z1764,(R u63 Z3128 63),(R u79 Z555 79)⟩,⟨Z815,(R u98 Z2163 98),Z3794,Z815⟩,⟨Z1202,(R Z2616 u179 179),(R Z3995 u107 107),Z1202⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1529,Z2947,(R (R Z4104 u103 103) u109 109)⟩,⟨Z638,Z1888,Z3222,Z638⟩,⟨(R u84 Z953 84),Z2265,(R Z3906 u103 103),(R u84 Z953 84)⟩,⟨Z1274,Z2678,Z4031,Z1274⟩⟩,⟨⟨Z398,Z1620,(R (R Z3016 u90 90) u114 114),(R Z4123 u107 107)⟩,⟨Z717,(R (R Z1982 u47 47) u167 167),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z717⟩,⟨(R u84 Z1021 84),Z2333,Z3926,(R u84 Z1021 84)⟩,⟨Z1381,Z2732,Z4048,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u84 Z1438 84),(R u63 Z2815 63),(R Z4070 u112 112)⟩,⟨(R (R Z506 u66 66) u90 90),(R u34 Z1714 34),Z3112,Z4157⟩,⟨Z793,(R (R Z2111 u107 107) u109 109),Z3559,Z793⟩,⟨Z1158,Z2499,(R Z3950 u107 107),Z1158⟩⟩,⟨⟨(R u65 Z221 65),Z1500,Z2904,Z4091⟩,⟨(R Z587 u140 140),(R (R Z1794 u103 103) u107 107),(R u63 Z3138 63),(R Z587 u140 140)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2193 u47 47) u171 171),Z3823,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1216,Z2624,Z4018,Z1216⟩⟩,⟨⟨Z310,(R (R Z1547 u86 86) u90 90),(R (R Z2960 u123 123) u125 125),(R Z4110 u103 103)⟩,⟨Z650,(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128),Z650⟩,⟨Z963,(R (R Z2272 u107 107) u112 112),Z3912,Z963⟩,⟨(R (R Z1283 u81 81) u90 90),(R u84 Z2682 84),Z4035,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z404,(R Z1631 u160 160),(R u63 Z3024 63),(R Z4128 u109 109)⟩,⟨Z721,Z2013,(R u63 Z3268 63),Z721⟩,⟨Z1064,Z2345,(R Z3930 u109 109),Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4052,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1404,Z2779,Z4059⟩,⟨(R u65 Z434 65),(R (R Z1655 u95 95) u128 128),(R u63 Z3035 63),(R Z4133 u112 112)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2031,(R u63 Z3273 63),(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2378 u109 109) u112 112),Z3936,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1470 u157 157),(R u63 Z2824 63),Z4077⟩,⟨Z522,(R u98 Z1732 98),(R (R Z3120 u123 123) u128 128),Z4162⟩,⟨(R u79 Z804 79),(R u98 Z2148 98),Z3635,(R u79 Z804 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2538 u81 81) u114 114),Z3957,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1510,(R Z2911 u128 128),Z4096⟩,⟨Z615,(R u98 Z1829 98),Z3185,Z615⟩,⟨Z935,Z2226,Z3896,Z935⟩,⟨(R u84 Z1227 84),(R Z2643 u119 119),(R Z4023 u107 107),(R u84 Z1227 84)⟩⟩,⟨⟨Z332,(R u63 Z1560 63),Z2966,(R (R Z4115 u107 107) u112 112)⟩,⟨Z671,(R u98 Z1943 98),(R u63 Z3236 63),Z671⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2294,Z3917,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1356,(R Z2694 u114 114),(R Z4040 u109 109),Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1425 84),Z2793,Z4063⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z3075,(R Z4138 u112 112)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z2059 u103 103) u112 112),Z3325,(R u111 (R u79 Z768 79) 111)⟩,⟨Z1133,Z2453,Z3943,Z1133⟩⟩,⟨⟨Z172,Z1479,Z2869,(R Z4081 u107 107)⟩,⟨(R u79 Z544 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3125 63),Z4166⟩,⟨(R u79 Z809 79),(R u98 Z2158 98),Z3756,(R u79 Z809 79)⟩,⟨Z1190,(R u34 (R u18 Z2560 18) 34),Z3981,Z1190⟩⟩,⟨⟨Z275,Z1516,(R Z2935 u185 185),Z4101⟩,⟨Z627,(R u98 Z1840 98),(R Z3201 u190 190),Z627⟩,⟨(R u84 Z950 84),Z2231,Z3903,(R u84 Z950 84)⟩,⟨Z1248,Z2652,Z4028,Z1248⟩⟩,⟨⟨(R Z349 u103 103),(R u63 Z1571 63),Z3003,(R Z4120 u107 107)⟩,⟨Z713,(R u98 Z1950 98),(R u63 Z3241 63),Z713⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2302 u47 47) u173 173),Z3923,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1367 u155 155),(R Z2722 u181 181),Z4045,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 Z1429 84),(R u63 Z2808 63),(R Z4067 u103 103)⟩,⟨Z455,(R u98 (R u65 Z1692 65) 98),(R Z3094 u188 188),Z4154⟩,⟨Z790,Z2076,Z3489,Z790⟩,⟨(R Z1154 u151 151),(R (R Z2459 u47 47) u176 176),Z3947,(R Z1154 u151 151)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1496 u95 95) u125 125),(R Z2884 u184 184),(R Z4085 u112 112)⟩,⟨(R Z562 u107 107),Z1770,(R u63 Z3135 63),(R Z562 u107 107)⟩,⟨Z817,Z2166,Z3799,Z817⟩,⟨(R u84 Z1213 84),(R Z2619 u179 179),(R Z3997 u109 109),(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1530,Z2948,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u79 Z645 79),(R (R Z1900 u103 103) u109 109),Z3223,(R u79 Z645 79)⟩,⟨Z960,Z2269,(R Z3907 u107 107),Z960⟩,⟨Z1277,Z2679,Z4032,Z1277⟩⟩,⟨⟨Z400,(R Z1628 u160 160),(R (R Z3017 u90 90) u114 114),(R (R Z4124 u109 109) u112 112)⟩,⟨Z718,(R (R Z1983 u47 47) u167 167),(R u63 Z3265 63),Z718⟩,⟨Z1023,Z2339,Z3927,Z1023⟩,⟨(R Z1388 u95 95),Z2733,Z4049,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1439,(R u63 Z2817 63),Z4073⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1715 34),Z3113,Z4158⟩,⟨Z794,(R (R Z2112 u107 107) u109 109),Z3582,Z794⟩,⟨Z1161,Z2512,(R Z3951 u109 109),Z1161⟩⟩,⟨⟨(R u65 Z225 65),Z1501,(R (R Z2906 u119 119) u128 128),Z4092⟩,⟨Z595,Z1799,(R u63 Z3139 63),Z595⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2195 u47 47) u171 171),Z3854,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1217,Z2630,Z4019,Z1217⟩⟩,⟨⟨Z319,(R (R Z1548 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),(R Z4111 u103 103)⟩,⟨Z652,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z652⟩,⟨(R Z969 u81 81),(R (R Z2274 u107 107) u112 112),Z3913,(R Z969 u81 81)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2690,Z4036,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z405,Z1644,(R u63 Z3025 63),(R Z4129 u109 109)⟩,⟨Z722,Z2016,(R u63 Z3269 63),Z722⟩,⟨Z1065,Z2374,(R Z3931 u112 112),Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R Z4053 u103 103),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
