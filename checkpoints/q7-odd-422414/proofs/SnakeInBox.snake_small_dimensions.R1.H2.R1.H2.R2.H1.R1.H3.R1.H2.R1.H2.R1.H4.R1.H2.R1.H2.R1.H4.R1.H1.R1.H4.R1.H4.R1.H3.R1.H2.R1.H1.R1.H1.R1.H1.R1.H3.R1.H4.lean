import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2575318 : Store4 := (node (node (node (node (node (lf 1138823) (lf 12416622771) (lf 1941733) (lf 14362894422)) (node (lf 12013723795) (lf 35738222026797) (lf 7986896983) (lf 16912449642)) (node (lf 121508719763613) (lf 56630687948871) (lf 3260709) (lf 121508719763613)) (node (lf 15637749927) (lf 119311441748167) (lf 136349911810076) (lf 15637749927))) (node (node (lf 11208417415) (lf 101167352135846) (lf 549498535348551754) (lf 1876046)) (node (lf 10268893319) (lf 106115557138589) (lf 4722911483302723125304) (lf 10268893319)) (node (lf 1318945) (lf 13624688778) (lf 102264245534736) (lf 1318945)) (node (lf 15906218155) (lf 119311441764505) (lf 16241680498) (lf 15906218155))) (node (node (lf 11476885643) (lf 106115288719529) (lf 1990771) (lf 786522)) (node (lf 101715631349911) (lf 4722659250934311747616) (lf 8255266875) (lf 101715631349911)) (node (lf 12953329809) (lf 62127843434513) (lf 10939990040) (lf 12953329809)) (node (lf 1368207) (lf 53332555816989) (lf 12214730806) (lf 1368207))) (node (node (lf 1171595) (lf 9150418326558640242840) (lf 139104933028083) (lf 1876070)) (node (lf 102814874558611) (lf 1630403) (lf 1007735) (lf 102814874558611)) (node (lf 1482921) (lf 7852499029) (lf 136349643374616) (lf 1482921)) (node (lf 102816619602099) (lf 6376054863) (lf 138550948364346) (lf 102816619602099)))) (node (node (node (lf 1204363) (lf 12685090997) (lf 531481937547378726) (lf 835651)) (node (lf 14161436819) (lf 68723570860077) (lf 7986667575) (lf 136355683172466)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 3260741) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 118761685827734) (lf 12885426211) (lf 12416524425))) (node (node (lf 84122371432583) (lf 1515577) (lf 68727060930667) (lf 16241279054)) (node (lf 118207768879239) (lf 139101174472861) (lf 136905574121656) (lf 118207768879239)) (node (lf 35736342732817) (lf 14832771277) (lf 117657408552976) (lf 35736342732817)) (node (lf 15906349229) (lf 136903761928345) (lf 102266795671606) (lf 15906349229))) (node (node (lf 95118293082253) (lf 136901614297257) (lf 4501537041969656250418) (lf 917594)) (node (lf 119309428072601) (lf 106115557171377) (lf 4722929499901061333052) (lf 119309428072601)) (node (lf 864779649611399312) (lf 14027423944) (lf 10201096216) (lf 864779649611399312)) (node (lf 62126769446953) (lf 68725987057693) (lf 105565599039546) (lf 62126769446953))) (node (node (lf 97316511015049) (lf 4501284810151336230938) (lf 139104664576181) (lf 16643981413)) (node (lf 837755303000948874) (lf 11953940565911115726914) (lf 576527830432333886) (lf 837755303000948874)) (node (lf 1876149) (lf 14295916693) (lf 102265050841116) (lf 1876149)) (node (lf 133603213615283) (lf 4722803383716721393696) (lf 117660629778496) (lf 133603213615283)))) (node (node (node (lf 1597587) (lf 16443220149) (lf 66528037642343) (lf 16241942642)) (node (lf 954862087250813074) (lf 106115557187765) (lf 66528440295513) (lf 954862087250813074)) (node (lf 10805764239) (lf 13490512009) (lf 3318163) (lf 10805764239)) (node (lf 12550774955) (lf 53332287348761) (lf 14362632278) (lf 12550774955))) (node (node (lf 900812294115631238) (lf 35737953542169) (lf 138554371768524) (lf 14362083414)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 8389615731) (lf 118209782145171)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 9664512016) (lf 53328528744465)) (node (lf 11879669903) (lf 4501428942933745877066) (lf 12214452278) (lf 11879669903))) (node (node (lf 918820095555379338) (lf 136901614280857) (lf 134156727763122) (lf 1876064)) (node (lf 7969822190145161576596) (lf 869298094524989600) (lf 139104664395965) (lf 7969822190145161576596)) (node (lf 1400995) (lf 63228026216531) (lf 10201284632) (lf 1400995)) (node (lf 12953460905) (lf 121510263619740) (lf 12482986042) (lf 12953460905))) (node (node (lf 7674638247921714299016) (lf 102816351084699) (lf 9150688575524852891828) (lf 868454)) (node (lf 121506840682651) (lf 1679561) (lf 8658067521) (lf 121506840682651)) (node (lf 11342766215) (lf 16443482325) (lf 117658213859356) (lf 11342766215)) (node (lf 133603213598867) (lf 1859683) (lf 15369502784) (lf 133603213598867)))) (node (node (node (lf 13355786375) (lf 101717107957911) (lf 66528037642281) (lf 16913031292)) (node (lf 47832447000599) (lf 139100906021045) (lf 66527500640313) (lf 47832447000599)) (node (lf 10738679958) (lf 15638012041) (lf 83572547584016) (lf 10738679958)) (node (lf 837764100167843978) (lf 66526963769417) (lf 835619) (lf 837764100167843978))) (node (node (lf 10403029131) (lf 94298575369917379513745432) (lf 576522881959002192) (lf 14362214486)) (node (lf 118209782145159) (lf 4228341815) (lf 8255332459) (lf 118209782145159)) (node (lf 10805813393) (lf 423381800648753166) (lf 136349106503696) (lf 10805813393)) (node (lf 1450127) (lf 1810525) (lf 12214640694) (lf 1450127))) (node (node (lf 9731956875) (lf 136901614182553) (lf 68727597867123) (lf 16241279072)) (node (lf 50031738724379) (lf 106115221553312) (lf 139104060407996) (lf 50031738724379)) (node (lf 1384611) (lf 1089988771796639938) (lf 10201382936) (lf 1384611)) (node (lf 106114751733905) (lf 6510338135) (lf 12483117114) (lf 106114751733905))) (node (node (lf 5570453523) (lf 103366643761306) (lf 8121147495) (lf 16912449638)) (node (lf 103914386186381) (lf 1876173) (lf 8657969249) (lf 103914386186381)) (node (lf 3825606697) (lf 4353854988144777773126) (lf 10469818396) (lf 3825606697)) (node (lf 8929061900174174208146) (lf 893029) (lf 133053792796736) (lf 8929061900174174208146))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 2007269) (lf 1597530)) (node (lf 14161207443) (lf 35738222026781) (lf 7986896951) (lf 16241279088)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 3309861) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 119311441748119) (lf 138548935098396) (lf 12416589993))) (node (node (lf 13355901063) (lf 101167352135830) (lf 549498535348355114) (lf 835662)) (node (lf 12282175639) (lf 139101174472885) (lf 136905641238745) (lf 12282175639)) (node (lf 18143888220177) (lf 1679437) (lf 105562780467216) (lf 18143888220177)) (node (lf 12685025453) (lf 136903762043081) (lf 16643981347) (lf 12685025453))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 4501537042520553046098) (lf 1876058)) (node (lf 119309428007063) (lf 4722659250934311682080) (lf 8255135803) (lf 119309428007063)) (node (lf 88521223381137) (lf 62128917192781) (lf 100065759117336) (lf 88521223381137)) (node (lf 96768433111182) (lf 68725718605853) (lf 133053121708086) (lf 96768433111182))) (node (node (lf 1171591) (lf 9150449853405433495704) (lf 136905641320661) (lf 1876074)) (node (lf 102814874558603) (lf 1663171) (lf 1007679) (lf 102814874558603)) (node (lf 1876137) (lf 14564368595) (lf 138548666662936) (lf 1876137)) (node (lf 100617462112403) (lf 53332555800609) (lf 12885450816) (lf 100617462112403)))) (node (node (node (lf 1335435) (lf 12416622741) (lf 531481937547149350) (lf 1597542)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 2039929) (lf 138554706460786)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3293509) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 118211594469526) (lf 12886237248) (lf 15637881001))) (node (node (lf 92918464454791) (lf 35737953558553) (lf 68727060930637) (lf 16643981390)) (node (lf 118209782161559) (lf 139100905971869) (lf 136905573990584) (lf 118209782161559)) (node (lf 53328528777233) (lf 15906513101) (lf 9664413712) (lf 53328528777233)) (node (lf 15906218125) (lf 1117012018962530504) (lf 105565330604086) (lf 15906218125))) (node (node (lf 112711552868493) (lf 136901614297241) (lf 134706483585203) (lf 16241279066)) (node (lf 119309428007049) (lf 106115557171361) (lf 4722929499901061201980) (lf 119309428007049)) (node (lf 319523) (lf 14027423888) (lf 13087473688) (lf 319523)) (node (lf 62126769446929) (lf 139103053717661) (lf 13087752250) (lf 62126769446929))) (node (node (lf 114910844559503) (lf 103916399648939) (lf 139104933028053) (lf 16644874360)) (node (lf 1286173) (lf 1646787) (lf 8658067577) (lf 1286173)) (node (lf 1026919682631073954) (lf 14832836821) (lf 105563585773596) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 4722803383716721328160) (lf 12885639232) (lf 102816619585683)))) (node (node (node (lf 873787397950750854) (lf 1499191) (lf 62129454243913) (lf 16643981379)) (node (lf 954862087519248530) (lf 106115557187757) (lf 66528306077785) (lf 954862087519248530)) (node (lf 10403111055) (lf 14564335817) (lf 3285391) (lf 10403111055)) (node (lf 11611234443) (lf 66526426882073) (lf 1335386) (lf 11611234443))) (node (node (lf 900812294652502150) (lf 66524816023605) (lf 138554371768492) (lf 15369683030)) (node (lf 12282159239) (lf 9298023808193998979228) (lf 8389615723) (lf 12282159239)) (node (lf 53330676293657) (lf 423382350740144198) (lf 9664544784) (lf 53330676293657)) (node (lf 1450155) (lf 4501428942933745877018) (lf 117659958689846) (lf 1450155))) (node (node (lf 918828892453732493) (lf 106115288604825) (lf 1099011914909499570) (lf 835680)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 139104597410012) (lf 7969822186296669536392)) (node (lf 1466531) (lf 102157552558725185994768402) (lf 10201333784) (lf 1466531)) (node (lf 11879653521) (lf 138553297895580) (lf 12483035194) (lf 11879653521))) (node (node (lf 7674638256168252850316) (lf 846779546229620890) (lf 9298262528114529304756) (lf 917606)) (node (lf 86322065875085) (lf 1745097) (lf 8658034801) (lf 86322065875085)) (node (lf 100616656707719) (lf 14832803989) (lf 10469720092) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 63229100089443) (lf 12885737536) (lf 6863008549520194945170)))) (node (node (node (lf 10134610055) (lf 101717107859607) (lf 136904835670185) (lf 14362001486)) (node (lf 10268893331) (lf 103916399599773) (lf 4722911483303528562776) (lf 10268893331)) (node (lf 10738679950) (lf 1663051) (lf 85771570872336) (lf 10738679950)) (node (lf 4094042157) (lf 53332287234073) (lf 1335398) (lf 4094042157))) (node (node (lf 10403045515) (lf 106115288719541) (lf 576522881959002160) (lf 133055269191766)) (node (lf 7896026202252887867526) (lf 1581121) (lf 8255332443) (lf 7896026202252887867526)) (node (lf 12953329821) (lf 1712209) (lf 138548129792016) (lf 12953329821)) (node (lf 11476983951) (lf 53332555817045) (lf 15369420854) (lf 11476983951))) (node (node (lf 9731956871) (lf 7084382990303170461848) (lf 68727597867093) (lf 16643981408)) (node (lf 10537361555) (lf 581699) (lf 1056891) (lf 10537361555)) (node (lf 1417379) (lf 963886882651390098) (lf 10201415704) (lf 1417379)) (node (lf 864788446778294416) (lf 6510338127) (lf 12483166266) (lf 864788446778294416))) (node (node (lf 10403094675) (lf 102816283967642) (lf 8121147479) (lf 917610)) (node (lf 121508719730843) (lf 1876181) (lf 8657969217) (lf 121508719730843)) (node (lf 11879653543) (lf 4353854988144777773078) (lf 10469851164) (lf 11879653543)) (node (lf 4094107701) (lf 958565) (lf 136352327729216) (lf 4094107701))))) (node (node (node (node (lf 1335431) (lf 12148170901) (lf 57731273482311) (lf 1597536)) (node (lf 12013756563) (lf 68723839311931) (lf 7986798679) (lf 16643981424)) (node (lf 8117288054694580748428) (lf 117661167575234) (lf 3326245) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 118761685926086) (lf 12215148598) (lf 11879653513))) (node (node (lf 13356032135) (lf 101167352037526) (lf 549497984988561450) (lf 868430)) (node (lf 14429659287) (lf 106115557073053) (lf 136905641107641) (lf 14429659287)) (node (lf 35736342732825) (lf 6241787981) (lf 13087408144) (lf 35736342732825)) (node (lf 11879686285) (lf 119311441666201) (lf 16644333688) (lf 11879686285))) (node (node (lf 86321394720907) (lf 136902151184567) (lf 4501537042520553046066) (lf 835674)) (node (lf 119307817394325) (lf 4722659250934043246624) (lf 2072701) (lf 119307817394325)) (node (lf 106113677893785) (lf 62128917192777) (lf 102264782405656) (lf 106113677893785)) (node (lf 1450033) (lf 68725987057749) (lf 136351656640566) (lf 1450033))) (node (node (lf 1187857) (lf 9150449853405299277976) (lf 136905641320629) (lf 1876080)) (node (lf 12550627475) (lf 1728707) (lf 974911) (lf 12550627475)) (node (lf 1482925) (lf 14832804051) (lf 10940022812) (lf 1482925)) (node (lf 133602945179827) (lf 53332287299617) (lf 13087801408) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 16443187381) (lf 531481387455791142) (lf 1597546)) (node (lf 86321931657363) (lf 68723839311925) (lf 66528440393833) (lf 138555109113976)) (node (lf 10805797015) (lf 14564270279) (lf 3342661) (lf 10805797015)) (node (lf 8560118009301034123400) (lf 1777753) (lf 1597603) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 66524816023607) (lf 68727060930605) (lf 16912449614)) (node (lf 12282159251) (lf 139100905906333) (lf 1121530463204868280) (lf 12282159251)) (node (lf 53330676293661) (lf 15906611405) (lf 9664462864) (lf 53330676293661)) (node (lf 8707709976289488486540) (lf 977398781112287384) (lf 12214362166) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 106115288703129) (lf 134156727894226) (lf 16643981402)) (node (lf 6789122479188201341064) (lf 106115557105825) (lf 4722929499900524331068) (lf 6789122479188201341064)) (node (lf 811043) (lf 14027391120) (lf 10201186328) (lf 811043)) (node (lf 12953460909) (lf 139103053652125) (lf 12482887738) (lf 12953460909))) (node (node (lf 6493974569610265067656) (lf 103916399648923) (lf 139104933028021) (lf 16912449637)) (node (lf 88521223397517) (lf 1679555) (lf 8658067569) (lf 88521223397517)) (node (lf 1368103) (lf 16443449557) (lf 13087506460) (lf 1368103)) (node (lf 133603213631667) (lf 4722803383716452892704) (lf 12885688384) (lf 133603213631667)))) (node (node (node (lf 9597689991) (lf 4353710855362368126998) (lf 62129454243881) (lf 16644595832)) (node (lf 954862087519273109) (lf 106115557187741) (lf 66528306077753) (lf 954862087519273109)) (node (lf 87971266216078) (lf 15638143177) (lf 3309941) (lf 87971266216078)) (node (lf 102815948431499) (lf 66526963769429) (lf 1335392) (lf 102815948431499))) (node (node (lf 900812294652559497) (lf 66524816023593) (lf 130307430383788) (lf 14362132566)) (node (lf 14429642887) (lf 4362592315) (lf 8389615707) (lf 14429642887)) (node (lf 53330676293649) (lf 423382350740144142) (lf 9664593936) (lf 53330676293649)) (node (lf 11879637135) (lf 4501428942933745811482) (lf 12214550582) (lf 11879637135))) (node (node (lf 1171471) (lf 136902151184553) (lf 133605831098546) (lf 868448)) (node (lf 7969822190145161576584) (lf 106115490054304) (lf 139104597409980) (lf 7969822190145161576584)) (node (lf 1859747) (lf 133605092925651) (lf 10201374744) (lf 1859747)) (node (lf 12953460881) (lf 138553297830044) (lf 15369453626) (lf 12953460881))) (node (node (lf 7674638256168252850312) (lf 103366643826858) (lf 9298276040562678857908) (lf 16241279078)) (node (lf 103914386186389) (lf 1876169) (lf 8658034785) (lf 103914386186389)) (node (lf 12282290311) (lf 16443416725) (lf 10469769244) (lf 12282290311)) (node (lf 8929061901273753084066) (lf 125359560868002) (lf 12885770304) (lf 8929061901273753084066)))) (node (node (node (lf 11208351879) (lf 100617327796375) (lf 136355080077512) (lf 737358)) (node (lf 100615582834835) (lf 139100906021037) (lf 4722911483303528562744) (lf 100615582834835)) (node (lf 10738647182) (lf 58829979639883) (lf 10939924496) (lf 10738647182)) (node (lf 11879686315) (lf 66526963769369) (lf 1335402) (lf 11879686315))) (node (node (lf 11476787339) (lf 101717107974297) (lf 576522881958805552) (lf 136353804124246)) (node (lf 1253401) (lf 35737953509409) (lf 8255332411) (lf 1253401)) (node (lf 10805780625) (lf 62128917192783) (lf 85772107743256) (lf 10805780625)) (node (lf 1400999) (lf 53332555817037) (lf 12214648886) (lf 1400999))) (node (node (lf 9731956871) (lf 9150449853405433594024) (lf 68727597867061) (lf 16912449632)) (node (lf 10537361547) (lf 680003) (lf 1056887) (lf 10537361547)) (node (lf 1482915) (lf 1089987672217763986) (lf 10201464856) (lf 1482915)) (node (lf 1466419) (lf 6376087639) (lf 133053390143546) (lf 1466419))) (node (node (lf 12013707411) (lf 1548349) (lf 8121147447) (lf 16241279082)) (node (lf 103914654638229) (lf 1026937276964864194) (lf 8657838145) (lf 103914654638229)) (node (lf 12416524455) (lf 4353854988144777674774) (lf 10469900316) (lf 12416524455)) (node (lf 7852204085) (lf 1876195) (lf 138551351017536) (lf 7852204085))))) (node (node (node (node (lf 1597575) (lf 16443154611) (lf 531481937547378758) (lf 1876163)) (node (lf 14161240211) (lf 68723570860085) (lf 7986798647) (lf 16912449648)) (node (lf 8117414157133615939732) (lf 109964519030918) (lf 3277113) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 118761685926038) (lf 12483584058) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 100617260679318) (lf 1941613) (lf 917582)) (node (lf 100615582834823) (lf 139101174472877) (lf 136905574121688) (lf 100615582834823)) (node (lf 53328528777241) (lf 14832738507) (lf 9664315408) (lf 53328528777241)) (node (lf 15906250925) (lf 136903762043033) (lf 16912769148) (lf 15906250925))) (node (node (lf 95117487743115) (lf 101717107875993) (lf 4501537042520552914994) (lf 868442)) (node (lf 119309428007061) (lf 4722659249834531618848) (lf 4722929499901061333084) (lf 119309428007061)) (node (lf 106113677893777) (lf 62128917192721) (lf 105563317338136) (lf 106113677893777)) (node (lf 62126769446957) (lf 68725987057741) (lf 138550679928886) (lf 62126769446957))) (node (node (lf 114908697059469) (lf 1531963) (lf 139104664576213) (lf 16242221170)) (node (lf 12550627467) (lf 1859779) (lf 778303) (lf 12550627467)) (node (lf 1876141) (lf 16443416787) (lf 100066027552796) (lf 1876141)) (node (lf 102816485367955) (lf 4722803383716721393744) (lf 12885540928) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 12685058197) (lf 1908841) (lf 1597552)) (node (lf 99516339658901) (lf 68723839311901) (lf 66528440393785) (lf 99516339658901)) (node (lf 10805797007) (lf 15638012103) (lf 3277139) (lf 10805797007)) (node (lf 1400875) (lf 66526963769431) (lf 1335374) (lf 1400875))) (node (node (lf 110511187435657) (lf 66524279136281) (lf 139104127393965) (lf 14362034262)) (node (lf 14429642899) (lf 7084401006900703232156) (lf 136904768684216) (lf 14429642899)) (node (lf 35736342700049) (lf 14832738445) (lf 15369109520) (lf 35736342700049)) (node (lf 11879669927) (lf 1117012018828214424) (lf 13087719478) (lf 11879669927))) (node (node (lf 774704907479523466) (lf 136902151184565) (lf 134156727894194) (lf 16912449626)) (node (lf 7969714099905612644488) (lf 106115288670369) (lf 139104664527037) (lf 7969714099905612644488)) (node (lf 1368227) (lf 1728595) (lf 117657945423896) (lf 1368227)) (node (lf 11879686289) (lf 138553297895628) (lf 117660227125306) (lf 11879686289))) (node (node (lf 7674566190327676371080) (lf 103916399583387) (lf 9298276040563618513076) (lf 16913309820)) (node (lf 103914654638235) (lf 1745091) (lf 8658067553) (lf 103914654638235)) (node (lf 12282306727) (lf 14564368533) (lf 10469621788) (lf 12282306727)) (node (lf 133602945163411) (lf 4722803382616941264928) (lf 12885729344) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 101717107957927) (lf 66528037642313) (lf 16912449603)) (node (lf 1237015) (lf 139101174472891) (lf 66528305946681) (lf 1237015)) (node (lf 87971266216078) (lf 14564270217) (lf 3342709) (lf 87971266216078)) (node (lf 12550758539) (lf 53332287332377) (lf 1876131) (lf 12550758539))) (node (node (lf 9597722763) (lf 66524816023577) (lf 62129722695761) (lf 14362165334)) (node (lf 14429905047) (lf 4362592311) (lf 8389615675) (lf 14429905047)) (node (lf 10805813401) (lf 423382350740111374) (lf 133050571571216) (lf 10805813401)) (node (lf 1450151) (lf 4501428942383386017818) (lf 12214599734) (lf 1450151))) (node (node (lf 9731956875) (lf 136902151184537) (lf 2007157) (lf 917600)) (node (lf 1269787) (lf 106115489988768) (lf 139104597278908) (lf 1269787)) (node (lf 10773348927599370633250) (lf 133605092909203) (lf 15369175064) (lf 10773348927599370633250)) (node (lf 106114751766673) (lf 6510338139) (lf 12483084346) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 103366643826842) (lf 8121147507) (lf 16643981414)) (node (lf 121506572230805) (lf 1745101) (lf 8658034753) (lf 121506572230805)) (node (lf 819747502366670982) (lf 1761367) (lf 15369207836) (lf 819747502366670982)) (node (lf 8929043885775664726162) (lf 827491) (lf 12885819456) (lf 8929043885775664726162)))) (node (node (node (lf 13355835527) (lf 828762948696850582) (lf 128108407095464) (lf 786510)) (node (lf 118207768879251) (lf 139100906021021) (lf 4722911483303528431672) (lf 118207768879251)) (node (lf 10335993998) (lf 13691871426) (lf 100065222246416) (lf 10335993998)) (node (lf 12684992683) (lf 136903762043093) (lf 1335408) (lf 12684992683))) (node (node (lf 13624270987) (lf 136901614297269) (lf 576522881690370096) (lf 138552827412566)) (node (lf 101715094462613) (lf 4722659250934311747632) (lf 8255266907) (lf 101715094462613)) (node (lf 12953329817) (lf 53331750412305) (lf 10200834072) (lf 12953329817)) (node (lf 1400975) (lf 68725987057755) (lf 12214681654) (lf 1400975))) (node (node (lf 1187983) (lf 9150449853405433594008) (lf 112434676543674628493180980) (lf 835685)) (node (lf 12550643867) (lf 811075) (lf 1056831) (lf 12550643867)) (node (lf 1417385) (lf 7852466261) (lf 133051108442136) (lf 1417385)) (node (lf 63225878470707) (lf 6376087631) (lf 136351925076026) (lf 63225878470707))) (node (node (lf 10403111059) (lf 35738222026805) (lf 7986896999) (lf 16643981418)) (node (lf 103914654638221) (lf 1630279) (lf 3350935) (lf 103914654638221)) (node (lf 11342766217) (lf 4353854987594686316566) (lf 133051376877596) (lf 11342766217)) (node (lf 7852236853) (lf 1908965) (lf 1597518) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3e19e83db0665 0xb6e16d82df080d 0x52e0a5814d0811 0x101a0a6c31305f9) (w 0x104432d42df88f2 0xe742ac46918ca6 0x157234ac4110d27 0x1a5e3428657073a)) (q (w 0x1a4e33b86930ca5 0x126a34cc3a505f9 0x13a234dc41108f2 0xd1c298469d8986) (w 0x11e4274469f8ce6 0x1a8e0b684088d43 0xbf2352c2290445 0x7b413a46a78662))) (q (q (w 0x19241e0857c8d53 0xd1c09883ec8d57 0x2a605483888d5b 0x1abe25f84c10ba1) (w 0x1ac615a82b70b51 0x1ace23c847b0c69 0x1ad61eb83d90c5d 0x1acc33b84850c79)) (q (w 0x11ec24485c48d67 0x18f423e85b28d6f 0x11f42de46b98d6e 0x121c33b46bb88f2) (w 0xfb235dc6bb0b8a 0x4dc2b846bd871e 0xe74317854f0782 0x4841f683eb071e)))) (q (q (q (w 0x54c0f880128d7f 0x1b0e05b811e8d83 0x1322362c20d08e9 0xa1e275845d050e) (w 0xc4e18583130711 0x11e4363c4110815 0x1b2e20884a08d93 0x7ca366c47909d6)) (q (w 0x68426a46cf8402 0xa1416046d1833e 0x1b56126816a8da7 0x16ca36bc0a50239) (w 0x1b6608c80a3014a 0x1b6e30085910025 0x18400946dd80c2 0x1b862d785850dbf))) (q (q (w 0x1b7e2d386190dbd 0x1b8e05283a5019d 0x42a372c2b50585 0x12d42f046e78552) (w 0x13f42e946e98ba2 0x13c432e46eb8b92 0x190427e85ea8ddb 0x180c2c980128ddf)) (q (w 0x169c30c80128b27 0x17942c580128de3 0x165430280128b17 0x172c2c380128de7) (w 0xb640d182b08deb 0x13fc28646f785aa 0xb5a37cc50505d2 0x1bee15384d9034e))))) (q (q (q (q (w 0x1a6236ac2530da9 0x165c00943a18742 0x1a6624f865a8b2f 0x134a37ec1dd04d1) (w 0x16c237fc4010806 0x4a380c62b08fa 0xb5a381c5af0b0a 0x1c1e1538705839a)) (q (w 0x17a42d9822d0c79 0x16cc1c785c48e13 0xe9c255470b8b6e 0xa440e8816a8e1b) (w 0x68c2e786330b22 0x19bc2d386d48e1f 0x5aa388c293052e 0x19bc2d38713839a))) (q (q (w 0x161414986d48e2b 0x1b5238bc5a90b76 0x1c662c385d5039a 0x1c5238dc4b10995) (w 0x16440b5471583a2 0x54c13a45918c66 0x100c26a471d82a2 0x1c7436a871f8802)) (q (w 0x19bc2d3816a8dab 0x93412986d50b4f 0x1c7615382d68dab 0x175438c85e102d6) (w 0x161e12682530b0e 0x13fe0ab84ff0a09 0x462282c0610235 0x1c8e07287218136)))) (q (q (q (w 0x1c4a392c4610955 0x100c227471383a2 0x1ca614b82768e4f 0x4a395c29705a9) (w 0x16a42d785850e46 0x1cb60cb86f28b0b 0x1cbe0a78153044d 0x1cc607380e50b25)) (q (w 0x1cce08f80c10235 0x39c39ac061023d 0xb84172838a8e6f 0x179c15b85b08e73) (w 0x162c15b87028e77 0x1cfe07380e50e7b 0x1d062f682b70b6d 0x1d0e2d5847d0bf5))) (q (q (w 0x1d162db847d0cb5 0xeca3a3c461089d 0x1184253474986a2 0x13bc275865a8e97) (w 0x13cc27c865a8e9b 0x17b427a85fa8e9f 0x13f427b865a8ea3 0x1c4c38e47518ea2)) (q (w 0x1654328865d02d6 0x53c0a982208b2b 0x6dc10182208e3b 0x191a389c71d0e26) (w 0x1abe35785d90986 0xa0e14282830b05 0x1ce438ec72f0025 0xdcc07b80928e5f)))))) (q (q (q (q (q (w 0x163c009475380f6 0x814049458f8bfe 0xff4201844c8eab 0x121423f863a8eaf) (w 0x195c27a86848eb3 0x78413a474f8e9e 0x100c254475b8522 0x7ac111475d87fe)) (q (w 0x19023b0c09d0ebf 0x1d8e2ba865d0786 0xb023b2c459093d 0x58412f4767851e) (w 0x594130425f84c6 0x77c134426382be 0x80410482768ed3 0x1db614584cc8ed7))) (q (q (w 0x1dbe30f83df0c81 0xc23b8c0690199 0x3440c28773862e 0xa2c38d4775819a) (w 0x1de621484cc8eef 0x1dee115822d0ac1 0x1dbc1eb83db0c39 0x1df61e484c68edf)) (q (w 0x10443bfc347087d 0x179411686148f03 0x124e24984428f07 0x11223c2c36d08e1) (w 0x4fc2a74787869e 0x1c261098709045e 0x13621f7c34707dd 0xe4c250478986e2)))) (q (q (q (w 0x1e3611785fa8f17 0x15aa21ec4290879 0x104424e478f8516 0x84012838a8f23) (w 0x1e561b582fc8f27 0xaba3cbc15f04c9 0x116424e42af8406 0x1e6e0cf81c28f33)) (q (w 0x96a3cec4110875 0x62c20f479f8402 0x12ba3d0c4a70956 0x71421f47a3830e) (w 0x1e9e21484388f4b 0x15062a585410025 0x1ea616c820905ad 0x1b3c0f9820305a9))) (q (q (w 0x134410884748f57 0x5660ac801289a3 0x9823d6c1b905ad 0x1ebe16b82d50306) (w 0x42a3d8c0570235 0x7b411347b3854a 0x1ede0f6827a8f6b 0x55a3dcc29304f1)) (q (w 0x68c16a46f98df2 0x115c26547bb85b2 0x1efe23084d28f7b 0x1f0631780d90ae1) (w 0xfd23e1c3c30999 0x13f42fe43f587fa 0xbdc1ea47c589de 0xd1c1f643d387a6))))) (q (q (q (q (w 0x2a61d080a887ab 0xb023e3c3710899 0x129a3e4c4e309b6 0x12aa3e5c41b0746) (w 0x11520c5c4a70316 0x78c11147cd83da 0x1f4623b84e88f9f 0xf5c3e9c4ef09d1)) (q (w 0x1d2626187488fab 0x11c23b3c4f10ecd 0xb023ebc2070896 0xcf419a47d989ee) (w 0x12cc21484208fb7 0x6418880328843 0xb523eec1890033 0xc7421247df828a))) (q (q (w 0x81c10882748fc3 0x1f9619f83ec8fc7 0x1f9e208839d0941 0x1dc03980150065) (w 0x1fa609e811c80ef 0x10e23f5c1ed089d 0x10e23f6c413068a 0x4f408a47ef867a)) (q (w 0x25c1be47f180ae 0x1fd620887ee8fe7 0xfa23fbc3c107d1 0xefc1f447f9873a) (w 0x1ff615482d48ff7 0xfa23ffc30106f9 0xa543ef48018792 0x143628682e89007)))) (q (q (q (w 0xb0216fc41105bd 0x12d427448058266 0x20261df83e6900f 0x46a405c3010665) (w 0x8c1c3480d8242 0x4cc1f44023870a 0x204609683e8901f 0x204e01183070709)) (q (w 0x1fba40ac38d07d1 0xc041bc47ef89f2 0x20661208220902f 0x88a40dc33d07cd) (w 0x794227481d8106 0x35c1d9481f88ca 0x208e12282249043 0xfaa404c3d71011))) (q (q (w 0x121c2744825877e 0x20a60c0841e904f 0x2ac1d7482b895e 0xba2416c3850716) (w 0x81c23a450b8a16 0xb02417c44d08aa 0x13cc24d4831824a 0x1a3a419c41108f2)) (q (w 0x3641da48358602 0x10ac21c48378986 0x46401d811c9073 0x20f612284aa9077) (w 0xfd23aac07d0ea9 0x54c0fc43f582aa 0xd6e172835a83f3 0x11ca238c40308e1))))))) (q (q (q (q (q (q (w 0xb8418244738806 0x7de0a981f6860b 0x6621aec2e506b9 0xb941ac419982a2) (w 0x5de0a7817686b3 0x11ba183c2e1060d 0x54c0fa446f8806 0x7ce0a981f283eb)) (q (w 0x11d2362c4030d89 0x100421a44758806 0xc7e171831e886b 0x1072171c2e30641) (w 0xffc20f432187fe 0x107e2008430883b 0x1b3a218c4010865 0x100c3c2443382a6))) (q (q (w 0x1e1620187d68d9f 0x117a268c37109a1 0x12dc14343fb87f6 0xb7616e8352850f) (w 0x1ab21a9c2430e2d 0x1c4436a445f89f2 0x1b56384863c8d5b 0xf52384c1530f55)) (q (w 0x13dc34d471189f2 0x1c5e25a87d48d37 0xdf235ac6b50d7d 0x12d41d846bf87b2) (w 0x1f5627e83e88f57 0x1fea3ebc3db07d9 0x13e43fa47fb87ae 0x20fe27c84388feb)))) (q (q (q (w 0x1f9a420c3d70765 0x122427447e789ea 0xfbe27c83ee9087 0x55a280c50102ad) (w 0x142417441578a06 0x1406289850085d3 0x142a174c51305d1 0x53c00945038a22)) (q (w 0x5760ae8012829f 0x4a0aac1550025 0x54c009415182a2 0x56e0ad801282a7) (w 0x4a284c59b0025 0x167c009450b8b42 0x144e2b280128a23 0x4a2b2c5a50025))) (q (q (w 0x1474009459b8b3a 0x16002816a8027 0x5aa005c00b02d5 0x16340b5400f801e) (w 0x1476303859682d7 0x1e122c6c2e707e9 0x100c268459786ce 0x556173815489a3)) (q (w 0x14220b5c60702d5 0x184428545098c16 0x144630785108a17 0x1592289c56d0a25) (w 0x18342cd45658c2a 0x4e29280128b37 0x1f6a292c2c90e25 0x13d435a459d87b6))))) (q (q (q (q (w 0x168627787fa8b3f 0x1f9a2d2c3dd0e91 0xc74405460788f2 0x1c4e10c84328d6b) (w 0x54a3a4c089089d 0xd6a3c2c00b000a 0x13a23a4c44d0e92 0xc741d847db897e)) (q (w 0xc2618486f88fcf 0xeda372c2850dc9 0xd943e347fb863a 0x113c1b384548f8f) (w 0x108618e84209017 0x10d2422c2370581 0x9da423c4d70352 0xa2c3e1484981be))) (q (q (w 0x46c01b81048f87 0x2b40aa484b81ba 0xa9416b484d8166 0x2146041835a909f) (w 0x88a429c00301d1 0x1f0a42ac1ef015a 0x77435248578852 0x216614b84d88d4b)) (q (w 0x1eaa42dc4c109d1 0x3641d947ab863a 0x217e23b876490bb 0x205a430c4bb0fa1) (w 0x16c08e481786a2 0x219622c883290c7 0xb12433c34f06f1 0x10a426448698452)))) (q (q (q (w 0xcce18e833290d7 0x1be23bbc3c30eed 0xb62215c42d0856 0x128411484950f4a) (w 0x211c26944958936 0x1f7a423c46b0f4b 0x1ec048486d8486 0xe2a437c10b0212)) (q (w 0x4b43ea4871803e 0x21d61a787e690e7 0xbf243bc0a5070d 0xec243cc3cb079a) (w 0xaa416b487b869e 0xe14041835c90fb 0xd3c1d9487f8712 0x220e05283889103))) (q (q (w 0x7f625081fd07f5 0x221623383550899 0x113a0fec1fd0935 0x22260f2888788d2) (w 0x1114221807905b9 0xb7614284ca80f3 0x20ca445c75501a5 0xcf41f6488d88ae)) (q (w 0x224614b8278911f 0x9e4449c20303ed 0x7a4227489584f6 0x38c13c489788d2) (w 0x226e04282229133 0x132a37ec0d70df9 0x72415f489d892e 0x117422d842b046a)))))) (q (q (q (q (q (w 0x88215fc4cd0996 0xc7419a489f83da 0x228e1e483ea9143 0xe22452c33d07d5) (w 0x91416948a78606 0x89410081f89153 0xe7c17e48ab844e 0x95c16c48ad8746)) (q (w 0xdac194814c915f 0x11b411f84a8829b 0x9e404281f69163 0x7ac11348b384ea) (w 0x22de1088472916b 0x20fa40bc47f102d 0x113241fc33d0852 0x4cc3ea48b990f6))) (q (q (w 0x22f60d2810a9177 0x113245fc1ed04ed 0xa7c1e8486790ce 0x230623087bf09aa) (w 0x1072461c29305a5 0xd441bc48c5830e 0xbcc23587a086f3 0x211e42382fc918f)) (q (w 0xd1c464c12b07d5 0x233610882769197 0xf4238dc4590e35 0x72427f48cf85e6) (w 0xa5c13a41c7838e 0x13fe12282d48393 0x23461ab80b1070d 0x234e1aa84630899)))) (q (q (q (w 0x7ca46ac357070d 0x4ec16b48d78406 0x236e051822291b3 0x113a46ec1f104f5) (w 0x1a401848df83ba 0x23861b1835c80d3 0x7f2471c457088d 0x10d20fec5030a2a)) (q (w 0xd441bd451585ee 0x220e1d0888291cb 0x9da473c6b309d1 0x2b408c48e98d82) (w 0xde6240837891d7 0xed2476c46d0955 0x3642d248ef8782 0x23c61a883b08b4b))) (q (q (w 0x1352479c46909ad 0xd1c45148f5834e 0x23e601b804e91ef 0x12a447dc36d08e5) (w 0x23fe10884a891fb 0x88411280ad03f1 0x240e1e484ca9203 0x1d92482c0a30239)) (q (w 0x1c6a3b2c4e509be 0x116c215490789be 0x137c1f4442b88ba 0x242e207843e9213) (w 0x24360108083029d 0x9e2487c4bf0b7d 0x36c3814911832e 0x171248ac03b1227))))) (q (q (q (q (w 0x2942a14917846e 0x246e09585669233 0x16da48ec3c107d5 0xe7448c491f87da) (w 0x1c42385c5c50e16 0xefc2da4919873a 0x244e06e89129243 0xf661c883d907d9)) (q (w 0xb02491c4b30ef1 0x21ca119c233051a 0x8c4160428d8782 0x80c13d423184fe) (w 0x2c381492584f2 0x147a493c5bb001e 0xf044204929867e 0x249e00289269257))) (q (q (w 0x24b61b683630899 0x2142497c36306b5 0x394381485186c6 0x16ec493493181ce) (w 0x24ce12982d8924f 0xa8449ac24d05a9 0x213e0eb884e926f 0xb5249cc1f104ed)) (q (w 0x13f4274493b8542 0x1cc0c28018927b 0xa84493401980de 0x1194227493f854a) (w 0x7c1c4494183d2 0x50416c4943823a 0xa4c1488926928b 0x9e40428274928f)))) (q (q (q (w 0x16c402f89289293 0x252e19e85b09253 0xed2472c48111c9 0x94c493494d863a) (w 0x62401a494f849a 0x81c0fb40358196 0x25460e5843e8197 0x24341c449538822)) (q (w 0x6c0a94955870a 0x8ac16049578102 0x256610182b28457 0x23841c4495b8346) (w 0x257e05a86f292bb 0x7ca4b0c08102a5 0x258e22a844d040e 0x5224b2c3f30819))) (q (q (w 0xc1a4b3c24b059e 0xe2c1c38969861a 0x22560cb889492d7 0x15424b6c1cb0dc9) (w 0x2bc08c496f8266 0x153c057854092e3 0x135419683d092e7 0x113c136897589ae)) (q (w 0x25e6348879892ef 0x156a4bdc75d0cd5 0x8dc366497d887a 0xfcc204497f873a) (w 0xc5418783888813 0x824165825a9303 0x25a24c1c4ab0316 0x26161c58387003e)))))))) (q (q (q (q (q (q (q (w 0x1b6a190c9810641 0x25824c3c0b3015a 0x262611282210166 0x262e04d80a10b25) (w 0x11124c6c0dd0235 0x11843f5498f87e6 0x13ec1a089509323 0xcde180833692a3)) (q (w 0x10fa4c9c33d0a4d 0x13e444749958682 0x26662768438932f 0x23ba4cdc3010671) (w 0x17e2477c4e709c6 0x142a4cec53703aa 0x267e333800b000a 0x26860e881cd0009))) (q (q (w 0x268e0e881cd133d 0x26960e881cd0f09 0x1bd24d3c19f0331 0x26a62ea800b000a) (w 0x26ae00580050b25 0x1b844d6c2b90de9 0x46c05089af80c2 0x18c08e49b18232)) (q (w 0x1c0a4dac0a11367 0xae42da49ad935a 0x5dc0e149b78ba2 0x139c27183b482ef) (w 0x26ee22c87769373 0x171c2df88570b81 0x138c26f83530ace 0xb5c12182a7054a)))) (q (q (q (w 0x215e18e89b886a7 0x26f60cb806102ed 0x163c13d831d0e61 0x5ac4de815102a6) (w 0x270609f89b4937f 0x35c39889bf11dd 0xa5413d859b0a26 0x54c379813f05ae)) (q (w 0x27044de816b02a2 0x26f409f8722937b 0x139c26f83ea937b 0xd4442049bf867a) (w 0xa4c09f82d69383 0x94c1268243137a 0x26c639089b0937b 0x4fc4a78353136d))) (q (q (w 0x23221a9c243137a 0x17c2e68521067e 0x139c26f800302ee 0xec0bb48c98792) (w 0x26c446489b5135a 0xb5c152819f0ad2 0x3c4d448c9827e 0x174c2c388c91363)) (q (w 0x4fc1a982b90baa 0x94c1268243137a 0xae40e6894e86a7 0x6c44a445878486) (w 0x232604d80e5022a 0x26f620182fb0e91 0x6c4030815304e5 0x23240b589b50236))))) (q (q (q (q (w 0x5440a982749387 0xc7447749c581ce 0x270c4da89c4938f 0x9340e6816b1192) (w 0x1c6416482cf04a6 0x111a1a9c3530b0e 0xd941ae444786a2 0x1c661a0843c8b0f)) (q (w 0x232614783c31245 0x136426a837108e1 0x271626f89229387 0x144e4c00f0b15) (w 0x272e2f88191032e 0x273627284df0f21 0x17c4002800b1391 0x1c6626f87189393))) (q (q (w 0x273e227880b0d89 0x18c2c549d18bf2 0x241e1e4890693a7 0x17e422c89cd0bed) (w 0xefc4e249d5939e 0x9f42fb85ed0bd6 0x23bc2f649d786a6 0x17ac2b589d9863a)) (q (w 0x9e44edc0d701be 0x16ac15c85c90bce 0xae42e489cb13bb 0x39408f49df8b56) (w 0xc742f549e18136 0xbfc2f6868f13c7 0x27840a880a1004e 0x27742fb8197037e)))) (q (q (q (w 0x275c2f281890bce 0xd4c2d582b90b92 0x1e6620887988d1f 0x17cc262822913a9) (w 0x27561a985fb0b1a 0x1a3c4ef820104a2 0x572347c35313ae 0x263a4eec06100c6)) (q (w 0x7740f785f908b2 0x17ec2f984e509c6 0x89c1a9868f0496 0x89a4c7c68f0146) (w 0x1844e949e5810a 0x167e19f859e93a7 0x148a4f3c33f07d5 0x4dc09e856b11ee))) (q (q (w 0x274c2fb811d0242 0x23de05184e709be 0x21dc4f4c0c90239 0x263c47b85ec93d7) (w 0x274a347c3530d1e 0x23de08c811d010e 0x122c2628217139d 0x263e1a984590bf2)) (q (w 0x263c12e8201139d 0xd4c26284590bf2 0x122c347817d0b1a 0x97410089d4931f) (w 0x122c347817d06a6 0x1394180840c93ab 0x13942718442881b 0x25a64b488768887)))))) (q (q (q (q (q (w 0x110c1a7838b0f26 0x17cc1f9840d0bd2 0x25a41c5440d82da 0x25a606c89c68887) (w 0x27b609b856b0bda 0x28c245840d13a1 0x263c34789d5042e 0x179c26283530b1a)) (q (w 0xe3c2f4440d86a6 0x92c12889de931f 0x1a3c0be840d0bf6 0x162a128c35313ae) (w 0x2282206c0e501ce 0x17d2347c4e7067e 0x9d2128c35304a2 0x4f443148a18412))) (q (q (w 0x139c18e833893a3 0x275619f86bc8673 0x275e1a784550bf1 0xce24efc4e31381) (w 0xa7445943398602 0x27c61b2835a93df 0x11c24f9c1bf13c1 0x1b440d087898f12)) (q (w 0x7dc12582471392 0x17f413c827713e6 0x17a24f9c35304a2 0x165c3678877088e) (w 0x17e427284e308ae 0x277c2f4444783ba 0xee41b588770bda 0x13542c3842f07a2)))) (q (q (q (w 0x91c4e4844709ae 0x9442fe81f70496 0xd4c2f580d70bf2 0x13541968434888f) (w 0x1b3e368859789ae 0x1364368c1a10869 0x27d636782f706e2 0x27d423882591395)) (q (w 0x37c22382750d9e 0x9442fe89f301ca 0x1b3c13a425986a6 0x17f412c8201041a) (w 0x70a12cc35304a2 0x111e206826f00c6 0x272e2f486b50bd5 0x22429184430682))) (q (q (w 0x7dc031805f0136 0x17d4273827b0386 0x111c2fb85f30bce 0x27240c1817d048e) (w 0x82412885fd053a 0x162a221c35304b2 0x65c4f0811f0142 0x111c22189e1837e)) (q (w 0xa744e4818302fa 0x9442fe82590412 0x274c399425186a6 0x9441a989e111ba) (w 0x15ac4ec85e684a3 0x94406b80df0bd6 0x17aa128c3530bea 0x179c2fa825993da))))) (q (q (q (q (w 0x110e1a982510b92 0x4742c581c113c9 0x28c221883b136a 0x9442e482b90b56) (w 0x96408c444386a6 0x16ac2f380a30886 0x17d412885c90572 0x1af42e7425186a6)) (q (w 0x174c43b85cd067e 0x48409e80c90a42 0x177c27384df0232 0x22412882b50496) (w 0x134a064c22703d6 0xbec20082b307a2 0x3c09b840305f2 0x9dc0dd8191022a))) (q (q (w 0x11644e6425984f6 0x14dc29c85350a62 0x254c2ed44438a76 0x175c2ef84df067e) (w 0x111e2e98521056a 0xad42e68115027a 0x17c22346bd84a2 0x85c12c85cd0d7a)) (q (w 0x94415a83530192 0x326123824b047a 0x1bca12cc063023d 0x1cbc09086db13aa) (w 0x163c2b280130232 0x47c031806100be 0x32412584e709be 0x111e1e089e68193)))) (q (q (q (w 0x247235ec68f0a3d 0xadc49484e709be 0x4dc2b385b504a2 0x32408c811f0242) (w 0x3242db8251056e 0x46a064c251056e 0x28404d80c10dc2 0x94415b80c90146)) (q (w 0x1cce10088a08193 0x35c2df89c70b61 0x37c2b383530e82 0x32415a85a90b6a) (w 0x70a450c251056e 0x11ba494c18302fa 0xd1c313446f8f12 0x137c1f58789867e))) (q (q (w 0x160a221c44309ce 0x110c4a9c3bf0782 0x192c14789068887 0x110c327864d0ae6) (w 0x15d446486408887 0x110c32e86570caa 0x137c3da846f09aa 0x1e042e944438146)) (q (w 0x177c2ed85d70a42 0x26d409081370886 0x7140d181a7039e 0x8a426f81750386) (w 0x92c11e8251056a 0x271c2e844439142 0x11be2ec85cd0ad2 0x11ba483c0d701ce))))))) (q (q (q (q (q (q (w 0x1cc2237c0d701ca 0x163c28986f5138e 0x35c483846f0b36 0x39c07286f288df) (w 0x4dc23789078ba6 0x1e0429049cd823a 0x137c2ef85db0bae 0x110c4e64781856a)) (q (w 0x28c0648251056a 0x266c2e744439142 0x28c27385d7130a 0xad42e688a100aa) (w 0x17442ec831d04a2 0x110c07280870b9a 0x266e12882b50192 0x135c2cd83b910ad))) (q (q (w 0xe3442f8619053a 0x24c23880cf0c22 0x1cc406f80310f9a 0x163c17582e505de) (w 0x5540ad85650dea 0x18402f810f1336 0x8a426f844300c6 0x32406b8251056a)) (q (w 0x28c123824b047a 0x10bc26a40939142 0x215e05189ea8887 0x1cbc0ba81db0385) (w 0x21c09e89a901ce 0x91c11e8857023a 0x1754007485f8146 0x18c397499b81ca)))) (q (q (q (w 0x39c051885f139b 0x8f4123899b1352 0x199c1e089de90bf 0x1ed42bb86510c86) (w 0x27560518175000a 0x37c42f85910e3a 0x5ac4cd89a901ce 0x94415a83530126)) (q (w 0x91c11e80c901ae 0x2752049c8a10146 0x16440a889a901be 0x35c15a816b1336) (w 0x24c0c883538082 0x324450823d048e 0xd041f6471d84a2 0x17341c781210a42))) (q (q (w 0x176c2e989b513a2 0x137c38e85df0b9e 0x92c05182b509ce 0x204238ec2511142) (w 0x137c483838f0782 0x92c2e785df09ce 0x174406d85691142 0x24c020871d0dea)) (q (w 0x64412882b50192 0x91c11e825106a6 0x94606480931142 0x9400e89e912a9) (w 0x3941388151044e 0xd4e05187390082 0xc4da813701d1 0x89c0dd88568e3b))))) (q (q (q (q (w 0x1c743978085010e 0x24c020825106a6 0x24e06488a10146 0x522064c6070bed) (w 0x21c4b54251839e 0x215e05b872f1023 0x137c388899307d9 0xfd4227485f89ce)) (q (w 0x24ae271892a9327 0x35c2b585eb0bda 0x25ac1a7885701ba 0x24ac2b4499b816e) (w 0xd3c06e80d7120e 0xad42e880b712d6 0xe224cdc8571336 0x1fd42b749d5860e))) (q (q (w 0x27662c085790afa 0x187432487f50c89 0x1fd64ec892b0c9a 0x137c4c984570d32) (w 0x109c34cc0d709ca 0xebc17a800b035a 0x8a41c6836306ba 0xe406e80090e72)) (q (w 0x1040be834f042e 0xeca4ecc093016e 0x14f24efc4e709c6 0x15424f0c581073a) (w 0x24ac4f4c64d073a 0xd0421c49e193c2 0x278430f852d0d22 0x6b421386990d2e)))) (q (q (q (w 0xbcc17a835d0016 0xd3c4ec8389060e 0x1ce4049822909be 0x374020800901ae) (w 0x91410b817d0072 0xb2c0a082cf0476 0x215c01d811d1336 0x2dc4b54699816e)) (q (w 0x1fda34cc6991337 0x15a42e885df073a 0x276627384df0a8a 0x278616782511391) (w 0x69c26a88c90bc1 0x26a42ec85db0346 0x278415a85690ba2 0x24a40e1896b0896))) (q (q (w 0x1a6411388ab0402 0xec02080dd023a 0x24c26f88570012 0x7041134699816e) (w 0x18439789850112 0x1a6634c86c3016e 0x215e27384df0fc9 0x9940ba8201044d)) (q (w 0x6640e148c98126 0x57c0c1817d00c6 0x3a408f49e18002 0x4ec001800100c6) (w 0x1a6405b89e11192 0x27ae30385da9193 0x26ca4f6c5d70ba6 0x232605b86991192)))))) (q (q (q (q (q (w 0xe2401383a30069 0x6841a686a69367 0x234c0cc82e302ce 0x1a9a4f9c1c307ea) (w 0x69c1fa88d305c6 0x27cc0ed834d02ce 0x26cc07880ed0606 0x47c00087390292)) (q (w 0x1132076c063023a 0x3b20edc387094a 0x47c08e80e90272 0x9140ba80631156) (w 0x400189e11192 0x3b604980b70d32 0x1ac42e482b90b55 0xa2c49089228d33))) (q (q (w 0x16fc2e385b70ace 0x1a9e26f82b90b82 0x3a2464c063135d 0xb3c0e1813b0082) (w 0x232434c811f023a 0xae4493492181da 0x2d449049a99352 0x7340e18193135a)) (q (w 0x93c12a88c91352 0x47a490c0ed0d32 0x204605780031022 0x16fc2d886bd0b6d) (w 0x176434785208d7b 0x1af415c85cd0ba6 0x174c1e085688d7b 0x249c15c85d4935f)))) (q (q (q (w 0x1af44db49e1801e 0x2484408805500be 0xe3442b46bd81da 0xf041d94811870e) (w 0x20441a789b701b2 0x48409d85670b6e 0x2bc34c84e709c6 0x16da490c2b90b62)) (q (w 0x21c2b381231022 0x147c4908119122a 0x2bc0bb805f0b62 0x1a9a48ac2b90006) (w 0xb2c25288ad0886 0x9408e83890276 0x245446481770042 0x150c2d785bb0d7a))) (q (q (w 0xae449381cd0126 0x3b434c824f04aa 0x26da221c6bd037a 0x174c2e6833f123a) (w 0x4ec0a085690a42 0x1a6427384df0242 0x241a353c0ed0886 0x15a404381231022)) (q (w 0x2bc4f082a50232 0x232416b85cd0a42 0x1a6403181b500be 0x7340c981769023) (w 0x2bc01089a9135a 0x15143538811023a 0x95404986bd0886 0x110e0768699049e))))) (q (q (q (q (w 0x1702353c39d08bd 0x17142db85bd0c0e 0xae404985430886 0x25c235ec22901da) (w 0xd5c4b5481181b6 0x151411489ec923b 0x1af422185df0126 0x1af649481768887)) (q (w 0x1af4490c26f05ad 0xadc20681d5135b 0x2d407389310026 0x110c08e811b015e) (w 0x25c6072897093db 0x18c02f80610025 0x47405b89ec93e7 0x27b6221897113e6))) (q (q (w 0x4c15b81410b15 0x82413949f78e06 0x5dc167825b0402 0x27dc0cb89f99252) (w 0x24c05a80b7021a 0x27de4f989ed0886 0x17d418e88ef0e81 0x27ee2f5856b0bce)) (q (w 0x16fc18e88ef0b6d 0xadc2d885670b6a 0x37c06b89fb93f6 0x110c4f989f7023e) (w 0x14cc4e3852693fb 0x504295851b0a5a 0x37c06b89ed13fa 0x110c4f989f7023e)))) (q (q (q (w 0x14cc0e7878493fb 0x271c32849ff8cc6 0x280631086430aee 0x27fc0a481cf0f0a) (w 0x9c449481c3059e 0x1ce40ba82270402 0x39c06f89fd0e5e 0x27cc4fb811f01ae)) (q (w 0x27de4f684430126 0x7ac11381bb04f5 0x139c26f87f693fb 0x280e0df82788fef) (w 0x147c15b85230596 0x2bc08f805f13fa 0x110c4f689f701ca 0x27de05a825893db))) (q (q (w 0x54405781bf023d 0x27f6221819713ee 0x156c32a86070cf5 0x16fa502c6710cfe) (w 0x1f9a503c5f5056e 0x111c3024a098ec6 0x15b409084e709be 0x1cba505c6030bfe)) (q (w 0x282c4fe4a0d816e 0xadc49849fd93da 0x283e072872f0b16 0x522508c175044d) (w 0x284e4f680650126 0x285612782550009 0xe2401383170069 0x285e2738332806b))))))))) (q (q (q (q (q (q (q (q (w 0x192450a86070c99 0x190c2a886410c8a 0xd0432b4a198452 0x18aa50bca170f12) (w 0x188c3138a150c0e 0x8a4310854d0c3e 0x198c50a8a049437 0xbfc50c8a1b142e)) (q (w 0x24c11481bd006a 0x110c4f6819100ca 0xd45058150806b 0x43c08680e51426) (w 0x110c0cb89ed13fa 0x47c057873c806b 0xefc2e3473d8d86 0x27dc0df873c93fb))) (q (q (w 0x65c01a80df0276 0xadc37040358886 0x1cfa370c06313a6 0x1b8408e811b016a) (w 0x273408e473d92e2 0x6cc490473f816e 0x1cfc39e81bf0236 0x110c0cb803512e2)) (q (w 0x24864b08274806b 0x734490873302d5 0x2dc07381770592 0x47408d8929016a) (w 0x1bc2164c443006a 0xb5c14b89b90786 0x166c490c31d0372 0x35c06f87310a26)))) (q (q (q (w 0xb2403080630b1e 0x20ba4dcc44312e2 0xb94177816b04aa 0x9ec149896103ee) (w 0x464448876b04f2 0x55428e873f1372 0xd4164806300c2 0x462164c44312e2)) (q (w 0x1cf405b873f01ce 0xb2622189710592 0x39c03086c313f1 0x1ccc12d473f8002) (w 0x110c01a86e11252 0x37c0a449b98126 0x26e405b872f13ee 0xb2439f89ed00ca))) (q (q (w 0x26e60498443006a 0x1cbc03181750385 0xefc42049cd816e 0x210627185750b06) (w 0x21044958a090ca9 0x1902420c4e709c6 0x139c26f88410fca 0x1874495856e8fcb)) (q (w 0x12944bb87e50c3e 0xe341b1826103ee 0x25543998275069e 0x35c1fa8793004a) (w 0x18c4fb89290386 0x4ec09089ed000e 0x26e416789cd0596 0x24c22182c90e7e))))) (q (q (q (q (w 0x43c13c4261806a 0xb2c4e682610d7a 0xb2439f89b9059e 0x9860498443006a) (w 0x110c0728985023d 0x9ea164c261015e 0x39416483f58112 0xd6221803504c2)) (q (w 0x2dc02b805b0e5d 0x1dac0fb827684c3 0x15cc1e4864e83ef 0x271c33f42c992a6) (w 0xfa239fc62b0b02 0x116429b47e58592 0x137c24f48418a76 0xe743b2495389ca))) (q (q (w 0x46c01e82788ecb 0x255c13b49b981ce 0x118426a49578236 0x24262738908939b) (w 0x10fa4abc9b912ad 0xd1c4be49b989be 0x25f60e281d50a32 0x27b616b826f0385)) (q (w 0x844f6897d0ab9 0x46c4da811d0a8e 0xb524bec06309be 0xadc4be49f98522) (w 0x25f44da856292fb 0x25f44da855292fb 0x28160d9873292fb 0x2684504c20d0b2d)))) (q (q (q (w 0xa5c4f682d5039a 0x4742a385570042 0x25f4031811b136a 0x26d42a1497d856e) (w 0x24c408d497d92fa 0x282c03085849417 0x614066458584ce 0x25f42c285429417)) (q (w 0x284e073811a8b0b 0x166a50bc1d102d5 0xa4438a83c3138a 0xb54288827d052e) (w 0x162c16c811b0e62 0x26c08a4a199426 0x28642894a1b81ca 0x286e4508a1b1426))) (q (q (w 0xa440b5815304f5 0x7340e881b105aa 0x1cac36f4a1d80c2 0x714288859b0e32) (w 0x1b844f9858f05b2 0x1dd236fc0611142 0x1cae0d8827b00fa 0x179c291812b088d)) (q (w 0xb642b585ed0bd6 0x1b7c072809b0e56 0x137c4508a1b00be 0x79c139444789ce) (w 0x7340e8800f0522 0x1a3c2a941e78362 0x153402a855b0aa2 0xadc223805f0a32)))))) (q (q (q (q (q (w 0x46a36fc97d0b0a 0x284c2a0472b81ca 0x25f42c282b7088e 0x111e36f872b0dbe) (w 0x1842a081e705ad 0x37c14a811b00c6 0x150c2ab82b70a8e 0x161639181e7888e)) (q (w 0x1b8450e829505a1 0x111c06f80630b0a 0x20920f3c1e71142 0x37c08d4585868e) (w 0x46a0f3c44703ce 0x9e2223c0df0dc2 0xa5408d82d70362 0x111e06f84470363))) (q (q (w 0x1bcc2c9868f0b35 0x18c03089f30b1e 0x16f236fc11b00aa 0x249a370c5f3056e) (w 0x24223bac9c9056e 0x22862f488258722 0x228415b88250b65 0xadc2b548258e82)) (q (w 0xf0441248a18ace 0x24263a085eb104b 0x242415b88250b69 0x1cf43a088a1024e) (w 0xb5239ec44703ce 0x70c4d082910e66 0x6cc4f6482580c6 0x47401088251213)))) (q (q (q (w 0x39c2cd866300c6 0x195a4bec73d0dbe 0x27b62be8627138e 0x844848a011049) (w 0x35c2238063023a 0x20964be873d0dbe 0x47450c80350175 0xaec0f380bd0372)) (q (w 0x111c41285130e7a 0x163a05dc6df01ce 0x39c2c980d71242 0x79c4d68a1883cf) (w 0x25f441285130176 0x1b7c073873d0576 0xadc2f540bb888e 0xadc2e341e78b6a))) (q (q (w 0xadc29144478bfa 0x1cac05d46df8a3e 0x1cf627389ca8e57 0x1caa3b1c2c90ec5) (w 0x20408c472b837e 0x2ec072872b04f6 0x1cae12a82d88177 0x20961488a0905a9)) (q (w 0x74c0b8805d0385 0x12ac18a88289213 0xbcc41549218952 0x20ae490847306da) (w 0x5e40fd83250611 0x132426384390336 0xd320cdc4ed0876 0xd720fdc34b05e2))))) (q (q (q (q (w 0xbc067430988c2 0xd3614b82d28697 0x22ea21cc4c310b9 0x9541a6485d8ede) (w 0x201627e880492fb 0x11224d6c3510871 0xc18349cb86a2 0x1e9a43fc35d10fe)) (q (w 0x13b443547a789da 0x284e12288c29403 0x1d3432e84f50d19 0x1f1437685ec9433) (w 0x1f1612282208ddb 0x151250dc09301a1 0x249a50ec5df0726 0xb6410881870346))) (q (q (w 0x110c25584af05aa 0xe342db83910b66 0x7143bf85c0943f 0x1dfe0a0851f0b6e) (w 0x143c1f9896900f1 0xc8c17485b10b7e 0x11842de82fd0b86 0x249c158841b118e)) (q (w 0x16bc2dd84e509c6 0x115c2b385b90b5a 0x110c2558211095e 0x1e615c82670b66) (w 0x70c000802512a9 0x67c48a88c902ee 0x1dfc169807902be 0x16cc22184af081e)))) (q (q (q (w 0x16dc1c8839b072e 0x137c1c68a1f0276 0x99c2d782b50b56 0xe742db40798572) (w 0xae42a180790b8a 0x8940da82d880f3 0x6d605b80ed023a 0xc8e2a083930ac9)) (q (w 0x26221cbc245095d 0x2c0078443829e 0x8440d189a102d6 0x1d7425582d505b2) (w 0xe3c4bd450f848a 0xe4c2a945ad8ca2 0xe4432d45b9871e 0x18f23bfc5b90ac2))) (q (q (w 0xe742a748c9836a 0x23240da89158c62 0x99c1c6850f0efe 0x90416c48c980f2) (w 0x1e44648a1f83a2 0x17a41c885ec9193 0x1cf639e85f49443 0x288e05689e511d5)) (q (w 0x288405b88f7070d 0xad41c688c90a8e 0x2240fc48c980f2 0x2886103844b11ef) (w 0xf0c14589c50be9 0x11842f585fd0bee 0x81c15a826703f2 0x289e180840a944b))))))) (q (q (q (q (q (q (w 0x17b2514c4e70d69 0x151c2f48391056a 0x1fec2fa4a2b856a 0x1b0c06b85eb0bce) (w 0x88c1a7808913a6 0x28ac05b80ed070e 0x139c2718267071a 0x18f2515c079056a)) (q (w 0x914516c77f122a 0x10e61e08438945f 0x28c627385810cb6 0x102a39fc73f0cb5) (w 0xe2411282ff02da 0x1cfc48a841101da 0xe343bf86930d2e 0x271432e40ed89ca))) (q (q (w 0x186a205c6550cae 0x19ea39fc54d0722 0x102c39f89bf13da 0x1e1413e82a70ec6) (w 0x81c1c382eb05a6 0x20a40b781b7010a 0xe5c11282231442 0x3b4122875d107a)) (q (w 0x4841c6813b021a 0x81c11040ed81ae 0x1e413380ec8e7f 0x88a076ca2b1192) (w 0x91441e83871442 0xe741c8864d0c5e 0x3b42a8810d0c82 0x232403c8267071a)))) (q (q (q (w 0x1cbc36d40ed9456 0x5bc0e881c28eff 0x27160db82d2937f 0x27b61c2830f1025) (w 0x28ce32a83910ab5 0x28d62af83910cb1 0x1cba517c035145d 0xe1c11180610112)) (q (w 0x28de05b86c313ee 0x28e608f81c10449 0x28ee166879b0561 0x7440e6816b1349) (w 0x7e42308a3b05a6 0x115251dc21d040e 0x118c1ad8a3d8b1a 0x28fe3ae882a88c7))) (q (q (w 0x138c1c888f10aa1 0x1ddc32e48f189ce 0x28d447886410aea 0x23ba3bbc76309be) (w 0x18bc31885710f82 0x14c021831b0eee 0x6bc17582f1029e 0x59410882d31052)) (q (w 0x2cc1cb8457147e 0x1d7451d822108c6 0x2b408882670276 0x28b441e81411472) (w 0x232451780ed146e 0x14e1c68a2b00f2 0xbac153800b029d 0x11b40db882905a6))))) (q (q (q (q (w 0x28ec110816f00a6 0x28e405680b30222 0x20f43ae813b04ce 0x28bc51b8a2d072e) (w 0x1e451588c901da 0xa9c1694053871a 0xbac0184079839a 0x1f4030805f029e)) (q (w 0x24c50d80d5023a 0xe3c44185e881ab 0xc6418884af0bf6 0x5bc0ba803105e2) (w 0x17942f8838d044a 0x263c2fd40318146 0xda41ba88770956 0x4dc01880d30eaa))) (q (q (w 0x28c111838d027a 0x88c0b7817501aa 0x1a642f680a3044a 0x2692018c093071a) (w 0x1f40b585910b5a 0x6d450d8223040a 0x7340e8838d0146 0x356049813f05b2)) (q (w 0x84450d84ab0e15 0x3542db8927041e 0x7340e882d5071a 0xc4049813f05b2) (w 0x14c15c82b504ce 0x39c072877e8063 0x166a029c0b70d86 0x198c50a800b001e)))) (q (q (q (w 0x12ba06ac255049e 0x1d7a076c385061e 0x99c23741b5815a 0xda618086be8637) (w 0x4ec08f831b120d 0x259218dc11d04ce 0x138c3fd43758602 0xd44306846389ce)) (q (w 0x17fc49887cd0c22 0x55436d82b705ca 0x3942068a0f029e 0x11be06b80e70e62) (w 0x258218dc31b023e 0x16b613b8279032e 0x17c62d982b70bd1 0x249a385c94b0b81))) (q (q (w 0x1c0a3aac1d703b2 0x24323afc09b0142 0xe0c428477785ca 0x161e04385868f83) (w 0x261a414c3ff1051 0x90c4a74851816e 0x23260a2893690ef 0x1d7a2dcc5b91229)) (q (w 0x13c4372475f8146 0x10f6276843c8dcb 0x1c6a3c2c00f0f09 0x13b4491471b89d6) (w 0x23c61ee88e491df 0x2842486c0a113a1 0x27844d449158172 0x1ad61ef86b4926f)))))) (q (q (q (q (q (w 0x8ca40bc3df102d 0xad4118423389d6 0x229627c88a48463 0x2a2076c3a301d9) (w 0x1d5c41740a9800e 0x1f0e25b87c2905f 0x25b2463c2fb118d 0x594412494b89f6)) (q (w 0x24863ae8920904b 0x13a23e8c4eb0fa1 0x13d4422494f89f2 0x25b61ee83b6908b) (w 0xfaa1d8c3dd0761 0xfe4215498787ae 0x10ae27c892287f3 0xfb2491c60d13fd))) (q (q (w 0x13cc24a498f89ea 0x1e160b58784892b 0xde23f6c4f90fd9 0xf6c452437987ba) (w 0xa361eb828c87bb 0x2252452c3db132d 0x12c43e848958012 0xf6e1ed894e8fa3)) (q (w 0x228a3edc3df0fb5 0x4cc42248a389de 0x253e23f8964908b 0x230a38ec0010e39) (w 0x17544d8499784c6 0x202c23a844e9353 0x21c600d88709363 0x247a4e8c1751155)))) (q (q (q (w 0xc427384df0242 0x269c0e1491f8572 0x16d415489fc934f 0x147c2b381d505ae) (w 0x246a4f0c131024e 0x7540e8851f127e 0x150c04982d905aa 0x16dc1f383ed13c2)) (q (w 0xc427384df123e 0x246e15c82670d32 0x47c429c00110a5 0x170419e85b6923f) (w 0xae648d82b90b62 0x246e27384df1001 0x278611d82a305a5 0x27f6316833f0a75))) (q (q (w 0x162a4ffc23b05a5 0x1f3a507c00d0022 0x205c2f547cf815a 0xfb43184a118bce) (w 0x15e44b486449457 0x18fa4b4c6710ca6 0x228e2b886311146 0x88c397808912d5)) (q (w 0x2140fc4a2f806a 0x137c01883ec946b 0xc0433c4a3789ce 0x4441124a398c5a) (w 0x290600d82249477 0x240e27184df1205 0x1152521c0db11d5 0x7bc1134a45810e))))) (q (q (q (q (w 0x81c51a4a47815a 0x28ea51ac11f0446 0x28ee15c82450382 0xa9c005816b029d) (w 0x2cc056816f147e 0x25ec1338901146a 0x84424582b9048a 0x29263c48534946b)) (q (w 0x139c26f83ed10be 0x102e3b1840a90bf 0xc451a846110be 0x50451d812104fa) (w 0x24b41d64a358276 0x8940b080b71202 0xc542c68921083a 0x4fc51a883d0952))) (q (q (w 0xb6415c824504ce 0x28d615c82451152 0x274c0f78a110bf1 0x28ee49082249423) (w 0x17e42f5835108c5 0x85c08f844f01ae 0x17d42c682b90382 0xad42f380350bd2)) (q (w 0x21443381f89497 0x89c1808a11023e 0xd411f8a4b0bd2 0xc427384e51476) (w 0x17cc2c685e70572 0x219e15a8a3504ce 0x4842f6833d0fad 0xd42f48a11023a)))) (q (q (q (w 0xc426f8225044e 0x17cc2f385f70572 0x15aa3ebc2b5146a 0x2140a98a2501ba) (w 0xad415c8175141e 0x205c4eb896c941f 0x283c11180350bd2 0x47c06b85eb063a)) (q (w 0x138c43387d70382 0x16342f382b90062 0xad451a85f50be6 0x20d641a85ec8faf) (w 0x25c05b87ff0bd1 0x28d42f385f30fae 0xad401884e709ca 0x278c2f347d78572))) (q (q (w 0x1132433c2b50bea 0x25b42fc834f111a 0x138c06b85eb102e 0x17cc2c685fb0062) (w 0x219e43382b50bce 0xc427384e50fe5 0xad42f385f30602 0x70450882268fe7)) (q (w 0xc443387f3023e 0x1fce15a85f30572 0x35c1a787fb0bd5 0x7040ba811f12d6) (w 0x17a401a80b7044a 0x138c2f385f50fe6 0x1fce15a82b909ce 0x17da3fdc1270ad5)))))))) (q (q (q (q (q (q (q (w 0x1fce3eb82b50fe6 0x1422433c0ad02a1 0x275e2b285110d96 0x278e27284df0d95) (w 0x14d431388570cad 0x284642b8538941f 0x1444030879b0015 0x288c12088ab0166)) (q (w 0x199416c82d70f52 0x48401888568f37 0x50432b8535144b 0x1fcc15c82670f36) (w 0x504507479b8c4e 0x283e3f980310242 0x47441d80630a21 0x2c26886fa946b))) (q (q (w 0x864288844f139e 0x288c1208a350166 0x283c16c82d70f52 0x1f5c15c86650f36) (w 0x70a3cdc58d0fe6 0x283e030811b0082 0x292e27384e50ffd 0x2cc428858f0a12)) (q (w 0x293615c8031012e 0xbbc15386c50899 0x14740a9878505ca 0x89c455811d00c6) (w 0x288c1208a0f149a 0x99c16c82d70f52 0x16343f987d70572 0x283e42f865a8d8b)))) (q (q (q (w 0x288e3eb803113c6 0xc4511885f0ca5 0x8a40a081210f36 0x269a3cdc7f30d8a) (w 0x1e6c11282d30222 0x1b143f982b904ce 0xda627283688f37 0x18c242fc03110bd)) (q (w 0x139442f861f0ffe 0x188a3ffc03109ce 0x1b0c04b87ff12d2 0x1840e18041023e) (w 0x48409d81410f36 0x1b163f982b90d8a 0x1a323cdc7cf001d 0x23aa3e7c6790822))) (q (q (w 0x26323ffc0ad1136 0xb643f9485f80c2 0x86c0e0811c9137 0x226e15c86c51136) (w 0x25a629683410c3d 0x288e44d87f30282 0x288c19e83470a4d 0x288e44d87f30282)) (q (w 0x5045118a490cad 0x195a511c89b0fe6 0x48426f803107da 0x292651184e71136) (w 0x29360568009145d 0x194c30f8a270c61 0x1b1a513c4e50d22 0xfb45134a4f89ca))))) (q (q (q (q (w 0xc427384df149a 0x1b140ba816d0fae 0x288c44d81210572 0x25744b54a279492) (w 0xd72526c175016e 0x25ac526830705e6 0x28dc0ba8631016e 0x226c09082b90d8a)) (q (w 0x1902526ca271446 0x187c32c8a51902e 0xc45268a370ca6 0x293644d8a230242) (w 0x194c30f8301149d 0xc427384df07da 0x2924511812102da 0xc450786c51136))) (q (q (w 0x1fcc0a081210fae 0x1e40054a0f9136 0x193a205c6510816 0x191c214800b00f2) (w 0x102c49587f50c86 0x79406b82d304fa 0x25ac11186c3069e 0x5bc3eb8035016e)) (q (w 0x226c09d86c502ea 0xae45268a490fe6 0x139c26f8a2b00c2 0x226c0908a230062) (w 0x2144517440b941e 0x289c507840b0db6 0x102e15c86c502ea 0x288c20583ed0ae9)))) (q (q (q (w 0xc427384df0276 0x102e44d81210fe6 0x1ff2362c0a30231 0x71421e47d78276) (w 0x1fd609d893a8fe7 0x1ff620581c51371 0x226e4c48175029d 0x149a495c2b50bcd)) (q (w 0xd1c19e892b03aa 0x26264b4893b8816 0xad44c481d50bd9 0x25b249dc93b0816) (w 0x2484110496d86a2 0x28da4c4c1e508ca 0x104434449b99276 0x24ec3fe4a0f8cea))) (q (q (w 0x2c00785088ffb 0x288e0e881cd1342 0x288a513c7110ca5 0x28ae33085f30476) (w 0x14005800f0ac9 0x8ec1228a2f8cd6 0x179a51bc183039a 0xd449d8a2b0e7a)) (q (w 0x1cf620582b50572 0x6e40db89e5023d 0x24ec35a49e5815a 0xae451b873c9493) (w 0x2884490473d8816 0x8940ba8a2192d6 0xae413380b70446 0x17a452485f4949b)))))) (q (q (q (q (q (w 0x17ac49582b5149a 0x17ec15a85f3056a 0x14c2495c73d056a 0x289e01884e7144e) (w 0x1e6c44d80070ac9 0x214439c4a498cd6 0x1bca526c0070db6 0x29341a889df0782)) (q (w 0x1fd4285851301b2 0x1c0b585931312 0x29243ae879b1136 0x7440e6873d0572) (w 0xeb24efc40b1256 0x28c1cb84a906da 0x23c43184a49816e 0x294e32c8a4f8c82))) (q (q (w 0x71426f890b1491 0x24ac39e840b1276 0x4844dc490b8572 0x2dc04b803114a6) (w 0x1d7400582b91312 0x102c0e889df039a 0x23fa49dc92b0e7a 0x24ec28782d5062a)) (q (w 0xae43ae800b1216 0x24ac0e881cd0e7a 0x196a287c9df0816 0x143c29c856108be) (w 0xae401884e70146 0xc6205892b03aa 0xd3c1a8899b0c79 0x1934000813b1462)))) (q (q (q (w 0x19ac00581e50d12 0x24ac0e889df039a 0xae401882230816 0x2c10182d50e7a) (w 0x24ac0e881cd0cd6 0xc411189df0816 0x2a287c73d0572 0x143c3ae8921040e)) (q (w 0x277c01882250446 0x1cf449581cd03a2 0x17ca018c40b0572 0xad401887fd0822) (w 0xb540908a268a1f 0xad451586610a4a 0x102c28781d50572 0xc601887fd0822))) (q (q (w 0x195a287c0350445 0x2c11d82d5144a 0x26fc4f280b30a22 0x149431381b90366) (w 0x14d40e682b90cca 0x102c15a85f703aa 0xb3c112473d8062 0x27942fb873d146a)) (q (w 0x102c15c82b5036e 0xe744a940318062 0xae618e8422856b 0x9d2205c38f1235) (w 0x1fc13b4423842e 0x1ff605582228e7b 0x292a485c1ed139d 0x1164337492b8726))))) (q (q (q (q (w 0x267a49dc66b0cce 0x3c2b286f108b2 0x24ee49d80050016 0x14620f80510359) (w 0x70a20fc9490ac9 0x104420444238846 0x2c00781548813 0x1e124c4c3fd000a)) (q (w 0x3c0a7499b83c2 0x26fe0b5800b1373 0x11ca461c1cd1185 0xfcc22449cf86ce) (w 0x1a1c22c868293bf 0x16041e1864c93cb 0x1d6c0d782d2944b 0x744169475b8522))) (q (q (w 0xefc4774a2784aa 0x28d61e483dc9463 0x139e27384df1195 0x9ca465c14705ad) (w 0x9f44774a4981c2 0x227c010822294ab 0x71c286402183da 0x28260b28a0894af)) (q (w 0x1e523c5c4110f15 0xe1c1c58739061a 0x270c28a84708f2b 0x7452045158b2e) (w 0x7b40f084729483 0x14540d389c294b3 0x296e0588222834f 0xe5a52ec26b05a5)))) (q (q (q (w 0xe3c1f448fd91fa 0x298625a84ca94bf 0x298e25488fb095d 0x23ec23983670045) (w 0x299614c827688e7 0x1512466c8cd0fd5 0x25ca533c0310176 0x15024b9c377016a)) (q (w 0xafa534c0ad0166 0x3c2a042bf89d6 0x155c00285570016 0x2c002859a89d7) (w 0x2522535c663001e 0x140a849498322 0x5f40b58a6d801e 0x29be11382230412))) (q (q (w 0x3c00580050b1d 0x205c2eb4a718c42 0x29d623084a894e7 0x29de30f831d0c81) (w 0x13523b4c4bd0ed1 0x12e42ec4a79852e 0x121c33a4a7b897a 0x77c241821494fb)) (q (w 0x2a0627a84e894ff 0x19642af84f50ff1 0xf042c947f98ede 0x1bca541c5130de6) (w 0x2a16005800f000a 0x2a1e09581270a31 0x2a12544c00b0025 0x1dbc1f34a858ca2))))))) (q (q (q (q (q (q (w 0x3c00285089517 0xb52546c6610016 0x3c4cf4a8f8546 0x2a463b784e8933f) (w 0x9a2549c14105ad 0x25841c342698062 0x2a5e056889a952b 0x2a6620183ff094d)) (q (w 0x20ba54dc1d505ad 0x2a7617382e505de 0x2a7e01880bb0b99 0x1e5a550c1d705ad) (w 0x130c1da479782ca 0xf161e28502876b 0x140e08d80dd0db5 0x37c4abc9570231))) (q (q (w 0xd0e1a188389547 0x164228bc1c70a2d 0x237a41cc1cf03a6 0xf1c1e248df88ae) (w 0x29e0538224878b 0x46a1e3c0db0e41 0x207422a4aa580be 0xf242b84aa783de)) (q (w 0x2aa613e829511de 0x1ec244ec89d07d1 0x22741604aab81ba 0x123e24782c0913b) (w 0x123e24784e10995 0x255a46dc09311b5 0x255e14a80df0276 0x13a2556c1bb0635)))) (q (q (q (w 0x36c08a4aaf8062 0x202c1ad4ab18136 0x35c1344ab388aa 0x2ade1528590956b) (w 0xb6415282530b21 0x2ae60a288c905ae 0x23240e881cd0b21 0xa8455b4ab99572)) (q (w 0x119412784aa956f 0x161627685849577 0xc455ec4ed1521 0x2b061e1862e957f) (w 0x1ef2561c94b0c71 0x121c31a47bd8772 0x232e0ea88ca958b 0x2b1e15582ad0b21))) (q (q (w 0x1dca564c4c30c5d 0x83c06880cd002e 0x2b2455740178412 0x2b2e1b283d09593) (w 0xaba34ec0310d39 0x11844c942af8352 0x1a763b7869c959b 0x46408d809b0db9)) (q (w 0x2ac44da85028dbb 0x153c09986308a07 0x18406d86da9563 0x4dc4da85030dba) (w 0x1da236ecab10a07 0x4b431847698062 0x2b3415787be9563 0x2b3623084d6855f))))) (q (q (q (q (w 0x135a567c1df04d1 0x4fc4994ad1841a 0x13e45628ac89267 0x16cc3b786310c72) (w 0x13f45574ac58b9e 0xbdc3e388469593 0x2240f942f785e6 0x119e23384d6908f)) (q (w 0x7ca3b4c27d0ed1 0x4b43b34ad38546 0x21142a785030ae2 0x173c14286310062) (w 0x16c36d45038c7a 0x18fa56ac1150fe2 0xefc38d45038a06 0x2b5238dc63b0c5e))) (q (q (w 0x48409a8529156a 0x77431783bf113a 0xc442a80a30446 0x18c427e876f158a) (w 0x173c31f8285096e 0x140c11b854f0452 0x18c431e871b0c7a 0x140e2e7863f050a)) (q (w 0x8a408d80dd1135 0x228c16081391486 0x186c294833d00be 0x1dbc01886011586) (w 0x18fc142863109fa 0x1c6e31c8ac50b9e 0x215411186fd15a9 0x153c294824b0146)))) (q (q (q (w 0x1c6c0908133026a 0xa1425b86310062 0x2b1428185cf0c7e 0xc43ac893c8a07) (w 0x1dbc31a84b70dfb 0x140c31f85cf0c62 0x81c41545038bd2 0x11dc31d471b9242)) (q (w 0x29d418a88c4913b 0xc5443c48a38e4a 0x23163928a75159a 0x11b420e83150955) (w 0xd7c1fd48b19162 0x1d221afc49d0942 0x165a17bc46105ee 0xec36d43fb88da))) (q (q (w 0x290c36c811d121a 0x239a55ac0a30426 0x130427e8ac38062 0x1dbc31886370b9e) (w 0x5bc17b890095ab 0x18cc56382ab0492 0x2b2217bcac50c02 0x1dbc2e786370982)) (q (w 0xf72563c6310bd2 0x1d641578ac98772 0x163430082f7158e 0x140c56a861b0c6a) (w 0xabe31c85e90c62 0x18d42e784c10df9 0xbdc5648acc85ef 0x18dc31c861b055e)))))) (q (q (q (q (q (w 0x140c56a876f0c62 0x2ad429442af8bd2 0x4cc09a85710a9e 0x18c41578121025a) (w 0x882157c5e9158a 0x240217bc2030412 0x5c10f450382de 0x164200bc20302c2)) (q (w 0x8ec1208ab71542 0x2ada37ecac5055e 0x1bf416a82d903b2 0x8b416046fd855e) (w 0x12cc25a8646956b 0x11ec2408688956f 0x2b261df864c958f 0x226256ac1911335))) (q (q (w 0x67c1594899832e 0x2982159c27704f6 0x12c433e4a61877e 0xf7433d4ad78966) (w 0xbf420d84ae95b3 0xe3447184aa95b7 0x2b761ee853491c7 0x1e24293833d0a69)) (q (w 0x2b7e1e484e68f13 0x9da570c4b30ca9 0x195a571c10101e2 0x12142de4ae589da) (w 0xcfc30e4ae78912 0x2ba61f483ed077e 0x12a41b583150759 0x245c2a14aeb8956)))) (q (q (q (w 0x1e342a349178ef6 0x16842a8477b8ef6 0x2c536478d8ac6 0x12fc33e4a6d82d6) (w 0x1d5c3334aed8976 0x2bc625f865495df 0x12e44cfc667133d 0x1e241f64af389d2)) (q (w 0x187425f862495eb 0x2be625c868295ef 0x14005814f0441 0x2bf625c866295f7) (w 0x19224c3c3bf130d 0x14aa57fc687077e 0x193a580c53b077e 0x11f42c04b03896e))) (q (q (w 0x12e43254b058ace 0x422576caed0c8e 0x266c53240498092 0x3c5444b078016) (w 0x81c3c24a89800a 0x12615680489613 0x41a57dc78515f5 0x2c0a047c08f0556)) (q (w 0x418341078986 0x8f40f287fc9607 0x2c2e2618640847b 0x146a52cca590955) (w 0x18f2586c12d026a 0x1a0244ecac7113a 0x2ade55b864f097e 0x2b1e1b58373019d))))) (q (q (q (q (w 0x2c3e33d84bf0c91 0x9da487c90f0b69 0x16c08a4b1183d2 0x121c2d94b138142) (w 0xf72573cae70c6a 0x3c2894b158782 0x26a258bc00b000a 0x19d2155c2ad0556)) (q (w 0xab63ac86350902 0x14423acc0dd0fe1 0x1fc60058005001e 0x10ca58cc12d0add) (w 0x2c6e226844f0112 0x277a57dc79b15f5 0x12fc2f54b1d8902 0x2c863a184e8963f))) (q (q (w 0x17aa591c4650951 0xfcc4e54b2591e2 0x2c9e1e0856a9397 0x16f20cec19d14d9) (w 0x170a594c48308fe 0x29aa53ecb2914fa 0x19f2595c9a90982 0x29ee53d85dd0982)) (q (w 0x1a02596c2970a29 0x1aec2744b2f8972 0x21dc23e8a2e9663 0x16d2599c24d04a6) (w 0x19fa59ac64d08fa 0x165a59bc5df0982 0x193259cc1650546 0x191259dc67f097e)))) (q (q (q (w 0x1a1a59ec671097e 0x16fa59fc4f909de 0x24d25a0c5a90982 0x25a421e49358546) (w 0x2bee0b58afa9687 0x222e055888b0ff9 0x1ba25a2c47f0ce1 0x12dc3454107820e)) (q (w 0x12c42ee46e9897a 0x13a2374c6e90bc2 0x12d42954b47966a 0x11a42cb4b498a76) (w 0x2a825a6c1651697 0x4cc2fb4aa18526 0x130c2a24b4f8aba 0x11f43424b518aa2))) (q (q (w 0x37c3b54b538b82 0x150c243855896ab 0x26ae00789aa96af 0x19ca3f8c6650fe1) (w 0xe743154b598602 0x12fc4a64b5b8a9a 0x26ae32189aa929b 0x14625aec39d0bbd)) (q (w 0x2d6c19f8539073a 0x23b25afc3e907d6 0x75c54948ed847e 0x2d8e53681c896c3) (w 0x14a25b2c71f1336 0x2a225b3c54f0262 0x4c428d4a898a5e 0x2c5a543ca870a7a)))))))))) (q (q (q (w 0x2d825b4c4eb024e 0xe743464b6b854e 0x2d742a24b6d8ac6 0x2dbe1e4858096bb) (w 0x2dc62b783c90c59 0xfb41f483bf13f9 0x1a1c1e4857c93fb 0x2c043888afe96e7)) (q (w 0x2d7c1df8b6c95ff 0x158c1c8863e96eb 0x75e0eb87f096ef 0x27f25b7cb6f0d19) (w 0xb241ee49fd96ea 0x7640a3872a8593 0x61c44f88fc96eb 0x23f6120816102f6))) (w 0x1a5a5bcc3dd0c91 0xfa41f58b5b067a 0x18bc242864496f7 0x16fb)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,467996952189899587335354499216),(12,62871485144761566481203340),(16,1094477526137757831),(17,118761685926023),(24,516155),(26,14429921343),(36,76472675437228434505547921),(40,5111672356482256937004587633737866),(41,7932942225440269975638),(52,7379494858986439647366),(59,515043509127709532471063355532),(60,139101174431917),(71,76472675473257231524511897),(73,12416393279),(83,828762947891437703),(84,8412683683694915035271),(93,102816552321087),(100,58032903917492130325921817),(101,1103514961828012178),(106,1121502422503882858),(118,1121514518809747640),(131,16912957563),(165,64878166204451),(166,1026942225639678146),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(187,6715407569834457809030),(197,136905573990569),(204,102266125508746),(205,1393962651979319482909129561413858739888791586),(206,1026919682966642856),(211,9335169527058145902769),(216,869297543158407322),(218,102816686727315),(227,123616834470152191827386402),(228,1139516821147631786),(235,7121253957702868148336),(237,75264598406562216347639958),(243,105565330817087),(249,837769598330101906),(250,1089973376620331187),(251,73146948904731627220058258),(252,1089973376486105234),(253,1712272),(254,1427416492866919709398011996156749585058431042),(277,38688024583653881769361433),(280,4722659249284574347289),(281,4612230989720588820512),(286,1094492919233421465),(296,7084346956557074006168),(300,10335993991),(303,1116998273120780440),(304,968374534997680271),(305,1116994424628682904),(308,549472143847866394),(321,1134992872366907451),(323,563016481123033141),(326,436899197540114461),(341,9334903783892463099962),(342,16242098295),(343,117660630597718),(345,76169411027718040785748122),(346,4464634536725028732953),(348,4501492001574866247722),(351,1393962652810086960464033542832548501860614178),(356,9297861636820400988192),(365,64878166204483),(366,38690238463189493366661179),(367,544997684231815238),(369,1663114),(372,14794739153262386675778),(379,103916131229862),(386,14362935495),(387,13423403142),(388,9335174032308651581586),(393,118211527385238),(397,6899834467178045816895),(399,1671371),(400,136355079970966),(401,74959009283906837427200087),(409,3948026620171965292614),(411,3800452665383265624078),(412,32342566113845914739662862),(417,4722929494952453611597),(421,65289410570967669760229521),(422,1139516821147680944),(425,64986662719836433367130265),(428,133055269994707),(429,117661972979858),(430,133055135768722),(431,7545373322689643506665528953864244),(436,31133418919791602168225814),(442,35667554911710304667295782),(444,517963990832963654),(459,1121523865061171383),(464,8412692696941886718105),(472,4501419935184466886730),(474,3468402267055859392538),(482,122408351372412926619615298),(483,87971467567251),(489,16913244316),(490,38689795628729638756548625),(492,4722803379867624931353),(493,4501537040870077489214),(494,508960090381475872),(503,4169401060405654323217),(506,950362337122140307),(508,2535600817311215543840439949131810),(509,1139547607540342956),(516,36574359992920014725111846),(517,37783396411919996259926045),(518,864793943195304000),(526,15638003880),(527,74960337634145321691955320),(528,4612194984015730270287),(529,56826413437437686773530766),(533,4612194984015663169596),(536,16913375404),(537,837771247731761298),(538,15906472108),(540,3579091738697908314141),(542,563012083009585200),(545,7158165463545855164550),(547,1135012671428460607),(559,4169401061505165893649),(561,3948013104425213616154),(563,1139544311153205436),(567,58035339175972127747653695),(568,1117027414004367540),(569,9298262528113656627335),(570,1135043461982617780),(583,2596457950851631942132952361041952),(585,302093943945625702691460816978),(586,477893216661584924001178419280),(616,136355885326525),(627,4169401060403976577041),(629,810742502202212376),(639,1121502422705299616),(640,14794739135668052885538),(641,8929061902373466046633),(642,10738679947),(644,80273610948710),(645,1089951383434608754),(646,15052993570294320398402),(647,968374537145204799),(648,80273610948720),(649,702641815480746012),(650,9335169527058145902764),(651,112736502093620529255030818),(654,125903880405126),(658,1026926830597628081),(672,684627416971264024),(690,1116972981198831736),(706,37783101264018667076845585),(707,133055739748507),(709,864771402066083904),(710,227),(711,80273610948686),(712,963869287847886934),(713,80273610948698),(714,7121253952754528780384),(715,139104597016748),(717,80273610948714),(718,508960089509019662),(719,7895931609614658428945),(720,563003285842886688),(722,4243165518152532975645),(723,1135006073687965820),(726,7158183480143924879494),(732,117657945710681),(760,963875885588070463),(771,4464621029226963206169),(839,32342344752912631104413710),(840,136347026006112),(841,136349643227225),(842,5608355196092069716057),(843,136349643309145),(844,105565600006207),(845,4464634545523806371905),(846,70376663769147),(847,79171683098705),(848,4722915988551550877758),(849,752166015937077346),(850,100615380738099),(851,4464621025928226742289),(852,1094478076094898346),(853,85769423954013),(854,7121285487298574753916),(855,1523835),(856,102266795728959),(857,16644751479),(858,3948067152569081397327),(859,136351656632407),(860,136353804632183),(861,16644489335),(862,6826115059173148442758),(863,4353868498943659786262),(864,8965991420966902775942),(865,118209782169742),(866,100616052621465),(867,4464643552723060965414),(868,544997684231585830),(869,38690090871220856651710520),(870,4612231016111619637304),(871,139104597016747),(872,15906472107),(873,38690238206454625577926688),(874,9150548919396652752951),(875,118208238657678),(876,720660613042978870),(877,963850593868234838),(878,963856637691961377),(879,864791193677455376),(880,105565330915391),(881,7933005263191407755400),(882,562985691509030944),(883,76472675527300427052908684),(884,138554706968699),(885,105565599572026),(886,16913006721),(887,12885958746),(888,1134987379708313724),(889,80273610948704),(890,837749804301860922),(891,76169447916704787734986908),(892,2028448957264014187371642338213922),(893,1139531664957218976),(894,7896044221049846505558),(895,16980418780),(896,136351656632398),(897,819735405792378934),(898,106115489964192),(899,139101174341792),(900,7121280982050149761170),(901,100062068351030),(902,1121530462063755417),(903,7896075762191498395706),(904,4169401061505165950993),(905,837771247530205330),(906,1135013221050491004),(907,563014831117656126),(908,37783101309046415134425105),(909,76171514204266811861917863),(910,102264984510599),(911,16980418748),(912,87971266240659),(913,102815075868819),(914,1139547611231617208),(915,133606032556210),(916,1139516821147631770),(917,1121502421899878560),(918,842267148361449568),(919,7932924192900087103622),(920,102814740168794),(921,102816753819818),(922,10335993995),(923,12550586507),(924,14430003350),(925,105565330718783),(926,846779546229465235),(927,1103483076057931942),(928,105565330866239),(929,1116998272918937664),(930,136351656632416),(931,1139547611231699122),(932,1099011914909532372),(933,1139547611231748312),(934,16644055165),(935,2031745),(936,16644571265),(937,121508115734677),(938,7121262966551994310710),(939,16309330130),(940,707149264204210315),(941,7121285486749557366951),(942,16711983288),(943,84122774093878),(944,842274297670213779),(945,16912711773),(946,37783396492990287110930457),(947,4611978786491785805853),(948,851243555451494426),(949,102816753819802),(950,38690238463185095320100893),(951,95),(952,455615435328185125307208048783),(953,977373487780929670),(954,7084369478404239851583),(955,116009685147786),(956,38690238463187845106073660),(957,1116998270905163831),(958,38690238463189494440665117),(959,6752183951195412414550),(960,74960263653474105802874928),(961,1116999922856960055),(962,1026919683100868776),(963,7785075503138874343474),(964,9664471121),(965,316949224417041257690745471001),(966,9297843613625194119192),(967,7084252354570109820987),(968,38690090871222506590363704),(969,118211594215559),(970,8412710711340798935190),(971,1116998273120706712),(972,316950433453563861359129321528),(973,8412544060559849750675),(974,4722911480554212614192),(975,7084382990303103352984),(976,1121530462936432840),(977,1121515066820534441),(978,139104597278924),(979,563012083009781840),(980,106115020226720),(981,37782879889577884168896591),(982,106115489857679),(983,74960522106096258303393944),(984,87971266175115),(985,66498041301227763498385548),(986,1094477526070509718),(987,1094477526070542490),(988,869297544030929050),(989,106115221528736),(990,9039899962012462956604),(991,1139547611231781084),(992,14564352151),(993,4722929492202801815581),(994,1121502422369714342),(995,133605831188693),(996,553978492321464352),(997,1121530462063894697),(998,1094498968359362743),(999,1135043453861634153),(1000,563016481593081918),(1001,4612235522459623473214),(1002,3579091739248066830368),(1003,139101174431901),(1004,4464404833902378024992),(1005,4722897966455654572094),(1006,109413823348873),(1007,869298094524833945),(1008,4501487493027436552234),(1009,134702725243050),(1010,76168082596386720312918048),(1011,36876185524866912287866959),(1012,84122707042446),(1013,1099011914909311159),(1014,508966138433773641),(1015,508966138500882511),(1016,98967590600816),(1017,797205861105492048),(1018,106115221594269),(1019,3579078226248483471389),(1020,8928908745346887942176),(1021,7084252339176946802713),(1022,968375087236792473),(1023,101167351988371),(1024,38690238350587407785787421),(1025,869297544769020057),(1026,3578961118364319547417),(1027,4722929497700561543230),(1028,4722929486155488100432),(1029,133605831123122),(1030,10335928353),(1031,38689205319407381657427993),(1032,118208238690451),(1033,972895731106513090),(1034,8006463442074871758880),(1035,4243215057748501389391),(1036,869295345343209638),(1037,38689795628729639025442895),(1038,950360688727310483),(1039,1121529913046130869),(1040,5719040153687721467986),(1041,1121502422369616022),(1042,1139516821147656352),(1043,4722915978655341985847),(1044,15638003879),(1045,76171514204266811861926055),(1046,74961333870937287085834423),(1047,9298276039463033012434),(1048,38688024583653881836445721),(1049,544999334170386520),(1050,58032608769581454421737536),(1051,3468402267055859392541),(1052,963869288183242838),(1053,10738647179),(1054,1121530462130938039),(1055,4612194984016132972623),(1056,9298248963432396005392),(1057,4722915973707069898807),(1058,4464548950739855573017),(1059,950361788171845811),(1060,103366643826845),(1061,990879889489035403),(1062,124806851911818),(1063,869289846577012881),(1064,100615448510550),(1065,102265051635847),(1066,133603012305043),(1067,3579064710501799034897),(1068,1139540462862344379),(1069,4722897966455855759419),(1070,436899747295928345),(1071,10738704523),(1072,4722911481652784619582),(1073,87970997739655),(1074,4612231017211802476632),(1075,7158160953349493571718),(1076,6825871803763126566944),(1077,38690238463189494776291388),(1078,869298094457725081),(1079,544757697290793403921059741836),(1080,118211594018951),(1081,3579091739248066830365),(1082,63775338472162517446254671),(1083,869296444452053046),(1084,9335079443521531822237),(1085,7785075489943191248970),(1086,1139516820409286813),(1087,8929197027406663803080),(1088,7785075489943191248922),(1089,8412683683694915371161),(1090,1139544311555875029),(1091,1139544311555596466),(1092,1139544311555612853),(1093,534855084556336815274632355976),(1094,1103448436743397464),(1095,38689795628729638756933664),(1096,1139516821147566234),(1097,1089975025887764626),(1098,1089973926375932043),(1099,1139544311555645621),(1100,103366643654795),(1101,873799495061749898),(1102,136355683942519),(1103,1094477526137757862),(1104,864791194482761756),(1105,1139547611231355057),(1106,508960090113040416),(1107,972895730502123655),(1108,1121502422705299632),(1109,8929061901822569136274),(1110,9187505488733838868674),(1111,1121502421899804825),(1112,9335173998771600531624),(1113,8929070911221921120426),(1114,842273746773524627),(1115,1135041812513849533),(1116,604188189753284975027613818954),(1117,3579091739248066830361),(1118,66497856851808571939332244),(1119,1094478076094898330),(1120,76473745663678468708729019),(1121,106115422945453),(1122,626472924476817976968210743453),(1123,139104932790485),(1124,106115020071065),(1125,106115489833105),(1126,73450582312183786861117594),(1127,121509726724252),(1128,1094493471136735379),(1129,1121529913046393045),(1130,1094493471136465043),(1131,851282596369686674),(1132,106115489988765),(1133,100617260572735),(1134,1094477525197996179),(1135,133605830336563),(1136,133055471313042),(1137,616549754653358691810852618290),(1138,4243174525351855054870),(1139,9150548901257127116862),(1140,73449401725068866288173190),(1141,100616052621459),(1142,1139547609419407541),(1143,563012083009683516),(1144,517963990832963606),(1145,1139544311153000629),(1146,1139544858761240749),(1147,1089987120784113843),(1148,774704907479539853),(1149,1135041812513890484),(1150,76171513983567890065268905),(1151,1121523863249158325),(1152,8929061902373466046630),(1153,4612208489314705178653),(1154,100616052613262),(1155,85221144526906),(1156,93469830946951),(1157,76171477315281164759933111),(1158,10268844167),(1159,12214820918),(1160,103366643630219),(1161,819741454247182390),(1162,118209782366343),(1163,1116992773347090489),(1164,36574175444404033942659089),(1165,4612122915973982584861),(1166,1094492917018550406),(1167,837755302665371783),(1168,136905573728423),(1169,54408266614266203701329936),(1170,102816485294234),(1171,819754099772031030),(1172,101716235460750),(1173,36573806464478319221088278),(1174,133605831155925),(1175,119311374639250),(1176,842273196279382070),(1177,106114684625049),(1178,1139516820744831129),(1179,6863008549519725232191),(1180,1094478076094660755),(1181,76171477310752275358351477),(1182,4501537032073783025726),(1183,7121294492848293650486),(1184,1121529913046163637),(1185,972895727750660231),(1186,106115221553297),(1187,7121294495598012334134),(1188,103366643785875),(1189,4612194960923368357905),(1190,3948026620722459303962),(1191,517972787932479526),(1192,508963937799643153),(1193,544999332492337208),(1194,7969961822627082592394),(1195,106665581437085),(1196,9298023808193931870364),(1197,9298023808193931911324),(1198,8929192521607073153170),(1199,968356942811578464),(1200,873796744135131270),(1201,8966135548799832473746),(1202,4353949574183386660902),(1203,75262458390573988053221520),(1204,79172421288017),(1205,118211594076294),(1206,4501523517975896342554),(1207,684600475714592801),(1208,118210050654355),(1209,968357492902936600),(1210,1139544860371943580),(1211,626471413319534461378024931483),(1212,5030354532139067829000277448196152),(1213,15369437304),(1214,9335174003719671251113),(1215,37783396483986388672847897),(1216,128107534688406),(1217,75264635255000071962632344),(1218,118211594076303),(1219,4722929486155488034848),(1220,124806650757288),(1221,84122774093914),(1222,87971467477131),(1223,4464548966684519170080),(1224,9335174031210079281335),(1225,134156727632050),(1226,4722875446807444717585),(1227,74960522101592658407694488),(1228,563012083076890704),(1229,8412557571359201657000),(1230,1089968424253653008),(1231,1089970077414260850),(1232,1026926829993599111),(1233,8929093425371431452786),(1234,68915929924028158407221394),(1235,6973707026161065902218),(1236,837768498281513018),(1237,98967590600794),(1238,34760085716187645504610333),(1239,837755298839748666),(1240,9298276039463032750258),(1241,5050852365374812762992500056113287),(1242,10738671751),(1243,102266795933759),(1244,564559297457987292910505246854),(1245,38690238458685343916318749),(1246,133606032556246),(1247,8412526040113757872262),(1248,36876480686282890522845210),(1249,9335169527061367193780),(1250,106115490054311),(1251,32342344752912631104512026),(1252,864790096045736000),(1253,302093037140544497380322107442),(1254,1139547611231781052),(1255,1135041812513841332),(1256,8929061901821495361671),(1257,105562915332160),(1258,972895730435014790),(1259,614062390369869467385410027576),(1260,614074480292229448077872152608),(1261,58035339121902539174838335),(1262,106664775794831),(1263,36876591447820373215297586),(1264,1139516820879220912),(1265,4464621029226359283768),(1266,1135040155125457008),(1267,38689205319407381053177873),(1268,1116976276981891161),(1269,56219515188070186161209369),(1270,1049457474863251650),(1271,76473487157030168680571050),(1272,121510397894802),(1273,9799065616),(1274,139102516641963),(1275,14429667463),(1276,869297544769216672),(1277,864791194482761754),(1278,5111781284324200879614279205740576),(1279,869298094457921712),(1280,4612235521361185693756),(1281,103366643630223),(1282,102816753819825),(1283,105565330948159),(1284,139100838895797),(1285,55617118610871343442477204),(1286,968374534997622918),(1287,1117025756146180201),(1288,614061785242710218238216101920),(1289,9187347846252058771629),(1290,9187505475537685807239),(1291,878308042290372780),(1292,16913465473),(1293,7969714099905612644415),(1294,9150422813659485626426),(1295,106115154387104),(1296,616559126189941219386792788102),(1297,1026926829993599078),(1298,1116978477884440669),(1299,136902151209129),(1300,32342566113845914806902847),(1301,833266548256587840),(1302,136353804386393),(1303,1116991675178483832),(1304,4612194984015663161404),(1305,83569997979735),(1306,4612194978516896579613),(1307,869296445190447224),(1308,138546787311687),(1309,1121530459983372438),(1310,16309174450),(1311,9298280542510085734567),(1312,101167351849095),(1313,100616052646035),(1314,1094498966211616915),(1315,133602945056915),(1316,6936818042713054355603),(1317,3800425643785434161174),(1318,878302542450212950),(1319,963833548619055126),(1320,4243215060497280458831),(1321,1089988764011003926),(1322,851249056633938012),(1323,18777373889419200718953653516160606242),(1324,623997043402050974995499638963),(1325,968375087236792467),(1326,7121285486749288890539),(1327,38690090776634818378260512),(1328,4722929496601251242044),(1329,9298280542513306992820),(1330,1139513522210095258),(1331,819743103312715800),(1332,824242304827080728),(1333,98967590600810),(1334,1026919682631098536),(1335,564557786411420262863350186122),(1336,98967590600782),(1337,56219293773093160262164538),(1338,1139547611231748280),(1339,7181434955),(1340,1139544861982597307),(1341,16241868923),(1342,16241836151),(1343,4243030392569445408790),(1344,4501550554417738793022),(1345,702641815480746077),(1346,98967590600800),(1347,702645114417979425),(1348,810742502202146832),(1349,576514084792107088),(1350,98967590600806),(1351,1139516820946329760),(1352,70376932425790),(1353,106115489988753),(1354,65289927305004256930644102),(1355,873799495061790858),(1356,16711983320),(1357,106115489857681),(1358,138555110088899),(1359,100066296184895),(1360,869297544030847121),(1361,873801694353555613),(1362,10738679953),(1363,1094498966614499475),(1364,4340913557165266249597701724053590),(1365,87971467501707),(1366,6899852490922941005887),(1367,576527830432333883),(1368,963817603619627037),(1369,1094498968627724434),(1370,38690090632502035968614432),(1371,2064507),(1372,963876433666711638),(1373,1121529912375124149),(1374,563017031550378046),(1375,563017031550378043),(1376,963839045975851037),(1377,9150548901257127116859),(1378,117660227911766),(1379,8154420235271450837128),(1380,1116961435118477405),(1381,121510196510876),(1382,1139547611231649980),(1383,4501523500931586908186),(1384,1139531664621772981),(1385,76471679385120343556776082),(1386,8412557571359201648808),(1387,16241369211),(1388,477434892989882400),(1389,616563056305785725889457619113),(1390,5313099192975042543632),(1391,4612194978515822813201),(1392,8389615712),(1393,995398333932773533),(1394,8658067552),(1395,14362787959),(1396,38690238350587407785787409),(1397,9187577548526832779416),(1398,1982587),(1399,15369650290),(1400,8255176795),(1401,4908788834487855905457650088525886),(1402,5313238807313277190176),(1403,1007694),(1404,133049162268779),(1405,8412544060560386654376),(1406,15368937587),(1407,76167639734915713500643360),(1408,1134986277444886544),(1409,13423403147),(1410,1116992773615968284),(1411,626466575550026989830371754123),(1412,1103507265045233832),(1413,8255176763),(1414,702640713217089569),(1415,1007728),(1416,1094478076094881946),(1417,720660613043462279),(1418,4169401059855294529565),(1419,8412526040113757782044),(1420,702614873418768417),(1421,9003105606937009922230),(1422,36876480731324933842026546),(1423,105561371533376),(1424,614076294640081489209449775166),(1425,1121529913448792245),(1426,7084067686645966045206),(1427,7084252339178893434944),(1428,12214788211),(1429,837768498281513083),(1430,76473708765663080484339884),(1431,138546787606643),(1432,9150404786069051260990),(1433,9150454357004389654647),(1434,136351656632410),(1435,136351925100664),(1436,139104597057717),(1437,16644006008),(1438,1007718),(1439,16912490593),(1440,102266796204086),(1441,5313225305311360581680),(1442,7986897002),(1443,74960116007477667930259518),(1444,138548129783824),(1445,1139544309005459628),(1446,139104529907893),(1447,864774698855833633),(1448,102264782938136),(1449,136351656632432),(1450,102816753819805),(1451,100065759649816),(1452,61578490273863),(1453,1116976276981882958),(1454,9150422813660022513722),(1455,614064203979932779571881672736),(1456,106115489964177),(1457,626466575771405937512113602728),(1458,626455997486016870419141066920),(1459,7895891089862395871265),(1460,564555065922452715532454731809),(1461,139101174341777),(1462,9298275989428407902297),(1463,9298275991627162722397),(1464,1134992874514653262),(1465,1134992875521319005),(1466,1121502421430018193),(1467,9298122867041077305433),(1468,436899747430260768),(1469,74959009202819501461831712),(1470,14362271834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfe31f84850cf1 0x15ba5c0c3910ab1 0x158a5c1c54d024e 0x2c040988551077e) (w 0x2e1e3e8899e970b 0x2e2631c847b0d09 0x2e2e2ae81270af9 0x15da5c6c0df04f1)) (q (w 0x2da65b484eb024e 0x188a5c7c2f71201 0x153431586270c0e 0x4241b980909723) (w 0x25ec3c241098206 0x131c21b849a86e7 0x126e3c28746886f 0x1c94496841b0759))) (q (q (w 0x13042ed4b9394ea 0xd840fe4b958cf6 0x7f64198345064a 0x1a2a192c01b0f69) (w 0x13a41b0cad7165e 0x1924472868295af 0x175c2608670965f 0xe2c012896a972f)) (q (w 0x51c37e4b99844a 0x2e6e1df83dc8dfb 0x2c0432789e915d1 0x213a4fecb5f13fa) (w 0x11e42ef484f828e 0xc5c1c44ae98bae 0x28ba019c0330fba 0x19d23eec5a7170e)))) (q (q (q (w 0x1a225c3c47708f2 0xcfc29b4b9d88fe 0x1f443414b9f8c52 0x223c3154ba18d0e) (w 0x2e1c5ce86769747 0x2e965d08684973b 0x1a7c29a88411065 0x2e742744ba78a72)) (q (w 0x1a0c23b86849753 0x1a0c23f86729757 0x188c23f8628975b 0x135415483d0975f) (w 0x100c17c84010dfe 0x5ac00289b89763 0x1f0422649b98016 0x23d647a85969767))) (q (q (w 0x2ece2308bb30e49 0xe1c1c5830d075d 0x177c4f585d6861b 0x2ed623c83da93d7) (w 0x11e44c781fd07d1 0xa943f841fd8822 0x53c3e24bb79192 0x20ac4804bb9801e)) (q (w 0x5fc445482b8eba 0x2ac1c3822506aa 0xba421687ec82ff 0x117411c85070a02) (w 0xd0c41984a108b6 0x2c5a11cc4790822 0xd1c5b942e98aee 0x10b61f483ed174e))))) (q (q (q (q (w 0xe3c31c8abd0c7d 0x116e2458b9d085a 0x2d7a22ec4790cc1 0x26a2280c763150e) (w 0xe4431c4507955e 0xd1c2be47ed8aba 0x28cc31b488b8a36 0x19cc24286389467)) (q (w 0x15e42428570957b 0x15141c885ce962f 0xfb4400888a96e7 0x14ec1ea86869117) (w 0xe442b843d59116 0x1a8433c488b8a7a 0x2eee0598862974f 0x9845dec0b70239))) (q (q (w 0xa9445e82d6977f 0x27ae4f58544917b 0x1f425e0c4790cfd 0x159437a86f10062) (w 0x1d942ef4bc38a16 0xc42a285e10bba 0x2f1606e81188ecb 0x13ac517893b0569)) (q (w 0x143e05b850e978f 0x29a24b9c0a512e5 0x95c5994a698146 0x75e0ec81d69667) (w 0xaba155c29f0555 0x3452646fd8dfa 0x288e3308a22949b 0xcda029c37700a5)))) (q (q (q (w 0x824504433787c2 0xcce1ef833287c3 0x2aaa21cc3d70871 0x12fc3f04a098272) (w 0x1cf6040873c8fc3 0xd0a466c1e11199 0x13bc3be434389da 0x1e76279879c8efb)) (q (w 0x1db22c2c3d70b09 0x67c537476d896e 0x5e104801694df 0x298224fc4f5093d) (w 0xf5c4724a6189de 0x239623c84a087af 0x123a555c4b91639 0x1d7438d448f89ba))) (q (q (w 0x2c7609f86d68e37 0x29fa526c0111499 0xf7c4a64a7f8062 0x1d6e11d875a87bf) (w 0x18e2247c4e5091d 0x10a43be494d965e 0x1fc42d3893b05d2 0x219a3bec36114d6)) (q (w 0xa4c5b048678166 0x21c400f895c965f 0x14ac1e0851a92bb 0x2f2e0d08a6c9793) (w 0x2a0c36d89c10a15 0x270607380d70e62 0x2762541c78516c5 0x4c42a249d98062)))))) (q (q (q (q (q (w 0x181c3384b638a42 0x8ec5474bcd8ab6 0x2f3e3c483e6951f 0x247e4c2891f12d5) (w 0x23de11188f71731 0xec3ff8a410e5d 0x1cbe05b8119023a 0x187a5ccc4290ca9)) (q (w 0x2abc2e94a5194a2 0x26564ca861e97a3 0x270c44881a11659 0xb9422641a1852e) (w 0x2f4e11d89f8965b 0x173a5eacaaf0bb5 0xf0c2b44a1d943a 0x26b42ef4bd78ba2))) (q (q (w 0x141a4d6c64d144a 0x275a5ecc6e9113a 0x26b434649d78646 0x1f443e749ad8b02) (w 0x9045ec47cf8942 0xa841528a2e97b7 0x2f7e1508a2e97bb 0x2ee25f0c23b0fb9)) (q (w 0x5ac1b980050016 0x1d74245829111fa 0x19120b5c1a3048a 0x23f61be88f10602) (w 0x12825dcc341066d 0x16e635985b90d22 0x9ac5f1c1110385 0x5bc4808221044a)))) (q (q (q (w 0x9040e882d302c2 0x2f9e09d82b097cb 0x10da4ecc9d90ba5 0x195c32a843d08b2) (w 0x71421687f90cba 0x5041b08121113a 0x4fc516813b0ec6 0x1fe60f58152886f)) (q (w 0x18c028827305da 0x6442118061021e 0x2a145e38be080a3 0xc44ec4bc78452) (w 0x10b42dc8ba093b3 0x8a45e3805113b2 0x48421b89ff05a6 0x28b409d814117ca))) (q (q (w 0xf5432d442d827e 0x4fc0a08a2d085a 0x27921eac1210276 0xfbe4a9884107de) (w 0x10b649d82b509d5 0x194a1f7caff07dd 0x197432c865710ca 0x148438885d2886f)) (q (w 0x174a2dcc0310bb6 0x16e44a9c5cf071e 0x1ba422d49d98062 0x174c4dd857488b7) (w 0x116c32e86590c82 0x26ee55785de88b7 0x1f3e25087cf141d 0x174c2908adf0ad1))))) (q (q (q (q (w 0x283e01885e10bb6 0x24ec2d3890309d1 0xa441498a8505d2 0x240e13e889d052a) (w 0x17842e9840b0ad1 0x227427480310b9e 0x141a205c12106c2 0x240c20582a1054a)) (q (w 0x1332205c361113a 0x2f74346865b16de 0x1a34342867f0852 0x102e13e83610816) (w 0x141e31e89ad0d11 0xf561ea8be50815 0x24ec2d3886b0fe1 0x9f4148829314d6))) (q (q (w 0x1d942e9440b86c2 0x10b454247658062 0x8a411d8a370fba 0x102c0e681d105aa) (w 0x10b43ee440b83a2 0x8a41208a85145e 0x1ea416b82d90526 0x1df4542440b8816)) (q (w 0x230c0e88291085b 0x102c12182d905aa 0x1c5436687f08817 0x28dc0e68a2b145a) (w 0x21b4114823b0306 0x102c14a82d505ae 0x2f62205c3d50576 0x1b360e681d10476)))) (q (q (q (w 0x283c21b8a8708b5 0x10de51681d50a0e 0xb5415880a3002d 0x7540e684370486) (w 0x19fc5b78778802f 0x2e943e7865b0d1a 0x1d9413e86e9113a 0xb641148243145a)) (q (w 0x288a00bc01705ae 0x1fc4517893b1066 0x28b436682d50542 0x10de0e681d1002e) (w 0x24ec511838f1065 0x23245db8a85145e 0x73421b886d1572 0x2f6a21bc01703a2))) (q (q (w 0x1ea416b82d9054a 0xf542058017086e 0xf563e78ba4802f 0x102e4d8875b113d) (w 0x10de0f6858d1216 0x10a42e987ef0b99 0xc42ec85db0bc2 0x176c2eb845b8822)) (q (w 0x5c21b80310bbe 0x1acc21b810709d2 0x7f433c4017802e 0x10de08384e883fb) (w 0xb540e881cd17bd 0xa94382450785b2 0x1c564bc865c8d9b 0x12c634184b10d0d))))))) (q (q (q (q (q (q (w 0x196432b87150cb5 0x1d961148715973a 0x226c0ba806100a5 0x143c01a81eb044a) (w 0x14e1bb8a4d016e 0x8940f0816f0859 0x1df2216c8c30446 0xb3c165871500a2)) (q (w 0x10b4114823b0482 0x14605b813b0282 0x2efc06f85010ec9 0x14439789710232) (w 0x20b2028c017016e 0x102a216c2e105de 0x1634028890b03da 0x266c204866080a3))) (q (q (w 0x28bc535899f0fe2 0x5b40f088c302de 0x7b45ce80ab044a 0x5c02882430ffa) (w 0x105420986f880a3 0x13a4028845a8817 0x175a209c051020e 0x1440838413155e)) (q (w 0x55c1e286528827 0x105c26484c70512 0x18242cc848d0832 0x55e14384790cbe) (w 0xa1e3b683c30c89 0x156429886a70ca5 0x10ea144c145028e 0x10a423c85d702ae)))) (q (q (q (w 0x55e23c8671038a 0x194c1e2c3bf0c89 0x55c169827d11de 0x104c23c86790ce2) (w 0x2f520abc051020e 0x55c209c67308f2 0x13a20abc051020e 0x1440838017006a)) (q (w 0x11e4511401782ae 0x10560ab823b002e 0x11e414382890af1 0xa1e14385788513) (w 0x10a423c82890bad 0x2a3415282868513 0x19c4214828905ae 0x5c23c86790bae))) (q (q (w 0x90411d8051082a 0x144083841302ae 0x1604512876c802f 0x196c2c2864c82af) (w 0x213c29c868d0242 0xa1e11d8241145e 0x19fc21481570bbd 0x1a320abc68d0d0a)) (q (w 0x1a1429c83470fe6 0x9f456488ee8513 0x51c32d828905a6 0xa2628386850d1a) (w 0xb5a143c2870d09 0x28bc1528287146e 0x55c144823b0482 0x5e02880170cfe))))) (q (q (q (q (w 0x15142e989190a41 0x55e0b0850280a3 0xa1e15281cd05a5 0xa2608c883b01d1) (w 0xb62209cb430ca9 0x9040ab44158486 0x2f2c0878422882f 0x27fc12089c30342)) (q (w 0x68614b871f069a 0x29943ad810d043d 0x7340e881a71336 0xa5c38f81a1059e) (w 0x2f4c0d341a1802e 0x5c14b81a105ae 0x64440c8b648343 0x1aa42c68887037a))) (q (q (w 0x5c14b81a103da 0xc44ec85de8343 0x1a440e289948833 0x195c29682a313fe) (w 0x4fc5168af5150a 0x5c03c81210282 0x102221dc1a1082e 0x29ac3f88a2f02da)) (q (w 0xb645118901133e 0x1acc20b843b151e 0x10260d0801700f2 0x10ee0a0812115e9) (w 0x10ec2e9885b0ca9 0x50409f8a2d0832 0x106635981a10242 0xb5416c89bd0a49)))) (q (q (q (w 0x1026204858d0832 0x1fc4517878b1519 0x106438384eb0b22 0x8a411d82430482) (w 0x90635980170812 0x10264d484bd133d 0xb6220cc9530bbd 0xcf424a443b83a2)) (q (w 0x223c2e6445b94e2 0x48427480310ba6 0x2c2c2e9448d8342 0x684357848c892b) (w 0x12f64478622891b 0x11e45d144c98242 0x132624681210992 0x132432984790cb5))) (q (q (w 0x51c355448d891a 0x195c1f483ed0f12 0x116a0a3c121091a 0x28bc3f884790822) (w 0x1c1c50f8595151a 0x5c2628147151e 0xe1c0ee8786828f 0xfcc05582430ffa)) (q (w 0x17742eb85d90a8a 0x5b4363445b94f6 0x90c1c4822505fe 0x2abc22d448d8156) (w 0x2e740a3838d073a 0x2f440d0824114f6 0x26ec0d08a7b173a 0x116e0d08b9d14f6)))))) (q (q (q (q (q (w 0x5140bf80791351 0xe7455785450486 0x13265e88017071a 0x1ff40bf80790f09) (w 0x19843498243028a 0x13244dd417f871a 0x4ec2c044c98d5e 0x196c315864d162a)) (q (w 0x22240bf84c908f2 0x9042c681a108b6 0x5fe0908147002e 0x253c3f888890d05) (w 0x89417f816d02de 0x2ac121838900f2 0x1634339867b0d2e 0x123427541a1871a))) (q (q (w 0x2a34517839d08f2 0x2a3c3838a1f0b2a 0x51c1c681a102fe 0x5e00b8241098a) (w 0x2a120a3c0d907bd 0x7ac52d417f909e 0x90601a872e8343 0x9d2121c3f10d45)) (q (w 0x29b20d7c221035e 0xb9421643f18322 0x266c0d7442d85d6 0x14ec5b68710835f) (w 0x1442ed445b8d0e 0x7bc52d40518bbe 0x132620888e4891b 0x2db434b87990abd)))) (q (q (q (w 0x2e741ea839d0d26 0x11441b6830c87ab 0xd5c46881ef0162 0x17ac1eb85f88a03) (w 0x8dc2a045038bd2 0x21942fc45078b16 0x4c429145258bfa 0x165607288ea8a77)) (q (w 0x14962f985250bed 0x158c2ac88650abd 0x14942ccc2370aba 0x17ac4bf85508c13) (w 0x2dec22d83bf0c8a 0x47c04b894d002e 0xfbc283806101ce 0x4a1f7ca2d002e))) (q (q (w 0x4e43f2445b8e22 0x270232fca2d0236 0x17c271865f01be 0x1c444f243ef87de) (w 0x47c02f849f1082 0x6d405680e50452 0xfbe51686b307de 0x197e4e9813513e5)) (q (w 0x39c20681330a81 0x1654090865f0236 0x8dc3c645958242 0xfbc516852507aa) (w 0x2f0a1f7c0170b2a 0x15a450481391486 0xc42f080511002 0xf52028c3ef145a))))) (q (q (q (q (w 0x14962928a2d0b32 0x14600b8a2d00a2 0x16662e481330a89 0x1442cc80310a49) (w 0x146516801707de 0x26c444f81bd0fc5 0x7b42c689931216 0x23344d843ef953a)) (q (w 0x142292c1ed0b1a 0x8dc303405187de 0x176c2eb85450d23 0x1a8e00b80310b92) (w 0x1534353c2851089 0x1aae2f385cd0c5a 0x23aa37cc50713ad 0x1a8c21b47158272))) (q (q (w 0x1572028c6b300a2 0x17dc34385db0d4e 0x1a9e0298050886f 0x66a304c60907a9) (w 0x52c2aa855b0852 0x1a4c5b6869705b6 0x126424b839d072a 0x2e741b083d50c12)) (q (w 0x66e1f780170d4e 0xd8621b888f0d55 0x46432f80871309 0xd8409080b7023a) (w 0x66c02886a3002e 0x1b9411981c680a3 0xd0c15f850d07c6 0x15242a384b7050a)))) (q (q (q (w 0x1a5c34a85550a7e 0xe541cc8b5d16da 0x66c3518051073a 0xc6c1124051802e) (w 0x66e04980a300c2 0x142437884590d35 0x6d439b858b0a16 0x144215fc0930146)) (q (w 0x24c05181b50e6e 0x5c02882bf06c3 0x28c32f811c857f 0x66c36d43d58242) (w 0xe3c049876100a6 0x19220cdc051057e 0x2e7456b42bf8b42 0x1c8c1ea419b8336))) (q (q (w 0x10de055877e87c7 0x66a1f1c12107c5 0x17c3f4419b87de 0x14840e5878087df) (w 0x176c22cc0a307de 0x2ea224bc0310b92 0x1440cd84970dd2 0x2244554497802e)) (q (w 0xf542dc4499844e 0x24c051885507de 0x10fc1a283f8896f 0xb6c0a588330f3a) (w 0x8d419e862d0822 0x11e420886cb087e 0x10a40bc879c846b 0x17d411c84790d96)))))))) (q (q (q (q (q (q (q (w 0x17bc2c485f30bfa 0x2ed42e641798bc6 0xf1424742398bae 0x8e414284e908f2) (w 0x1b2c15e82348473 0xaf605183ee846b 0x11e411a43458a62 0x7f211ac135068a)) (q (w 0x8d411c86170cda 0x2f4109810702f2 0x66c24b84b70882 0x14d20bcc01700a2) (w 0x1a1c15f8135057a 0x14400b81790bee 0x8940b686c882f3 0xc404985db0bae))) (q (q (w 0x7f6055838905fe 0x17ac11ac4790e2d 0x21a211cc5f30bfa 0x5b42868225038e) (w 0x101c363834307ee 0x8cc20882db0296 0x19c41428a30838f 0x71a119c5d70c8a)) (q (w 0xe641ca823307aa 0x2ac1c6838905fe 0x26620e3c38f055e 0xefc214848f07ca) (w 0x124414286450ce2 0x5c0e38ae908f2 0x41c4688239174e 0xe341c782af03fa)))) (q (q (q (w 0x1440cd849702f2 0x8d432441c7802e 0x7f40e386870ce6 0x5e41c6838f055e) (w 0x14600b80510336 0x2c1a0bcc58d1565 0x23920cdc279053a 0x2a320e3c2230452)) (q (w 0x20e40e98a7106d2 0xa7410e81490386 0x9ec08d829f0532 0x39c03080970b5a) (w 0x14c00681970e6e 0x141c303850883fb 0x17c0a442338a82 0x47c08c829f046b))) (q (q (w 0x2b411cc0e504ee 0x8ce0fe823303d6 0x6d439b83ef08b5 0x8ce11980930146) (w 0x28c0da87370db5 0x14c1c78a2d0126 0xb6e1f18594857f 0x14400b82bf0466)) (q (w 0x151411b89ea8467 0xfbc2dc42bf8062 0x8cc2e482bf0146 0x2d7215fc0170062) (w 0x15a21a1c03108b2 0x4b436283d501b6 0xd0c15f81210b32 0xc400b82330b92))))) (q (q (q (q (w 0x5240e981c28467 0x46c0cd829f043a 0x39c03085ad04f6 0x2b4288800d032e) (w 0x7ac11c42bf8cca 0xd8415f87370a22 0x5c01882330bb6 0x7b40bc423380a2)) (q (w 0x2c1a15fc5030473 0x8e20cac19b032a 0xa7c551419b8012 0x9dc0f581508473) (w 0x7b4559434384f2 0xd8657e8666868b 0xe5607280df0a25 0x9f4402439981ce))) (q (q (w 0xf8e25c867a878b 0xf96322828d0af1 0x164a1fcc53b0a8d 0x150222cc6f50986) (w 0x223c2f3445b8d8a 0x124626185ea891f 0xe341c78387055d 0x28c0938546892f)) (q (w 0x48406e811d0ad6 0x2415f44b78076 0x172424884e8857f 0x47c04b86c3057e) (w 0x2bcc49142bf80c2 0x5240e1806503a6 0xa7c14c829d043a 0x65c0cd85ad04f6)))) (q (q (q (w 0x2d420cdc009001a 0x13a45cb85038d22 0x1acc51682bf0336 0x47c361811b0146) (w 0x8cc028801700c2 0x7fc28b835e8337 0x8a424e82c1058a 0xfdc45582250882)) (q (w 0x52c36382df02da 0x11e41f2414b8822 0x7fe00b848f127a 0x17242b584390bd5) (w 0x52e23c814a857f 0x4f41e0869f07d5 0x52c34985790c8a 0xe241a782ff057e))) (q (q (w 0xabc05b811d092e 0x3740ff838d071e 0xec004801701ce 0x66c1198051098a) (w 0x52c07386ae8297 0x10dc2a0414b8336 0x1404063808a8337 0x7bc1ab88d1091a)) (q (w 0x239c05884e9170e 0x52c11986a10a12 0x12ec1a2850a83ff 0x9ea15fc1550b26) (w 0x2f413242df82a2 0x66c221815902ba 0xafc05ec377085a 0x5bc536419b88b2)))))) (q (q (q (q (q (w 0x1fac0418403116a 0xa7457682bf8f9a 0xd0c13d8a650b1a 0x17221a2c01103d6) (w 0x274281435f8922 0x29ec0f7835f038e 0xd14157838f0822 0x29b415f8360838f)) (q (w 0x29942c6829d02de 0x7ac1a188b504f6 0xd1635780b10022 0xa7425c82bf0ce9) (w 0x9ec532858d0ce2 0x2e5c00881eb0686 0x7fc0cd8345038e 0x71e0a58051002e))) (q (q (w 0x17aa0ffc6a10a11 0x297c31a4345964e 0xd8440a838686c3 0x1a8432285790782) (w 0x7fc043807f01c2 0xd860e382330296 0x21c03f84970979 0xd8435081c703fe)) (q (w 0x7fe00b82330296 0x2bb41b0c58d0f99 0x90c22a43e5810e 0x13842088a7b044e) (w 0x1fc04383e5172e 0x71c0ff819b010a 0x14120a5c0170296 0x4cc22d419b8242)))) (q (q (q (w 0x23ac090819b0b16 0x66e0a58121002e 0x37409681330a79 0x71e00483d5096e) (w 0x7fe00b83d50df1 0x90e06887730199 0x4740b7805f150e 0x1fc03d8a43043e)) (q (w 0x1b2c11481ff010a 0x66c0e38121071e 0x1fe23c80170296 0x2f40438a43123d) (w 0x15e20ffc2af10a2 0x17cc284812d1486 0x48416d81ff00fe 0x5c0a5819b038e))) (q (q (w 0x1fc350867280ff 0xf8c341414b8466 0x2e540cb827b03da 0x19ec15f8af88337) (w 0xa6414e827b0b1a 0x1444008834303d6 0x1440a5819b172a 0xf94288405180fe)) (q (w 0x1440a58b9501ce 0x1494344405180fe 0x28c51683d703fa 0x14c39b863d012e) (w 0x1934028801709d2 0x1edc5ce407f80a2 0x1fe0cb807f0297 0x28b4315805f1421))))) (q (q (q (q (w 0x6d40568093023e 0x5bc007419b80a6 0x23743da876b0322 0x1acc5ce80b10342) (w 0x1fc2b2819b09d2 0x26ec03fc0510cd6 0x9fc205419b80a2 0x686161843f0502)) (q (w 0x6820e3c0610d85 0x8c452b41a18062 0xc2c18341fd8736 0x2ac0a1838900e6) (w 0x14e402281fd0ac2 0x168c0d081c50396 0xcf433b86690c26 0x17ec1f6838d0c56))) (q (q (w 0xeec1de833d002e 0x18ac1ee83c10b02 0x1fc2ef819b0d66 0x2ae028864d0d0a) (w 0x16429c81cb0341 0xf741de83bb0156 0x168c326862b067a 0x19dc34286690c26)) (q (w 0x1fc2ef80170bf6 0x2b0c2ef40ab80a2 0x9920cdc05100fe 0x22c0b7820b018e) (w 0xd5c24688d1044e 0x66c5d480b103de 0x177c01880ab0aca 0x1fe028801700fe)))) (q (q (q (w 0x1fe03f80511675 0x3742c08b150c55 0x144342807f0c9a 0x2ac07285648157) (w 0x2e72063c07f00a2 0x21c0428aaf147a 0x177c03f80ab0aca 0x159203fc051018e)) (q (w 0x2cda055c0e501ce 0x1fe028807f018e 0x14e45218a090ac9 0x48409681350b02) (w 0x5c02885fb00fe 0x1fe09b86c480a3 0xd74179836313a9 0x24441a140c792d6))) (q (q (w 0x686044881c8337 0x291205ec0bd0db5 0x4cc28c41fd810a 0x4b41ca41ff826a) (w 0x148a10fc40d01ce 0x8c6586856b0256 0x9a2119c107155d 0xb4a13fc2c10d4a)) (q (w 0x10444a8428184da 0xb6e001895c857f 0x1152185c19704f5 0x9920f7c1ef06ae) (w 0xb841c243439252 0x252c2d442e185ca 0x218a1b1c5c70a3e 0x2941f74395816a))))))) (q (q (q (q (q (q (w 0xeee05788d48737 0x12ac0c5879f089d 0x58c12d875c877b 0xdc4229425b82d2) (w 0x39c288437186ca 0x26453f43d581ca 0xb94008896287af 0xa1447743e385ce)) (q (w 0x1514092856887cb 0x102e23e85be87ef 0xc7a206c77b0b55 0x6c1c44327864e) (w 0x11f43ed401f803e 0x18ac23c8622885b 0x15444f4885c886f 0x17ca229c6410bd6))) (q (q (w 0xc1a22dc5ab090e 0x2dc3618389003e 0x123e24387da891b 0x149a248c94b0a59) (w 0x125e30f85e7026a 0x17b432b83e50ca9 0x14ac09a85ea87cb 0xfae3b783ea896f)) (q (w 0xfaa25ec0310da5 0xf7a281c33f026a 0x4942b9450781ae 0x1dbc41b450d8aa2) (w 0x14ae52a82d48a2f 0x14e65ab813308b5 0xfa229fc96f0bd5 0x206c34345498ede)))) (q (q (q (w 0x1dbc59f83e88aab 0x162612787f48ac3 0x2582205c40b0cfd 0x36c37a4595816a) (w 0x148408c8759121a 0x4842cc8135014a 0x10dc55745a18b92 0x1dbc0188806886f)) (q (w 0x16e62438a908b47 0x178e17882f3079d 0x14b22f7c76f13cd 0x7fe0ff8553025e) (w 0x182630f83df0ca9 0x16d2119c2670465 0x1dbc3e94613890e 0x2afc2fb4617890e))) (q (q (w 0x19b63b787aa8cd3 0x19fe13488df0995 0x1a4e3b7874d0465 0x102e5a988ef0815) (w 0x123418380f11285 0x102c183c0b70712 0x178c1e982850772 0x11e42f9440b8d26)) (q (w 0x102e349840b0bf6 0x1dbc3a680170d75 0x7ca205c40b0d26 0x1dbc11941f386ae) (w 0x19ec0a3857c8467 0x188c24385b0828f 0x19c424385be8d27 0x116e142845a8d2b))))) (q (q (q (q (w 0x99c08387bd0f41 0xd941e782f90816 0xc1c22d85e31026 0x8ce2f183d30466) (w 0x17da22dca990f41 0x8ce11984ed09e2 0x1b3406a84290fe1 0x131c13e82d504aa)) (q (w 0x162422d84570996 0xee41e985e30276 0x102c1198267020e 0x113c12781f281ab) (w 0x8ce41e84ab089a 0x102e33984870b81 0x131e12a87a30e55 0x2b92278c4870a3d))) (q (q (w 0x171a06ac0d509de 0x19e40188307104e 0x178c32e8b3f0ede 0x354133810707a6) (w 0x1a5e5cc865681ab 0x1a5c45d83db0ab9 0x1952266c76f099a 0x46234dc65711de)) (q (w 0x41c09b876f1042 0x16c0a9469f84ce 0x115c08b844f00ae 0x12dc33f84cb01ae) (w 0x190414283e90242 0x1f041ab869f0bd6 0x41c2c6882f069e 0xebc376838d04ce)))) (q (q (q (w 0x178c1e983b90ede 0x153225bc0d506d6 0x1bb430f85e7101e 0x7bc5df467f8ede) (w 0x1f5409081ff0a72 0xc41dc8285099a 0x1dbc2c683a7071a 0x14e402a8bbc899b)) (q (w 0xc742a4859d0242 0x13342fa85f70cd2 0xe9c33f86ed07ca 0x41c06a838d096e) (w 0x19021f2c3b904ce 0xf942a885eb101e 0xe9c376838d0772 0xf963b780d5096e))) (q (q (w 0x2dc36180f10239 0x2942838118896f 0x5fc20944cd875e 0xb5c16a81c504aa) (w 0x5fe32b869b04fa 0x5fa209c1d10e55 0x187c09d84cd0b12 0x5c3a2417f8caa)) (q (w 0xee40bf44cd8ede 0x178c1e9864106d6 0x163c440887082ff 0xd3c43845078ede) (w 0x1dbc1ef83b30b36 0x37406d8b470a0e 0x2c74052811901ae 0xebc3b78145002e)))))) (q (q (q (q (q (w 0xf4c08380310772 0x5fc277836b0bc6 0x51613383e501aa 0x149c5ba884f14e1) (w 0x16242a685610262 0x75c5ba80768a0f 0x15742a481310a6a 0x13bc40d85890276)) (q (w 0xca41dc85070ede 0x178c1e9838d065e 0xe9c0bf836b079e 0x1de1f280d5028a) (w 0x51630e833d0c91 0x19120bfc2530875 0xee42aa41d78c26 0xe3459f876f0c5a))) (q (q (w 0xf9624385c68653 0x35403b83290cb9 0xe1c05b896280ef 0x1dbc1d940d58776) (w 0xece5e086708653 0x2c12054c3030151 0x10ee3a28743025a 0xe22283c76f1641)) (q (w 0x123405b80e91606 0x19044f483e8891b 0x22ec2a645558ede 0x2a443f383b28ac3) (w 0xee4229876f0772 0x2c543a243b38ea2 0x20da229cb53160a 0x1dbc32a857514ee)))) (q (q (q (w 0x15cc09686408b3b 0x10e42b746138bd6 0x2cc221cc61f0c3a 0x22141e882f1091a) (w 0x1abc03b80310b1a 0x1dbc1dd875104ce 0x14fe29f85548adf 0x10de3b78751086d)) (q (w 0xc4436287530dc5 0x2a4435d8307047a 0xecc09b80a50712 0x1d443578031086e) (w 0x163406a834f0ade 0x1dbc5bd40d584ce 0xc1e5bc8640847b 0xece046809f019d))) (q (q (w 0x19aa21bc2f1119d 0x2e4453445d88ba 0x17ac09685728adf 0x1234219844e8cd3) (w 0x1c9423083bb0b1a 0x1dc06a8267086e 0x113c1ab87128867 0x21e44c0858d13da)) (q (w 0x2a6439282670866 0x1dc06a8461094e 0x13e427e85f681ab 0x7fc1fc85ec8867) (w 0x123624385b687f3 0x22142278ad312e9 0x5c13383bb0b1a 0x1dc06a876f0e9e))))) (q (q (q (q (w 0x264c0f9844c8ce3 0x23d446c467f8b1a 0x1dc06a86710552 0xa2405287ae8ce3) (w 0x15542298a908d37 0x10e434d8121027e 0x1d3c00b8813069e 0x99c35780310772)) (q (w 0xeec338846909a2 0x10dc3b7807701aa 0xc4407b80ce8873 0x1ebc05288830232) (w 0x35443c83cd0276 0x1dc21c846909a2 0x5a188c6710806 0x35418884398e9e))) (q (q (w 0x163411943118ede 0x99c06a831108c2 0x2c642f340d580ee 0x1d4421d83e88467) (w 0xc43ed43118ede 0x198a21dc6550c3e 0x14fa229c6210fb6 0x14fe32186410742)) (q (w 0x15f22aac3b90b39 0x8cc1ed85f7025a 0xfa2338c76f07d2 0x15ea119c76f0466) (w 0xed2146c5f5051a 0x152409086c501ae 0x8cc146876f063a 0xee42aa86710622)))) (q (q (q (w 0xebc3a8838d0062 0x130c06a836b086e 0x190443985728467 0xe341dc82330bd6) (w 0x194a119c76f01aa 0x1d4432d843b08f2 0xf6c2b085e6851b 0x114c1f483a1169e)) (q (w 0x2d4a188c76f071a 0xed63b787011036 0xee425b8261179d 0xed428087510ede) (w 0x9863a8838d0772 0xc44130845d0741 0x1d4406a80310772 0x130c03b8233079a))) (q (q (w 0x8cc1e6853f051a 0x35403b83b90ea2 0x1d3c266843a8467 0xed427442618466) (w 0x1dbc3a784c30062 0xe341dc874f002e 0x1dbc130823301aa 0x2cd41ed864884c3)) (q (w 0x193432084f5002e 0x99c01886af0ede 0x8ce130861d0466 0x9863b78b8307d1) (w 0xfa41f3833d1715 0x189a130c76f04c2 0x51e13084f9028e 0x9142c68bb31475))))))))) (q (q (q (q (q (q (q (q (w 0x9862308b390cfe 0xe341dc81470b39 0x51e06a8233074e 0x15cc09386ef07d1) (w 0x154432083b9071a 0x3541198147074e 0x8942da428d8ede 0x19142c684871766)) (q (w 0xf6c12a8a750302 0x2ce415386491356 0x51c30e8641051a 0x3541b5803112ea) (w 0x1abc03b823308c2 0x21d4331414784ce 0x21e432186210eae 0x99c1dc86af028e))) (q (q (w 0x35411983a300ee 0x76439540778ede 0xbb417783ce81ab 0x1dc52683e2828f) (w 0x10a03bc37704ce 0x6443c2418180c2 0x2b8c13c823383d2 0x23a212ac0f10202)) (q (w 0x1dbc4fe428d9132 0x9e411982768623 0x176421685a88467 0x1040708150876b) (w 0x2a421f3c6a9117e 0x123c2db43e98d76 0x194a21dc6550ca6 0x95416b4453891a)))) (q (q (q (w 0x1176504854084ab 0x9d20c0c0df0301 0xa3436080e102a2 0x1a5c32e40e19132) (w 0x176433685e0851b 0x27da246c3b90b9a 0x2ec1f444cd81be 0x38407d81010a4a)) (q (w 0xd3c2468a19099a 0x1dc1e98ab7105e 0x19021f4c58d0f8e 0x19343228411107e) (w 0x187432786470c92 0x1ac424743e987d2 0x27ca246c4ed0b52 0xee425b85a10bde))) (q (q (w 0x17642e4848d03de 0x17842ed84ed0b9a 0x7444d4448d8ba6 0x4ec2c4828705b2) (w 0x16a424387db006a 0x40450f44b789da 0x207c14389a9144e 0x175c24684b7048a)) (q (w 0x17342ec85e10bb6 0x65c0a8448d8b1a 0x6060cb8180896f 0x404360897105bd) (w 0x37c26680e10302 0x60624383da8203 0xf3c19783270201 0x1dc246858d0f8e))))) (q (q (q (q (w 0x9ea080c3d307d2 0xf9c07d82df896e 0xb5a07dc1ed122a 0x268412a432781e2) (w 0x95614a80e1144e 0x6060f381810b69 0x19040c081ef01f5 0x190c55b83d304aa)) (q (w 0x250432286490c3a 0xfa403b81010ba2 0xdac40940fb8b1a 0x2b9432e410186ca) (w 0xf742ed4181967e 0x176424785d683df 0x17342e886990dd6 0x25aa12ac0770b52))) (q (q (w 0x258c1d78003013e 0x1634080887b1026 0x176418e86af0772 0x10dc03b85cd0ba2) (w 0x13d41da409f8ede 0xd43eb43b58bbe 0x17442e9809f076a 0x3ec12a80770b9a)) (q (w 0x27c13080fa813f 0x1dbc540409f84aa 0x1dbc59d84e884ab 0x18ac380825484c3) (w 0x17d21dac61f15ee 0x10ea1e7c57b025a 0x1f6c56c43e78ea2 0xc1c35d875107ce)))) (q (q (q (w 0x1f6c1e783e6860f 0xc1c30986bb0ea2 0x17da183c3b9076a 0x1cec1ee85c1056e) (w 0xc1c3a080bb0242 0x1902183c09f0772 0x133407043b58876 0x27c07d8307053e)) (q (w 0xc1e5c8861e81c3 0xed21f3c9e9093d 0xd341148307047a 0x204c22581c90366) (w 0x2c7211ec74f075e 0x8f21dac13f0f5a 0xa5c1da87af0242 0x4044ba858d112e))) (q (q (w 0x27c07082970772 0x23d44cb423d81f6 0x15421dac2970b2e 0x2dea1f4c55b097e) (w 0x8f221dc76f0e9e 0x27c0708957086e 0x7240d9834c847b 0xebc409844b006a)) (q (w 0x16341da8885086e 0x3ec070809f047a 0x123409f80ba891b 0x255c04f823d01c2) (w 0x47a070c09f01c2 0x228a11ac119046a 0x1f0411a423d8306 0x11344bb845b074e)))))) (q (q (q (q (q (w 0x118404f858d110a 0x8d607d80e1086e 0x116a246c9890935 0x1c7c19688ad086e) (w 0x27c11a829714f2 0x8d607d80e108c2 0x3040a980e30205 0x7c44c080a9017e)) (q (w 0x16340d58747077a 0x22b425388c50b2e 0xf34230829f0e3e 0x2fe14f871f10f2) (w 0x2f2c47a83271121 0x23143e580bf049e 0xa7c460871f10f2 0x118411a83cd0796))) (q (q (w 0x27e07d809f01c2 0x4b42e683b903dd 0x1dc2b485c90ba6 0x13dc2b78050817f) (w 0x3063b785df0b92 0x3041d2859907b9 0x2fc43c85d30bb6 0x1dc1dc85d50b9a)) (q (w 0x1f9a05fc09f01f6 0x1aa2060c76f097e 0x2f4070c8bf0082 0x16343f5891509a2) (w 0x27c05f81ed06ee 0xd5c04e896a817b 0x27c05e80030a02 0x27421c809e813b)))) (q (q (q (w 0x163445c409d8ede 0xc7435784610772 0x2742e685d10bb2 0x2f63b7807701f6) (w 0x27405e858d1321 0x183204ec0fb013e 0x179415b84f7085a 0x3400887cd0e06)) (q (w 0x185417382e5000e 0xebc0618802813f 0xbac170873907a2 0x118404f82ed05de) (w 0x17fc2e58147089a 0x27417382e50c06 0x40443f407780ee 0x1a2204ec0771026))) (q (q (w 0x171204fc47d0906 0x27e04f85c308ee 0x117a05ec76f07d9 0x1dbc1be40bf8ede) (w 0x3ee3b7837e81c7 0xeda080c76f06f5 0x1dbc19a41478ede 0x7be3b787108357)) (q (w 0x210a11ac76f0fa1 0x1dbc43043278ede 0xdee3b7898e866b 0x2d7a1bec76f10e5) (w 0x1dbc47e437f8ede 0x5e3b78016876f 0x1a0a028c76f00a1 0xb9c59643bd89f2))))) (q (q (q (q (w 0xfb61e1851687a3 0xfb2216c09901c5 0xa2c2eb43ed863a 0x15419b428b8af2) (w 0xc041a880fa866f 0x3061e180c08873 0xd3414b824f1165 0x93c0c8859088bf)) (q (w 0x18fc1a6897d08be 0x93c38f83f0891f 0xd3414b897d08be 0x6e00d82da87e3) (w 0x177216dc3bf0c95 0xb6c1f5445f897a 0x126e1098a7c85b7 0x12aa268c3bf0bdd))) (q (q (w 0xd72274c23f0e7e 0x92456a44f786ce 0x245411288ab0386 0x140600180b902ea) (w 0x70c038821b0065 0x92c4cf8193008e 0x126c2e18501047e 0x20a425740338cce)) (q (w 0x140603c899e80e3 0x894111871b040e 0x149624d85c3048a 0x137421f833d0c51) (w 0x17e41cb840f0cb2 0x267221fc49b0b86 0x17e410888a9017e 0x157c32c849b0b86)))) (q (q (q (w 0x2fe1c682ad074e 0x12a405f850111f5 0x91415683a3083a 0x2fe24d85c30bf2) (w 0x1e41a68157133d 0x27b21d1c49b0b86 0x2c44d183a3139e 0xe5c41e82450c22)) (q (w 0x14921cbc49b0b86 0x170c122822502de 0x170c41e83970936 0x71421f43978936) (w 0x20f41cb82111152 0xab424d85c30bf2 0xab405b8224872f 0x9141cb80bf02de))) (q (q (w 0x2fe24d85c30bf2 0x170c26e80170bf1 0x2fe34180bf0936 0xab21cbc0b10a15) (w 0xe8e24d85c3016e 0x5d44b581a1018d 0x170c15683a3044a 0x2e41cb41a18936)) (q (w 0x85c24c896a872f 0x8fc0fc80030432 0xab424d85c30342 0x89c1cb82ac8747) (w 0x10721cbc49b0b86 0x21c361443f9302 0x53c156896b0382 0xe8c1cb81750436))))))) (q (q (q (q (q (q (w 0x126c2e181a10c22 0x108c02e8536872f 0x1a0c16281c50396 0x64414e89490a16) (w 0x8a427284dd072e 0x4cc124823f133e 0x170c0d0824b0abe 0xe5e05f86590936)) (q (w 0xcac10d83130691 0x11c01981c3035a 0x7140e5853700b2 0x139426e8683058a) (w 0x92c2af81330452 0xe5c0c980bf0cb2 0x684124823f133e 0xf14156849b0b86))) (q (q (w 0x92c2af822909ca 0x196424d85c30342 0x1945cf4047817e 0x14dc0e7803280b3) (w 0xab432c833b00b2 0x684124823f133e 0xb6a019c49b0b86 0x2fc32c813309ba)) (q (w 0x92c2af80470d16 0xcc24d85c30342 0x72c341403380c2 0x64e0f58a4880b3) (w 0x142c02e80590a6d 0x177413e81910326 0x1d9c25e82c10afe 0x8a427284dd058a)))) (q (q (q (w 0x4cc124823f133e 0x170c0d0824b0abe 0x1a2c05f86590936 0xf12019c033008e) (w 0x8a405f865909ca 0x170c0d0824b0abe 0x108c2ee40598936 0x137416284bd038a)) (q (w 0x157c099822909ca 0x126c2e181a10496 0x11c34580bf0cb2 0x117a019c0590066) (w 0x11c34580330322 0x8fc4cf822909ba 0x92c2af81330492 0x196424d85c30342))) (q (q (w 0x462019cb9d017e 0x217a023c0df0272 0x2ec2ee40598242 0x1f40fc405d8062) (w 0x4fc08c40bf840a 0x6b61c885488343 0x53a102c68f0a45 0x894111817503d6)) (q (w 0x64e14d8192829f 0x17b2160c95b0385 0x20d42fb42db877e 0x17ac2fa85f3063a) (w 0x92411143138bce 0xcee18e85f48657 0x81602a805f0409 0x2ea1a4c3df0bcd))))) (q (q (q (q (w 0x2bc2c543978482 0xc4c2f483a3816a 0x57c0bb43c58616 0x181a0bbc95912b6) (w 0x2942a385fb081a 0x2dc2f685f70be6 0x17aa211c3130bd2 0x9f42f6842b05b6)) (q (w 0xe5c08680b50b5a 0x17242f283130bd2 0x108c5d985fd0062 0x22542c685f70bea) (w 0x16541cb810d006a 0x2dc01885c90bca 0x17a21cbc3130bd2 0xc42e4831300a6))) (q (q (w 0x1cec19d85ea8627 0x148c19f81ab0626 0x47c02a873b00be 0x276c1cb83130bda) (w 0x179c2fa80310b92 0x179c10285ec8627 0x47a102c5eb0bea 0xc42e48205078a)) (q (w 0x35c1a442058626 0x17ac06f856b0782 0x17b401885c9040a 0x12ec54842058bea) (w 0xcee10484d68627 0x19da1a4c31d12d9 0xc740a343978602 0x195c27d85ec828f)))) (q (q (q (w 0x26447843c58866 0x6ae02a81aa8847 0x402206c9170819 0x21fc1ac410186a2) (w 0x44009435988d6 0x39c0ca442b801a 0x117e21e863e8867 0x105615784151589)) (q (w 0x94c2a781270c61 0x2ac42f4446b8ae2 0x153c0ea84148933 0x48437e8571024e) (w 0x2d542b844158c62 0x9342a78631024e 0x1054090829105aa 0xb6414a846a8937))) (q (q (w 0x126c2c881d905ae 0x105609084151542 0x1b742b8446b8932 0x105620a85e908d6) (w 0x15c2235c29504f1 0x4ac5b385e91572 0x10542948631026a 0x1294106825c882b)) (q (w 0x41604681048933 0xfaa24dc20911fd 0x93c59144bb868e 0x13ee5738a90897b) (w 0x2a44280c4bf0c5d 0x14fe22b849e8a4b 0xd6a2aac27d0f91 0x13e43184561810e)))))) (q (q (q (q (q (w 0x18f436a82b48ad7 0x153c2cb845708da 0x164422f8631027e 0x7140e8870f039a) (w 0x14a41a3863704ce 0x12ea1a3c6310282 0x117e2b584150792 0x18f41da84570569)) (q (w 0x8a422f863f091e 0x153c09d857105a6 0x18c40a08529027e 0x16cc22080bb068e) (w 0x2aa431f42b5958a 0x271c317445f852e 0x289c11980d70c36 0xb4c11486070c7a))) (q (q (w 0x15c42a7863108be 0x2ec1a3813b027e 0x18d431b86330b66 0x14921a3cac50c76) (w 0xad4548445f89f2 0x12fc573863b0ad6 0x18c215ac6370c5e 0xad4220834708be)) (q (w 0x29b215ac63715ce 0x165c1038515144e 0x2b0447743478322 0xa5c14a863f0ae2) (w 0x2b1431b82b504fa 0xfee0b283fa856b 0xad42f883c509f5 0xad631c86370a02)))) (q (q (q (w 0xae222fc22d0fb1 0x7f41ad42b9897e 0x1582247c27708aa 0x2ec2d4436586ca) (w 0x60c0ce44fb8062 0x145a0cec2d705aa 0xf0c1ef45018782 0x149648981188a2f)) (q (w 0x66a2b0c7bb0789 0x15ae0ba860f07aa 0x15ac14c829d0fe1 0x824111456b82de) (w 0x5bc332899b0fe2 0x16760ba83d48b2b 0x12c42d0cbad1521 0x189c19c86488963))) (q (q (w 0x14c08f863900aa 0x16743db867b0962 0x1654149819f078a 0x66a19cc56b0ce6) (w 0xf5419c81750c1e 0x277c33d433982ea 0x139427181dd0ce6 0x14c31c864906a2)) (q (w 0x89c19c87b50d06 0x1d3c00b44b18672 0x165619c88230ad7 0x1a0c33d84b90b41) (w 0x16541e284b10f6a 0xf8428a43398672 0x14441ea830a8963 0xc2e19c80ad0166))))) (q (q (q (q (w 0x192225cc3390432 0x157431c83930202 0x1a1404b80a3016e 0x7b45d586830672) (w 0x1ddc1b041018616 0xd860cb889f0617 0x2a5a2cac19710cd 0x167625c83390c1e)) (q (w 0x65451f82111241 0x199410e816f04e6 0x1edc08084b90672 0x16740cb800107aa) (w 0xe344788648832b 0x68c3f88187095e 0x8840e181e104f2 0x18e43db8683032a))) (q (q (w 0x25c05b83d500c2 0x408084b90672 0xb62080c59d032e 0x5ae12284ff02d6) (w 0x10b20cac0ad1169 0xf642a243398726 0x11fc01943d58ba6 0x10b618a841c87b3)) (q (w 0xd2a25cc38f0a91 0xbc4054434b8286 0x167609988a48153 0x4ec3eb876b0339) (w 0x168606f829f04f2 0x6722d9c29f1719 0x21222f8c2d50402 0xdac4ba45f7853e)))) (q (q (q (w 0x18de1c688a48c27 0x1074179831514b1 0x193e0f081ed14c6 0x164c1a888e311e1) (w 0x86404b81dd0902 0x21440f681eb0a16 0x186a336c1ed15da 0x18a431286231396)) (q (w 0x19c61568aed0c3a 0x70a33fc4810065 0x2a42342c9a514ba 0x19fc548468f95da) (w 0x17a659285e88d2f 0x195a336c0b30cd9 0x444342469b8fda 0x8640f081eb02d6))) (q (q (w 0x1a16336800d043a 0x3434282970b59 0x1a16336800101ce 0x74c53185b30291) (w 0x66c0d18785030e 0x65c03085050386 0x8640f081ed0d0a 0x28c0068001043a)) (q (w 0x12b2342c66d01ce 0x100c17d83ff075a 0x2dc10c868505ea 0x23c430e43ad8146) (w 0x61c32743b7876e 0x7b453180610386 0x65c10e821903c2 0x13dc25541878cda)))))))) (q (q (q (q (q (q (q (w 0x25a432b44ad91c2 0x1c6c112461d8f12 0x7840f687850492 0x7544a2464f875a) (w 0x9144bd8afa8cdb 0x8f448046858916 0xd44555423d82f6 0x5f43b58a6c8d3f)) (q (w 0x1a8e5b985488d43 0x29c41fd843d0c59 0x7140e881cd059a 0x113221ec6250c4e) (w 0x118411983650b1a 0xfc44be8035159a 0x814109834d052e 0x2dc41f54233856e))) (q (q (w 0x188426f843d0466 0x4ec09080310b9a 0x2a7c30f81410f12 0x8ce15b82050426) (w 0x1e241198b5b0179 0x187c0a0812109be 0x8141098a9f027e 0xa5c0b54233856e)) (q (w 0x23bc2e0416b89fe 0x8ce11985b0887b 0x18c0e088b50b1d 0x89c0ee86708383) (w 0x3942c781750f6a 0x173402981c1023e 0x173439b82330062 0xe4c1db41c18062)))) (q (q (q (w 0x139413d83ad0c56 0x153404b80530c36 0x39c3db86290146 0x163c01885cd032e) (w 0x8cc0e080b3015a 0x18b450086248383 0xb4c083827d0c4e 0x81c1b981cd00f2)) (q (w 0x88c51d816f08ae 0x5c122848b044a 0xede10e8be28467 0x1f1449084571401) (w 0x9f40cf8625076e 0xb6416981070c5a 0x5c12281cd00f2 0x2a421dbc6270466))) (q (q (w 0x119408383d90382 0x24843118a7108da 0xedc00b824502de 0x81c21684a887b3) (w 0x7444d2820789d2 0x2042ff82450eba 0x2f9a216c0170f8a 0xbdc5c7858d1766)) (q (w 0xf6421682d905a6 0x8cc00b8245076e 0xede23088f48467 0x8cc1ecc4f90c3d) (w 0x11b459c42338c4e 0x91403c8a71085b 0x1f1418a882888db 0xc560f28abb097a))))) (q (q (q (q (w 0x8ee11d82f705a9 0x11b217bca19002d 0x187c27c8017144e 0x11b611982970202) (w 0x5bc0ba875b137d 0x1d74461864f0442 0x8cc23682f7048a 0xbde1d682248467)) (q (w 0xc92236c2450f8a 0x2624393401d803a 0x1edc0cf86a1064b 0x12f6104817d03da) (w 0x5440aa82e50f99 0x13fe354873d09d3 0x88c11384bd117d 0x5944f744bd83da))) (q (q (w 0xbde17b82208c37 0x189627184db1569 0x15be17e88ad0add 0x5cc314c24905ed) (w 0x8342c687ea82e7 0xd84111464f95da 0xd8657686a90c9e 0xd861b08299156d)) (q (w 0x5bc535829d156d 0x193e1b08aed113e 0x24a40e181a314d5 0x3942cd801d02ea) (w 0x2bb4137864f01ce 0x16543db401d86c2 0x1834576801d097a 0x5bc43387b4803b)))) (q (q (q (w 0xd84306819114d6 0x2bb400e86a901c2 0x38607084fe803b 0x2aca185c30b15d9) (w 0x9bc01e858d0d86 0x88c185800901c2 0xf65768021113e 0x8401e87310f6d)) (q (w 0x8600e84bf15da 0x2bb43db80b30e61 0x29b201ec01d097e 0x20c42f5430b864a) (w 0x138c26d857307d2 0x7425f8297053e 0xc2c123827d0452 0x2cc0708209033e))) (q (q (w 0x2adc0108aed007a 0x225c3a38264807b 0x1ccc14e89aa81c3 0x5c07043258d52) (w 0x1634559874706a6 0x5f455b80e5064a 0x8401e87b5097a 0x2bb426d801d097e)) (q (w 0x761518b4c802f 0x8629084c10a65 0xf3a00bc0170d5d 0x190201ec669097e) (w 0x17dc01e40e195e2 0x672192c0e10d5e 0xa5c0e4871f104a 0x2adc3578121064a)))))) (q (q (q (q (q (w 0x166c25986f0833b 0xd4e230844c864b 0xf1a1b0c0db0e29 0x13e425d43cf826e) (w 0x13fe17089548977 0x7022cac9c70381 0x13d4028464f90ae 0x19a6170881289eb)) (q (w 0x702338c2e113d9 0x28a40e046a18e32 0xda61b481c08d4b 0x702353ca4b0381) (w 0x120418946a99256 0x95623d82548627 0x702240c48101c5 0x13cc250446388c6))) (q (q (w 0x276170809c8943 0x141a1b8c371091d 0x128c1ac448f878a 0x9fe018827e86b3) (w 0xb0e15d83c50585 0x2a227ac48b09e9 0x13cc26440a985ea 0x132611f88b085eb)) (q (w 0xd62247c205091d 0x2ddc452435988c2 0x966050825889e7 0x1d1a283cae10cb9) (w 0x2c7c2fa46ab8b1a 0x243c1f4822b0beb 0x136c13b827d052e 0x2adc0ce801709c6)))) (q (q (q (w 0x5e607281788457 0x166a363caed06ee 0x1b1c11546c9897e 0x9f455a85f48457) (w 0x138c26d82770342 0x2cec00b890f033a 0x8ac5768ab70d56 0x3943648730833b)) (q (w 0x11441b284d68d8f 0x8b429f8ab715da 0x4fc07085f5071e 0x67413786c7136a) (w 0x243c115837709c2 0x65c3558b3b002e 0x1b220cecaed156e 0x67404d898b0142))) (q (q (w 0x9ea04dc22b032e 0xddc04d8aed02f2 0x5e63558b3a8137 0x183204dc09b0d5d) (w 0x243a0cec603097e 0x1e42115c017045a 0x8ac58784e109b6 0x16342278457167a)) (q (w 0x1cc413b422b95da 0x17d455b86af052e 0xf9c070453f8456 0x122c27086cf08ae) (w 0xfa411786af052e 0x1b260318b1c87cf 0x26c15a853f07ce 0x17d40e48017121e))))) (q (q (q (q (w 0xf9e3578ab70456 0x1b242cd858d03f9 0x2bb400b809b056a 0x72414b82770082) (w 0x2c3a04dcab70d5e 0xfa411780e1179a 0x243c1f384bf0136 0x5e400b822b0bea)) (q (w 0x10d204dcaed156e 0x1dc269417980f2 0x8ae20184010cce 0x5e00b81ed0d5d) (w 0x2a0a117c2a311e5 0x4221f3c2970e3e 0x91403c44d3806e 0x91411e453f8ad6))) (q (q (w 0x2a1211ec1610ad6 0x1a142b546c98992 0x8f6547823d0d0b 0x8940bd853f0d91) (w 0x1b262b58245016e 0x2784153816f06e5 0x88c11286c91152 0x15ac122848b016e)) (q (w 0xdce27c81810c62 0xb642b0823d0cb9 0x15865d98224847b 0x9142c68b93082d) (w 0x10b434246c98ad6 0x197429f813f0d92 0xdcc1bb823d0ad6 0x13b427c856b048a)))) (q (q (q (w 0x14fc0bd81ae847b 0xbdc32e834d052e 0x25ec27c84ed047a 0x5ee2b582450916) (w 0x163420b816f0ac1 0x15ac12280790d0a 0x8f60b084c8835f 0x4041b9c56b035e)) (q (w 0x1a120bdc18102f6 0x15ac50988a90522 0x27841a681ae8993 0xbda0d7c56b048a) (w 0x9140d78373036e 0x105c10341af8ad6 0x1f140d782451056 0x22a2103c56b08da))) (q (q (w 0x29044d08373934e 0x11b4122848b12f6 0x105e2b58207062a 0xdce2b5846d06e5) (w 0xdca236c1cd142d 0x110c23682d90222 0x2041038315082e 0x15ac12287c5044a)) (q (w 0x15ac1228aa68223 0x144451a8512840f 0x48410386f30de2 0x1a1414388c30dee) (w 0x15ac1228233062a 0x4440ba816f035e 0x8444e242078b1a 0x4441038a3f1242))))))) (q (q (q (q (w 0x4462b58245035e 0x2dc1118a210449 0x444000856b048a 0x8cc58a8630840f) (w 0x121458a86528423 0x84655e82330422 0x84458b813b10bd 0x846103811116fa)) (q (w 0x19742e985a30c81 0x176435a85d6862b 0x2a4401885d10b9e 0x81c10883150f12) (w 0x8cc0d7817b020e 0x9cc16684c882f7 0x1cdc0cb818702de 0x5ac12282f7035e))) (q (q (w 0x5ec08880e70ad6 0x15ac122866c82d7 0x8ec4d2416b82d6 0x48416c81b70f8a) (w 0x914245897b02d6 0x444004800d0ad6 0x5ae2cc85d28223 0x5ee2a282370bbd)) (q (w 0x2a420c3c28504d1 0x51c32a41af88fa 0x14c20a3c6410c3e 0x7c422a41b789e2) (w 0xfc171420786ae 0x195414682b8807f 0x19e2108c6410c3e 0x6a43c2423387ca)))) (q (q (q (w 0x8ee3a38acd0f7e 0x17cc2fd80c90a8d 0xdb423a40c98bda 0x16a424385d6848b) (w 0x2b340d487be84d3 0x9ce5cd85d08353 0x17820a1c1430765 0xa0e1418569051e)) (q (w 0xc5632184bf0cc5 0x26c55b844b0f49 0xf4312437395da 0x9f414b829f0bea) (w 0x26c0f6890f156e 0x17d21d9c6af15da 0x2adc114822d02f2 0x2bb404d81ed121e))) (q (w 0xecc26c82150d5e 0x138c187874b1676 0x7b448781dd09c2 0xe141c3809701c2) (w 0x1abc04d8ab706e6 0x17995da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,16308953211),(12,62871485144761566481203340),(13,133055336538247),(14,139104529948853),(15,118761685377159),(16,102264246067216),(17,118761685926023),(24,516155),(25,16241320050),(26,14429921343),(30,864776898617286689),(31,1663119),(35,102814874517649),(36,76472675437228434505547921),(40,1116993321895460961),(41,118210050842687),(44,10537230369),(46,1089971176120139839),(52,7379494858986439647366),(56,1121515067894333607),(59,16309264599),(60,139101174431917),(63,100615851294873),(71,76472675473257231524511897),(73,12416393279),(77,1458299),(78,121510532145352),(79,136355683680375),(83,828762947891437703),(84,118210990121095),(85,1116995522328051832),(93,102816552321087),(94,576514084523606048),(95,133053390676117),(96,4612167953620799184925),(99,1089989317391171718),(100,1116998270905221176),(101,1103514961828012178),(106,1121502421430042769),(112,1007712),(113,531473140380385302),(118,1121514518809747640),(125,531472590289027094),(128,12550856816),(130,66496823744058005826723980),(131,16912957563),(132,465519862336850895076083253388),(136,1581239),(161,65289927066290934544212104),(162,6510297169),(163,67076652417050),(165,9150427334306979594359),(166,1026942225639678146),(167,7158178974896976216202),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,1089973376754573481),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,864793393237540897),(185,1121499123834757255),(187,5111642646223766930732129627259014),(188,8117540288162906579067),(189,9150422813657874776121),(191,106114214789273),(192,2064513),(195,4612235493320014839834),(197,136905573990569),(201,6899906537418346700947),(202,102816619479187),(204,102266125508746),(205,7158183480145871061126),(206,1597563),(208,106113208098966),(211,9335169527058145902769),(212,1139547611231649965),(213,78620450742346),(214,4722803382616873762841),(215,576527830633398327),(216,869297543158407322),(218,102816686727315),(219,100065222778896),(224,639039),(227,118209782169739),(228,1139516821147631786),(235,12214788186),(237,75264598406562216347639958),(243,105565330817087),(247,508960090112655377),(249,73450176591902205642440883),(250,1089973376620331187),(251,73146948904731627220058258),(252,1089973376486105234),(253,1712272),(254,133605830647955),(255,83572547919905),(258,12885426239),(259,1094498968694907027),(264,16912220202),(271,7084391982655930638369),(277,139103590604914),(279,1139544311153041589),(280,864776900026572833),(281,138550679928951),(282,68727597850686),(284,1139517370903298205),(285,626472924476817994562544238760),(286,139104932520117),(288,118209782218815),(289,455612715245090992391564951686),(290,1135043461982658740),(296,7084346956557074006168),(298,549505681502953534),(300,10336018567),(301,1121522214183026840),(303,1116998273120780440),(304,1116963084386091070),(305,1116994424628682904),(308,102266796171322),(313,56219662807058773520629792),(319,3712052378170168827653900531400730),(320,7121285486749288890523),(321,1135009371148263485),(323,106115221528733),(324,837757502091346066),(325,837755300987322429),(326,16912326752),(341,1139514620849135674),(342,16242098295),(343,117660630597718),(345,76169411027718040785748122),(346,14362787926),(348,486447589735653418),(350,12282175633),(351,4464621029225755320337),(352,623979815212848658414684045454),(353,292768064666468384),(356,9297861636820400988192),(365,864759854173741120),(366,38690238463189493366661179),(367,7158178971596495143046),(368,14497276099),(369,1663114),(372,810742502202245148),(378,544997684231733304),(379,1121499123901980838),(386,14362935495),(387,136349643030584),(388,9335174032308651581586),(389,8965928365623847772328),(390,9150553451042148909206),(392,76171476905408514732335136),(393,576523980329639998),(394,1876091),(397,6899834467178045816895),(399,1671371),(400,136355079970966),(401,74959009283906837427200087),(402,1134987379708313723),(403,576527828351696951),(404,549489738181656602),(405,1121496924475957398),(409,481935193277063238),(410,576527280475168830),(411,644071377401937999),(412,4464643538427195088921),(413,1139544860908789941),(417,74960485199096211819397262),(418,864776896872423488),(419,626470808303073699870308458667),(420,36876480731318336772235290),(421,65289410557456870878118033),(422,1139516821147680944),(425,1139547611231699154),(428,9335174032310060867784),(429,117661972979858),(430,133055135768722),(431,105565599522880),(432,100615851237521),(433,623978001565707162109170073632),(434,121510397894811),(436,3800466176732373180438),(440,73450582465323217091780786),(442,35667554911710304667295782),(444,517963990832963654),(445,544988887132012576),(446,436899747295928349),(447,74959009274894138131316768),(458,118208238592135),(459,1116958684124667975),(460,102814740168732),(461,14429659281),(464,8412692696941886718105),(465,968379483135492160),(470,1121499123834839191),(472,4501419935184466886730),(473,103912104206433),(474,76473708774670279739097240),(475,1139547611231387825),(477,133605160050835),(478,133049564938337),(482,1572993),(483,87971467567251),(487,10537345171),(488,16376553667),(489,16913244316),(490,56220658998787250755944480),(491,4243142982560129671193),(492,8657969230),(493,4501537040870077489214),(494,508960090381475872),(495,481935743771074586),(496,16980058293),(497,133603750527158),(499,9334921798841533825192),(500,10201554968),(501,576514084792041504),(502,4612167953620597694493),(503,10268885137),(504,76473745659151227903459504),(506,950362337122140307),(507,6862891440529069260833),(508,105563317993505),(509,139104932561077),(516,8929061900173704495227),(517,12214788208),(518,1116998272919207993),(521,136902151053472),(522,14362001441),(524,1117010367815032890),(526,15638003880),(527,74960337634145321691955320),(528,4612194984015730270287),(529,4243161012903638130713),(533,107212048482320),(534,139104932602037),(536,16913375404),(537,9335079424828693086347),(538,15906472108),(539,14832705692),(540,35667554893689309088047126),(541,1116976276981907488),(542,6715177851613744693302),(543,128107534418070),(545,7158165463545855164550),(547,1135012671428460607),(553,12214788192),(556,837749804301860987),(557,136905573990600),(558,5792962266562240233496),(559,4464404833902378016800),(561,481935193411149850),(563,1139544311153205436),(565,869297543829495962),(566,107215337193649),(567,58035339175972127747653695),(568,1117027414004367540),(569,9298262528113656627335),(576,517962341498273814),(582,76473745663674068514472104),(583,1116998272918962240),(584,43525941701104616490885152),(585,302093943945625702691460816978),(586,12483256416),(587,105562780581921),(588,9039881982802352586920),(589,136904768463029),(591,4464643554371925901368),(592,4464643552723128221752),(598,1121529362283692178),(600,9335169527058145943724),(603,873801143523885190),(604,4722911471757045719072),(605,508960090381090833),(606,1094477526070411414),(611,1121515067424448672),(614,118210050629767),(616,38690238350585757914365969),(617,3813538712263482532463274011779211),(627,4169401060403976577041),(628,73449143448125039587704966),(629,810742502202212376),(633,623986462939549748100420198432),(634,100614307520609),(635,134706416476306),(637,100066296062006),(639,972895730300936330),(640,436899196600541213),(641,4722803382616337162257),(642,10738679947),(643,16912441440),(644,80273610948710),(645,1089951383434608754),(646,702645110793838625),(647,118209782366271),(648,80273610948720),(649,702641815480746012),(650,9335169527058145902764),(651,4612167953620597448730),(654,125903880405126),(658,6715335505092386275382),(661,58337459918869650234761308),(668,7084369463007519711265),(669,7084198295981418356761),(672,684627416971264024),(676,576514084792107040),(682,851247953900666912),(690,1116972981198831736),(695,616563056268892237742038507655),(706,4612194978517701885969),(707,133055739748507),(708,136902151151773),(709,864771402066083904),(710,227),(711,80273610948686),(712,963869287847886934),(713,80273610948698),(714,3948040130969706143770),(715,139104597016748),(717,80273610948714),(718,4169401058206027358233),(719,7895931609614658428945),(720,1139536063003844765),(722,4243165518152532975645),(723,1135006073687965820),(726,7158183480143924879494),(729,139100771664029),(732,576527829425438775),(753,16913244361),(756,7896071217903967928342),(759,4722803382616336891921),(760,8412584595705744941216),(762,12885909568),(763,139100771729565),(771,4464621029226963206169),(772,52782732894234),(777,9335151501116710551708),(779,4612235514213286002743),(781,9335142475223409205418),(782,1179729),(788,1121499123834757286),(795,977343248056573984),(807,436897546594680849),(815,864771402401325089),(820,118761685926088),(822,12953518225),(824,128107601912018),(831,16241320023),(839,133049497862206),(840,4464621029226963279897),(841,12214788174),(842,12214788202),(843,1089941486755831870),(844,105565600006207),(845,117657945636953),(846,70376663769147),(847,4243233078744281964594),(848,4612194984013381107729),(849,529894557473141550405944557600),(850,3948067152569081397311),(851,463919145969770518),(852,4464575984432314523670),(853,139104933011634),(854,7121285487298574753916),(855,1523835),(856,102266795728959),(857,16644751479),(859,136351656632407),(860,136353804632183),(861,16644489335),(862,6826115059173148442758),(863,4353868498943659786262),(864,8965991420966902775942),(865,118209782169742),(866,100616052621465),(867,842258351731556475),(870,106114483224733),(872,15906472107),(875,118208238657678),(876,720660613042978870),(877,963850593868234838),(879,864791193677455376),(880,105565330915391),(883,76472675527300427052908684),(888,1134987379708313724),(889,80273610948704),(890,837749804301860922),(893,1139531664957218976),(895,16980418780),(897,819735405792378934),(898,106115489964192),(899,139101174341792),(900,7121280982050149761170),(901,100062068351030),(902,1121530462063755417),(910,102264984510599),(911,16980418748),(912,87971266240659),(914,1139547611231617208),(916,1139516821147631770),(917,1121502421899878560),(918,842267148361449568),(920,102814740168794),(922,10335993995),(923,12550586507),(924,14430003350),(928,105565330866239),(931,1139547611231699122),(932,1099011914909532372),(933,1139547611231748312),(935,2031745),(938,7121262966551994310710),(942,16711983288),(943,84122774093878),(945,16912711773),(948,851243555451494426),(952,455615435328185125307208048783),(954,7084369478404239851583),(955,116009685147786),(959,6752183951195412414550),(961,1116999922856960055),(962,1026919683100868776),(967,7084252354570109820987),(969,118211594215559),(970,8412710711340798935190),(971,1116998273120706712),(973,8412544060559849750675),(979,563012083009781840),(980,106115020226720),(983,74960522106096258303393944),(984,87971266175115),(985,66498041301227763498385548),(986,1094477526070509718),(987,1094477526070542490),(988,869297544030929050),(991,1139547611231781084),(992,14564352151),(993,4722929492202801815581),(998,1094498968359362743),(1003,139101174431901),(1007,869298094524833945),(1008,481939042305957930),(1009,134702725243050),(1013,1099011914909311159),(1015,508966138500882511),(1016,98967590600816),(1019,3579078226248483471389),(1020,7158178974346951868550),(1021,7084252339176946802713),(1023,101167351988371),(1028,4722929486155488100432),(1029,133605831123122),(1030,10335928353),(1032,118208238690451),(1035,4243215057748501389391),(1042,1139516821147656352),(1059,950361788171845811),(1061,990879889489035403),(1062,124806851911818),(1063,106114483200145),(1064,100615448510550),(1065,102265051635847),(1066,133603012305043),(1068,1139540462862344379),(1071,10738704523),(1075,873798944500670602),(1079,544757697290793403921059741836),(1080,118211594018951),(1083,869296444452053046),(1084,9335079443521531822237),(1086,1139516820409286813),(1090,1139544311555875029),(1093,7895909108658951888924),(1094,1103448436743397464),(1096,1139516821147566234),(1097,1089975025887764626),(1098,1089973926375932043),(1099,1139544311555645621),(1101,873799495061749898),(1103,1094477526137757862),(1104,864791194482761756),(1106,508960090113040416),(1110,9187505488733838868674),(1111,1121502421899804825),(1113,8929070911221921120426),(1114,842273746773524627),(1115,1135041812513849533),(1118,8117436682278779723924),(1121,106115422945453),(1123,139104932790485),(1124,106115020071065),(1125,106115489833105),(1129,1121529913046393045),(1131,851282596369686674),(1132,106115489988765),(1133,100617260572735),(1136,133055471313042),(1141,100616052621459),(1142,1139547609419407541),(1143,563012083009683516),(1144,517963990832963606),(1147,73147945024407458219982998),(1148,774704907479539853),(1154,100616052613262),(1155,85221144526906),(1156,93469830946951),(1158,10268844167),(1159,12214820918),(1161,819741454247182390),(1162,118209782366343),(1165,4612122915973982584861),(1166,1094492917018550406),(1168,136905573728423),(1170,102816485294234),(1171,819754099772031030),(1172,101716235460750),(1174,133605831155925),(1175,119311374639250),(1176,842273196279382070),(1177,106114684625049),(1178,1139516820744831129),(1179,6863008549519725232191),(1180,1094478076094660755),(1183,7121294492848293650486),(1184,1121529913046163637),(1186,106115221553297),(1187,7121294495598012334134),(1192,508963937799643153),(1195,106665581437085),(1199,968356942811578464),(1200,873796744135131270),(1202,4353949574183386660902),(1203,75262458390573988053221520),(1205,118211594076294),(1208,118210050654355),(1209,118207634554904),(1210,1139544860371943580),(1211,626471413319534461378024931483),(1213,15369437304),(1217,75264635255000071962632344),(1219,4722929486155488034848),(1222,87971467477131),(1229,8412557571359201657000),(1231,1089970077414260850),(1232,1026926829993599111),(1234,68915929924028158407221394),(1236,837768498281513018),(1237,98967590600794),(1239,837755298839748666),(1241,5050852365374812762992500056113287),(1242,10738671751),(1243,102266795933759),(1244,1026919682631073959),(1252,864790096045736000),(1254,1139547611231781052),(1256,8929061901821495361671),(1257,105562915332160),(1262,106664775794831),(1265,4464621029226359283768),(1272,121510397894802),(1274,139102516641963),(1275,14429667463),(1276,869297544769216672),(1277,864791194482761754),(1281,103366643630223),(1282,102816753819825),(1283,105565330948159),(1284,10537279627),(1285,55617118610871343442477204),(1286,968374534997622918),(1290,9187505475537685807239),(1293,7969714099905612644415),(1294,9150548933144977547322),(1299,136902151209129),(1302,136353804386393),(1304,4612194984015663161404),(1305,117657945587801),(1306,4612194978516896579613),(1308,138546787311687),(1313,100616052646035),(1315,133602945056915),(1318,13087727702),(1319,963833548619055126),(1320,517970588439609431),(1321,1089988764011003926),(1328,563013731606028348),(1330,1139513522210095258),(1331,819743103312715800),(1332,100615448510488),(1334,1026919682631098536),(1335,68915745411550324989280394),(1337,56219293773093160262164538),(1343,517946396499173398),(1346,98967590600800),(1347,702645114417979425),(1348,810742502202146832),(1349,576514084792107088),(1350,98967590600806),(1352,70376932425790),(1353,106115489988753),(1354,65289927305004256930644102),(1356,16711983320),(1357,106115489857681),(1358,138555110088899),(1361,873801694353555613),(1362,10738679953),(1365,4243233078744013488178),(1366,6899852490922941005887),(1369,1094498968627724434),(1371,2064507),(1373,1121529912375124149),(1374,14362271856),(1379,8154420235271450837128),(1381,121510196510876),(1382,1139547611231649980),(1383,4501523500931586908186),(1384,1139531664621772981),(1389,616563056305785725889457619113),(1390,5313099192975042543632),(1395,14362787959),(1397,9187577548526832779416),(1398,1982587),(1399,15369650290),(1403,1007694),(1408,1134986277444886544),(1410,1116992773615968284),(1412,1103507265045233832),(1413,8255176763),(1414,702640713217089569),(1415,1007728),(1416,1094478076094881946),(1417,720660613043462279),(1418,4169401059855294529565),(1421,9003105606937009922230),(1422,118210453250190),(1428,12214788211),(1429,837768498281513083),(1431,106115422855313),(1433,869296444452053111),(1435,136351925100664),(1437,16644006008),(1438,1007718),(1440,102266796204086),(1442,7986897002),(1444,138548129783824),(1445,1139544309005459628),(1448,102264782938136),(1451,100065759649816),(1452,61578490273863),(1454,9150422813660022513722),(1456,106115489964177),(1457,6862873421734660751393),(1460,54408008319310178454085665),(1461,139101174341777),(1463,9298275991627162722397),(1465,7896044216647773003834),(1466,1121502421430018193),(1470,14362271834),(1471,138552827412599),(1472,684603224963620951),(1474,9297843639464321851425),(1476,136353804116080),(1482,12483256432),(1483,12483256422),(1485,4612194978517702271008),(1486,16644980855),(1495,16241320014),(1496,139103590580417),(1497,9335174031210079256727),(1500,4169428079254035374094),(1501,100616052547719),(1503,968374535937212561),(1506,87971467542667),(1508,702640713217318928),(1515,837755300987248698),(1523,76169447930216686128824481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e417e858d1109 0xc545768ab7033a 0x8561d98b3a82f3 0x3845768ab70f7e) (w 0x133c0c5821486e7 0x2adc14e878506e6 0x1abc576809b03d2 0x19a210ac0e1062a)) (q (w 0xbc410a84d70896 0x2bb404d8ab702f2 0x484551803c82f3 0xf414f819d0d5e) (w 0x5e201ecab70d5e 0x2c3c31b8aed00ee 0xb5a0bccaf701c2 0x48401e8297134a))) (q (q (w 0x2adc0f8819d02f2 0x2bb4357809b03d2 0x2eea01ec0e1062a 0x4c405e41798272) (w 0x8565ac862683d3 0xabe15781110569 0x15d42f681290a59 0xcf454541298462)) (q (w 0x28400a811c8463 0xc6406943738242 0xa409e80ce81a7 0x4cc585816a827b) (w 0x128218cc35f16a2 0x4443d7435f8822 0xf96230818a8767 0x1a3a20bc5f5091d)))) (q (q (q (w 0xaa43d744758cfe 0x83419d448b8222 0x2e7448e86b2841b 0x123e001891c8677) (w 0x128629683c915b9 0x2c3425044bf8242 0x1286296852301d6 0x2ec0db84b31521)) (q (w 0x44429684bf09de 0x93e12789f8897f 0x12fe25f83ed0a41 0x82424644a18942) (w 0x2b3439283e51532 0x202c4968a948413 0x119a1f2c35505de 0x2c6c25544678796))) (q (q (w 0x154c0968546891b 0x4942ba44ab8a7a 0x135c565844c8993 0x8260d48208899f) (w 0x29a148c2911621 0xcfc0f440a78496 0xdee1c7837a83d3 0x274200bc01715d9)) (q (w 0x59c595438f8006 0x20c25e44ed82c6 0x7b43e68ab3010e 0x154425a856289df) (w 0x146e2f7851a89e3 0x14fe05680b30a25 0x158605a80af0ac9 0x15ae06e8057022d))))) (q (q (q (q (w 0x1aea2ccc31d0a01 0x2940d045a38426 0x25cc09880128343 0x19a22e7c0af016a) (w 0x1896179839f06aa 0x95c0d280910215 0x236426382d5151a 0xb742f9410b8276)) (q (w 0xefc24384e109ba 0xb7622b821303ae 0x42c26382a51519 0x18941dd82dd0276) (w 0xad403b82090cf2 0x119424386530912 0x84c35d84830066 0xb7414584ca85bb))) (q (q (w 0x99c27084dd08ae 0x19e40eb8653077e 0x122415a80770412 0x84c35d84830066) (w 0x95c386428b890e 0x49c0968b570be6 0xad4243857907ba 0xefc35d840b0912)) (q (w 0x42a16ec21303ae 0x2a3433882a506ae 0x189455d818b094e 0x15ac48685088217) (w 0x4d41dd80a50a62 0x48408585f30a72 0x19e4329828b05ba 0x122415a80770412)))) (q (q (q (w 0x84c35d84830066 0xefc1ee84870c46 0x102c10486790ca6 0x1dc243862303ae) (w 0xad424180330d76 0x75a085c2130912 0x102c19e838d1012 0x42c32984dd0c46)) (q (w 0x7ca085c4870426 0x103c1a9844f0936 0x118421387ef0b1a 0x42c11987bf159a) (w 0xad431180770ca6 0x99c24180330912 0x121c10986bb0816 0x113c1ab88d68217))) (q (q (w 0xcc20c5c46106a6 0x1eca01fc03f11f2 0x2b32026c13b009a 0x2e04329418b8316) (w 0x1d0426886de83e7 0x1a6405d81210272 0x1bd2145c1c109be 0xb7608d850500c6)) (q (w 0x148409084d10ba5 0x70426f8179023a 0x37437a80b300c6 0x47a06dc0db0062) (w 0x109e37a840f8166 0x4e42e984d10a41 0x109c05681150242 0x36c01881c109be)))))) (q (q (q (q (q (w 0x137c1df8502884f 0x14842e984658382 0x1ac4018842700be 0x4dc3514427840a) (w 0x5ac35141378242 0xefc09b81150146 0x109c0e380610ba6 0x137c01886b101b6)) (q (w 0x14452940db840a 0x9ec04b83ad145a 0x65c3db807f0e6a 0x14c06f84df0002) (w 0xeb621c850a826f 0x8fc0dd81931371 0x6d445a8a2d0656 0x19643288a5103d6))) (q (q (w 0x64e03186f30c62 0x137c23281ad0a31 0xf7431c432b877e 0x1fc02983bf0656) (w 0x4640908047040a 0x64c0e080db01be 0x4dc02984bd023e 0x64e06d80df00fe)) (q (w 0x213442884ef0759 0x64c04b80ad0166 0x4dc02981c109ca 0x4cc0d6413781b6) (w 0x2ab413d4193877e 0x137c0c98652835b 0x1fc2ac8635040a 0x37c1458053026e)))) (q (q (q (w 0x3040e040db81b6 0x89c0ba846e8183 0x142c1a880c0826f 0x213442884ef0b36) (w 0x30605980ad00a6 0x66c13d821d0581 0x34030819701ce 0x30429f41938166)) (q (w 0x30606d84c50326 0x1b6c285869f0b35 0x64e0ee81eb0a12 0xacc13b816914dd) (w 0x14c25e819304f6 0x1ed40c98136843b 0x14c06d821d08de 0xb1a0c9c0c1098a))) (q (q (w 0x71411281210452 0x4dc13881c3023a 0x5d4102828f09be 0x47c060819300c6) (w 0x64e060819300c6 0x15d4049888b06f1 0x1cdc25e857f029e 0x14c2b883010ada)) (q (w 0x15ea10ec1c10af2 0x5d43da857f0692 0x15c410e80d70732 0x14c06087370326) (w 0x30606d81c1096a 0xf0c15b843d0b7d 0x36c06088a1051e 0xf742e940c1840a))))) (q (q (q (q (w 0x36c5eb81c10327 0x176c01880c10242 0x1a8a10ec0310182 0x8741208bd709be) (w 0x36c10283f70d62 0xb72145c0310182 0xa2c2e9428f91d6 0xa22145c0310182)) (q (w 0x1ac4051809310aa 0x286c05f88da8513 0x9041578379071a 0xa2401885dd0146) (w 0x90415783010516 0x3042eb86b1043a 0x8140e0803101b6 0x30636689a8817f))) (q (q (w 0x47408f813b10a5 0x4ec40840db816a 0x2dcc11885da843b 0xd404985d3077e) (w 0x8c60e0803109be 0x251425084e70ba5 0xa1c0e6856917ae 0x176411880bf0382)) (q (w 0x2f9c16c42878062 0x44449b81d1144e 0x14ac09081928513 0xa1c144858917ae) (w 0x13140e082310bb6 0x64e01885d9017e 0x174c2b48b5d1235 0xb64090813b027e)))) (q (q (q (w 0x64e0c980bf0062 0x7140ea86a10a41 0xc42ec80bf0326 0x175a0c9c0310bb6) (w 0x8c40c942878d4e 0x108420286528327 0xf740a0861d0666 0x131409d87630382)) (q (w 0x4440c980bb0242 0x18743d34231817e 0x4440c980bb0282 0x139c2994289817e) (w 0xa24145c57b0caa 0x1d8c118828a8513 0x64c05d81410276 0xa2405f84c50222))) (q (q (w 0x2ec09d87630282 0x2fc26281110326 0x70425f85328463 0x4440c980bb0282) (w 0x70426f85ef017e 0x2ec09d87630242 0x2fc26281110326 0x4840e084df0a36)) (q (w 0x2ec09d87630282 0x2fc26281110326 0x98a05fc2310cae 0x18440cd4263827e) (w 0x17e415b85c3081e 0xc6c45a850a8513 0x8c4325428b8e6e 0x219c11342318d16))))))) (q (q (q (q (q (q (w 0xadc2e1819702de 0x299414b8a6d0bf2 0x9dc13d819f0462 0xc42ee86110cce) (w 0x66c0318288833f 0x18442fc82b70b86 0x9ac1a380310bba 0x67c01885dd0cce)) (q (w 0x18c030850a8337 0x1a24354855e84ef 0xa2c17b80970146 0x19d413b840f1252) (w 0x14c0f5816f0c76 0x17e44cf82b70b86 0x9e44488203053a 0x67c01885dd0336))) (q (q (w 0xf0425d419b8462 0x19642bf85370c96 0x174090813b0282 0x944002419f8222) (w 0x70c0d380a702e6 0x2cc0ba868b023a 0x142c13b81e1017e 0x37c07385c30c96)) (q (w 0x9b40cf85f9056e 0x1774333808504e2 0x4da0cfc19b0062 0x3942e1850b0166) (w 0x17742fc82b701ce 0x67e0cf819b0062 0x15fc32585950cf9 0x44402e813b0cb2)))) (q (q (q (w 0x1a0c0cd80d7033e 0x66e04c836880bb 0xef402e80330d1d 0x17610581028067) (w 0x18a2081c3c90975 0x1f8c4cd851502de 0x13d20cfc59704ea 0xcc32c41a782ea)) (q (w 0x82e269811a8067 0x28241ca88110a81 0x2eec521845c8463 0xc6411c84f084a3) (w 0xaec25581210a96 0x8c4193854e84ef 0x4841288a670a86 0xaec255827709fa))) (q (q (w 0x1572128c1ff0aa6 0xf7c2ad427789f2 0x46c06b854d0782 0x15042a8855300ae) (w 0x17c08e4289872a 0x14f4144828b815e 0x43c50142898242 0x10d41788304821f)) (q (w 0xdc40ac8859004e 0xf9c14b827103fa 0x6ba159c11f112e 0x196c32980e10d4e) (w 0x1afa15dc74f0b6e 0x25c15d849f072e 0x65c51683070566 0x5f40c4810f0386))))) (q (q (q (q (w 0x165c1f3845708c2 0x8a426282b50d5a 0x225c14b82d705a6 0x43e0888ae70b1a) (w 0x98c566836506a5 0x163408781910f72 0xa5c16b82d30222 0x5f60888262821f)) (q (w 0xf44305888d0c1d 0x18540be86ad0646 0xb94006801106a6 0xb5c08782e7000e) (w 0x131408882b505a6 0x2d2c1f3410f852e 0xa5c08781d1039a 0x5f614b8596821f))) (q (q (w 0x5f4131c1b30fc5 0x12c20bec1d107ce 0x4440be82d307e2 0x186a0bec10f052e) (w 0x444087817d0322 0x170427c85b6821f 0x9de13b855282fb 0xace32484f90c81)) (q (w 0xd442a883930c99 0x19ea071c0e301f6 0x133a07dc65509f2 0x2b3419680f10b1a) (w 0xfec4598461139a 0x6043a782971122 0x2c2215dc3c50222 0x16341a942c18806)))) (q (q (q (w 0x235c0fa808905af 0x4443a78181052e 0xca0fac203078a 0x13e42e9420388aa) (w 0x13e42ba42dd8bb6 0xedc01942e78afa 0x1fc427c8a84860b 0x194c27c8672860f)) (q (w 0x36606c82b28633 0xace30784f90c09 0xc1a195c3d70569 0x64415d432d87f6) (w 0x23640e683068577 0xda61e28a270b12 0x115c22283f30631 0x5f40ef84dd09b6))) (q (q (w 0x8521b8c3c50222 0x264240830107b2 0xc6421788ad056a 0xacc088817d09aa) (w 0xe341e281670e9e 0xf14383813f04ee 0xd3c1c2832a842b 0x10741f9830f0892)) (q (w 0xdc410a84a70632 0x137426d803303be 0x8a416e80fb02fa 0x1c1c09f827700f2) (w 0xf143a78111144e 0x4442c6848c81f7 0x2b343098461078a 0x1d3c1b480fb08c2)))))) (q (q (q (q (q (w 0xf143a78a27065a 0xc1c15d870681f7 0x1d3c51380fb085a 0x1da401940fb878a) (w 0x3ec3a781f50d56 0x3ec15482e701b2 0x4440be40d9878a 0xa5c16e80d9078a)) (q (w 0xca06cc3c501f6 0x3640c040fb889e 0x1594058833a81b3 0x2e7435981ed122a) (w 0x1aea058c0e70d76 0x984058c0b10296 0x2fc326414b81b2 0xadc10282970d1a))) (q (q (w 0x1edc2e282790296 0x5f606c8a908297 0x224c0c0c063081d 0x77e13c80030296) (w 0x2c454841f5883e 0x8560a58aed01b2 0x4fc32d8b6f06fd 0x4840a08295052e)) (q (w 0x85415b80bb040a 0x15940f585c503ea 0x38a0efc0d903be 0x18f404b80a30602) (w 0x18ac44a81c70e6e 0x77c01986770162 0x2bb2058c27b0296 0x24001809b0d82)))) (q (q (q (w 0x38e24780328137 0x15020efc2510a8d 0x64c2f041f58262 0x85601889b70327) (w 0x21ba130c0d9064d 0x16da13bc1a50346 0xa562d885c107b6 0x7e20d7c0d9035d)) (q (w 0x79401941f98882 0xace234803283cb 0xca15dc44d0065 0x110423842dd88a2) (w 0xc1e360803285cf 0xb1a162c0d90589 0x11041ae42c781b2 0x2f606c80bc861f))) (q (q (w 0xca18cc0d90a91 0x36424e432788c2 0xcb61aa80328657 0xca19dc3570065) (w 0x3641f543558896 0xd7606c8a8a86af 0xca1b4c0d90995 0x7c401941ed83da)) (q (w 0xdc63e6803283e3 0xca1bfc7bf0065 0x3643e143858f6a 0xcd606c8334872f) (w 0xca1d6c8d30065 0x250401943b78e92 0xf062208894877b 0x22da1e1c9770065))))) (q (q (q (q (w 0x76c01943c58882 0xf26220858683b7 0x7da1e8c9390065 0x1d1c01941f78882) (w 0xf663f5803287af 0xca1f5c89f0065 0x2a7401943f1939a 0x1016220847287ef)) (q (w 0xca207c8970065 0x36434e441d959a 0x108622088b2883f 0x2e72156c4410559) (w 0x110447b44278882 0x10d62208bae885f 0xca188c0d90621 0x11040ab443d9766))) (q (q (w 0x14606c805082af 0x9fa204c4410811 0x110400d427f81b2 0x31e22080c68037) (w 0x27a0fec1fd0065 0x1dc019409f8882 0xf8e1f1803280ef 0xc4a1ddc3bb0065)) (q (w 0x1edc019431381b2 0xd4e1a98032888b 0x32a224c74b0065 0x3641ea40cb8882) (w 0xd1e220834687ab 0x1a5a225c0d90971 0x2bb2226c44101b2 0x1104256444f8882)))) (q (q (q (w 0xc2e185803288a3 0x238222ac4e90065 0x110427b445d8882 0x6a60d4803288c3) (w 0xca117c22f0065 0x110423a423b8476 0x81c019446581b2 0x62e0c58032840f)) (q (w 0x261a233c4670065 0xa44019446981b2 0x11be06c85b88523 0xca1c7c441071d) (w 0xf9401942098412 0x36606c81e887cb 0xca0f4c6250065 0x291c019447189de))) (q (q (w 0x67e220819e88e7 0xca16bc2d70065 0x52c019401d803a 0x1c610b80708067) (w 0x7e4038807d01a5 0x1c612588ed095e 0x1aba03ec1330a75 0x35c0a3409b8136)) (q (w 0xa7413a40d3807a 0xf0c11583551372 0xcb40de858d081e 0x51c3b18318828f) (w 0x47409084cd01a6 0xe340b88063016a 0xc3c9845d069e 0x401284ff13ee)))))))) (q (q (q (q (q (q (q (w 0x79c05f8446804b 0x51e38f819e81a7 0x1a4a0a5c6bb02f9 0x5f40eb86950666) (w 0xe9c1c4817185fe 0x187401e814901a6 0x144568ada833f 0x10c41d683bd0662)) (q (w 0x230c228875d009e 0xb8c2c680070006 0x5c44d9404f8002 0xf4c0cf804f006a) (w 0x18c05a811d099a 0x18740fd8025007a 0xf9c0c881c2809f 0x10b438f8a271342))) (q (q (w 0xc2422d4171852e 0x5241d380a9118e 0x474266800302e2 0x67e0128063016a) (w 0x29e08880a70291 0x94053819f009d 0x133403180b5023a 0xf1413182d2809f)) (q (w 0x5c41cf84a5080a 0x12a20b8c063004a 0x67e0e882cf087e 0x9bc169803502f9) (w 0x2ca40b8819f0386 0x9401e80b5023a 0xa020b8c9f700c6 0x2bbc10181db1342)))) (q (q (q (w 0xe9c0a48171077a 0x27dc053804f0046 0x18c05a811d099a 0x9a027c0250b1a) (w 0xc341d78381062e 0x190405f865c804f 0x5f40a4c311014f 0xf4013836d076a)) (q (w 0xca432040278222 0xacc4d041718876 0xed437f834d08c2 0xc01a81710ec6) (w 0x2741c3834f007a 0x1aec01383890606 0x940278b1d0222 0x133406b811d0242))) (q (q (w 0x5f44fb8063016a 0x13c01e81110d76 0x27ec01e814a804f 0x109c0be409d81ae) (w 0x9c04e8053070a 0xf405a84cd009e 0xd0a013c02513ee 0x89448a820104e2)) (q (w 0xb142cb80d2809f 0x24240e281cf0582 0x27613682710386 0xb1406982990ee9) (w 0x9d448481c5039e 0xc3c20741718386 0x1c7c4fa8005061a 0x10ec108419f8006))))) (q (q (q (q (w 0x67e0c7819f0ec6 0x9bc0cf802b0319 0x2740b881b30322 0x13c12f840d0192) (w 0x163409084cd0642 0x5041f7802513ee 0x18c05a811d004e 0x128c1ac8386809f)) (q (w 0x6342528022813b 0x165c1eb809d08c2 0xf40be40238006 0x1a541ef8692813b) (w 0x1d8c069809d03ae 0xac1818022813b 0xfec23080050716 0x9bc04e859707ae))) (q (q (w 0x35c00181b30322 0x126c00240238b1a 0x9d448481cf087e 0x27dc26680230386) (w 0x4740a0825b004a 0x9c1f7804f00c6 0x28142544023816a 0x73c21f82c1000a)) (q (w 0x8c13881c31212 0xfbc01289f704b6 0x2d408e80270282 0x2722002c04f00c6) (w 0x70c0e281cf058a 0x5cc114823f04e2 0x141128053122a 0x940138141009e)))) (q (q (q (w 0x2d408e812113ee 0xadc102400580c6 0x25d2012c17d0047 0xebc170402785ce) (w 0xc1c1f2832705d6 0xd1c2c68597027e 0x1ca40c881970be2 0x1444882970e3e)) (q (w 0xf4425b82788057 0xf40a4814a809f 0x504090802b0222 0xe7406c409d827e) (w 0x4c379858f12e6 0x25c408c8aa50ac2 0x276002809d0a0a 0x1c0c05d86170a11))) (q (q (w 0xc9437886f30222 0xac002850512e2 0x52e227817c8293 0x5c624183570b6d) (w 0x52c0b9c357014d 0x4ec3b1811102e2 0x48401581410c3a 0x2fc340414b8292)) (q (w 0x1d8c0b941718c8e 0x50430e813b0242 0x9ea0b9c02b0292 0x12bc1aa841b0616) (w 0xbf445680ed1306 0x8cc0be40ed8eba 0x248422b8368831b 0x3b401f84b70386)))))) (q (q (q (q (q (w 0xa4c16582cd0862 0x4fc002804f04fa 0x63403b829103f6 0x1634103803d0ec6) (w 0x52c0b9813b03d2 0xac04e81490282 0x185c305403f8222 0x63401f85af0c0a)) (q (w 0xac0888173007a 0xfe05f817c8057 0x29b41778a27004d 0x444210819102a2) (w 0x1ce2013c2970a3a 0x9c0ae8825021a 0x24c4241803f0de2 0x1b1c06f87310222))) (q (q (w 0xac072800501ce 0xef41fb815c804f 0xb4201fc155003a 0x43413682710d7a) (w 0x11b439c82030226 0xfc0aa811105ca 0xac07280e7004e 0x145c3784027800a)) (q (w 0x9c25b81530392 0xe64398859b0b1e 0xac06b80e501ce 0x11bc2844027800a) (w 0x283436389310046 0x39c00280e5004e 0x9601380248057 0xdbc07e820f0129)))) (q (q (q (w 0xfe1c3808b018a 0x22e0df83f512d5 0x7c41e8833b007d 0x120c28480af12e2) (w 0xac0028025090e 0xfe5068702804b 0x2bc08f80050115 0x14012803f0056)) (q (w 0xb0c16d4025807a 0x8cc0eb840b11de 0x4840e2817d0d2a 0x2984229408b81a6) (w 0x8cc0eb892108ae 0x22c0e1817d0d76 0xc7c17c800b1252 0x5dc07f829b0086))) (q (q (w 0x1414030802701a6 0x9f413d8925007a 0x940e3819704f2 0x16da002c0050056) (w 0x1b842a185c10c0e 0x103420b817d056e 0x24a421e80330d76 0x9c115858d0016)) (q (w 0x24941e0803d014a 0xa740e3873700c2 0x940cb8279000a 0x73c00540058056) (w 0x10a415c400b83a6 0xae06e8734804b 0xce01881930ba1 0x10e0188a730381))))) (q (q (q (q (w 0x1492045c13304a1 0x1c1c12e40958ebe 0xe5428f409d924e 0x16dc21b80d91226) (w 0x34e0938318818b 0xe341d280c50a85 0xe9c0698542818b 0x1712069c38d0772)) (q (w 0x16d42db80d3066a 0x36428f40d38ace 0x150c1c5801b0032 0x244c19a85c5074e) (w 0xcbc2da85b701a6 0xe342d884fb05fa 0xdac2dd85af029a 0xe1c06283c9070e))) (q (q (w 0x16d200cc3c90b62 0x13ec00c82b50626 0x2dd449f8a928033 0x22ba062c1330b56) (w 0x49c2db40d38242 0x1c0a076c56701b3 0x3f61ca821d1412 0x147c2b382a91195)) (q (w 0x4cc09881270b56 0x1d5207fc5430b6e 0x21dc4a282d50546 0x4ac2db410d96d6) (w 0x484086811f8a3e 0x4b42db414981fe 0x52c0a485aa8297 0x95c129809c8293)))) (q (q (q (w 0x4d42d587d71192 0x159c2db80ff0242 0x2a4381409d8292 0x2941d281430ad6) (w 0x234381402f805e 0x1d7a054c56b0696 0x21e405481439412 0xd2a054c5af0b76)) (q (w 0x2a458980a101ee 0x2862dd85af10f2 0x45c03780450ebd 0xea412a85c48153) (w 0x13ec11c8b410142 0x21e401782b50b6e 0x27428f85bb0b5e 0x48407f81490ace))) (q (q (w 0x244c0828702805f 0x46c033805700b6 0x286486891280cf 0x60c24c406780ce) (w 0x1d7c09e80cd09ae 0x11448980f301f2 0x43403a806f0152 0x16c04a404580ce)) (q (w 0x249a022c04500ae 0xb44898049011e 0xbc09080450052 0x52c08685aa805b) (w 0xb6090802d0ace 0x11601680ed0a85 0x1f5c5498ad10ea9 0x4cc2db40498552))))))) (q (q (q (q (q (q (w 0x150c01780490b56 0x16da016c045005a 0x147a017c5ab026a 0x1ca016c02d013a) (w 0x21dc3aa804b00be 0x4ac28f866d049a 0x159c2db81270a86 0x2c7457340458242)) (q (w 0xe6c35c404980d6 0x4ac28f804901a6 0xa542b381270a86 0x16dc2da84b5008a) (w 0xb42e3812109f6 0x12d427d817c808b 0xb42e381210b6a 0x1b6402b80e88093))) (q (q (w 0x251c58e83a10776 0x2a4c04f86b90d6e 0x1240ea80d31266 0x11409085af0b76) (w 0x11406c8542808b 0x1162b3811f0ace 0x159c022814b0b55 0x1263af80cc808b)) (q (w 0x284406404b8242 0x16c3814067808a 0x1ae046805b80ae 0x15c025406f80ce) (w 0x114033806b00ce 0x12c06183ee8097 0x1ae0a180448097 0x484035806f019d)))) (q (q (q (w 0x1c82025c0450096 0x114090805b1226 0xa6033804b0052 0x24cc42581850091) (w 0x11409082d5127e 0x12445e88768093 0x147c01780450242 0xbc28f40498052)) (q (w 0x16402240298052 0x6403b83aa805f 0x3340678ac704ae 0x46408e80150bc6) (w 0xf3c017875f0e06 0xb409080490052 0x26d43814015808a 0x1140908015011a))) (q (q (w 0x56022812110be 0x3f451682f50b79 0x31416c82290b8a 0x484098851f0eaa) (w 0x150c2db81330b56 0x662e08045002a 0x4cc2d582a111b1 0x6400a8543008a)) (q (w 0x4c40ea851e8033 0x542a181330b56 0x43a00ac5b70032 0xc42eb8019804e) (w 0x4445338464804f 0x174a014c12103be 0xb541148a7f16c6 0x43c15481211536))))) (q (q (q (q (w 0x1054088802d0132 0x293a017c4150052 0x1192022c5e90266 0xbc0b584150062) (w 0x12e02f81fe8093 0x11202cc0810e59 0x7dc0658aeb145a 0x25c04080590166)) (q (w 0x484045804b022a 0x16cc14f80df0bee 0x10540148049005e 0xa42f282388053) (w 0xa6090802f0092 0x204450483950b15 0x4840ef85ed00fa 0xaa454d402f8052))) (q (q (w 0x1262e786f2808b 0x12e09080db023a 0x12c3ca88710091 0x87418783cd0b42) (w 0x48401480450796 0x155c098852e8093 0x174105404b8ca2 0x12406e898d006e)) (q (w 0x8743eb80450096 0xde15480290242 0x1bca022c0af12bd 0x12642f8811072a) (w 0xbc0ff81330242 0xa6014803703be 0x17b2017c1330991 0xbe0ef802f0ff6)))) (q (q (q (w 0xa8c54d40378052 0x484145404b8242 0x1b40c4894480b3 0xe40258b6903b2) (w 0x16428980570236 0x49c5b58121072a 0x105444584228073 0xb409385730072)) (q (w 0xb601b80290222 0x43c2e985a50c81 0x15d401b83b9082a 0x182201cc029005a) (w 0x1904022811901ae 0x75435e8944808b 0x11402b811b0082 0x4840168039072a))) (q (q (w 0xb601b81110772 0x43c2a285a50aa1 0xb429e8289082a 0xb601b80290772) (w 0x14b42a981230ae9 0xa6014802d150e 0xb6544812b05d1 0xde2b4812b0a41)) (q (w 0x184031865f0de5 0x1bcc09a858a8073 0x23c430140418026 0x12e45281c0808b) (w 0x166141878f0bf9 0x19bc37f83b90761 0x190c05f8351063a 0xf6402985910cc6)))))) (q (q (q (q (q (w 0x138c0e087750baa 0x58c20183fd0062 0x15da029c16702d2 0xaac1c683b906fa) (w 0xffc1f8844906fe 0x59c0b189c90802 0x13040b4844f0ca2 0x16e33184b30cde)) (q (w 0xaac2bb812d08bd 0x1304328805304fa 0x16ec33184b30cde 0x13b41ec89c90cd6) (w 0x100c227816900b6 0x1c7c0b1816707fa 0x16e33184b30cde 0x100c1fe822b076d))) (q (q (w 0x2e41c7405d85f6 0x2a641d3825a80cf 0x188401483dc80d7 0x16ec335897b0496) (w 0x1994328848308ee 0x16c029817d0772 0x1982014c6ff00ba 0x28c4321405d88fe)) (q (w 0x169c14286650ca2 0x5a40b189c90052 0xa633185d502ce 0x11f4319806b0cd5) (w 0x1741ec85bb0912 0xa6014840307fa 0x194402983db0c41 0xa6014866500b6)))) (q (q (q (w 0x14e01482fb1761 0x190a02dc31502f9 0x58c02985a7017e 0xd7202ec16902ce) (w 0x2a6419e83bf071a 0x11f433586210c86 0x169c01481110b76 0x5a40b3816300a6)) (q (w 0xa402e805a8053 0x1722014c6510cca 0x9a2029c0590506 0xd9c22d40598216) (w 0x20c3e0835b05e6 0x176187807680b7 0x22b2007c029001d 0xa450a406b8052))) (q (q (w 0x1be014899a80db 0x29b2039c0290f35 0xa421940758052 0x20601485a080fb) (w 0x8ea041c0290add 0xa4005408d8052 0x1254085817c8017 0x4442db85d30062)) (q (w 0x23e08884528053 0x23c28380a702f9 0x23c00c8028811f 0x23e102817c8053) (w 0xd840bc8a090b15 0x26608085da812b 0x27605a80af0de1 0x27e09c8811177d))))) (q (q (q (q (w 0x2862c181270cb9 0x4bc04e80571691 0x37c2fe81190236 0x41c090861912ae) (w 0xc404c40578142 0x2760e889368133 0x44416a82d90546 0x26bc1ee40a180f2)) (q (w 0x1f5c05081210ba6 0x176c01a8215136e 0x1408881c10062 0x174c1c8819a814f) (w 0x73404e40a98a8a 0x2a4013409d8222 0x43c2d482b51266 0xf52013c1110062))) (q (q (w 0x148404981210682 0xa9c5b080790e0e 0xad40e08027126e 0x27408880310bb6) (w 0xf52013c0a7021e 0x1ea454981210c3a 0x444018810f056a 0x1e605380270546)) (q (w 0xf52013c3e1004d 0xd0401380a10242 0x70403c81d50a42 0x43c08885db056a) (w 0x282013c031014e 0x43c0138093027e 0x44410a4027814e 0x28d44454079804e)))) (q (q (q (w 0x193a025c1c10096 0x13ca04ec5350d36 0x704014809d0096 0x4fc0a08121004e) (w 0x44403c80bb0276 0x28743534027814e 0x6a41b283528097 0x2761a8846280f3)) (q (w 0x17642c680790ba2 0xabc4d4828f01ae 0x8c01885a90482 0xd2421e4079804e) (w 0x35c2ec858d0ba2 0x704271828f023a 0xc42d48241055e 0x1cc4ee80270046))) (q (q (w 0x172c03c8165047e 0x9c01180310b52 0x287404b828680e7 0x9041578905023a) (w 0x9c01880230b52 0xe3450d8a1c80f3 0x1bd403d81130482 0xa3c03c806300c2)) (q (w 0x9c01880230b52 0x205c2c681fc8143 0x18437a85d70142 0x704147807900c6) (w 0x8c2d48241055e 0x1e601885d1004e 0x89c049820104c9 0xcc03980788143))))))))) (q (q (q (q (q (q (q (w 0x177c0bd835e80e7 0x9c10284e50062 0xc402185d080f3 0x10bc0f180c68087) (w 0x2dc2878035071e 0x9c01180310b52 0x2a60188418814f 0x92c05180710449)) (q (w 0xcc2e98b7311b6 0xabc021838d0152 0x9c01185a9014e 0xf7404c40438062) (w 0x16a40e082090772 0xcc01380230062 0x704452809880e3 0xe3401380230b52))) (q (q (w 0xc402185d300e2 0x16a2021c0730242 0x174c0138023034e 0x1c601880430bbe) (w 0x892039c0b309e9 0x177c03880730142 0xc42d485d30086 0xca021c0270046)) (q (w 0x10c124815705ae 0xc401380230b52 0x2dc02582ae8067 0x5bc11280970146) (w 0x9c01185a90086 0xc42eb804b8062 0x287403c809880e3 0xcc0388247006a)))) (q (q (q (w 0xc42d480430bae 0x175a019c0270046 0x9241238a1d00f2 0x10c01380230b52) (w 0x16a404c80350062 0x1c601380230062 0x2dc02d404b8096 0x5bc2eb804b044a)) (q (w 0x8c01885a90086 0xc60198071004e 0xd443014033800a 0x7740f6859b1556) (w 0x88c00386010c16 0x6d40198737029e 0xdd41b840438062 0x1ddc42885090b36))) (q (q (w 0x2cc0da81c109ca 0x10c018858d02da 0x28e44b286788097 0x16e27280bf0c7e) (w 0x16c32283750c5d 0x65c03e844502e2 0xc40e084e50096 0x12e0b7816d0066)) (q (w 0xdc41a884630c19 0x21343bb88511136 0x12c06b80e70e62 0x10c0598031036a) (w 0x29a435485088097 0x6d407380ab10a2 0xbdc02180b3012e 0x11202dc04b0062))))) (q (q (q (q (w 0x6d44b088510646 0x10c05180b3012e 0x88401883eb05ee 0x254428c40458096) (w 0x8140e084110d52 0x8dc1634071804e 0x9c10280710ab2 0x1c613e8121038a)) (q (w 0x1c431a82bf0a51 0x46c00580990b5a 0x65c03081c30162 0x78402d8045001a) (w 0x70402582f70442 0x25c0198031040a 0x9c02180a30166 0x1cc421c84708017))) (q (q (w 0x139404b80b3109a 0x39c00580350382 0xd451940338062 0x2741bc800b0126) (w 0x10e0e0830101ae 0x24c2a883910c81 0x2f432040458016 0x12c0a286408097)) (q (w 0x814021850d008a 0xc406f800b0126 0x7b409b4043804e 0xc401380330086) (w 0x4943fb86528067 0x8142ac86450af2 0xc406f800b0126 0x2c04981f3004e)))) (q (q (q (w 0x73c4b340338066 0x24a40e1814704ca 0x4dc0f0827104da 0x2fc1c2863f023a) (w 0x2144317806302ea 0x39406f80330db6 0x9c01a803101ce 0x604019c00b0126)) (q (w 0x11645a86da8087 0x10c01887370636 0xb7a025c00b006a 0xc402580ad0432) (w 0xd402186010066 0x2144022404b8016 0xc4021804b00c2 0x9ea022c00b006a))) (q (q (w 0x12c03087f90066 0xd402180310c02 0x6ec02240358016 0x115201ac04b006a) (w 0xc40cb804308e6 0xfcc3f08592808b 0x63c0e0859b0a12 0xc40cb8043032a)) (q (w 0x8a44f14045808a 0xd601a83930016 0xa7430a824900dd 0x2fc28486f1006a) (w 0x2643fc85410b26 0x9e40f582190e6e 0x114005809304f6 0xd602180330062)))))) (q (q (q (q (q (w 0x86c10b80430359 0xcc018800b006a 0x1d0419e86a48017 0x70450385c10dc2) (w 0x2c2da8005056a 0x2e01880270046 0x9e070802382fa 0x8a018c00b04c1)) (q (w 0x2c22640338d5e 0x10e2278022806b 0x1b9a022c1211021 0x2c162404b879a) (w 0x186005823480b7 0x6ba037c00b07b5 0x84c02c400b8016 0x17602e89f080b3))) (q (q (w 0x252038c47b0671 0x44438440738222 0x1f60b2827680f3 0x82a049c0050e39) (w 0x2af401140098012 0x25e2428022812b 0x2662e083630b55 0x116c32e838d0b39)) (q (w 0x19e423c868d0d0e 0x20c2b1835505e2 0x1a340f4824b03b6 0x1634112867908f2) (w 0x44448a81750bfa 0x20e119862d0c32 0x20e04180b90465 0x14a04ec4790045)))) (q (q (q (w 0x8a029c0e701ba 0x2b407140a18d66 0x29e06f81b08147 0x4a054c2a90609) (w 0xa84544401383ea 0x9428840ab854a 0x962c9859b0b1e 0x1dc195810f0f05)) (q (w 0x1444368841109b2 0xaec22b826b05da 0x18641a98615090e 0x11543818203004a) (w 0x554172818f0a12 0x11fc021402582a2 0x180a012c509004a 0x63c1f98425063a))) (q (q (w 0x166c22c858f0a12 0x2932056c02502a2 0x2b41f18023090a 0x94284815108b2) (w 0x2b62d18022804b 0x164a057c111002a 0x28241ca86f1077e 0x15ca058c8111602)) (q (w 0x15c08384b5014e 0x15e0938121015e 0x130c1d982970ad1 0x2c03b8573045e) (w 0x5409381210b02 0xb72005c0570222 0x119c159820d00ba 0x204154848b00f2))))) (q (q (q (q (w 0x15c00588110fae 0x834245400b8242 0x10c00540578fae 0x2e08880150b46) (w 0x15a4597824f16d1 0x11aa02ec12101aa 0x213c03a89a901be 0x354093805d0b12)) (q (w 0x8a02ec1210016 0x99c02cc6af00b2 0x206085802280eb 0x17408880750029) (w 0x4744c685ce80bb 0x4440db40758242 0xe7c0898386814f 0x69403e8109065a))) (q (q (w 0x16240558a8911b2 0x2d24037407d9022 0x1dc03e872b0152 0x29c02185350a4e) (w 0x2c02e8a8700ea 0x2a1a005c1210262 0x120c011405d8512 0x113c088801500df)) (q (w 0xa9401d800880fb 0x131c00f84eb0026 0x48411880751022 0x26005805d0b12) (w 0x3e40258b8506b9 0x173c036811905aa 0x244425804d0026 0x241c6839f00d6)))) (q (q (q (w 0x1f403b854b0b12 0x1464408854d067e 0x2c090805d0462 0x15c27880228013) (w 0x1f403b80090b46 0x54090800b00ba 0x1ec437940098222 0xe541338971120e)) (q (w 0x2600480288017 0x94c066818505a1 0x6e443e802c8027 0x8bc090817f0052) (w 0x48436b80770df6 0x94c505401f8012 0x12e03d800f1266 0x1c1c0bf84090045))) (q (q (w 0x5400f8483000a 0x48400489350222 0x7e00480a507de 0x90a026c0630dad) (w 0x8a02ec7df01ea 0xb425a805d1666 0x1bc40ac86f31356 0x68436b803b0096)) (q (w 0x13405287390736 0xb60908009003e 0xeec1d3824505b9 0xb40ad833b010a) (w 0x48436b803b009a 0x29439c801f0342 0xdcc034402d8012 0x83c06880cd074a))))))) (q (q (q (q (q (q (w 0x48436b87a905aa 0x241268161014a 0x4a016c02d0097 0x25c41e7807b0562) (w 0xec052815f02b2 0xac2009c1a10dae 0x3d43b8404d800a 0x1ce4009804d00ba)) (q (w 0xb5416c81a30dae 0x241a009c1a1014a 0x9f41cd8acf006e 0xb44b8844f01ae) (w 0xf3c0d08111002a 0x3c38281210012 0x7c025801304a6 0x1bc2007c0090242))) (q (q (w 0x4c12b856500c2 0x3c00f802d0096 0x68409086d70076 0x6c36b400f8012) (w 0x484004802d001e 0x3e09089b48013 0x17cc29881350ca5 0xfe409083948027)) (q (w 0x4a2007c009001e 0x2401780a507de 0x7e09080490037 0x48408e88110071) (w 0xe8a016c01b0012 0xb400480a50116 0x7e00d8a09003e 0x2400780450081)))) (q (q (q (w 0xfe40528121178a 0x2600d801f0012 0x2405883dd0a21 0x163c4b880250b66) (w 0x2d409c897100ca 0x4e40058a09008e 0x1bd422c80808017 0xe544088a090e06)) (q (w 0x2e005809f0272 0xf4007c10f156d 0x191c20f80230bb2 0x176408885bf0216) (w 0xf400786ae8037 0x44434a8023001f 0x963578034803f 0x17d2016cb410045))) (q (q (w 0x28d42e0400f801e 0x16a01bc5b10ace 0x41c01140418396 0x11e0d38224808b) (w 0x11e02380b909e9 0x892012c025055d 0xd4c124816f0706 0xaba024c209011a)) (q (w 0x22403c404b812e 0x1ba026c3d706a6 0x94c02b405b889e 0x163402640578fae) (w 0x13435780ac809b 0x41c056405d80b6 0x19608585cc80c3 0x1624209810b0181))))) (q (q (q (q (w 0x19241f6857c80d3 0x1a416485db0d0e 0x7c030804500ca 0x16d2022c02900ba) (w 0xb202ec5c71736 0x1140888b290222 0x2c1402b892680c3 0x16d401986fb162a)) (q (w 0x17141bd82af00ee 0x17042d8801d009a 0x17408885b70e16 0x4442d885b70b82) (w 0x7ba022c04500c2 0x13042ed852116ba 0x11409f81410046 0xd4a00fc5a3003e))) (q (q (w 0x742c683d7108e 0x7602d801f0222 0x148200fc10b0ad1 0x7c08585e10206) (w 0x1140a0813b0046 0x176a00ec6af003a 0x1abc011801d0216 0x2420a401d8052)) (q (w 0x2424480328013 0x16642da401d803a 0x4ec2b3801b0b62 0x16a400a85b7008a) (w 0x4a200dc111003a 0x48401c83f9078e 0x6c04c401d80be 0x28242ba401f80b2)))) (q (q (q (w 0x822014c3f90de6 0x9fa01cc92f13e2 0xda022c0d700a6 0x1642e3801f0016) (w 0x7e59480328017 0xc7404381ab0d85 0x2dc4b58645018e 0xcc21a847f168a)) (q (w 0x21c361805f0c3a 0x2dc033896b018e 0x32200fc025003e 0x14402382290126) (w 0x28c4e986c30bf6 0x16400d85ab003e 0x17ac2c28082804b 0x3bc2918a0d083a))) (q (q (w 0x1b0c039802b01e2 0x2dc05189d3023a 0xae02c801b0b56 0xcc015834507b9) (w 0x7c00d85e7004a 0x1214357808e804b 0x6c2f98025055e 0x1aec02c802c804b)) (q (w 0x1dc2c6818a8057 0x2e00f802b0016 0x1e5c13281991251 0x245444d81e50126) (w 0x144000806313ee 0xddc526801b0146 0x8f42c680488057 0x173413985e0805b)))))) (q (q (q (q (q (w 0x1dfc02281c6806f 0x11605b83770036 0x20c06b81dd030d 0xdc02289f7122a) (w 0x28c0198077005a 0x2c01586af004a 0x2b9c011400b803e 0xde00580591682)) (q (w 0x2d4402082bd0041 0x8c5cb8b370d22 0xc003889b0452 0x9402886b30002) (w 0xe2000c0370016 0xb5c2c680fb0112 0x2e6c3114003864e 0xcc2428b7f16fa))) (q (q (w 0x2c0008003055e 0x2e540114001803e 0x170400f802b1712 0x15f2001c0590002) (w 0x11a430e809f0a02 0x1924016831d0d0e 0x176c04a862700ee 0x1abc00f80590b82)) (q (w 0x6000867b0006 0xe329809d0cb5 0x424a804b0ca5 0x15d404f84908017) (w 0xb432e828d072e 0x2c32b80770c82 0x17b42e984950006 0x16400085b70036)))) (q (q (q (w 0x12540014001803e 0x540908bbb00a2 0x2412001c0590002 0xfe4009861d066e) (w 0x24090801b092e 0xc02c8001002a 0x1ffc01d84428007 0x2e12586c5120a)) (q (w 0xd8403981330051 0x2c0ef802f01d6 0x226a005c1211776 0x290c03f80dd0496) (w 0x6c005812907f2 0xc02c80150242 0x2ee430540038002 0x4bc2a5890500aa))) (q (q (w 0x1c00481210856 0x4cc302400b8bfe 0x183c00582bd0a96 0x6c2f28059002a) (w 0x1bca000c0030002 0xe41a9400389ea 0x4e13380008017 0x200ac0e70001)) (q (w 0x394000401b81be 0x861b88000803f 0x241a012c3850001 0x1b1c00040138026) (w 0xae23880008053 0x2016c2390001 0x13c0004033843e 0x160028000806f))))) (q (q (q (q (w 0x1592000c0190001 0x2adc01140038006 0xf404d800a8033 0x5c011400b889e) (w 0x1422780a08073 0xf600280a08077 0xde12c8555006d 0x26d4225859f1791)) (q (w 0x6c00a8029121a 0xc0403883e9006e 0x2bdc59e8b3b045a 0xad401e800f121e) (w 0x1acc013803b000a 0xcc009400f800a 0x74017811b136a 0x60908001005a))) (q (q (w 0x400286b30031 0x6040284001801e 0x5d40218024801f 0x5400f80030166) (w 0xe00286b3001e 0xd4440b8493080d 0x163432a802b07e6 0x194c1808641002e)) (q (w 0xc32d861f0c62 0x600080050d66 0x1634011800b156d 0x60028ae70002) (w 0x163401582ad0071 0x1c000c001000a 0x1617280008007 0x2003c00d0001)))) (q (q (w 0x674000400b8022 0x180431b82e0801b 0xd401040098012 0x3e01f85af0c02) (w 0x428880090c09 0xc40058003000e 0x3c00085ff001a 0x4002858d001a)) (w 0x3800b0006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h79 h87 h95 h109 h112 h119 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u87 Z2841 87) 119) 127)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z4082⟩,⟨(R u65 Z446 65),Z1502,(R u63 Z3030 63),(R Z4161 u117 117)⟩,⟨Z713,Z1763,Z3493,Z713⟩,⟨(R u82 Z1000 82),Z2198,Z3959,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R (R Z2721 u55 55) u181 181),(R Z4107 u103 103)⟩,⟨(R u79 Z543 79),Z1538,(R Z3096 u188 188),(R u79 Z543 79)⟩,⟨Z777,(R (R (R Z1904 u103 103) u109 109) u117 117),Z3902,Z777⟩,⟨(R u82 Z1109 82),Z2253,Z4012,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1425,Z2912,(R (R Z4124 u109 109) u112 112)⟩,⟨Z597,(R Z1629 u160 160),(R u63 Z3139 63),Z597⟩,⟨(R u79 Z811 79),Z2021,Z3921,(R u79 Z811 79)⟩,⟨(R u119 (R u87 Z1174 87) 119),Z2333,(R Z4046 u120 120),(R u119 (R u87 Z1174 87) 119)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1444,Z2992,(R Z4142 u115 115)⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),(R u63 Z3237 63),Z650⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),Z3938,(R u82 Z907 82)⟩,⟨Z1262,(R u63 Z2399 63),Z4064,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),(R (R Z2616 u55 55) u179 179),(R Z4091 u115 115)⟩,⟨(R u65 Z452 65),Z1509,(R u63 Z3037 63),Z4165⟩,⟨Z721,(R u34 Z1810 34),Z3637,Z721⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3987,(R u82 Z1010 82)⟩⟩,⟨⟨Z172,Z1394,Z2755,(R Z4111 u103 103)⟩,⟨Z547,Z1542,(R (R Z3119 u123 123) u128 128),Z547⟩,⟨Z791,(R u98 Z1942 98),Z3907,Z791⟩,⟨(R u82 Z1120 82),Z2269,Z4034,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1429,(R Z2938 u185 185),(R (R Z4129 u109 109) u120 120)⟩,⟨Z610,Z1643,(R Z3199 u190 190),Z610⟩,⟨(R Z829 u112 112),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3926,(R Z829 u112 112)⟩,⟨Z1200,Z2345,Z4050,Z1200⟩⟩,⟨⟨Z385,(R Z1470 u157 157),Z2998,Z4149⟩,⟨(R Z669 u109 109),(R u34 (R Z1729 u2 2) 34),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R Z669 u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z2152 98),Z3945,(R u82 Z914 82)⟩,⟨Z1268,(R Z2458 u176 176),Z4068,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1332 82),Z2652,Z4098⟩,⟨(R Z509 u66 66),Z1527,Z3079,(R Z509 u66 66)⟩,⟨(R u79 Z755 79),(R u98 Z1829 98),Z3756,(R u79 Z755 79)⟩,⟨(R u87 Z1051 87),Z2230,Z3996,(R u87 Z1051 87)⟩⟩,⟨⟨(R Z190 u66 66),Z1406,(R (R Z2800 u117 117) u120 120),(R Z4115 u112 112)⟩,⟨Z554,Z1551,(R u63 Z3125 63),Z554⟩,⟨Z795,Z1955,(R Z3912 u115 115),Z795⟩,⟨(R u87 Z1158 87),(R Z2297 u173 173),(R Z4038 u103 103),(R u87 Z1158 87)⟩⟩,⟨⟨(R Z295 u66 66),Z1436,(R (R Z2961 u123 123) u125 125),(R Z4134 u112 112)⟩,⟨Z614,(R Z1653 u95 95),Z3222,Z614⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,(R Z3930 u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u87 Z1213 87),(R (R Z2377 u109 109) u112 112),(R Z4055 u109 109),(R u87 Z1213 87)⟩⟩,⟨⟨Z402,Z1490,Z3015,(R (R Z4153 u115 115) u117 117)⟩,⟨Z701,(R u98 Z1735 98),(R u63 Z3268 63),Z701⟩,⟨(R u87 Z949 87),(R u98 Z2160 98),Z3950,(R u87 Z949 87)⟩,⟨Z1280,Z2488,Z4072,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1370,Z2665,Z4102⟩,⟨Z522,Z1533,Z3091,Z522⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1841 98),Z3895,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1074 u117 117),Z2240,(R Z4005 u115 115),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1415,(R (R Z2880 u55 55) u184 184),(R Z4120 u120 120)⟩,⟨Z558,(R u63 Z1566 63),(R u63 Z3135 63),Z558⟩,⟨(R u79 Z805 79),(R (R Z1984 u55 55) u167 167),Z3916,(R u79 Z805 79)⟩,⟨(R u119 (R u87 Z1165 87) 119),Z2329,Z4042,(R u119 (R u87 Z1165 87) 119)⟩⟩,⟨⟨(R u87 Z329 87),Z1440,Z2966,(R Z4138 u112 112)⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z628⟩,⟨(R u82 Z901 82),(R Z2111 u109 109),(R Z3934 u115 115),(R u82 Z901 82)⟩,⟨Z1225,(R u63 Z2388 63),(R Z4060 u117 117),Z1225⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),(R u63 Z3023 63),(R Z4157 u115 115)⟩,⟨Z705,(R u98 Z1740 98),(R u63 Z3272 63),Z705⟩,⟨(R u18 Z981 18),(R Z2191 u171 171),(R Z3955 u115 115),(R u18 Z981 18)⟩,⟨Z1286,(R u34 (R u18 Z2560 18) 34),Z4076,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),(R Z4084 u109 109)⟩,⟨(R u65 Z447 65),Z1503,(R u63 Z3031 63),(R Z4162 u120 120)⟩,⟨Z718,Z1781,Z3495,Z718⟩,⟨(R u82 Z1007 82),Z2200,Z3960,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),(R (R Z2724 u55 55) u181 181),(R (R Z4108 u103 103) u115 115)⟩,⟨(R u79 Z544 79),Z1539,Z3111,(R u79 Z544 79)⟩,⟨Z788,Z1905,Z3903,Z788⟩,⟨(R u82 Z1113 82),Z2257,Z4013,(R u82 Z1113 82)⟩⟩,⟨⟨Z244,Z1426,(R Z2933 u185 185),(R Z4126 u109 109)⟩,⟨Z601,(R Z1630 u160 160),(R u63 Z3140 63),Z601⟩,⟨Z814,Z2025,Z3923,Z814⟩,⟨(R (R u87 Z1176 87) u95 95),Z2339,Z4047,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1445,Z2994,(R Z4144 u117 117)⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),(R u63 Z3240 63),Z652⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3939,(R u82 Z909 82)⟩,⟨Z1264,Z2448,Z4065,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1328 82),(R (R Z2619 u55 55) u179 179),(R Z4092 u115 115)⟩,⟨Z455,Z1510,Z3071,Z4166⟩,⟨Z723,(R u98 Z1826 98),Z3639,Z723⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3988,(R u82 Z1011 82)⟩⟩,⟨⟨Z173,Z1400,Z2767,(R Z4112 u103 103)⟩,⟨Z548,Z1545,(R (R Z3120 u123 123) u128 128),Z548⟩,⟨Z792,(R u98 Z1943 98),(R Z3908 u109 109),Z792⟩,⟨(R u82 Z1121 82),(R Z2270 u112 112),Z4035,(R u82 Z1121 82)⟩⟩,⟨⟨Z289,Z1430,Z2948,(R Z4130 u109 109)⟩,⟨Z611,Z1644,(R Z3200 u190 190),Z611⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3927,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1202,Z2374,Z4052,Z1202⟩⟩,⟨⟨Z389,Z1478,Z3003,Z4150⟩,⟨Z671,(R u98 Z1730 98),(R u63 Z3265 63),Z671⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),Z3946,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,(R Z2459 u176 176),(R Z4069 u109 109),Z1273⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1341,Z2653,Z4099⟩,⟨(R Z510 u66 66),Z1528,Z3085,(R Z510 u66 66)⟩,⟨(R u79 Z761 79),(R u98 Z1836 98),Z3823,(R u79 Z761 79)⟩,⟨(R u87 Z1052 87),Z2233,(R Z3998 u109 109),(R u87 Z1052 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1407,(R (R Z2801 u117 117) u120 120),Z4117⟩,⟨(R u79 Z555 79),Z1552,(R u63 Z3126 63),(R u79 Z555 79)⟩,⟨Z796,(R (R Z1979 u55 55) u167 167),(R Z3913 u117 117),Z796⟩,⟨(R u119 (R u87 Z1159 87) 119),(R Z2299 u173 173),Z4039,(R u119 (R u87 Z1159 87) 119)⟩⟩,⟨⟨(R Z299 u66 66),Z1437,(R Z2962 u123 123),(R (R Z4135 u112 112) u115 115)⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z615⟩,⟨(R u82 (R u65 Z864 65) 82),Z2086,(R Z3931 u112 112),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u87 Z1214 87),(R (R Z2378 u109 109) u112 112),(R Z4056 u112 112),(R u87 Z1214 87)⟩⟩,⟨⟨Z403,(R Z1494 u95 95),Z3016,(R (R Z4154 u115 115) u120 120)⟩,⟨Z702,(R u98 Z1736 98),(R u63 Z3269 63),Z702⟩,⟨Z951,(R u98 Z2161 98),(R Z3951 u109 109),Z951⟩,⟨Z1282,Z2499,(R Z4073 u115 115),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1375,Z2693,(R Z4103 u103 103)⟩,⟨(R u79 Z539 79),Z1534,(R Z3092 u188 188),(R u79 Z539 79)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1852,Z3896,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2241,(R Z4006 u115 115),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1421,(R (R Z2881 u55 55) u184 184),Z4121⟩,⟨Z562,Z1606,(R u63 Z3136 63),Z562⟩,⟨(R u79 Z806 79),Z2011,Z3917,(R u79 Z806 79)⟩,⟨(R u87 Z1167 87),Z2330,Z4043,(R u87 Z1167 87)⟩⟩,⟨⟨(R u79 Z331 79),Z1441,Z2977,(R Z4139 u112 112)⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z3232 63),(R u79 Z645 79)⟩,⟨(R u82 Z902 82),(R Z2112 u109 109),(R Z3935 u117 117),(R u82 Z902 82)⟩,⟨(R Z1234 u120 120),(R u63 Z2390 63),(R Z4061 u120 120),(R Z1234 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R u63 Z3024 63),(R (R Z4158 u117 117) u120 120)⟩,⟨Z707,(R u98 Z1742 98),(R u63 Z3273 63),Z707⟩,⟨(R u82 Z997 82),(R Z2193 u171 171),(R Z3956 u117 117),(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z4077,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),Z2597,(R Z4086 u112 112)⟩,⟨(R u65 Z449 65),Z1504,(R u63 Z3035 63),(R Z4163 u120 120)⟩,⟨Z719,(R (R Z1793 u103 103) u115 115),Z3496,Z719⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),Z3984,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R (R Z2726 u55 55) u181 181),(R (R Z4109 u103 103) u117 117)⟩,⟨(R u79 Z545 79),Z1540,Z3113,(R u79 Z545 79)⟩,⟨Z789,(R u34 Z1916 34),Z3905,Z789⟩,⟨(R u82 Z1114 82),Z2258,Z4014,(R u82 Z1114 82)⟩⟩,⟨⟨Z275,Z1427,(R Z2934 u185 185),(R (R Z4127 u109 109) u115 115)⟩,⟨Z604,(R Z1631 u160 160),Z3177,Z604⟩,⟨Z815,Z2028,Z3924,Z815⟩,⟨Z1182,Z2341,Z4048,Z1182⟩⟩,⟨⟨Z353,Z1446,Z2995,(R Z4146 u120 120)⟩,⟨(R u79 Z656 79),(R u98 (R u65 Z1694 65) 98),(R u63 Z3243 63),(R u79 Z656 79)⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3942,(R u82 Z910 82)⟩,⟨Z1265,Z2453,Z4066,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1329 82),(R (R Z2620 u55 55) u179 179),(R Z4094 u117 117)⟩,⟨Z486,Z1513,Z3073,Z4167⟩,⟨(R u79 Z751 79),(R u98 Z1827 98),Z3641,(R u79 Z751 79)⟩,⟨Z1021,Z2223,Z3992,Z1021⟩⟩,⟨⟨Z184,Z1401,Z2768,(R Z4113 u103 103)⟩,⟨(R u79 Z550 79),Z1546,(R Z3121 u123 123),(R u79 Z550 79)⟩,⟨Z793,(R u98 Z1948 98),(R Z3909 u112 112),Z793⟩,⟨Z1126,(R Z2271 u112 112),Z4036,Z1126⟩⟩,⟨⟨Z293,Z1432,(R (R Z2959 u123 123) u125 125),(R Z4131 u109 109)⟩,⟨Z612,Z1646,(R Z3201 u190 190),Z612⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3928 u103 103),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u87 Z1210 87),Z2375,(R Z4053 u103 103),(R u87 Z1210 87)⟩⟩,⟨⟨Z400,Z1479,Z3004,Z4151⟩,⟨Z699,(R u98 Z1731 98),(R u63 Z3266 63),Z699⟩,⟨Z917,(R u98 Z2157 98),Z3948,Z917⟩,⟨Z1274,(R Z2460 u176 176),(R Z4070 u112 112),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1364 u155 155),Z2654,Z4100⟩,⟨(R Z511 u66 66),Z1529,Z3086,(R Z511 u66 66)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1839 98),Z3848,(R (R u79 Z771 79) u95 95)⟩,⟨Z1057,Z2235,(R Z4000 u112 112),Z1057⟩⟩,⟨⟨(R Z193 u66 66),Z1412,(R (R Z2802 u117 117) u120 120),(R Z4118 u115 115)⟩,⟨(R u79 Z556 79),(R u63 Z1557 63),(R u63 Z3127 63),(R u79 Z556 79)⟩,⟨Z797,(R (R Z1982 u55 55) u167 167),(R Z3914 u120 120),Z797⟩,⟨(R u87 Z1161 87),(R Z2300 u173 173),(R Z4040 u109 109),(R u87 Z1161 87)⟩⟩,⟨⟨Z300,Z1438,(R (R Z2964 u123 123) u125 125),(R (R Z4136 u112 112) u117 117)⟩,⟨Z616,(R (R Z1655 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),Z616⟩,⟨(R u82 (R u65 Z866 65) 82),Z2093,Z3932,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u87 Z1216 87),(R (R Z2379 u109 109) u112 112),Z4058,(R u87 Z1216 87)⟩⟩,⟨⟨Z404,(R (R Z1495 u95 95) u125 125),Z3017,(R Z4155 u115 115)⟩,⟨Z703,(R u98 Z1737 98),(R u63 Z3270 63),Z703⟩,⟨(R u87 Z960 87),(R u98 Z2163 98),(R Z3952 u112 112),(R u87 Z960 87)⟩,⟨Z1283,(R (R Z2537 u115 115) u117 117),(R Z4074 u117 117),Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1381,(R (R Z2694 u115 115) u120 120),(R (R Z4104 u103 103) u109 109)⟩,⟨Z541,Z1535,(R Z3093 u188 188),Z541⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1866,Z3899,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2242,(R Z4008 u117 117),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1423,(R (R Z2883 u55 55) u184 184),Z4122⟩,⟨Z565,Z1623,(R u63 Z3137 63),Z565⟩,⟨(R u79 Z808 79),Z2019,Z3918,(R u79 Z808 79)⟩,⟨(R u119 (R u87 Z1168 87) 119),Z2331,(R Z4044 u115 115),(R u119 (R u87 Z1168 87) 119)⟩⟩,⟨⟨(R u87 Z332 87),Z1442,Z2978,(R Z4140 u112 112)⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1668 1) 34),(R u63 Z3233 63),(R u79 Z646 79)⟩,⟨(R u82 Z903 82),(R Z2115 u109 109),(R Z3936 u120 120),(R u82 Z903 82)⟩,⟨Z1235,(R u63 Z2394 63),Z4062,Z1235⟩⟩,⟨⟨(R u65 Z440 65),Z1500,(R u63 Z3025 63),(R Z4159 u117 117)⟩,⟨Z709,(R u98 (R Z1745 u66 66) 98),(R u63 Z3274 63),Z709⟩,⟨(R u82 Z998 82),(R Z2195 u171 171),(R Z3957 u120 120),(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2577 82) 98),Z4078,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u82 Z1323 82),(R (R Z2615 u55 55) u179 179),Z4090⟩,⟨(R u65 Z450 65),Z1507,(R u63 Z3036 63),(R Z4164 u120 120)⟩,⟨Z720,(R (R Z1795 u103 103) u115 115),Z3585,Z720⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3986,(R u82 Z1009 82)⟩⟩,⟨⟨Z139,(R (R Z1393 u95 95) u123 123),Z2753,(R (R Z4110 u103 103) u120 120)⟩,⟨Z546,Z1541,(R (R Z3118 u123 123) u128 128),Z546⟩,⟨Z790,(R u98 Z1936 98),(R Z3906 u103 103),Z790⟩,⟨(R u82 Z1115 82),Z2259,Z4016,(R u82 Z1115 82)⟩⟩,⟨⟨Z276,Z1428,(R Z2935 u185 185),(R (R Z4128 u109 109) u117 117)⟩,⟨Z607,(R Z1632 u160 160),(R Z3198 u190 190),Z607⟩,⟨Z817,Z2031,Z3925,Z817⟩,⟨Z1197,Z2343,Z4049,Z1197⟩⟩,⟨⟨Z383,Z1447,Z2997,Z4148⟩,⟨(R u79 Z658 79),(R u98 (R u65 Z1695 65) 98),(R u63 Z3246 63),(R u79 Z658 79)⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3944,(R u82 Z912 82)⟩,⟨Z1267,(R Z2456 u176 176),(R Z4067 u103 103),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1331 82),Z2647,(R Z4096 u120 120)⟩,⟨Z497,Z1516,Z3075,Z497⟩,⟨(R u79 Z752 79),(R u98 Z1828 98),Z3703,(R u79 Z752 79)⟩,⟨Z1023,Z2229,(R Z3994 u103 103),Z1023⟩⟩,⟨⟨Z185,Z1404,Z2799,(R Z4114 u109 109)⟩,⟨(R u79 Z551 79),Z1547,(R (R Z3122 u123 123) u128 128),(R u79 Z551 79)⟩,⟨Z794,(R u98 Z1949 98),Z3911,Z794⟩,⟨(R u87 Z1156 87),(R Z2275 u112 112),Z4037,(R u87 Z1156 87)⟩⟩,⟨⟨(R Z294 u66 66),Z1433,(R (R Z2960 u123 123) u125 125),(R Z4132 u109 109)⟩,⟨Z613,Z1649,Z3221,Z613⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3929,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u87 Z1211 87),(R (R Z2376 u109 109) u112 112),Z4054,(R u87 Z1211 87)⟩⟩,⟨⟨Z401,Z1481,Z3013,Z4152⟩,⟨Z700,(R u98 Z1732 98),(R u63 Z3267 63),Z700⟩,⟨(R u87 Z948 87),(R u98 Z2158 98),(R Z3949 u103 103),(R u87 Z948 87)⟩,⟨Z1277,(R Z2461 u176 176),Z4071,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1369,Z2664,Z4101⟩,⟨Z512,Z1530,Z3087,Z512⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1840 98),Z3849,(R (R u79 Z772 79) u111 111)⟩,⟨(R u87 Z1063 87),Z2236,Z4004,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z221 65),Z1413,Z2871,(R Z4119 u117 117)⟩,⟨(R u79 Z557 79),(R u63 Z1560 63),(R u63 Z3128 63),(R u79 Z557 79)⟩,⟨(R u79 Z804 79),(R (R Z1983 u55 55) u167 167),Z3915,(R u79 Z804 79)⟩,⟨(R u119 (R u87 Z1162 87) 119),(R Z2302 u173 173),(R Z4041 u112 112),(R u119 (R u87 Z1162 87) 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1439,Z2965,(R (R Z4137 u112 112) u120 120)⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z618⟩,⟨(R u18 (R Z900 u2 2) 18),Z2106,Z3933,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1222,(R u63 Z2385 63),(R Z4059 u115 115),Z1222⟩⟩,⟨⟨Z405,(R (R Z1496 u95 95) u125 125),(R u63 Z3019 63),(R Z4156 u115 115)⟩,⟨Z704,(R u98 Z1739 98),(R u63 Z3271 63),Z704⟩,⟨(R Z967 u115 115),Z2170,Z3954,(R Z967 u115 115)⟩,⟨Z1285,(R u34 (R u18 Z2551 18) 34),(R Z4075 u120 120),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1388 u95 95),(R (R Z2696 u115 115) u120 120),(R (R Z4105 u103 103) u112 112)⟩,⟨Z542,Z1536,(R Z3094 u188 188),Z542⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z1899 u103 103) u109 109) u117 117),Z3901,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2252,(R Z4010 u120 120),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1424,(R (R Z2884 u55 55) u184 184),Z4123⟩,⟨Z594,(R Z1628 u160 160),(R u63 Z3138 63),Z594⟩,⟨(R u79 Z809 79),Z2020,Z3920,(R u79 Z809 79)⟩,⟨(R u119 (R u87 Z1171 87) 119),Z2332,(R Z4045 u117 117),(R u119 (R u87 Z1171 87) 119)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1443,Z2990,(R Z4141 u115 115)⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1669 1) 34),(R u63 Z3236 63),(R u79 Z647 79)⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3937,(R u82 Z906 82)⟩,⟨Z1248,(R u63 Z2396 63),Z4063,Z1248⟩⟩,⟨⟨(R u65 Z443 65),Z1501,(R u63 Z3029 63),(R Z4160 u117 117)⟩,⟨Z711,Z1746,Z3328,Z711⟩,⟨(R u82 Z999 82),(R Z2196 u171 171),Z3958,(R u82 Z999 82)⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2583 82) 98),(R Z4080 u103 103),(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
