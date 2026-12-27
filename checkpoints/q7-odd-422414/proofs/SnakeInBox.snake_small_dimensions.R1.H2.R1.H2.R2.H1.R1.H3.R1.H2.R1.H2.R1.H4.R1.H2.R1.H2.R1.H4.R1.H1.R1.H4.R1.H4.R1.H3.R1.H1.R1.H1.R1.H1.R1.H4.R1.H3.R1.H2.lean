import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1302394 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1053954476615417994) (lf 12483584058) (lf 1138823)) (node (lf 102815008792731) (lf 6376087639) (lf 983126) (lf 102815008792731)) (node (lf 8633913990596238000266) (lf 132507057856721) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4501284810151336165402) (lf 13087408144) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 900803498022609030) (lf 1712209) (lf 11677679662) (lf 900803498022609030)) (node (lf 10671579279) (lf 893029) (lf 138553498501216) (lf 10671579279)) (node (lf 96768768688270) (lf 576527280542384184) (lf 96768768688270) (lf 96768768688270)) (node (lf 139100906021045) (lf 102264782405656) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 113811198713999) (lf 16443449557) (lf 12483084346) (lf 113811198713999)) (node (lf 1466531) (lf 129758144512202) (lf 16107061360) (lf 1466531)) (node (lf 16174686377) (lf 4722929499900524331068) (lf 16174686377) (lf 16174686377)) (node (lf 1515697) (lf 102265050841116) (lf 1515697) (lf 1515697))) (node (node (lf 12013756563) (lf 1810525) (lf 16913031292) (lf 12013756563)) (node (lf 15637749927) (lf 8855504637150434525356) (lf 15637749927) (lf 15637749927)) (node (lf 1515699) (lf 8658067553) (lf 1515699) (lf 1515699)) (node (lf 56630687899719) (lf 102265185058846) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1204363) (lf 14832771277) (lf 1335386) (lf 1204363)) (node (lf 102815008776331) (lf 6375989279) (lf 835674) (lf 102815008776331)) (node (lf 15906218155) (lf 132506990543024) (lf 15906218155) (lf 15906218155)) (node (lf 103366643826858) (lf 123154966773776) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11476885643) (lf 62128917192721) (lf 11677777966) (lf 11476885643)) (node (lf 1302681) (lf 2007269) (lf 1876082) (lf 1302681)) (node (lf 62125695688721) (lf 8389615723) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980091061) (lf 10201284632) (lf 16980091061) (lf 16980091061))) (node (node (lf 96217938911367) (lf 423386749323591702) (lf 12483231802) (lf 96217938911367)) (node (lf 1417385) (lf 1941613) (lf 16912449650) (lf 1417385)) (node (lf 12550840499) (lf 139104060407996) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 10469720092) (lf 1728707) (lf 1728707))) (node (node (lf 10268893331) (lf 68725987057693) (lf 13825261646) (lf 10268893331)) (node (lf 1400875) (lf 7584211047) (lf 1400875) (lf 1400875)) (node (lf 1466535) (lf 3350935) (lf 1466535) (lf 1466535)) (node (lf 14027399367) (lf 10603905054) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1597587) (lf 4058707078566841499662) (lf 16107462768) (lf 1597587)) (node (lf 837755303000948874) (lf 576514084926357584) (lf 983130) (lf 837755303000948874)) (node (lf 8707709976289488486540) (lf 2007157) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1548349) (lf 131951059927056) (lf 1548349) (lf 1548349))) (node (node (lf 918820095555379338) (lf 132506252353743) (lf 11677925422) (lf 918820095555379338)) (node (lf 1286289) (lf 132506789159081) (lf 16107044966) (lf 1286289)) (node (lf 11879702697) (lf 8255332443) (lf 11879702697) (lf 11879702697)) (node (lf 139100905906333) (lf 128653061865496) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 6420178585566483398790) (lf 66526426882073) (lf 1597530) (lf 6420178585566483398790)) (node (lf 1876149) (lf 139104396091627) (lf 1876149) (lf 1876149)) (node (lf 12416622771) (lf 1007727) (lf 12416622771) (lf 12416622771)) (node (lf 1679555) (lf 128653330300956) (lf 1679555) (lf 1679555))) (node (node (lf 10671546503) (lf 139103053717661) (lf 138552290541646) (lf 10671546503)) (node (lf 102815948431499) (lf 7449960527) (lf 102815948431499) (lf 102815948431499)) (node (lf 1515577) (lf 3342661) (lf 1515577) (lf 1515577)) (node (lf 14564335817) (lf 10604036126) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13355835527) (lf 114363102478534) (lf 102266258800686) (lf 13355835527)) (node (lf 423372451913875478) (lf 15101272273) (lf 128657893703776) (lf 423372451913875478)) (node (lf 97318524510351) (lf 139104664330421) (lf 97318524510351) (lf 97318524510351)) (node (lf 12685107381) (lf 85772107743256) (lf 12685107381) (lf 12685107381))) (node (node (lf 43432789811215) (lf 8265082710607389065360) (lf 12482953274) (lf 43432789811215)) (node (lf 1843345) (lf 4501501009324950700106) (lf 131957099724906) (lf 1843345)) (node (lf 16174686383) (lf 8255135803) (lf 16174686383) (lf 16174686383)) (node (lf 4228243487) (lf 138548666662936) (lf 4228243487) (lf 4228243487))) (node (node (lf 10134659219) (lf 4501428942933745877066) (lf 15705071722) (lf 10134659219)) (node (lf 11745419399) (lf 139104396091597) (lf 11745419399) (lf 11745419399)) (node (lf 16443187381) (lf 778303) (lf 16443187381) (lf 16443187381)) (node (lf 1745101) (lf 138548935098396) (lf 1745101) (lf 1745101))) (node (node (lf 32437673631771) (lf 6510338139) (lf 835670) (lf 32437673631771)) (node (lf 129205167022219) (lf 1974385) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515673) (lf 86871082516496) (lf 1515673) (lf 1515673)) (node (lf 58829979639883) (lf 10604183582) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1204359) (lf 14027432139) (lf 1597603) (lf 1204359)) (node (lf 102814874558611) (lf 6376087631) (lf 16912449622) (lf 102814874558611)) (node (lf 8633913991695749628042) (lf 132507057660081) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103916399648939) (lf 113259361976336) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403045515) (lf 62128917192783) (lf 123156980039726) (lf 10403045515)) (node (lf 10671546511) (lf 1876195) (lf 1876070) (lf 10671546511)) (node (lf 96768768655502) (lf 576527280542253112) (lf 96768768655502) (lf 96768768655502)) (node (lf 139100906021037) (lf 13087473688) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 96217938911371) (lf 16443482325) (lf 128655343566906) (lf 96217938911371)) (node (lf 1859747) (lf 129758144512170) (lf 16107110512) (lf 1859747)) (node (lf 16174686353) (lf 139104597410012) (lf 16174686353) (lf 16174686353)) (node (lf 12617973936) (lf 13087506460) (lf 12617973936) (lf 12617973936))) (node (node (lf 7748434236364146507923) (lf 68725987057755) (lf 13825130574) (lf 7748434236364146507923)) (node (lf 12416589993) (lf 9298226494919463764140) (lf 12416589993) (lf 12416589993)) (node (lf 12416508055) (lf 8658034801) (lf 12416508055) (lf 12416508055)) (node (lf 56630687948871) (lf 10603749406) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335435) (lf 15906513101) (lf 15033720928) (lf 1335435)) (node (lf 711654513434574986) (lf 1843297) (lf 15704342618) (lf 711654513434574986)) (node (lf 12685025453) (lf 132506722107568) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826842) (lf 15369109520) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13624369291) (lf 132505178595533) (lf 128654538260526) (lf 13624369291)) (node (lf 1302673) (lf 495453140528185382) (lf 1876088) (lf 1302673)) (node (lf 11879702701) (lf 8389615707) (lf 11879702701) (lf 11879702701)) (node (lf 12684992669) (lf 123155503644696) (lf 12684992669) (lf 12684992669))) (node (node (lf 113810124955783) (lf 423386749323493398) (lf 138550948364346) (lf 113810124955783)) (node (lf 1482921) (lf 68727060930667) (lf 16912449656) (lf 1482921)) (node (lf 12148170899) (lf 1056891) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 123155772080156) (lf 1859779) (lf 1859779))) (node (node (lf 10671562903) (lf 139103322218709) (lf 131955220676686) (lf 10671562903)) (node (lf 58827831894059) (lf 7584211023) (lf 58827831894059) (lf 58827831894059)) (node (lf 1466519) (lf 3178789) (lf 1466519) (lf 1466519)) (node (lf 14564270279) (lf 10603937822) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 873787397950750854) (lf 4058707078566841466894) (lf 1335410) (lf 873787397950750854)) (node (lf 14832345243) (lf 576514084926324816) (lf 16912449626) (lf 14832345243)) (node (lf 1433647) (lf 68727597867123) (lf 1433647) (lf 1433647)) (node (lf 68723570860061) (lf 9664610320) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 918828892453732493) (lf 132505178595473) (lf 138550143057966) (lf 918828892453732493)) (node (lf 1843357) (lf 131957033566408) (lf 933990) (lf 1843357)) (node (lf 97318524493969) (lf 8255332411) (lf 97318524493969) (lf 97318524493969)) (node (lf 9298010295745849426076) (lf 131951596797976) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 7600770206283894702214) (lf 66526963769369) (lf 15033983072) (lf 7600770206283894702214)) (node (lf 1026919682631073954) (lf 132507057873101) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12685058227) (lf 1007711) (lf 12685058227) (lf 12685058227)) (node (lf 1679561) (lf 131951865233436) (lf 1679561) (lf 1679561))) (node (node (lf 711652314142883974) (lf 139103053652125) (lf 737366) (lf 711652314142883974)) (node (lf 129205167038635) (lf 7449960495) (lf 129205167038635) (lf 129205167038635)) (node (lf 66524279021593) (lf 3187075) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638077641) (lf 128653464518686) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 11208417415) (lf 114363102478478) (lf 13087653934) (lf 11208417415)) (node (lf 423372451913875470) (lf 123709823844560) (lf 131956428636256) (lf 423372451913875470)) (node (lf 97318524477583) (lf 138554908639412) (lf 97318524477583) (lf 97318524477583)) (node (lf 12685107373) (lf 86871619387416) (lf 12685107373) (lf 12685107373))) (node (node (lf 43433863553039) (lf 8855446076609772716176) (lf 12482986042) (lf 43433863553039)) (node (lf 1008893188419813520) (lf 4501501009324950700074) (lf 15704408170) (lf 1008893188419813520)) (node (lf 11879686289) (lf 4722929499901061333084) (lf 11879686289) (lf 11879686289)) (node (lf 1432179320012783646) (lf 86871887822876) (lf 1432179320012783646) (lf 1432179320012783646))) (node (node (lf 10403111059) (lf 4501428942933745877018) (lf 16107724912) (lf 10403111059)) (node (lf 783718705347707014) (lf 139104396091565) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12685058197) (lf 576527829895462974) (lf 12685058197) (lf 12685058197)) (node (lf 1876173) (lf 10603487262) (lf 1876173) (lf 1876173))) (node (node (lf 50029859676187) (lf 6510338135) (lf 15704342614) (lf 50029859676187)) (node (lf 6862972516324592599178) (lf 4722875450107926216752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531963) (lf 10939924496) (lf 1531963) (lf 1531963)) (node (lf 129206509478091) (lf 138549069316126) (lf 129206509478091) (lf 129206509478091))))) (node (node (node (node (lf 1335431) (lf 14832738507) (lf 13825761358) (lf 1335431)) (node (lf 102814874558603) (lf 6376087583) (lf 15033172058) (lf 102814874558603)) (node (lf 11879686315) (lf 132506990739664) (lf 11879686315) (lf 11879686315)) (node (lf 102816351084699) (lf 9664380944) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11476787339) (lf 53331750412305) (lf 11677769774) (lf 11476787339)) (node (lf 87421510402190) (lf 1908965) (lf 15705350250) (lf 87421510402190)) (node (lf 96218677297294) (lf 576527279736946744) (lf 96218677297294) (lf 96218677297294)) (node (lf 139100906021021) (lf 113259898847256) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 113810124955787) (lf 9003002018649834406036) (lf 131953878499386) (lf 113810124955787)) (node (lf 10773348927599370633250) (lf 129758144315562) (lf 138554572243056) (lf 10773348927599370633250)) (node (lf 8855234388183685070992) (lf 139104597409980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1630403) (lf 113260167282716) (lf 1630403) (lf 1630403))) (node (node (lf 1237015) (lf 53332555816989) (lf 123159127523406) (lf 1237015)) (node (lf 15637815465) (lf 9298240007367613317292) (lf 15637815465) (lf 15637815465)) (node (lf 1515687) (lf 8658034785) (lf 1515687) (lf 1515687)) (node (lf 113812943986823) (lf 13087522846) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 1597579) (lf 15906611405) (lf 1335398) (lf 1597579)) (node (lf 837756402579759250) (lf 4722803383716721393744) (lf 16107044954) (lf 837756402579759250)) (node (lf 15906250925) (lf 549502933931933778) (lf 15906250925) (lf 15906250925)) (node (lf 103366643761306) (lf 9664512016) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 123709085573321) (lf 131953073193006) (lf 13624500363)) (node (lf 1843359) (lf 1908841) (lf 16913309820) (lf 1843359)) (node (lf 97318524526737) (lf 8389615675) (lf 97318524526737) (lf 97318524526737)) (node (lf 16980091053) (lf 15369175064) (lf 16980091053) (lf 16980091053))) (node (node (lf 113811198697607) (lf 66526963769431) (lf 13826023502) (lf 113811198697607)) (node (lf 1482925) (lf 68727060930637) (lf 1482925) (lf 1482925)) (node (lf 12550824083) (lf 1056879) (lf 12550824083) (lf 12550824083)) (node (lf 11953940565911115726914) (lf 15369207836) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10268893319) (lf 139103322218701) (lf 13825359950) (lf 10268893319)) (node (lf 102816082665643) (lf 7584210991) (lf 102816082665643) (lf 102816082665643)) (node (lf 1368215) (lf 3326245) (lf 1368215) (lf 1368215)) (node (lf 15638012103) (lf 123155906297886) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 10134610055) (lf 114912858300559) (lf 1335416) (lf 10134610055)) (node (lf 1302559) (lf 576514084792107088) (lf 15369764960) (lf 1302559)) (node (lf 4058562945784431853582) (lf 68727597867093) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 68723570810909) (lf 9664659472) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1171471) (lf 132506252353741) (lf 13087752250) (lf 1171471)) (node (lf 1253521) (lf 128108407095464) (lf 983142) (lf 1253521)) (node (lf 132503030849705) (lf 8255266907) (lf 132503030849705) (lf 132503030849705)) (node (lf 4228341807) (lf 10201481240) (lf 4228341807) (lf 4228341807))) (node (node (lf 14026940559) (lf 119311240331416) (lf 1876163) (lf 14026940559)) (node (lf 1368103) (lf 132507057873069) (lf 1368103) (lf 1368103)) (node (lf 16443154611) (lf 1007679) (lf 16443154611) (lf 16443154611)) (node (lf 1745097) (lf 10469916700) (lf 1745097) (lf 1745097))) (node (node (lf 1253401) (lf 1008927826794610844) (lf 15033172054) (lf 1253401)) (node (lf 102816082649227) (lf 7449927759) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515701) (lf 83572547584016) (lf 1515701) (lf 1515701)) (node (lf 15638143177) (lf 131951999451166) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 13355901063) (lf 114363102445710) (lf 113261375242286) (lf 13355901063)) (node (lf 423372451913842702) (lf 63229100089443) (lf 15033319520) (lf 423372451913842702)) (node (lf 96218744414351) (lf 134705476960436) (lf 96218744414351) (lf 96218744414351)) (node (lf 12685107357) (lf 10939990040) (lf 12685107357) (lf 12685107357))) (node (node (lf 43433863667727) (lf 63228026216531) (lf 123157785346106) (lf 43433863667727)) (node (lf 1368227) (lf 4501501008774590709802) (lf 15704457322) (lf 1368227)) (node (lf 16174686381) (lf 4722929499901061333052) (lf 16174686381) (lf 16174686381)) (node (lf 1548473) (lf 10940022812) (lf 1548473) (lf 1548473))) (node (node (lf 12013723795) (lf 4501428942933745811482) (lf 1597554) (lf 12013723795)) (node (lf 11879653543) (lf 132507057627309) (lf 11879653543) (lf 11879653543)) (node (lf 16443220149) (lf 8658067577) (lf 16443220149) (lf 16443220149)) (node (lf 1026937276964864194) (lf 10940039198) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 50031738724379) (lf 6510338127) (lf 16107044950) (lf 50031738724379)) (node (lf 8633913991695816810658) (lf 4722875450107926020144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4501284810151336230954) (lf 95667175669776) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 129206509461643) (lf 11677319203) (lf 129206509461643) (lf 129206509461643))))) (node (node (node (node (lf 1597575) (lf 15906480331) (lf 1335382) (lf 1597575)) (node (lf 102815008776339) (lf 6376054815) (lf 1876058) (lf 102815008776339)) (node (lf 12684992683) (lf 132506990739632) (lf 12684992683) (lf 12684992683)) (node (lf 846779546229620890) (lf 9664413712) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13624270987) (lf 62127843434513) (lf 15369355310) (lf 13624270987)) (node (lf 1302685) (lf 1941733) (lf 16108003440) (lf 1302685)) (node (lf 1450033) (lf 8389615731) (lf 1450033) (lf 1450033)) (node (lf 12685058205) (lf 10201251864) (lf 12685058205) (lf 12685058205))) (node (node (lf 113811198697611) (lf 423386749323591750) (lf 12483182650) (lf 113811198697611)) (node (lf 1482915) (lf 129207784521898) (lf 983154) (lf 1482915)) (node (lf 1466419) (lf 139104597278908) (lf 1466419) (lf 1466419)) (node (lf 1663171) (lf 10469687324) (lf 1663171) (lf 1663171))) (node (node (lf 47830836387863) (lf 68725718605853) (lf 15369617486) (lf 47830836387863)) (node (lf 8560118009301034123400) (lf 7584211051) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12013854871) (lf 8657969249) (lf 12013854871) (lf 12013854871)) (node (lf 109964519030918) (lf 113260301500446) (lf 109964519030918) (lf 109964519030918)))) (node (node (node (lf 1335443) (lf 1695823) (lf 15704809578) (lf 1335443)) (node (lf 837756402579759242) (lf 576514084926357592) (lf 933978) (lf 837756402579759242)) (node (lf 15906349229) (lf 549502933931933746) (lf 15906349229) (lf 15906349229)) (node (lf 102816283967642) (lf 128652524994576) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7453250302387237781643) (lf 132505178595529) (lf 11677876270) (lf 7453250302387237781643)) (node (lf 1286297) (lf 66528037642343) (lf 15704342630) (lf 1286297)) (node (lf 132503030849709) (lf 8255332459) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980091037) (lf 10201382936) (lf 16980091037) (lf 16980091037))) (node (node (lf 113811198828687) (lf 53332287348761) (lf 1597526) (lf 113811198828687)) (node (lf 1876141) (lf 68727060930605) (lf 1876141) (lf 1876141)) (node (lf 837768498751226002) (lf 1056831) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1646787) (lf 10469818396) (lf 1646787) (lf 1646787))) (node (node (lf 10671546515) (lf 139103322218653) (lf 13825409102) (lf 10671546515)) (node (lf 129204361732267) (lf 7449960551) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167016493206) (lf 3162431) (lf 101167016493206) (lf 101167016493206)) (node (lf 13490512009) (lf 15369224222) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 11208351879) (lf 113813078204559) (lf 16912769148) (lf 11208351879)) (node (lf 423355409148067854) (lf 15101305041) (lf 15033221216) (lf 423355409148067854)) (node (lf 97318524510375) (lf 68727597867061) (lf 97318524510375) (lf 97318524510375)) (node (lf 68723570745373) (lf 138548129792016) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 25840603766799) (lf 132506252353737) (lf 113262180548666) (lf 25840603766799)) (node (lf 1843353) (lf 59930565173323) (lf 16912449638) (lf 1843353)) (node (lf 11879702673) (lf 8255266875) (lf 11879702673) (lf 11879702673)) (node (lf 4228341791) (lf 10201530392) (lf 4228341791) (lf 4228341791))) (node (node (lf 14027202705) (lf 67626206978075) (lf 1597542) (lf 14027202705)) (node (lf 11745435815) (lf 139104127639725) (lf 11745435815) (lf 11745435815)) (node (lf 12685090997) (lf 909375) (lf 12685090997) (lf 12685090997)) (node (lf 1876169) (lf 10469965852) (lf 1876169) (lf 1876169))) (node (node (lf 1269787) (lf 1135028616360984732) (lf 1876054) (lf 1269787)) (node (lf 129205167055019) (lf 7449927727) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515689) (lf 85771570872336) (lf 1515689) (lf 1515689)) (node (lf 1663051) (lf 10604134430) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13356032135) (lf 113813011087502) (lf 11677646894) (lf 13356032135)) (node (lf 10671579287) (lf 125359560868002) (lf 15033368672) (lf 10671579287)) (node (lf 96768768688294) (lf 576527280542384216) (lf 96768768688294) (lf 96768768688294)) (node (lf 16980091067) (lf 95667712540696) (lf 16980091067) (lf 16980091067))) (node (node (lf 96217938927759) (lf 14228807874) (lf 15369453626) (lf 96217938927759)) (node (lf 1400995) (lf 130307900137643) (lf 138554169589866) (lf 1400995)) (node (lf 11879653521) (lf 4722929499901061201980) (lf 11879653521) (lf 11879653521)) (node (lf 1548465) (lf 95667980976156) (lf 1548465) (lf 1548465))) (node (node (lf 14161207443) (lf 4501428942383386017818) (lf 1597560) (lf 14161207443)) (node (lf 12416524455) (lf 9298240007368016167116) (lf 12416524455) (lf 12416524455)) (node (lf 12416606375) (lf 8658067569) (lf 12416606375) (lf 12416606375)) (node (lf 1630279) (lf 95668115193886) (lf 1630279) (lf 1630279))) (node (node (lf 50031738740763) (lf 6510338079) (lf 933974) (lf 50031738740763)) (node (lf 8633859947400709554314) (lf 4722875450107657584688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4501284810151336230938) (lf 102264245534736) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 927853687049044106) (lf 11678277678) (lf 927853687049044106) (lf 927853687049044106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13361c481290845 0x133e17482eb08d1 0x134610f81e90435 0x134e25882ed0851) (w 0x134c17482f70859 0x135601b811489a7 0x135e24b82af093d 0x130c24d82530765)) (q (w 0x136e19c835a89b3 0x137625882290719 0x49226fc2e906b5 0x88414944e181ee) (w 0x123413283d289c7 0x139e114829289cb 0xb9e17382ef0961 0x13a613c827b08e5))) (q (q (w 0x13a423a82810909 0x13ae075811489d3 0xaaa276c1ed0569 0xabc19244ef855e) (w 0x13ce168830489e3 0x13d60d7819d0895 0x113e22784070025 0xfaa04bc27f012d)) (q (w 0x102400944f78502 0x20c042840988a2 0x118400944518876 0x114c00944f9882e) (w 0x1004009440b8816 0xda41b84401886a 0x7720e6c36d039a 0x1192135c26d04d6)))) (q (q (q (w 0x108a022c40b008a 0x232136c465009e 0xd0a046c08f0012 0xd0a047c2a70552) (w 0xda60ee831d0416 0x105c219812b01a5 0xc9c19f436d895a 0xdb4098843286e3)) (q (w 0x11dc20380d286db 0xa9c1548344880f 0x12b420b80d2886b 0x13ee0b68124882f) (w 0x66c0e181050311 0x108c07a840a89fb 0x224043840889ff 0x140e07b811e8a03))) (q (q (w 0x70a282c04f0149 0xd741fd45078272 0xd841ae849e8a13 0xfb41b283f88a17) (w 0xd8c1b3849e8a1b 0x86401380508a1f 0x7140f34511843a 0x115c174845a8a27)) (q (w 0xf7c0db84188a2b 0x6e40da83e08a2f 0x13dc1f445178a2e 0xa1c142847289ef) (w 0x8f424444f789ee 0xc9c1ad45198966 0xc24084811e8a37 0x4a28ec231025e))))) (q (q (q (q (w 0x4a1ffc3ff0836 0xfca202c44d080a 0x126220dc3f7053a 0xd9425a451f853a) (w 0x2f406d4521892e 0xc1c0f982b481b7 0xba425c45238612 0x4c4091452585de)) (q (w 0x1e41e7452781ae 0x130a294c44107e2 0x143e287849b06ca 0x664295c1490311) (w 0x7c40fa830a8a5b 0x107c12684308a5f 0x128413384848a63 0x76411d45338796))) (q (q (w 0xc4c191423b83aa 0x24600180908a6b 0xb8a29bc1270229 0xc4c1fc42e3854e) (w 0x64c1b8453987f6 0x7a60f485128a77 0x3fc0cd81050385 0x7410e41038206)) (q (w 0x87c0f4821a8a7b 0x5040d981c283d3 0x150606480cb0a7f 0x150e22480eb0861) (w 0xa7a2a2c269067d 0xcea151c0c30546 0x7cc11c454784d2 0xb1a2a4c3070612)))) (q (q (q (w 0xb0a2a5c025004e 0x90c13a454d85a2 0x15460cf81888a9f 0xfd22a9c2d10685) (w 0x42c09045558272 0xb2415c4557820e 0x15660bb81c28573 0xa52181c30305c1)) (q (w 0x67c0c642958452 0x157612183488ab7 0xc922afc2310535 0x7b40734561855a) (w 0x94419241ef83de 0xc8615783208ac7 0xad22b2c04f0435 0x159e182830901ca))) (q (q (w 0x87a2b4c2af05f5 0x8c410c456b809e 0xe8c1ce80128adb 0x8de11b81dc873b) (w 0x3122b7c2af05fd 0x89c17e41cd839a 0x7be0f781e68ae3 0xb2c2b9c2670681)) (q (w 0xd4e1a980988aeb 0x15de14380670131 0x15da2bcc23d04b5 0x6dc04c457b80f2) (w 0x1fc12e457d80fe 0x8d611a82368aff 0x26a11bc1f90579 0x1e404c45818072)))))) (q (q (q (q (q (w 0x8c10d4583836e 0x134c1ad45858056 0x162611282108b0f 0xa3a2c5c265051d) (w 0x98c147458d84a6 0x164611282928b1f 0xa3a2c9c0dd01b5 0x6941df459584d2)) (q (w 0x69613182650866 0xa422cbc0350139 0xcac1ad45998442 0x8601080e68b37) (w 0xa4a073c0ad07bd 0x1f40bf459d8446 0x6410c417f8326 0x5040e140198436))) (q (q (w 0x86400c81e68b3f 0x1686056851683cf 0x145a2d1c1e3048d 0x5c10e45a5833e) (w 0x16a613184208b4f 0x16ae1578363063d 0x9722bfc3390afd 0xc7a2d6c33900fa)) (q (w 0xa8a2d7c2af04a2 0x3040a742a38396 0xc76154831c829f 0x3f207dc0bf01f5) (w 0x2fc08040fd817e 0x3fe05f80fe8203 0x8fa0ffc1c703fd 0xa9427641c98392)))) (q (q (q (w 0xaa6154831a847f 0xb82100c1c70401 0xa9415942e1854e 0xb9615382e48567) (w 0xad216fc2a705bd 0x30c14f42b5854a 0xc0e1538302853f 0x139a18dc2850af9)) (q (w 0x2fc08144ed86ce 0x7be0e281ee8207 0x15ea13dc27b0495 0xa242c0457b836e) (w 0x15f613c858e8513 0x96a04cc27f0131 0x23c1b4427f84f2 0xa561b38294811f))) (q (q (w 0x6ea062c36b0189 0x4a0ddc37306de 0x31c00940bd817a 0x30e0618012818f) (w 0x4a05fc0bf0025 0xf7400940c18182 0xdae206801286d3 0x4a1b7c4130025)) (q (w 0xef400943738822 0xf7620a8012877b 0x4a206c40f0025 0x14069401386f6) (w 0x2e00580d2800b 0x34a007c00f01a5 0x38411f40d38806 0xa7e0e5829e86f7))))) (q (q (q (q (w 0x34a061c1cb0185 0x82c18140d388aa 0xda61f283688607 0xdba1b5c45706d5) (w 0x116c1b9436f88ba 0xef61e183bc86e7 0x10321e1c45f07b9 0xe0400943dd88b2)) (q (w 0xe06142857e8027 0x862201c3610af9 0xbbc1ad440d83be 0x32415a830a881f) (w 0x302208c2e3021a 0x3fa209c00b000a 0xa404544158052 0x62a22bc18b08ab))) (q (q (w 0x9c10044598116 0x160a2bfc21d0432 0x64c2b9458180ce 0x3c00283fe8ae7) (w 0x1ec2bb43ff8016 0x2cc1cf83bf0b07 0x67c1a4458f816e 0x163e2c783de8b63)) (q (w 0xe7a2d9c3310af1 0x2b405b83df0b06 0xc3415b833a8b07 0x144c10e42b784b2) (w 0xc3610080270002 0x9222dac33106b5 0x94405683df00ce 0x16de11e80b7073e)))) (q (q (q (w 0x107a2c7c0ad0b1d 0x163c20f45b78b6e 0x10c42db842e8b1f 0x16e600b80bc8b6f) (w 0x168a2ddc4d30b69 0xc4c2d545a3847a 0x16fe197835a8b7b 0x10822e0c33306b5)) (q (w 0xa1407345b78b6e 0xb2c19e40e78842 0x39e07385b68b87 0x73229dc2670a75) (w 0x2720e6c2cf059a 0x5741a442cd80ce 0x16de0ae831c859f 0xd222e2c33104b1))) (q (q (w 0xffa1a1c3430b6e 0x6941a443ff884e 0xbd421441a584c2 0x9cc0ee44278b6a) (w 0x7cc18341dd84e2 0x109c21741f38612 0x7d427942718842 0x3cc17241f583e2)) (q (w 0x632139c2c70582 0x272213c19b01e6 0xb641a145b780ca 0x8460fc821085b3) (w 0xb022e3c2690521 0x68c1a442d385a6 0x6c41a445c985ae 0x98413283bf05ae))))))) (q (q (q (q (q (q (w 0x172e16d83448363 0x10322e6c19b0385 0x966123825903ee 0xd12123c23d048d) (w 0x8a4148440d85ae 0x1746197840e8b9f 0x9622e9c40f0855 0x7ec1694259847a)) (q (w 0xb4e189837083f7 0x9d22eac3310841 0x96421045d783aa 0x9c420e828d0442) (w 0x108c298841f085e 0xffa12cc42f0baa 0x81c20845d58282 0x16a421944118ace))) (q (q (w 0x3ea2ecc2590846 0x69416082c303fa 0x16ec2e982d10362 0x10bc19884290546) (w 0x9642ec84230842 0xb620d2c271083a 0x76417041b183b2 0x92611e824884b3)) (q (w 0x2cc0d2427180ce 0xefc2c1842085b3 0x69616c81a5083e 0x74c0f581f50afd) (w 0xb662c7842083eb 0x9722c1c3650861 0x1ec144458f84ca 0x16ee11e85c48513)))) (q (q (q (w 0x6922e2c13d0ba9 0xb6421141a58b06 0x67428b41a5834a 0xd3c14942d9814e) (w 0x174e1a785348b07 0x7322eac34f05a5 0xdf20e6c317062a 0xd3c14743158b9e)) (q (w 0x173e21181a5062f 0x94c1cf80b50629 0x173c0d2834f0862 0x10cc2d48423085a) (w 0x3d40c643158846 0x173e12984ec8b53 0x47a2ecc26504fd 0x13c10e45db8202))) (q (q (w 0x87c10182008bbb 0x81c0ff45df8bba 0x48a2f0c2c70586 0x1840c445e38082) (w 0x7e412e45e5831a 0x1ec142809a8bcf 0x17ae028821a8bd3 0x148a2f6c0eb0575)) (q (w 0xbfa2f7c0c9025e 0x80c11c45f189ae 0x2fc05e81248be7 0x7140e3856a8beb) (w 0x17e60ef82aa8bef 0x17322fdc1f70579 0x3ac0be45fd827a 0x1c4037844e8bff))))) (q (q (q (q (w 0x5f2301c0a50c03 0x8bc289417d828e 0x181e0f685128c0b 0x144a0a7c153029d) (w 0xa7418741eb83d6 0xb0c10382c68c13 0xec01e83788c17 0xf9c01b83828c1b)) (q (w 0x78c109460d8c1a 0x184611183828c1f 0x1672309c22705fd 0x1e41e9436786ce) (w 0xb0a30ac44507ea 0xd542c7461785aa 0x141b7458f86b2 0x1230cc4a90016))) (q (q (w 0x104a30dc1310256 0x40230ec1310256 0x187e0e1811f020e 0x2c00280bf023d) (w 0x2c00280bd01a6 0x2c00284008c43 0x142044623887e 0xc4c29d46258016)) (q (w 0x188606986208c4f 0x5c01185e506d1 0x3b40c68121023e 0x47c01185b88c53) (w 0x8f413f45b98242 0x188e00786228c57 0x16e22c7c1f90b1d 0x3c310462d8bca)))) (q (q (q (w 0x18b6316818c8c43 0xf941f7862101da 0x1400583688c5f 0x18c61f7800f07de) (w 0x18ce1a282430639 0x5840c446358692 0x18e60b2811e8c6f 0x61a31dc34f0641)) (q (w 0x175231ec11f02be 0x82c171463f84d2 0x292105c3070616 0x13c06d4641810e) (w 0x8941084643802e 0x622108c35906ae 0xa7c0b082c3021e 0x99c2ea464581e6))) (q (q (w 0x191e14f85e08bab 0x47a324c1570311 0x172206fc0e301be 0x17260d182d70c66) (w 0x18aa319c1090c6d 0x157418e464b86aa 0x193616d85ee8abb 0x160a327c2650841)) (q (w 0x544324458386b2 0xaa62ae82a88c93 0x1576112822908d5 0x1946131826507b1) (w 0x10ea329c0d90249 0x110c21b83c10b1e 0x195e03b80890cab 0x21e03b80870ca9)))))) (q (q (q (q (q (w 0xef4200858f0a01 0x195c04383dd080a 0x1844149408780ee 0x14061ac834f09da) (w 0x11142c7c35909d9 0x89c109461186fe 0xd641a785908cab 0x195e27684448b23)) (q (w 0x196621e82650781 0x12401f80430025 0xd641a7858a8cb7 0xf2413484928b17) (w 0xc4c1c946518ca2 0xc4c247465d872e 0xc8e1a783228cbf 0x84a2e9c2530ba5))) (q (q (w 0xd5c0f182270076 0xd6418b421386b2 0xb8610682e0862f 0x15c22f0c0f70bc1) (w 0x9da2b8c357069e 0x14ca13bc1d303aa 0xd3c2c645338ca2 0xd3c19e458d86b2)) (q (w 0xd1a328c2cb06aa 0x564170c34505c2 0x47c07b820a82b3 0x89c00c83e68cc3) (w 0x6c09146638442 0x4bc318401b802a 0x9ac13a412f826a 0x77612181dd0412)))) (q (q (q (w 0x18a6087810d0c51 0x185a14fc3ef053d 0xbb417f461781de 0x48c012810085db) (w 0x199e0cf81c28ccb 0xb3e16882cf0aa5 0x7761a281dd0691 0xfca14dc2350535)) (q (w 0x106c18745538b7e 0x19a60a08666861f 0x141a335c2d10689 0x452336c5170352) (w 0x5d4336466f8c1a 0x12841b284ca8cdb 0x14c4211450b8a16 0x112412883a08a63))) (q (q (w 0x10c4128841e8ce3 0x2b423a4673873e 0xe9c1f4848104a6 0x127c05683f88ceb) (w 0x6dc33a824f04a2 0x93405683aa8cef 0x19d433b839b076e 0x9441d54675836e)) (q (w 0x93c24f4677849a 0xe9a33bc677076e 0xaaa1d3c47504a6 0xb2419e42ab83c6) (w 0x19dc1d384808cf3 0x4ac0d681c2874f 0x96012811e8cf7 0x19d233ec0d70c61))))) (q (q (q (q (w 0x9341f4467f8152 0x2dc1f6868187f2 0x19d633f81b70cea 0x19fe0d581a70c61) (w 0x18c2012c0250245 0x1342341c141027a 0x18f2342c1d30402 0x5dc0ba862101da)) (q (w 0x224052463d8386 0x2042f080868d0f 0x102c06185f7014a 0x5ec3208687017a) (w 0x78c13d4081815a 0x2f42fb8404810f 0x6600c85ea8187 0xc0a13dc2f309d5))) (q (q (w 0x3c2094303821a 0xb4e1ae82d28827 0x1932275c2810491 0xcac0bf45e1819e) (w 0x168e14185a282ff 0xc520f8c1f103e9 0x33c32241f589d2 0x172606685c8862b)) (q (w 0x17b2175c2eb0c25 0xd541a945eb866e 0x16ce14085b286a7 0xd6a2b9c32d0ae5) (w 0xa0412f45ed86ba 0x19061b085448c27 0x9c20e6c2a10399 0xa1c1664271850a)))) (q (q (q (w 0xa1e13c828e850b 0xb04161802d03fd 0xa86069841283ff 0x17aa123c281048d) (w 0x9f41b3441385e6 0xd9e06785ee84fb 0x8da2f5c3270bd9 0xd842e3423785e2)) (q (w 0x177e02785de8b8f 0x802140c2810b75 0x10fc31142018056 0x82404781b2887f) (w 0xc2406581d903a2 0x148c1b3854903e6 0xd5403e862a811f 0x294000809083b3))) (q (q (w 0x43c31083fe8123 0x15261858309054a 0x16ee1ac834f0b29 0xefc3278675062d) (w 0x6d405680a70846 0x35c02185da8bdb 0x6a40e145db8a4e 0x188e31085ef82ea)) (q (w 0x176e16d82d10bb6 0x18ae2388225072d 0x19161bb82250789 0x193633a862b0b76) (w 0xb4327c1090201 0x13c2b28121057e 0xd3c2b984848d0f 0xc2416484a10796)))))))) (q (q (q (q (q (q (q (w 0x176c343864d0442 0xc2c18482a50bda 0x5ec05580ad014e 0x19d42dd464d8442) (w 0x47c012864e8d0f 0x5c419283f88c9f 0x193c06b867f0386 0x5ec28b8675069e)) (q (w 0xfec34383bb055a 0x5d40e142ad836e 0x19fc345c6210d13 0x440f3467f87de) (w 0x11c08f8369057e 0x149c06b82b1009a 0x89416a83e70cfe 0xeec0588379055a))) (q (q (w 0x145c184830b0d0e 0x19341fd822102f6 0x181c10c4225836e 0x54c0b7801500a6) (w 0x1882156c1c30366 0xab2303c17702ea 0x48c08f8025057e 0xa6e13b829a855b)) (q (w 0x43c171c1d305c5 0x19fe0b281c3056a 0xd3c2b9c57307d5 0xfb405983bb036e) (w 0xb240db83fb044a 0x896110864d0612 0x19b432780d70c41 0xc2411282db05a2)))) (q (q (q (w 0x5ec326851707de 0xa32112c221036e 0x192a146c359069e 0x18142b5464d84c6) (w 0x5b4091456b8aca 0x4242914605814a 0x1a362938121019e 0x2b41be85910845)) (q (w 0x19d40da86050156 0x119434383c48c0b 0x6a405680a708e2 0x1a3430386210386) (w 0x181420e84670a4e 0xa3424e441d836a 0x171c241428d847a 0x96a302c3c708ea))) (q (q (w 0xa361ac8355051a 0xf2424285c70925 0x19d41ac8533051a 0x18840d4860500ee) (w 0x5940e1822506b2 0x76c11c8548851b 0x70c14680d103ae 0x2b405581b502ca)) (q (w 0x48c293868d014e 0x5d41ff41d7883a 0x19d42c1428d82ee 0x6d42118225083b) (w 0x75e0eb85c7815a 0x1a3e1bd83010bb9 0x15ac34782bf0415 0x4840d980d10a46))))) (q (q (q (q (w 0x29c06c868d0a4e 0xa9c183468f8246 0x6a43474691854a 0x1a4430386210386) (w 0x75c2e385270d1a 0x13c32341d782f6 0x19fc10546478086 0x5bc08e85230c8e)) (q (w 0x70c05181a902a6 0x1a440eb80cd02ea 0xc1c0f982b48c8f 0x9b430784968cff) (w 0xd9c2ed8605083a 0x191c31080ad014e 0x6d40bd835906ae 0x75c3488035044a))) (q (q (w 0x6cc2ed808e844b 0x5dc0e180ad014e 0xfc11280cb0192 0x1a440eb817b009e) (w 0x193c291408f8b8e 0x75e15181650c2e 0x181a112c561060d 0xfbc0ebc17703ae)) (q (w 0x5ec0478517036e 0x171e0878366883b 0xb022edc0d70a45 0x48c02982150546) (w 0x53c0b74605804a 0x18140a7c003002a 0x47c01280550202 0xfbc18485db0246)))) (q (q (q (w 0x14e419e46058b8e 0xb44307c3fb07ee 0x6441aa834f0c9e 0x10740e186050592) (w 0x5ec0db808f0a2e 0xb8e17182b48c2f 0x35c310866d0c1d 0x171c30282c90c2e)) (q (w 0xd3c20e81c30322 0x145c0db83ef06aa 0x1512047c17b011e 0x195220ec355069e) (w 0x9940ec454583c6 0x14042ae839083b3 0x14061ac834f0526 0x18161be84ed0845))) (q (q (w 0xfd41fc84f107e1 0x23c33a81b7069e 0x19d41a784f08c1f 0x9b42a2847489e3) (w 0x6d41ac83570712 0x19d4280826d806a 0x9f424b4501811e 0x9f633a850108d2)) (q (w 0xe4423585910935 0xfc02780ad04fa 0x48c0478675007f 0xfd433a858e84fb) (w 0x82234c1b7011e 0x7dc10c822d0566 0xfac11e807d04be 0x2dc1ac835503de)))))) (q (q (q (q (q (w 0x11a41f680b30776 0xde4091814f00a6 0x5ec1fb83e9011e 0x9f40db81c3004a) (w 0x14e429d83ea845b 0x8b431881a907f6 0x11a41f680b30776 0x70c083834f06f2)) (q (w 0x6dc13e83f7023e 0xf9c2ce83ec845b 0xfd411685e30172 0x6dc1ac834f04fa) (w 0x183a116c08f0cea 0x48c1168171007e 0x119201fc08f0cea 0x135c24b84750556))) (q (q (w 0x97e2fc85dc845b 0x125c1c4822708ca 0xfc06a835709ae 0x9f611080ab015a) (w 0xe541c182af04bd 0x9f426e82230452 0xfc06a808f06ae 0x130212fc2210156)) (q (w 0x126c23e848d03b2 0x2b4047825f07a6 0xa4c24d425f814e 0xd3c33a808f015a) (w 0x7a213ec25f06b2 0x91c24e42ab805a 0x77c1498475090a 0x2b433a8359069e)))) (q (q (q (w 0x97424241df84be 0x9d41a185330b06 0x177c101823b057e 0x7a40fb81df0bba) (w 0x2f403780a500ee 0x13c2fb81210556 0x23c33a835906aa 0x29c056803f01b2)) (q (w 0x8b205ec25f0156 0xd5c27741df86ae 0x8ee1898640845b 0xa4c0ef41938326) (w 0x35433a8359069e 0x9f412f80ad007e 0x168c24240bd817a 0x77e24b8465093a))) (q (q (w 0x70c123c1a90c61 0x19ec123425f8cf6 0x6dc11683f8848f 0xd3c0e68572845b) (w 0xfec1fc83db07c6 0x8b40f085ab036e 0x5c40b981c3048e 0xfd406b80d50cea)) (q (w 0xfc1f883f9011e 0x2cc1dd80b70736 0xd3c19280bd036e 0xfc41fc82af0cea) (w 0x6dc04780bd07ea 0x2c42768378839b 0x97c1fd86870776 0x7341f684f102e2))))) (q (q (q (q (w 0xfe406b867506b2 0x2f41fa803f07e2 0x2f41f481b7011e 0x2ac302403f836e) (w 0x145c33a83590b42 0xfc047842d02f6 0xb407d403f836a 0x5ba047c2c30582)) (q (w 0x17b428b40bd8296 0x1c42fa40fb82f6 0x13ec28241b580de 0x15940278585005a) (w 0xddc0ec8386805b 0xde41c98385014e 0x3ec0db803f026e 0x89c23241cd8452))) (q (q (w 0x4dc05681d98712 0x88407d803f005a 0x8f4309402d839a 0x1dc24281e186aa) (w 0x15940da81f70a0a 0x9b423a81d90bee 0x4dc0568497093a 0x73411080fb007e)) (q (w 0x17e410e402d805a 0x52c0b780d50236 0x18c40ba822106ae 0x89c1f381310256) (w 0x3ec01f813706f2 0xb41f883f9055e 0x11c1b440d5836e 0x9bc1a3411b809a)))) (q (q (q (w 0xc4429c83bb0352 0xfac0f085ab00fa 0x19d408d821b03ee 0x4c409586310442) (w 0x4dc1bc822707ce 0x7341f680fb007e 0xfa41fc83f707e2 0xfaa0e6c1b7005a)) (q (w 0x73406a806509d6 0xb433a83f707d2 0x14e42d5402d836e 0x736026853c81ab) (w 0xd3c1f8856f07f1 0xfc09381b706ae 0xd3c2f841d9805a 0xb401f812706ae))) (q (q (w 0x19d41ac834f0526 0x182c172402d805a 0x3c2fa41e18586 0x34c30d800b044f) (w 0xb2116c12b0262 0x5ba016c1d9015a 0x125a0ecc0d900e2 0x3c1e1424789da)) (q (w 0x97e25580050016 0x38e071812b02ea 0x7f600081fd03d1 0x120a123c2470719) (w 0x1232136c47f0626 0x29c24d83d30b16 0x4e40168675015a 0xb42aa803f01f6))))))) (q (q (q (q (q (q (w 0xb60db803f01f6 0x5d40de81770c5d 0xfe01683e10272 0x47c07dc18302dd) (w 0x17340cc862101ae 0x4e4348803f0a0e 0x79a0dbc02d07c2 0x2e402982310822)) (q (w 0x4400181390d22 0x9f6129832284df 0xfb41fb85390839 0x3dc1b482b104de) (w 0x35c08f80250cc2 0x18c41dd801b0a4e 0x6440cc819d07f6 0xfc28385cd0cce))) (q (q (w 0x4e401683e1036e 0xd541a78340807f 0x11c42d18492836f 0x6dc26484b70906) (w 0x10402a83090592 0x9bc05d83a70a66 0x35c07b86610562 0x674007818f0a4e)) (q (w 0x6440cd819f0332 0x2409c86910c7a 0x187c06b843e836f 0xb40de81a70356) (w 0x58c327822484df 0x9bc283844902e2 0x93c0048139069e 0xb403483a10872)))) (q (q (q (w 0x58c077811e844b 0x9be09c86910c0e 0x10ec18b826309e9 0x93c112826f0a0e) (w 0x1740db83a10872 0x896016806900b6 0xb416885bb0895 0x10dc04384408557)) (q (w 0x112a159c02d0466 0x141c2a485bb0352 0x44c01680d702c6 0xaac32742e58272) (w 0x2ec159830905ca 0x10f412782250782 0x6dc1d084390272 0x1a4032805b00ba))) (q (q (w 0xb441564225805a 0x47c32780ef04de 0x5b409c83090616 0x10fc0ae850681df) (w 0x91434685270c0e 0xa5c14c823500a6 0x4e4348802d0462 0x2cc05c80ef0172)) (q (w 0x6c03481b7044a 0x16c00480110272 0x4602c805f00ba 0x47c01280ed0801) (w 0x1a44016860702c6 0x141a02cc1390036 0x17e00880590b8e 0x92077c24d0b75))))) (q (q (q (q (w 0x6c016840102da 0x13fa0aec0110272 0x102405b807b012e 0x47c01283bd00e6) (w 0x188429380d7006a 0x17c0ae8199033a 0x1a4408980590a0e 0x4409c801b00ca)) (q (w 0x8c405d4011807e 0x8c029403f8466 0x141c0af818880b3 0x188202fc139023e) (w 0x17c04bc19b0332 0x4e4348811f01ae 0x25c06b816e80bf 0x3b430385070306))) (q (q (w 0x4409c869100be 0x176c189867880bf 0x6a422584470892 0x1a441aa834f087e) (w 0x17c01680d70272 0x59428385c70322 0x4e434881d682bb 0x8bc057802082c7)) (q (w 0xb4410c81b30602 0xb020b2c107057e 0x5940b6c309042a 0x52c080843f03de) (w 0x141c0b781070546 0x134020840102c6 0x94091811f005a 0xaac184404d8272)))) (q (q (q (w 0x15433883c1087a 0x10e405a80b10172 0x41c0a7810100a6 0x48c08f802d0a0e) (w 0x5740268139004a 0x1a440eb801100be 0xffa008c13900be 0x62a026c6830372)) (q (w 0x10540c5405f80b6 0x52e0cc80cd0a5a 0x5ba03dc07b0c95 0xe001805b01b6) (w 0xfac1f6864d07d1 0x10ca0aec3f707f6 0x1084211841f0c9a 0xb3c0ae81b9085e))) (q (q (w 0xc04580b30126 0x62c0a580770052 0x6640ba81490a5a 0x58e00885170196) (w 0xc8c0b885c50385 0x108c21982530626 0x596217839f0862 0x14e412981710645)) (q (w 0xe6c1fc83ed0386 0x5940dc868307ee 0x16c20b2c1630022 0x5042ac41b785a2) (w 0x4f40a0804c83af 0x10ca026c1630022 0x4f61df84230c7e 0xfdc112c26705a5)))))) (q (q (q (q (q (w 0x9160dc8630846b 0x9be0b18011051a 0xc2a14bc1b901cd 0x138c1a782998ac2) (w 0xd3c14b842304a6 0xe7c218817106b2 0x13400881790372 0x33e0678522852f)) (q (w 0x99c1fb85390675 0x33c16482db07f6 0xd541a780b30776 0xa5c1f5826f009a) (w 0xc442e58164819f 0xfe41f682530646 0x9bc14b80cf0736 0x33e0b88179037a))) (q (q (w 0x33c2e6824507fd 0x1340b180110a2e 0xefc2ea842e819f 0x6e421884210866) (w 0xfdc29c837082c7 0xfac1fd83bb04ce 0x199c0c882d902c6 0xd3c06781770386)) (q (w 0x4602680110a2e 0x13633980b70a61 0x33e1f881b90851 0x58e1fd81b90865) (w 0x9341cd80b707d9 0xaa42e5416584a2 0x1342d5424585b6 0x16ca137c431085a)))) (q (q (q (w 0x9bc067429784ce 0xc4c21740cf8022 0x33e0b180cf0862 0x12ac25483130959) (w 0x13e4189861882c7 0x14005800f0786 0xc4088426f82c6 0x3b431c403185be)) (q (w 0x5dc13781118256 0x33a155c0cf02ea 0x38c30340cf8222 0x129c19084a281c7) (w 0x18ec1b94111869e 0x2c00783c306d6 0x44425542ad800a 0x5d40b88011055a))) (q (q (w 0x33e06782ab02ee 0x1732088c1490541 0xc4c26042ab8256 0x45c0e142ad898a) (w 0x1822159c1990a5a 0x14e41fb42d986aa 0x634015808a85bf 0x74413942e58bca)) (q (w 0xfca0e5c1cb038e 0x4fc08842738ca2 0x20c0c343178276 0xe9c1474321833a) (w 0x18a414f82c2864b 0xa7e01683e101ee 0xda2175c2eb06f1 0x106c15d433b8046))))) (q (q (q (q (w 0xfcc165835706aa 0xaa41a2837187f6 0x18c408380f30212 0x5dc008817507ea) (w 0x3a401683e107e2 0x566066815887b7 0x19240bb819b0c61 0xf840b083db0312)) (q (w 0x9441f443db805a 0xa7415d43e38736 0x108612884ea8803 0xc72234c1a30c61) (w 0x966170863504b2 0x1e003800d06d1 0x9ca006c12f023d 0x684234412f83c2))) (q (q (w 0x35c1fb822507f6 0x20c0b783bb07d6 0x17940c7819100b6 0xf840a683f907b6) (w 0x16942f24273805a 0x64411a83ea863b 0xeec18e83fb0bca 0xf840a682730642)) (q (w 0xf8211ac3f9005a 0xfaa139c02d033a 0xfe41fd831d844a 0x9cc1dd83f70322) (w 0x6840d1867c84e7 0xb41f082730b4a 0x46c00a805884e7 0x16e409286310266)))) (q (q (q (w 0xf842d281a10346 0x16611a8007005a 0xfd219dc0150675 0xb7c008819b025e) (w 0x9cc0b7805907f6 0x63c0c883db0546 0xf9a02cc02d07c2 0x49c09982af05d6)) (q (w 0x49408f83f10236 0x44406b800d07ea 0xfe41a783ef0346 0xf8402c8149046a) (w 0x187408f411b805a 0x8d400383ef025f 0x16401683e10292 0xfc414f830e800f))) (q (q (w 0x14e400380d70222 0x51c1aa83ef0236 0xb41f0805907ee 0xfdc18e83f8800f) (w 0x16940ce83bb07f6 0x64401683e1000e 0x4432883f4800f 0xf8202cc3130322)) (q (w 0x46e003802d0a56 0xabc11ac01107e9 0x1c0c4427387f2 0x18d214fc02d07c2) (w 0xc3a16fc259021a 0xa7c0a383f706aa 0x18d416482fa853f 0xd5c1a78667024e))))))))) (q (q (q (q (q (q (q (q (w 0xb41f0800707b6 0x9cc00883f50236 0x78408682c28237 0xbae094837884e7) (w 0x1c17dc3db0385 0xa8c14f811b04e6 0xb1a08dc3f10022 0xd1c04982e50546)) (q (w 0x46c29c818d0622 0xb41f0800707ee 0x5241ed866705be 0xfdc08d85390312) (w 0xbe401683e1000e 0x9641b84007846a 0x3dc07680e907ea 0xfc4003802d07c2))) (q (q (w 0x7dc10f83e68237 0xd5412582bd03c6 0x1c074835906ae 0x8d6171820a83c7) (w 0x62c125c0030115 0x45c06e81450162 0xb41f081c3020a 0x376008800707b6)) (q (w 0xfc41f481650b55 0xfe406e819f0a72 0x441fa802d07c2 0xf8c2d540dd87ee) (w 0x441fa8069053f 0xaf629c83f907e2 0xaf41b4806d053d 0x441fa819f0a72)))) (q (q (q (w 0xb41f0816f07ee 0xf6c06e83f907e2 0x18d4059815c853f 0xf9c10f82bf0116) (w 0xf7c07f83790426 0x1c0658131027e 0xfc427e801107ea 0x7419d80770386)) (q (w 0xa7c0c5805b06d2 0xfa40b7802d07c2 0xf9a0aec3db01ba 0x15c1f6821d010e) (w 0x15e00881450172 0x3dc1f9841b03c5 0xe6c128815d00ae 0xcec1b4801d00da))) (q (q (w 0xa7c0c581c300b6 0x13f41f883f907d2 0xf8406e816f00ca 0x15e00383db005a) (w 0x44407684270205 0x1c0c283db07de 0x37601683e100ae 0x60c0a480110235)) (q (w 0xb41f08057000e 0x15c0c182fa8237 0x576003802d07c2 0x198c15f863501a9) (w 0xfa40b282af05fe 0xc5c1bc83f107f2 0x46c07f815d024e 0xfdc1b480dd0192))))) (q (q (q (q (w 0x15c0a4814d0306 0xf841ab834f07de 0x441fa8007005a 0xfec02c83f680af) (w 0xfcc014818b033e 0xb41f0805701f2 0xdc41f84059800e 0x441fa80e904b2)) (q (w 0x52402b80f101f2 0xb41f080070306 0x16aa003c3f900b2 0xba41f8405784a2) (w 0x3dc006405987ea 0xbdc17783df07e6 0xc2a006c0e107e2 0x1640a0800d0b32))) (q (q (w 0x13a40cd81990c62 0xfec1f6826906c2 0x360ce83bb033e 0x1c02cc59b07d5) (w 0x67c1fd836109d2 0x62a006c3ed001a 0x1c41ce40d58342 0x3c1ce40dd80de)) (q (w 0xeb400283ad0016 0x2c00283dc81e3 0x2fa08dc4a5001e 0x10120aec00f000a) (w 0x119c007800b000a 0x606016818082cb 0x78e17b82f3095d 0x84e0d2802d0831)))) (q (q (q (w 0x9ea14fc0790791 0x7e4242427b805a 0x1fc14f42bd88ca 0xccc1978442853f) (w 0x3c002840a85c7 0x1fc1dd42f98016 0x19c21c407f80fa 0x45217dc3a107c2)) (q (w 0x125417c42ff805a 0x3c002836a85f3 0x1862187c4a30016 0xdc2f44311801e) (w 0xbfe01b82fe863b 0xfdc19dc2f301d6 0xc2a1acc4bb0726 0xbdc1ad42338466))) (q (q (w 0x1a1b5c49706d3 0x90412a41b98372 0x95601b83e88483 0xd6a041c083089d) (w 0x5442834371805a 0xba423c415182a6 0xeb6199837082a7 0x11fa192c0a90649)) (q (w 0x6b420343c98666 0x8ce0a1823287b7 0x104a1edc1a907b5 0xb40be43df8592) (w 0xf8e168830882fb 0xb4a203c2310615 0xb426f441384c6 0xf5418983d88833)))))) (q (q (q (q (q (w 0xb9c29284ae87ab 0x12ec178846c85cf 0x106e193848e85e3 0x119e26584030921) (w 0x1652234c533051d 0x174425e446d849a 0xcae195841a895b 0xca619483270975)) (q (w 0x106e26483310925 0xe42257c0370139 0xe0e2ae83830446 0x482195c32b0835) (w 0xa12096c0ed025a 0x35c091441b806a 0x2c0ae41338266 0x2c04540d381a6))) (q (q (w 0xcd425d415d801e 0x78c1ad44dd8662 0xf44132828689c7 0x13be12684ec850f) (w 0xc42278c4ed0981 0xe0c14943118952 0x13f62df83f689f7 0x12b626384ad0969)) (q (w 0x140626282630919 0x98e1cb8263070d 0x145e15080d3031d 0x95e147825706a5) (w 0x1374245832f091d 0x20e042808286a7 0x21623985b508fd 0x12f4245824d050d)))) (q (q (q (w 0xe5c1938392850f 0x148e195835a89bb 0x12f226dc4db0921 0xd4c1ad45258a86) (w 0x1400783bc8a57 0x17041fb45318016 0x1400783728a73 0xd4108453b8016)) (q (w 0x111c19b84ba8423 0x50415042e385c6 0x14f60cf843504b2 0x12fa2a1c1ad0489) (w 0x14dc0e14545865e 0x26603c80988a6f 0x15260d681a904bd 0xb8606681a905c1))) (q (q (w 0x1912175c2eb07e9 0x1556149862b0b2a 0x156606580cd0289 0xfda2aec01103e9) (w 0xcb426445618666 0xc9c22345658666 0xfa22b2c5650896 0xfd41fc837909de)) (q (w 0xa1e143847a8adf 0x15ce1c8831d07a5 0x160e24684ed070d 0x111a2aec55d0349) (w 0x123a19cc3310672 0xce619c843b0666 0x16161d483310769 0x19c1ad824f04ad))))) (q (q (q (q (w 0x3e007862484af 0x162e0e181430175 0x11f229dc4a70a75 0x11ba231c4630b3a) (w 0x179a1d2c3a504a6 0x121c007458f866a 0x4440698550801f 0x9a41eb4487886a)) (q (w 0x98c27685008b23 0x16462c884ca8a03 0xa1a2cac5eb091d 0xfc184428785e6) (w 0x166e29982d28b33 0x16761d4828508e5 0xa441d2822309b1 0xc42111c28b051e))) (q (q (w 0x9b419f42918bd6 0xa1219fc4830902 0x6e41c783a5806e 0x13660dc835a871f) (w 0x6e425780b104c5 0x98e145853300ce 0x110e245831b0885 0xa3a257c2710925)) (q (w 0x150a131c24f04c6 0xb440474543819a 0x16862a182a3011f 0x7f2271c2e309c5) (w 0x168422141fd8a96 0x19c089835b05e6 0xce42c381b90672 0x98e0dc811304c6)))) (q (q (q (w 0xca619485450991 0x110e244857d096d 0x1516195835b05ee 0x152e24682490981) (w 0x151612781b90a89 0x10d4088814b04b1 0x24c2c5457d833e 0x34c0ba814b059e)) (q (w 0x150c08881890316 0x22a2c3c19f086a 0x3e400181450162 0x6240c581750d12) (w 0x10d42e48111001e 0x134c12b852b033e 0x44c13185450b0e 0x3e03a81b90516))) (q (q (w 0x50426982570b05 0x98c2a28667027e 0x44c127800f02ee 0xa4412f400f8372) (w 0x9b42d54257882e 0x12041d3847d08f2 0x13142f584c084c7 0xa46193836884db)) (q (w 0x14ae23f848308f2 0x12022a2c00f0372 0x5240a5425384a6 0x44418b85cc8297) (w 0x9b613684c28b07 0x44413785ab0945 0x16960a4853b04be 0x19a217fc2ff0729))))))) (q (q (q (q (q (q (w 0x161e2c385ab82ee 0xb242b381d50685 0xa7413082210576 0x11ec147829301d6) (w 0x23c17b82e30872 0x150c23b84790b0e 0xa2c089847f0546 0x94c2a2800f00ea)) (q (w 0x6b42064253801e 0x139413f848c8577 0xaa415d427f8c2a 0x10ea0d6c1ad05ae) (w 0x134c04242a98cb2 0x94c00781b90226 0xbdc29c83e0801f 0x94e00783f10372))) (q (q (w 0x6e41f882f700b1 0xaee00783fb00b3 0x62c125c0f90495 0x160c2be855105af) (w 0xde4058813b027e 0x67c33383ef09da 0x94c15d858707ea 0x3c089828b00ea)) (q (w 0x13f203ac00f0d02 0x18c42e483f305e6 0xaec03a817502ee 0x3e0dc800f04a6) (w 0xa3a03ac10d0289 0x13b41ca42538b22 0x4a417642bb8986 0xda2094c2af0452)))) (q (q (q (w 0xe841dc83af065a 0x36a114c00f0372 0x64c25a401f803e 0x110425b84b3079e) (w 0x2bc2b284d905ee 0x2d41ca41938452 0x134c26c4229806e 0x168419c811305db)) (q (w 0x6e427181930226 0xcb628d83b48327 0x132c26382910969 0x6e419642918372) (w 0x3c1d782f70772 0xc441938416865b 0x45401b84dc8687 0x14b434480e9024e))) (q (q (w 0x6e41ad83430332 0x5e405a81930bfa 0x11b423c4379865a 0xde417b84b7079e) (w 0xde619680af0522 0xbb21e6c3cd0a61 0x70a176c11306f2 0xd0e0a283430332)) (q (w 0x3ce2e680f304e5 0xca407980b50685 0x64c089837905da 0x9ce151832d02f2) (w 0x12dc259823b079d 0xa4405781b906d2 0x9cc0a081c30322 0x8ee195832d02f2))))) (q (q (q (q (w 0x44c11d84d30a45 0x24c2ad423b8372 0x51403a81050b62 0x9ce05d86670b0e) (w 0xecc1d78129076d 0x44c1ba82730282 0x8ec333800f0516 0xc22a41298326)) (q (w 0x17f408885510316 0x18d2139c19f086a 0x44c139855900ea 0x4a4057819f0cce) (w 0xb1a03ac1930476 0x19ba148c19f05ca 0x13541c842ed8372 0xbf411080188657))) (q (q (w 0xafc07c82ed0656 0xb7c164829101d2 0x50415184d30c6a 0x4a405780750196) (w 0x199c09381b90226 0x660c9823b033e 0x15440c5824b0295 0x4ec09f831701e2)) (q (w 0x199c00c80b1016a 0x67c21a800f0226 0xed200cc23b0326 0x17241d882f30b7e) (w 0x5d40bc817701e2 0x3c0dc823b0032 0xfec02c80198326 0x50413940598032)))) (q (q (q (w 0x2bc2b780758cce 0xe6c0bc80b500b2 0x44c00781930032 0x66064853e801f) (w 0xe0a02cc371087d 0x1312094c221043a 0xb4a09dc39709ce 0x13e41de83c304d2)) (q (w 0x174c224419386de 0xb41d0844b088e 0x180412484088443 0x8ee037806506de) (w 0x92e1ca803b08dd 0x3c412f826f04f9 0xa2c29983248523 0x802176c00f014e))) (q (q (w 0x1ac06e4201840a 0x37601681ba80d7 0x5620bfc02d02fd 0x3340d6415982ae) (w 0x6ee19a8236835b 0x17a00bc017029d 0xd842a3405d80ba 0x53e1b1856880bf)) (q (w 0x33a11bc3370bfd 0x33412240cf8372 0xe0308002819b 0x53a030c2790491) (w 0xa0c2c7414f85d2 0x8de0168236848b 0xa82124c1750565 0x14b41618189054e)))))) (q (q (q (q (q (w 0xc54069818884f3 0x8ea141c69102c2 0x1c40358603049e 0xf34165805e80d7) (w 0x46c29d841704de 0x1bc05f405f8652 0x173c1b9423b80e2 0x93e1ce80130786)) (q (w 0x294127804b09f5 0x44407c814102d6 0x4140a4814d0a7a 0x67c21a855b0316) (w 0x2a41d380ab05da 0x622082c28b001e 0x18d408680ff0a7a 0xdda07fc19f0296))) (q (q (w 0x1394276838704ca 0xa2c1d3810d851e 0x81418c8274849f 0x6dc06982c1068a) (w 0x93c2a6814105a2 0x22407f85c90546 0x10d41458113020a 0x2a405580a7033e)) (q (w 0x3fe1768667001e 0x432082c10901a5 0x4140c4811105b6 0x5dc0ba8635074e) (w 0x29c05580a901fe 0x67c21a800f0516 0x1f42ec40ff85da 0x74c1048566849f)))) (q (q (q (w 0xd241a2824304ea 0x1bc05e40d181a2 0xa3c1b882a880df 0x29c07f82e3050e) (w 0xa2c00780a9074e 0x90c2d0810c8487 0x29c07f82ed0226 0x3c05483a70156)) (q (w 0xaa42c6400f8516 0xa2c01684490742 0xd6c016861081ff 0x436053810c8487) (w 0xa1e0d485590d11 0xc4c24f84d7063d 0x19dc24e849f0942 0x2b400780a908ea))) (q (q (w 0xa2e056800f0936 0xada150c3ad0879 0x1214299823d064e 0x1274250831308ea) (w 0x167c08842a98932 0xb4c0c8818b02c2 0x14cc2bc8077084e 0x12841938495090a)) (q (w 0x127423a80a70552 0xbdc15080ad093e 0x3c056849d092e 0x5dc333428b8516) (w 0x52c2d582f88553 0x53a159c19f019a 0x67c15bc6350592 0x13341438497093e))))) (q (q (q (q (w 0xa84056849b0156 0x18d2161c0ad093a 0x67c15982d101a2 0x125c17b82c30542) (w 0x2b40538113093a 0xdaa068c28b001e 0x3c250849d064e 0xed2145c0d10372)) (q (w 0xa861fb8393074a 0x122425b8297079d 0xe941d742978a52 0x6e417b83f1071a) (w 0xe5c1d283b88567 0xacc26c832707f6 0x14ac0dc82a10372 0xa2c05c80b70372))) (q (q (w 0x6e42a9428b81a2 0xfd2150c0d107ee 0x44c14382eb056e 0xa0a143c19f07f2) (w 0x1d40bb81750382 0xfc41438075833e 0xfb405c80b30226 0x17041f04283801e)) (q (w 0xa2c0dc82a10506 0xfc2141c0d107ee 0xa0e068828305ee 0x414084853d0551) (w 0x18d421a855b0316 0xcc42424287833e 0x127406881b906b6 0xcc41c342a1801e)))) (q (q (q (w 0x161416680370726 0x6e404281b909b2 0x2dc05c828301a2 0xccc1bf40858542) (w 0xccc1d041b98726 0x1d40f142a1876a 0x11ea03ac11309a6 0x78e17983b1071e)) (q (w 0x1d40f185a109a5 0x125c05980b9016e 0x3c089808505ee 0x1d6141828b01a2) (w 0x1232042c2cb029d 0x10e2068c3d3044a 0x53419041e38ce2 0x12742cd84a08507))) (q (q (w 0x6ac12f428b893e 0x66412f42a9834e 0x5d412b42b38336 0x11ec12883b084af) (w 0x10ac0428428856f 0x4c41b6842d0862 0x11d2161c0cb024e 0x14cc11181df83be)) (q (w 0x28c05d83a70082 0x64e0c9840a8447 0x6c11182d380d2 0x4040c1819d02de) (w 0x35c2938025023e 0x70c0c880c903ea 0x88e0bb80750586 0x10cc21486730b79)))))))) (q (q (q (q (q (q (q (w 0xbae217842d0862 0xbb618984eb0925 0xbb42648575091d 0xbb6157831f07aa) (w 0x34626080d10989 0x12cc1e782250911 0x89424542f3896e 0xbde25d84bf07a2)) (q (w 0xed41dc82250751 0xbdc17682510732 0x34619480d105e6 0x11e4112c2cb0801) (w 0x120c23f847d08f6 0x34606882e70652 0x130c25e82250969 0x19406884c70996))) (q (q (w 0x47c074818302de 0x2cc0d982eb01ae 0x70c0c88223016e 0x1d419482e70586) (w 0x3460bb80c90196 0x2dc1cf80570851 0x7d4218841f0626 0x4c41b6842f085a)) (q (w 0x10ea02bc0cb00ea 0x13d4223843d0826 0xfb2111c191005a 0x2741fb83eb00c2) (w 0xbec0be816e80c3 0x88c131806100ca 0x1861d385650322 0x1124174802d09b5)))) (q (q (q (w 0x29c03084c3096a 0x3a407b81b3015e 0x35c091811f006a 0x70c06480cb03ea) (w 0x35c281406182ee 0xe7c18985ae80cb 0x10c4219841f0852 0x6cc032842f085a)) (q (w 0x1d403080b70166 0x70c06880c90196 0x141202bc17700ae 0x3d411d816f030a) (w 0x61a030c5f7022e 0x20404480d182ce 0x4942f280d90186 0x186107804f00c2))) (q (q (w 0x27c0da806b08a5 0x5bc0c280a480d7 0x45c07a811900d6 0x20404f80d080d7) (w 0x102a040c12501b2 0x102420283dd0422 0x204021865b0092 0x704030806b0bca)) (q (w 0x1ae07f843c80c3 0x2a4053802d00c2 0x186173832906b6 0x61c0e8814d0181) (w 0x10c05080490062 0x95a018c0ed0242 0x10e0b882f90522 0xd6c024c02d00d5))))) (q (q (q (q (w 0x70c021803100d7 0x7d402b80610d12 0x2ac173832900ea 0x17a018c0a9014e) (w 0x1a422c405f8256 0x17c24a406182de 0x17e09581110292 0x62408b80f500c1)) (q (w 0x1ec223405f80be 0x10f41e0843b0872 0x14cc016800700be 0xb9c19480bb06b6) (w 0x128a003c1370382 0x4440b184a905b2 0x4a4149405f828e 0x62c02d8073003a))) (q (q (w 0x62408b811902de 0x1264042849680c3 0x18203dc4a10936 0x49c1d3807b0b4a) (w 0xb9c194807b0486 0x127a030c3a7024e 0x2bc1d380610576 0x4ac0e08137000e)) (q (w 0x10414781de800f 0x1ac29980ed0242 0x10c1d382e70652 0x10e0bc82e70176) (w 0xc8c32e82950559 0x9bc13e80f080c3 0x186280806080d7 0x127424d85bd092d)))) (q (q (q (w 0x100c2ca407b8942 0xb9c03d80610276 0x206233849e80c3 0xe9c02180b100c2) (w 0x1a240e1817102f2 0x7d402b8031000e 0x17c252400780ea 0x3dc13c40318222)) (q (w 0xdfc276843c8087 0x110a02fc02d088a 0x19c2a5406185d2 0xd6c03083f50766) (w 0xe9c2b28469014e 0x17c03d806184c6 0x93421e407b874e 0xb402f80858872))) (q (q (w 0x9340a9847c80bf 0x2262b2835b08d2 0x121421e86270795 0x22604484a1093a) (w 0x1ee02f807b015e 0x133c25882f508d5 0x130c20c84b48187 0x10c2b2807b0892)) (q (w 0xa8c0e1812b026e 0x3dc0e5862c80f7 0xbe418a843c81a3 0x1ac18a822081ff) (w 0x5d40b8802d01fe 0xba42f5406b82f2 0x128424e849b092e 0x3440bc806b00c2)))))) (q (q (q (q (q (w 0x1c02b807b0382 0xe9c040807503ea 0x7d402b807b02f2 0x5ba003c00700ea) (w 0x45c07a808b00b6 0xc4035c1890316 0xbac06781c30556 0x9441d7403180ea)) (q (w 0xc41ad407b88f2 0xb9c19480b300ae 0xc600380b7015a 0x111422086710b79) (w 0x20621c844b088e 0xca407fc35b005a 0xdc4224412985ce 0xb9c01881290277))) (q (q (w 0xc600380b70652 0x10a079c0f30289 0x33c0e180f30556 0x10c09580d0819f) (w 0x34406781a481a3 0x2060408448819f 0x137c259829708f1 0x15dc1fa40d18aca)) (q (w 0x34423e83b30c2a 0x33c068c081005a 0x15c03a82a30062 0x2e405680b70166) (w 0x10741ad4007800e 0xbe41e6826f082e 0x6440ce81990336 0x10f407783c08063)))) (q (q (q (w 0xd6c01684390896 0x162067c2e70652 0xc406781a70356 0xd0202cc2e70652) (w 0xaa4265849f0b22 0x132c26184bd0596 0x1660c8832900b2 0x111c21e863f0781)) (q (w 0xd541ab80310896 0x782018c191005a 0x222067c19b01ee 0xb403040318062) (w 0x69c0d5808105f2 0x4ea018c031015e 0x130c25a82e90aca 0xa8c02c80cf0062))) (q (q (w 0x1c02b807503ea 0x105c2e1853a8063 0x6640cd811b04de 0xf4a02cc3290322) (w 0x1861d983f50b02 0xb9c194805901fd 0x164159813a80b3 0xffa02cc32905ce)) (q (w 0x3440cc819b019e 0x2dc05682a300b2 0x15c00380310166 0x5cc13e400780ea) (w 0xff42118313018a 0x6540cb842f084a 0x57c05081868063 0x1884084811f0242))))) (q (q (q (q (w 0x4e40ba867f0d22 0xc202bc1d70a0e 0xc4c32081a501ba 0x10cc211839f077e) (w 0xc604a8057085e 0x188409680550531 0x4e40b881750d22 0xc42ae80bb0b16)) (q (w 0xca400381d700ea 0x94c24f4059874e 0x1661d380590103 0x5e405485070ab9) (w 0x10c41aa80308113 0x2240538057034a 0xe8c13883e48063 0x16e4228808308ba))) (q (q (w 0x3640af8283030e 0x42416a811f00b2 0x5d433f86910c42 0xc42ae85070272) (w 0x2241d381d702f6 0x10f2018c075000e 0x12da02bc02d0442 0x14d402cc4bf0ba2)) (q (w 0x12b42b2835b05e2 0x15e1d3864300ae 0x20e25d82ef0965 0x14d425f82ef096d) (w 0x2562b2835b0106 0x12041db82cd07f1 0xd402b8011012a 0x42416a811f0242)))) (q (q (q (w 0x5d433f86910c42 0x84c283813902e2 0x2241d381d70062 0x692018c075000e) (w 0x3ea02bc42f027a 0x35c293811f0146 0x6fc0de8691012e 0x15e02b84308113)) (q (w 0x340c185b702dd 0x35c293811f006a 0x2243488011012e 0x644003807500ae) (w 0xc40ce81bf037a 0x15e11a867e801b 0x112c21e85bb0781 0x15541454089805a))) (q (q (w 0x125c17a8464812b 0x15ac04a40c58aaa 0x25603a8213057e 0x13c062c0c506b5) (w 0x84c2b280950242 0x84c05581d900ea 0x9a41ea409580ea 0x33e2b28341067a)) (q (w 0xfb41e5857b0879 0xb2406784750756 0x112c0338098819f 0x120c1ec83fb0772) (w 0x20404a80cf0942 0x6cc0a880570112 0x6fc0c8867f021e 0x15041d380750426))))))) (q (q (q (q (q (w 0x1c01881bd001a 0xc0411780208103 0x7bc0b682bf0432 0x9400b80530202) (w 0x188406b8527023e 0x2c405381a70356 0xa8c0df86910102 0x6f403a800d0426)) (q (w 0xb4a010c0070062 0x48c012816f002e 0x159406240818322 0x48415f81e88113) (w 0xad40ea81c8812b 0x854046830b00c6 0x64c1518069058e 0x22404a811d008e))) (q (q (w 0x15c0c8808101b2 0x19fc08781b302b6 0x9341a084ca808f 0x11c299833f0516) (w 0xb2408781b302a2 0x2bc00885410cfe 0x84c01080b50152 0x6f40df800d0aca)) (q (w 0x1c03a80310322 0x18840768636801b 0x1a440eb85070d12 0xfc20840218272) (w 0x6c0f780530ada 0x94158818302de 0x35c293820b023e 0x6f40cd809700ca)))) (q (q (q (w 0x2b405b80b30042 0x6e09c86910172 0x8608f810906cd 0x15941ad85350105) (w 0x11e02c84c88063 0xc415b840f00f5 0x176c16a8047095a 0x1a240b886210042)) (q (w 0x1a4405b81d70a0e 0x69400d85650272 0x3403a80ad0022 0x14bc14d4021800e) (w 0xad40e7803183aa 0xfe348803f0616 0xd0419e826707a9 0x11e2b2833d0cbe))) (q (q (w 0xee423880390509 0x15e24183fb072e 0xedc1fc857b0891 0x15a02cc48107ae) (w 0xb240088059008e 0x6f42a0867f007e 0x4e400d80210322 0x2b405c8011034a)) (q (w 0x1c00680b3016e 0x16041f8400780ea 0x11e422083af079e 0x11f40308444801b) (w 0x6e12684968023 0xebc1c685cf092d 0x8605780b10166 0x6606581770031))))) (q (q (q (q (w 0x5c40bc8563073d 0x52c12c82df0b9a 0x10c421682af033e 0xe001808a807f) (w 0x4fc18b82d704f1 0x13b41be80b10156 0x10b4151819f0846 0x13407381ad051a)) (q (w 0xfc0d6828d0386 0x10d403a841f0852 0x9d201fc007033e 0x9cc18c8205015a) (w 0xb4404983450582 0x3540a58175036e 0xa8c06684870222 0xfc0cf81d7086a))) (q (q (w 0x284090403f800e 0x5dc31a8287020a 0x67c21a86670d12 0x92404f816e808f) (w 0x4c416f811101aa 0x10d402381c10256 0x168c2464047833e 0x11ba026c47d08d6)) (q (w 0x15e0a783950ae2 0x13602b804d0981 0x13425a80210961 0xb2418181cd06b6) (w 0x2ec04983530692 0x49c1738073074e 0x8602d819f026e 0xdcc1e184ef0025)))) (q (q (q (w 0x84036844f09fe 0x3d409b80470226 0x9240b7805b0a5a 0x44416f80d50382) (w 0x10d401f81310256 0x1aa009c007033e 0x4c408880130166 0x67c21a81c10256)) (q (w 0x4e003803f008e 0x5dc31a81050c6d 0x10d400986670d12 0x192009c007033e) (w 0x67c0d680430262 0x1c01f82a30026 0x4e42f0868a8027 0xfc009802183ae))) (q (q (w 0x4e003819f086a 0xfe00980750425 0x10e016805f0891 0x2b4055804786b6) (w 0x13600982e305ce 0x15e32b833309e1 0x2ac05483a70219 0xeb424e4059815a)) (w 0x4c0568059087a 0x1114174844080b3 0xc3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,55617007925902202247536778),(2,1026919682631073927),(3,16912482398),(5,1026919682631073931),(6,6862900449933186089054),(7,70375254507567),(8,72542412077327683668541534),(9,12550406238),(11,851282596503609479),(12,1135039609732145308),(13,1008872843830304855),(15,109413085282471),(16,1139543212178243759),(18,96768768655499),(22,516155),(24,623994625993192157998587707548),(31,11677991006),(33,8855446063961361596479),(34,67705712620638843091812430),(35,594278925565718335328590086238),(36,1008908581582602303),(38,1080992564100726878),(43,72542411919669257225043985),(44,1080951330334163038),(46,103366643605651),(47,72543814155971476010549311),(48,131953878491194),(50,1058448728581857449),(55,828761848379859091),(63,711654509138894875),(66,1008908579233275962),(67,3800466176732373311510),(71,76473450479738993033724076),(72,6862904953532679569543),(94,828761848379785363),(95,873792345753075846),(96,873796743799586950),(97,16107815023),(99,873797843311214726),(102,139104395690157),(105,1026919682631098536),(106,1139513522210095258),(109,95668787273862),(111,101716571013289),(113,1026922431611502712),(120,810742502202212376),(126,1053944579064430763),(128,1053944578930204810),(129,1053943479552794762),(136,1026923531391565992),(151,564559297458018821956389093522),(153,96218610016398),(165,128655411290286),(172,1139542662825058485),(174,68915413320611903885770907),(178,927840490828922958),(182,72846488553454369823391887),(191,562999985160208413),(192,549472143847800858),(210,95663820357678),(214,16980467885),(216,139104395952333),(218,7158124917955404873866),(219,1139543212648267963),(220,102264246067216),(221,481939042305957930),(230,936862533691826311),(235,16174776489),(238,76473265980763713637466300),(241,102264782659642),(243,936862535504167106),(244,113813010628742),(245,14564253830),(248,1139543211440201929),(249,132506990485680),(253,1085496717980852429),(254,129207784562827),(255,1062978719843991756),(256,128657693171867),(265,102266259095598),(275,4624869764775942602002249773301894),(276,689116716839723023),(278,1026919682966675598),(281,132506722099345),(283,481918149437308975),(285,873792346625597578),(287,15637995688),(288,134704738664600),(290,481935743771074586),(291,8264789925497473319000),(292,102816485335207),(293,927820696128970767),(295,4501442453182268006429),(298,711616023278788623),(300,9335133493863080427692),(303,98967590600824),(309,9335079445721964413122),(310,9298239938640216834110),(312,4243161012903637934105),(315,138553297805468),(317,481917598943272974),(319,594267439737468368120017854546),(320,517964540790104138),(322,391847254522273806),(324,3357663239872641736721),(326,101716503920686),(335,85765866643483),(336,102264782938136),(337,227),(345,103916399558776),(346,15638003880),(348,8744306190573187645514),(350,1008919573410086987),(359,1139543212648267957),(368,1139544862251368629),(369,15704998011),(370,7490224873471770607772),(371,16108044399),(380,1008905284121591904),(381,837756402310529047),(383,356563003147327393031738703903),(385,130307833077937),(390,8634013089031708565704),(391,98967590600806),(392,98967590600818),(397,50031738740758),(398,3357586670432639229969),(412,1523835),(413,3947868970543292342289),(428,70727990267164121402572847),(441,1080944184179867760),(445,15637995687),(448,414381198463688735),(466,3210012717842962784273),(467,15033630809),(484,8255094843),(486,810742502202245148),(493,139100905865302),(495,1067411942136045615),(497,1139543212648169648),(515,1085495068646301872),(522,1053937981860438171),(523,1135006073687965820),(524,4722915984153504366651),(525,644062579630792729),(528,4464630029828476837910),(538,16980418748),(543,837768498281513018),(555,56826413405905891104096402),(561,72543149811950203743961174),(599,76166901946214259473244185),(616,113813011112078),(618,33247747651866065744683025),(624,1058448728514674830),(626,1080949679992873053),(628,1835103),(633,1139543212648366288),(635,1294431),(643,132503769120943),(644,1134993976173994014),(645,16913268865),(646,123155906568222),(647,16107962497),(648,62871780463815627174445190),(649,13423403142),(650,16107724911),(651,8412557569709464420506),(652,6845816915),(654,8892344067255361183910),(655,8634085096041432768608),(656,15033442406),(658,1053944579064004651),(659,11745435790),(667,56826302419136743351861262),(669,1080962878159519856),(673,16980517037),(676,139100905865336),(678,1139543212648317098),(679,1103505068840812700),(680,139100771729578),(683,103915594293390),(687,1085491220020134095),(688,86869673467934),(691,1085497267870892232),(694,1085491219147604166),(697,594258372277114248907949727775),(699,391847254522282009),(700,36876480672772091640733722),(701,391845605254864921),(703,1053956675907190982),(708,33249039131134402605752334),(713,97318457368710),(715,644066427921489942),(716,72846488427326089177825432),(718,684596625544568846),(720,1139543212647989422),(721,4243215057748501389391),(723,936862535235461255),(724,846779546028163211),(726,3468402267055859392541),(728,139104060407995),(730,4722884457306241327166),(735,4722884457307113766974),(747,1008927826257715356),(752,139104395583661),(753,932341891634348177),(754,103366643761299),(756,409861653031788558),(759,16980025520),(761,8265082710607321956496),(765,7489927593560938135594),(766,132503702012077),(774,927828394320977935),(777,4501415429385480650778),(782,68915929865480813361356946),(784,8412526042313250930856),(785,9335079418780842295464),(790,7158183480145401471146),(792,810742502202261534),(793,1067456478330691757),(794,139104060145844),(795,103366643884202),(809,96218677100679),(818,70729023428980979902275750),(819,139100771778736),(821,1139544862318485692),(829,139100570378413),(831,132506990280872),(834,1053956125748215946),(840,16175112368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1302394,get4 s1302394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1302394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x130427285790919 0x18e1a882e908fa 0x14641e7824f0911 0x1841a8806308f2) (w 0x126c174849680c7 0x6d4052807700c6 0x145406181fd009e 0x29c00980ad00b2)) (q (w 0x136026803f0546 0x12602180b10091 0x13e06b8665023d 0x112402480b500bd) (w 0x4c40274049805a 0x111c210843a80b3 0x2dc02fc3a105f6 0xb422484390092))) (q (q (w 0xb8c1ad804d0026 0x10fa024c01305ce 0x10dc0d480410266 0xbec09b80870386) (w 0x10c21c8441087a 0x11d2031c3a7005a 0x15841f0406988c6 0x19c2cb852680d7)) (q (w 0xccc188406d8542 0x1b40344075887e 0x1ac03a80d70bc6 0x6a41ad8137074e) (w 0x18c05d81370386 0xfc0268049035a 0x1272034c0070026 0x15c035c43d0666)))) (q (q (q (w 0x2c41ad80578372 0x6b403183a700d2 0x4c01f804d0092 0x15ec1e64063800e) (w 0x6a41ed863101e2 0x4dc02081c30266 0xba412340418176 0x19c18d848c80d3)) (q (w 0x1a423e83f50766 0x30c03080410162 0x6b4026801300c6 0xe9c0038049007e) (w 0xc3c03a84188083 0x5d40bb843f0a76 0x1240d680130082 0x2d40234041800e))) (q (q (w 0x2d402b80130082 0x9fa023c0130082 0x130424d848d047a 0x11c1a8806908fa) (w 0x10405a80af009a 0x93424d40478026 0x1122024c4c308fa 0x21202bc4c70666)) (q (w 0x1ac02b824d0792 0x11e400d84b480af 0x12402b835b05d2 0x10405a8043008e) (w 0x17c21c401b8026 0x10605b802d0892 0x2cc1ad82e90019 0x2dc0598011016e))))) (q (q (q (q (w 0x13400980410672 0x1f4122400d8036 0x8e405680528037 0xb040f980550406) (w 0x5c16883e302da 0x35c2938059004a 0x188401082a302ee 0x4e42f086910bde)) (q (w 0x1c009800d007e 0x3606b8024800f 0x6340c5814d017d 0x8611580328027) (w 0x332006c1350019 0xce047854d020e 0x74c0ed82070acd 0x47a01fc57f0432))) (q (q (w 0x4a020c13501ae 0x8c0f440138b52 0x71c10c402b8056 0xa9c1824043838a) (w 0x2cc13b4047854a 0x13a405684f68093 0x15e16881fe809b 0x131202fc04d06b5)) (q (w 0x130a030c36306ba 0x16b2031c35d06be 0x8342b34067809a 0x18426540698412) (w 0x13403f825a80c3 0x6e00d83ca80d7 0x175a036c2d103e5 0x6c232407583a6)))) (q (q (q (w 0xd8c235401b890a 0xd8c246407788de 0xd94237407b8922 0xd8c1fa408188ca) (w 0xd9424c408387f2 0x5ec10980eb0a4a 0x18c0304085809a 0x18e026809a80c3)) (q (w 0x21e0cf84570aa1 0x10d416881dd0acd 0x22e026809c8113 0x16d2046c04d04b9) (w 0x1340d2408f809a 0x25e02685be812b 0x3a04cc04d0425 0x134136400f809a))) (q (q (w 0x27602685888137 0x1a008c04d0021 0x543294007809a 0x79c103830c802b) (w 0x15da026c2310612 0x1e403140a1869e 0x2be03e81808153 0x11cc1e3817f0871)) (q (w 0x9541c240b58906 0x2fe0ae85168177 0x30e1c3803707d5 0xb12062c365098d) (w 0x16c0c740cf85ca 0xa742fd40d1829a 0x86c010802e81bb 0xbe20d821a8043)))))) (q (q (q (q (q (w 0x2e0058005044d 0xe2424c833b07d9 0x8f403e861281cf 0xa0421d407d8696) (w 0x9402940eb888e 0x18b2012c52701ae 0x14e076819b0256 0x622077c35d0901)) (q (w 0xfe2078c18b082a 0x2cc28740f38a12 0x3fe151805681f7 0x18a082c23f0ad9) (w 0x994033402d805a 0x57c33d811080cf 0x41e06b84a70312 0x3b408b85ef01a5))) (q (q (w 0x41e06b84a7020e 0x41c0d081a30a75 0x66429d410781ae 0xb9c047410981ae) (w 0x4260cd8108811f 0x42406c845b0025 0x3b40b481888027 0xa40c4410d8212)) (q (w 0x18404784c08227 0xdcc24685e501ee 0x129c08681110226 0x4c084810701ae) (w 0xd3c003401381b2 0x14ea009c013011f 0x55c08f80df0216 0x41e0cf806081bf)))) (q (q (q (w 0x199a084c63702dd 0x1874003806102c2 0x116c2538149029a 0x5bc06f81088217) (w 0x25a06fc0130216 0x12e404784c1020e 0x25e06f80f705ce 0x25c04d815904b1)) (q (w 0x37c07b80ed05ce 0x4c047810b02de 0x5401183728027 0x2a00ac013024a) (w 0x129c22d85570332 0x35c06c83730046 0x4c068818f002a 0x5608380068017))) (q (q (w 0x2c0a48167025d 0x4c06884a708b6 0x2c0b581888017 0x3ec043400b8026) (w 0x62c02d800700c2 0x116c07a823b02d6 0x2e00580150026 0x4e28585430a1d)) (q (w 0x17a00ac32f0939 0x125c1778013011e 0xb6c33f40138932 0x5400940238192) (w 0xd7426340138932 0xf8c07284f2802b 0x17e28f849680b7 0x3a043c0f9019d))))) (q (q (q (q (w 0xbe412f828d06ca 0x3a04bc17702ea 0xbfa04dc3ed0a1a 0xd941a684490a4a) (w 0x10f2067c099001e 0x50c04d80cf01ce 0x26604c85ef024e 0x149404283650879)) (q (w 0x10e021844c81a3 0x16c2000c0010055 0x73410f83030402 0x554063818b003a) (w 0x49409182e101ea 0x8b40cf805d09c2 0xc0c0ee402b8246 0x188202ec4d10436))) (q (q (w 0xe941e3404f809e 0x35e1dd83770732 0xf141f3860d0151 0x143a06cc0b3015a) (w 0x51c11b40df8172 0x2b42bd83f881cb 0x2dc1db84810892 0x143c059836307ae)) (q (w 0x2dc056801081cf 0x143c05980e70a1e 0xd7420b4011800e 0x35a076c25f01cf) (w 0x7c2d340a98152 0x1f41da401f81b6 0xa141d083990752 0xa7c050407d816a)))) (q (q (q (w 0xdc05d837f06ea 0x7040b7814700fa 0x8cc18580b70166 0x79405682b501e6) (w 0x86c0fb821d003a 0x157a00ec50b0462 0x740f585130092 0x762858231043a)) (q (w 0xbea00ac0150991 0x2b4079808b0152 0x25405c80b70166 0x7c00e850b006a) (w 0x254003850b0462 0x1a00ec011011e 0x64059801f8a16 0xbe200ec011003a))) (q (q (w 0x70c0938099019e 0xa8c2a18033012e 0x25405880a70136 0x1532019c1af03ae) (w 0xde07485250546 0x1c1a685490a6d 0x17406e85208093 0x117c255834d0696)) (q (w 0x12401a8007097a 0x3141b285490386 0xf7c1834049800e 0x112202ec29d01c2) (w 0x19c248407d81ca 0x28c03881e903ee 0x31402e807d02de 0x6440a084bd0892))))))) (q (q (q (q (q (q (w 0x176003836503ae 0x15ec0168229076d 0x120402e809b00f2 0xf5c01b80490a42) (w 0x168404a83650892 0xb604b80070066 0x75c0c880af0909 0x4421e80070696)) (q (w 0x28c05e8044806f 0x600080a4808b 0x404f85fb0041 0x164c022806f018e) (w 0x1c4048400188a6 0x17c00040218096 0x14340108499093a 0x49c0a1838909aa))) (q (q (w 0xf2c01b82f90bde 0x25404b80fd005a 0x23c019834d0696 0x7400385a101a2) (w 0x4400e85430022 0x8611f821c8003 0x85c05c80ad0a21 0xb6c0028021020a)) (q (w 0x8c402384070612 0x160e0817702ea 0x1340df8241068d 0x11c05b826b0abe) (w 0xfaa010c5a10462 0x8c423983a9005e 0xe1419d847a805b 0x8f4035402f87d2)))) (q (q (q (w 0x78c138402f805e 0xbc1d083e10872 0xd64223402f812a 0x254013802d005e) (w 0xfcc1c0848a804f 0x1fc046402d84f6 0x10e2016c02d0186 0x86c0fb802d01d6)) (q (w 0x1cc0b780c1004e 0x1a12013c231012a 0x49c013800900a2 0x7b40f2830b0b26) (w 0x7c42af82610afe 0x2e4056802103a6 0x2cc02180b7000a 0xd2c2d080010462))) (q (q (w 0x44047801d000e 0x25405c80d88003 0x260008437011e 0x76003835d08dd) (w 0x242328081001d 0x604780950002 0x92004c081000d 0x17bc3108527002e)) (q (w 0x2b400e84710cf6 0x4e434885070172 0x2600480110002 0x74310802308e1) (w 0x1a44004817502ee 0x2600880010272 0xc241bd82d5007d 0x188411884070a3a))))) (q (q (q (q (w 0x4e4348817502ee 0x3c2a1850a801f 0x5d40bb80070c42 0x188a007c1390d22) (w 0x1a4400f80178cf6 0x5b2010c139001e 0xa8c003850b05a2 0x32c0648527009e)) (q (w 0x8609c86910042 0x32c00c82d1009d 0xad200cc1390d22 0x5c20386910062) (w 0x10c184810f0032 0x141c01082310166 0x4e43488009001e 0x1a000c0110002))) (q (q (w 0xac0b740098a1e 0x97c2a882490232 0x12ac33381310222 0x2c1b1845f00a6) (w 0x14c071800700c2 0x1dc1b184ab08be 0x2e000800b000e 0x460cf86330c69)) (q (w 0x5e1ca831d07ad 0x25400b83630ae5 0x2cc056807b0106 0x1c00580df011e) (w 0x24c2a7400b8012 0x40c0db81fb0cd6 0x34c01481750a0e 0xa8c08885510316)))) (q (q (q (w 0x67c2a181d7086a 0x2c0008081003e 0xc06a4017800e 0x10d405f80870222) (w 0x17f40cf82d103ae 0x66407382b28007 0xe541d283b68043 0x1c047835d01de)) (q (w 0x120c12884ae804b 0x2e401284cb0772 0x2b400380f3016e 0x2cc0038003002a) (w 0x2540008017015a 0x132001c00b011e 0x101c22f80158562 0x5c003801d06ba))) (q (q (w 0x101a012c00b0282 0x942308471002a 0x5c00380ed0282 0x44407840158016) (w 0x540cf81d7086a 0x42fe80030296 0x19400a40038016 0x141c33381990042)) (q (w 0x42fe80030272 0x11c2001c0070016 0x3c00e81650022 0x5dc0ba800b0002) (w 0x150c00281648003 0x5dc0ba80170016 0x15fa000c0030002 0x166416e82d5047e)))))) (q (q (q (q (q (w 0x2cc05b8231080e 0x5d407680ad0382 0x11c2002c00702ee 0xc0008005003a) (w 0x162000c00b002e 0x74c03440038192 0x2e0648018800b 0xbe2002c1db0009)) (q (w 0x2140dd400f83ae 0x67c17c843d0006 0xe24c80010352 0xaf400182b90691) (w 0x127402b805f0932 0x121415181b10a86 0xd341a58001041e 0x143c1b2801f000e))) (q (q (w 0x1fc0314003800e 0xe5405580b107f2 0xd941a7834d013a 0x2ac1fc401183f2) (w 0x83c008803d0496 0x1542f9401186ca 0x2c02d806d0582 0x10433381af0202)) (q (w 0x5dc0eb8527001a 0x178415185ef0c42 0x7c000820f0272 0x12f400884908017) (w 0x12ac00584310b42 0x1c00f849f0892 0x67c066400d8002 0x22404980748023)))) (q (q (q (w 0x4440a580d5059e 0x67c0eb801104be 0x12ac00f800b001a 0x452006c00908be) (w 0xd340bd85a101a2 0x50c1c4803b024e 0x254000801f0bde 0x341b284950016)) (q (w 0x560048007069e 0x10f40a5800501fd 0xc000820f002a 0xd9424a800b003e) (w 0x16004800d000e 0x7c0cf8011001d 0x34004800706ca 0x4c17c400f800a))) (q (q (w 0x2c00785a1000a 0x340038365092a 0x6a002c009003e 0x126400281d7035e) (w 0x2c00785a1087a 0x1c00f8365092a 0x3400182610012 0xe42001c001041e)) (q (w 0x168a002c39506c6 0x41fb83e904a2 0xe6c1f583f107f2 0x2600180ad016e) (w 0xf5c1ca82890921 0xf6414483968017 0x4005835d0926 0x2400180b90166))))) (q (q (w 0x17a2005c007069e 0xa141cc400d869e 0x1672007c34f078e 0x2dc1a7800f001a) (w 0x1c00480030166 0x17bc0118620801b 0x1c00281390a4e 0xf401c837d0716)) (w 0x24005800d006a 0x180010172 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h80 h91 h95 h96 h109 h123 h124 h128 h136
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s1302394 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z1903 u109 109),Z3986,(R u65 Z24 65)⟩,⟨Z647,(R u63 Z2394 63),(R (R Z4122 u107 107) u124 124),Z647⟩,⟨Z1074,Z2897,Z1074,Z1074⟩,⟨(R Z1471 u157 157),Z3905,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R Z189 u66 66),Z2011,(R Z4024 u109 109),(R Z189 u66 66)⟩,⟨(R u80 Z752 80),(R u34 (R u18 Z2560 18) 34),Z4140,(R u80 Z752 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3093 u59 59) u188 188),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1533,Z3924,Z1533,Z1533⟩⟩,⟨⟨Z336,(R u98 Z2157 98),(R Z4059 u115 115),Z336⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2747 u119 119) u125 125),(R Z4162 u121 121),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1226 96),(R Z3201 u190 190),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z3945,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2329,Z4102,(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),Z2802,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R u63 Z3267 63),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩,⟨Z1754,Z3965,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1942 98),(R Z3998 u109 109),(R u65 Z28 65)⟩,⟨Z658,(R u63 Z2402 63),(R (R Z4127 u109 109) u115 115),Z658⟩,⟨(R u82 Z1109 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3909,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2031,(R Z4028 u115 115),(R u65 Z237 65)⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 (R u82 Z2587 82) 98),(R Z4148 u121 121),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1192,(R u63 Z3126 63),Z1192,Z1192⟩,⟨(R u96 Z1539 96),(R Z3930 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z343,(R (R Z2193 u59 59) u171 171),(R Z4063 u124 124),Z343⟩,⟨(R u82 Z906 82),Z2753,(R Z4166 u121 121),(R u82 Z906 82)⟩,⟨(R u91 Z1262 91),(R (R Z3227 u125 125) u128 128),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3951 u109 109),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u91 Z541 91),Z2345,(R Z4108 u115 115),(R u91 Z541 91)⟩,⟨Z1023,(R u63 Z2811 63),Z1023,Z1023⟩,⟨(R u123 (R u91 Z1382 91) 123),Z3328,(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩,⟨(R u98 Z1826 98),(R Z3970 u107 107),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1982 u167 167),Z4010,(R u65 Z32 65)⟩,⟨(R Z669 u109 109),(R (R Z2459 u16 16) u176 176),(R (R Z4131 u109 109) u124 124),(R Z669 u109 109)⟩,⟨Z1126,Z2965,Z1126,Z1126⟩,⟨Z1500,Z3914,Z1500,Z1500⟩⟩,⟨⟨(R Z295 u66 66),Z2045,(R Z4032 u124 124),(R Z295 u66 66)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2692,(R Z4154 u115 115),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u96 Z1213 96),(R u63 Z3136 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1546,Z3935,Z1546,Z1546⟩⟩,⟨⟨Z347,Z2233,(R Z4084 u109 109),Z347⟩,⟨(R u82 Z914 82),Z2781,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),(R u63 Z3238 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1731 98),Z3956,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u91 Z555 91),Z2374,Z4113,(R u91 Z555 91)⟩,⟨Z1057,(R u63 Z2820 63),Z1057,Z1057⟩,⟨Z1394,Z3641,Z1394,Z1394⟩,⟨(R u98 Z1836 98),(R Z3975 u115 115),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2005 u111 111) u119 119),Z4018,(R u65 Z127 65)⟩,⟨(R (R Z747 u16 16) u143 143),(R u80 Z2479 80),Z4136,(R (R Z747 u16 16) u143 143)⟩,⟨Z1158,Z3010,Z1158,Z1158⟩,⟨(R u96 Z1527 96),Z3918,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z309,Z2059,(R Z4054 u107 107),Z309⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z2721 u181 181),Z4158,(R u96 (R u80 Z823 80) 96)⟩,⟨(R u96 Z1217 96),(R u63 Z3140 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u63 Z1573 63),Z3939,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2297 u173 173),Z4094,(R u65 Z434 65)⟩,⟨(R u91 Z960 91),Z2793,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u82 Z1329 82),(R u63 Z3246 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1739 98),Z3960,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z621,(R u63 Z2385 63),(R (R Z4118 u107 107) u115 115),Z621⟩,⟨Z1069,Z2859,Z1069,Z1069⟩,⟨(R u96 (R u91 Z1426 91) 96),Z3897,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z1866,(R Z3979 u124 124),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1932 98),Z3992,(R u65 Z25 65)⟩,⟨Z650,(R u63 Z2396 63),(R Z4123 u107 107),Z650⟩,⟨Z1075,Z2901,Z1075,Z1075⟩,⟨Z1478,Z3906,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z231 65),Z2019,Z4025,(R u65 Z231 65)⟩,⟨(R u80 Z755 80),(R u98 (R u82 Z2577 82) 98),(R Z4142 u115 115),(R u80 Z755 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3094 u59 59) u188 188),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1535,Z3927,Z1535,Z1535⟩⟩,⟨⟨Z340,(R u98 Z2160 98),Z4060,Z340⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2748 u119 119) u125 125),(R Z4163 u124 124),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1228 96),(R (R Z3224 u125 125) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3948,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨Z455,Z2332,(R Z4103 u107 107),Z455⟩,⟨(R u82 Z1007 82),Z2804,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u91 Z1375 91),(R u63 Z3269 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z1763,Z3967,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1943 98),Z4000,(R u65 Z29 65)⟩,⟨(R Z666 u109 109),Z2435,(R Z4128 u109 109),(R Z666 u109 109)⟩,⟨(R u82 Z1113 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3911,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),Z2040,Z4029,(R u65 Z238 65)⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2619 u59 59) u179 179),(R Z4150 u124 124),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u96 Z1210 96),(R u63 Z3127 63),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 Z1540 96),Z3931,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z344,(R (R Z2195 u59 59) u171 171),Z4064,Z344⟩,⟨(R u82 Z907 82),Z2755,(R Z4167 u124 124),(R u82 Z907 82)⟩,⟨(R u91 Z1264 91),(R u63 Z3232 63),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3952,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u91 Z544 91),Z2367,Z4110,(R u91 Z544 91)⟩,⟨Z1038,(R u63 Z2814 63),Z1038,Z1038⟩,⟨(R u123 (R u91 Z1383 91) 123),Z3488,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩,⟨(R u98 Z1827 98),(R Z3971 u109 109),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1983 u167 167),(R Z4012 u121 121),(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 Z701 80),(R (R Z2460 u16 16) u176 176),(R Z4132 u109 109),(R u80 Z701 80)⟩,⟨Z1129,Z2966,Z1129,Z1129⟩,⟨Z1510,(R Z3915 u121 121),Z1510,Z1510⟩⟩,⟨⟨(R Z299 u66 66),Z2047,Z4033,(R Z299 u66 66)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z2694 u115 115) u124 124),(R (R Z4155 u115 115) u121 121),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1214,(R u63 Z3137 63),Z1214,Z1214⟩,⟨Z1551,Z3936,Z1551,Z1551⟩⟩,⟨⟨Z348,Z2242,Z4086,Z348⟩,⟨(R u82 (R Z916 u66 66) 82),Z2782,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1319 82),(R u63 Z3239 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1735 98),Z3957,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z560 u107 107),Z2375,(R (R Z4114 u107 107) u109 109),(R Z560 u107 107)⟩,⟨Z1058,(R u63 Z2821 63),Z1058,Z1058⟩,⟨Z1414,Z3866,Z1414,Z1414⟩,⟨(R u98 Z1837 98),Z3976,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2008 u111 111) u119 119),Z4021,(R u65 Z128 65)⟩,⟨(R (R Z748 u16 16) u143 143),(R (R Z2482 u111 111) u128 128),Z4137,(R (R Z748 u16 16) u143 143)⟩,⟨Z1161,(R (R Z3013 u121 121) u124 124),Z1161,Z1161⟩,⟨(R u96 Z1528 96),Z3919,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z310,Z2063,(R Z4055 u109 109),Z310⟩,⟨(R u80 Z825 80),(R Z2722 u181 181),(R Z4159 u121 121),(R u80 Z825 80)⟩,⟨(R u96 Z1222 96),(R Z3198 u190 190),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z1574 u27 27) u32 32),Z3940,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2299 u173 173),Z4096,(R u65 Z443 65)⟩,⟨(R Z966 u115 115),Z2794,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u82 Z1331 82),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1740 98),Z3961,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z622,(R u63 Z2388 63),(R Z4119 u107 107),Z622⟩,⟨Z1070,(R Z2881 u184 184),Z1070,Z1070⟩,⟨Z1447,Z3899,Z1447,Z1447⟩,⟨Z1881,Z3980,Z1881,Z1881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1936 98),Z3994,(R u65 Z26 65)⟩,⟨Z652,(R u63 Z2398 63),(R Z4124 u109 109),Z652⟩,⟨(R u82 Z1103 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1490,(R Z3907 u107 107),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z232 65),Z2020,Z4026,(R u65 Z232 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u82 Z2583 82) 98),Z4144,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3096 u59 59) u188 188),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1536,Z3928,Z1536,Z1536⟩⟩,⟨⟨Z341,Z2166,Z4061,Z341⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2750 u119 119) u125 125),Z4164,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1231,(R (R Z3225 u125 125) u128 128),Z1231,Z1231⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3949,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z512,Z2333,Z4105,Z512⟩,⟨(R u82 Z1009 82),Z2805,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R u63 Z3270 63),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,⟨Z1779,Z3968,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1948 98),(R Z4006 u115 115),(R u65 Z30 65)⟩,⟨(R Z667 u109 109),(R Z2456 u176 176),(R Z4129 u109 109),(R Z667 u109 109)⟩,⟨(R u82 Z1115 82),(R (R Z2933 u59 59) u185 185),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3912 u115 115),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z2042,Z4030,(R u65 Z239 65)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2647,Z4152,(R u96 (R u80 Z813 80) 96)⟩,⟨Z1211,(R u63 Z3128 63),Z1211,Z1211⟩,⟨(R u96 Z1541 96),Z3933,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z345,Z2229,Z4080,Z345⟩,⟨(R u82 Z910 82),Z2767,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1273 91),(R u63 Z3234 63),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3954,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u91 Z546 91),Z2369,(R Z4111 u121 121),(R u91 Z546 91)⟩,⟨Z1051,(R u63 Z2815 63),Z1051,Z1051⟩,⟨(R u123 (R u91 Z1387 91) 123),Z3496,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,⟨(R u98 Z1828 98),Z3972,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1988,(R Z4014 u124 124),(R u65 Z125 65)⟩,⟨Z724,(R (R Z2461 u16 16) u176 176),Z4134,Z724⟩,⟨(R Z1153 u151 151),Z2977,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1519,(R Z3916 u124 124),Z1519,Z1519⟩⟩,⟨⟨Z300,Z2051,Z4052,Z300⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2697 u115 115) u124 124),(R (R Z4156 u115 115) u124 124),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1215,(R u63 Z3138 63),Z1215,Z1215⟩,⟨(R u63 Z1568 63),(R Z3937 u121 121),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z2273 u107 107) u124 124),Z4090,(R u80 Z388 80)⟩,⟨Z917,Z2783,Z917,Z917⟩,⟨(R u82 Z1323 82),(R u63 Z3240 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1736 98),(R Z3958 u121 121),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z565,(R Z2377 u109 109),(R Z4115 u107 107),Z565⟩,⟨Z1063,(R u63 Z2823 63),Z1063,Z1063⟩,⟨(R u96 (R u91 Z1421 91) 96),Z3895,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u98 Z1839 98),Z3977,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2009 u111 111) u119 119),Z4022,(R u65 Z129 65)⟩,⟨(R (R Z749 u16 16) u143 143),Z2499,(R Z4138 u121 121),(R (R Z749 u16 16) u143 143)⟩,⟨Z1167,(R (R Z3015 u121 121) u124 124),Z1167,Z1167⟩,⟨(R u96 Z1529 96),Z3921,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z320,Z2076,Z4056,Z320⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2726 u181 181),(R Z4160 u124 124),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1223 96),(R Z3199 u190 190),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3942,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2300 u173 173),(R Z4098 u121 121),(R u65 Z446 65)⟩,⟨(R u82 Z997 82),Z2795,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3265 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3962,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z628,(R u63 Z2390 63),(R Z4120 u107 107),Z628⟩,⟨Z1071,(R Z2883 u184 184),Z1071,Z1071⟩,⟨(R Z1469 u157 157),Z3900,(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨Z1894,Z3981,Z1894,Z1894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1937 98),(R Z3996 u107 107),(R u65 Z27 65)⟩,⟨Z656,(R u63 Z2401 63),(R Z4126 u109 109),Z656⟩,⟨(R u82 Z1107 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1494 u95 95),(R Z3908 u109 109),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z2021,Z4027,(R u65 Z233 65)⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 (R u82 Z2586 82) 98),Z4146,(R u96 (R u80 Z806 80) 96)⟩,⟨Z1182,(R u63 Z3125 63),Z1182,Z1182⟩,⟨(R u96 Z1538 96),(R Z3929 u107 107),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z342,(R (R Z2191 u59 59) u171 171),(R Z4062 u121 121),Z342⟩,⟨(R u82 Z903 82),(R (R Z2752 u119 119) u125 125),(R (R Z4165 u121 121) u124 124),(R u82 Z903 82)⟩,⟨Z1235,(R (R Z3226 u125 125) u128 128),Z1235,Z1235⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3950 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z519,Z2339,Z4107,Z519⟩,⟨Z1021,(R u63 Z2808 63),Z1021,Z1021⟩,⟨(R u91 Z1381 91),(R u63 Z3272 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z1796 u107 107) u115 115),Z3969,(R (R Z1796 u107 107) u115 115),(R (R Z1796 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1958,Z4008,(R u65 Z31 65)⟩,⟨(R Z668 u109 109),(R (R Z2458 u16 16) u176 176),(R (R Z4130 u109 109) u121 121),(R Z668 u109 109)⟩,⟨(R u82 Z1120 82),(R (R Z2934 u59 59) u185 185),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3913,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z244,Z2043,(R Z4031 u121 121),Z244⟩,⟨(R u96 (R u80 Z815 80) 96),Z2652,(R Z4153 u115 115),(R u96 (R u80 Z815 80) 96)⟩,⟨Z1212,(R u63 Z3135 63),Z1212,Z1212⟩,⟨(R u96 Z1542 96),(R Z3934 u115 115),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z346,Z2230,(R Z4082 u107 107),Z346⟩,⟨(R u82 Z912 82),Z2768,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1286 u121 121),(R u63 Z3236 63),(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨(R u98 Z1730 98),(R Z3955 u115 115),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u91 Z550 91),Z2371,(R Z4112 u124 124),(R u91 Z550 91)⟩,⟨Z1053,(R u63 Z2817 63),Z1053,Z1053⟩,⟨(R (R u91 Z1388 91) u95 95),Z3606,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u98 Z1829 98),Z3974,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1997,Z4016,(R u65 Z126 65)⟩,⟨(R (R Z746 u16 16) u143 143),(R u80 Z2476 80),(R Z4135 u115 115),(R (R Z746 u16 16) u143 143)⟩,⟨Z1156,Z2978,Z1156,Z1156⟩,⟨Z1520,Z3917,Z1520,Z1520⟩⟩,⟨⟨Z308,Z2054,Z4053,Z308⟩,⟨(R u96 (R u80 Z822 80) 96),Z2706,(R Z4157 u115 115),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u96 Z1216 96),(R u63 Z3139 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u63 Z1569 63),(R Z3938 u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R u80 Z399 80),Z2286,(R Z4092 u115 115),(R u80 Z399 80)⟩,⟨(R u91 Z948 91),Z2788,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u82 Z1325 82),(R u63 Z3245 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1737 98),(R Z3959 u124 124),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z618,(R Z2380 u109 109),(R Z4117 u107 107),Z618⟩,⟨Z1064,(R u63 Z2824 63),Z1064,Z1064⟩,⟨(R u96 (R u91 Z1425 91) 96),Z3896,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z1852,(R Z3978 u121 121),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2010 u111 111) u119 119),(R Z4023 u107 107),(R u65 Z130 65)⟩,⟨(R u80 Z751 80),(R (R Z2538 u115 115) u121 121),(R Z4139 u124 124),(R u80 Z751 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3092 u59 59) u188 188),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),Z3922,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z334,(R (R (R Z2111 u107 107) u109 109) u121 121),Z4058,Z334⟩,⟨(R u82 (R u65 Z862 65) 82),Z2736,Z4161,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1225 96),(R Z3200 u190 190),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z3943,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2302 u173 173),(R Z4100 u124 124),(R u65 Z447 65)⟩,⟨(R u82 Z998 82),Z2800,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u91 Z1369 91),(R u63 Z3266 63),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z1746,Z3963,Z1746,Z1746⟩⟩,⟨⟨Z634,(R u63 Z2392 63),(R (R Z4121 u107 107) u121 121),Z634⟩,⟨Z1072,(R Z2884 u184 184),Z1072,Z1072⟩,⟨(R Z1470 u157 157),Z3902,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R Z1900 u109 109),Z3982,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
