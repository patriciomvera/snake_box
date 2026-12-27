import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2088310 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 14832738507) (lf 2007157)) (node (node (lf 96216999387275) (lf 138551351017536) (lf 96216999387275) (lf 96216999387275)) (lf 1433745) (lf 16443416725) (lf 3359007)) (node (lf 7895918115861830975622) (lf 66524816023593) (lf 53332555817045) (lf 3539297)) (node (lf 10671579279) (lf 175926223011872) (lf 958565) (lf 102264782405656))) (node (node (node (lf 9597689991) (lf 1597614) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 1504246260973486094) (lf 136905641074869)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 1777753) (lf 3326259)) (node (lf 50029725442059) (lf 136901614182553) (lf 123709890977997) (lf 3473779)) (node (lf 53328528777233) (lf 1745091) (lf 15638257865) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 119858981978166) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 63228026200147) (lf 136905574121688)) (node (node (lf 86321931657363) (lf 133055537627226) (lf 86321931657363) (lf 86321931657363)) (lf 7852171285) (lf 136904298930391) (lf 3506497)) (node (lf 102815008776331) (lf 103366643826842) (lf 9298154428528259072156) (lf 3416479)) (node (lf 123705863938193) (lf 1646665) (lf 129758144315562) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 8929206034056095482002) (lf 3162371)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501730326) (lf 1794139) (lf 3490135)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 15101305049) (lf 117657408552976)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1941713) (lf 133051511095326)))) (node (node (node (node (lf 1597575) (lf 1884195) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 15906513101) (lf 68727597867093)) (node (node (lf 96217938911367) (lf 14631329882) (lf 96217938911367) (lf 96217938911367)) (lf 1384593) (lf 1540279456911474758) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 68725718605909) (lf 3342691)) (node (lf 18144022470681) (lf 581699) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 1425509) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 6510223377) (lf 9150688575524852891828)) (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 66526963769431) (lf 3506487)) (node (lf 32437673615371) (lf 9150418326558640242840) (lf 139103053766861) (lf 3342709)) (node (lf 53330676293657) (lf 1745101) (lf 16712016073) (lf 105563585773596))) (node (node (node (lf 1138699) (lf 15436529718) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 63228026183699) (lf 2072701)) (node (node (lf 117110136316053) (lf 15436873824) (lf 117110136316053) (lf 117110136316053)) (lf 16443154611) (lf 136903762043033) (lf 3195205)) (node (lf 8043492070650799079562) (lf 35738222026805) (lf 1794263) (lf 3383707)) (node (lf 123708011454609) (lf 7047094345) (lf 1639370194458083372) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 11745452175) (lf 7852433491) (lf 3350935)) (node (node (lf 87421443301523) (lf 16644882552) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 1558296054712582170) (lf 3391835)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 15101272225) (lf 15369109520)) (node (lf 1482921) (lf 6107521035) (lf 64329148424243) (lf 1425571)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 8707854109071898132620) (lf 139104933028083)) (node (node (lf 10035389081661512728588) (lf 1884227) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 32439284424723) (lf 14564384979) (lf 3309861)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 68725987057741) (lf 3342697)) (node (lf 18144022437905) (lf 1630403) (lf 127558852821190) (lf 15369175064))) (node (node (node (lf 13355901063) (lf 16241770610) (lf 13355901063) (lf 13355901063)) (lf 1342096881098178570) (lf 15101206729) (lf 66528305946681)) (node (node (lf 14161191059) (lf 133055269191766) (lf 14161191059) (lf 14161191059)) (lf 8929061901273753084066) (lf 66526963769429) (lf 3440955)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 123709890928797) (lf 3424633)) (node (lf 123705863954589) (lf 1630279) (lf 9150634525732254580904) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 4094009357) (lf 133605092925651) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 136904298930377) (lf 3342661)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 1843297) (lf 9663963152)) (node (lf 352291) (lf 14027399367) (lf 139104127639757) (lf 13087522846))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 12953444525) (lf 14564368595) (lf 3383707)) (node (node (lf 100615582834823) (lf 16913350780) (lf 100615582834823) (lf 100615582834823)) (lf 101167352037526) (lf 14832853147) (lf 3178845)) (node (lf 1288047087694594062) (lf 139100905971869) (lf 1594329250314862626) (lf 136349106503696)) (node (lf 1876149) (lf 981896882577490058) (lf 1666395090623021106) (lf 12483584058)))) (node (node (node (node (lf 2617319431) (lf 12215238710) (lf 2617319431) (lf 2617319431)) (lf 7046766601) (lf 663567) (lf 139104664576181)) (node (node (lf 14027071633) (lf 16241279043) (lf 14027071633) (lf 14027071633)) (lf 92487031301390908245950482) (lf 14430134471) (lf 3309867)) (node (lf 1269787) (lf 136901614280857) (lf 68725718491165) (lf 3482023)) (node (lf 53328528793617) (lf 630857) (lf 127008761233574) (lf 136349643374616))) (node (node (node (lf 9740205152083657170950) (lf 105565330604086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 1008921229187940496) (lf 1693419987324829752)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 123709622509781) (lf 3375425)) (node (lf 102814874558611) (lf 103916399648939) (lf 139103053717661) (lf 3187075)) (node (lf 123708011454623) (lf 127007083520135) (lf 129207851638955) (lf 15436316700))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 133605092909203) (lf 139104597410012)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 9150593986187843240136) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 1585320401323098192) (lf 102264245534736)) (node (lf 1400995) (lf 14564335817) (lf 15906480301) (lf 10604027934))) (node (node (node (lf 1140973575) (lf 15436611648) (lf 1140973575) (lf 1140973575)) (lf 11745435793) (lf 16443449557) (lf 3424537)) (node (lf 118209782145171) (lf 35737953558553) (lf 14698569883) (lf 3408225)) (node (lf 10805829783) (lf 9298023808193998979228) (lf 8929278099347788546210) (lf 10200834072)) (node (lf 100617059377319) (lf 5436448781) (lf 134156727894226) (lf 1335363))))) (node (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 15906480331) (lf 68727597867123)) (node (node (lf 96216999387271) (lf 14362001475) (lf 96216999387271) (lf 96216999387271)) (lf 1581229) (lf 9003002018649834406036) (lf 3408159)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 53332555817037) (lf 3162467)) (node (lf 10671546511) (lf 175926222979104) (lf 1876195) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 14362722390) (lf 10134560903) (lf 10134560903)) (lf 1515689) (lf 1712209) (lf 139104664330421)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 53332287348821) (lf 3359031)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 139103322218715) (lf 3506547)) (node (lf 53330676293661) (lf 1679561) (lf 15638257833) (lf 11678220316))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 99516071190675) (lf 136354072559706) (lf 99516071190675) (lf 99516071190675)) (lf 12416622771) (lf 123709622509721) (lf 3522881)) (node (lf 120409073901723) (lf 103366643761306) (lf 1843419) (lf 3441021)) (node (lf 123708011454621) (lf 5436416071) (lf 1062978719843958954) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 15436562490) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 1744981) (lf 3187075)) (node (node (lf 47830836371463) (lf 16913309820) (lf 47830836371463) (lf 47830836371463)) (lf 1396146124410372118) (lf 51133398278171) (lf 3539287)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 15101305041) (lf 119856431841296)) (node (lf 1417379) (lf 15638012041) (lf 1908945) (lf 136350046027806)))) (node (node (node (node (lf 1204363) (lf 1884323) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 14027432077) (lf 112434528969722038816768052)) (node (node (lf 711647915559436422) (lf 15033172035) (lf 711647915559436422) (lf 711647915559436422)) (lf 1581201) (lf 1540279456911474710) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 106115288719529) (lf 68725718605901) (lf 3211625)) (node (lf 18144022470673) (lf 614467) (lf 128108608643271) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 1876142) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15101206733) (lf 9298262528114529304756)) (node (node (lf 10134659219) (lf 15369683030) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 53332287348761) (lf 3522871)) (node (lf 50029859659787) (lf 9150449853405433495704) (lf 121510733389981) (lf 3252619)) (node (lf 53330676293649) (lf 1876173) (lf 16712016041) (lf 10469531676))) (node (node (node (lf 1006739467) (lf 15704965174) (lf 1006739467) (lf 1006739467)) (lf 8633913991695749628042) (lf 102157552558725185994768402) (lf 1711436585663037532)) (node (node (lf 117110136348821) (lf 15705309280) (lf 117110136348821) (lf 117110136348821)) (lf 12685090997) (lf 136904298930389) (lf 3227973)) (node (lf 8043618172539944263826) (lf 35738222026797) (lf 1794207) (lf 83572547584016)) (node (lf 8265006124671624741008) (lf 5436416009) (lf 16980484331) (lf 102265185058846))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 6241853525) (lf 3449251)) (node (node (lf 100615582834835) (lf 16913318012) (lf 100615582834835) (lf 100615582834835)) (lf 101167352135846) (lf 1558295504352788506) (lf 3440987)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 15101206689) (lf 15436218384)) (node (lf 1876137) (lf 129207314784459) (lf 1666395641519816786) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 2751782921) (lf 663627) (lf 136905641320661)) (node (node (lf 10035389081661512728584) (lf 1884355) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 63225878470707) (lf 119311441748167) (lf 3326245)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 53332555702301) (lf 3244397)) (node (lf 35736342749209) (lf 1663171) (lf 127558852821158) (lf 15436283928))) (node (node (node (lf 13356032135) (lf 16644423800) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 123709085524113) (lf 1693419988130267224)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3506491)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 139103322218701) (lf 3449251)) (node (lf 88521357598865) (lf 5839069255) (lf 130307900334283) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 105565599039546) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 133605361361107) (lf 139104664527069)) (node (node (lf 17044108140551) (lf 1884261) (lf 17044108140551) (lf 17044108140551)) (lf 16443220149) (lf 123709622395033) (lf 3359055)) (node (lf 1286173) (lf 35738221912093) (lf 53332555800609) (lf 10939924496)) (node (lf 417827) (lf 14564270279) (lf 139104127639725) (lf 117658348077086))) (node (node (node (lf 918828891648401546) (lf 119859653066816) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745468561) (lf 14832804051) (lf 3178761)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 100617260679318) (lf 121510733439179) (lf 3244381)) (node (lf 1288047087694561294) (lf 139100905906333) (lf 133606435250403) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 1679437) (lf 134706483716307) (lf 12885426211)))) (node (node (node (node (lf 1543626759) (lf 12483674170) (lf 1543626759) (lf 1543626759)) (lf 1384615) (lf 614471) (lf 134706483601589)) (node (node (lf 7674566190327676371080) (lf 16241942642) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619602099) (lf 14430134423) (lf 3326251)) (node (lf 17044376608779) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3359091)) (node (lf 53330676293663) (lf 11953940565911115726914) (lf 1908841) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 1728595) (lf 136905641238745)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 136903762043093) (lf 3408193)) (node (lf 102814874558603) (lf 103916399648923) (lf 139103053652125) (lf 3219847)) (node (lf 88521223381137) (lf 127008023044231) (lf 129758144512202) (lf 15704752156))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 1548461) (lf 133605361344659) (lf 139104597409980)) (node (node (lf 30238650327059) (lf 16242221170) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796951) (lf 8265118743802991411352) (lf 3359063)) (node (lf 121506840682651) (lf 106115557187741) (lf 1585320401323098144) (lf 105562780467216)) (node (lf 1466531) (lf 15638077641) (lf 9298226494919463764140) (lf 15369224222))) (node (node (node (lf 2080514063) (lf 15705047104) (lf 2080514063) (lf 2080514063)) (lf 1433769) (lf 14564368533) (lf 3522841)) (node (lf 100615985488007) (lf 66524816023607) (lf 14698504347) (lf 3440993)) (node (lf 10805829775) (lf 35738222010401) (lf 827491) (lf 10939990040)) (node (lf 127005338443943) (lf 7315628109) (lf 134156727894194) (lf 1597603))))) (node (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 13758980237) (lf 66528306159701)) (node (node (lf 96217938927759) (lf 14362894422) (lf 96217938927759) (lf 96217938927759)) (lf 1417361) (lf 1761367) (lf 3440927)) (node (lf 1253401) (lf 106115288719541) (lf 68725987057755) (lf 3260771)) (node (lf 720663361889681550) (lf 106115490054304) (lf 1908965) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 14631157850) (lf 11208302727) (lf 11208302727)) (lf 1384585) (lf 6510223437) (lf 9298276040563618513108)) (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 133602810945683) (lf 66526426882133) (lf 3408183)) (node (lf 32437673615379) (lf 9150449853405433594024) (lf 139103053766869) (lf 3539315)) (node (lf 35736342700049) (lf 1745097) (lf 136904835915977) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 12214640694) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 50033618214931) (lf 136905573990584)) (node (node (lf 99516339658901) (lf 138553095848026) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 136903762043081) (lf 3547567)) (node (lf 120409073868947) (lf 102816283967642) (lf 1843415) (lf 3506557)) (node (lf 123705863905425) (lf 4899528713) (lf 129207784521898) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 15704997946) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 5973385299) (lf 3293443)) (node (node (lf 47832447049751) (lf 1917158) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 1558296054712647754) (lf 3293529)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 15101304993) (lf 123154966773776)) (node (lf 1482915) (lf 1663051) (lf 15839592656) (lf 138549069316126)))) (node (node (node (node (lf 1335435) (lf 1917091) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 15906611405) (lf 112434676543674628493180980)) (node (node (lf 783713206245908618) (lf 15033983072) (lf 783713206245908618) (lf 783713206245908618)) (lf 864786797510852752) (lf 1540279456911376406) (lf 3178789)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 68725718605853) (lf 3228009)) (node (lf 35736342749213) (lf 680003) (lf 128108608643239) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 1884334) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 123709085556881) (lf 9298276040562678857908)) (node (node (lf 10403094675) (lf 15436791894) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 66526426882121) (lf 3359035)) (node (lf 50031738740763) (lf 9150449853405299277976) (lf 139103053766813) (lf 3375481)) (node (lf 88521357631641) (lf 1876181) (lf 15638012073) (lf 13087506460))) (node (node (node (lf 1812045835) (lf 133053121708086) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 102158438002440724053245970) (lf 1711436585663037500)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622741) (lf 123709622493337) (lf 3260741)) (node (lf 8043618172539944263818) (lf 35738222026781) (lf 1761439) (lf 85771570872336)) (node (lf 1335331) (lf 7047159881) (lf 15906726093) (lf 105563719991326))) (node (node (node (lf 42333143965709) (lf 12885450816) (lf 42333143965709) (lf 42333143965709)) (lf 96218744414351) (lf 7852466261) (lf 3514795)) (node (node (lf 87421443301511) (lf 16242262130) (lf 87421443301511) (lf 87421443301511)) (lf 101167352135830) (lf 14832853203) (lf 3490139)) (node (lf 1302559) (lf 139101174472877) (lf 1013430876934635680) (lf 15704653840)) (node (lf 1482925) (lf 129206375243915) (lf 1666395641519816754) (lf 12215148598)))) (node (node (node (node (lf 873787397950750854) (lf 16644333688) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825541129) (lf 663623) (lf 136905641320629)) (node (node (lf 88520417992841) (lf 1916995) (lf 88520417992841) (lf 88520417992841)) (lf 63225610002451) (lf 119311441748119) (lf 3162407)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 68725987057693) (lf 3342701)) (node (lf 53328528793625) (lf 1728707) (lf 1044962122311188646) (lf 15704719384))) (node (node (node (lf 13745036271623) (lf 16912859260) (lf 13745036271623) (lf 13745036271623)) (lf 129204361732267) (lf 14027399313) (lf 1693419988130267192)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3522875)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 123709890863261) (lf 3506553)) (node (lf 106113677910169) (lf 5839052807) (lf 130307900334251) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 1417387) (lf 133604958691475) (lf 139104664527037)) (node (node (lf 30238650343447) (lf 1884389) (lf 30238650343447) (lf 30238650343447)) (lf 16443154581) (lf 136904298930329) (lf 3457359)) (node (lf 33537051025421) (lf 68723839311901) (lf 53332555735073) (lf 11678122000)) (node (lf 811043) (lf 15638012103) (lf 16980484301) (lf 119857371365406))) (node (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (lf 1433773) (lf 16443416787) (lf 3457297)) (node (node (lf 118209782161559) (lf 138554706460786) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 121510733439131) (lf 3318163)) (node (lf 1288046537603203086) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 1368103) (lf 5436448843) (lf 134706483716275) (lf 12886237248)))) (node (node (node (node (lf 2617368583) (lf 12886327360) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 614415) (lf 139104933028053)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 14430036119) (lf 3277107)) (node (lf 32437673631771) (lf 136902151184553) (lf 105181121531399715324264476) (lf 3391859)) (node (lf 35736342732825) (lf 1646787) (lf 1621353596925313064) (lf 86871887822876))) (node (node (node (lf 92919001325703) (lf 13087719478) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 50033618231379) (lf 136905641238713)) (node (node (lf 14161436819) (lf 15436824666) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 119311441764505) (lf 3440961)) (node (lf 120409073885339) (lf 102816351084699) (lf 9298167940976811344076) (lf 3375485)) (node (lf 106113677893785) (lf 963880284776317062) (lf 129758144512170) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 1417357) (lf 8929206034056162730178) (lf 139104597278908)) (node (node (lf 47830836371475) (lf 16643981413) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 9150562459341049888920) (lf 3408215)) (node (lf 103914386186389) (lf 139101174472891) (lf 1585320401323032608) (lf 9664225296)) (node (lf 1859747) (lf 14027399305) (lf 15906709713) (lf 15436333086))) (node (node (node (lf 2080497675) (lf 133053792796736) (lf 2080497675) (lf 2080497675)) (lf 12953444497) (lf 16443482325) (lf 3490077)) (node (lf 118209782210711) (lf 66524279136281) (lf 990912328639266970) (lf 3490145)) (node (lf 87421577519247) (lf 175926223011896) (lf 860261) (lf 11678187544)) (node (lf 100616656707719) (lf 6241755149) (lf 134156727763122) (lf 14362001443))))) (node (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 14832771277) (lf 68727329415253)) (node (node (lf 96217938911371) (lf 14630469699) (lf 96217938911371) (lf 96217938911371)) (lf 1581225) (lf 48934106488855) (lf 3473695)) (node (lf 31338296188951) (lf 101717107974297) (lf 53332555816989) (lf 3309923)) (node (lf 1318945) (lf 1597507) (lf 1941733) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 15033811040) (lf 13355786375) (lf 13355786375)) (lf 1908905) (lf 6510223433) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 123159664394326) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 53332287348809) (lf 3424567)) (node (lf 50029859659795) (lf 9150449853405433594008) (lf 121510733455517) (lf 3309941)) (node (lf 53328528744465) (lf 1876169) (lf 136904835915945) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 63227757748243) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 15369764960) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 119311441666201) (lf 3178821)) (node (lf 120409073868939) (lf 1548349) (lf 1843359) (lf 3539325)) (node (lf 123708011454617) (lf 5973352521) (lf 1941613) (lf 11678236702))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 11745452199) (lf 6241820755) (lf 3326211)) (node (node (lf 47832446984199) (lf 16242229362) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957911) (lf 1558296054712647706) (lf 3359067)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 15101272273) (lf 9664503824)) (node (lf 1417385) (lf 6107537483) (lf 1990771) (lf 1425443)))) (node (node (node (node (lf 1597579) (lf 16241279011) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 783713206245908614) (lf 1876163) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466419) (lf 1540278906820018198) (lf 3195173)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 68725987057749) (lf 3309929)) (node (lf 53328528793629) (lf 811075) (lf 127008828350631) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 1917102) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 14027432081) (lf 2039929)) (node (node (lf 12013707411) (lf 15705227350) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3391803)) (node (lf 50031738707987) (lf 1531963) (lf 139103322218709) (lf 3408249)) (node (lf 106113677910173) (lf 1026937276964864194) (lf 136904835670185) (lf 117658213859356))) (node (node (node (lf 2885787659) (lf 136351656640566) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 102158438020455122562727954) (lf 1711436585662906428)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443187381) (lf 136903762026649) (lf 3293509)) (node (lf 8043618171440365453450) (lf 68723839311931) (lf 123159933796510) (lf 86871082516496)) (node (lf 319523) (lf 5973286921) (lf 15906726061) (lf 10603749406))) (node (node (node (lf 95118293082253) (lf 13087801408) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 7852433429) (lf 3547567)) (node (node (lf 100615985504407) (lf 16644915320) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 14832853195) (lf 3539291)) (node (lf 1288047087694594070) (lf 139101174472861) (lf 1859683) (lf 133050571571216)) (node (lf 1876141) (lf 129207314768011) (lf 1666395641519685682) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 5436399631) (lf 139104664576213)) (node (node (lf 114908697059465) (lf 1917123) (lf 114908697059465) (lf 114908697059465)) (lf 92484965266054652776169490) (lf 14564384967) (lf 3309863)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 68725718556701) (lf 3285391)) (node (lf 35736342749201) (lf 1859779) (lf 127558852591782) (lf 133051108442136))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431499) (lf 15101206673) (lf 1693419988130136120)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (lf 8929061901273685835922) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 139103322218653) (lf 3539321)) (node (lf 123705863954585) (lf 127008023060679) (lf 130307900137643) (lf 15369207836))) (node (node (node (lf 9597722763) (lf 13087752250) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 133605361377491) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 1917157) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 53332287299617) (lf 100065222246416)) (node (lf 1368227) (lf 13490512009) (lf 16980484269) (lf 123155906297886))) (node (node (node (lf 1140973579) (lf 15369502784) (lf 1140973579) (lf 1140973579)) (lf 12953444521) (lf 14832836821) (lf 3522833)) (node (node (lf 100615985488019) (lf 138555109113976) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558569) (lf 14698569931) (lf 3375457)) (node (lf 10805829787) (lf 9298023808194401697964) (lf 8929260084949279064226) (lf 86871619387416)) (node (lf 1324080283297005574) (lf 6241787981) (lf 134706483585203) (lf 1597475)))) (node (node (node (node (lf 2617434119) (lf 1425475) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 581647) (lf 139104933028021)) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 972895731106496662) (lf 3309875)) (node (lf 50029859676187) (lf 136902151184537) (lf 123709890978005) (lf 3424627)) (node (lf 35736342732817) (lf 1679555) (lf 16712016103) (lf 10469269532))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 63227757764691) (lf 136905641107641)) (node (node (lf 7748434236364146507923) (lf 15705260122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 123709622509769) (lf 3473729)) (node (lf 102815008776339) (lf 103366643826858) (lf 8265136760400524181660) (lf 3391869)) (node (lf 123705863938201) (lf 1035937878814244998) (lf 1062978719843958954) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 1941677) (lf 8043744303020015894674) (lf 139104060407996)) (node (node (lf 47832446984211) (lf 16644874360) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 9150593986187708924056) (lf 3424599)) (node (lf 121508719763613) (lf 103916399665309) (lf 1585320401054597152) (lf 13087408144)) (node (lf 368681) (lf 15638143177) (lf 1941737) (lf 15704768542))) (node (node (node (lf 2080497671) (lf 136352327729216) (lf 2080497671) (lf 2080497671)) (lf 1581231) (lf 14832803989) (lf 3522845)) (node (lf 118209782145159) (lf 66524816023605) (lf 1810525) (lf 3514795)) (node (lf 10671579287) (lf 1441187618913452064) (lf 893029) (lf 100065759117336)) (node (lf 127005875314855) (lf 14027432139) (lf 133605831098546) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0247cc3d9075d 0x23ee35c86818e92 0x23ec1c048fd82de 0x2406096816e91ff) (w 0x230c3f188690336 0x1b0e33786c29207 0x19b436049058706 0xd02483c6890706)) (q (w 0x1ccc39849098232 0x18d4486c6bd1217 0xf6426f490f8706 0x244e2b985909223) (w 0x1bea48ac4c7075d 0x1cc639889178e66 0x246e31b89198abe 0x1bda48ec19b0abd))) (q (q (w 0x24860b9891f8d02 0x1ab2491c7490e59 0x6ac2af46ad8e92 0x249e4868382924b) (w 0x248c35149298c6e 0x24ae17a82ec9247 0x1cd2496c3ff11f1 0x19bc345492f8cda)) (q (w 0x24c611f826e8d17 0x24ce078820305e1 0x24d61bf834d0f61 0x24de3e3823f0f95) (w 0x16ea49cc0d105d9 0x5c249dc393072e 0x65c3b2493d825a 0x6b43d7493f8336)))) (q (q (q (w 0x12d445287890a0e 0x61c2af855d0952 0x76c15680149283 0x251617d82dc9287) (w 0x18b24a3c34f06f9 0xd1c4844949859e 0x252e16182ae9213 0xcc44a6c6ad0d71)) (q (w 0x66c1a7837f129f 0x254e2e585e492a3 0x167c4aac2050b25 0x167c264864692af) (w 0x256e30885fc92b3 0x5ca4aec5cb0b75 0x19024afc38111f6 0xd9c1a049618b52))) (q (q (w 0x25960df87d692c7 0x259e44287ff0029 0x1bf24b4c6710e79 0x25ae36086fd8dfe) (w 0x1c6436a496d8aba 0x19ae33586a68dab 0x1aea353c91f0ab9 0x1b9a4b7c73f0e82)) (q (w 0x25ce37b89718e92 0x1aba4bac66d0d65 0x25de34186af8e82 0x524bac9750dd9) (w 0x1cf2401c8891006 0x25b41c0497992e2 0x205c451801492f7 0x21bc3fa801492fb))))) (q (q (q (q (w 0x201c44680148feb 0x215c3f88014900f 0xe6c33486d08fe3 0x14bc1d7497f8d26) (w 0x97c32f49818a66 0x24521b6c36d1307 0x2c0a54915897a 0x1d24351414b829a)) (q (w 0x1a8e49182e0829b 0x18da497c92f0c6d 0x53435c4985921a 0x26261478332930f) (w 0x19624c5c66d0d51 0x1b7a4c6c5870b12 0x2646342898f8e66 0x1d2436d4993891a))) (q (q (w 0x1a124cac72d0db7 0x1fb400a49978cd6 0x24bc37047ed907a 0x20fc17d88b2925f) (w 0x814179499990e2 0x14a629483ae9337 0x210c41f84a9109d 0x267e36d86f6933b)) (q (w 0x1a224d0c7410e7d 0x8840f9466d8cda 0x21d417d88ce8d13 0x9dc0f949a39086) (w 0x22ac3ff882306ae 0x7ca4d2c25b10b2 0xe6a3ffc8ab0ffe 0x162432d49a78d8e)))) (q (q (q (w 0x205c0f949a98b0e 0x19a4349481791c6 0x17c137466983c2 0x2e417280150d27) (w 0x26ae1198343067e 0x1a224d6c6110c89 0x191432385890c2a 0x16242fd468983ae)) (q (w 0xd04032833e935f 0x26ce4b583809363 0x26d6413823d100d 0x50c0a0813f1005) (w 0x26de11f85c08287 0x16f24dcc6110bf5 0x1d2436949bb8ae6 0x26f63a086e88da7))) (q (q (w 0x167c47549bf8dba 0x270e22184e69383 0x22b24e2c6110c81 0x167c41649c78b3e) (w 0x272e4c981729393 0x165a4e6c7c71046 0x81413749cf840a 0xd3c1a687c093a3)) (q (w 0x1ef41a6886693a7 0x1e8c1aa883493ab 0x1eec1aa88f093af 0xe441cb859893b3) (w 0x2776483817293b7 0xd0a4efc59f0fb9 0x52349c23d0d26 0x33a4f0c7e91042)))))) (q (q (q (q (q (w 0x16242fc49e3858e 0x75c10649e58b06 0x1f7408e87b8841b 0x162432149e790c6) (w 0xa9c17649e98b0a 0x17042bc49eb81d6 0x20ca4f6c00f00ce 0x22da4f7c8230952)) (q (w 0x27c63d988d10a1a 0x27ce12b82630b81 0xc9e19581e9064d 0x1ac4195c7330e3d) (w 0x27d63a4871a8e3f 0x7b419249f78d72 0x88c14649f983ce 0x27f64b7837e93f7))) (q (q (w 0x27fe38e87410d49 0x193c4b4c9690e35 0x280e2c385da9403 0x281616182cb0681) (w 0xdfc503c94d0665 0x282e39c86609413 0x18da506c59b0c69 0x12d431b46058c0a)) (q (w 0x284630187e2941f 0x17b238ec7410e39 0x1ae414786710e36 0x11ee23d80ce9427) (w 0x21ea50ac3e1008d 0x1f9250bc8ef05f6 0x19840004a119422 0x180c2f746618cc6)))) (q (q (q (w 0xb8449186388cc7 0x9bc12a82489247 0x75c0ec826e9433 0xbec3cc4a199432) (w 0x253419a4a1b85f2 0x206417d881c943b 0x19be33786b4943f 0x15da35ac2fd141d)) (q (w 0x1cf22bbc1dd0b06 0x19c2e24a0f8d5a 0xe0c43a4a2180ca 0x18403185c49447) (w 0x289e17d8382944b 0x9ba514c5cb0b79 0x1972515c1f5045e 0x1962516c601068e))) (q (q (w 0xbec3e64a2f8b96 0x14a629285289463 0x1962519c4790c51 0x197a51ac65f05a6) (w 0x28e612f8a3784b6 0x179251dc2930665 0x171c2f24a3d8b42 0x290623e865e947f)) (q (w 0x1b1c36bc7390dad 0x29161cd844b1487 0x21fa523c59b0c71 0x14841d74a4985fa) (w 0x292e1a887a88a43 0xeba351c6a30c69 0x89c2d84a4d88ee 0x96c1ba4a4f8bca))))) (q (q (q (q (w 0x294e26883ae94a3 0x17aa52ac1e70659 0xeba338c6710e36 0xb3c315471b88e6) (w 0x148252bc6410c8e 0x12bc31b45218a3e 0x280650085ee94b3 0x9ba52dc2270c8d)) (q (w 0x8741064a5d8482 0x52530c2ed14bf 0x1b1a3bdc7870ef6 0x1b1e1cd80011416) (w 0xca61c282230651 0x295a505c431075d 0xd12531c6410b12 0x25fc0f04a658552))) (q (q (w 0x299e1a3865e92ff 0xcca534c4790cb1 0x48c3d74a6b8cde 0x160c2ba4a6d914a) (w 0x29be1e983bc8aeb 0xbca538c9b30ab5 0x8740f94a738552 0xbb417982cb0472)) (q (w 0x29d61548341068a 0x190253bc47d0bf1 0x191253cc5af098a 0x5ba53dc6410456) (w 0xaa42ff4a7d81ae 0x2a0614e82ec94ff 0x1b1a541c7410d05 0x165a542c3e707d2)))) (q (q (q (w 0xcd2543c3db07a2 0x265c0b94a8992ee 0xd541bf4a8b85be 0x26164c2837e951b) (w 0x20fa2edc40d0bb5 0x152c2a688410886 0x12344cf855e951f 0x2a4e0de83849523)) (q (w 0x2404541ca830dd1 0x1b1a54ac12d09d2 0xeba21ec445087a 0xe0a222c4d3099a) (w 0x132c5294a978606 0x282e2158a0a94a7 0x176e2f2825f0bb5 0x2a6616482d3067d))) (q (q (w 0x5c454dc91f0abd 0x2a7e03d8429153b 0x264a550c11d02dd 0x2a8e53e80d70956) (w 0x9ba552c50509d1 0x25cc2ad4aa78436 0x1bfc3914aa989ce 0x17ea555c6ed0bd6)) (q (w 0x86c1054aad8552 0x191c2e9862c955f 0x2abc0ff82e503e6 0x164c2fc85ff0592) (w 0x29bc1d283d508be 0x2abe2b985bd077a 0x186c558c5cf03e5 0x17ec14f8ab09567))))))) (q (q (q (q (q (q (w 0x168411083af1566 0x16442cc82210416 0x15cc410882b0fd2 0x287c0c3837e9563) (w 0xd6c0b18347103a 0x206c3d18a750686 0x1b9c552812d023e 0x1cf43a087490d76)) (q (w 0x20d4282864b0e7e 0x185c240847d1066 0x209c1d786010c26 0xedc24e87c70bf2) (w 0x2abc2a684990a8a 0x19c2e388251562 0xf941f783ed00ba 0x20ac3f485c50b7a))) (q (q (w 0xd6e00585731042 0x17fc121861b055d 0x1fa42b9835b0bf2 0x6cc0c2473f8016) (w 0x262e4c586e094eb 0xd0a557c3411035 0x265c16f4ab1868e 0x1b7c48b855a932f)) (q (w 0x122c4c881728dbf 0x2a6e54d816e922f 0x3944c9c99302dd 0x1cfe39f882c956b) (w 0x164a55bc24314c9 0x2aee0ff8ab98b46 0x17e411d861b03e6 0x20ac3f4857306b6)))) (q (q (q (w 0x2af6213855e86b7 0xd6e39f835b1059 0x17144a182590489 0x15cc416473f8bfe) (w 0x20841ad873f157f 0x884559473f8fd2 0x15241de85910b32 0x16cc2fc83f1105a)) (q (w 0x20ac3f4835b0e7e 0x1e8a1adc3a91042 0x141c41a873f86ce 0xc3c1784ac18a0a) (w 0x1b46368839a9587 0x2ae2562c1110ef9 0x164a100c1f30402 0x79c5594ac78066))) (q (q (w 0x15cc2fc861b0402 0x20ac3f4835b105a 0x2ace07a877c86b7 0x190a564c96f0ca1) (w 0x1bfc3704acb8b56 0x2b3612189428dc3 0x2b3e38086c31519 0x1912355c6c50d55)) (q (w 0xd441994ad18626 0x157448f817095a7 0x2b562e683ae923f 0xd6e415882106b6) (w 0x5ba56bc1650f45 0x1bd43934ad981ca 0x2b6e1cd860d0d9e 0x1d5256ec22305e1))))) (q (q (q (q (w 0x66456fc81d0516 0x263c2454ae18336 0x2b9605b82ec95c7 0xbca573c3e50b89) (w 0x191a574c5990062 0x2bae2d38593043a 0x164a576c2450b89 0x17ea577c5a703fe)) (q (w 0xe6a578c615053e 0xcc1de46cb8d96 0x166c579c5910b26 0x2bde2cf864095eb) (w 0x1662576c3f115d9 0x2bb400183bd0416 0x168c0f9829f0546 0x11d42fd857315e6))) (q (q (w 0x17341d7845308a2 0x208441587e90b9e 0xd6e416857306b6 0x2b5e1a3811915ad) (w 0x1d52576c6110cb1 0xa7c2fe4af98356 0x4b42744afb8c2a 0x1b3e367839a95fb)) (q (w 0x17e42ff82c90c59 0x1564398863295ff 0x197c32d84ff0c02 0x47c39f881a9603) (w 0x290c1cd473f825a 0x1bb637f86ec9487 0x1962581c0e505bd 0x2b3c2ad4b058a4a)))) (q (q (q (w 0x16ec03483f0959f 0xc0c5594b078b7a 0xdfa559c81d143e 0x20d2584c639121a) (w 0x13fc2828b0b8cb2 0x287c0d18b08961b 0x260432c4b09903a 0xce412b8244961f)) (q (w 0x2c4e2cf8af29623 0x2bcc4f7859b0c65 0x7ca58ac8331042 0x2bcc2d18b1784aa) (w 0x208441583f10a92 0xea43f480690592 0x16ec4dd85ff0bf2 0x2c66416835b0ae6))) (q (q (w 0x20ac3f485a7162d 0xaac1054b178592 0xcc24b801515d6 0x2c5c2c8859315e6) (w 0x2c442fc865f15fe 0x1fa44dd85ff00d2 0x208458c83af0802 0xd6c2b985bb1056)) (q (w 0x167c2f247e9905a 0x20740e487549623 0x193c0b889d700f6 0x1d243a0873d0d06) (w 0x47c27386e70dd2 0x7260c388350f46 0xbaa373c07b02e1 0x15da374c2ed005e)))))) (q (q (q (q (q (w 0x2bc4f14577872e 0x15d60ee85748e83 0x82a15ac1db0569 0x1624312420b83ae) (w 0x117e1ca845e8c4b 0x18aa314c5890c51 0x7742bc462b8b12 0xef61c883bc8af3)) (q (w 0x912159c1db0565 0x764124424583b2 0x91e0ec82468493 0x11721f8c39307e1) (w 0xe54230445d872a 0x83e0eb820e88c3 0xefa15bc1db056d 0x162431343bf8722))) (q (q (w 0xac60ed82b08c4f 0x2522157c1db055d 0x162431647498b12 0x92e0ec824a8c5b) (w 0x16c2496c3931259 0x76c4a545b18b0a 0x252e2c48a329293 0x8c24f1c39114dd)) (q (w 0x15f42ce41d183a2 0x16762c0860c8463 0x182a306c5810c1d 0x74c14c460b8b02) (w 0x74e0e982968533 0x113a14bc57f0b91 0xe34225444f871a 0x11361c6844c8897)))) (q (q (q (w 0x15c20fbc1cf03ed 0x21c52e41d583aa 0x15fe0ee89ec8ae3 0x10f22e4c38b1509) (w 0x78c4d5443d871a 0x80600382008c1f 0x2332c6650001 0x1a340f040018cce)) (q (w 0x1a3634781e08ccf 0xe6a0f0c69103c1 0x1b341cd468f8d92 0x19e639986788737) (w 0x19f233ac7190ce9 0x1b1433b467d8dfe 0x19ee362867a8cef 0x1c0a33fc6c50cfd))) (q (q (w 0x1ce434a46918e72 0x1a3639d868c8d2b 0x1c32347c73b0d1d 0x1cac36546c58e56) (w 0x1b2e38b87048d93 0x1b921cdc7170735 0x1bd433246cd8dea 0x1b3e37a86ce8ccb)) (q (w 0x1a8234dc6b70d35 0x1adc00046a18d6e 0x75e0eb80148003 0x520f2c1e50029) (w 0x73400a41dd83ba 0x7660ec8014839b 0x520edc1db0029 0x1fe400a41e383c6))))) (q (q (q (q (w 0x1b963e280148d6f 0x5237ac80b0029 0x1e8400a46ff9022 0x1c1640a80148e07) (w 0x52386c80d0029 0x1c0f940158ea6 0x3600681f2800f 0x7ca008c01103e5)) (q (w 0xe3c0ea41f38ff6 0xe5c2ba41d58af6 0x15e62c185788aeb 0x7320eec39703b9) (w 0xe1c35b41cd8fee 0x7ce44781f28d6f 0x1bd2372c7d10dc9 0x226c37f46f59126))) (q (q (w 0x1c0e3d687028dff 0x1c32382c89f0e09 0x1d7c00a470d912e 0x15fe032857e802b) (w 0x2a8a38bc199153d 0x161c1004719832a 0x12b425286ce8403 0x76c1dd845e8e57)) (q (w 0x95c0084733817a 0x18f43a482cf0cbe 0x1664110820b05da 0x2dc05e83bd0bf6) (w 0xea4200845f000a 0x15142a18af307e2 0x15cc4dd85bb00d2 0x20841ad87e9105a)))) (q (q (q (w 0x1abc19947399056 0x1d4e0918ad28e77 0x8323d0c2e71291 0x1c0ed420d804a) (w 0xd341bf47c5801a 0x1fe61c2881c8fef 0xbca123c065048d 0x1b0c1c047fb94be)) (q (w 0x203654181709017 0x204631b89950915 0x1f1c40ac07b02e5 0x1cec341489f8eaa) (w 0x26ae2ea8a4e8e77 0x17fa4f6c47314ed 0x1f1a519c5fb08ea 0x97c5014a5d82e2))) (q (q (w 0x4dc1a04a038bca 0x29be02d816294bf 0x5cc07180dd0001 0x10f6071843c94ef) (w 0x2a16328897909d1 0x2a7e1a8850d0246 0x1b1a551c61315ed 0x772569c3b50766)) (q (w 0xe0258bc0fb01ee 0x15bc57a4b199592 0x2c6e05b845e95eb 0x1794323825f13f5) (w 0x2f422f49fb8b3e 0x2c7e10482f0963b 0x18e2590c0010e11 0x17942cd8383121a)))))))) (q (q (q (q (q (q (q (w 0x4400389e0921b 0xc541418b23801a 0xc6e41583850636 0x165a592c43b0bf9) (w 0x140a74b2783ea 0x1e8c08f8a7c9653 0x61c0e381c30efa 0xaac07b82ec9657)) (q (w 0x190c2c682ea965b 0x176e2cf85da965f 0x2c62495c28f1255 0x2c662cf85e50b8e) (w 0x2b8e34284af15c5 0x2a8a598c6010bf1 0x1ce44174aa38996 0x2cce2e38b068e73))) (q (q (w 0x13a459ac4490b91 0x171c3254b3789ce 0x2cee4bc84e69673 0x35c27389bf0915) (w 0x2cca59ec443095e 0x1cf42f5864b0ade 0x139c37589710656 0x204606c88109667)) (q (w 0x110c08f8b33105d 0x15142a388230f8e 0x20d427f88330c06 0x209429887a30a5e) (w 0x208441583af0a3e 0x2c8a28fc7391062 0x2cce4158317063a 0x29f459fca8309cd)))) (q (q (q (w 0x71c3e3877d023e 0x20b25a0c1870372 0x11f423b8b4395ee 0x147c410882b075e) (w 0x48c59d864e8a3f 0x12040b24b3b86a2 0x1cfc08f865d0f46 0xd9c32e4b458232)) (q (w 0x2acc1818ac4968f 0x2b8a559c81d05ea 0x110c5958ac581ae 0x71c3be81b90f8e) (w 0x2b8e06c848a8373 0x204249cc28f1271 0xecc2e4481185fa 0xed428586c69657))) (q (q (w 0x123c327812b024e 0x1a2c370874302ea 0x110c39287230656 0x2c1c2ee8af2824f) (w 0x3742e484209693 0x49c36a80e3090e 0x2d242b785eb0e42 0x20a4301882d105e)) (q (w 0xebc23187e7103e 0x108c27088211056 0x1ec39c88310886 0x208c25684370eaa) (w 0x15bc30085ea824f 0x1c742e58b490cb2 0x5c4341882d105e 0xdbc3d1818b090f))))) (q (q (q (q (w 0x208441583af168a 0x1ec411844309c2 0x142c367870e8dab 0x193c1d982170462) (w 0x1d0c24486370c66 0x1c7419586e10e5e 0x2d242b785eb0e46 0x180c093882d105e)) (q (w 0x20a41a386d5106a 0x151c3e384e1103e 0x208c22184370eaa 0x20c428f856d0a8a) (w 0x20ac1d784630e72 0x64448b46d59042 0xc6a390c4af01ae 0x1ec390877d0daa))) (q (q (w 0x15b421b87550886 0x151441185470f8e 0xc6e39c88310a3e 0x1cc24181ed0c4d) (w 0x5ac09c813b08c2 0xd3c063881b02ca 0x1924093834713ae 0xebc390877d09c2)) (q (w 0x110c03d88211056 0x1f1c2b684370eaa 0x147c2a288230a8e 0xc6c40e87391062) (w 0x2d1424341279066 0x1384410882b075e 0x1c42243c8230886 0xecc18082310002)))) (q (q (q (w 0x18cc07180dd0256 0x5cc0b884890c6e 0x1c7434586e10e5e 0x15bc2f587250e46) (w 0x49c416882f1692 0x65c24388350c06 0x110c03d831b103a 0x10dc41187c70eaa)) (q (w 0x207c2b685450a8e 0x20cc28f88210fce 0x49e39c883109c2 0x18ca18dc71d0bd5) (w 0x20d2243c5eb15ea 0x20bc2438603145e 0x1b6c38e872d105a 0x1f1c06b848b0dba))) (q (q (w 0x110c25088210a8e 0x121e39c88311046 0x1df236ac5cb105d 0x12e42668479090e) (w 0x208441583af024e 0x2c1a093c8330a3e 0x3742e444878b96 0x13ac20d848f01c6)) (q (w 0x1a0c34289bd131e 0x1e8c03d811f02e2 0x6dc0df87550f8e 0x12bc256877d038a) (w 0x12b60c387e71052 0x12e6275841b0911 0x1a0c34289bd131e 0x1e8c03d811f02e2)))))) (q (q (q (q (q (w 0x6dc0df87550f8e 0x13362568187038a 0x1f1c57ac0d70915 0x18dc39685470db6) (w 0x18da5a2c3030c06 0x1b0c396837f145a 0x1f1a5a5c6e30db6 0x2d2c24580d70a8e)) (q (w 0x1df41818b45106a 0x6e440e84ad099a 0x208a0dcc1870886 0x147c23181b90a8a) (w 0x20ac1d787391062 0x1c2c11841b99042 0x752266c68d095b 0x6e4093468d9642))) (q (q (w 0x16ec41741279066 0x2c8603d87208373 0x20920dcc56f0371 0x29f2093c1270a86) (w 0x1ae454b4b458322 0x2cea5a6c681152f 0xd3c4c24b3b8a1a 0x2d462f18646969f)) (q (w 0x147c2b682831666 0x20ac1d781270996 0x2b5c3734b539042 0x1b0c3458a8d06fe) (w 0x15bc17a85eb0e4a 0x2d2430084810c8e 0x65c4168af70b3e 0x2d4c40e84370eaa)))) (q (q (q (w 0x209422187c70ada 0x20c42a288230a86 0x132c28f85470e72 0x208441583af024e) (w 0x20d430e8a2e95af 0xebc093851f15ae 0x2b5e41788211056 0x19742e982cb1645)) (q (w 0x187453d86450cb2 0x14345a04b499056 0x20b25a0c1c30f46 0x1e8c4eb850d1632) (w 0x27ec4164b53906a 0x2d0440e8b530382 0x15142b588230886 0x132c28f8b49106a))) (q (q (w 0x208441583af024e 0x20c44128ad7030e 0x49e2a1882f0e72 0x147e17a86010c89) (w 0x1bac19581b90bd5 0x20d408f860309ce 0x100429a89810f46 0x20ac41084ff081a)) (q (w 0x1ce44188443024e 0x47c28684e68373 0x18043018b0a93f7 0x6e4215856c95af) (w 0x15142a388230f8e 0x197a0dcc833024e 0x2c843be4b0b85a6 0x2c860e081bf0eaa))))) (q (q (q (q (w 0x1924301850d0391 0xb4c31441c98f46 0x175432f8a2f1683 0x72441a882f1693) (w 0x208c3e384431642 0xea42b285450a8e 0x1ce44188833024e 0x1baa0dcc8250372)) (q (w 0x2aac2724b538656 0x59c05680cc9557 0x166c2f240cd82d6 0x1bac485863316ab) (w 0x1c1c28486ce96af 0x106c1d981d509ca 0x1b6c4fa84890bd6 0x17942cd86330e5a))) (q (q (w 0x180c1f985cd16ae 0x208c4178b598886 0x207c41485450ace 0x1ce441884a1024e) (w 0x2d5c2724b5b9066 0x2d7e2ea812696bb 0x2d0632c8b410cbd 0x14cc39c83a916be)) (q (w 0x20945ad8835024e 0x10042dd41b98372 0x10bc57c838096b7 0x9142de4af98bca) (w 0x1e8c2f98ac106e6 0x13fc2838b0d0cbe 0xf941ff8b5c8be7 0x2c1c2dd83ed0be6)))) (q (q (q (w 0xd6c3f4843b157e 0x20944198821105e 0x2d6c58345f39062 0x20bc1ad8abf145e) (w 0x20d441085f30c02 0x1bf449245f39062 0x2be421786c10eaa 0x20ac59149258bca)) (q (w 0x179421189249583 0xdcc40e8ac10b46 0x197c30c834706de 0x1e8c27f85d5161a) (w 0x68c5384af98a0e 0x1136521844c9647 0x28bc2d186191581 0x100411c8a4f0bca))) (q (q (w 0x2c1c2dd85bd07fe 0x2d761ad882b1042 0x168c2f282890871 0xdcc560882d16bf) (w 0x197c3d186230752 0x13fc2838b0d1682 0x2d8641386d50bce 0x12245b1c4150ab1)) (q (w 0x1bac4de898f0df2 0x15644cf848896cb 0x2d9427284130836 0x208c2218b6116cb) (w 0x15343e34b67904e 0xdcc5af8ac096d3 0x8c25afc6230752 0xb445594b6b842e))))))) (q (q (q (q (q (q (w 0x166c32d8ac10c72 0x1804144828b050a 0x10a45ab85e50eaa 0x242c37c85590846) (w 0x2da25b6c6eb137a 0x2dbe300865b0e7e 0x15bc37b89f50bd6 0xf9420985bb0ab2)) (q (w 0x2dc641784e509ce 0x2acc5b9c2871581 0x197c240862304b6 0x172c4198a2f1682) (w 0x11fc1458ab296eb 0x2dd420383af0872 0x18cc31b859b0bca 0x172c419882b1042))) (q (q (w 0x1bec4858b6f16eb 0x2da25b7c5cb0bce 0x2de62ad8b7795c2 0x20742a681a314b9) (w 0x206c1b3835d0f46 0x170432d822f066e 0xf9420e86010bd2 0x19bc48584e916ea)) (q (w 0x1c0437d8b6f0d16 0x172c5b68b7116f2 0x209c5b38b61105e 0x297641985e7106a) (w 0x17ca5b0c44316c9 0x17ce412882714ba 0xdbc559837f1039 0x2d0432f8481068e)))) (q (q (q (w 0x1e8c27f8833161a 0x8c431a4a5d8a0e 0x2b04559890b0422 0x188c1b783730d7a) (w 0x2b5c32f8a5d0902 0x20bc2e58a2f1682 0x141c34787a30e16 0x20a427f85030aa6)) (q (w 0x12c425989ef103e 0xeba108c8330bce 0x197c29cc5390a76 0x1e8c40e836f0aa7) (w 0x20ac410818f0336 0x2acc16a865a94bb 0x20741c08383068e 0xa2414582851582))) (q (q (w 0x2ace2ae84290eaa 0x2b5e2e58a5d16d1 0x47c39f85530f45 0x5c22a9c82b1042) (w 0x154c2748b0d883a 0x1c04345882f0b96 0x2da45b3c6f712e2 0x13a42a98b6896db)) (q (w 0x157435c841312e2 0x172c56b8b6d1566 0x27bc4128211105e 0xf9427242119066) (w 0x1fa42b9843b0b76 0x100451b82448aa7 0x2d742de85bb07da 0x20bc2b9835b160e))))) (q (q (q (q (w 0x20c451bc821105a 0x209c2f982111567 0x7fc5614211906a 0x2b0e36a88348be7) (w 0x29a256bc3710cb5 0x3d41774a6988ee 0xb2c162836b1612 0x48c55742ef868e)) (q (w 0x104c5ab84e90232 0x196c58086010592 0x1362557c5e50b36 0x168c5608aaf05de) (w 0x17942c682550b36 0x101c3d185bb0b82 0x2d0426f853b0802 0x20b44178a69075e))) (q (q (w 0x20ac41085e71586 0x128441a8833104e 0x2abe1428ac085df 0xbbc5594ac38512) (w 0xbbe4128211106a 0x179c36a8a691681 0x84417784ff1566 0x6a41bf4211906a)) (q (w 0x196c18a862885df 0x66c40e836f1526 0x2d0429f854d0f8e 0x8442e583a3074a) (w 0x1df44f78551106a 0xa5a36ac833096a 0x2ace325864f04a6 0x2c260b8801b166d)))) (q (q (q (w 0xedc59bc5a10b21 0x192c2cd8a3e96bb 0xb241a04a3f8c66 0x196c40d862916df) (w 0x1b9c39f812d0232 0x10d43aa854d0f8e 0x168438085e50d16 0x1b54108855d074a)) (q (w 0x172c4f784e10aa2 0x7b431446d5906a 0x57c0de865b051a 0x165c29f80990436) (w 0xedc2d08b410bca 0x15745b683a3074a 0x13842a886d5030e 0x1df441689ef0bce))) (q (q (w 0x20d42e58833096a 0x20342744099905e 0x6cc3d187c7023e 0x1d542d082110376) (w 0x104c20c84290bca 0x172c04c84230aae 0x20b42708551106a 0x20cc25a877d105e)) (q (w 0x1b5657087c68133 0x240239fc56f0bd9 0x2a92584c12d1612 0xfcc3674b0d961a) (w 0x15bc0ea8b070e0e 0x4641a0828f0bda 0x1f1c584881b161a 0x193c2e383470a9a)))))) (q (q (q (q (q (w 0x25c44fa89a10c96 0x1c0437b86f90d16 0x20a44108b770aba 0x20bc27087e7103e) (w 0xc3c5604b0d8c06 0xd0417682b906c6 0x4070881903a6 0x34440d828f0f46)) (q (w 0x17b408c811f0256 0x27d40b881731612 0x1d1c39e868b12e2 0x11242a687c71566) (w 0x1a7438381d51556 0xe6c36786d10e26 0x104c20c84250d92 0x1f9c40f88290aae))) (q (q (w 0x12cc04c8603161a 0x12d43be89ef0962 0x3d410540999066 0x2a1c24f821b005e) (w 0x17945708b6d076e 0x15343e3882f0b96 0x29745b6412b905a 0x15343e3812b0b42)) (q (w 0x4ae416882f0b96 0x9540d981b50519 0x17942e087c7044e 0x61c203840116ce) (w 0x245425e82111682 0x20ac410812b098e 0x10ec2f384e10aa2 0x172c37b897116e2)))) (q (q (q (w 0x4ae41a882f0132 0xa360d481a715bd 0x15340688435113d 0xedc2d0849f0bca) (w 0x20d42e58b6d105a 0xe6e380868b105e 0x29a426f89111479 0x4ac3be828d0736)) (q (w 0x1bdc4b88b710876 0x20d42e580990aa2 0x842095c82d105e 0x108c0c385e50b42) (w 0x172c2a885590ab6 0x20b427088350256 0x2645b08823105e 0x85c34784ac8257))) (q (q (w 0x139431986370882 0x1cf43a189711216 0x1b2422084e48423 0x2acc2e3871316ae) (w 0x109c21282110c96 0x84630184230826 0x1c5411883991565 0x85c15f86690e22)) (q (w 0x193c319863704a6 0x1bec4d0890b0c96 0x844118c5590df2 0x207c414812b0c06) (w 0x26604c88330fce 0x196432f83a516bd 0x20b441785cb1682 0x141428388350f46))))) (q (q (q (q (w 0x15442f3809909fe 0x4ae1db85908133 0x20b4108c57316b9 0x20bc418835b0733) (w 0xf541e885e48737 0x20d41cc8a36895b 0x20c44f7882f09c2 0xb5408944bd8132)) (q (w 0x9415185fb0e92 0x168c2cc82451582 0x17941dd80f304aa 0xea41ff845913c2) (w 0x16ec58387e907da 0x20b44dd85730422 0x20bc1cd84bd0c92 0x27bc25084e11042))) (q (q (w 0x12d43be80991062 0xe0c40e40f39066 0xac012809a897b 0x10a40c385990eaa) (w 0x27842ac855b0776 0xfb420283ff0df2 0x15cc2a985bb137a 0x114422c83af105a)) (q (w 0xe6c41588210fd2 0xe6404c883101e6 0xe6641780991062 0x20b41cdc57315fd) (w 0x20ac2e5835b074a 0x2d9421d80991062 0x20bc07983991046 0xe8c55f8b0687db)))) (q (q (q (w 0x20c427088210fd2 0xfb44178b650876 0x3cc04c83991046 0xfb62b985ba8733) (w 0x131e30b84510bf1 0x2be44178573090d 0x20c42708821105a 0x141441a809901e6)) (q (w 0x18642fd40998732 0x1df406b87c681e7 0xe661c28a93035e 0xea42f28ac30871) (w 0x18cc2cd8b41074a 0x197c32c860105a6 0xc040f044879066 0xe041c182b906a6))) (q (q (w 0xa2c144881d1582 0x113a1a9c7e71052 0x296244848d014a 0x137e0d181a115bd) (w 0x244a2a9c54b0f8d 0x1fe22abc35b0b42 0x12b4489437b86f6 0xfac56083af0b46)) (q (w 0xfb412b82d30c2e 0x172c32f86591376 0x29da3a1c82b1042 0x1f1c570855f0832) (w 0x12434586fb0a96 0x12244f086e3131e 0x2bfc368843b08b6 0xe941e083b10772))))))))) (q (q (q (q (q (q (q (q (w 0x20a4415835b0aae 0x27bc41187e7103e 0x12641787430ae6 0x10542138a430149) (w 0xebc22987e88ff3 0x278244fc82b1042 0x2bfc489845b0772 0xfac44f83a50b42)) (q (w 0x1244dd83ed00d2 0x15cc3a188350a22 0x12641784ff1056 0x15543aa828506a5) (w 0x137c2af43538852 0x1b3c379851b06a6 0xd4e40f88290d92 0x444114825b1581))) (q (q (w 0xecc24680d1021e 0x157c0c3828d0efa 0x29742a94229884e 0x8a41a983f70abe) (w 0x1cd436186db0dfa 0x12041d287370e5a 0x2d0424382d308f2 0x20d42e5865f0cb2)) (q (w 0x208c27f85511066 0x18da114c82513de 0x74a146c63316d6 0x20741a7838305b6) (w 0x111c15dc2bb0516 0x15543aa8489091a 0x1b521a9c4150852 0x1b562af84df8a96)))) (q (q (q (w 0x1bf42f6864d06a6 0x1b0c36d89f51342 0x1cdc396872f0e6a 0x1c1c34f81d5051a) (w 0x20a434786cf0e16 0x171c3018511103e 0x4f42d984fc86a7 0x20741a7881b162a)) (q (w 0x18dc1a382f50732 0x1bec4d0890b0c9a 0x27bc41188330df2 0x10ec4f786d50b8e) (w 0x27bc4118489091a 0x61c17a837a9223 0x19342af8637068e 0x1b6c4d086fb0e5a))) (q (q (w 0xecc48886dd131e 0x171c1a983c1084e 0x180c4f7882309fe 0x14543d188331062) (w 0x20bc41280490452 0x17b21a9c099105a 0x1b0c4fa83810576 0x75440e87370e5a)) (q (w 0x1c1c34f828b0c66 0x1b3c3aa859b088e 0x15542f28489091a 0x108c20a84270852) (w 0x180c288881f1052 0xdee141881c8577 0xa3439a86fd0da9 0x207c414868f0e16))))) (q (q (q (q (w 0xa3c39f45558c06 0xe6450f82ed162a 0xbd40688823068e 0x20cc30189ef0c6e) (w 0xe641b48ac08d3f 0xe0440e82870506 0x242c31b82f50d3e 0x1bdc37d86c313ea)) (q (w 0x27bc411855f0e02 0x123426f88330c06 0xaec2aa83c10766 0x20c428889ef1046) (w 0x8a428a87a31066 0x20b441788250092 0xa3215dc3530132 0x1b521ccc68f0e16))) (q (q (w 0x18cc2cd85e50846 0x263c36d86fb0e5a 0x8a430183530576 0x27bc41980491062) (w 0x264412882f105a 0x172c3a18b408093 0x124231850f106a 0x264412882d105e)) (q (w 0x1bcc28d404989fe 0xbb440c42298d92 0x3442f7828f05b6 0x2a422542bb85ea) (w 0x1fa2054c5ed0bd6 0x16ea16dc4570422 0x20921a9c5cd07d6 0x12404c851b8a92)))) (q (q (q (w 0x1cbc4d08ab28093 0x180c36483990e26 0xa3436287128aab 0x1b6c4d0872d1566) (w 0x155421f84890dba 0x180c20a8427084a 0x2aba118c6030462 0x10a44a987550b46)) (q (w 0x1cd437e85590846 0x28bc2438b410c46 0x20bc11888350b96 0x1f9c40f8829105a) (w 0x208c2f385511066 0xdac5b9443f8092 0xd1c12d8a71103a 0xaee15d848a890f))) (q (q (w 0x24403c80770001 0x19a415d806b088e 0xa3415c82170e22 0x196c30086290c6e) (w 0x27d448584871602 0x1bec0d086770db6 0x15643aa87010dee 0x1e8c4a98423086a)) (q (w 0x14a429683c10b42 0x20bc41a85cb0a4a 0x20ac4108231105a 0x20cc3f3881f1052) (w 0x1244118099104a 0x1fe2035c43f0bce 0x10942138399132a 0x85c334871080ef)))))) (q (q (q (q (q (w 0x18dc1468253057e 0x1cb4325864f0c66 0x122436e86db1342 0x1dc231839b0876) (w 0x209203bc427082a 0x1bec2ad809909be 0x1dc30487f9131e 0x207c414882b084a)) (q (w 0x20d441188330fce 0x20c4024882f0e86 0x264412882d00d6 0x85c1e084cc80ef) (w 0x18dc58a8253057e 0x20a4325864f0c66 0x1e641688330fce 0x16841f683eb113d))) (q (q (w 0x2cc210bc9130aae 0x242c24480790876 0x1be437d86db1342 0x1dc41a85590dee) (w 0xec42b988230e86 0x20c4416882f042e 0x264412804900d6 0x18404d875480ef)) (q (w 0x2784214818700b6 0xf441dc85590ab6 0x263c1ad86fb07ae 0x13cc24483ed0b8a) (w 0xec42b9843b08b6 0x1fa42e584ac80c3 0x1dc4f680610736 0x20b44178573042e)))) (q (q (q (w 0x20c402488231056 0x146c04c882500d6 0x25ac2ad40498132 0xe943f4406186fe) (w 0x2a2035c82b0736 0x15244f740779486 0x1260248099104a 0x1e62cc83d50b25)) (q (w 0x2c1a04cc34d1645 0x26e2b983ed0802 0xd141a182c50565 0xf641ef89528153) (w 0x8c609d8342842f 0x2c843e342538486 0x164441641b18362 0x17ec16782ec8577))) (q (q (w 0x2dc05e80110416 0x117c10d80330b9e 0x168403c8913160e 0x20ac410857300d6) (w 0x117a035c3a50746 0x6e215fc3f10016 0x15bc15d41b98a86 0x122c36e871d0bd6)) (q (w 0xf4c1ef877d01ae 0x72215dc4a109a6 0x12441388330362 0x17220d8c8230886) (w 0x123c25280a301c6 0x13942f7841b0912 0x1cf436d897113ea 0x16842f285c70c96))))) (q (q (q (q (w 0x6c42b684ff105a 0x6e41e084310576 0x150c3e388250886 0x20a441886030a8e) (w 0x208c41a88330fce 0x280a0d8c049104e 0x150c41685a100d6 0x6c439c83a30862)) (q (w 0xd0a035c049104e 0x7261ac81b18472 0xaee1d185a11405 0xd6e4d0890b147d) (w 0x124413854500d5 0x1a0c4de89fa80d7 0x111e2ea8b40887f 0x254c58385a10aed))) (q (q (w 0x10c441784878b96 0x1ac0dc83a31042 0x6e602488270a86 0x254a252c2a905d5) (w 0x20b441784cd8b42 0x1ce4035843109bf 0x12602488270372 0x45408b80ab019d)) (q (w 0x14ac29383ae80d7 0xbd430086428373 0x1b0c4d0837f0c9e 0x108c2ae87010df2) (w 0x209228dc59f1632 0x16a44a9452b8aa6 0xcc10545538846 0x155e2ea86588aab)))) (q (q (q (w 0x15562c985550b21 0xbcc17882c30569 0x1a3e07d82090c13 0x10e234fc2f50705) (w 0x1b162f28223155e 0xeba364c2f50c85 0x4aa36ac4c50976 0xec438c412b8b4a)) (q (w 0x87408c877d0b2e 0x16cc56084fd0642 0x11d457986c50b9e 0x191c31083a50752) (w 0x20842cf8af714ae 0x1bce41188271056 0x20640e482931035 0x14aa0e4c30d1666))) (q (q (w 0x20942a480490de6 0x16441e98af28de7 0x2074361869e8e17 0x11e414587010c86) (w 0xf6449684390abe 0x16cc2f28ae10846 0x209c024882b07d6 0x133c1d7469f8942)) (q (w 0x35c3be871189ae 0x179457085cd139a 0x208421184150832 0x1284411816d1056) (w 0x35c54d47138b3e 0x13f43be8119032a 0x1c662508471099e 0x190c17682c90c55))))))) (q (q (q (q (q (q (w 0x3943be88190626 0x2a6a397c0d101ae 0x1cfe27e811915c2 0x180440e81c90c85) (w 0x1bec2f585f1123a 0x122c36e898f0e3a 0x1cbc39f843b09f2 0x20c42a488230e32)) (q (w 0x1a7c389859f0942 0x20842cf870b0ade 0x1bcc2a48049104e 0x726416852b104a) (w 0x35c20a84191399 0x128436a877d1046 0x149c0dc8a5709ae 0xa2c40e851b13ae))) (q (q (w 0x17943aa840d15c2 0x20ac41084230852 0x167c27f883502da 0x11f452b41b98092) (w 0x12f2293c59f15ee 0x180432182f51666 0x13fc2e385cf0c96 0x11dc20388f8897b)) (q (w 0x179457084bc8d3f 0x1be436189a10d3e 0x149c25085590e02 0x20ac410859f0372) (w 0x6e602484ff106a 0x12f61d285a914ad 0x17920dcc1b91059 0x6e441346f38b9a)))) (q (q (q (w 0x6e6412852b0392 0x96c0e4c2231581 0x167c32f861f0c8e 0x124389c5cb145e) (w 0x1cbe2e883ae8e33 0xa1c380880b1039 0x96c2118ac10abe 0x179430f8a5d068e)) (q (w 0x28bc2cf82170cbe 0x1c6439fc4a10b96 0x14ac413882d0092 0xdec56047198372) (w 0xdee17a82230706 0x169432086470c3e 0x124410882b0a52 0x208434f84de8e87))) (q (q (w 0x1d0c41644df9056 0x157438086c309be 0x14b42a987a3031e 0x6e438c84ff0a52) (w 0x2094024882b1042 0xdfa0dcc52b104e 0xd3c1c044df869e 0x187c18486428a57)) (q (w 0x6e60dc882e8aa7 0x1c662e983650cbd 0x1d0e30f83610cb9 0xcfc1a180b90565) (w 0x20942a181b88ff3 0x202e2cd85908373 0x1b140e4c5cf0391 0x295c32386210752))))) (q (q (q (q (w 0x20b42cf8af7097a 0xc2432248339056 0xd7c14d8340913f 0x20ce419804891f3) (w 0x24462e983730cbd 0x6ac2ae896b06f5 0x10d41418755103a 0x108c20386c51582)) (q (w 0x13fc323861f0446 0x1c4c2cf8af70bca 0x20cc02488270b96 0x16ac111864686f7) (w 0xdee1bd882c8d8b 0x49c1d489c914ad 0x1241bd882b097a 0xe941d481268e27))) (q (q (w 0x20ce4e48048824f 0x20cc4e6ca0b12a5 0x20ac1bd81270e26 0x1b1a1bdc82f1042) (w 0x24401a83c5009a 0x2da2026c0930842 0x1104224804d00f6 0x207c4148aa509ca)) (q (w 0x20ac36a83f30fce 0x13243be81a71042 0x1244188b611046 0x25c436987010cee) (w 0x6e428285590dee 0x2cd2026c37b0942 0x24b42dd43c58882 0x29c2e444499056)))) (q (q (q (w 0xf142f585f10c0e 0x181c2b784488c0f 0xd401b83c509ce 0x27d4026841d0126) (w 0x1bdc0d3867712e2 0x10bc2ac87550e02 0x20bc2e685e50846 0x1b542cf87e71052)) (q (w 0x1df425d88211056 0x12845b088230992 0x12441881b90a0a 0xd3c538403586f6) (w 0x254c34f873e806f 0xdec024882b1042 0x13601a88351066 0x278a224c42312a5))) (q (q (w 0x249440e44bb8062 0x29a41a3836f075e 0x208410b85cb0cbe 0x1e8c27f84a11056) (w 0x15344118b610a0e 0x6e402684490f8e 0x20d41bd84a11062 0x164201ac833006a)) (q (w 0xd42bc870b092e 0x209c1bd88211066 0x282c3794035905a 0x20ac5298127009b) (w 0xdec02480351042 0x1fa201ac82f1066 0x15cc1e9870b0926 0x227a0dcc8211226)))))) (q (q (q (q (q (w 0x27f4327437b8c2a 0xaa411c833e8893 0xd1c1a7881b0c0f 0x2b043be81a90892) (w 0xc341888313103a 0x2bac2aa430d85ea 0x278411d85c48e27 0x2b042ff845b09ee)) (q (w 0x1cfe323837b05ca 0x146a3aac45b0bfd 0x3540b747a3869e 0x1fa60788b1e8fcf) (w 0x20b240dc2a90681 0x20cc41780350372 0x185415185fc8373 0x180430a830c9053))) (q (q (w 0x15cc57b86470e26 0x1414419882d105e 0x6e44138049006a 0xee439f430d906a) (w 0x2bcc57585930aaa 0x20bc489857305b6 0xb6e41089c9105a 0x20920e4c1c90bc9)) (q (w 0x12401a830d05b6 0xd9c29f42db8372 0xc363088aed0cb6 0x2d0a389c5d70cb5) (w 0xb6c01a81b90c22 0x2c742fd41b98092 0x15cc09542db8bf2 0x18540e4882e8257)))) (q (q (q (w 0x282c2d486410c8e 0x1344093882b1042 0x1240dc80350e72 0x12612c8244806b) (w 0x2b8a093c475075d 0x2d41a041b98956 0x5c408d8a768393 0x89611280468237)) (q (w 0x1bea23acb49075d 0x156c1adc6f906b6 0x85c53484d88e73 0x15bc338473f8b96) (w 0x2086301864e8ce3 0x14fa398c7310ab5 0x17a416f4827874a 0x20b607281729057))) (q (q (w 0x17e2419c147156d 0x29a41d7489f8c26 0x1c02492c5cb042e 0xea426c492d920a) (w 0x39448049d78746 0x278e012804693c3 0x157a38dc4010e35 0x1b8439149ef8952)) (q (w 0x111e1d4844693fb 0x280e2d383210c8d 0x122250fc4430915 0x180c4c24a378886) (w 0x290e4a18340947f 0x245e06b8443122d 0x295e27289bf091d 0x29760d283031251))))) (q (q (q (q (w 0x11d2549c9750669 0x187c32244759302 0x2abe30f865c954b 0x1962559c61f0c85) (w 0x3545454ab78ba2 0x2b0630c865c957f 0x1792561c6190cb5 0x179256fc3af081a)) (q (w 0x2b862ea86590c76 0x18ae32184790c55 0x75a571c12309cd 0x157a57cc02f016e) (w 0x2c261818b01925a 0x1fb24d9c34d1365 0x14545674b0d8266 0x2c56181884e959f))) (q (q (w 0x14aa58cc23f0689 0x171258ec50512da 0xd443284b1f8ae6 0x2c8e214855c9643) (w 0x14aa586c1351619 0x90c1a24ac99592 0x12d418180609663 0x2cce140875680c3)) (q (w 0x2cd609281290001 0x2d061a78a1d0a55 0x2d0e29a8531075d 0xd125a4c5070131) (w 0x1fb25abc343058a 0x2d7e4238011001a 0x15343e481950e71 0x213c42186030a0a)))) (q (q (q (w 0x245436a84bf0efe 0xe8c2508847107a 0xf4c4248913109a 0xf64425895310a2) (w 0x180c2f544bf87be 0x1c1c42781d5122b 0x142442186cf14a6 0x106c27285050a16)) (q (w 0x12fc41f8443146e 0x20f436d897113ea 0x1284422883b108e 0x244c42683c10746) (w 0x254c42883d31092 0x12fe1ef83d91096 0x1c3c42786030519 0x142442186cf14a6))) (q (q (w 0x211c41e85050a16 0xe8c25088451076 0x2124489884d0782 0x212c4a9885107a6) (w 0x12fc39683df07b2 0x17943018b38851b 0x2d844218a53109e 0x20f425f873d051a)) (q (w 0x21341d184a1108e 0x21441e988491226 0xf7c1ec884b12a6 0x6944828746897f) (w 0x20e43ab864b0606 0x180c13f82810b8e 0x134c427877f0bca 0xe8c423883d14a6)))))))) (q (q (q (q (q (q (q (w 0x2124489884d1032 0x212c4a9885107a6 0x1d5a325c3df07b2 0xd6c14085590852) (w 0x192c42188190942 0xf644a988510c06 0x21244258913109a 0xd0a1adc3df07a6)) (q (w 0xd5441b87a5027a 0x6a428d87a3068e 0x9fc13388411072 0x165c3bf883f097e) (w 0xd6c4278711098a 0x211c41e864b1086 0x206442483d30746 0xf64425895310a2))) (q (q (w 0x1ec490435b87be 0x10a43e4855f01ae 0x20e43ab854b0352 0x210c41f827f0502) (w 0x1c4426884c50efe 0xe8c2508847107a 0xd6c14688411032 0x10a448c8398851b)) (q (w 0xe66288850f0356 0x210c2698a5d0efd 0xa0441c87570732 0x1284422883b04fe) (w 0x180c1ad88190782 0x254c428828d109e 0x212c489884d07b2 0xa361ef83d31092)))) (q (q (q (w 0xd6e30185050e71 0x2d7a1ccc5071551 0xa2c41c44bf800e 0x13460cc819b0eae) (w 0x15345478b65107d 0x14141ad84d10f92 0x18cc2b7880a86b7 0x1b6c38e872d0bd6)) (q (w 0x1dfc06b848b0dba 0x110c5ac8849088a 0x15142a3883f0f92 0x213c301835b1086) (w 0x211441d8847107a 0x21221adc84b0942 0x294c02684d38b3e 0x192e423883d0996))) (q (q (w 0x20fc2cf86f30da9 0x211c41e8b611092 0x192c42185050942 0xd6e426884b06b6) (w 0x46423b847109f9 0x17342d98717075e 0xa042f285910eae 0x1284423883d0b3e)) (q (w 0x150c421884b051a 0x2064424854b0f92 0x13f408c87168c97 0x164414085b30eae) (w 0x1f242a188430bca 0x16ce40c88490a96 0x1bf42af84291665 0x16cc2cd86330e6a))))) (q (q (q (q (w 0x1364301847708e2 0x134440c864b109e 0x15242a588430f92 0x12841ad88410a86) (w 0xd6e426884b051a 0x150c2a4864b0e7d 0x1c5c59944d19096 0x1f2408f88190b67)) (q (w 0x210c39f87a50a9a 0x128422384750a76 0x20f44238925051a 0x28ba23ac5cb14d2) (w 0x167c31d857716b6 0x2494268884108ea 0xd6c42889530b96 0xd6e4258847107a))) (q (q (w 0x139223ac50516c1 0x1b6c4b88a370836 0x11e423885f889a3 0x26ec13388188c97) (w 0x166432583af0b9a 0x20f41ad88490ae6 0xd6e425828d108e 0x165a379c12d0e2d)) (q (w 0x1bcc3e4470f84ce 0x13642a4854d1082 0x20dc2e0870f0b3e 0x10ac3ab8843136e) (w 0xea4217840907fe 0x21241ad828d0942 0xa0421c46f39032 0x20641ad85670e1f)))) (q (q (q (w 0x20621adc28d0de6 0x8fc1a146f38502 0x202e2f089b68e73 0x212a48cc5730c95) (w 0x11c422f435b86b6 0x2a3e162865c94d3 0x272a5acc5050ab1 0x13452949cb81ae)) (q (w 0x197c4284b5f8996 0x1b0c1c0852b068e 0x20dc0d5855f0e02 0x9fc4db87571072) (w 0x108c34f83ff085e 0x206425085cd1622 0x21242cf8b5f1086 0x2d8641e88471096))) (q (q (w 0x1c3c58885b504dd 0xef4579802d0066 0x167c5af8b610daa 0xd6c1468847107a) (w 0x1c3e40c88491096 0x46409b87170f91 0x20dc3d2823f0686 0xe04295834706aa)) (q (w 0x6ac2af87010d86 0xa0441c87570852 0x11e4517885104fe 0x211c41e83af08ee) (w 0x2064425828d0942 0x154424b89d696c3 0x275e3878b6106b6 0x43442882d5161d)))))) (q (q (q (q (q (w 0x243409682f51682 0xea40cb883709ba 0x20e43ab822f047e 0xa041378007160e) (w 0x168c2c5827504fe 0xc40168033004e 0xef42f288410f92 0x159c2a185470ad2)) (q (w 0x1284423883d092e 0x2124425835b051a 0x210c387884f1032 0x29743ab435b93ae) (w 0x180c13f82811072 0x214448c877f109a 0x17342e583af088a 0x213c4eb884306b6))) (q (q (w 0x212c42488190e1e 0x1284423883d051a 0xd6e2388b1a851b 0x156c26ec97309c9) (w 0x13ac4df84888b17 0x16f420183f08e1f 0x211c25f49bf8b8a 0xc5618a8384897f)) (q (w 0xab41a049d786d2 0xda61b4838494bb 0x1c2c587c3df075d 0x1d525b0c5731232) (w 0x2d9641e87ed1286 0x2d9e15186150bf5 0x2da61a180b9067d 0x58c0b2826100e5)))) (q (q (q (w 0x2dae08f817084c3 0x17b25b6c1a10f39 0xb241594b718526 0x166c0fa892296e7) (w 0x76a491c5910b32 0xb241574b75816a 0x17fa5bbc5ff0bf2 0x8f40544b7988ae)) (q (w 0x2df610282f096f7 0x2dfe0ec81d704dd 0x16442cc82210415 0x2e060d4878a8417) (w 0xe023fdc7fb05d9 0x16ea5c1c34d033e 0x165a024c5c50092 0x103429f4b8587be))) (q (q (w 0x17ba5c3c65d0cb6 0x27a446f4b898526 0x2e3614982dc9717 0x166228fc51f0c9d) (w 0x17c25c7c02b005a 0x3dc4b34b918e3a 0x3ec5ba4b9381f6 0x164a5cac2f105d6)) (q (w 0x18445564b978b3e 0x2e662d485e4955b 0x25240f88b0f0c85 0xce41574b0f855e) (w 0x196c20082c50b86 0x170a5cdc5d10cb2 0x196432d84f30672 0xce4276865c89e7))))) (q (q (q (q (w 0x190c4a484f70b8a 0xebc36a83df05b6 0x17e405e8b9b072a 0x170e32586110bf6) (w 0xb6c18684c30645 0xabc32d84f306ba 0x7c40f585871716 0x2e6c317864b0b86)) (q (w 0x18442fd85f9017a 0x174c1b2865a861b 0x252416185850f8a 0xc343228a7b0c82) (w 0x17ec2fc8395017a 0x100c2e2430d8c22 0x39424544c38b7a 0x1f340cc875a89e7))) (q (q (w 0x14542ad45c390ea 0x2e2e11186428cb3 0x161c3e283af0b5e 0x16ec2e28b670472) (w 0xb6c1a984f7161e 0x2f41ca864b0922 0x16f22d7c5fb0bf2 0x19c1f8464b8b9e)) (q (w 0x98c2e28b0f8686 0x130c1d784530b7a 0x29ec16187c50472 0x17ec05e86451292) (w 0x16bc3208585072a 0xef41054b9b8bf2 0x2a2a5cec3f10006 0x13dc16d4b9f81ca)))) (q (q (q (w 0x115c5874ba18bf2 0x98c5cd83a51742 0x8e426185c50b7a 0x191416187c51292) (w 0x16bc320858514f6 0x17ec2fc8395017a 0x3400386fe88af 0x1c3f845af91b6)) (q (w 0x1c8a4a4c861001a 0x110c5544b0f8dfa 0x252600889489737 0x1b925d0c1410685) (w 0x443ed8007001a 0x443fa4ba38fb6 0x2e9643b8007001a 0x2e9e10180f105e5))) (q (q (w 0x2ea62fd8a330e91 0x7925d5c0890fe9 0x2eaa5d6c0870112 0x1cc431b4bab810e) (w 0xd1412b83408e63 0x2ec603c83bc975f 0x164a5d9c5730b31 0xb2c19f4bb58ae6)) (q (w 0x2ee61d88598976f 0x117a5ddc3650ff1 0x29043144bbd88e6 0x9bc11a8a189483) (w 0x2f0637e8b22977f 0xd0a5e1c5d30b79 0x2f1e1198bc584b6 0x189a5dbc2c3176d))))))) (q (q (q (q (q (w 0x141c3e04a419482 0xea421c4bc98a0a 0x230c25a878a9797 0x2f3e16182f2979b) (w 0x2f4642e85070f4d 0x22404280870029 0x2f561b1801097a7 0x157a5ebc20305e5)) (q (w 0x14544624bd98852 0x1dc25edcbc90f62 0x180c3b74bdd8852 0x184432d4bdf8ee6) (w 0x1b7e36f8a1e97c3 0x11ee08a847b0219 0x17125f1c23f137d 0x18045924be5847e))) (q (q (w 0x27c65ed89f0964b 0x297652e80bb0bf9 0x117a5f3c4f51779 0xeba5f4c5430a8a) (w 0x2e8a216c42d0866 0x9d45d1443384b2 0x14a429f4beb84f6 0x11f429c84071302)) (q (w 0x2fbe11a864a97db 0xe61e780190071 0xd025e5c3a51795 0xb241698a9900ca) (w 0xe7450582ba97e3 0x2c2c5174bf3874a 0x2fb432f4b0b8b96 0x254c3ef4bed8cb6)))) (q (q (q (w 0xc443234bf58d3e 0x2fe657b87dc97ef 0x2fe25fdc5cb0cb5 0x2fe63628ba30c3e) (w 0x2fe43ed87d117e9 0x2fac3e34bf593be 0x187c51787de97f3 0xeba5facbf517f2)) (q (w 0xdc432e4435886a 0x2ffe36a8a6897fb 0x244a600c5050fa9 0x122601c3df07a6) (w 0x7fc0fd82af0016 0x18545668ba3180b 0x15cc3e885f90bfe 0x30262d38592980f))) (q (q (w 0x2e8c2d18c050b25 0xfb42e28259159a 0x2ae2602c5730fa2 0x2e8c1228ab983f6) (w 0x2bfa605c0690ae6 0x26c1f8865f0752 0x15541ea83bd0a92 0x302c0f38257046a)) (q (w 0x1405e82a50556 0x16dc2b987db0fa2 0x96c5d14c0b80d2 0xbc2606c5a30cbe) (w 0x18646064c0f8456 0xea43998aff05b6 0x16dc3ed809b07e2 0x1b941dc83bb15e6))))) (q (w 0x15cc3e880691816 0x2e8c11a87c6981b 0x186c1578c0f1823 0xfac1d784530bf2) (w 0xcc0188af3181a 0x302c37283bb0772 0x1a42b987db0fa2 0x1817))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(26,174),(27,37782510945687009954848800),(28,9740281713278329225225),(36,8670987639222433071242),(38,71032952218554089573294274),(48,36573585126059736060657689),(53,534854176828936409132123234440),(59,503637179181652529255754080857739783372866),(60,127008761258150),(76,3579082729848245280797),(77,73450951463264434129682626),(82,846853145309220565352855535686),(84,8929066404872709161106),(102,544757697290793403921059741836),(121,1139544311555596466),(141,8296213655892576140887563882962958),(147,9039931532844889342146),(149,9187573052624927908041),(161,842260551895662682),(165,981886983952629915),(166,3383607),(216,1058449279075852442),(220,12618009843415447429145),(228,846779544618852499),(230,80273610948643),(232,163830185680906),(233,11289668611578937106450),(234,2900067),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(240,14905419600110310195234),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,161630893957126),(256,8744797146709144993927),(261,8523413684433464967302),(262,1035923583082487945),(263,1035927981128999046),(264,1094503917571203273),(267,139103993274569),(274,109960827576454),(276,2515266406971510306941989988876316),(280,846779545692643467),(290,837765199746654346),(291,1053937981860438171),(292,1053944578930204810),(293,1053944579064422538),(297,1058449279075721355),(304,544755278406032920444406988938),(326,14564114486),(331,200118431744044),(332,11289920813158069854226),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(347,1089973376620322962),(349,1135035764461666505),(351,8043744303020015976651),(365,9003105606939157643476),(375,11806353092076122865689),(390,9335174031210683580598),(394,869298094323531929),(397,1878064824006230098),(403,1116998273120780440),(404,74960522106096258303393944),(405,3449203),(425,129207784661197),(429,981904030141407383),(436,869295895300276381),(438,139102986444973),(445,1121529912375042229),(460,29319808829438021958082586),(461,623996742166823858302160109778),(478,117661167575174),(479,126457260597382),(482,284756435538809090376894529542),(502,1094504467595583690),(504,119860459298954),(534,8412728724089973784721),(537,8744567432890773913630),(538,8412670175645214982289),(542,16617195862012035563948715911994859530),(543,10588994098295986184221),(546,8412728726838417309849),(547,1139547061408727245),(548,37783211921949166198521888),(549,12470404365078758055954),(550,2312442308819152052944432278290450),(551,12470512453668838203410),(555,9187577560622870315190),(558,1089990970954121427),(559,981902380739747986),(560,1089990970954113170),(570,4612203985716957085783),(573,455616342022563348727372857480),(579,626470808561440717889183752386),(594,1094477526137757862),(598,15839338695),(604,104584701379487791386869786),(605,119311374540951),(606,9298280542513038819529),(607,819754099772031030),(609,129207784546474),(611,1139544311555875029),(614,1139539913844850889),(616,124825834040728614888726610),(617,136904835514422),(622,1589821252104241226),(623,11806479192865622130720),(633,12617969311018801094687),(653,616563959642325039907743432736),(655,114857140314784724117061689),(656,8412728729038447247554),(659,76171514204268464082493656),(660,9335079443522806939842),(661,1441220604597854240),(668,9335079443521531822237),(681,1139547610493149365),(682,8560329705972183711912),(683,139104597278925),(696,1058442130840871051),(698,15705358563),(699,16242229475),(700,133056612294850),(703,8929287106547042967691),(709,29319845736440270149992480),(718,13724936101522781667380),(727,8929034874177625145458),(728,1117020816129196200),(729,55012581589788971782889498),(737,8265006123021417054241),(740,247615514018863101733507317766),(749,76171514168239667063529680),(761,1040432130579177622),(770,13872496542212319518776),(771,8966176069101918019757),(772,8929061901822569136274),(773,13724918087124272185396),(774,13724936103172250435636),(775,480377561656164984347566645382),(786,1135043461982863572),(787,1135043461982863540),(788,1117027414004367540),(789,76171514204269013099806900),(790,1135043461982617780),(805,129207784284330),(812,12987070831177165439005),(816,14351864145614343323654),(817,13651153631026661179442),(818,14942159955973048975366),(819,14315123789751604543522),(820,15089887040847405711394),(821,3449143),(822,3514655),(823,3547451),(824,1860111448459337810),(826,3481873),(827,3547409),(828,3449113),(829,3547417),(830,3514653),(831,3547421),(832,3383583),(836,9187573042176412975271),(837,3547423),(838,3652752582862803386374),(839,73148535320217265558929543),(840,3187043),(841,846779546028261515),(842,3186983),(845,3350827),(847,1026942225639678146),(848,3350835),(849,36574286156372784414244886),(851,1292586425543950368),(853,3547447),(854,3383611),(855,3416379),(858,13872496542762679066649),(859,80273610948675),(865,3547457),(866,16711876777),(867,2028448957264014187361744988487686),(868,136905574121529),(869,3285347),(870,3318105),(871,14942313105852063088706),(872,15052993570294320398402),(873,3383631),(874,9187505488733838868674),(875,3187027),(877,3383639),(879,284755528881373903497283764246),(880,3514711),(882,711649014735487006),(883,1288047087694594065),(884,101167352135815),(886,3514715),(889,12215001142),(890,126453636219014),(894,3514721),(895,1089951383434608754),(897,702641815480746012),(898,1116972981198831736),(901,8560329705974532849858),(902,128652659474566),(903,27506309415048039130251290),(904,9187505488733100589209),(905,139104597016749),(907,436897544447148049),(908,1139539913106481325),(909,8412710709141305884866),(910,3416435),(911,3039547),(912,36573216146123571549315086),(917,122408203798455938494070850),(919,76473302905787504613982402),(920,36574286124867380446691360),(921,571994192429384540482069487754),(924,1058449279075868826),(925,1292566082363998234),(927,9335169523212271427798),(928,116560246309013),(929,1139547609687875765),(932,1135043461982617785),(937,11585118278274758623261),(938,1094498968963268755),(957,684627416971264024),(976,837771247530205330),(977,616563959642325039907743424544),(994,68915929865480813025755282),(1011,10551785325735635533849),(1012,1040432681274515591),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,11806208973589243494429),(1020,8929070911221921120426),(1021,8486326530506415587462),(1023,963869287847886934),(1025,981864992377716826),(1027,1008886590141939808),(1029,1058460824954691759),(1030,1562766664964194318),(1032,36574286084332234618626073),(1034,1288047087694561297),(1035,1135006073687965820),(1037,1094478076094898330),(1040,14020088512500852293692),(1043,8265136760399987286172),(1044,1121529911972421813),(1045,93696068076206599713513494),(1046,10551929453568162258958),(1049,8966176086144348250251),(1103,1121529913046376658),(1148,842273747780214938),(1149,2629919),(1150,1445673074652561430),(1151,157784281153568),(1152,10551947470165694996502),(1153,5801383230797183359292692140400662),(1154,238048629948448),(1155,157784281120800),(1156,102816283074587),(1157,3449209),(1158,71334297747781722267123744),(1159,4464634540573453647904),(1160,1139539913106366621),(1161,1094503917638443206),(1162,13651153631026661310546),(1163,284753715345052483775252078606),(1164,1094503917571219669),(1165,36574286124865180886564896),(1166,12986944725439260139551),(1167,29319845686869884500393998),(1168,1589788262728384526),(1169,571996609764109550677930729494),(1170,9335110972568355045570),(1171,207262304370720),(1172,4464634531777360625696),(1173,100615380738099),(1174,194068164837408),(1175,1544801200426909752),(1176,1058448728514674830),(1177,828762948495417479),(1178,792347517355601883927392223264),(1179,1058439931279917086),(1180,101167351095319),(1181,15839617219),(1182,10551947470165694996494),(1183,1008885485730537503),(1184,871575682010008341325995057232),(1185,8965991420966902775942),(1186,11437526296992653131814),(1187,1441220604597854264),(1188,8412553066109837049914),(1189,1117027414004408500),(1190,2629947),(1191,1445688469694595114),(1192,309514328670813196232205615135),(1193,139103993397456),(1194,1044962122311065775),(1195,1121523315976364207),(1196,1121523315238174873),(1197,1139547611231568050),(1198,139103993348298),(1199,2398346963154150539278),(1200,136905573990601),(1201,1139513522008596634),(1202,5940563246797531381790),(1203,963850593868234838),(1204,3121523),(1205,2892097),(1206,1445708812874547232),(1207,3121473),(1208,3383643),(1209,2892123),(1210,2842939),(1211,2580767),(1212,3121499),(1213,3579082725450198777888),(1214,1134987379708313724),(1215,2028448957264014187371642338213922),(1216,9335079445721964413122),(1217,139102986404013),(1218,36574286084320138514333728),(1219,2629943),(1220,1414228693312036890),(1221,2810167),(1222,16980418780),(1223,3449175),(1224,2810143),(1225,26599578080260235488083990),(1226,3088727),(1227,1292563883072307222),(1228,9150548936445525671993),(1229,1040432131183337622),(1230,9150593984536427307062),(1231,2892119),(1232,3416445),(1233,9150593972441799458873),(1234,963876435813646394),(1235,14315123807345938333762),(1236,16980418748),(1237,76473708711639127818870984),(1238,1139547611231617208),(1239,133606032556210),(1240,103366643826827),(1241,1589806406549372957),(1242,8264983612170240573536),(1243,1062978718233223343),(1244,1139547611231699122),(1245,1094504467595583658),(1246,3416411),(1247,1058470171877130378),(1248,138555177115772),(1249,12765664863547799822362),(1250,1139547611231748312),(1251,136904835776598),(1252,16712016046),(1253,26599578080260235488075790),(1254,76473229105300411766177986),(1255,1044962120432017583),(1256,1040432130981970062),(1257,1134992872366907451),(1258,8929061886975671803965),(1259,869294244623523993),(1260,1135035759427330109),(1261,15503745190),(1262,2398328948755641057294),(1263,136904835317790),(1264,86441553801713007995387935),(1265,900812295659192457),(1266,16309330130),(1267,1035930179481075739),(1268,16711983288),(1269,842274297670213779),(1270,133605831188693),(1271,12987052816778589241376),(1272,1135030266030686301),(1273,129206173802669),(1274,3383667),(1275,3039553),(1276,1116998273120780461),(1277,12765709898993713274909),(1278,3039575),(1279,3039543),(1280,37783212025546802511446066),(1281,1121523315305160857),(1282,102816753819802),(1283,1445688469694595098),(1284,19647258443769736931311642),(1285,1026944424327389378),(1286,1693481561117065272),(1287,3121467),(1288,9298275992726473170974),(1289,1445753894462185570),(1290,977373487780929670),(1291,1117021363333701687),(1292,8633913992245169733770),(1293,1116976274834137143),(1294,1445688469694529562),(1295,12618090910408166268950),(1296,129207784136843),(1297,11806925119050203201568),(1298,129207784038539),(1299,1441218405574565920),(1300,139103993348266),(1301,96216797241383),(1302,139102985822269),(1303,139104597401820),(1304,7084261359569871495198),(1305,133605831123122),(1306,139104060407989),(1307,12618090910408166268998),(1308,16980345005),(1309,11585073225236054728730),(1310,129757875929289),(1311,309521584070535900715876286496),(1312,9150688575525389566132),(1313,73449401725068866288173190),(1314,2028463815567242959403672777801746),(1315,1693481561116835896),(1316,9150449786876590481433),(1317,7084252354570109820987),(1318,8412710712439907877058),(1319,9150648036531136757960),(1320,864795044787683484),(1321,9187505493132019597506),(1322,9150449853405299318936),(1323,27808651550416138681237526),(1324,13872496542762007986201),(1325,136903694680233),(1326,9003105586046356045971),(1327,846779546229530781),(1328,69519986937908557633470598),(1329,9298280542513307254996),(1330,1094477526070542490),(1331,139104060407869),(1332,981904030141407378),(1333,1950091627960090650),(1334,8043744272225300602907),(1335,66497229585940075653529739),(1336,3579082729848245288992),(1337,1094477526070509718),(1338,5866758253904959512718),(1339,8296213655892576140887563882840074),(1340,1121530462063894697),(1341,136905573990569),(1342,10551929440923711389721),(1343,1094498968359362743),(1344,828762948898046099),(1345,2842911),(1346,37782916774058281436413978),(1347,127007620407462),(1348,1292566082363932698),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1351,1139544860908757171),(1352,29319698144468883111936022),(1353,1562782060006162458),(1354,27808651491856696322809878),(1355,1855549571292463129),(1356,134702725243050),(1357,29319698112917294823981078),(1358,29319698112917294823981070),(1359,4612172457219889520669),(1360,10551803340134145040406),(1361,1121529913382019285),(1362,1139547609419415733),(1363,96218677321870),(1364,29319845736440270149648410),(1365,35063091961364546388115530),(1366,9335174031210079281335),(1367,1139547609687883957),(1368,102815746965565),(1369,1139547610493157557),(1370,26599578080272879938953242),(1371,1139544861915709645),(1372,127008761045161),(1373,127008761110697),(1374,1585320401054539808),(1375,16926990841650492131713038),(1376,1139544311153000629),(1377,1139544312226742453),(1378,10588976081698453446681),(1379,1044962122311196807),(1380,37782916774043986845720608),(1381,136905573728425),(1382,73450914385104509913620614),(1383,37782510927659966457446429),(1384,1121530462130856089),(1385,2028456387322249135360833805762570),(1386,8744815162209313816770),(1387,1139544861982498973),(1388,10551929453568162258970),(1389,2515308503280075497729613917339700),(1390,100616656699542),(1391,70126110248358183530201282),(1392,9335174018565091754189),(1393,12765561280206010277917),(1394,950360688727310483),(1395,129207784259659),(1396,8523413676186859257991),(1397,1121523315976634537),(1398,1139547611231781084),(1399,1121523315976364201),(1400,1121529913046130869),(1401,8560329705974331408578),(1402,12617969311018800898073),(1403,136905574113496),(1404,950366185211486346),(1405,1121529911972389045),(1406,12765561280205473407007),(1407,76171477315282266889027794),(1408,3579064711051689263136),(1409,11437373169657520209951),(1410,1139544861982810325),(1411,8707921672962785771714),(1412,36573585108053584223928345),(1413,139103993299125),(1414,6715331001493094449206),(1415,3039585),(1416,136905037242576),(1417,9187519004480456163522),(1418,9150404751430072582169),(1419,1022417731398590602),(1420,1058448728716075162),(1421,981902380739747991),(1422,37782510941179012280967200),(1423,1094503917571096746),(1424,14020088505352482938909),(1425,1585320401322639377),(1426,133602609111123),(1427,127558852591655),(1428,8043618171440365387911),(1429,2028466291749552949036331521163270),(1430,1094475876803010707),(1431,75264635322574957228515506),(1432,1058448728715903115),(1433,100067302621200),(1434,123615100291544634567647238),(1435,127008761258182),(1436,1711498158918238300),(1437,4612208486017445355549),(1438,299616249518986732073845473305),(1439,1292583676697788442),(1440,4611978784841578840090),(1441,8412728729037172129949),(1442,10551929440373620023313),(1443,1139544860908806301),(1444,3579078226248617910301),(1445,849303339624973870246088081440),(1446,1292599617871151129),(1447,309521584107429388863228280864),(1448,136903694885048),(1449,3039579),(1450,15839395945),(1451,102816485294234),(1452,12987070831177367224400),(1453,1062978719844114637),(1454,127008761372873),(1455,75264303285685782591512770),(1456,601709892008019875145216262338),(1457,1585320401323098183),(1458,601707171482019217629267410998),(1459,1121529913046163637),(1460,103366643761299),(1461,10551947455322220896270),(1462,5829873742162616893457),(1463,1103485275349622938),(1464,13651113095330338922551),(1465,1103514961828012178),(1466,873796744135131270),(1467,8966135548799832473746),(1468,1094498968963571890),(1469,73146911988719982226849931),(1470,1040432681274695830),(1471,7158124910807975280774),(1472,8043465016613079097377),(1473,1441187618846122001),(1474,1040450824424702118),(1475,76473561110659443088392348),(1476,13651113095329265180727),(1477,136905574121641),(1478,11437499272096421175334),(1479,127008760782983),(1480,1878064273109434418),(1481,7896030709700805869654),(1482,7158165463547197513866),(1483,136904701657254),(1484,136905037054153),(1485,284755528881373903497283764250),(1486,4685796233235646154122844997861550),(1487,26296202859679909463449614),(1488,846779545692659851),(1489,810742502202261534),(1490,864790096045736000),(1491,824256600088977543),(1492,9298276039463032791218),(1493,7084337941660231131200),(1494,7158151948349799022735),(1495,102816283992218),(1496,8523413693230698774662),(1497,1094503917571063974),(1498,1094503917638443174),(1499,102816753819818),(1500,127008760971335),(1501,76473487157030168680571050),(1502,995415378779332754),(1503,6862977020473640075402),(1504,1932097572630167569),(1505,1139539913509019818),(1506,102815948423322),(1507,102816082665626),(1508,1134992874514653275),(1509,123159598211216),(1510,9150566928848098377817),(1511,833266548525547670),(1512,8264979100320718872634),(1513,788217355763310608),(1514,68915745429565822809120915),(1515,824256600088952967),(1516,1585320401054203921),(1517,1135026963334570077),(1518,1116971880478941265),(1519,9298248963432396005392),(1520,1139547611231781052),(1521,8670987648018593210506),(1522,1058470170803527855),(1523,995413179554291858),(1524,123709286932626),(1525,98967791845406),(1526,76473265980763713637466300),(1527,129207784300717),(1528,134702725243019),(1529,9298212982471314383049),(1530,1139547606466412574),(1531,1121523865061089449),(1532,12080889886),(1533,139104597401788),(1534,1139544860908757149),(1535,616563056379595224031394545810),(1536,8043492053604476100638),(1537,1094503917571219657),(1538,4929207435328739419845347970695198),(1539,2776773570728467866103904227680831840124452894),(1540,1121523315976249510),(1541,337600488052881169091927446378093005226014),(1544,8670780456595935707166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088310,get4 s2088310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee45d185a315e5 0xa8c4a182390776 0x1a42b987d11816 0xef4002845e9817) (w 0xeec22c86e4981b 0xebc1f58c0c981f 0x2c1c22d86e49827 0x303c60983a30772)) (q (w 0x1a460585ff1466 0x15cc3ed87d10b6e 0x116c1f786e4960f 0x2bfa15fc2bf1817) (w 0xedc1dc82bf0b96 0x130c2de87db074a 0xef260ac573160e 0x80260bc0050a92))) (q (q (w 0x186c60b86e50c96 0x16f41f784530bf2 0x2c1c2618c15075e 0x305e2b987d10fb6) (w 0x30662b9864b1745 0x168c2c981fb0f8d 0x11442fc861b1832 0x305c1f88003077a)) (q (w 0x2c1c2618c15075e 0x2c1e2b987db0fa2 0x11442fc861b1809 0x2b54602c5731466) (w 0x1f6c3e88003077a 0x2bfa56acb0707da 0xeec6078c050e5e 0xfb42b987db0fa2)))) (q (q (q (w 0x177c1f6472f960e 0x1f4456a872f15e6 0x1f1a397cb070ae6 0x15cc58385c50482) (w 0x2e432984fc95ab 0x116c2fc85ff15fe 0x3016257881088b7 0x1f2260ac5cb07d9)) (q (w 0x1ddc257881105da 0x2f457c80b10226 0x305457f87490876 0x1b9422d82db0c02) (w 0xf5c03c87d315aa 0xe941e983b70772 0x1f8c58383ed0e5e 0x116e2b987db0fa2))) (q (q (w 0x964397caeb1745 0xee415f83ed0b8a 0x184c2b983a307a6 0x10ca3a4c45b0c2a) (w 0x2bcc26183ed0b4e 0x303c3a483af1826 0x184c2b987db0fa2 0x301a219c45b0c2a)) (q (w 0x2e8c2d385930066 0x116c2b983ed04b2 0xcc15586e48e93 0xaba408c5930aaa) (w 0x100c5884ad585e2 0xebc261874907fe 0x185430987db0fa2 0x2042201c57308b6))))) (q (q (q (q (w 0x1cbc2b981e717de 0x17fc20183d30b4a 0x116c2b986150866 0x17ec14f84568807) (w 0xfc2397c5730867 0x12460984f70752 0x1d262b985f9177e 0x2e8c3a482a908ad)) (q (w 0xcc57985a70e5e 0x2f437283b9171e 0x100c2fc85fb181e 0x116c2b987db0fa2) (w 0x12642d283bc8773 0x1f442fc8bff0c82 0x130c00580030fb6 0xee411d85c507de))) (q (q (w 0x191a201c57308b6 0xb962d2807905ca 0x100c30983af07a6 0x2bbc5d1823b0986) (w 0xee43ed87d1053e 0x2e8a201c57308b6 0xebc1e98aeb04be 0xabc56685bd0986)) (q (w 0x1f6c3e886130c2a 0xee400580030ae6 0x100c22b840308b6 0xafa201c45b0ae6) (w 0x171426183af076e 0xee400187db0fa2 0x15cc2018a330bfe 0x169c10d8592857f)))) (q (q (q (w 0x185415f823b1746 0x116c1dc84030bf6 0x16841d742bf8ae6 0xa7c51983b98b9a) (w 0x8ec1f6820b1746 0x1f4400180690482 0x15cc2cc82210fb6 0x1b9211dc2bf1226)) (q (w 0x17ec12280bd040e 0x100e30a8b670bf2 0xa8c37282070489 0x116e2fc85fb017a) (w 0x2e8c22d861b0771 0x8843ed87d104b2 0xafc48985730b32 0x25940b2472f8476))) (q (q (w 0x48c27f85050f3a 0x1f323a4c4eb09ca 0xbec08887d7038e 0x18cc31a84a10952) (w 0x1ddc3a486eb1216 0x2ec3ea87d3180a 0x24dc3728c0b08b2 0xbb43e487c7040e)) (q (w 0x2bfc3f2843b15f2 0xb4c16782d50c32 0x1f8c300861b0592 0x1f440f6840308b6) (w 0x166c2b985990fb6 0xf9411d82bf1226 0x884608872f07da 0xafc48985730b32)))))) (q (q (q (q (q (w 0x100e2b98a290477 0x1b9402e806702d1 0x2a7c3ce8b9d040e 0x1f2c22884530faa) (w 0xa8c16282c70bf2 0x27b4519861b053e 0x168432583b91746 0x1f6c3e884030fca)) (q (w 0xafc48985990442 0x171c2e283e50986 0x1762b9823b0b7a 0xee45d182a51465) (w 0x8843ed87d10c96 0x16f415f89130b32 0x17602e85730476 0x8ee43484af0f01))) (q (q (w 0xa9642784af0efd 0xafe25484af0f19 0xafc3cc84ab119d 0x229c25a8788857f) (w 0xbaa15fc2bf1166 0x25a432644038592 0x1e5c25588cc88b7 0xbac05a82b48e5f)) (q (w 0x103c039474985e2 0x5940b5865f00b2 0x287c4fe85f09023 0x6243f349658886) (w 0x2a7e15083408fcf 0x2b362508647057d 0x24fc3a781ab0fad 0x8e0118046927f)))) (q (q (q (w 0xeba577c0c5022d 0x68c4bd4b078c46 0xdd432f497b869a 0xf7c1f18116973b) (w 0xea426d45b18b62 0x15e2605c3a3180f 0xe5457c4579872e 0xd6e24a835a95f3)) (q (w 0x170a07ec0fd1725 0x6f44eb4495927e 0xe61098038837b 0x2c12109c3950e35) (w 0x443e245c38c2e 0x1f1607f8bd68e37 0x1cca2bfc5830afd 0xe9c25e4733872a))) (q (q (w 0x24fe1ca8bfe897b 0x2bfa1dcc5870771 0xe3422649d793ca 0x1a3e002868e889b) (w 0x23a243c39d090d 0xfc2046c08d0006 0x23e2dd85bd00d2 0x297238dc1f30e35)) (q (w 0x2c5bd42ad855a 0x121e1d1848693cb 0x2522030c1a900c1 0x18b42fd494990c2) (w 0x80c304462d9466 0x2bfe1aa844894bb 0x24be51b8603125d 0x244c2b98ac70779))))) (q (q (q (q (w 0x2c160018b28958f 0x1d32594c4290ee5 0x3dc5404b7b8852 0x2f5e1ff83f09727) (w 0x23a5ffcc070871 0x303e1d58c078b0e 0x157c3eb4c118b06 0x3dc15582f29827)) (q (w 0x2e4e5c98010982b 0x91260bc9791041 0x30662de85bb00d2 0x75a0d7c1af06d1) (w 0x190a1b4cb950406 0xb241764c1b85a6 0xd444104c1d8c86 0x30860088b7e983f))) (q (q (w 0x1c00680110e09 0x2ec42cc4c2391be 0x22dc50f88a69763 0x180c45a4c25919a) (w 0x2c2c4404c279162 0x27ec4bc864e9853 0x30ae059834092f3 0x2ea2123c2470681)) (q (w 0x7fc2ba4c2d8552 0x30be15484a50c5a 0x30c62eb8a410e25 0x30ce08f850d1679) (w 0x1c006801103b9 0xa6c38d4c358b06 0x30e600881d6986f 0x30ee3df850d1185)))) (q (q (q (w 0x52261ec603109d 0x30fe5b4834300ce 0x20fa620c0d7143d 0xaa419f42a5854a) (w 0x129401782ec9887 0x17c3724c458552 0x2906520865a988f 0x287a624c347067d)) (q (w 0xd945d14c4b895e 0xeec2cb4c4d8596 0xa41784c4f8aea 0xf643234c518056) (w 0x80c13743d987b6 0x314e05982ec87b7 0x24c2623c029188d 0x8141754c55944a))) (q (q (w 0xbc40ff8c3698af 0x25a44104c5985da 0x139c592864e92d3 0xd5c1438ba2964b) (w 0x1743ef4c5b86b2 0x2ec262fc7e118bb 0xa4c16f4c61840a 0x116e22d85ec98c7)) (q (w 0x31965db82231869 0x319e18483111869 0x1912634c3610681 0x25bc4104c6b8646) (w 0x1dea637c38118db 0x1c3c8800d0022 0x128c4bf477b8f22 0x34003870c98e3))))))) (q (q (q (q (q (q (w 0xbc2639c8d70022 0x2da263ac30f03f2 0x1c0ec4c778466 0x30d43164c798022) (w 0x31f608e87b098f7 0xd263fc171127a 0xcac3424c8184fe 0x190a642c5ed1907)) (q (w 0x4b463e4c878c22 0x32261ae833e98fb 0x322e07280d50f11 0x340088007100d) (w 0x59402c8072991b 0x4b43ce4c8f82d6 0x47c3d34c918246 0x1f2c06b88589927))) (q (q (w 0x35c41f4c958f02 0x1d92645cc8b0efe 0x5264bc191032a 0x231c6464c99801a) (w 0x4400386f4991b 0xe1264dc8d5001a 0x442d74c9d86d6 0x3c00981508b5f)) (q (w 0x328607282e0993f 0x3ca651c11d0fcd 0x8e45e14ca58546 0xbe40c9837e9787) (w 0xccc02a81d0994f 0x30ac0eb4ca98662 0xbb401782d317e2 0x2fc616482cf05d6)))) (q (q (q (w 0x1892615c5c71375 0x110c5c4447988f2 0x17bc271864e9713 0x1abc38e89a10666) (w 0x1a6c38a829689c7 0x93c1fd81d183a2 0xccc198864f00aa 0x1c944fa866f0e7a)) (q (w 0x93e1a785ed08b6 0xa6430586a10e51 0x25c0234297857a 0x1614320409787ba) (w 0x64c3ee42998b12 0xe844eb42bd8f26 0x25e2305c397072a 0x17f234dc3550a1a))) (q (q (w 0x7b452a46a18552 0x25e654984e88e2b 0x2c2252ac911115d 0x1e2445388b3057e) (w 0x2c2628786ce9527 0x1ffa177c30305dd 0x1b42655c27304f2 0x1712656c5110a1e)) (q (w 0x12cc55e4caf87de 0x2c262888b08957b 0x2bca658c5e70e91 0x7da659c59107a2) (w 0x2e3400f8ca903be 0x1ab40a68c630526 0x22c46138b7083bf 0x25be4b7837c96e3))))) (q (q (q (q (w 0xef20fbc69503ed 0x1a5603c8599171e 0x32a6452812d0fa5 0x155265ac5731159) (w 0x27d403b4cb78436 0x12c425985050a22 0xdfc51f84490d72 0x22bc65a85fa80ef)) (q (w 0x32ee2cf86429973 0x19241bb82d31971 0x66c1c04cbd84ae 0xd3c19886ad0d72) (w 0x26644a34cbf90e2 0x1ab435c88ad1976 0x20fc45882930662 0x1912660c871069e))) (q (q (w 0x32f46604cc389aa 0x95c1bb82d30596 0xdde11788590c92 0x384170801d02e5) (w 0x5343568335166a 0x12cc35c8cad0d02 0x26644c2837f0892 0x1ff445488831166)) (q (w 0x21c40cd834f107e 0x15cc0fd8c08997b 0x18543ff88ad1813 0x8bc65c8601197a) (w 0x32fa65ec8af046a 0x20fc65e88b10526 0x61c0b24cbd845e 0x1ae4273837f09fe)))) (q (q (q (w 0x1ebc35986ad0dda 0x2ec096869b066a 0xd3c2a18be9114a 0x22ac456839b0876) (w 0x2664457822f0c92 0x21c430a861b05aa 0x18b265fc6010fa6 0x1ffc45685731812)) (q (w 0x32e411a8649197e 0x22bc3e98cbd114e 0x15bc2cd85929973 0x7d45b88c270c6a) (w 0xbd418c8b8d1166 0x19ac48586491982 0x329c3c486b10656 0xa4c19886ad0d72))) (q (q (w 0x20fc438834f1162 0x22cc2b78b70997f 0x330411583210b26 0x1ac4195864903f6) (w 0x1ab435c8ca70f12 0xd3c45882930662 0x1ffa660c83f10e2 0x189265fccc1197e)) (q (w 0x2bcc04783a9138e 0x1b3c1e088850a86 0x119c2e383fb0e0e 0x1934327856f03aa) (w 0x32fc30085ed0bde 0x1ab4195873d115a 0x22c414983310d62 0x220c65e88a71972)))))) (q (q (q (q (q (w 0xd3c324883f1152 0x8d411787d310e2 0x9d43ff43fb915e 0xfea312c27b08cf) (w 0x251a1bbc85906ee 0x180432687470d86 0x26ec2b985c70bf6 0x266445683fb869e)) (q (w 0x173c3ff4cb990e2 0x15cc60484570c2a 0x22bc65c88ad1376 0x75459a87088b9f) (w 0x318c1998b71003e 0x53435689f5128a 0xd3c32487fd1106 0x251a384c8b10526))) (q (q (w 0x22cc4cc87090d72 0x17c2384c83f10e2 0x2cd42b786d90896 0x7d400f80db0b26) (w 0x27d416e8c630666 0x141435c814d0d5a 0x66c28d837f0a1e 0xb762cf8293069e)) (q (w 0x1804579856f049d 0x229c5af8af7097a 0x22ac441859f05ba 0x22bc32488850ffa) (w 0x77a127c8b10526 0x15433286970d32 0x77e12788ac80ab 0x93e2e683eb0b81)))) (q (q (q (w 0x191c2828711114a 0x2214455859f0a36 0x191a16ec34f0336 0xb7445384d5138e) (w 0x77c17a82f90f12 0x22bc43888ad0e12 0x173c3e981df907e 0x61216ec85906ee)) (q (w 0x11241fd818704da 0x1405b85051762 0x180422f80bb114e 0x28cc2ff8547114a) (w 0x22b42b9854b0bf6 0x1c2c3234377869e 0x22b42b989c707f7 0x22141bb82f51332))) (q (q (w 0x7c02a437790e2 0x2e3419983310142 0x1ae40a686ad18c6 0x146a00fc29306fe) (w 0x151c45288a70a0a 0x220c00f89990a96 0x21c41a7883f0ffa 0x112e140876080ab)) (q (w 0x151c45385cf8356 0x22c445680550d2f 0x15643888af06ee 0xdde07481330309) (w 0x1a662ff8a3308bd 0x2162384c4290ec1 0x22b202ac2dd00aa 0xd3c45285050a36))))) (q (q (q (q (w 0x15613f805485bb 0x2c9228dcaa31415 0x5d2592c9a1137a 0xc5c322497792ee) (w 0xc5c0d74b718c2a 0xc5e2a388a6835f 0x1b4265cc0850ec1 0x144428783cf166a)) (q (w 0x15742af809301c2 0x1d8403d842912be 0x220c0df81bb114e 0x19d441f87fd1152) (w 0xe0436086fd0d7e 0x4743d78871069e 0xb0c1eb8aee8377 0x1ffc3858913158e))) (q (q (w 0x15cc13a827b0bbe 0x6ec45688af1376 0x1ebc198822f110a 0x1ae43568333023a) (w 0xa3c438834f0702 0xf3e17c82de8377 0x5340dd87891916 0xa3c41f83810d72)) (q (w 0x112a0ddc871069e 0x21c40dd8cbd832e 0x77a0ddc85900aa 0x1ab419881bb045e) (w 0xa3c65e83810d72 0x2164438834f00aa 0x1ae41c041bb8fa6 0x32f6070866083bf)))) (q (q (q (w 0x19441178c2b115d 0x1aec35689a10662 0x22b44cc837f0d72 0x1414438834f05ba) (w 0xa3c18b854b114a 0xb742e7887085bb 0xc5c42c80550376 0x1a5c00f42dd8376)) (q (w 0xb0c4568cbb1332 0xb7445882b10592 0x15441f87fd1106 0x6ec42c8871069e) (w 0x6c1e386c6803f 0xfe4025846f013e 0x5bc2ad855d0c9e 0x1cf40ac815702e2))) (q (q (w 0x1ab433e866d0dfa 0x47428a83330d66 0x9fc00f401b86a2 0xdc41b987fe803f) (w 0x1562e588ae8097 0x25b41c1409f8cb6 0x6ee3008a0c82af 0x9d43ff8619013d)) (q (w 0x7c45a827b0096 0xfe6373876085bb 0x44408680251429 0xfe2237c2cb05a2) (w 0xe0435c86810502 0x1ebc438811d069a 0xb7642c87d305ba 0x1ffa1fcc4ed0bf9)))))))) (q (q (q (q (q (q (q (w 0x1ffa2e7c61904f6 0x2b8a025c04b1582 0x2c2c457467d8a0e 0x9d434bc27b0ffe) (w 0x11a6234860c92db 0x22d2306ca550d2d 0x22c234bc01f12da 0x20fc42c829305ba)) (q (w 0x11941fa86c685bb 0x36c070805307eb 0x2bf4273855b0aba 0x1bb437e8901127a) (w 0x4b419986b30cda 0x14dc45283c1114e 0x22a4441852d0a72 0x1f4c44287fd1156))) (q (q (w 0x47450346c789fe 0x281e535870092db 0x1ebc4b6838110e1 0x1b1e3e9883f0d8e) (w 0x36c070805107e9 0x2bf4273855b0aba 0x1bf40b78171066e 0x1b0434086ad12e2)) (q (w 0x2bf21fac12d0d72 0x144029833712ea 0x5c406d80e10cc2 0x12da028c12d02de) (w 0x1bdc273855b0882 0x1443418681137a 0x78436689ad1162 0xbec17b84d70cce)))) (q (q (q (w 0x22a444182f51332 0xf04082883f0ffa 0xfd41c18871025a 0x14dc45283c1114e) (w 0xd243d7852d0a72 0x220c363834b069a 0x22143fe88ab1152 0x13fc3e98871107e)) (q (w 0x229c1fa838280a3 0x14e429b88a50782 0x22ac45488830a5a 0xbe427f88850ffa) (w 0x47439d8ca280a7 0x1e2402987af069a 0x216416e869700a2 0x21c400f88b5107e))) (q (q (w 0x9e402540518fa6 0x216414988b104e6 0x14dc0cb8761107e 0x7c45a818d0f5e) (w 0x1f4c028819b114e 0x1ae41be404b90e2 0x4b402583330d5a 0x66c4538543114a)) (q (w 0x216443887d300a2 0x1874216856c8097 0xbd44cc8cc309aa 0x197a029c8851156) (w 0x12c1a3805580aa 0x1d843d7853700a6 0x65c0c688a70f12 0x1440c3819b0326))))) (q (q (q (q (w 0x21c400f88b50fa6 0x7c30688b48097 0x14e0d5831680a3 0x25ea070c601145d) (w 0xf9c22642dd8a0e 0x157423283c70522 0x19f451d833309d2 0x29b445385071692)) (q (w 0x1bf42a58547114a 0x1ae436086ad12e2 0x12c41f88a90702 0x216402887af069a) (w 0x68c18b429190e2 0x1ebc02588710522 0x184432e405180a2 0x25ec14087088523))) (q (q (w 0x1ae43568a3a862f 0x55e21481568693 0x266422583c780a6 0x229c02884ff10e2) (w 0xf1a1fac04b0a8e 0x1ffc3b0861f0d92 0x16a413a827b0502 0x13fc44288ab0a72)) (q (w 0xf1c18b87ae878f 0x151c45383f509fe 0x2164438804b00a2 0x7e13f801f116a) (w 0x1574380868b0dcd 0x1463008bfa8097 0x24742e384231621 0x191c30084a10c9a)))) (q (q (q (w 0xc5e45689c71976 0x208a06dc0db1979 0x1c2c57b401f803e 0x17b423485f0878f) (w 0x19a4348872903aa 0x15cc18643f58cce 0x17ec0dd85928883 0x2a1c51e41bb8ae6)) (q (w 0x113664587d28897 0x11a6282812d1649 0x7c45682050375 0x15cc34a89d08377) (w 0x254411788ad040a 0x1af448581bb051e 0x229c1a7819b06fe 0x22cc457801f10b2))) (q (q (w 0xb0c5f787fe8377 0x8145be857305e6 0x1843c480ef115a 0x7c4538859069e) (w 0x31d44538505115e 0x1414030878901de 0x6ec3e9854b114a 0x22cc42c834f114e)) (q (w 0x6ee45a8823003e 0x12cc584870703a9 0x66c2248a3f00ee 0xafc0d48a3e80ef) (w 0x12de45988a70f12 0x1ebc304808506ed 0x14c0d182050ec2 0x141422488ad030e)))))) (q (q (q (q (q (w 0x7c077854b114a 0xd3c45880770fa6 0x220c4548859114e 0x22c461384b71046) (w 0x216445a834f0376 0x15cc5d840779166 0x2df445780f10377 0xbd400f88ad040a)) (q (w 0x208c45983030f12 0x2df445644b780ee 0x1836411801f01de 0x66c1a7850518dd) (w 0x17042e3845a8ccf 0xfbc5d882410ade 0x22bc078828f16ea 0x22b41028b7d18ae))) (q (q (w 0x7c4428667114a 0x22c442c834f114e 0x1f4a333c8231166 0x12dc61386670c1a) (w 0x1dc17a83030f12 0x11a203bc8b51166 0x1ffa234c12d1312 0x170225bc3090622)) (q (w 0x199e12a860d84be 0xda2217c42f0869 0x1bf418b4435826a 0x12dc35d86c11342) (w 0xd3c45382750702 0x7c03b8859116a 0x81445643179046 0x12dc5c983690ae2)))) (q (q (q (w 0x2214455827504f6 0x1f4c457801f00ee 0x274218bc823062e 0x21c225bc075045e) (w 0x10d40c24317862e 0x10d6077808506ee 0x1e243b083131046 0x6a40d587d30f5e)) (q (w 0xc5c0c3819b0346 0x21c400f888500ee 0x12dc19a4077914e 0x119a18bc12d127a) (w 0x2a4a233c307061e 0x119c15f890d0846 0xbd4459801f0b96 0x24e41994467915e))) (q (q (w 0x1ae434086ad1202 0x196a25bc12d0702 0x173e2e583470b9e 0xa7c30c83f91149) (w 0x7c42c85cf096e 0x2f0436043f99616 0x1a4645385cf8702 0xbac2bb82671451)) (q (w 0xd1c32d82c918ae 0x2c2c27f83f90d22 0x9ec14087ff0ec2 0x22bc00f85cb04ea) (w 0x196a1fcc7d308ce 0x1ffc233c2cf0596 0x2c6a348c5cb04ea 0x17f417684ed08e6))))) (q (q (q (q (w 0x22ba34bc29f0c32 0x28a2348c27b0d22 0x15c412082050aee 0x2e4c58583690d2e) (w 0x22ac13a827b0c4a 0x1a4400f88af110a 0xfe603b887107f2 0x7c348c3090c49)) (q (w 0x128404c87ae8d2f 0x16a432284ff0a72 0x18942a9861f1616 0x7c42c88851156) (w 0xfe434b88af114e 0x259a03bc07710e2 0x1dc411409981d6 0xfe627f8a2e80ef))) (q (q (w 0x15cc2a9c29f01e5 0x18e4236859c8d2f 0xc1c655446d8c6a 0x1d844118885086a) (w 0x6ac3e987af0f12 0x61c0cd81a30352 0x21c4453801f00ee 0xb1416582ea80ef)) (q (w 0xa7c5d48c56886b 0x15cc55d8bef0ffe 0xbcc2b880fc8b3b 0x138c18b828f0fa6) (w 0x1aec00f820510b2 0x229435c86ad0d02 0x16742a188b1184e 0x22bc00f88b3116a)))) (q (q (q (w 0xd3c03b88ad0a56 0x208c4388859116a 0x151c2a18ca881fb 0x2d7c3488646862f) (w 0x221445588ad0b3e 0x208c00f80fd00ee 0x16b41d740fd915e 0xbcc1618caa89c7)) (q (w 0x208c456820516fa 0x240437380d10ec2 0x2164452801f0d02 0x151c3e9887103be) (w 0x1dc2a18859062e 0x1ebc29b8054862f 0x1dc4388859069a 0x15618b834701fa))) (q (q (w 0x208a07ec1f90e91 0x1f4c0cb87610502 0x1dc02a88710a8e 0x1de17d837e80ab) (w 0x230a18bc25b06f1 0x23ba2cec8f70a0a 0x110c2f745ad8952 0x8c611e82308d23)) (q (w 0x1c00681d705e5 0x1b1e61b81f30022 0x20b4364c41f0919 0x1c0437b868b0db6) (w 0x1c2620f848e8d9b 0x123a394c4191059 0x123239dc389071a 0xbdc1c14939882a))))))) (q (q (q (q (q (q (w 0x3944cb8ad885ef 0x25b6282864e92a3 0x29a249cc98f1271 0x15cc478497b8176) (w 0x8fc41a499791d6 0x1743ee483591e2 0x10642af405d8fbe 0x28362cf88e4938f)) (q (w 0x29563ce854b0f61 0x2a42535cbc90a2a 0xece1d984a7084e 0x2c8c2ad84a90ee1) (w 0x1efc5bd89ee884f 0x23dc59489ee94db 0x109e2138a6d0a2a 0x23524fdc44313f5))) (q (q (w 0xe9c2c2888f15e6 0x169c2cb488f8b06 0x57c0ad834094db 0x11dc1ef84da82b7) (w 0x1dfa0afc6450c86 0x1e0a543ca1b162a 0x1dda50dca1b1492 0x29262428c8b01b2)) (q (w 0x31e2549c1f915b9 0x1912560c1f3001a 0xb6a584c61f0632 0x340a44b158c22) (w 0x172c4774b1b8022 0xc3c18386c69693 0xd845f8865a9727 0x2e4e5c982ec9783)))) (q (q (q (w 0xcfa5e4c9911059 0x236c2d74247848e 0x30d456085bc9857 0x6c61b281b098df) (w 0x1d5a63cc3651305 0x1702651c77105f6 0x75c17543ef87de 0x32ae003800d1953)) (q (w 0xeac1d6853f1319 0x1dcc2828762997b 0x300660087e4997f 0xd125b7c35f16dd) (w 0xd12660c71b1582 0x2e4a58dcac11636 0x167c45e4cc5986e 0x260e1b98982998f))) (q (q (w 0x15f62c0857d0c65 0x191a664c29f0aed 0x3944204ccb8b3e 0xe442c84ccd914a) (w 0x261c6504ccf872e 0x172c1428c6e99a3 0x66c668838299a7 0x31140ee869899a3)) (q (w 0x1bc0b34cd58552 0x2c6e38d8b1a80df 0x326600380111931 0x33061b083651981) (w 0x54266bc2c90e35 0x1ba66cc003000a 0x11c08b406f86e6 0x26b4110874899b7))))) (q (q (q (q (w 0x1c6c6554cdd8c8e 0x3141b881649957 0x32a60ed8ca899bf 0xefa670c21f05e1) (w 0xefe1f8849f0006 0x2e4a24fc3650c0d 0xdcc5f04b938552 0x15bc5dc4ce38ba6)) (q (w 0x1f242a5884099cb 0x68c0d5874c99cf 0x2904164865a99d3 0x1b9607586e499d7) (w 0x33b62ba820903b9 0x139a5c9c6071725 0x296a1e2c4e9078a 0x18543224cef8642))) (q (q (w 0x30d44df4cf18632 0x33d61af87fe99e7 0x152c560800d19e5 0x1c008870299e7) (w 0xdc44a44cf7801a 0x31c0884cf986e6 0x110c2f84cfb899e 0x87c1064cfd8526)) (q (w 0x23c428288be841b 0x16f412b8c18843f 0x33fe30a8cba9833 0x452680c1310cc9) (w 0x16f2670c30f19c2 0x4bc6804d0384c6 0x2ee60fa8bb89a03 0x2c42682c18f0f51)))) (q (q (q (w 0x9545604d078baa 0x1a62685c2271a13 0x1d32686c71b0022 0x43a687c18f0332) (w 0x1c6c34c4d11805e 0x152c2a68d0c9a27 0xb1416985fa9a1b 0x343661a8d0c9a2b)) (q (w 0x1ffa63dc71b18f5 0xc523ffcb1b0a92 0x44655431586ae 0x2db43a7435783e6) (w 0x15cc68a4b6d9a1e 0x345e0c78aa09957 0x30d44df8c0f1581 0x34660c587b2981f))) (q (q (w 0xbac37480eb03ad 0x26c40a44d1b85da 0x57c32e4d1d8682 0x66c0ca87829a3f) (w 0x66c0d487769a43 0x4461a8d129a47 0x3400388029a27 0x1d2a692c8bb0022)) (q (w 0x15742148771096a 0xc245524d278ab6 0x34ae3b48c989a53 0x12d63cd84b511ed) (w 0x2ca2696c5150f7d 0x34be2af855b0a0a 0x34c669385050969 0x34ba696cd2d11ed)))))) (q (q (q (q (q (w 0x69c3bb4d2f9a62 0x6543a54d318332 0x1e4a698cd310e9e 0x31ec2d74d338956) (w 0x22cc613864e8b5f 0x1c6c4dc464f916a 0x287c4c889009a6b 0x34e61ac86069a6f)) (q (w 0x2f6269dc02914e5 0x349c6978cbf179a 0x21ac09688c4979b 0x34be203853c9a4f) (w 0x34f607c80ff03b9 0x1fee38d80070ff5 0x340f980071871 0x34fe16482b49873))) (q (q (w 0x30da5e8cbd110b5 0x26a417682f10436 0xc2c3fd4d4186ba 0x1da40de8c988617) (w 0x216a3fdc1991a1e 0x2a0264cc7a7023e 0x24043d84a8181d6 0x1edc67b4d0f9542)) (q (w 0x2ca428a8b7a99ef 0x351637b8bcc9a87 0x311a04bc021012d 0xb64524417d82fa) (w 0x311e1b38cf89493 0xdda5f9c3a717e5 0x19245354377835a 0x1361d5804c94d7)))) (q (q (q (w 0x11ba60ec3091839 0x7b4618446f83d2 0x33761888cdc9863 0x30ba00dc18f0035) (w 0x15cc2fc4c2f83d2 0x5f6059817c99f3 0x3372026c39f0099 0x68c5674cdd83d2)) (q (w 0x3ec07b81d8959f 0x352612c8ac09a8f 0x32726a5c1230731 0xc2c6a04305860a) (w 0xb6a185c35d1352 0xe542fc4c9d8a46 0x353611d88589a83 0x353e42d850d0f4d))) (q (q (w 0x2ec26a8c73b1105 0x1c006801103ae 0x355661a8d5383e6 0x355e45784af0f29) (w 0x16241d68c9d1319 0x2164254885c993b 0x356605a810090b3 0x1daa6adc9a11641)) (q (w 0x34643eb4d5d80f6 0x22d268ccb6d0eca 0x156a6afc8d10952 0x5cc6094d618a0a) (w 0x1cdc39a868b0dfa 0x304e28288bc8e6b 0x358e3f2807b0ee5 0xcca07ec1e901f9))))) (q (q (q (q (w 0x359e1a88d65823a 0x21a260fc50d183d 0x31f43ea485990b2 0x8cc5604d699922) (w 0x348469187cc9ad7 0x35b60d3875a9a47 0x2f4e5d581ab17a5 0x29861548a6114e5)) (q (w 0x182c0ee8c2d1951 0x35c628386de9adf 0x1b9204cc0f50131 0x4dc38146e581de) (w 0xc0c3cb4d73827e 0x35b66b687829aeb 0x32ba682cd050f99 0x11442fe4caf8482))) (q (q (w 0x8fc15383449aef 0x68c0cd879c9af3 0x1f72682cd051af7 0x4326bec8790336) (w 0x19a250ac111142a 0xaac3aa46698696 0x4fc0a087048eab 0x156c26886f69aff)) (q (w 0xe4c0ed44d18886 0x35e411f83450b8a 0xc0618083829af3 0xfc24d5c9ab075d) (w 0x320443c4d818802 0x28063018a009b07 0x2a3a05ec0bd15c9 0xf5c0894a8f8592)))) (q (q (q (w 0xd543dc4ae587a6 0x35163408d449b0b 0x361e44085150f51 0x362605c80bb0bfd) (w 0x362e0d581a90e95 0x1d6a6c6c9ed0a79 0x33a667487a90342 0x11a6357834f08d1)) (q (w 0x1acc1bf892b0665 0x28745c1492b8d82 0x9bc1118d6a943b 0x363e11e83449ad7) (w 0x179230bc6171aed 0x28ea6bbc5850b0e 0xbd4631471f8e3e 0x1136524844c9b23))) (q (q (w 0x11261aa86030891 0x2dda6c9c59f0e15 0x36561cb83950026 0x43c08a82cd019d) (w 0x36662e5808e9b2f 0x1d326cdca1b1071 0x6343a64d9d80f6 0x4b42734d9f832e)) (q (w 0x368e1a780609b43 0xd2697cbcb1a5d 0x325c3eb4da584ea 0xd2698cd310f1a) (w 0x66c43d4da78502 0x6ac4394da99196 0x1b0c2954dab8ec6 0x1f540c687b09b5b))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c0c487cc9b5f 0x64c3ba41898f52 0x48c1a889789b63 0x2e065c0887292f3) (w 0x23f26d9c2fd1245 0x301a653cca701aa 0x26245924c078b06 0xe8c1d2853c9313)) (q (w 0x36de30a8af69b6b 0x362c3c681a50ec9 0x1d8c1a785ce9b17 0x1b9a2e7c8b710e6) (w 0x232c3b684690d06 0x173c02e887b025a 0x15142a684ff092a 0x10346c644699b4e))) (q (q (w 0x2c722e7c09b0ae6 0x36363eb874f0852 0x1ae435d86ad1311 0x13fc6c6812d0a56) (w 0x10a40254989869e 0xa241428d248097 0x66c14089888513 0x232401a8879117a)) (q (w 0x153423485cf0fba 0xa2c3ab44698a8a 0x101c2068a4e9313 0x11a664084689b1b) (w 0x23aa6dcc5ab17ed 0x11a42a288f10b9e 0x1e8605a87a088d3 0x36c218ec31d14b5)))) (q (q (q (w 0x6343eb4a5b831a 0x341668288750f66 0x12c6d8c2810ed9 0x17401a812d1b77) (w 0x13fc2a2854d1196 0x36fe6d384949b7b 0x36f46e0c54d0a8a 0x131c29f4dbd917e)) (q (w 0x370e04d8573081a 0x23226e2c4691192 0x231c6e285390422 0x37166de84690a8a) (w 0x281a413c3a3104d 0x185c2ae8347051e 0x293c29f842317da 0x209c27f85cb1b1a))) (q (q (w 0x15446e18c910aa2 0x32f42a688bd08d2 0x281e2a884691b86 0x9ec61a861915ad) (w 0x172c047803504ea 0x371e30c8c3495af 0x3714503853b15ad 0x281e6e084691b7a)) (q (w 0x2b5e6c58d6d10e9 0x126e24d87a112b5 0x1c6a3d0c61115ed 0x17ec5c382c304b6) (w 0x26b43d08575098e 0x15143088a7b0532 0x35b62d485388f43 0x184432082990f42))))) (q (q (q (q (w 0xefa3d0c469140e 0x31bc4f984010426 0x370c2e58be108ce 0x29ec14c89ad104e) (w 0x1e846b685450c22 0x26b414c86410936 0x11a41978a070c22 0x194c2fe42139902)) (q (w 0xa1c1418dc6877f 0x126e2e5808f0cb6 0x126a199cc910665 0x363224dc36f0a76) (w 0xe0a3d0c8271b86 0x32045034d6d950e 0x36f61458d30940f 0x15d44dc82c514a1))) (q (q (w 0x18445c3832f1622 0x14fc206840708d2 0x84c50384c108ee 0x235c29c49b99902) (w 0x281c26284691372 0x12442fe49b98426 0x16ec4f98c35058a 0x100430889530b56)) (q (w 0x14fc5c38407081a 0x11a430884c108ee 0x27ce4dc8213140e 0x27cc29d8c070a71) (w 0x84c50384c51372 0x151429e421388d2 0x225a1cfc39f0742 0xe7c32984698b76)))) (q (q (q (w 0xe5c1ca83930bf2 0x1e72109c213073f 0x62452d8777033a 0x676181878a8313) (w 0x1c6a262c11f0fcd 0x290a4dcc2a30466 0x84c43249f38462 0xd0c4dc8340940f)) (q (w 0x212c17d81569373 0x21ec46588ef0eda 0x31920abc54509fe 0x30b46b78715047a) (w 0xbcc25280f901ea 0x55c15482050f8a 0x35dc2ed4157940e 0x151469781570bb7))) (q (q (w 0xa0424a41578502 0x15142a681571487 0x3fc5394157806a 0x4e40ec4a5b8412) (w 0x34be621881b00ca 0x55e640815711c9 0x29b26b7c13903b9 0x81c2cc4a6d83f6)) (q (w 0x76419f4dc18776 0x8c44f989430272 0x4ee09d8d6e93e7 0xaa463381ff05d5) (w 0x371652d8d2e9adf 0x218a6e3c23d03b1 0x84c0ab85450b9e 0x103420089b68b9f)))))) (q (q (q (q (q (w 0x9d413d871a9b93 0x11f42fe82a31b97 0x372429e8c0708e6 0xd42e781570a8a) (w 0x11cc23e86a082af 0x20a453d8c6a8a7b 0x1d6223ec47308fa 0x370c43145cf80f6)) (q (w 0x281c2a28c6b82ae 0x369c3ac4dcd8426 0x1bf42ae84291b9f 0x66c42e83830d82) (w 0x214c17d854d0f96 0x2174434883709fe 0x37326e8c2130a8a 0x281c0ab8dd10936))) (q (q (w 0x126c22088628937 0x126e0ab8213140e 0x20bc3dd811f1b75 0x13fc02e88cb105f) (w 0x15142a68d050a9a 0x10a414487629b77 0x11b42ae82b90513 0x1b04393890b0dfa)) (q (w 0x12c41c186cf0d7a 0x1794486859b0966 0x13fc1f98407081a 0x15721f9c8b9110e) (w 0x22dc36086fd0512 0x14fc30b83830546 0x21cc45b82fb07e6 0x15346828dbb1186)))) (q (q (q (w 0x55c32485e709fe 0xa2642585450936 0xfce0ab85451b85 0x11b63ce819f0e9d) (w 0x172c52782811795 0x209c3d0853f006a 0xa241f98157197a 0x168462742898a8a)) (q (w 0xd9c4f982071b82 0x26a429c88e5006a 0x55c144849b06ce 0xd42e589b687e7) (w 0x14ec1f9825307e2 0x55c144849b06ce 0x10342dd42539902 0xa26263853f0802))) (q (q (w 0xfce65285b508cd 0x34d223ec47708f9 0x29b401a44b1986a 0x124424b85f90aea) (w 0xd841b287ff14f6 0x1844242847d170e 0x11f62a28cbd0a9a 0x2c6c1b2825f17c1)) (q (w 0x11f42648b0914f6 0x126c2a2854d197a 0x11f60ab82530c22 0xce453d849112b5) (w 0xd9420085c10ffe 0x2e1c29f865706c2 0x15342a28611090a 0x2c6c1b287128673))))) (q (q (q (q (w 0x11cc23b882914f6 0xc342c1854d0672 0x94c308849b08fa 0x2582186cc8102ae) (w 0x18441b389a90daa 0xd9c4d485390a76 0x55c24d8253061a 0x206c0328c4284a7)) (q (w 0x315c23387fe861b 0x17942d1803504ea 0x14f415484851356 0x14fc20684070a9a) (w 0x55c2a28cbd104e 0xce61298a070a7a 0xd9c69787c50069 0x55c50382a90672))) (q (q (w 0x1514635833984a6 0x84443144078426 0x84c43084070a72 0x2982108c33902ae) (w 0x1ffc69e8a7303fa 0x37242e08bc10486 0x370c29f840d0802 0x14f42428cbd0512)) (q (w 0x15140ab8253093e 0xfcc19642898a9a 0x31145398b9303fa 0x301c6978c4301fe) (w 0x844144853b06ce 0xfce12981570672 0x34bc18280ff0615 0x8fc144815b1b8a)))) (q (q (q (w 0xd7464483391a72 0x55c1f982110552 0xdec4a4415b84a6 0x338c29c86d514f2) (w 0x84643086110a76 0x35ec08f804b1b9d 0x15142a6885d0f96 0x214c50382110f4e)) (q (w 0x94c10984ff10b6 0x30d2108c15702b6 0xc341b083651ade 0x11645568a5b03ba) (w 0xbb2109c6110d42 0x127c63389ad06b6 0xaa435082130aea 0x842109c611155a))) (q (q (w 0x94c0ad82131902 0xe4c234415782ae 0xe7c0ab415b872e 0x8466cf846c82af) (w 0x84e60f8a0f0ea5 0x94e20e8413123d 0x1bdc0b884190ab9 0x13a437789710d16)) (q (w 0x3e40ec425384a6 0x2822144c2f30f8a 0x2df417982f5051e 0x2edc1764305840a) (w 0xc2e54986c7186e 0xba40ed802904dd 0xa41ed42a7854e 0xd765708a528673))))))) (q (q (q (q (q (q (w 0x1f221cfc3971a81 0x282a1edcc8b089a 0x25e21f9c3970b06 0x88c68944018a1a) (w 0x97c32086470c2a 0x101e14c8b990b52 0x101a226c991091d 0x160c1f9898114a6)) (q (w 0x14bc299852305b6 0x2602203c611073e 0x130414c86410b52 0x101e308839f080e) (w 0x22b43ee8b9f1091 0x11a642488630526 0x11b621585dd011d 0x324a23ec5690c89))) (q (q (w 0x1a0a248c16f1202 0x30fc2e2431b8636 0x1414460449b847e 0x12ce1678322893f) (w 0x3204260c2230645 0x10ac68344c7859e 0x24f447d84de8857 0xc2420186448993)) (q (w 0x2e0c47d81708a77 0x16a4093453d823a 0x1572093c6470c8a 0x5a2212c4250a06) (w 0x4740b845dd84ca 0x1b1e11180fc8c2f 0x1dba367c6fd0abd 0x100c65d47278502)))) (q (q (q (w 0x2c08044038612 0x187457b47538006 0x247e12f8b108f43 0x2cc24b0c27f1061) (w 0x10242e049798282 0x242c5aa86388813 0xbec42649a98d7a 0x27ce1838c2a9357)) (q (w 0x15b2503c23f154d 0xfc20e2c1c5088a 0x26dc6e4857f09e2 0x174c38c8bc30362) (w 0x174e28284e48aff 0x1a8238cca1f10e5 0x3fc3fa46a18876 0x180c4ca8a5881ff))) (q (q (w 0x2a9c00649959896 0x1a82504c23d178e 0x8142cc46a18c02 0x293e3018a58941f) (w 0x153a530c30705d9 0x126a536c13f028a 0x150c2a38be30462 0x29e61048ae88937)) (q (w 0x123a556c44d02e9 0x19ac4c782e31772 0x2cc613d803495d3 0x2d561d885971191) (w 0x25425c5c5ab1715 0x33ba5c9c293023a 0x131c3234b998e22 0x131e2d58bf70c82))))) (q (q (q (q (w 0x15841aec56706b9 0x138c4e644c7898e 0x2e7e3708a3689c7 0x19725dcc44309d5) (w 0x27f42474bc18596 0x1c7e38f8b8893fb 0x131e26384d519dd 0x3082541ca8309d5)) (q (w 0x9d45e1c00d000e 0xc8418c8ac0980f 0x30865db87f8983f 0x9821efc3df0c85) (w 0x167c66742618016 0x1e0c06c8838987f 0x313e5438d9a9897 0x16e02d80690821))) (q (q (w 0x282a208c0b30fe9 0x2bca635cb110b12 0x32262cf8af3999e 0x1e8657b87a118d5) (w 0x21d442e87f70f65 0x343c248885a98d7 0x172c49d8bec8923 0x16ec1ff808e9277)) (q (w 0x322e5db864497db 0x24c2649c193194d 0x163c1e883bd005a 0x14bc32982da994b) (w 0x15cc2a285430136 0x2bd62578af48ca7 0x96c68a81fb0019 0x15cc4df849b18aa)))) (q (q (q (w 0x9ba24dc23f0a86 0x29f262ac56f0d2a 0xdfc4848ca78326 0x24260c986c30d16) (w 0x19142b08ab714a5 0xb4c16285fc956f 0x340e11a8d0299c7 0x34163ba80d71029)) (q (w 0x193a683cc570069 0x1634321899912de 0x25be4388577040a 0x17142e383e51509) (w 0x464286896f0b7a 0xb141b08345116a 0x9ac5e18bb71532 0xd1c45588850436))) (q (q (w 0xcbc4d2825b047e 0x67c65c87d292df 0xb143124a85831a 0x2244b3813f068a) (w 0x1a045b587d30ae2 0x1d454283810d72 0x8fc1a3896f04de 0x25be19789a510e2)) (q (w 0x12ee17884bb0c8d 0x14641e682951489 0x18d42f685eb0a2e 0x309c4b7864f147e) (w 0x22cc44188a91162 0x268435c89f5116a 0xdf435e890b0d76 0x1ebc0cf8cb5068e)))))) (q (q (q (q (q (w 0x8fc19f835f06c2 0x1d8413f88710ade 0x1f4a14ac6250502 0x3204438819700a6) (w 0x33d2029cda70ec2 0x11fc06743cd86c6 0x7b43128034819f 0x14661658c1a8a2f)) (q (w 0x12ce32084b30c8d 0x28cc05d84f908bd 0xa8c68a83410bfe 0x97c5f08c208c9f) (w 0x141c274496f84aa 0xd8454c865a948b 0x22bc11f8a28950b 0x22141e34c1b803e))) (q (q (w 0x2c4a1e3c8b30b3e 0x22cc442863f097a 0x306c44283c707f6 0x2f8a1e3c8b30b3e) (w 0x1ce43d78a21027a 0x2684326834706aa 0x21c44cc83830d76 0x171c317805304fe)) (q (w 0x22bc00f823f0b7a 0x306c45a83c7184e 0x284c14a43c7915a 0x9fc43889990706) (w 0x7c2b7883f00a6 0x32ec45988b1184e 0x15dc3128bb71532 0x7c1e38579047e)))) (q (q (q (w 0xa542e58a84852b 0xf1c2bc8625047e 0x166c4874295803e 0x1a7c36243c78bca) (w 0x7a42e5865f1482 0x15e42bb85a312a6 0xa5614a882287f7 0xa8c4dc8be70bf9)) (q (w 0x22ba156c2ad03d2 0x1864312483f847e 0x189204fc295013e 0x208c00f809f06c2) (w 0x13d405d845e813f 0x1b2c34e44f588e6 0x7c19789a48d3b 0x340c68a83788d97))) (q (q (w 0xa541e688ad0ae6 0x1b2c00f8035013e 0x27e01a827b115e 0xf3619f823f0ae9) (w 0x1894151883f067d 0x7c14a809f006a 0x318c3188b88803f 0x1bbc35580e509e6)) (q (w 0x110c375832b131e 0xa5649a8872813f 0x13ce25184a70da1 0x18c62af899f143d) (w 0xd3450e46cb8956 0x20fe0918a449047 0x83e1378aa7041d 0x243e2e58b0b1739))))) (q (q (q (q (w 0x162a49ac6031675 0x15cc4df49998836 0x284e0c687f6934b 0xa9a47ec8fd06fd) (w 0xa9e174826f00be 0x81457c857514fd 0x8f611e823f094a 0x2b12174c62b0c8d)) (q (w 0x36bc439462b8886 0x23c428687ba943b 0x123466687d49483 0xbec4294a45946e) (w 0x47c3dd4a8590d2 0x1ec457e87a6958b 0x287414a4af98f3a 0x348443a429590b6))) (q (q (w 0x18dc2f4848a95fb 0x1f9c342890b131e 0x17a625780d512a2 0x318a21fc43f0989) (w 0x364262c48d1316 0x25da589c4af0fcf 0x137a4bbcd67023a 0x288a4c3cc63130e)) (q (w 0x53437e86b90abe 0x2acc47a4a238d52 0x123c232844e9567 0x1c44665444f891a) (w 0xbe417d879711e6 0x119644d88db05ea 0x72259dc0e5091d 0x89c4a941c98166)))) (q (q (q (w 0xbe406a89dc973b 0x266078809881ab 0x2afa5f3c6fd0ab9 0x293260dc2f90326) (w 0x2936086811107c2 0x25608980950221 0x297a613c2fb1081 0x90c5d04a5f86ce)) (q (w 0xc3c1838d249743 0x6e636d81b8996b 0x32e6072844d1059 0x191a67ac29b1b95) (w 0x2bf2687ca530b52 0x348c3c687d70326 0x3486255874a95fb 0x21c2691c00109e5))) (q (q (w 0x102238cc87d0e32 0x33d401a43ff87fe 0x1662204c2e713d2 0x1f5a4f4cbb1093a) (w 0x16ac1744c019802 0x159c21c42e98622 0xe9c1d582991aee 0x10e601a828119ea)) (q (w 0xa6c15482e90e35 0x34d62c988d485d3 0xb6a0abc54902ad 0x27b64f685f909da) (w 0x94a530c29f14c1 0x180c3484d39825a 0x1f0430b87e49a7b 0xf942004d4190d6)))))))) (q (q (q (q (q (q (q (w 0x10062de85bb045e 0x146e0f7851b123d 0x2b026b3c07b0ead 0x190a6b7c21d140a) (w 0x7fc2c68c350c2a 0xc2467f4d7b98ce 0xc5c78bbe99ff 0x12325c7c2051762)) (q (w 0x36be2558d9b81b2 0xbc26adcd5b0d05 0xac69d44098812 0x26be61a89ae9a77) (w 0xaa453282571ade 0x29fa6b7c2cb043a 0x36ee0ec81dd072a 0x206a6e1cc430392))) (q (q (w 0xaa417682f31ade 0x2eee0f68bba9adf 0x156a6e2c20700f1 0x10241754dc98952) (w 0x7f60fe83110813 0x1dc26a4c5871a91 0x26bc5604dcd80f6 0xca61678328935f)) (q (w 0x1ea43e6818b0eb5 0xea40264dcf8422 0x1b9607886e4809b 0x192a6b9c1411ae5) (w 0x55c4f64dd18472 0x2a061838a8093db 0x370a28dcc3f0a35 0x160c64e4dc3861a)))) (q (q (q (w 0x2e660f58b98993b 0x3523d0cc3f0f41 0x333c38540d58326 0x2e765ce8cd28e17) (w 0x3632025c1990095 0x7ac2714cd38746 0x32ce6678cb289c7 0x49a5e1c1f31785)) (q (w 0x63429e4127872a 0x14f617e8b12872b 0x25ba153c33d054d 0x504504496f84b6) (w 0x12162428a449413 0x334a1fdc58307f5 0x7ac26343ab8756 0x291661f8d92898f))) (q (q (w 0x5c2504c0871411 0xec42474b1391fe 0x36363558b0299a7 0x30d2398c4a90e61) (w 0x363a6c9c36506c2 0x10345f04d8f828e 0x16946c983af0cba 0x1f22206c6110b4e)) (q (w 0x25ac6e44a319462 0x374e6c9865c97c3 0x2e8a6eac1230f65 0xbca6ebcd2b00f6) (w 0x30e4003871b0202 0x30440064dd98022 0x34f43f14c0f981e 0x8bc5734d3d8faa))))) (q (q (q (q (w 0x6760ce88c295cf 0x94a417c82f117d 0x8d42614ddb823e 0x15cc60483af181e) (w 0x15246088c3f0256 0x281a095c6130c2a 0x2f8c38d8ddd944a 0x2c6439c85f506c6)) (q (w 0x185409587b910c6 0x377e2a48c11006a 0x115c38d8c651595 0x1ce453282c506c6) (w 0x1ee4431823f1632 0x283c22b4acb806a 0x2b2c67c85730932 0x152460880351bbe))) (q (q (w 0x377e547871a9597 0x378612083b91375 0x17ec6e0891303b6 0x15cc22c849908a2) (w 0x218a6f1c39f19f2 0xa8c6be8d399a72 0x379601a805d04fe 0x35f26eecddd17c5)) (q (w 0x218a6f3c8c904ee 0x37a608c812d1632 0x37ae129827f1af9 0x2cc464d8de51bd2) (w 0x28bc13a88eb0a0a 0x15246f188bd1192 0x153402e81570a8a 0xa2c3b54de5806a)))) (q (q (q (w 0x174129804b1afa 0x9ec6074ded9192 0x15240ab8b0b1bdf 0x326c1648de89be3) (w 0x23ac2828b311bda 0x22f446482751be2 0x153402e85450a92 0x244a6f4cde5006a)) (q (w 0x116424c81e51bc2 0x186c30c839b0c16 0x15cc6e085491822 0x2fbc55c8c0e8933) (w 0x2ae26f0c5731573 0x37946f485730932 0x378a24cc0350a92 0x9d46f7412b8256))) (q (q (w 0x4640968aca9bc7 0x379c28282531bb6 0x18543088c0f11d6 0x22f446482751bca) (w 0x15142a484990256 0x4ae01a854d00ba 0x36a424cc5071bb5 0x19741b8836b0f76)) (q (w 0xd7c4dc436b8c32 0x20bc08c812d10ca 0x235c45f803504a6 0x20bc13f8da8905f) (w 0x9ec639836b043e 0x4ac45f88cb1b4a 0x55c2a28549006a 0x139a095c54d00ba)))))) (q (q (q (q (q (w 0x342c2f24157901a 0xdae26185cd17da 0x20360c381650311 0x20be4df8a210685) (w 0x23dc3cd86b510a1 0x1640b546b591a2 0x21a20a5c1510296 0x139246bc7810606)) (q (w 0x9cc01a4acb92e2 0x103c20285ba97db 0x31fc64c8170880b 0x2b7610d8adc98ff) (w 0x22a0a8c05f02a1 0x1f8a64cc0050016 0x2a1441b4a319462 0xdae1b58d98950b))) (q (q (w 0x2bb6148826315d9 0x325e64b88150ec9 0x342e30a861911ed 0x274c3d3835510d5) (w 0x2ff630c8bfc93a7 0x34620a5c14b02c9 0x2b22698cd31037a 0x35242e24ac9869e)) (q (w 0x25d419b4d498b76 0x36a6221829309d6 0x262e171898b091d 0x13fc2828a2f1101) (w 0x17c4147899a945f 0x37962f3856f0aee 0xc1c54089331951 0x379e022806a9953)))) (q (q (q (w 0x11de23b869f15bd 0x1d9202acc8100a9 0x33a43d98875033e 0x15cc5758d48833f) (w 0x33a613b849495bf 0x256a219c6150865 0x1f8a6f4c0bb0172 0xcca6f6c7770606)) (q (w 0x582199c79d069a 0x81c1374df1858e 0x1e740c48a8c9be7 0x11dc2934a8d8f9a) (w 0x260462e8df58b3e 0x2a326fbc7db0fa2 0x2a363e687770606 0x3d46fccb7d0069))) (q (q (w 0x75434e81d29bf7 0x24d427385eb014e 0x1f8c3ea84431a7a 0x74c6fd87d283a7) (w 0x25c416c82f505fe 0x1f8c410873d13ea 0xdf464087cd06aa 0x20843a386c3151a)) (q (w 0x32043e683551422 0x317c3f187e50f3a 0x14844c08b431bee 0x74e27f87db0fa2) (w 0x1f32109c2930425 0x1b0c1be82ff9902 0x13fc3f088210e8e 0x1f9462e8df50fc6))))) (q (q (q (q (w 0x1a763ed87d11302 0x1ddc0e38c5b0709 0x1f2417a8a3105fa 0x110c60241c78fc6) (w 0x1a741aa82fe9043 0x1f8c10987cb038e 0x1f2462e87e11bea 0x1f9429087d503a6)) (q (w 0x1f445a1879d1302 0x330a0e3c7dd0fb6 0x35740b841d38626 0x31f41c086b90d02) (w 0x151c43187dd0422 0x186432d834706c2 0xa0413f8c3510f2 0x56c2bb84e304ea))) (q (q (w 0x239401a85cb1b32 0x148c299852f0a6e 0x212c51388ee8427 0x97c3d0452190f6) (w 0x212a291ca390426 0xd343dd469d85f6 0x131c51c8d248fb7 0x344a51ccb091112)) (q (w 0x148c6184a8d9bce 0x33846b78cc1198a 0x5c40688ccd0232 0x159429b8c7f02e6) (w 0x15142a387d50ac2 0x347262dc5431176 0x1ac08b87410186 0xf8c4a988be98bb)))) (q (q (q (w 0x216c17a834718ba 0x1ec1ca83830702 0x1f543d88873143a 0x1ec62d86810d72) (w 0x15842b285630a5e 0x151c29b8a1d0faa 0x150c44488bb1302 0x1d8c1408824943b)) (q (w 0x43a412c543143a 0x170250ec115059a 0xf943f0822f077e 0x110c3ef8335051e) (w 0xd3419984e90876 0x1f2c3e68ae30246 0x25c435684ff0f3a 0xf0421e81748667))) (q (q (w 0x368464883e907ce 0x1eb43d38af91302 0x151c3da879f0f6e 0x1a0429b84ff0a86) (w 0xefe2a2805512e2 0x26021f2c6530425 0x150c3d6843d890e 0x151444785630a6e)) (q (w 0x13a420e8b6a95f3 0x1a0408f818d18b7 0x2be43dd4d3d92e2 0x2be629b84ff1a7a) (w 0x27e269ec4870fbd 0x96c12a806b1886 0x2a32291c1ed0a46 0x34724fccb1b0446))))))) (q (q (q (q (q (w 0x6341c14a8d8392 0xe5c6cc88969bcf 0x21ec1f284869beb 0x37de4c085630a86) (w 0xb546fdcbfb10c9 0xd3408b806b18ba 0x379c1c082f5068e 0x37f65b586810d72)) (q (w 0xd1c1a68c5d0b9d 0x1ae46f3838105ea 0x2874068816f0d02 0xd413d82751786) (w 0x47c6fa8df71bfa 0x1594299852f0a86 0x151c6e788250ac2 0x158c6d38d770a6e))) (q (q (w 0xb545fd87ba8b9f 0xbd41a3811700d6 0x28726f3c3830702 0x205429189f901a2) (w 0x150c3408af9077e 0x20942b085650a5e 0x1ea42a285471b9e 0x158c6bb87ad1302)) (q (w 0x14dc6d3874d00f6 0xefc35c8de6877f 0x159429785cf0f52 0x14dc2a38dcf0ac2) (w 0x1ae45c143bf9b4e 0x1e743e583330a47 0xb4462e45cf8f9a 0xc92035c11700d6)))) (q (q (q (w 0xb0c1738ba312de 0x88c6268a8d0446 0x365c6848b6885cf 0x88c62682e7143a) (w 0x1f4c3a785cf00d6 0x15142a38d77077e 0x158c29785370a86 0x369c41285610aca)) (q (w 0xb9e6078c7280d7 0x84a1dfc307061e 0x23408b874118ae 0x32646cb80290206) (w 0x15942b08da700d6 0x15142a385370a5e 0x25bc13a83be92df 0x32646cb80290206))) (q (q (w 0x15146d3806b011a 0x159429785370a86 0x1fda035c5470ac2 0x1f2c19983bf8d72) (w 0x2192199c79d0f9a 0x1ae41c1496f939a 0x1e9a5b4caf913f3 0x55a626c11f1922)) (q (w 0x1d64433807b0886 0xefe57c83be98bb 0x2be643788771301 0x14dc3db87ad1301) (w 0x218442b89809aef 0x365c1f1896e9b2f 0x1ac297886110ae 0x254c1ca87ba92df))))) (q (q (q (q (w 0x194c3b74d9780f6 0x55c3b684430426 0x14dc2a38c9109fe 0x39449587568ca7) (w 0x13a454a86ed01a2 0x1d341a68653083a 0x32442b184ff1b2e 0xe7429b8547104a)) (q (w 0x13a6035804307c6 0x10c27485cf0e9d 0x1ac41285370a8e 0x13a64b7854500aa) (w 0x150c2c28df51301 0x333c4c045cf8a66 0x13a42e78213111e 0x21dc6fb44e98a8a))) (q (q (w 0x35da274c4e910de 0x10c0e38af9031a 0x223a021c5371b9e 0x1ce401a45cf8a8a) (w 0x4c0a48cc1112e 0x1042e78981001e 0x10c27485370a86 0x224a0a4c54700d6)) (q (w 0x11c1168653999e 0x173c4c0422d8012 0x5260358149045a 0x8b60f281e31635) (w 0x2c6c1b28c770069 0xe9c022803f045a 0x10c2748149073a 0x151c2a1853700d6)))) (q (q (q (w 0x13d42fe8b6892df 0x4441a082f5059e 0xd8406182a10392 0x150c2a2822d12de) (w 0x20942b085650a6e 0xe742a3804309d2 0x52401f8045074e 0x40c52641c980d6)) (q (w 0x34743a08c370586 0x30c2116c1ed06c2 0x293432381031886 0xd9406783e30ac2) (w 0x2c1168b1b046e 0x14cc2b2839d007e 0x1142a185450a5e 0x13a40a483a70a6e))) (q (q (w 0x33e2a3806b0086 0xfc1ce860f0069 0x1142a18b1b06ca 0x13a40a483a70a6e) (w 0xd9603585470086 0xd945dd89c50649 0x8b458d8237019e 0x150c2a281c90016)) (w 0x1594299852f0a6e 0x151c02184e90ac2 0xf8c02283a7073a 0xfe0358149007e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,2535548817783202240660741470543901),(15,14362787926),(17,900812294585450633),(26,174),(27,37782510945687009954848800),(28,1188999232510689289),(31,76472860120859545631727647),(36,8670987639222433071242),(37,436899743470403601),(38,129208187363533),(40,139103993036917),(41,14362001441),(42,14362820694),(45,8707854109071897878667),(46,16308748318),(48,4464548965583463874585),(53,9335065932722112503944),(55,76472675437228434505547921),(59,11806461178467179749408),(60,127008761258150),(70,95668115996815),(71,1062978719844090060),(74,65288783350142316842197135),(75,114910240563337),(76,824242854582894678),(77,73450951463264434129682626),(79,859166961513258265664530341919),(82,846853145309220565352855535686),(84,8929066404872709161106),(94,116010826260627),(102,544757697290793403921059741836),(106,292764214429425678),(109,117570471175457090184601610),(112,139103993299061),(121,1139544311555596466),(126,8929061902373466005673),(127,64986847178252377344000064),(141,8296213655892576140887563882962958),(147,9187505488183814619320),(149,1990871),(157,1022419930287661190),(161,842260551895662682),(164,9335065932722649694361),(165,4462669911486872350414054800654482),(166,3383607),(168,8043618172539877081231),(171,27808651527870649867649038),(173,1933507),(175,75264635291046463315312792),(190,85222285762590),(196,864778000343957537),(206,9150566928847628410937),(207,1008911880117420065),(215,1121502422235340957),(216,1139539910891774106),(220,15237447501882203758617),(221,8966176092743229816966),(222,106115020071065),(226,564568668108990981562980049041),(227,1013431425616298014),(230,80273610948643),(232,490934143778381834),(233,1121530462734835865),(234,2900067),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,226503757889568),(240,14905419600110310195234),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,213857696276486),(254,1121499123834757255),(256,8744797146709144993927),(261,8523413684433464967302),(262,126455515504777),(263,8486322025257252274310),(264,711654512695713825),(265,139103657795805),(267,139103993274569),(271,1135035763588341853),(274,109960827576454),(276,2515266406971510306941989988876316),(280,846779546028187787),(285,9150422813659485626426),(286,73449143452635238231269527),(290,837765199746654346),(291,8633923006042299809964),(292,1053944578930204810),(293,1053944579064422538),(295,129207314784426),(297,3579082731495297900570),(304,544755278406032920444407013520),(324,532372856547274895651708911754),(326,14564114486),(328,1139547611231649980),(330,792347518684199853932508037176),(331,36272091640008663909163026),(332,16711983320),(338,9150548930945954291766),(339,58639802157850232190361751),(342,4949509651067026421044859769364655),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(347,1089973376620322962),(349,1135035764461666505),(350,1035914785914888225),(351,1117015867252736089),(365,9003105606939157643476),(366,3579078221850571399197),(370,75264155684704996470218931),(371,119858848432296),(372,76171514141193877023252652),(375,11806461196059701379097),(379,1441187618577784864),(383,10603724830),(384,1441218405574451232),(386,4685689757393953241241532473016346),(389,68915671624572380950904982),(390,1094478076094898315),(394,869297544567718041),(395,1135012671898681500),(397,1292596872448065618),(398,136903694753961),(403,1116998273120780440),(404,614092313313290003285789638808),(405,3449203),(409,344402479142056488679984622055372781518878),(412,824254950485975175),(420,11843327642267988451354),(425,129207784661197),(427,8412544060560386654376),(429,119861331779735),(430,76473745596118427521196226),(436,58639691477383589835980938),(437,9335110972568959140020),(438,139102986444973),(443,716158662683549838),(445,1121529912375042229),(458,2398342459004633096206),(460,29319808829438021958082586),(461,623996742166823858302160109778),(463,16376553667),(469,136354878693581),(473,436896997509955606),(476,8744815164959368052930),(478,117661167575174),(479,344405969034951576554541165059722317127709),(482,7017998479299053705291418459914246),(483,71334297747797115429912608),(486,8486524694388450672815),(487,11437274089915626496022),(492,136903225057464),(493,963870386419859479),(495,1121530462198112440),(498,9335147005214201716930),(502,1094504467595583690),(503,1062978719373934731),(504,119860459298954),(505,124809670983889),(506,61479310120983581664321861974965420066),(508,139104597401693),(509,9335142497214447190185),(511,129206643695786),(512,71335294344860006166781981),(513,1121523313090666662),(514,129207784546445),(515,1139547611231690973),(516,1121499123901980838),(518,42041886288398561291628534474988863675),(520,7084247865269100265536),(530,1585320401255899168),(531,871585959133831136440144814112),(533,1139547610426384589),(534,8412728724089973784721),(535,1026937277300359313),(537,1121529913650462901),(538,103916131229862),(540,136901748514995),(542,5132048863735691372400208145678530),(543,37782289539703984942719001),(544,9335174031210683621558),(546,8412728726838417309849),(547,1139547061408727245),(548,309521584070553915114117136413),(549,129757875871910),(550,1292580927314640918),(551,846853145309220564801958363154),(555,9187577560622870315190),(557,37783212025555599678210098),(558,1089990970954121427),(559,981902380739747986),(560,1089990970954113170),(562,73148535401244119391477815),(563,139104060121269),(564,4665484103398464278820578323070990),(566,8671019177616581804241),(567,57128423450335020332531856),(570,4612203985716957085783),(571,8560316192426871554242),(572,1135043461982863577),(573,455616342022563348727372857480),(574,1121530462734844065),(578,846816880043695580120248672326),(579,9335142501614104477897),(584,86446239720617418101612566),(586,1008911880251637793),(588,436899193781739549),(589,73450914551760239201837231),(591,8929205985121317691485),(594,1094477526137757862),(598,15839338695),(600,76473745663674068514472104),(601,75264192533143952200892568),(602,9298275989428407902297),(603,455617246170867498827846516767),(604,104584701379487791386869786),(605,75264192524140601371189414),(606,1135044011537137865),(607,819754099772031030),(608,864792845495992472),(609,129207784546474),(610,284752808613717738307371589654),(611,1139547610023477417),(612,309512515282083774287235506190),(614,1139539913844850889),(616,34760196396652087829258272),(617,136904835514422),(622,1589821252104241226),(623,11806479192865622130720),(625,76473229073766416872128681),(633,123314123386405015691821122),(634,121510397894811),(651,14362714198),(652,136904768463029),(653,1121529913382019245),(655,114857140314784724117061689),(656,11807033228537447759904),(657,1855518784564207633),(659,76171514204268464082493656),(660,9335079443522806939842),(661,1441220604597854240),(668,9335079443521531822237),(669,1121515066753458342),(670,36574249186331140179812377),(681,1139544311555612853),(682,8560329705972183711912),(683,139104597278925),(696,1058442130840871051),(698,15705358563),(699,16242229475),(700,16242262243),(702,206716307021912),(703,9335142501612023832749),(709,29319845736440270149992480),(718,9298276025712023183453),(726,1117021356958621783),(727,76171477247701880575164530),(728,614088687900872197106937569428),(729,55012581589788971782889498),(737,1139544312226996437),(740,247615514018863101733507317766),(743,1876193),(745,12765709902292852555850),(749,9298280538115193675984),(750,71636972226331059042861204),(756,20106906128769766346185588702034739225),(761,1040432130579177622),(770,13872496542212319518776),(771,8966176069101918019757),(772,8929061901822569136274),(773,138555110088899),(774,129206173671594),(779,10551803340134145040398),(786,117659825201238),(787,1135043461982863540),(788,1117027414004367540),(789,86744892187379471762055193),(790,9298276039463032750258),(792,284755528844466904000756973590),(805,129207784284330),(807,1094498968627798197),(809,1900739),(812,12987070831177165439005),(816,14351864145614343323654),(817,13651153631026661179442),(818,14942159955973048975366),(819,15772237997),(820,1012665177679282912195445588002),(821,3449143),(822,3514655),(823,3547451),(824,1860111448459337810),(826,3481873),(827,3547409),(828,3449113),(829,3547417),(830,12765583798204147130397),(831,3547421),(832,3383583),(836,9187573042176412975271),(837,3547423),(838,3652752582862803386374),(839,8929264565456209174663),(840,13651113095329869389874),(841,846779546028261515),(842,1040455773099180175),(843,9335147005214604058805),(844,8966135553199758000274),(845,37783211917454912755327005),(846,1053942376483528761),(847,1026942225639678146),(848,1094477526070108243),(849,36574286156372784414244886),(851,1292586425543950368),(853,3547447),(854,3383611),(855,3416379),(858,931007081019835655304376189044),(859,80273610948675),(865,3547457),(866,16711876777),(867,1089973376687399081),(868,1540279456910983183),(869,284755528844462396549617623062),(870,106690950599791403847639062),(871,1932097572362125344),(872,15052993570294320398402),(873,3383631),(874,9187505488733838868674),(875,3187027),(877,3383639),(879,284755528881373903497283764246),(880,3514711),(882,824242854582894622),(883,1288047087694594065),(884,101167352135815),(886,3514715),(889,12215001142),(890,126453636219014),(894,3514721),(895,1089951383434608754),(897,702641815480746012),(898,1116972981198831736),(900,1540278906819624975),(901,1044962122311344342),(902,128652659474566),(903,27506309415048039130251290),(904,9187505488733100589209),(905,139104597016749),(906,1116998273120706712),(907,436897544447148049),(908,846824134927031085112714854422),(909,1026919683100868776),(910,3416435),(911,287236849089221411937397956634),(912,36573216146123571549315086),(915,133052651946000),(916,10551929467863356932127),(917,122408203798455938494070850),(919,8929233021562488823895),(920,36574286124867380379582496),(921,69823509818040105039192202),(922,933474495296642634549762899982),(924,1058449279075868826),(925,188022327369750),(927,9335169523212271427798),(929,1139547609687875765),(932,8929061902373466046630),(937,963857191877664907),(938,1094498968963309715),(957,810742502202212376),(976,9335174027362124439768),(977,616563959642325039907743424544),(994,968374537145409671),(1005,1053928079074238523),(1011,284752808613717738307371589657),(1012,1040432681274515591),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,11806208973589243494429),(1020,8929070911221921120426),(1021,477896845173195353846318374943),(1023,564557181837802967308845678678),(1025,981864992377716826),(1027,1008886590141939808),(1029,1058460824954691759),(1030,544751652661596248284513599521),(1032,626464157735231702525732356240),(1034,1288047087694561297),(1035,1135006073687965820),(1037,1094478076094898330),(1040,36574286205931623916429337),(1041,2398342465051947122705),(1043,1008927827197239452),(1044,1121529911972421813),(1045,93696068076206599713513494),(1046,10551929453568162258958),(1047,8670987648018660417706),(1049,8966176086144348250251),(1050,138551015858300),(1055,12765583798203610259485),(1068,9150593984536695742522),(1095,1876182),(1103,1121529913046376658),(1131,9150422813657874776121),(1148,842273747780214938),(1149,2629919),(1150,19647258430245742634549270),(1151,157784281153568),(1152,10551947470165694996502),(1153,5801383230797183359292692140400662),(1154,238048629948448),(1155,157784281120800),(1156,1072112597870639041122626953241),(1157,3449209),(1158,71334297747781722267123744),(1159,76473229051237422410858652),(1160,1139539913106366621),(1161,1094503917638443206),(1162,13651153631026661310546),(1163,284753715345052483775252078606),(1164,1094503917571219669),(1165,36574286124865180886564896),(1166,12986944725439260139551),(1167,136904701509805),(1168,1589788262728384526),(1169,571996609764109550677930729494),(1170,9335110972568355045570),(1171,207262304370720),(1172,4464634531777360625696),(1173,1059731987518848873676346228762),(1174,194068164837408),(1175,309521584070549424160954171448),(1176,1058448728514674830),(1177,828762948495417479),(1178,37783396492986989851140125),(1179,1058439931279917086),(1180,1896063827473735702),(1181,9335110972567818141884),(1182,10551947470165694996494),(1183,75264044968212307621019794),(1184,871575682010008341325995057232),(1185,8965991420966902775942),(1186,11437526296992653131814),(1187,1441220604597854264),(1188,837768498281513018),(1189,1117027414004408500),(1190,2629947),(1191,1445688469694595114),(1192,26296202859679909463449626),(1193,139103993397456),(1194,1044962122311065775),(1195,1121523315976364207),(1196,1121523315238174873),(1197,1139547611231568050),(1198,139103993348298),(1199,2398346963154150539278),(1200,16241926258),(1201,1139513522008596634),(1202,34760233285634986286137366),(1203,963850593868234838),(1204,13688047119174080364604),(1205,2892097),(1206,14020088509750865256508),(1208,3383643),(1209,2892123),(1210,2842939),(1211,37781108803954885181751310),(1212,1058448728715944075),(1213,981904030141407387),(1214,1134987379708313724),(1215,2028448957264014187371642338213922),(1216,9335079445721964413122),(1217,139102986281117),(1218,36574286084320138514333728),(1219,309519768837001462063827255318),(1220,106115086336016),(1221,26297162157928486757777430),(1222,16980418780),(1223,3449175),(1224,2810143),(1225,26599578080260235488083990),(1226,309521584070549423609117614102),(1227,138554774413436),(1228,29319845736440270149967904),(1229,1040432131183337622),(1230,9150593984536427307062),(1231,2892119),(1232,3416445),(1233,9150593972441799458873),(1234,8966176092743498285194),(1235,14315123807345938333762),(1236,11843872659190921756728),(1237,8929043853335708835897),(1238,1139547611231617208),(1239,8965928365623847772328),(1240,103366643826827),(1241,1589806406549372957),(1242,8264983612170240573536),(1243,1062978718233223343),(1244,73450656103665879947215002),(1245,1094504467595583658),(1246,3416411),(1247,1058470171877130378),(1248,138555177115772),(1249,12765664863547799822362),(1250,1139547611231748312),(1251,1585320401054203919),(1252,16712016046),(1253,26599578080260235488075790),(1254,76473229105300411766177986),(1255,1044962120432017583),(1256,1040432130981970062),(1257,1135009371148263485),(1258,8929061886975671803965),(1259,9298276039463033012434),(1260,1135035759427330109),(1261,15503745190),(1262,2398328948755641057294),(1263,136904835317790),(1264,86441553801713007995387935),(1265,900812295659192457),(1266,8929066404873044705419),(1267,1035930179481075739),(1268,1040455769877831814),(1269,842274297670213779),(1270,134156727894237),(1271,12987052816778589241376),(1272,1135030266030686301),(1273,73146838206245638688153714),(1274,3383667),(1275,3039553),(1276,226503757856800),(1277,104576695600647841765384221),(1278,1670883296013762582),(1279,3039543),(1280,37783396492987539606962226),(1281,1121523315305160857),(1282,102816753819802),(1283,1058448728514699406),(1284,8412557569709665673355),(1285,1026944424327389378),(1286,16712024297),(1287,1040455772025577647),(1288,9298275992726473170974),(1289,11806208973589243486237),(1290,455612715245090992391564951686),(1291,1117021363333701687),(1292,8633913992245169733770),(1293,1116998270905163831),(1294,7969808679346279465096),(1295,12618090910408166268950),(1296,129207784136843),(1297,94002247481121952548454432),(1298,129207784038539),(1299,1441218405574565920),(1300,139103993348266),(1301,96216797241383),(1302,139102985822269),(1303,73753145830951484157288512),(1304,9150449851754554531870),(1305,133605831123122),(1306,139104060407989),(1307,12618090910408166268998),(1308,626472923812699174713666248794),(1309,11585073225236054728730),(1310,129757875929289),(1311,309521584070535900715876286496),(1312,1135035759427559515),(1313,1008911881392603169),(1314,1121523315976642774),(1315,1693481561116835896),(1316,711652309847171095),(1317,7084252354570109820987),(1319,113643639274792352479641625),(1320,864795044787683484),(1321,9187505493132019597506),(1322,85767947010076),(1323,27808651550416138681237526),(1324,13872496542762007986201),(1325,8966158069546815512711),(1326,73146875099735434166681735),(1327,1139513522008613021),(1328,1094475326912929942),(1329,9298280542513307254996),(1330,1094477526070542490),(1331,139104060407869),(1332,981904030141407378),(1333,702630267856855070),(1334,1008923976825790611),(1335,66497229585940075653529739),(1336,3579082729848245288992),(1337,1094477526070509718),(1338,5866758253904959512718),(1339,8296213655892576140887563882840074),(1340,1040455771018903687),(1341,136905573990569),(1342,10551929440923711389721),(1343,1094498968359362743),(1344,100617461899411),(1345,1292583126337929242),(1346,9150449853955188408377),(1347,1116992773347090489),(1348,1292566082363932698),(1349,16926990841650492131688462),(1350,65893393987040002270527639),(1351,139102986346675),(1352,29319698144468883111936022),(1353,100617059377302),(1355,1855549571292463129),(1356,134702725243050),(1357,29319698112917294823981078),(1358,29319698112917294823981070),(1359,846779546430816403),(1360,10551803340134145040406),(1361,1121529913382019285),(1362,1139547609419415733),(1363,96218677321870),(1364,29319845736440270149648410),(1365,35063091961364546388115530),(1366,26297162157915291007500302),(1367,1139547609687883957),(1368,102815746965565),(1369,75264561540078622315872370),(1370,26599578080272879938953242),(1371,626472924513743009007202222264),(1372,8671010170416856989871),(1373,127008761110697),(1374,1585333595798052896),(1375,16926990841650492131713038),(1376,1026919682631098536),(1377,1139544312226742453),(1378,1053928080818823195),(1379,8966176093294126874824),(1380,4612172457769041354784),(1381,1860037229746470986),(1382,8560298174177856389209),(1383,4612122915974116999197),(1384,1121530462130856089),(1385,2028456387322249135360833805762570),(1386,56221839824645732097507474),(1387,1008911879848984609),(1388,10551929453568162258970),(1389,2515308503280075497729613917339700),(1390,12282306710),(1391,75264598447103409489789108),(1392,9335174018565091754189),(1393,12765561280206010277917),(1394,7416487435122425118868),(1395,129207783481387),(1396,1042415336882693115867868577814),(1397,1121523315976634537),(1398,1139547611231649965),(1399,65288783476248604570755208),(1400,1121529913046130869),(1401,1044962122311319752),(1402,12618117929806504124441),(1403,136905574113496),(1405,1121529911972389045),(1406,1008911880251703329),(1407,37783211921949165929889821),(1408,3579064711051689263136),(1409,11437373169657520209951),(1410,981886983818403975),(1411,76473598022154291630325941),(1412,1139547609419391129),(1413,139103993299125),(1414,6715331001493094449206),(1415,3039585),(1416,136905037242576),(1417,2398346963154150572046),(1418,76473745663672971553325268),(1419,1022417731398590602),(1420,1058448728716075162),(1421,564566551271195428713596698780),(1422,37782510941179012280967200),(1423,1094503917571096746),(1424,14020088505352482938909),(1425,1585320401322639377),(1426,1032515441575152628765896966170),(1427,127558852591655),(1428,1134986279256858705),(1429,2028466291749552949036331521163270),(1430,1094475876803010707),(1431,75264635322574957228515506),(1432,169),(1433,100067302621200),(1434,123615100291544634567647238),(1435,127008761258182),(1436,1711498158918238300),(1437,12617964804669589348383),(1438,299616249518986732073845473305),(1439,1292583676697788442),(1440,4611978784841578840090),(1441,8412728729037172129949),(1442,10551929440373620023313),(1443,1139544860908806301),(1444,139104865853560),(1445,849303339624973870246088081440),(1446,1292599617871151129),(1447,309521584107429388863228280864),(1448,136903694885048),(1449,3039579),(1450,1044958269993123911),(1451,102816485294234),(1452,12987070831177367224400),(1453,1062978719844114637),(1454,127008761372873),(1455,75264303285685782591512770),(1456,601709892008019875145216262338),(1457,1585320401323098183),(1458,601707171482019217629267410998),(1459,1121529913046163637),(1461,10551947455322220896270),(1462,711654512695975969),(1463,1103484725190959258),(1464,1121529912375124149),(1465,1103514961828012178),(1466,873796744135131270),(1467,8966135548799832473746),(1468,1094498968963571890),(1469,702640713217220636),(1470,1040432681274695830),(1471,7158124910807975280774),(1472,8043645190835213647905),(1473,1441187618846122001),(1474,1040450824424702118),(1475,76473561110659443088392348),(1476,111829918476942290041921591),(1477,16712106153),(1478,11437499272096421175334),(1479,69823804974938738677637293),(1480,1878064273109434418),(1481,284752505349182113926925770781),(1482,7158165463547197513866),(1483,136904701657254),(1484,1121508470421790873),(1485,284755528881373903497283764250),(1486,9335110972567750869137),(1487,15827824379233628250182),(1488,1058449279075737739),(1489,810742502202261534),(1490,864790096045736000),(1491,824256600088977543),(1492,9298276039463032791218),(1493,7084337941660231131200),(1494,7158151948349799022735),(1495,102816283992218),(1496,1040455773099180166),(1497,1094503917571063974),(1498,1094503917638443174),(1499,102816753819818),(1500,12765664862997775466522),(1501,9335142475223409205418),(1502,995415378779332754),(1503,6862977020473640075402),(1504,1139544860908789941),(1505,8412526041763293757582),(1506,102815948423322),(1507,102816082665626),(1508,12654858277971051143182),(1509,123159598211216),(1510,871585959134110364018242494496),(1511,833266548525547670),(1512,8265123232005697019962),(1513,58034896418080613427060769),(1514,68915745429565822809120915),(1515,119860794843274),(1516,1585320401054203921),(1517,1135026963334570077),(1518,1116971880478941265),(1519,9298248963432396005392),(1520,11843354684208932642848),(1521,8670987648018593210506),(1522,1058470170803527855),(1523,1932097572630560800),(1524,123709286932626),(1525,98967791845406),(1526,1417361),(1527,129207784300717),(1528,1103488573884522677),(1529,1135035764461805769),(1530,1139547606466412574),(1531,1121523865061089449),(1532,12080889886),(1533,139104597401788),(1534,1139544311152943261),(1535,67707852749232456374354064),(1536,9298167939323516395550),(1537,1094503917571219657),(1538,4464634531228745654297),(1539,8412589094907057340558),(1540,9187573052624927580329),(1541,1008925627905581208),(1542,8043744303020015943879),(1543,1058465771280498856),(1544,15772459226),(1545,1035947769452044381),(1546,1094475325906346131),(1547,12802603403636021887036),(1548,8707921672960839467182),(1549,2398324455051618361358),(1550,1121523862846480534),(1551,9187505471138766872729),(1552,8929070911222122463402),(1553,1116991675178483832),(1554,846824135148410040490903928854),(1555,8043600137796039745593),(1556,8670960612126774755392),(1557,1089970077414260850),(1558,76171477315281164759933111),(1559,623996742166819330510323900585),(1560,1139547061408465069),(1561,309521584070549423607439925273),(1562,124806650757288),(1563,8412557571359201657000),(1564,1026919682631073959),(1565,9150566931049000927325),(1566,9150404784419448447030),(1567,16711999683),(1568,103367400738063698075312153),(1569,1094478076094898346),(1570,1094477526137757831),(1571,1139514620849135674),(1572,102816283967549),(1573,7084369463005371957271),(1574,6862900449929091866651),(1575,1116998272919207993),(1576,101167351849095),(1577,828762948696760467),(1578,8523359628592747429987),(1579,1040432681274720431),(1580,69823878640316744065187990),(1581,856740948776196350939100323866),(1582,40212919757234524331778939874890211354),(1583,127004197142558),(1584,8523413693229625106566),(1585,11437499272096421175318),(1586,1022419932166848682),(1587,1121521114201645228),(1588,1139513522210095258),(1589,792349332072929274772731658272),(1590,11843372711803125203004),(1591,8707921674059747000488),(1592,136129065463174156754390326623185152573474),(1593,128654941454504),(1594,824254950418882710),(1596,139102986395821),(1597,76171477315282263801692328),(1598,981870484633411611),(1599,86446239720617418101612558),(1600,193),(1601,3039519),(1602,1292596872448065586),(1603,1139547611231748280),(1604,1121523315976618184),(1605,9187577545776241746090),(1606,1008905284121591904),(1607,544755279439118145865691332752),(1609,2398346975798534291481),(1610,7896044219949998620695),(1611,86446460892362132850679830),(1612,86871284777103),(1613,126455918198952),(1614,1139544311757283542),(1615,981891933634019483),(1616,11437373169657520111647),(1617,9150404794861318774800),(1618,581901642305997168734142685359),(1619,10551929459065653248025),(1620,7158160958848662446218),(1621,1094503917570990261),(1622,123315045737123898500644930),(1623,1058470171944280203),(1624,6863017558368784269427),(1625,1044962122311319761),(1626,8043613682685285965914),(1627,8560329705972183711911),(1628,26297162157928485549760526),(1629,136905574113464),(1630,1139536614840287388),(1631,9298140877039728304144),(1632,9335079425928473149594),(1633,1121530462734844057),(1634,68915671624570731414888598),(1635,136904835809370),(1636,1035952721147371699),(1637,136904701575352),(1638,8043744286519219970071),(1640,29319661151888348744564767),(1641,1540340479806816278),(1642,601704753445912548736354107530),(1643,1103507265045233832),(1644,981886983952621703),(1645,4381495706021261492624337325392006),(1646,9335174016363987919017),(1647,76472675473257231524511897),(1648,7969817691493806317718),(1649,133604757184693),(1650,127004733890631),(1651,100061598367774),(1652,8264929567876005888033),(1653,9335169527061367193779),(1654,8634098644228005576842),(1655,136903694557337),(1656,1121529912375025817),(1657,8670996634326120333471),(1658,1026923531660058799),(1659,810742502202245148),(1660,1099011915513651410),(1661,75263491412736369298186390),(1662,111829881506892948957519927),(1663,1121529913381675189),(1664,122407096840672632358789126),(1665,1058470169931014317),(1666,708148856186404516949664170001),(1667,127005942538418),(1668,125356406562984),(1669,1103515511516266616),(1670,8966144539505473159327),(1671,75264044999730357515862200),(1672,65288156192370657376403591),(1673,73450656238788712510881960),(1674,133605830926517),(1675,10551974491763392094230),(1676,1008893188419747873),(1677,7158165463548002771082),(1679,626472924513693461712236642456),(1680,5608458770086332391440),(1681,16617317561422626556905373725637033990),(1682,981883686357368922),(1683,9298140900131283918875),(1684,1139547609419407541),(1685,810742502202146832),(1686,9298275991627162722397),(1687,73449401725068868234485894),(1688,8265010639266368323617),(1689,1035911483689214039),(1690,127558718603430),(1691,284753715345052498618726211606),(1692,69520097253536344995790879),(1693,1094477526070321287),(1694,76473487296656052189380638),(1695,1103514962096447634),(1696,708177871660773688811612012558),(1697,9297861653862831333457),(1698,710653754027010928281356345376),(1699,7158160953350030549130),(1700,1058470170803470504),(1701,29319808829438023770046493),(1702,9150548933144977547322),(1703,8043618171438351753274),(1704,188030850195478),(1705,69823878815973622005727400),(1706,8523422700428678496424),(1707,1053959970750406745),(1708,7896012694752607789190),(1709,10588994107642506338333),(1710,126453501124623),(1711,9298167937122211668057),(1712,12987070831177367224352),(1713,1134993977180651535),(1714,11584825526706189361181),(1715,819734300642762767),(1716,981871590654828571),(1717,68915671633582329186009230),(1718,11807033199947460124704),(1719,1094477526070411414),(1720,284755528844466903997535723542),(1721,842260551895662620),(1722,8928908745346887721017),(1724,581900129672843494267743715462),(1725,75264598429086809742213287),(1726,1035933478015475745),(1727,9150427321111833264248),(1728,121510666264714),(1729,1884224),(1730,1035913684591321149),(1731,9298023790046486437952),(1732,133605830647955),(1733,1008889889078911009),(1734,15975272211790069907487),(1735,986391134678147211),(1736,11437814554856864014358),(1737,1139535512979595432),(1738,133603750527158),(1740,1139539913509388492),(1741,12617969311017995788313),(1742,702640708787601423),(1743,702640711069343775),(1744,12765561280206010277919),(1745,37783396411922745173434393),(1746,173),(1747,145),(1748,284753715308100463677694885914),(1749,8043645186437167136801),(1750,1950127362490720288),(1751,12618009843414642122777),(1752,15704907792),(1753,571996609764109550677863374870),(1754,1135030266232520905),(1755,1121529913381945525),(1756,136903694672041),(1757,73449143448125039587704966),(1758,1008912430007517217),(1759,123158188507169),(1760,1040455773166362759),(1761,8965964399369407094918),(1762,1040455772226838663),(1763,7158178969948368552070),(1764,12987052816778924843040),(1765,125356406628527),(1766,1116971880478400527),(1767,864778000343892001),(1768,129207784399021),(1769,9335151504415446753448),(1770,8264843959346414444571),(1771,6641602578040927420431),(1772,564565342197801861494745579672),(1773,3579082731495297900573),(1774,8670987648018593210537),(1775,9335079442970366541992),(1776,8966176092743498367151),(1777,129207247470767),(1778,111834013960417611940257874),(1780,1139547611231117459),(1781,569505314405491093519705825306),(1782,9150296712868308394014),(1783,1058465771280523436),(1784,56826192049474558835769484),(1785,1040427732599685255),(1787,76472970819354332069625920),(1788,127005942538390),(1789,1139544858761314362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088310 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7429789cd0fbd 0xfc2a383e3074e 0xe9c6fb806b0292 0xfe6408149073a) (w 0x10e63e8c4d10b5 0x110c43e89d50701 0x1a044de86b909ce 0x15462684910d06)) (q (w 0x32040c484ff0a8a 0x150c29b803f0a8e 0xd42bf88ec808b 0x2cfc0b7406b9856) (w 0x33dc0d887ba819f 0x110c0678119023e 0x145c3ff406b80d6 0x1514022806b1156))) (q (q (w 0x151c640818909fe 0x1d82035c537007e 0x1bbc34586e717da 0x47c06983c1078a) (w 0x1ffc45887891302 0x1ebc45487fd00aa 0x13fc2a288851156 0xfc2a38c810312)) (q (w 0x1e52069c06b0a6e 0x1e443c38981090e 0x158c03580d301ae 0x71a035c543007e) (w 0x158c2a1806b1a7a 0x121c45f406b8a8e 0x1ac45d88891302 0x15e2035c5430ac6)))) (q (q (q (w 0x276c4c0807909c6 0x14bc109803503f6 0x1ae03581eb0a66 0x1ac64e8da51a25) (w 0x1ae59885430a8a 0x10f2069c61114f5 0x172c5fd815b0c32 0x1ac0f885630a86)) (q (w 0x33a0a4c06b06c2 0x1f7c4768443158a 0x62400f83db117e 0x91c4cd821282b7) (w 0x15140ad829b151a 0x151c64084ff0a86 0xd840f68537007e 0x91a0adc14900d6))) (q (q (w 0x56c30c82a3055a 0x7b42a283610292 0xd20a4c06b03e2 0x2c416b83271336) (w 0x15d42fe845f016e 0x35b20adc61905b6 0x17443d849111f6 0x101c0ad829f07b6)) (q (w 0xfc2a38c810312 0x151403581490a6e 0x28f20adc52f0a86 0x158c2ba815b0cae) (w 0x14bc2a1854505b6 0x7c430c839f1302 0xccc3ea415b80d6 0xe7c1f2815a8363))))) (q (q (q (q (w 0x216a0adc06b0c32 0x1ec446088411726 0xf6c17a81b1008a 0x15842a18d29154a) (w 0xfc2a38c810312 0x52402a806b0a6e 0x2102035c15b0a8a 0x1e2c46088c30bd2)) (q (w 0x6c402180450f62 0x6242a183db189e 0x14dc01f85471902 0x56c2a2814900aa) (w 0x23ec14a41c780d6 0x6242a180450922 0x14dc01f85471902 0x1dd20e4c15b0292))) (q (q (w 0x32543c58783077e 0x6242a181c901ae 0x14dc01f85471902 0x56c2a2814900aa) (w 0xd34376892a8393 0x1e0c3ba844309ce 0x34406b8c950f16 0x7ae02180550312)) (q (w 0x7ac022819d10e5 0x13fc2a285470392 0x524640803f0a6e 0x71c035854302b6) (w 0x1f8c18181b0808b 0x6760c487770f9a 0x1144798d7510f9 0x56c035819d0392)))) (q (q (q (w 0xfc640814900aa 0x150c2a285470a6e 0x1161a68380807f 0x1a0435c88d70f7e) (w 0x624021805514fa 0x1ae4022406b8606 0x52602a8a7d0d02 0x219c0adc35d1359)) (q (w 0x67601f898d10ae 0x5243d6815b0f79 0x10c01f898d033a 0x15142a1806b0312) (w 0x21a2035c2f50a8e 0x180452c87bf1426 0xd1c4ea865d0522 0x242c01f806b06fe))) (q (q (w 0x29f434086b90d0a 0x150c021854500aa 0x123a035c5470312 0x56e27581498836) (w 0x11442d419d8886 0x35c035819d0f62 0x1a144c78683137a 0x15453e86810d72)) (q (w 0x6242a180430a8a 0x35c0ce40458a8e 0x1a144c78683137a 0x1ae2a2805514fa) (w 0x15cc0d8cb0b06d5 0x1ac43e887910f6 0xfc4c6804510e6 0x151c0c485430086)))))) (q (q (q (q (q (w 0x1ae13a890e808b 0xfc02280350f2a 0x71e13d8c72808b 0x197c01a81c98b96) (w 0x315c42541eb807e 0x22fc47688e50e3e 0x7ac54782cf0b96 0x18042a280550a86)) (q (w 0xfc32f80350cba 0x2c2c3ed887a83d7 0x150c02181eb0392 0x151c01f865f006a) (w 0x7242e588648393 0x197c2eb803f0cbe 0x15dc0d841c9807e 0x332a0d8c98d11ca))) (q (q (w 0x9d41ba41eb89aa 0x2ba435841fb9616 0x84e0728a3b0526 0x81418280f11761) (w 0x1eec109818d1096 0x15e445f88ed0886 0xd1c02a81b103f6 0x10c2a2803f006a)) (q (w 0x72402285470a86 0xd40fd88648427 0x84e0e4803f0426 0x84c43d81fb1039) (w 0x7120e4c03f0392 0x10dc0e241fb885a 0x31fc20e84ea838b 0xdfa109c66d0dda)))) (q (q (q (w 0x21ec10986c10d3a 0xd462b88bf11de 0x10ec09381c51b9e 0x15d41a382cb088a) (w 0x3cc32e839f0bfa 0x175c6898ddf0c32 0xfc4c685cb0baa 0x151c2a180430a8a)) (q (w 0x11659881c9008a 0x11432f8a3514a1 0x1ac3ef4045807e 0x1f1c022803f0a8e) (w 0x1166408547008a 0x1abc51d8a2d1711 0x172c32f406b8e3a 0x49e13e803481e7))) (q (q (w 0x150c476819d117d 0x1a0c4de854500aa 0x30aa0e4c685131e 0x84e01a8b0b04f6) (w 0xd4585827b1a49 0x150c109819d045b 0x1a0c4de854500aa 0xfc4888685131e)) (q (w 0x8b20cec1c9008a 0x67409688bf1222 0x6762a18045007e 0xdc432e82d502c9) (w 0x70413c806f1a4a 0x64c40a80350ec6 0x4640968c8110e6 0x1be022803f0a86))))) (q (q (q (q (w 0x52c0b28c531071 0x197416782d5070a 0x32045d241c186e2 0x7064c68ddf0382) (w 0x7261b6891110f5 0x32043ad82790069 0x2d140c381c90382 0x6740378ca702de)) (q (w 0x151402a803f0a86 0x592037c0450a8e 0xb54176814b0166 0x377c1b8865d059e) (w 0x9e4139898d0ef6 0x61c0cb874b006a 0x32043c1878b1202 0x26f44c7815a833b))) (q (q (w 0x110c0ce86830d0a 0x1e2c3bf8797025a 0x1142a3803f00de 0x1be2a280550a86) (w 0xd45858de506d5 0x56e4c687230f2a 0x1474235841b146d 0xf9c1f486610de2)) (q (w 0x1b8437684eb1b42 0x1e5c096844302b6 0x3743c587790f0a 0x3441ed80e301ae) (w 0xfc2a8864900de 0x150c02281530a8e 0x1f1a037c54500aa 0x1f7c58589831bde)))) (q (q (q (w 0x151c01f854300de 0x260c689406f808a 0x56e5fe81539662 0x26342a1854500de) (w 0x56a037c045007e 0x11401f898d0a86 0x10dc5ce415b8a8a 0x64443d875b1616)) (q (w 0x67601f898d0326 0x4b4631806b0d49 0x230a035c78b0f2e 0x2afc096841f0a7a) (w 0x324a0e0c29312a2 0x23b409685cb14ce 0x6740e088c110fa 0xfc035803f0a86))) (q (q (w 0x154524815b1436 0x151c2a1806f0a8a 0x1f7c070882080d7 0x1f543bb87e10fc6) (w 0x1bc01f854300d6 0x56c2a3854500aa 0xe14194865c80d7 0xfc035836f0386)) (q (w 0x1ae03782d9008a 0x197431f85e10ad9 0xdbc0e183850cbe 0xb6426040e1807e) (w 0x3ce01f80f2833b 0x7063c582f910e5 0x3cc2bc8c8911c9 0x3ce035815b0a8a))))))) (q (q (q (q (q (q (w 0x3cc1ce83a31a1d 0x1bc01f898d033a 0x1ac30f804501c2 0x30fc52987a081e7) (w 0x3cc32a81b10856 0x56c01f898d0a86 0x32ec0d840f380d6 0x3cc32e8371033a)) (q (w 0x11403580e1007e 0x1ae2a1806f02b6 0x10ac2e589250f41 0xfc4c6886310ca) (w 0xd2037c06b10ae 0x2ff42a188651bc2 0x219c431803f008a 0x21a446b8b4b143e))) (q (q (w 0x214c0c9806f0476 0x1f2c3c08055007e 0x1ac64a854310b6 0x1ae64085470a8a) (w 0x1cc08780410021 0x5ac00580b304ca 0xea4063814b02ca 0x7ea020c6291296)) (q (w 0x26340b5881100e2 0x11403581bf007e 0x1042a2815280df 0x11403581bf0cbe) (w 0x19742a38543131a 0x65c3ab4041807e 0x65c3b140719072 0x2cc417340e190e6)))) (q (q (q (w 0x1041b9854301e7 0x2dc2304041808a 0x54e063810f0906 0x197464f862300dd) (w 0x7b41b88cdf018a 0x6fc01f85430a8e 0x7ca037c04500d6 0x15b44c68a0b19de)) (q (w 0x11403581bf09aa 0x10401f865d0c3a 0x11401f898300de 0x1874023815282b7) (w 0x282c21b8431000e 0x26342a1854519de 0x1bc02084d50ada 0xdcc03581bf007e))) (q (q (w 0x12c20a9c04502b6 0x1c7c41e419d81a6 0x29ec66e812d0c02 0x1f440f9889b10ae) (w 0xd1c1b9819d02a6 0x10426a8a3902b6 0x154022806b00de 0x26342a185450a8e)) (q (w 0x311c19f4041807e 0x263458d8ddf1582 0x150c3628045865e 0xfc02087430a8e) (w 0x1be31f8b8a80d7 0x321c55b840d0ae9 0x15143088b15073e 0x10401f898d0a86))))) (q (q (q (q (w 0x131c61f81b082a7 0x1ac265806f02a6 0x150c2a38743008a 0x1e2035c041007e) (w 0x225c31183af04ce 0x2c2c32e833f0af2 0x2cc46ef82e706c2 0x26342a184470362)) (q (w 0xd40358041007e 0x6240e28dce80d7 0x116598804480df 0x1042a1803f06c2) (w 0x20b43d241538a8e 0x17d4417415b96d6 0x18640224189867e 0x151c03581530cba))) (q (q (w 0x31e4020803f0a86 0x1dda01fc03f0082 0x1fa2020c7e3095e 0xb3c5e040458626) (w 0x123420a891c80d7 0x1a0437b8685131e 0x47418288e882a7 0x21a4640887f069a)) (q (w 0x4740b780d10f7e 0x94a0cec7bf10d2 0x152446788c30a0e 0x213c56c80550a8a) (w 0x1efc434811d033a 0x6ac3b8419d806a 0x151c04281b1919e 0x33120e2c187030a)))) (q (q (q (w 0xe4c2e241c998ea 0x12f20f9c23f072e 0x20ac24541fb8bce 0x2172109c6db029a) (w 0x1ecc3eb8875072a 0xa6416584b0845b 0x34e14889ad01a6 0x13ca11bc9431631)) (q (w 0x2fbc5d2424794ee 0x34e57680d284cb 0xa562e58b5b1b31 0x2e22038c0710f91) (w 0x300c1d743278c06 0x24ec4a943299232 0xee01d8d108667 0x30a21aec12d09d5))) (q (q (w 0x1e521b2c4ff0a0a 0xdb645787df194e 0x12221b7cd8511d5 0x3843ea43738952) (w 0x23a44f788c886eb 0x8ac61b439d915a 0x1c542c282f105e6 0x1f8a115cc8105e2)) (q (w 0x23cc46187991882 0x64c3f143bf9166 0x23ec48043c18f32 0xf8e17a83c589be) (w 0x29f21f2c00514b9 0x101e3cd87e51a4e 0x1a6405d80b71add 0x2df2206c2a914fe)))))) (q (q (q (q (q (w 0x3c41f2442b81ea 0x4d40998704885b 0x111e4b584de887b 0x11ae61c8c35172d) (w 0x3422243cd331191 0xda41798add0586 0x12c614f869886d3 0x1d621b4c26706d1)) (q (w 0x6dc0d9885d1646 0x2c140c241b7830e 0x167225ec08901da 0x310a260c4ff1616) (w 0xec459344c786ce 0x36417e8daf05c2 0xbc01489308997 0x2dd40598b1889c7))) (q (q (w 0x20c4271889b0dfe 0x147617e82e089d3 0x1734588826707fd 0x36460e884c87ff) (w 0x2a64321452f81a2 0x21f2299c23f176e 0x1b40e8453784fe 0x564328824d009e)) (q (w 0x1b62578d9a809f 0x8fc54c4159883e 0x93636786b283a3 0xbb229ec9ab11e5) (w 0xc3c4f9457f8626 0x2c6416287388baf 0x17d613a88308bd3 0x1e5c42685d716f9)))) (q (q (q (w 0x20c406880d701ca 0x15e413385928baf 0x2052307c7390686 0x18762a488b10bae) (w 0x219c1af873911d9 0x20c408f812d0f7a 0x94463846298232 0x27742ae821507fa)) (q (w 0x2442af83b312be 0x175c33a86f70126 0x1a1c340807b0852 0x152430e88cd1162) (w 0xae431488c10a86 0x1dbc43e8c2b032e 0x203c140827f04f6 0x17d441888d91132))) (q (q (w 0x9461af8738842b 0x332a10ac21511cd 0x1cbc25488f30632 0x14f21d9c5510942) (w 0x7442748c591976 0xd3c3de88670462 0x257c17a834706aa 0x22c403d85d713ba)) (q (w 0x236c01f854511ea 0x9d413d8c2b11ce 0x1dbc13f887d032e 0x127a118c8310502) (w 0x2c2c45888f50a92 0x12c38b84ff0766 0xa043b788e7042a 0x20c413a827b1856))))) (q (q (q (q (w 0x8564768231119a 0x8c648f859f1965 0x33bc61583b311cd 0x128439784a911e6) (w 0x151c466854d1162 0xece2fa82150fc2 0x9fc4338b1d10f9 0x23b446088310a66)) (q (w 0x10a42a588e70b3e 0x8543f08547119a 0x9ec61583191566 0x239c2cf85f51062) (w 0x6bc232887c893f 0xffc42687bd05c2 0x165c4e7883f03ea 0x14bc54883b10836))) (q (q (w 0x14cc433849f0f2e 0x1aac45888c10b3e 0x157c37b89710e02 0x23b4473827b1856) (w 0x2334214854b0766 0x8543f0854d0a8e 0x266a0d7c5f51062 0x2e5458b82e18586)) (q (w 0x213410289550ae2 0x22c4418889b0996 0x1f842a388cd0a9a 0x320443e4465842a) (w 0x11942cd86390606 0x127e0778b7c88cb 0x1f842a38b011199 0x127c42644cb842a)))) (q (q (q (w 0x21f426582f505f6 0x23cc232879712c2 0x242c13d8c2b035e 0x1bec47386ab0db6) (w 0x157c47687010dee 0x233421488310766 0x17d410a87e10a8e 0x6bc0d58536835f)) (q (w 0x1f842a388cd1062 0x6be4188727042a 0x8561af81370e71 0x31921d9c07b0991) (w 0x1b64227446584b6 0x315c5db8ba4889f 0x21dc67a827b04ea 0x119419f44c99902))) (q (q (w 0x8fc264446598ae 0x104602f84108993 0xc1c4e7849d0ea5 0x17043338ba50bbe) (w 0x315c111899b1902 0x2eac3fa89d100c6 0x22a24ecc8113a2 0x127400580f70502)) (q (w 0x372207bc99b13a2 0x150c43a8afd1242 0x16e443f84fd09fe 0x34462b8bb118ce) (w 0x8141448871046a 0x1fd407580b3016e 0x21bc1208d470f9a 0x1276640899b01ee)))))))) (q (q (q (q (q (q (q (w 0x1a2c27f880d1201 0x1c6409686e3167a 0x1e0c25787cd10e6 0x1d6a265c1af10e2) (w 0x127403d84e98502 0x10d443f8cf90996 0x88c5608309059e 0x2cc07580ab0f9a)) (q (w 0xa243fa8d47016e 0x21bc07b82350482 0x1324429820510ee 0x315c4cd80d11902) (w 0x1d6c0c881728157 0x1b6c2468281083e 0x18e439b872d0d16 0x166c633887f095e))) (q (q (w 0x16643e6878310e2 0x3c43e28bbf0b2e 0xc01880fb0052 0x315c06882f50156) (w 0x13241028c811336 0x18cc20a87348157 0x64430185431396 0x2fec3ad888100f6)) (q (w 0x35c0b68c810502 0x15bc4b288730b36 0xb1401885970b32 0x34fc15a86090fea) (w 0x6bc055828f040a 0x320443880d70992 0x3de56e832c8167 0x320414e80b50e92)))) (q (q (q (w 0x41405584c9040a 0x18243a980b281f7 0x1324102816d01f6 0x3da059c62f020a) (w 0x15c45ba8b950586 0x18bc05987cd0d1e 0x1324055820510de 0x372a059c1051902)) (q (w 0x3ee0558877053a 0x100c15a42899902 0x814059887f0512 0x2ce64084c90156) (w 0x12bc43f853b1b95 0x81443b80b30942 0x2ce64088710156 0x3ee64080fb1039))) (q (q (w 0x58434581871029 0x25dc2f687a90e4a 0x21fc440856f0c06 0x1d420880570eb6) (w 0xa042018bfb1762 0x3bc12087cd13a2 0x76c16282c701a2 0x3ec69f82b50c12)) (q (w 0xa3c429820510de 0x1e0c21681af0156 0x320440e84c90166 0x2e9412f89ba8167) (w 0x2ed414f82271a12 0x2ac1028c8110ee 0x18c2ef85be81f7 0x192c38d829d03ca))))) (q (q (q (q (w 0x21dc43789551b82 0x3ec36380ab1902 0x3212031c9d10992 0x21fc44081730c06) (w 0x100c5fd875b0322 0x2dd407a80810f06 0x182462887cd01a2 0xb2416282c3175a)) (q (w 0x21dc437871b053a 0x6bc055828f040a 0x1d464084c901f6 0x2744031856f04ea) (w 0x18e26480fb0d8e 0x342414e80ff0c11 0x21dc36380630482 0x2ac26482051902))) (q (q (w 0x207407d80b301f6 0x320443d80639902 0x315c14f8dca8103 0x2ce21d87208157) (w 0x137a07dc1230f51 0x2d8207fc34f0a3e 0x1df20edc57306a6 0x2ecc0d742898502)) (q (w 0x4d409981d8853b 0x140428189a6856b 0xa261448d8a8823 0x230a24ecb79035d) (w 0x123c221878b095e 0x36461244c9891a 0x162466b44cb8f1a 0x13f62ff81ae89bf)))) (q (q (q (w 0x6ba28fcd0b035d 0x320c0ba409b8136 0x14be072812d19fa 0x308a29bca210e71) (w 0x8fc5ab834304b6 0x237c67a453d84f6 0x233c0df87be8ae3 0x12841c0871706aa)) (q (w 0x1a04089810d0d72 0x65c60d81710f32 0x9fc5fd887f11ee 0x1fe45b98c21058e) (w 0x8fc5d98571109e 0x1dc43f184e3051e 0x20c016802111d2 0x2e4382826b0112))) (q (q (w 0x17c08c80750676 0x65c589402d8a7a 0x2246bf408390fe 0x1dc413f80828173) (w 0xd1c08c80750502 0x1f8c11f802d067e 0x23bc016c53d0172 0x247c6db846a8107)) (q (w 0xcee6d38dce8173 0x21ec43c849b1039 0x27842e38d5a8ae3 0x18c429808f1072) (w 0x21dc43c85710ae6 0x21cc286812b10e2 0x21ec01f88810a86 0x280c13245898f9a)))))) (q (q (q (q (q (w 0x12ac43f87830866 0x15cc09588710952 0x16e607286cc84cb 0x10a45858b9d0eb5) (w 0x157c27f8d870846 0x16fe43b85b90ab6 0xd4250826510f1 0x21d443888390b7e)) (q (w 0x18c43c42658256 0x1624132c87b04ca 0x16263d487cd0676 0x9963e6833b04c9) (w 0x15cc56383b90801 0x4ac2b8887910a6 0x150c439887710de 0x99443d803f1102))) (q (q (w 0x1ea42c483a30752 0x47c3738db084cb 0xd44ec88ff0f76 0x150c132833b117e) (w 0x77a1dcc05d007e 0x25c462d41df86aa 0x143408f81df0d02 0x150c132833b117a)) (q (w 0xfc47587b900ba 0x344c14f8a7883bf 0x25545c781bb044e 0x4ac2068035040a) (w 0x77c2b985431822 0x177c04744018772 0x2ed422f85898752 0x4ac002820716ee)))) (q (q (q (w 0x162416d45bf8ae6 0x4ac2b98de10592 0xb6c1648ab88b13 0x15cc2c48ac7074a) (w 0x99c4d245c18256 0x6ec2e086990016 0x150c09580350b7e 0x168c68945c18ae6)) (q (w 0x15cc095864f1ba2 0x304424d80348b47 0x77c20085c10a86 0x364c38941df8772) (w 0x9cc24a4401986a 0xa243c145c184e2 0xc643108cc28baf 0x9e41398bc28beb))) (q (q (w 0xa418981028bff 0x326404b810f022e 0xd413a8bc2812f 0x178c3208481012e) (w 0x15142a385f519de 0x25e2b382990ad6 0xa6450585e30ca5 0x19c5eb41038ace)) (q (w 0x10dc04b810280cf 0xd8c1ac81de812f 0x150c11c81890a8e 0x45e2a28d548207) (w 0xc8a0c4c5e30c81 0x88c2a285471bb2 0x25c2b382991b4a 0xa666d282e6812f))))) (q (q (q (q (w 0x159c2a18097063a 0xc762a182e6812f 0x159c04b82cf0311 0x25c2b38b50812f) (w 0x97412d80cc812f 0x5ac2058c8e819b 0x4420c4c2cd0596 0x2bbc06283dd0046)) (q (w 0x64c3a5402383d2 0x65c3bb425d8e9e 0x194a0d2c25d034a 0x9762a1889708da) (w 0x9741acc5cf1415 0x106c556425d87e6 0x315c3e443dd9772 0x323c3bb82c51042))) (q (q (w 0x1e7406581890046 0x284422189351746 0x6bc01a827b04ea 0x1f543e5805d0fba) (w 0xfc2a187e30fca 0x15ac2b385630a8e 0xea42a28055012e 0x2ec13042c584ba)) (q (w 0x323c169848308c2 0x9861d481ed0196 0x102e59882750639 0x9ec1734481806a) (w 0x150c13084808beb 0x9742b585670ac6 0x1ec1ee461d8a8a 0x1e943a6809f01ca)))) (q (q (q (w 0xf76221812d126a 0x3734072829312ed 0x18741ee884f0f7e 0x151402a8097035e) (w 0x9fc0ef43dd858a 0x2cc3ca461d8a8e 0x62430d80230906 0x1db463d807b0196)) (q (w 0x158c01f8b3111de 0x15404b856b0ace 0xb1412e83ad0a8a 0x323c65587928c53) (w 0x8e1d480cb0046 0x186c01180b30905 0x158c5988c7b0196 0x151402a856b0ace))) (q (q (w 0x9746d28629075a 0xfc01a861d012e 0x2ce162807b07ba 0xfc0c4827b18f5) (w 0xeb404b856b0ac6 0x11b456340cb84ba 0x2cc3b541898ae6 0x18a4065818911d2)) (q (w 0xd41ee861d1b4a 0xe9404b85450a86 0x25dc3d840b384ba 0x34940d782610526) (w 0x22f413a827b0312 0x333445f807b006a 0x150c05987631082 0x15ac2b385630a8a))))))) (q (q (q (q (q (q (w 0x2ce162825d074a 0xa4c297856f15d1 0x5d40d786850886 0x349c0c480e500f6) (w 0x21443b988f1118a 0xfc2a180b311d6 0x9741d2854500aa 0x62c62e40b3858a)) (q (w 0x98402187a71a9e 0x9d413d81891292 0x1d64431803510ca 0x158c2a3886b10b6) (w 0x151402a856b0ace 0x9741d28543007e 0x5245dc40cb858a 0x1a0c34289bd131e))) (q (q (w 0xc1406884910293 0xd3c173826100de 0x159c2b1808104f6 0xea41d083ad0ad6) (w 0xb1409680b31902 0x1540d784430196 0x150c12e82750a8a 0xd5a037c547006a)) (q (w 0x1ee417a826104f6 0x21e449a81970766 0x9d403788e90ed6 0x15ac2b385630a86) (w 0xb1412e83ad012e 0xd406580b31902 0x151402a81af0886 0x65c17a83b280df)))) (q (q (q (w 0x23943b6887b0156 0x8c1ab43a19902 0xecc17a830304f6 0x23a43b58879032e) (w 0x77c1d0818904ea 0x158c2a2854300de 0xe9404b856b0ace 0x3204162825d075a)) (q (w 0x151c01a80cb0166 0x9841ca87b08047 0x9d413d81891a4a 0x22fc43988bd00f6) (w 0x151401a80230ec6 0x150c2b585670ac6 0x3204162825d074a 0xc1c66d40238196))) (q (q (w 0x1c843cd842d0192 0x9ec13a8443063a 0x1ec0c48035035e 0x23dc3b988f1118a) (w 0x32c059802311d6 0x15ac2b3803f0a86 0xe942a28055012e 0xbca011c2c504ba)) (q (w 0x1be670810f13c6 0x110c130869b0e99 0x1d6c0d78bdf1a56 0x9fc0c4827b04ea) (w 0x1dac3b684311416 0x1d8c3a7875f006a 0x150c3b887690ee6 0x159c2b18547007e))))) (q (q (q (q (w 0x151400f80970ad6 0x178403389b68167 0x19e11f854316ae 0x32e2a182750bea) (w 0x241c416410f8046 0x9fc43d819705f6 0x1ec00f810f1096 0x2ce01a85450166)) (q (w 0x9ec13a80671785 0xd4059808311de 0x8c04b8545111e 0x9ec0338d248167) (w 0x19e2a1803504ea 0x8c087c0cb0069 0x151c05987df0313 0x2bd43508a588167))) (q (q (w 0xaa448486e30e6e 0x35c1818995035e 0x30ec08f815684bb 0x1eea0abcdcd0f7e) (w 0x55c301869b0312 0x25c2a18c811b9e 0x55e2a381af0886 0x120c67080eb08c1)) (q (w 0x984063831d0c4e 0x158c2a2803f0a86 0x2cc04b856b0ace 0x225c5f1803484c3) (w 0x98450583f3001e 0x173c2a1802302ae 0x62447841579b4a 0x29920abc03f02ae)))) (q (q (q (w 0x3ac0ee813b14de 0x282c063806f01e2 0x15ac2b385630862 0x77c01f80970c16) (w 0x160c15485471902 0x15140118543081a 0x19c45f406f8166 0x1bc2a1802302ae)) (q (w 0x19c0c488ae80cf 0x20443c40678a8a 0x2cc640806700df 0x31e640806e80cf) (w 0x19c01180cb0f29 0x165c65285788197 0x1514539822b12aa 0x2cc1028023012e))) (q (q (w 0x97440588ee82af 0x55c3a980cb17ae 0x25c05980c70046 0x19c2a385430a8a) (w 0x23a412e87928197 0x2cc06380230196 0x23c2065c067012e 0x245c47581af0936)) (q (w 0x238c47b879b095e 0x31c0d280230196 0x151c01f80970166 0x2052065c07b00ce) (w 0x55c0688189920e 0x22cc3c48303115a 0x31c0d280350196 0x151c2a280970166)))))) (q (q (q (q (q (w 0x9743a540cb80ce 0xfc3b087710ee6 0x31c01180cb0a8a 0x32e03380970166) (w 0xc0c03d80d713b9 0x229446187630f16 0x19c06381a50196 0x25c2a385450a86)) (q (w 0x249c52740678166 0x17602e81ae812f 0x19c2a3810f0fbd 0x103400f40238046) (w 0xd7c61a406780aa 0x8e21b80228197 0x43e1cd861b19f1 0x14dc261813d07e1))) (q (q (w 0x2fec2bb836f17ca 0x9ec6e584df0546 0xd1c13a833f0e72 0x1daa0abc23f11aa) (w 0x55c1408381032e 0x55e36088e5006a 0x5cc20f84191521 0x35c255822b82a6)) (q (w 0x32a413d8c9a84bb 0x9743c9889304ea 0x98601a88ad1192 0x9bc5128cc905d5) (w 0x9ec64d83070482 0x239401a826104ea 0x22b4464825d0f26 0x1284344839c858b)))) (q (q (q (w 0x5cc34081530dee 0x32bc2bb8a6101a2 0xc1c6ae816d0a9e 0x1e4c13a827b1936) (w 0x1dac21488ad04ba 0x98401a88e50502 0x2052130c2c51192 0x6ba162c4290d4e)) (q (w 0x15cc219436f9376 0xa7e14f81ae872b 0x6ba151c2a3035d 0x18640d7439d8c2a) (w 0xeb62fd81ae8743 0x6ba1d9c5f9035d 0x15cc0d743dd8bfa 0x10c64a181ae87e7))) (q (q (w 0xaca21bc5e70af1 0x18440d742b38bce 0x114622881ae88c3 0x6ba229c453035d) (w 0x179c22e445588aa 0x116622c81ae88bb 0xada236c5f7035d 0xaa40d742b78bce)) (q (w 0xac62f382b08553 0x6ba241c613035d 0x179c2bb42ab8556 0x158e2f38a628a6f) (w 0x6ba2b3ca7f035d 0x29cc0d7456b93ae 0x15de57d81ae8ae7 0x6ba1cdc39b035d))))) (q (q (q (q (w 0x244c0d745799546 0x178659681ae8b9f 0x6ba2faca33035d 0x179c29345c38b86) (w 0xfb61f681ae8a4f 0x6ba16dc2db035d 0x24640d7437b86f6 0x17e62f386088bef)) (q (w 0x6ba22bc457035d 0x179c4f245fb96ce 0x18265b281ae8bfb 0x2f7a308cba9035d) (w 0x30b40d746138bce 0x186631681ae8c2b 0x30c230dcac7035d 0x31140d7461d8bce))) (q (q (w 0x18a662181ae8c4f 0x6ba252c4a5035d 0x182c0d7462d985e 0x18fe41481ae8c17) (w 0x6ba328cb77035d 0xa440d746078c0e 0x19564d681ae8523 0x6ba32bc697035d)) (q (w 0x2bc40d745538aa6 0x1a1e34c81ae8cc3 0x6ba344cb25035d 0x2c7c0d744418882) (w 0x1a5e60481ae8d1f 0x6ba34cccd5035d 0x256c0d7469d932e 0x1a9e68a81ae8d43)))) (q (q (q (w 0x6ba366c5e719d5 0x33e40d746d99a1a 0x3f62f380fc8de3 0x6ba37fc755035d) (w 0x296c0d747139b12 0xc3618681ae8e2b 0x6ba38ccd2f035d 0x36dc0d747279372)) (q (w 0x1cd66ca81ae8e5f 0x1b1a3a0ca65035d 0x344c0d746c78bce 0x1d562f38c208e93) (w 0x6ba3b0c5e70ff1 0x27140d7439f873e 0x1dbe5b881ae8ed3 0x6ba327c64f035d))) (q (q (w 0x126c0d74797934a 0x8f611e81ae8937 0x6ba3d0cbb5035d 0x206c0d742ad855a) (w 0x1ef667181ae8f5f 0x6ba1fdc5e707f5 0x35ec0d747c799fe 0x1fa64f681ae8fc3)) (q (w 0x6ba23cc5e708f1 0x26bc0d7451b8a36 0x1ff66dd81ae8ff3 0x6ba3ffcd6f035d) (w 0x179c054480b9b86 0x203e69d81ae8153 0x6ba408c5e71775 0x2bb40d7481b913e))))))))) (q (q (q (q (q (q (q (q (w 0x20a66f481ae904b 0x6ba415cadf035d 0x10cc0d7482f97fa 0x20c66f081ae8867) (w 0x6ba095c12b035d 0x12c40d744c7898e 0xca619481ae8963 0xf921dfc5e7077d)) (q (w 0x179c21643e58bce 0x34e06981ae885b 0x6ba11bc237035d 0x179c69f48339066) (w 0x103620681ae907f 0x183a426cc15035d 0x2ac0d7460f8bce 0x6ee0dd81ae8157))) (q (q (w 0x132a0edc1db035d 0x2b0c0d744cb8bce 0x2e605c81ae8bcf 0x6ba433ccf1035d) (w 0x15c40d7487194c2 0x99613281ae8ae3 0x6ba1dcc3b9035d 0x16240d745bf8b7e)) (q (w 0x168e2d181ae8b13 0x6ba0efc1df035d 0x19c0d741038206 0x43e08781ae80cf) (w 0x1d6a0d7c395035d 0x2cc2b643959946 0xb3c26f82ea8167 0x164a43bc1ed03d2)))) (q (q (q (w 0x164e38d8c350b0a 0x112225ac4b511a1 0x134c259444985f6 0x21c120820e90fb) (w 0x10dc5d8488f8006 0x274410288998482 0x212a44dc0870006 0xd1c028489f8482)) (q (w 0x19bc19583350bd6 0x48c33e86ef0dd6 0x14dc22585390f4a 0xfc42182950ade) (w 0x8fc2e58b0b106e 0x13841178847107a 0x19742ea8b0680a3 0x15722eac1f10cbe))) (q (q (w 0x21fc3df85071366 0x28da454c869119e 0x12a46e488ab933e 0x19f43df48b18a0e) (w 0x6a414448b3919e 0x18ae3158a7c9183 0x1f22408c2331021 0x151c42148cd8a8e)) (q (w 0x235246cc7c911ab 0x1e9414587570342 0x23562a188408517 0x1f243d2818b1311) (w 0x634466418b8516 0x62c41c81a31086 0xb2c192418b8f4a 0x9c413b84be831b))))) (q (q (q (q (w 0x2cca0c5c18b037a 0x62c41c88430356 0x62c40c428b806a 0x1c6145854700e2) (w 0x2fa20c5c4d510cd 0x1bcc038428b8176 0x64c0d488d880e3 0x2622379c0710efe)) (q (w 0x1dfc2a387c90322 0x2336379883900e2 0x233442181a71311 0x1c43bf86f31072) (w 0x28f461e8b3880e3 0x211c27f8b430a4e 0x8c424828d107a 0x213a0d3c03f10a2))) (q (q (w 0x20e43bf8a9710fa 0x69c05981c3037e 0x369c14680710e7a 0x20da0d3c81904f6) (w 0x1b9c49e81190bd2 0x210417381a70d02 0x359c2a1827b04ea 0x212c40c8da70eae)) (q (w 0x69e2a387c900e2 0x146c3978697097d 0xa34424884b1032 0x369c6b345e9834e) (w 0x151c3e48071127a 0x14aa34bc8d5106e 0x20e434b86810d72 0xb9a34bc83700e2)))) (q (q (q (w 0x150c14181bd050e 0x212c1cd88488507 0x1c84059843b0a62 0x7c141877f051a) (w 0x369c3ab8d670a8a 0x211c32486970386 0x213c0d385470f92 0xfc42842838bd2)) (q (w 0x32dc3d042838506 0x21242d0849b07e6 0x2cc5a188471096 0xa0c41e8847051a) (w 0x622059cda7034e 0x15143e4807107b6 0x369c3ab8547189e 0x2cc0df81c31072))) (q (q (w 0x1b1405c8156850f 0x205433685690046 0x1c4423854507b6 0x1d5c14185470f92) (w 0x70c41c81bf1b4e 0x2ce0d382870166 0x1eea0d3c3f31091 0x67a0e1c8bf0a0e)) (q (w 0x6c443f42839b4e 0x1a7c61f88928363 0x126e2568b36850f 0xd22256c8b31185) (w 0x219409187f7069a 0x17a645f87bb10f6 0x21ca34bc9a318d5 0x375445b40fb81f6)))))) (q (q (q (q (q (w 0x1fde1b88aae8de7 0xf7240ccd310929 0x9dc5d1487d8546 0xf4e1e98b849167) (w 0x13f2466cdbd15f9 0x87425f40b18162 0x1cbc5cb82311996 0x2944c88170843b)) (q (w 0x2cd400086d700fa 0x37407186d1134e 0xebc2668850814b 0x108c05284630a1e) (w 0x372455e855f07ee 0x1c441d87eb108a 0x7c2708847107a 0x2961f983530a92))) (q (q (w 0x172c2e1849b075d 0x186a1fbc3f306a6 0x15ac2cd8463874a 0x1bc430083f70c66) (w 0x1b6c48584890876 0x267405286f70df6 0xfcc0ed821d109e 0x152400f8847107a)) (q (w 0x29641b88490aa2 0x29605285431085 0x137c0028bef0415 0x114c2fa86f10ca2) (w 0x8841a985a1075e 0x21241f9829d0b9e 0x211c41e80a50762 0x2d7c4a98db4814b)))) (q (q (q (w 0x2f0a0edc69f08ee 0x6ac440421d844e 0x89e6d58cbf0a0a 0x21c0448bd3100d) (w 0xe9c2c28af288a7 0x2ca40d0855c874f 0x1d5a0d0c8d10ee6 0x28ec19a8071009e)) (q (w 0x1bdc39e81a106a2 0x1bbc4b8867f0cde 0x13e2218ae30246 0x37ea1a8cda51291) (w 0x9ec1a882cb059e 0x2b2c3964351806a 0x180c49786370836 0x154221886910b2))) (q (q (w 0x252224dc85d0a0a 0x9d424d827b0632 0x1e0401a835110d6 0xbd42a5854710b6) (w 0x2d8c51b43518a9a 0x1bac4b8898f0dee 0x106c4558b588937 0x110c24d84e50826)) (q (w 0x37c07385c8899b 0x5344b88c6309ca 0x251c46e86b90886 0x129c251899d1026) (w 0x151c2a684cd0952 0x15ae25484cc8a1f 0x143e640850f10fe 0x233c149834f1401))))) (q (q (q (q (w 0xc64287884310ea 0xbd46408547060e 0x9ec64645a18886 0x9d42c945c384ea) (w 0xc3c07782051336 0x143c2e145c9806a 0x33f2287c547006a 0x303a2facb8d13fe)) (q (w 0x31ca328c54b04ea 0x153432884370462 0x16842e4850f0642 0x153402a803505ea) (w 0x106c45585588a1f 0x12a424d84e50826 0x9ec40b831911ee 0x1722209c44304ea))) (q (q (w 0x14142874559860e 0x15642a3884310a2 0x180c08c871e8ab3 0xb2c16688cf02ca) (w 0x6b41a785c30632 0x13fc28289f110ea 0x154640854b0a1e 0x15642a380350a9a)) (q (w 0x1acc20d8b9e8a1f 0x9bc11783371b52 0x4cc0c081e5040e 0x59425480590232) (w 0xb2c16688f702d6 0x13fc45182930632 0xd42098bdb035a 0x1662a5854711a2)))) (q (q (q (w 0x5ae13a827b102d 0x1542ac850f00b2 0x36aa02cc0350a9a 0x230c2548a3f0502) (w 0x9d413d8cf30632 0x21cc462834f117e 0x152c02c88bb116e 0x153402a82f51902)) (q (w 0xc9a02cc547006a 0x1e8c15f42cd92d2 0x1e343c58505099a 0x1642eb87830f36) (w 0x154640854b0a8e 0x303a02cc3510a9a 0x9d42e5827b08ce 0xe9a209c0350f2a))) (q (q (w 0xc8413a846b186a 0x152c20980350632 0x1312190c0590a9a 0x23bc465884b0952) (w 0xf5c0d68a1d01a2 0x2bcc38583b1104e 0x2fec2ef84370b22 0xb2c03582cf08ce)) (q (w 0x153413a82e7060e 0x151c01a82f50a96 0x17a444f43d78446 0x9b40c28187035a) (w 0xd4640854b0492 0x15341eb8054898b 0xd442a583210826 0x1ac4f8405980b2))))))) (q (q (q (q (q (q (w 0x177c579432189fe 0x10dc0358467104e 0x50a1a8cbb7047e 0x26d46bf897d0ad6) (w 0x50e2a6854714da 0x2874250819f1735 0x166445f80271196 0xd440a182070502)) (q (w 0x5fc11f84370642 0x26c408c8177026e 0xb0c5028bb7003e 0x153418383190596) (w 0x151c01a8c810a96 0x266c19e89d08287 0x8cc11f8c72867b 0xd4418b875486a3))) (q (q (w 0x32f44088bc2862f 0x5fc0c0833d062e 0x88c640854b026e 0xc5e0a18547006a) (w 0xde219eccbd1981 0xd0c2a5833d04ea 0xd464081430446 0x4219ec3170a8e)) (q (w 0xcf41b18c35074e 0x50c111854d0566 0xace18b8343068a 0xacc102825b0b25) (w 0xd411183450686 0x2b02159c3170286 0xacc1198c35074e 0x153401a82230286)))) (q (q (q (w 0x128457b82be8287 0x46409b83211552 0x151c2a682cf140a 0x2f5c30642b38a96) (w 0x96c21b8ba10472 0x15342a5891f0462 0x88c3bd832d062f 0x1e2c3c484430566)) (q (w 0x1640a185d70f1a 0x32042a585470a9a 0x50e13a877c80b3 0x11d42508ccb057d) (w 0x1e243c5878d0f36 0x2a942d3877a8567 0xcf62508acd0643 0x1c2a190c3210c8d))) (q (q (w 0x187c31d877b07f6 0xd463c383211a3e 0x297c08c83990ee9 0x172c3ca43798682) (w 0xd4415f83790d9a 0x1e243c584430f1a 0x32042eb82b30286 0x152c2a6854700b2)) (q (w 0x2cac627860486a3 0x1bec1da8c591216 0x162c45880d10142 0x1e646b88aa90ab6) (w 0x1de43c885d7057e 0x141c3c484430f1e 0x180433840a18f1a 0x156c321870b0dee))))) (q (q (q (q (w 0x28419e83210b4e 0xd843ba877b0a0e 0x50c159835106ce 0x1e343c587890886) (w 0x152c2a3854d0bae 0x2ca2050c0591902 0x14cc6f741438502 0x332c2cf8a45086e)) (q (w 0xace2a6854b062e 0xd218bc533086d 0xf8426c42b38566 0x5dc0bf810d0222) (w 0x137c16a862318d2 0xc860f685470a9a 0x297c16b847f170d 0xd8432e85470a96))) (q (q (w 0x2b94068848c867b 0x177c2c88af30762 0x7c2ad86f70db6 0x16b42a68035093e) (w 0x127c159854d003e 0xb1c4658437006a 0x197432d84ff067a 0x9ec15983610642)) (q (w 0x11d2190c547006a 0x1c14403897d0952 0x5042fe433d9006 0x45406484d886a3) (w 0x112447740c9821a 0x23c43dd887b1096 0x9c06481ad13e2 0x3b41038dc50b32)))) (q (q (q (w 0x32042a584370a9a 0x3262a38035093e 0xcf4536826716ad 0x7c2a580c91762) (w 0xd424f82b306a2 0xc8421b854d0a8e 0xace13a80068193 0xacc5d882751871)) (q (w 0x9ec21b83a70192 0x24c2064c54d006a 0x29b45bf82b3840e 0x8fc6078b570302) (w 0x9ec064827503e6 0x127c1a8854d0a96 0x67a064c547006a 0x9d46078281042a))) (q (q (w 0xd0a10ac5470a96 0x4dc0548b5717aa 0x1c32190c281033e 0xa84229818501da) (w 0x2dbc062835f05ae 0x61c2a38035026e 0xd9e140819e8543 0xc841198ac10542)) (q (w 0x9ec10a8437074e 0xd424f83510192 0x32042a3854d0142 0x151c1b340a180b2) (w 0x99c5d840c99902 0x153421b82490006 0x201c0d587f4842b 0x81c1368377002a)))))) (q (q (q (q (q (w 0x112c023810c8543 0x2ec40ec85b501d2 0x276c01a82410a9a 0x110c24d84e68643) (w 0xdf2113c2271b56 0x89c43a89a31352 0x1cfc23c82d7068e 0x16d42cf85e30362)) (q (w 0x9c25085990b2e 0x61408681110232 0x1404480ed056e 0x85412082a10642) (w 0x61c06480c51b4e 0x16424f80550a96 0xd413d80a11902 0x9e0f6854d0a8e))) (q (q (w 0x33f407380df0d19 0x106c370832b091e 0x36a435986b107d2 0x3261498443066e) (w 0x37e01a82690309 0x3a40c180ed16fd 0x46437981ad01be 0x223442e88430192)) (q (w 0x152c402888b116e 0x904117854d00aa 0xcf20d8c547006a 0x7641c98c3f12ba) (w 0x152c07480ed03ba 0x8562a380350482 0x1adc38181230191 0x1fb43f881cd1006)))) (q (q (q (w 0x13fc5f38722839b 0x1f042b78b0b19fa 0x2dec1338b1d1762 0x348a07dc12301f6) (w 0x106c2478a3701ce 0x1b6c4b884e507ce 0x2f4409081b70dee 0x217c42a87ef0f4e)) (q (w 0x9c0d8844301f6 0x6b40e6809d1902 0xd424f822f0482 0x153402a80590a8e) (w 0x230a04ec54b0142 0x157c4a084a11996 0xd3419886b30dfa 0x1d8c3d882930852))) (q (q (w 0x152c04e887310b6 0x6c4013822f1902 0x28401a849f0a9a 0x1e9204ec1ad00b2) (w 0x27467388370246 0xd424f80a102da 0x11a04ec1ad00b2 0x12845858113104e)) (q (w 0x110c2838d4b009e 0x1eac06487a4808f 0x6da023c0470f3e 0x11c5e884e712e6) (w 0x153402a854b0886 0x1ec2023c1ad0a8e 0x21cc42d87631046 0x9ec0d8809d008e))))) (q (q (q (q (w 0x30c6408027042a 0x8bc12081ad039a 0x15402c8035093e 0x9e2a580a10a9a) (w 0x28402a821501be 0x227406440478a9a 0x12a40288ccb1026 0x48c6a5804f0942)) (q (w 0x9240d881870a0e 0x16424f81ed0006 0xd410381b30886 0x28402a822f0a8e) (w 0x2c3c67e404f8a9a 0x1c1c27f81d50aba 0x3243e08d011616 0x1eac3d28b7b163a))) (q (q (w 0x15402787a90f3e 0x61c00b822f0a9a 0xc12481b1035a 0x127c64081ed0366) (w 0x5e02c80a1006a 0x139c0aa841d0121 0x19dc4b8838109ca 0x10a438086f70d86)) (q (w 0x1e9c5e88759036e 0x152c221801710a6 0x6b40c3854d00aa 0x6cc00182490362) (w 0xd424f8c8103da 0x5e02c80a10a8e 0xa4c1a6894f1705 0x21cc42d87630f62)))) (q (q (q (w 0x6cc0d680171082 0x127c0508c810a96 0x5e01a822f00b2 0x464250824d066d) (w 0x22407681850222 0x152c02388be809f 0x13c15a8047820a 0xa4c444822f018a)) (q (w 0x127c42080a110b6 0x36ac0828059006a 0x22dc3b184291902 0x22fa027c5470a96) (w 0x2b450a40519bc6 0x85425e81cd01be 0x14413d8241009e 0xd424f822f117e))) (q (q (w 0x414050805500b2 0xfd2027c54b0a9a 0xe0429584a90696 0x1c7435c855f05ee) (w 0x1aa4352814d0dfa 0xffc388409d8526 0x2744a288c31996 0x200445d826f03ea)) (q (w 0xa4c43988891172 0x10a46d5884110b6 0x14415c88bf0ec6 0x28402a88b71b4e) (w 0x32040828059093e 0x152c2a68547006a 0x2eb40618a1481bf 0x13c06f80890306)))))))) (q (q (q (q (q (w 0x369c13d80511112 0xd42a5810500b2 0x37c00b8046809f 0x144027817b02ee) (w 0x41401a854b1b4e 0x17a45228a16808f 0x152c1468027086e 0x16401a849f1902)) (q (w 0x6b40c3854d0142 0x2ec2027c105002e 0x10dc4258a17098a 0x127c2a680271996) (w 0x2846408059006a 0x5c0f6817902ee 0x32200bc04f020a 0x222c42e88430de6))) (q (q (w 0xd3441c4027900a 0x19bc19b83350526 0x13e091867d0dde 0x2522061cde30f75) (w 0x13c432823504f6 0x8bc02a84430186 0x152c1178027002e 0x1642a38035093e)) (q (w 0x28402a80471902 0x5e0d6854d020a 0x16343df81db0c8d 0x2745148b0b128a) (w 0x1f0406182b90f76 0x1e945bd8293163a 0x1ed43d4879f0f5a 0x7d402a87b70f4e)))) (q (q (q (w 0x22c42548998804f 0x22a2027c5070886 0x1284268409d97ba 0x13c04e80df9996) (w 0x152c013c0270a0e 0x1546408059093e 0x11c2a681050142 0x5c13781ad030e)) (q (w 0x5e2a3803502f6 0x1bcc1a683491705 0x210c3b2809d8f66 0x6b400b887510ba) (w 0x127c0508c810a96 0x41402c8547006a 0x32ec4d1837c802f 0x1c7c35686010d72))) (q (q (w 0x39e42188751476 0x332c16981db02c9 0x232c0628cbb0b3e 0x223446380350b86) (w 0x33f40fa8c5481f7 0x1ae40a689f5128a 0x3ec46789a306fa 0xa4c01a80e70232)) (q (w 0x21d44218765013a 0x44e51488ca81cf 0x60c062873f0221 0x17d40fa826f0b86) (w 0x1d9404e856f086e 0x39c1a788d11086 0x153402a8047002e 0x21d4050885d0a96))))) (q (q (q (q (w 0x151c01a849f1346 0x44c640810500b2 0x5c073834f11a2 0x217402c849f10ea) (w 0x4140508055008e 0x15342a38c81006a 0x81c40340e78a96 0x60409a813304de)) (q (w 0x1d9404e80e701f6 0x152c43a885d1086 0x1642a38035093e 0x5c08280a11902) (w 0x39e61f81d6813b 0x1b8450f84a11995 0x3ee06882e30d52 0x81c0738135030a))) (q (q (w 0xd4137837703ea 0x414050805500b2 0x39e00b80470a9a 0x44e15882c91975) (w 0x30405f8cfb08b9 0x2fe2a6854b01d2 0x21c13581dd1761 0x3ea090c54d0112)) (q (w 0x484137818503ea 0x11c2a68055017e 0xd424f8113002e 0x2fe08280590142) (w 0x2fe05f818101cd 0x1542a5802704dd 0x16401a849f0a9a 0x27402381050142)))) (q (q (q (w 0x9e6408547033e 0xbdc2af866909e5 0x2dec15c84250702 0x1ed43d4879f0f56) (w 0x1bb437e867d0186 0x33f439287230d86 0x9c1358bb10ade 0xd42a5819f097a)) (q (w 0x11c2218c810a8e 0x153408280a100aa 0x892013c09d002e 0x304088810d07a6) (w 0x2240c1826b0242 0x10a451140c1806a 0x12a417d89450356 0x4d421e80150fea))) (q (q (w 0x16442ef85bc8187 0x33f4254856f11de 0xec4370871d143e 0xb8c4c586a90d4a) (w 0x81c061818501a2 0x304137837703ea 0xd41498027017e 0x110c64080590a8e)) (w 0x4140508055008e 0x9e04e80170a9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,8523120929015262740595),(13,2535548817783202240660741470543901),(15,14362787926),(17,1843409),(19,571979683363933054098500706359),(22,9150643509288452087928),(26,174),(27,37782510945687009954848800),(28,1188999232510689289),(29,65288156192370657376477319),(31,2072801),(32,9150296712869919252510),(33,8043618172539943247899),(34,1121523313090437255),(35,1040418935365591130),(36,8670987639222433071242),(37,436899743470403601),(38,129208187363533),(39,36574249231378683204468765),(40,119858848456794),(41,14362001441),(42,14362820694),(44,1040433229419405336),(45,8707854109071897878667),(46,10604134430),(48,4464548965583463874585),(49,129208119910464),(51,1017933376915390550),(53,139102986379445),(54,12618117929805699014681),(55,12886401088),(56,12214255649),(59,11806461178467179749408),(60,127008761258150),(64,15503646784),(65,1116995523670302840),(70,95668115996815),(71,1062978719844090060),(74,65288783350142316842197135),(75,309521584070531397115980283929),(76,824242854582894678),(77,71335294367430789385699442),(78,69821738691886359142883424),(79,859166961513258265664530341919),(80,1040434328931033112),(82,581898014015761143377825095703),(84,6899902032168378056819),(85,8523422683936205430898),(88,1017911382321029234),(89,123707273224246),(92,75264155693712196194599026),(94,116010826260627),(96,571983914641222222195171917967),(99,1499200),(100,2332702435803663850542497152647194),(101,8375673092609590755485),(102,66498742309034908879921304),(103,27808651527870649867649046),(105,1139547609688113266),(106,292764214429425678),(109,117570471175457090184601610),(111,5050891975222246671559511696400416),(112,8043645186436696907807),(121,14631207084),(123,74960485199097861757927574),(126,6863017558368448749683),(127,7708108006276379231926934898696224),(129,9039963065737721258098),(135,623996741871657937073822146674),(139,8523422706475992449192),(141,8296213655892576140887563882962958),(147,1581201),(149,1761394),(157,1022419930287661190),(161,1135003321687089233),(164,86744670718361996831703062),(165,4462669911486872350414054800654482),(166,3383607),(168,8043618172539877081231),(169,86744006622064543264923670),(171,1927667096901656607),(172,12618117929804692135951),(173,708156714351824009264122552334),(175,75264635291046463315312792),(181,138550546129020),(190,85222285762590),(196,2398328948755641057297),(197,1121520014421336178),(198,9150449855604658192552),(206,86447346525261846580297759),(207,1008911880117420065),(208,106394770293986006678601757),(210,711652313672458273),(211,1058470719216566326),(215,1121525515335147634),(220,15237447501882203758617),(221,8671010163816297185394),(222,106115020071065),(224,8043645190834743615543),(225,1053962170041901149),(226,614071155856915008630037159969),(227,128654941479084),(228,68915671624572380950765718),(232,1103511113872875695),(233,1121530462734835865),(234,2900067),(235,873790146729820294),(236,873792345753075846),(238,124804368777350),(239,1013415479879106674),(240,14905419600110310195234),(241,873793445264703622),(242,873797843311214726),(245,1121523315909263513),(249,129205704024239),(251,213857696276486),(253,1135044009792184435),(254,1121499123834757255),(256,8744797146709144993927),(261,8523413684433464967302),(262,126455515504777),(263,8486322025257252274310),(264,711654512695713825),(265,1022573837773095336522956595222),(267,139103993274569),(270,8597209658031483486350),(271,1135035763588341853),(276,2515266406971510306941989988876316),(277,29319698144460634224582678),(278,554655172902092315284620845070),(280,1121523315976618157),(283,581890458266250536891381235826),(285,9150422813659485626426),(286,56524071293057989585592434),(290,837765199746654346),(291,3189142692455342283396361881810283811928391690),(292,1053944578930204810),(293,1053944579064422538),(295,129207314784426),(296,8670811987291355193498),(297,3579082731495297900570),(302,3579060199203509887001),(304,69521499733057129358295071),(306,864778000343646272),(321,123158188490785),(323,1121521666373656785),(324,1008889883777048600),(325,123709286932635),(326,14564114486),(328,1139547609687883890),(330,1139539913509413082),(331,36272091640008663909163026),(332,14631207080),(334,1058472919313989746),(335,100617462112370),(336,2576040995336069877655230591495434320944906273),(337,102816485367922),(338,9150548930945954291766),(339,58639802157850232190361751),(340,102816619585650),(341,100617327632498),(342,4949472510749969303799839336030322),(343,837769598330101906),(345,8671010148973494255751),(349,1135035764461666505),(350,1035914785914888225),(351,1117015867252736089),(354,3579082699059637698577),(358,2535600816705977789725482202652727),(365,9003029041347177382002),(366,3579078221850571399197),(368,8523229028602338467990),(370,75264155684704996470218931),(371,119858848432296),(372,76171514141193877023252652),(375,11806461196059701379097),(379,1441187618577784864),(383,10603724830),(384,1441218405574451232),(386,4685689757393953241241532473016346),(389,68915671624572380950904982),(390,846779546564911218),(394,869297544567718041),(395,75264192582680799255847027),(397,1292596872448065618),(398,123707139129512),(403,916113412467674390415538610231),(404,71032915325061543570718834),(409,9335110974768116465852),(412,824254950485975175),(413,105563720744993),(414,5111781306087595831887849329680471),(425,129207784661197),(427,8412544060560386654376),(428,123709286916290),(429,119861331779735),(430,12765556771658043711519),(434,71031476267288633591685184),(435,1008911881392586785),(436,4624869765682636962204674761572490),(437,9335110972568959140020),(438,86446830142529673938608154),(439,1062978720179241074),(441,12618117935304398225478),(442,8043645194136902647841),(443,716158662683549838),(445,1121515066753458290),(458,9150449851753615007760),(461,623996741871657937073956601970),(462,136905640812658),(463,16376160370),(464,139104664068210),(467,127008962789590),(469,136354878693581),(470,134155586650226),(473,134155586912370),(476,8634089641975949262962),(478,117661167575174),(479,6937198168602709920719459677266008),(480,9150296712871999447073),(482,309512515282083774287235506198),(483,71334297747797115429912608),(486,8486524694388450672815),(487,11437274089915626496022),(492,136903225057464),(493,963870386419859479),(494,134154512908402),(495,1121530462198112440),(497,458075596825053846703043764246),(498,6863013050369096867955),(502,1062978720179503218),(503,1062978719373934731),(504,119860459298954),(505,129208120270962),(507,76473229100796811736006770),(508,139104597401693),(511,9187537021627140530343),(512,9335151504413232103592),(513,1121523313090666662),(514,129207784546445),(515,5801393134317497642352485331558432),(516,1121499123901980838),(517,15100969135),(518,8338910223695779127410),(520,117269494288334069109948482),(530,1585320401255899168),(531,871585959133831136440144814112),(533,8523364137141049614489),(534,6863013050369298194547),(535,1026937277300359313),(536,7158178972145177116786),(537,1121525514999603314),(538,103916131229862),(539,15705333875),(540,136901748514995),(543,37782289539703984942719001),(544,9335174026812368273522),(546,8412728726838417309849),(547,13023964301730452537376),(550,1292580927314640918),(551,1010262439420710375717817466898),(552,118211795902578),(554,117112149532786),(555,9187577556224219463794),(556,118211661160562),(557,37783212025555599678210098),(559,981902380739747986),(560,139104933027954),(561,8671014676764995264626),(562,69823841746828046554751146),(563,139104060121269),(564,4665484103398464278820578323070990),(565,9187519005577685860520),(566,134704335839346),(567,57128423450335020332531856),(570,4612203985716957085783),(571,8560316192426871554242),(573,455616342022563348727372857480),(574,1121530462734844065),(576,1843380),(577,136905641074802),(578,846816880043695580120248672326),(579,1035951069798801495),(584,86446239720617418101612566),(586,1008911880251637793),(588,436899193781739549),(590,1017933926738837618),(591,8523224525002308313241),(594,842274297670320242),(598,856729468851422472749632340027),(600,68312352552513623454531698),(601,75264192533143952200892568),(602,9298276029012705771609),(603,455617246170867498827846516767),(604,104584701379487791386869786),(605,75264192524140601371189414),(606,539798078636118969273008988295),(607,819754099772031030),(608,74962071767705884943982685),(609,129207784546474),(611,9334894775044075135090),(612,846825948315481241548315213846),(613,56829040619362911808916063675453464631),(614,37783175050993862403883095),(617,136904835514422),(622,1589821252104241226),(623,134702188298408),(625,1058448728514551943),(628,105564860842000),(633,123314123386405015691821122),(634,121510397894811),(638,124258908258418),(651,14362714198),(652,136904768463029),(653,1121523315909173362),(654,11437526291493953937430),(655,1103481422830567538),(656,11807033228537447759904),(657,1855518784564207633),(659,76171514154727218444173427),(660,9335079443522806939842),(661,1441220604597854240),(663,284755831075917288663582760974),(667,15436898419),(668,9335079443521531822237),(669,1121515066753458342),(670,9150643509288452178040),(681,1139534962821079154),(682,8560329705972183711912),(683,139104597278925),(689,9298280537014675341427),(691,1017928977057505394),(696,8412728713093380456512),(697,842273746773524594),(698,15705358563),(699,1121511768218574962),(700,1121523315909501042),(702,206716307021912),(703,1121496924475826326),(708,71032989125549185368973426),(713,8523206508404574322854),(718,9298276025712023183453),(721,71032989125554685544456306),(726,1117021356958621783),(727,76171477247701880575164530),(728,614088687900872197106937569428),(729,55012581589788971782889498),(732,13023797680638599102495),(735,581901641973829659772786368626),(736,1008902535409549345),(737,123157383340128),(743,1058473471284658290),(745,12765709902292852555850),(746,9335043403179238064309),(747,1008911879848075288),(749,9298280538115193675984),(750,71636972226331059042861204),(752,828762947421626482),(755,1139540460714762354),(761,1040432130579177622),(763,1058472920589443186),(764,6863013045421294633075),(765,1121520564580032626),(766,6899902034917157068915),(767,1026919682832212110),(771,8670816494190054449266),(772,559615093345517799776568885302),(773,138555109695602),(775,70126220780190091973967987),(776,9298276030114432434290),(777,9297807598024261525520),(778,76171477238698530483658866),(779,10551803340134145040398),(780,9298276030114096889970),(781,8671014676764995158130),(782,1139547057784463475),(786,117659825201238),(787,842274297670066290),(788,846779546565165170),(789,299616249482075199291347124249),(790,623996741834566266351730892914),(792,284755528844466904000756973590),(799,1121511768487010418),(805,129207784284330),(807,1017931176080744562),(809,1900739),(810,1139547609419415666),(811,9335110974215340597362),(812,12987070831177165439005),(816,1121520564311597170),(817,13651153631026661179442),(818,14942159955973048975366),(819,15772237997),(821,3449143),(822,3514655),(823,3547451),(826,3481873),(827,3547409),(828,3449113),(829,3547417),(832,3383583),(835,8338910223695174844530),(836,1032495794575179479632694444058),(837,3547423),(839,1058472919582457970),(840,13651113095329869389874),(841,846779546028261515),(842,1040455773099180175),(843,6490985159134950370192605347315744),(844,539806541559686229030786383986),(845,37783211917454912755327005),(846,138553699827826),(847,1026942225639678146),(848,1139547609016713330),(849,36574286156372784414244886),(851,124257498996850),(853,3547447),(854,3383611),(855,3416379),(858,931007081019835655304376189044),(859,80273610948675),(865,3547457),(866,16711876777),(867,837770147750289523),(868,1540279456910983183),(869,284755528844462396549617623062),(871,1932097572362125344),(873,3383631),(874,9187505488733838868674),(876,8412526040113757806706),(877,3383639),(879,284755528881373903497283764246),(880,3514711),(882,824242854582894622),(883,1288047087694594065),(884,101167352135815),(886,3514715),(888,1099007517198532722),(889,8265123215508995792923),(890,126453636219014),(894,3514721),(895,1017933924591100018),(900,1540278906819624975),(901,1044962122311344342),(902,128652659474566),(903,27506309415048039130251290),(904,9187505488733100589209),(905,124255217016946),(906,8523364138790316728434),(907,436897544447148049),(908,58639839069354975934070898),(909,1026919683100868776),(910,3416435),(911,287236849089221411937397956634),(912,36573216146123571549315086),(915,68915708536074926610923634),(916,10551929467863356932127),(917,122408203798455938494070850),(920,36574286124867380379582496),(921,69823509818040105039192202),(922,107214867447922),(924,1058449279075868826),(925,188022327369750),(928,842273747041992818),(929,1139547609687875765),(932,68916815462319288170643570),(937,963857191877664907),(944,6936818044912748806259),(948,1139547610493419634),(951,1121515067424546930),(957,810742502202212376),(971,8671010166015588909170),(976,1058473471284396146),(983,846779546565034098),(990,115461405974642),(994,968374537145409671),(995,1121523313090666610),(1005,1053928079074238523),(1008,75264155689190452209442930),(1011,284752808613717738307371589657),(1012,134155587002482),(1019,1139547609687826589),(1020,6641629601838587510898),(1021,477896845173195353846318374943),(1022,56524034345510701504708722),(1023,842273745968218226),(1029,6936818045460558168178),(1030,544751652661596248284513599521),(1031,842273745229897842),(1034,1288047087694561297),(1035,1135006073687965820),(1036,1008905832937685025),(1037,1121520566325100658),(1040,36574286205931623916429337),(1042,1139547609687761010),(1044,1139547605325471858),(1045,75264303281175584350568562),(1046,10551929453568162258958),(1047,1139531664151781490),(1048,8671010166016260300914),(1049,8670956105778502656114),(1050,138551015858300),(1055,1103484175300837491),(1062,824250001945419890),(1068,9150593984536695742522),(1075,1121515066619011186),(1080,824258247879999602),(1083,134702456807590),(1086,1098993770350157938),(1095,8671005642625087955083),(1100,571992982138325702267659927667),(1101,69823362113463332275052659),(1108,5030592236878516348427212140707872),(1113,7121253956603625062430),(1120,1008889885924794401),(1126,123155906756641),(1131,9150422813657874776121),(1148,842273747780214938),(1150,19647258430245742634549270),(1151,157784281153568),(1152,10551947470165694996502),(1153,5801383230797183359292692140400662),(1154,238048629948448),(1155,157784281120800),(1157,3449209),(1158,71334297747781722267123744),(1162,13651153631026661310546),(1163,284753715345052483775252078606),(1165,36574286124865180886564896),(1167,136904701509805),(1169,571996609764109550677930729494),(1172,4464634531777360625696),(1174,194068164837408),(1175,309521584070549424160954171448),(1176,1058448728514674830),(1177,828762948495417479),(1178,37783396492986989851140125),(1179,1058439931279917086),(1180,1896063827473735702),(1183,75264044968212307621019794),(1186,11437526296992653131814),(1188,837768498281513018),(1190,2629947),(1195,1121523315976364207),(1196,1121523315238174873),(1199,2398346963154150539278),(1201,1139513522008596634),(1202,34760233285634986286137366),(1203,963850593868234838),(1206,14020088509750865256508),(1208,3383643),(1209,2892123),(1210,2842939),(1212,1058448728715944075),(1213,981904030141407387),(1215,2028448957264014187371642338213922),(1217,139102986281117),(1218,36574286084320138514333728),(1219,309519768837001462063827255318),(1221,26297162157928486757777430),(1223,3449175),(1225,26599578080260235488083990),(1226,309521584070549423609117614102),(1229,1040432131183337622),(1230,9150593984536427307062),(1232,3416445),(1233,9150593972441799458873),(1240,103366643826827),(1246,3416411),(1247,1058470171877130378),(1248,138555177115772),(1249,12765664863547799822362),(1251,1585320401054203919),(1252,16712016046),(1253,26599578080260235488075790),(1256,1040432130981970062),(1257,1135009371148263485),(1260,1135035759427330109),(1261,15503745190),(1262,2398328948755641057294),(1263,136904835317790),(1264,86441553801713007995387935),(1267,1035930179481075739),(1268,1040455769877831814),(1269,842274297670213779),(1271,12987052816778589241376),(1272,1135030266030686301),(1274,3383667),(1275,3039553),(1276,226503757856800),(1277,104576695600647841765384221),(1278,1670883296013762582),(1282,102816753819802),(1283,1058448728514699406),(1284,8412557569709665673355),(1286,16712024297),(1287,1040455772025577647),(1288,9298275992726473170974),(1290,455612715245090992391564951686),(1292,8633913992245169733770),(1295,12618090910408166268950),(1296,129207784136843),(1299,1441218405574565920),(1300,139103993348266),(1301,96216797241383),(1303,73753145830951484157288512),(1304,9150449851754554531870),(1306,139104060407989),(1307,12618090910408166268998),(1309,11585073225236054728730),(1311,309521584070535900715876286496),(1312,1135035759427559515),(1313,1008911881392603169),(1314,1121523315976642774),(1315,1693481561116835896),(1317,7084252354570109820987),(1319,113643639274792352479641625),(1321,9187505493132019597506),(1322,85767947010076),(1323,27808651550416138681237526),(1324,13872496542762007986201),(1332,981904030141407378),(1333,702630267856855070),(1334,1008923976825790611),(1336,3579082729848245288992),(1338,5866758253904959512718),(1340,1040455771018903687),(1342,10551929440923711389721),(1344,100617461899411),(1345,1292583126337929242),(1346,9150449853955188408377),(1347,1116992773347090489),(1348,1292566082363932698),(1349,16926990841650492131688462),(1352,29319698144468883111936022),(1353,100617059377302),(1355,1855549571292463129),(1357,29319698112917294823981078),(1358,29319698112917294823981070),(1359,846779546430816403),(1360,10551803340134145040406),(1363,96218677321870),(1365,35063091961364546388115530),(1367,1139547609687883957),(1368,102815746965565),(1370,26599578080272879938953242),(1372,8671010170416856989871),(1373,127008761110697),(1376,1026919682631098536),(1380,4612172457769041354784),(1383,4612122915974116999197),(1384,1121530462130856089),(1385,2028456387322249135360833805762570),(1386,56221839824645732097507474),(1387,1008911879848984609),(1388,10551929453568162258970),(1389,2515308503280075497729613917339700),(1392,9335174018565091754189),(1395,129207783481387),(1397,1121523315976634537),(1401,1044962122311319752),(1403,136905574113496),(1406,1008911880251703329),(1407,37783211921949165929889821),(1409,11437373169657520209951),(1412,1139547609419391129),(1413,139103993299125),(1414,6715331001493094449206),(1416,136905037242576),(1419,1022417731398590602),(1420,1058448728716075162),(1424,14020088505352482938909),(1428,1134986279256858705),(1431,75264635322574957228515506),(1432,169),(1434,123615100291544634567647238),(1437,12617964804669589348383),(1440,4611978784841578840090),(1441,8412728729037172129949),(1443,1139544860908806301),(1444,139104865853560),(1446,1292599617871151129),(1447,309521584107429388863228280864),(1449,3039579),(1450,1044958269993123911),(1451,102816485294234),(1454,127008761372873),(1455,75264303285685782591512770),(1462,711654512695975969),(1466,873796744135131270),(1469,702640713217220636),(1470,1040432681274695830),(1471,7158124910807975280774),(1472,8043645190835213647905),(1473,1441187618846122001),(1475,76473561110659443088392348),(1479,69823804974938738677637293),(1480,1878064273109434418),(1482,7158165463547197513866),(1484,1121508470421790873),(1489,810742502202261534),(1491,824256600088977543),(1495,102816283992218),(1496,1040455773099180166),(1499,102816753819818),(1500,12765664862997775466522),(1502,995415378779332754),(1503,6862977020473640075402),(1505,8412526041763293757582),(1506,102815948423322),(1507,102816082665626),(1508,12654858277971051143182),(1509,123159598211216),(1510,871585959134110364018242494496),(1511,833266548525547670),(1512,8265123232005697019962),(1516,1585320401054203921),(1520,11843354684208932642848),(1521,8670987648018593210506),(1522,1058470170803527855),(1525,98967791845406),(1527,129207784300717),(1528,1103488573884522677),(1529,1135035764461805769),(1530,1139547606466412574),(1531,1121523865061089449),(1532,12080889886),(1533,139104597401788),(1535,67707852749232456374354064),(1536,9298167939323516395550),(1538,4464634531228745654297),(1539,8412589094907057340558),(1541,1008925627905581208),(1542,8043744303020015943879),(1543,1058465771280498856),(1544,15772459226),(1545,1035947769452044381),(1547,12802603403636021887036),(1548,8707921672960839467182),(1550,1121523862846480534),(1551,9187505471138766872729),(1555,8043600137796039745593),(1561,309521584070549423607439925273),(1562,124806650757288),(1563,8412557571359201657000),(1564,1026919682631073959),(1565,9150566931049000927325),(1567,16711999683),(1571,1139514620849135674),(1572,102816283967549),(1573,7084369463005371957271),(1575,1116998272919207993),(1576,101167351849095),(1579,1040432681274720431),(1583,127004197142558),(1584,8523413693229625106566),(1585,11437499272096421175318),(1586,1022419932166848682),(1587,1121521114201645228),(1589,792349332072929274772731658272),(1590,11843372711803125203004),(1591,8707921674059747000488),(1594,824254950418882710),(1600,193),(1601,3039519),(1604,1121523315976618184),(1605,9187577545776241746090),(1606,1008905284121591904),(1610,7896044219949998620695),(1611,86446460892362132850679830),(1612,86871284777103),(1613,126455918198952),(1616,11437373169657520111647),(1619,10551929459065653248025),(1620,7158160958848662446218),(1622,123315045737123898500644930),(1623,1058470171944280203),(1624,6863017558368784269427),(1626,8043613682685285965914),(1628,26297162157928485549760526),(1629,136905574113464),(1633,1121530462734844057),(1635,136904835809370),(1637,136904701575352),(1638,8043744286519219970071),(1640,29319661151888348744564767),(1641,1540340479806816278),(1644,981886983952621703),(1647,76472675473257231524511897),(1650,127004733890631),(1652,8264929567876005888033),(1654,8634098644228005576842),(1655,136903694557337),(1657,8670996634326120333471),(1658,1026923531660058799),(1662,111829881506892948957519927),(1665,1058470169931014317),(1666,708148856186404516949664170001),(1667,127005942538418),(1668,125356406562984),(1675,10551974491763392094230),(1676,1008893188419747873),(1677,7158165463548002771082),(1680,5608458770086332391440),(1681,16617317561422626556905373725637033990),(1682,981883686357368922),(1683,9298140900131283918875),(1685,810742502202146832),(1686,9298275991627162722397),(1690,127558718603430),(1691,284753715345052498618726211606),(1692,69520097253536344995790879),(1696,708177871660773688811612012558),(1697,9297861653862831333457),(1698,710653754027010928281356345376),(1699,7158160953350030549130),(1700,1058470170803470504),(1702,9150548933144977547322),(1703,8043618171438351753274),(1704,188030850195478),(1705,69823878815973622005727400),(1707,1053959970750406745),(1708,7896012694752607789190),(1710,126453501124623),(1711,9298167937122211668057),(1712,12987070831177367224352),(1713,1134993977180651535),(1714,11584825526706189361181),(1715,819734300642762767),(1716,981871590654828571),(1717,68915671633582329186009230),(1720,284755528844466903997535723542),(1721,842260551895662620),(1724,581900129672843494267743715462),(1726,1035933478015475745),(1728,121510666264714),(1729,1884224),(1734,15975272211790069907487),(1735,986391134678147211),(1736,11437814554856864014358),(1737,1139535512979595432),(1742,702640708787601423),(1743,702640711069343775),(1745,37783396411922745173434393),(1746,173),(1747,145),(1750,1950127362490720288),(1751,12618009843414642122777),(1753,571996609764109550677863374870),(1756,136903694672041),(1759,123158188507169),(1760,1040455773166362759),(1762,1040455772226838663),(1763,7158178969948368552070),(1764,12987052816778924843040),(1765,125356406628527),(1766,1116971880478400527),(1767,864778000343892001),(1768,129207784399021),(1769,9335151504415446753448),(1771,6641602578040927420431),(1773,3579082731495297900573),(1774,8670987648018593210537),(1777,129207247470767),(1778,111834013960417611940257874),(1781,569505314405491093519705825306),(1782,9150296712868308394014),(1783,1058465771280523436),(1784,56826192049474558835769484),(1785,1040427732599685255),(1788,127005942538390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088310 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332c038899d0c61 0x81c586818501a2 0x28402a80c104de 0xa3400b80470a9a) (w 0xd424f87570852 0x27408280590a8e 0x2fc16e87a4817f 0x9c41c87570852)) (q (w 0x16401a849f1902 0x9e04e8047020a 0x2f4402780df1151 0x1d640d584290f4e) (w 0x332c42c404f90a6 0x6ac02a86df0942 0x30e205fc8530eb2 0x311c66f865f04be))) (q (q (w 0x2fc27f850510d6 0x75c09a818501a2 0x9bc5538377040e 0x218442b804f0182) (w 0x1542a5809d004e 0x1642a380350a9a 0x11c08280a11902 0x22645bf4027802e)) (q (w 0xf4086409d93b6 0x28d432f8d0902ba 0x13fc282886b0b96 0x954001824910c2) (w 0x3064b9855c817f 0x61408c80bf09ce 0x6ac1bb809d01da 0x21743ac804f0852)))) (q (q (q (w 0x164640854b10a6 0x28402a80470886 0x99c00b854d020a 0x151c01a802704d2) (w 0x31401e8d08809f 0x17c201ec111022a 0x1b8c3928a3719ca 0xa3414983370cde)) (q (w 0x27205fc4430942 0x444056814f007a 0x1941248c11017e 0x127c2a581850232) (w 0x414050805500b2 0x99c11780470a9a 0xf612a803504d2 0xf407480ed0139))) (q (q (w 0x9c1338269009e 0x5e00b80350a9a 0x232a013c583074d 0xa0400b403d8b5a) (w 0x21453a4017806a 0x13e0448df2808f 0xbe4032c9050dc5 0x2b5c43a88430996)) (q (w 0x34843b24085803e 0x216042878c8143 0x332c57b82cf08d5 0xafc056c27b04ea) (w 0x153401385470942 0x1d8a05fc035002e 0x157c2148415146e 0x1ae436086db0dfa))))) (q (q (q (q (w 0x11d43cd40c38706 0x704235861f05f2 0x313c6658cbb051a 0x1b2a06fc0c305ea) (w 0x1e0c3ad8c4b0852 0x9c04280df10e6 0x226c5ca408595ae 0x37e10289db0a9a)) (q (w 0x2fec4678a4f11a1 0x100c21a88771216 0xb9c06186bd1196 0x37c17a80590706) (w 0x15340428081040a 0x320400b8ad70a96 0x9d413d80bf0a8e 0x26c46a34059806a))) (q (q (w 0x30dc5db84351336 0x154312820501be 0x9d402c8885003e 0x1534013803504f6) (w 0x233a02cc0350502 0xc2423540858b3a 0x1284211891f1996 0xc246338d52817f)) (q (w 0x7ea013c0270622 0x158a061cc89148a 0x220206fc3a50b4a 0x1da073c9d31496) (w 0x160c69a40e997c2 0x16f40e340fb8b0a 0x7c407d803504ce 0x3ee2c381ef0b06)))) (q (q (q (w 0x40600480130201 0x373a089c4dd0ab9 0x2a0a090c18702c6 0x482099c901025a) (w 0x23da02fc05f00ae 0x274c42941219abe 0x240c43f40e781ce 0x53e17c8986826b)) (q (w 0x4b451d897509d5 0x2314099886a82ab 0x58e256886882bb 0x163c4c5828f0759) (w 0xeba0b2c1f50762 0x3ec294417981f6 0x60e07d8a5282f7 0xe6a0d8c0fb0889))) (q (q (w 0x3ec00841b381f6 0x3607d800c8023 0x149a003c0fb000d 0x3ec36a41b781f6) (w 0x73607d869e8383 0x2d7a0edc0fb0e21 0x3ec29c41ef81f6 0x7ee07d871a83e3)) (q (w 0x30da10ac0fb127d 0x3ec637422581f6 0x92607d8ac0844f 0x33ca126c0fb0b5d) (w 0x3ec1ab426b81f6 0xad607d86d88563 0x1c9a15bc0fb1ad5 0x3ec5a142d381f6)))))) (q (q (q (q (q (w 0xb7607d8c0685af 0x10ba171c0fb183d 0x3ec185432181f6 0xcae07d8bc28617) (w 0x282219ac0fb0e91 0x3ec684434981f6 0xab607d82ac86a3 0x30e2174c0fb05d1)) (q (w 0x3ec67a435781f6 0x72607d81c886f3 0x372a1bec0fb08ed 0x3ec1b5439981f6) (w 0xca607d832886d7 0x11aa199c0fb0665 0x3ec1b4439b81f6 0xe9e07d85a286d3))) (q (q (w 0x17fa08bc0fb022d 0x3ec08743af81f6 0x2ae07d80aa821f 0x15c205cc0fb0171) (w 0x3ec14343b581f6 0xf4e07d83f6850f 0x2b210ec0fb0439 0x3ec05f40ad81f6)) (q (w 0x3ee06c851c817f 0x8cc1af827b0ff1 0x2c0c14783450682 0x9c40de88b2868b) (w 0x846140821087af 0xf861c6838f1229 0xf9e0cd827f10d9 0x221a1f4c2810eb9)))) (q (q (q (w 0x179c27f852d1556 0x9ec30082270cbe 0xe2c6d28bfb0b96 0x10821fac38d071e) (w 0x1ae403d84290da6 0xe2414083810eba 0x21b41f3834f0716 0x22541fa88a104fe)) (q (w 0x12c282888687ef 0xa0408c813d0eba 0x22841fb88550e72 0x37ba1fac89507ea) (w 0x21521fbc27506be 0x153c09583f702aa 0x22541c6838b09c2 0x222c1fa834702da))) (q (q (w 0x32e403d83e882ab 0x221c2a4888307d3 0xe341c483e702aa 0xe241f441559116) (w 0x126444343e7871a 0x63c1f388830a92 0x207c44581550f56 0x303c128885482ab)) (q (w 0x9ec13a8119025a 0x26f440f87ab09d6 0x1cec52b86dd0a1a 0x2284441888701ca) (w 0x55401f85450a86 0x22541c6838b0712 0xe341c5835c82ab 0x9ac10d87a084a3))))) (q (q (q (q (w 0x1f3c2a5864f074e 0x22541f98dd102aa 0xd760aa87cf0a9a 0xf9e0aa854d0f9d) (w 0x13fc282882f1141 0x48c4de87ab09ca 0x12a4244870f0dba 0xe2c1c48433113a)) (q (w 0x2ae440f4123871a 0x152c44588870246 0x21541f388830a8e 0x1f3c44a83f306ba) (w 0x5543e7805902aa 0xe341c585d28247 0x9fc1c1886c82ab 0x12a424486e30d86))) (q (q (w 0x22421aec38d0712 0xe241b941238246 0xfcc4ab4373871a 0x48c41d881f1122) (w 0x2ac44843e7912a 0x220c0cd835d05ea 0x222c2a587cf0256 0x20ec640886d0a86)) (q (w 0x22721aec81f0246 0x3021aec35d07ce 0x222c56b81550a0a 0x2e428d82850846) (w 0x36e445083130736 0x167c3e387691996 0x221c091883b1902 0xe2c08940c186ba)))) (q (q (q (w 0x3435b4113871a 0x20bc4c18011000e 0x141428388a10f56 0x1d740d5811309fe) (w 0xe1c1ac83211116 0xd744438c8110da 0x154c308400d8846 0xfcc55c80ab053e)) (q (w 0x48c41d8895103e 0x28a2008c0c106ba 0xfcc55d865706a2 0xa7c30882ec8183) (w 0x1adc104829c8227 0x44c30c82ab0e66 0x16c58881b306b6 0x1734261800d0136))) (q (q (w 0xfcc19485f71576 0xd74091883b070e 0x319430a400d8022 0x3600688948023) (w 0x20ec00680c11129 0x2242006c8910246 0x207a02dc00d00b2 0x22743c2831316fa)) (q (w 0x12241b980d10956 0xe341c488831aa2 0x3204dc1231076 0xd346b240c180b2) (w 0xa0440a875c8227 0x1f3c0cd8b7d01a2 0x20ec640886d00b6 0x556448888b0246))))))) (q (q (q (q (q (q (w 0x207c0aa82c30731 0xa3c2f887250d16 0x556006838d071e 0x27441acc07513b9) (w 0x1f1407c86b70482 0xbd448286e30136 0x5544cd8c5701a2 0x21b402d87cf0336)) (q (w 0x48c41d888b1902 0x16e44a8891103e 0x1eac1bc83f7067d 0x180c44a869b047e) (w 0x150c01f88871142 0x21b41c680c10f9e 0x3444e805b1902 0x2244091883b103e))) (q (q (w 0x9445a983e08137 0xfc3e788871142 0x3402d80590a86 0x2274448809b10aa) (w 0x167c0f780ac801b 0xe1c44888950137 0x36006881f00b6 0x7cc6bc814503ad)) (q (w 0x21d202dc203195e 0x40c15740c19902 0x12207cc2c909be 0xb6c1d483f1074e) (w 0xfcc095868701f2 0x81c10485cf0442 0x3e60018005053a 0x48e1f985890d0d)))) (q (q (q (w 0x48c0058267137d 0x173c1f9820b0256 0x5a2091c0f9053a 0x306415587130162) (w 0x36042db81d9080a 0x1244df839307e2 0x192a058c12b081a 0x12c46a4835700d2)) (q (w 0x151c0ef80b10016 0x173c11083f30256 0x48c1028c8101f2 0x2bac05c40b1853a) (w 0x2c22f803f0366 0x5e41e883b707e2 0xfcc26183290d1e 0x15e407cc0b10722))) (q (q (w 0xfc400183bc8247 0x2c4261868f08a2 0x5561f980f9074a 0x192c100812b0779) (w 0x3e41d280b106de 0x48c0aa810f07e6 0xe0442940f9807e 0x1a0435786b90662)) (q (w 0x124c60641238d06 0x151431d861a82ab 0xfcc0aa83b30366 0x2b520aac03f0162) (w 0x1401980310c7a 0xef430d810309fa 0x151419a82db181a 0x2c41f9843315d6))))) (q (q (q (q (w 0x11640f2403382aa 0x1ccc60686190776 0x23c1d180330366 0xfc058839107e6) (w 0x1a607c83ed00d2 0xfcc03483a9011d 0x4ac2ef861a80d3 0x3032047c069074a)) (q (w 0x2c401981b30256 0x912019c08f007e 0x1554343840d0016 0xb6c10d826709be) (w 0xfcc03c83d5076e 0x3e403482590162 0x1502019c033011e 0x113a034c56502c2))) (q (q (w 0x1fc0e780a70002 0x2c0c072841f00fa 0x17456c882d1942 0x128c14b4001801a) (w 0x145457f8aa10146 0x210c3d2801b0cb2 0x21143f58851106e 0x1bf4006805d0002)) (q (w 0x1b04340814d0db6 0x99419d837f0d72 0xeba000c05501ce 0x2a7a03cc07516ae) (w 0x32c169407f86be 0x28e0fe8006811f 0x42053c12b0a9d 0x1a1a051c6270146)))) (q (q (q (w 0x4f409c813b0256 0xd7c1b180a30552 0x5c2051c629098e 0xa9c55840b1920e) (w 0x1ae417582f10702 0x5c4058868105ea 0x20411f893100ea 0x5e2065c20513b6)) (q (w 0x2d5c19540f98c42 0x40e11f8a07178e 0xcbc6b48a890921 0x29a422a817882ab) (w 0x14643de86450b52 0x2baa0b0c39d0596 0x1f520d9c3f30e16 0x2e040c988b70a8e))) (q (q (w 0x1f320fec8730f16 0x6943c1875b0322 0x80615e8878834b 0x223443781ab0ebd) (w 0x8de0c082368437 0xc440ff84bb0b2d 0x25e42ba42458b4e 0x4ac20682a90d32)) (q (w 0x140456d42518bc2 0x8da12cc00d0a06 0x377419a42378112 0xa5e095864f1ba2) (w 0x4241e482c104b1 0x1ad42ad855f0c72 0x41447088d1096a 0xfcc676429d8c5e)))))) (q (q (q (q (q (w 0x1ebc20685730272 0x7ea09cc0f1061a 0xd0c5e38dc700fe 0xa54585407f8682) (w 0xae41a5897e852b 0x92417b8331084a 0x16ac361866f0dfa 0x17bc0d587250e46)) (q (w 0x191c6d386010ed6 0x218c17182930c8a 0x26fc5f1822f046a 0x202447288e9111e) (w 0x110c43c879311a6 0x7c2a580590a6e 0x12a4250800d0a9a 0x7c25184ab094e))) (q (q (w 0xa9e02c88490a9a 0x43e08783a10de1 0x44437e81ad084d 0x2dc3a281c5008e) (w 0xd3c343896d0176 0xe8428f846d05aa 0x15342a58601059e 0xb6c2c48462808f)) (q (w 0x20c40878047075a 0x12841f9829710b2 0x12a43cc85470a96 0x23bc2a6801f0956) (w 0x7c25488e910fe 0x2b2023c2a70a9a 0x239402380b78942 0xfcc0d78ab88177)))) (q (q (q (w 0x9d415a41118a96 0x4443c98867038b 0xa9c0238b310176 0x153400f84a10956) (w 0x151c08888c8808f 0xeb205dc5471196 0x151c01e42a78c02 0xabe1f988c88557)) (q (w 0x2c2ef846308bd 0x2e2a6854b137e 0x6ec2e1810f04ce 0x152c14b88c90b7e) (w 0x153400f85470556 0x16fc13381ba857b 0xa5c15e85bd1192 0x7c2a382ab0a96))) (q (q (w 0x2ec15582af0a9a 0x153400f8547008e 0xaae02c88c88177 0xd42a380470176) (w 0x152c02c88bc808f 0x2ec43380508177 0x12ac461878b006a 0x7c02388b70952)) (q (w 0x12842a585470a9a 0x16f42ee8000808f 0x8d468182f5015e 0x137c323843103c6) (w 0x5e427e85a51b8a 0x13bc27b84fb0906 0x115c657839307d6 0x4ac22083f31056))))) (q (q (q (q (w 0xd7c1b183348003 0xdb205dc12b0e32 0x1a241aa87bb026e 0x1be4282812b0232) (w 0x341a0f1c7010d16 0x1ebc1a3837f05ea 0x1c0436182a903c6 0x78e2a880811182)) (q (w 0x23040f1852b10c9 0x1c0436185510102 0xafc59880be83c7 0x78c2ae812b0ab6) (w 0x14142a880811182 0x78e24388ac817f 0x8b601a827f0459 0x1d942a587d700f6))) (q (q (w 0x12a454e42358a86 0xd215ec8e913ce 0x96c11342d58d8e 0x2d24585827b0cbe) (w 0x34b4113c543007a 0x474025871709fe 0x21a43f187bf0ee2 0xd42a5854900aa)) (q (w 0x2e0c3e642db846a 0x1e743a782f784fe 0x1c0436180350f96 0x150c2a58d190abe) (w 0x8d42a480550952 0x266c1838592861b 0x81413a8b7d0be6 0x20da1a1c7a50663)))) (q (q (q (w 0x3441a186170662 0x152c03d8815057a 0xaf601a854900aa 0x204068834d0609) (w 0x1d5c68b811d0663 0xaf43ac874d0ed6 0x1c04345830d0b72 0xd42a58d190abe)) (q (w 0xb6c11a84a90a86 0x1d5a15ec54900aa 0x1dac55a89930662 0x1d643a7811d082a) (w 0xaf4186cb7b0852 0x152402a82db0952 0x150c01a854b1a32 0x367453542bd846a))) (q (q (w 0x23aa16dcd630a2a 0x2b43dc4331815a 0x157c25083310a2a 0x2fbc47243439a86) (w 0x2b464d834d8a6e 0xd46778b0901a6 0x1284186855e86ab 0x34642a4805506aa)) (q (w 0x8d42a180350a96 0x346427f8343057a 0xaf42a180350a96 0x9d4695430d846a) (w 0x1daa1a1ccef1612 0x68459085c71622 0x2dec21487590686 0x156c2ae84a10846)))))))) (q (q (q (q (q (q (q (w 0x152c68c8747061a 0xaf411a8543006a 0x3442bf8d668343 0x345c30b828f15b2) (w 0x1d443b3801b023a 0x10a459487590e9e 0x157a00dc00d16f6 0x1e7c0b88129048e)) (q (w 0x29ac28887b50f4e 0x157416d8d410a2a 0x34642a480550036 0xaf411a85430a96) (w 0x6e00681a10d16 0x8a403d83fd0121 0x138452a87b50e9a 0x6c32481a10cee))) (q (q (w 0x157c25184a70aba 0x8d42a1854b1a32 0x246006854900aa 0x1f43a887671a45) (w 0x185c37380e301ba 0x1f6006811d1a2e 0x1fbc279807b0235 0x3403e885f0eb2)) (q (w 0x3765c182fe80fb 0x1f43a7854b0f96 0x157c2ae80910a26 0x152c68c854900aa) (w 0x1a2c36182350a86 0x5ec570407d8342 0xd0c3af84d703b6 0x6c03e84230852)))) (q (q (q (w 0x6e15e8235006a 0x15fc3ad828f0225 0x2b640688d671902 0x1d3408e8d170c2e) (w 0x2df203ec7590e9e 0x20dc4f380918626 0x2054416861701a2 0xbda089c07b0dce)) (q (w 0x46e3e580350a96 0x1f436180350226 0x6c380868b0cde 0x150c68c8235057a) (w 0x44e2a5854900aa 0x279c06880910f49 0x1ec3738815105a 0x19bc03e811314aa))) (q (q (w 0xaf400d87010d16 0x1542708035046a 0x150c2a58d190a92 0x1f66828a548037) (w 0x1ec40a86171929 0x1c0436180dc8123 0x1ddc21484ab0abe 0x1f404887d70f96)) (q (w 0x34642a4805509c2 0x3762a585430036 0x10a4089c4ab0abd 0x8b20bdc7d70eee) (w 0x68602a807b0226 0x217406086810a45 0x1a0437b81a10852 0x78c05680348343))))) (q (q (q (q (w 0x10a42af81e38942 0x1bdc0bd81a10f1a 0x346400d80dd0d02 0x152c2a1854900aa) (w 0x2dec08987748343 0x1a0437b81a10f66 0x34642a4805501ba 0x37600d85430a96)) (q (w 0x320443a830318d5 0x325c46786810d72 0x5ec06b80dd0226 0x152c2a18d190036) (w 0x264a0d0c54900aa 0x1ecc08e8229882a 0x10a402a80d710ba 0x346402a817b0342))) (q (q (w 0x6c06e82bf0a96 0x46a0bdc5490a86 0x1b0c345807d0122 0x346402a84e10e02) (w 0x15242a1801b0a96 0x5ec5ec878c80fb 0x152406e82bf00fa 0x6c2a1854b1a32)) (q (w 0x2a6c114805480fb 0x1d3c3a6811d01ae 0x1d94050874b0eb2 0x152c68c801b00fa) (w 0x1f62a480550a86 0x2465f18a210bf9 0xc445fb82210811 0x37604880348143)))) (q (q (q (w 0x11a08dc53711ca 0xa541b5411d84fe 0x22b408e84cc82f7 0x23ac28280350a9a) (w 0x22f429b88e502f6 0x1f740968dea823b 0x5ec4758505023a 0x239408d803510c6)) (q (w 0x2b4a08ec8bd0a6e 0x1bfc4b341a1801a 0x8862188609093a 0x2b6403a81190205) (w 0x6641624229905a 0xbac17a88fc845b 0x10645e4848c846b 0x8144264247882a))) (q (q (w 0xaf61148034852b 0x1caa162c065143d 0x3433242db801a 0xbfe0068b3485ef) (w 0x36a186c00d1959 0x3427940db801a 0xd5600684108687 0x1d02006c00d0191)) (q (w 0xa3c16f40a38146 0xb7e19780548193 0x10a1aec12b0c9d 0x151c0ef404382da) (w 0x63e0c78dda83bf 0x972066c1ed0199 0x1640884195832a 0x6460c882c48223)))))) (q (q (q (q (q (w 0x2b6212ec2090bf1 0x1232162c0e5089a 0x2a5c0b986db082e 0xdae06b88f7169a) (w 0x3ac1a8809d053d 0x9140228b7d1a0e 0x152418989d1040a 0x16e4428409d806a)) (q (w 0x3440b94245916a 0xd404e8b7d00ea 0x1a2c12288eb0626 0x1f942a4855f0e02) (w 0x2762a188d10a96 0x27ac0eb84391b1d 0xd418989330812 0xcc4250809c86e7))) (q (q (w 0x9fc44081950f36 0x1f942a488b50286 0x2762a188d10a96 0x66c3b9827d1101) (w 0x150c468809d0332 0x27601a854b0fca 0x66c0a1c92d0225 0xc0c1b58c811102)) (q (w 0x66c47b88b50f36 0x1dca0cccc811102 0x34440a83318502 0xa04594855e86d7) (w 0x66c1b586810dee 0x205a1c3cc811102 0x2df463a82c304ea 0x66447583871336)))) (q (q (q (w 0x23442a587e5006a 0x150c2a4809d0242 0x157c0a987288333 0x66c45a80e5048a) (w 0x27409088d110a2 0x152c3f281990a86 0x9fc440409d8a92 0x29a204ec035013a)) (q (w 0x15dc1848121817a 0x814201419986f6 0x9d415888eb0337 0xc4440b424584f6) (w 0x91613a82450612 0xaa4176823d0069 0x1c5409c43878146 0x15d43d78719027a))) (q (q (w 0x186440b823904ae 0xe1c1898307061e 0x64c19d879b0146 0x2204154816d1146) (w 0x96c00841399902 0xaa401a823f067e 0x23aa008c8f110d6 0x8e4303826306de)) (q (w 0x189c40582ec8473 0x23fc0b742578552 0x8f41a387410232 0xaa4176825701a2) (w 0x8f601a8c811102 0xc4440b823911e1 0xcbc11e80110612 0x1f8403088f6847b))))) (q (q (q (q (w 0x2ec5d7879b13e2 0x7fc0bf80ef068e 0x189c176825704a2 0x220415488a3094a) (w 0x274095840d1902 0x15ca030c54711a2 0x50409f817f19da 0x446338baf0472)) (q (w 0x4ac04e840d00c2 0x8f43f282a9065e 0x151c0d488d08023 0x22043ff80ef0f36) (w 0x4409c87e51902 0x68c2a388d080c3 0x1f9403081370f82 0x320444080110272))) (q (q (w 0x23ac01988f08023 0xa1413a808c80c3 0x88c19a408d8a8e 0xbcc2fc82c3011a) (w 0x14015802918a2 0x1c82014c5450a86 0xa043cd87731ac6 0x974221803501e2)) (q (w 0x143f288f700c2 0x1542a38543007e 0x6945a0402b8a8a 0x9ec16e822f1952) (w 0xd4040828104de 0x82400480031902 0x1860148547025a 0x1046f681a51309)))) (q (q (q (w 0x97401a86e50502 0x1f8c02e834f0c06 0x320401580610f9a 0x1542a380050006) (w 0x6443c0402b8a8a 0x3443ac88d70476 0xd412e8281085a 0x150c00288650066)) (q (w 0x3204429854500aa 0xae2a3802b0f96 0x1ec12e80d112bd 0x286407087630066) (w 0x1f541a780350502 0xac462885b10e6 0x140018c810412 0xa42a38543007e))) (q (q (w 0x21e45a088ea8057 0x9ec1a88ca9034a 0x80c1378281045e 0x320445e812d006a) (w 0x150c2a380090006 0x1f740158029007e 0xac431802b0a8e 0x77c0df81148057)) (q (w 0xbc4499883f041a 0x74c07884d50dd2 0x146408313008a 0xa7c19540458056) (w 0x2efc54983e505e6 0xa401a80030406 0x1f54073815480c3 0x25940a5880d10b6))))))) (q (q (q (q (q (q (w 0x12842b0828f058e 0x21dc29d86e908fa 0x8bc0198c67086a 0x9bc50c8bbf043a) (w 0x16642cb856f006a 0xfc00280031902 0x1542a3854319b2 0x11401580290a8a)) (q (w 0x184017803101a2 0x48c24887dc811b 0xb1c0a5880d01ce 0x11f43748561051e) (w 0x10d443b83090a76 0x336401f80051902 0x11401585470a86 0xac59880068057))) (q (q (w 0xc1378bbf045e 0xd401780d10052 0xc2a014c061011a 0x22bc28b84e3047e) (w 0x138c21b85988057 0xbca017c2090062 0xa401a802f06f2 0x1a041b6402f8412)) (q (w 0x15b40c383830d72 0x4641ee82ad06b6 0xadc21a88f910ee 0xaa404080230a8e) (w 0x15cc0788033101e 0x150c10484a505ea 0xbc0ef80290a8a 0x2394017c0351902)))) (q (q (q (w 0x24c429b880e8063 0xd4101803117c6 0xc2a18029005e 0x218c56488ea8007) (w 0xa040d2402990f2 0xc61f98610805f 0x4142a8827f15ad 0x6ea022c0350502)) (q (w 0x153400b879704da 0x5600a854b06ee 0xdbc0d7800b021d 0x5c13d82e707e6) (w 0x2e13a82410a96 0x5c49883690b7d 0x81c2a5804f01da 0x2c00a80050112))) (q (q (w 0x86c24a876d0ed6 0x110c4fe4005833e 0x562b783f319fa 0x1142eb80050069) (w 0xfca002c5511902 0x16fa027c49500b2 0x1e5c1508bb100c6 0x152c5f1854d002e)) (q (w 0x67c24a881d0016 0x6ac43c887b009e 0x154464085d7000a 0x5e6d38005808a) (w 0x39400a841f0a5d 0x352200ac3f30ade 0x8fc105404f986a 0x28642ef85ba80c3))))) (q (q (q (q (w 0x99c1c983910b2a 0x18e13481d903ba 0x77403180490495 0xd2024c1d90726) (w 0x7740ec8391141e 0x774030870c80c7 0x18c02481d90722 0x9041f740498dea)) (q (w 0x13fc32f8c0080c3 0x100c07a8dec80c7 0xd41028beb16fa 0x1f341c182f50fba) (w 0x1dda044c54d1902 0xbd417c8a3112b2 0xd413f87cd0706 0x1b0c04487c90fba))) (q (q (w 0x1d3a044c54d0e02 0x2242ae84291b4e 0x2262a2854d0fae 0x23612d825f00c5) (w 0x18c070c5cb0fbd 0x15142a480891802 0x2cc45d140638a9a 0x1e74046806306e2)) (q (w 0x1f540448c010a0e 0x15142a687d70a92 0x22660988ea80c7 0x18a046c8e51616) (w 0x9545e240ed84a6 0x23941af860e81e3 0xd411f87bb141a 0x47c07882e716ae)))) (q (q (q (w 0x152405380ed0232 0x2cc403185450a9a 0x7041ff859681db 0xd40568105892e) (w 0x167c61f812d10ca 0x34e4076806304a6 0x412076c06301da 0xd445e80ad0b3e)) (q (w 0x4162a48889117e 0x165c2c883ff086d 0x29c05684970382 0x30fc2a2854d0a92) (w 0x23417341158b3e 0x13fc01a8275022a 0x1524598810501da 0x232408a8034811b))) (q (q (w 0x268a046c545011a 0x2d5c08c80b10196 0x1e32076c875047e 0xbd418189a30856) (w 0x3b442e812d0162 0xb9c43a876500f6 0x9d413d827f0502 0x233c45b88c9006a)) (q (w 0x18c2a285491196 0x35140b740ed811a 0x18c2a480d101ea 0x2df2082c0ed011a) (w 0x36b4380411585c2 0x3d40828bcd1a4e 0x10d443b8bfb022a 0x18c2a48081040a)))))) (q (q (q (q (q (w 0x3d619780ed011a 0x251404980390abd 0x19cc0a686750dfa 0x36c35c86bf0d82) (w 0x3541498a8b0706 0x2104214807b05f6 0x200446188730ec6 0xcda01cc12d0252)) (q (w 0x359c14989451456 0x1ab40b880751b9a 0x2142049c681029a 0x130458580db85f6) (w 0xe0c1ca804b09fe 0x41604986b90a56 0x414439836504a5 0xd3c63640398072))) (q (q (w 0x5ec04488eb0a56 0x3d429b88e910f2 0x15342a480a70072 0x3b404680630a8a) (w 0x8144f481148073 0x24c35c852081eb 0x21ec6e0812d01ea 0xe421b88bf11ca)) (q (w 0x9ec13f828105ce 0x15342a480a704ea 0xd404680630a8a 0x28ec4a680768073) (w 0x29040c787ba80ef 0x21aa049c35f06c2 0x41627f85051616 0x4543618a850705)))) (q (q (q (w 0x8b42ae80d10e02 0x214c3ac81050852 0x9ec13f828105ce 0x218c432803504ea) (w 0x370403f410590b6 0x10dc44b87bb0126 0x9ec1738b57047e 0x63c2a2854d014e)) (q (w 0x94c08c80f1006a 0x2340768039020a 0x47403fc54900c6 0x15242a2854d014e) (w 0x23e43dc412b81da 0x4ac13d807f05ce 0x63c01a811901e2 0x3b401c810504a6))) (q (q (w 0x1fe2a48063011a 0x1d8c5ab81190095 0x9ec140823f1a4a 0x1fc45f803504ea) (w 0x2340768039020a 0x2c2025c54900c6 0x1ec08c80cb184e 0x34943b1887316ae)) (q (w 0x9ec140827f047e 0x230c01a88bd04ea 0x36c058407f917e 0x23ac6b181190196) (w 0x7445858b57145e 0x141427f823f0982 0x2d742ea40b1806a 0x239444b8093043e))))) (q (q (q (q (w 0x9fc17380b1086e 0x29c13a827b0502 0x12c27f85450a9a 0x3b401c810500fe) (w 0xd42a48063011a 0x12e5e782f08073 0x46409688f910d1 0x21cc096885280c7)) (q (w 0x23613c8ce880ff 0x23464682811031 0x15142a680350b82 0x1fec1eb408d8072) (w 0x9dc13e85c116da 0x15342a280351486 0x15344668039011a 0xf7201cc5450072))) (q (q (w 0x2322046c2cf0586 0x88c1a840939afa 0x65c3b640b184de 0xf0443f40cb98be) (w 0xe540cb8a3081b7 0x12341e1855e81db 0x416288830d0686 0x108c095c6fd0225)) (q (w 0x1aac06483dc8273 0x156c39887010c02 0x105420c89ca8193 0xd520a0c5b90226) (w 0xf2c00c821903ee 0x42c07d8dc90c72 0x19ec35586f70e5a 0x1b454886e30db6)))) (q (q (q (w 0x2bca00cc2fd01b2 0xe421b88e517e6 0x18842b1414b807e 0x13fc56441558c82) (w 0xc245f8864482e3 0x7c02a8885031f 0xe42a741918072 0x281427a863e833f)) (q (w 0x68e3f480390802 0xe7427c8a050c89 0x11840d141ab8c7e 0xafa069c0d30caa) (w 0x6720d1c03903c6 0x12bc53e88c300c6 0x1322031c03900aa 0x263c22181330836))) (q (q (w 0x12bc06b86851186 0x1046a6854300c6 0x68c2a3803900aa 0x1d4c5ba823480c7) (w 0x1e4c182820501a2 0x1e0c096834f006a 0x18c3c3878b0f36 0x150c01f8c810006)) (q (w 0xe402a80411a9a 0xb12031c1a30a8e 0x110c09681330836 0x320c19341339186) (w 0x12bc3c5879b13c2 0x18c15283db0266 0x150c6a680550082 0xe40d18547007e))))))))) (q (q (q (q (q (q (q (q (w 0x3d411f846480c7 0x22b40e0c035033b 0x74e14d8039115e 0xa6c47781c111d1) (w 0x1e4c0ce8d568383 0x74c0e084af006a 0x68c01c80030536 0xb4159813a833b)) (q (w 0x1efc01a80910a7a 0x23bc4748443087e 0x7c25788c311ee 0x15bc18d402d8072) (w 0xd46ab80910452 0x1e2c3cd84430c06 0x7c020802d0f32 0xfc031819d054a))) (q (q (w 0xe40d185430a8e 0xe428b80f2805b 0x12040d140418a86 0x9d408b402d805a) (w 0x644020406384f6 0x3ce01681a30942 0x21e4431834f096d 0xfc4e489c1040a)) (q (w 0x332c45e41919902 0x554184853b0322 0x303a0c8c03f0a86 0x219443186c5123e) (w 0x52453e419d825a 0x52622180d7033a 0x22f20cec5430046 0x22fc3628c0f123e)))) (q (q (q (w 0x8c2a18191033a 0x5545fb831c8323 0x151c01f89df1b4a 0xa6c08082ec833b) (w 0x128401c8309031e 0x52a080c1a30a8e 0x40414c418f941a 0x12840ce81910142)) (q (w 0x3cc01681a30a86 0x4b42cf88628143 0x6464de8bb88203 0x29f416286830836) (w 0x134c66384430202 0x14401a41018a86 0x150c08081550292 0xe6a080c03f0046))) (q (q (w 0x36943ee81550d8a 0x744645414993be 0x283401a819d847e 0x9c461a41c182aa) (w 0x191c57982230646 0x46c01a80df0b3e 0x52408081c10072 0x3cc05085430a8e)) (q (w 0x12840d1803f005a 0xd405687928143 0xb6250802d0142 0xb401a8c81005d) (w 0x23a2016c1a30a8e 0x22b2017c8ef0066 0x352050c8af0066 0x21e405982811aba))))) (q (q (q (q (w 0xcd43b7837b03be 0x2cc405c803504ea 0x8c25084af005e 0x150c050854700ba) (w 0xcc3ca40d58072 0x68c2a180d50f26 0x46429e402d805a 0x2ec206aca7d006a)) (q (w 0xac11f837908ca 0x22bc4568035040a 0x23a206fc03900aa 0x180434840f380b2) (w 0x1efc4b18b47051e 0x4d408c84ff010a 0x29f438e86df1ae2 0x1b8c36e80d70d16))) (q (q (w 0x230c07983bf0fc6 0x37c6408039119e 0x368c4754085805a 0x21e40bd80f38112) (w 0x16429b88e510c6 0x4060428c81033e 0x37745f1822512f1 0x14dc4728dd1006a)) (q (w 0x406080819f00b2 0x35c18180650915 0xaac3eb88750886 0x32040428101116e) (w 0x1f8a032c02d01be 0x283a042c87f032a 0xd421b88e50762 0x243436d85cb091a)))) (q (q (q (w 0x1f2080c303152e 0x194c292852d0642 0x18e41a3859b0cba 0x1804361890b05de) (w 0x44c48d87010df6 0x46e18181010846 0x28fc1a781950f95 0xc0c2a5811b013a)) (q (w 0x2cc411283408237 0xd1c30e865d09e2 0x1c0430086c305de 0x40421181131236) (w 0x152c042811b0606 0x25c04e41019902 0x21418181010227 0x2e8a042cc810a96))) (q (q (w 0xd413a827b022a 0x21406880d70fba 0xb406f80650a96 0x18e42cd8b54810b) (w 0x24143718737091a 0x35c1818035040a 0x2143eb88cf1192 0x37c032854b018e)) (q (w 0x1b6c54b4065805a 0x21cc03f862a810b 0x67c02c811c81bf 0xe0c060410180ca) (w 0xbf410980c18d72 0x233c421882107b6 0xb408088b70556 0x40601c8065003e)))))) (q (q (q (q (q (w 0x46e42781410fc5 0x19409acc81189d 0xe40ca801e8347 0x76664088388383) (w 0x19400f81c10282 0x1b020e0c02d0072 0x172c513890d0272 0xec40428dae8273)) (q (w 0x105409586a8810b 0x44a095c7e718c6 0x9fc3e641138272 0x1f243ef80350226) (w 0xb408d81a30382 0xe4080854b003e 0x107c545411380ca 0x30208dc7e70526))) (q (q (w 0x46c42e82290d02 0x210c46582fd006a 0xf6c08987d7119e 0x19400f81010a96) (w 0x2332032c039005a 0x19603280450556 0x111c6b040c1814e 0x2ae414a84b08203)) (q (w 0x23bc1f980350227 0x46e01c80a711d2 0x172c48684230285 0x2ef403541a38606) (w 0xa54055832d011a 0x68c59888e5006a 0x1ae640802d0072 0x44e1f980390225)))) (q (q (q (w 0x23c2079c0f310c5 0x44c45f81a3817e 0x154035803501e6 0x44c01a41c18072) (w 0xe445788ad03c7 0xd41018d7283ef 0x25e458b85730ffe 0x2fc45f41ff8552)) (q (w 0x4456781ff11ca 0x70420681f700d6 0x46c06080c70606 0x46032802d0072) (w 0x2ac126829f0061 0xc61f98abb04ea 0xb641f98a790441 0x15441982a9110a))) (q (q (w 0xe445788ad0072 0x152c063805d032a 0x173a008c0650022 0x1a141d8890b148e) (w 0x35c09689011326 0x1ac0f187d680d7 0x233c1818039114e 0x232c45b8c8110ea)) (q (w 0x194016885d1192 0xabc465406b8022 0xe4032806b081a 0xf4c018406b8022) (w 0x1ac46588c9006a 0x460328011111a 0x152c46581e31191 0x320457e80c70352))))) (q (q (q (q (w 0x248a008c0650022 0xfcc0bd406b87e6 0x23dc47788e90157 0xb446188690202) (w 0x46e0088a8700ca 0x666d983b10031 0x217c43180d907e6 0x6a601c801f106e)) (q (w 0x7c09c81a702f5 0x6209cc02d0072 0x3cc34e88e101b2 0x6a4080813910a2) (w 0x6601c801f005a 0x22f41f980851b65 0xb400c884101b2 0x2a1c01c801f00ca))) (q (q (w 0x6e200cc11b0022 0x156c06486f70876 0x13fc41781c2810b 0x32406c80848193) (w 0x23c44258da5066a 0x22fc59888650202 0xb4543811b0032 0xe4008801f00ca)) (q (w 0x326640887e8033 0x962079c0110269 0x15f452c82c10796 0x424085855b1ac2) (w 0x1b6c33d86f70e5a 0x3646d78a910dc6 0xec40358d828213 0x7c06c810b8212)))) (q (q (q (w 0x3204439411b8072 0x3cc0ec811b026b 0x44032802d0192 0x320443d40c98032) (w 0x6600c80c901e7 0x19e437e8d610539 0x32635e86c11216 0x46e1f982970069)) (q (w 0xfcc14b41a791d2 0x6e601a88490353 0xb409c80c90705 0x6e406c81a7150e) (w 0x4400f80650032 0x6a445e40c98072 0x6403280c9006a 0x23c46c982d28193))) (q (q (w 0x70c2828923026e 0xd406c80850762 0x2394598884b0212 0x32406088bf11de) (w 0x7c032802d150e 0x21600c80390022 0x306042801103b1 0x30406c82fd0215)) (q (w 0x7c032802d034e 0x21400c80390022 0x21409a808501e6 0x16fc0fa81ba8033) (w 0x1b8c355803501f6 0x232403583b100da 0xbf401c801f01b2 0x2322036c8cb1086))))))) (q (q (q (q (q (q (w 0x1b446580858236 0x1940168019119e 0x6540ec40198022 0x152c02e8039003e) (w 0x3061b182d280db 0x504036408f811e 0x7c032802d00ba 0x4401c80190a96)) (q (w 0x1ec140876480db 0x1ac01a83b11396 0x1f5c17e88cb1192 0xf6c03688cf1086) (w 0x19401680190a96 0x6601c8011003e 0x1804602406d808a 0x43c0dd843b02ca))) (q (q (w 0xd403585c30b7e 0x19401680851192 0xbf401c801f01b2 0x64038806d119e) (w 0x152c46640118022 0x1b446580190022 0x1540e980408023 0x6601c801f0006)) (q (w 0x1a2c48080d510d1 0xefc3f186e301ae 0x37c3e640419186 0x1ae0378c4e80cb) (w 0x1f244288c330f49 0x1aa036c0b31082 0x293c462406b8606 0x2163718737143e)))) (q (q (q (w 0x101c1a7899510b5 0x1ba032c06506fe 0x1ac04286c30706 0x151c00c8041007e) (w 0xe401680110a86 0x37b404b406f9902 0x1bc06b87e50f9a 0xe4020806d1902)) (q (w 0x642a3803f0a86 0x1b22036c02d0022 0x2d3454b81730db6 0xb4640887900ba) (w 0x1be2a180330a8e 0x23a403780d700b9 0x151c2a1806d0066 0x1f32036c0110032))) (q (q (w 0x36403283830452 0x1b0c345827f05fa 0x10401a82fd010a 0x151c01f85430072) (w 0x4400c806d01b2 0x1b6c0ac4041805a 0x1745a68a9702e6 0x23a46c180d90a8e)) (q (w 0x6403680410066 0x36a020c0110a86 0x19600885471902 0x1b644081930fc9) (w 0x283a037c06b1329 0xec401a89f51bca 0x24bc3ee80858e5a 0x34408380d7149e))))) (q (q (q (q (w 0x7f4221806d00de 0x151c01f802d1902 0x442a1803900a6 0x1bc036409780ca) (w 0x14c01f854303fa 0xe404b83db00ca 0xd413f80110a8e 0xcc640820080a7)) (q (w 0x150c2a3804100a6 0xe445740418022 0x22fc03788f080a7 0x35c3ef406591de) (w 0x150c640806500db 0x1040298547007e 0x150c01740658022 0x2192017c0650022))) (q (q (w 0x23c443d80bb078a 0xc45f87df1662 0x151c1dc8543007e 0x219408c834480df) (w 0xd41e28ca7029a 0x17443d8b4d152e 0x1bc05988bf11e2 0xfc305854300d6)) (q (w 0x1941dc8053005e 0xbe02080110a8e 0xbc02e819310f5 0x4402080650a8e) (w 0x151c020805300da 0x2a1a008cc810022 0x18dc14782f518ae 0xd438e872d0cc6)))) (q (q (q (w 0x287c30186dd0db6 0x1e643c980330886 0x21431b402f8f16 0x1e4c6fc82f5125e) (w 0x1e6401684430c06 0x443cd80390f12 0x10401987928083 0x1e6c01780d107b6)) (q (w 0xb43c5819f007e 0x443c180390f12 0x2054140874a805f 0x1e240168153006a) (w 0x44144878d0072 0x16e44e381728083 0x1043bb405382a6 0x443c1802f0a86))) (q (q (w 0x1ddc6fc82608083 0x150c14483db01a2 0x3da032c0110072 0xbc2e5806508ce) (w 0xf6c06880110f06 0x37e2032c0390082 0x24a401c826105ea 0xa243cc802d0c06)) (q (w 0xc401a406b8022 0x274035803904c2 0x10406883db00ca 0x1ddc01785430512) (w 0xbe00887830072 0x1e4a018c0590f25 0xc42a5817b07e6 0x1e4a020c011005e)))))) (q (q (q (q (q (w 0xc42a580350226 0x1b3a032c011005e 0x289c48686c10846 0x1e6c4968d6080d7) (w 0x1e2c0328c4f0082 0x151c2a5878d0512 0x440168783005e 0x4600887951902)) (q (w 0x187c2788a0502bd 0x150c00880390e86 0x302c05e8214805f 0xe41bd85770612) (w 0x5b40cf40418022 0xdec090857680cb 0x2cc401c8117004e 0x1a844148a6880db))) (q (q (w 0x2cba037c03901a6 0xac41ce8661053e 0x5e2042c039004e 0x734066409785ca) (w 0x332c03e81cb1796 0x150c0088285123e 0x2f605981de80fb 0xa1466583d917fd)) (q (w 0x3260088039123e 0xf7a066c0390331 0x11c427c84db140a 0xe41ce81ab0c7e) (w 0x6ca069c5430022 0x315a06ac0390b4e 0xd206dc1151ab2 0x22f206fc31101fa)))) (q (q (q (w 0xd406d88631a6e 0x19400182e70612 0x5b4008802d01be 0x36e01c805501ae) (w 0x4206fc2170665 0x8c01a834d123e 0xcd206dc0db00ca 0x2cc406680f39b4a)) (q (w 0x36e008803901b6 0x214c36182f90705 0x287c69b86e3106e 0x5344fc40f781ae) (w 0x210442d82f918c6 0x3de06b80f710e6 0x191414783cf0519 0x122c21d808d07ba))) (q (q (w 0xe74016866b131e 0xf8c45f408d8022 0x32ec43d886511e2 0x1af41bf40fb8066) (w 0x218c04682f9069e 0x2f407d887911d6 0x441ce8065007e 0x15406d80f701ae)) (q (w 0x2cc4079802d0072 0xe402a80db01ee 0x9c68340db805a 0x4401f82e90072) (w 0x2f8c3a982ec804f 0x2cc417380350612 0xba4013853711ca 0x369401f80110072))))) (q (q (q (q (w 0x9e06d816d00ca 0x8fc0e88bb71975 0x96c19540f7831e 0x1d8448b8075140e) (w 0xb411f80f700a2 0xe4013801f01b6 0xd40088065031e 0x3dc29b80dc81ef)) (q (w 0x440138065031e 0x25ec0ce402781b6 0x18fc2fd85751632 0x18fa06ec0390546) (w 0xb9c28c81670516 0x167c2b48183081e 0x176c28d8c3f0af2 0x2cc401980b91622))) (q (q (w 0xcd207bc03f0046 0x41e06e80fb84ea 0x1940ef80f7006a 0xe406d80271662) (w 0x66c00840278022 0x21d40a7885c80cb 0x37c146809d0282 0xb42cf85190966)) (q (w 0x35c01385430022 0x36e0f4803900aa 0x36c25984371489 0x440f480650b3e) (w 0xd6405840db8072 0x2041028cb105ea 0xe6c191807c81bf 0x36c06f827b187e)))) (q (q (q (w 0x35c013816d0022 0x1f601a803900aa 0xe42cf83170185 0x4401780350187) (w 0x35e13a839a805f 0x1f4017801104f6 0x21e2017c035004e 0x1f645688c9032a)) (q (w 0x9c2a18039005e 0x21ec0ca88ca805f 0x150c00881af01b7 0xe402a802f004e) (w 0x13f404b800081bf 0xfac27b83291036 0x3541f98d490726 0x62a184e10c5e))) (q (q (w 0x150c0b6801101b6 0x15406f8035012f 0x35601780270072 0xe40008097115d) (w 0x34c01a816d0022 0x1f4017802701aa 0x9e01c80270a86 0x1f241ed82f90255)) (q (w 0x30c0cd87d70f96 0x2fd40aa803503de 0xb40f687df13be 0x1f4401c87d30022) (w 0x1f3402c8bf900b2 0x22f2017c02700b2 0x5ec475807d88ea 0x23942a3854b0556)))))))) (q (q (q (q (q (w 0x9c01687dd115a 0xbe01c802f0a6e 0x22d204bcb8f0069 0xfcc5d780bf00de) (w 0x19c45380850552 0xe400f8055114a 0x24b2033c0111662 0x13fc0af855b05ea)) (q (w 0xb401c8461104a 0xfcc465406f8022 0x108c17a81428187 0x19c008891f0192) (w 0x202069c547116e 0x103404b406f80de 0x25e59880850072 0x68c3b482870521))) (q (q (w 0x167c48f825b1196 0x214069809707e6 0x152c59885470102 0xe0a042c01100ba) (w 0x36417c808d0d7a 0x19c0d7887b1096 0x4402e854b0a8e 0x19e013802f010a)) (q (w 0x32204bc1110069 0x21403382e70646 0x1742a3854b1662 0x582033c02f004e) (w 0xe741cf80390aae 0xb2c0af4085955e 0xe7401c808517f6 0x36414640858022)))) (q (q (q (w 0x1b0c4d0808d01fe 0x156c38086f90df6 0x218c04288eb0112 0x9d415a804101ba) (w 0x152c01a88c91662 0x22b447288790a8e 0xb401c80670fba 0x9e01780270022)) (q (w 0x4457e80971195 0x7ba017c027008a 0x151c01f814913be 0x369c0d24041831e) (w 0xbe013802f0a8e 0x151c3ee819310f1 0x9c01780451192 0x30741ed40279902))) (q (q (w 0xbe008803901a2 0x14c01a80650efd 0x44016859f005e 0x1ddc01c87890f06) (w 0x1dea016c0270062 0x9c01a827b04ea 0x9c2eb878d005a 0x29c016c0270f26)) (q (w 0xc60d78794805f 0x1160138011005a 0xc8c05f806f0f35 0xad411880c907e6) (w 0x1e3401c802f008a 0x2cc4013878b0bae 0x9c3c98011005a 0x9c0188010805f))))) (q (q (q (q (w 0xd2018c0270f26 0x152c00887950002 0x9c016802f0062 0x664080270f26) (w 0x1e1c008809b0069 0x9c00087930f2a 0x51c10381d68003 0x20c29e8931028a)) (q (w 0x1e46b3401183e6 0x5bc0b982bd0232 0xa043a74027847e 0x20543ac402d8852) (w 0x45406881530502 0x216416a82751292 0xd4040803900aa 0xac0e98624805f))) (q (q (w 0xc601a802b8072 0x4601e84a90021 0x341a018c0350062 0x116000829b060e) (w 0x5cc13d82751bad 0xc4040805902a6 0xbc02280350056 0xae02c80390a9e)) (q (w 0xac06883991335 0xd401780450502 0x1d41a7895e8057 0x9045fd826f013a) (w 0x32a443b843501a2 0x8144ed8001022a 0x9cc030808a805f 0x32c461a80b104be)))) (w 0x10b45d88437005e 0x401c832f05aa 0x17c20500b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,15100993671),(2,9664471073),(3,98967590600839),(5,8671010142375350837387),(6,284753715308032907483388592154),(8,5030609577711690525418784377479255),(10,581901642305443158900370497567),(11,794657),(12,1843286),(13,986390583445758096),(15,14362787926),(17,1843409),(19,5801351034986839339982626343870486),(20,76170813002788934685261856),(21,5030609577710362035543420547891231),(22,788216802718654494),(23,4685778891495555990236999184547871),(25,1058472921126355058),(26,174),(27,37782510945687009954848800),(28,215),(29,65288156192370657376477319),(30,1117021365481447511),(31,2072801),(32,1121520015293440030),(33,981886983817388059),(34,127006143865013),(35,105565331382361),(36,94018043199622),(37,100617462005910),(38,129208187363533),(39,1058456975187476648),(40,119858848456794),(41,240186967199421528212232200214),(42,14362820694),(44,15503450227),(45,71032730817071915745009831),(46,10604134430),(47,544751651554746562367504605217),(48,1062978719373975691),(49,127008693977263),(52,41875245956621063265960714267067056268),(53,584344272127807535089669562400),(54,75264155680202495146426482),(56,12214255649),(59,299616248522722925113529073690),(62,69521277971270496760299607),(63,8043645209524696244251),(64,15503646784),(68,1135033564565086301),(71,68613440133636077340803186),(72,71032730812568316050530419),(73,1035951072483721249),(74,65288783350142316842197135),(76,824242854582894678),(78,16913227900),(79,859166961513258265664530341919),(80,1013429777288020054),(81,842273747042017394),(82,581898014015761143377825095703),(84,6899902032168378056819),(85,1139539913844932722),(86,136904701575343),(89,123707273224246),(91,136904701239385),(92,9187518998982495109234),(93,539800496930583644039686439026),(94,1013415481489375286),(96,56523739206624817309761650),(97,1040456323525656672),(99,1499200),(101,70730683554865774145839137),(102,1121516166265086066),(103,27808651527870649867649046),(107,1121523312889290920),(112,139104127008798),(115,1135012671697158205),(116,299610809352780439751368302624),(118,614076294640216609290952581153),(120,12550774938),(121,981902378591912050),(122,8523413676187060658310),(123,75264155680202495414739058),(124,9187582042779671871669),(125,8043744285425413718130),(126,6863017558368448749683),(128,309514329630174497402702463008),(129,1058448728514576526),(130,67797768039999964398932169738355474454),(131,616563660842491507351013884018),(135,9150643533480057020530),(138,1040432131384664214),(139,1040455221061714088),(142,1035947773277397089),(145,86747511944776467148521504),(147,1581201),(153,41210489731766357379974837376227991574),(157,1022419930287661190),(165,128658431549555),(166,3383607),(168,8043618172539877081231),(171,1927667096901656607),(173,708156714351824009264122552334),(174,5111707018196975146580953457221654),(177,856729468851422489244722987090),(181,138550546129020),(184,8154023889911033585696),(189,139103993348314),(190,85222285762590),(196,2398328948755641057297),(197,1121520014421336178),(198,9150449855604658192552),(199,136904902975603),(200,15385102521464531795994),(205,1121523313090666671),(207,15034171550),(208,247614305093047990154204168202),(215,1121525515335147634),(216,1013429226861772953),(219,9298280536465255104627),(221,8671010163816297185394),(222,106115020071065),(225,1053962170041901149),(226,810744151469711474),(227,128654941479084),(228,6899906538517992513686),(232,1103511113872875695),(234,2900067),(237,1121515617918664857),(238,124804368777350),(239,123707944304754),(240,14905419600110310195234),(242,873797843311214726),(245,1121523315909263513),(248,1139532215182966941),(249,129205704024239),(253,98968060395688),(263,8486322025257252274310),(264,788216806677946401),(274,842273747646120104),(275,626472621396772303073706713175),(276,708172733763010338040922243103),(277,29319698144460634224582678),(278,436899743470370833),(283,581890458266250539640495882354),(290,1135044007577378940),(291,26599578129812475840028694),(292,98967590625448),(295,129207314784426),(304,69521499733057129358295071),(306,864778000343646272),(309,1058444880022667423),(321,123158188490785),(326,14564114486),(331,8670987648018593210482),(335,100617462112370),(337,102816485367922),(339,124256760275058),(340,102816619585650),(342,604181540218852525506794217586),(346,810742502202269810),(349,1135035764461666505),(358,2535600816705977789725482202652727),(363,1013431425616593053),(365,14942407690241203429452),(366,873797295501803662),(367,14362001467),(369,1121498023584948377),(379,1823976541990764550),(383,15089702383366206349318),(384,1441218405574451232),(394,869297544567718041),(403,916113412467674390415538610231),(408,138550210166800),(410,8043744285425212391538),(412,824254950485975175),(414,5111781306087595831887849329680471),(420,842272098110136459),(425,129207784661197),(427,98967590600871),(429,119861331779735),(430,124257364779122),(435,1008911881392586785),(437,86447494049672091845001247),(441,9187464943690929594521),(442,8043645194136902647841),(443,716158662683549838),(444,102816619585711),(445,1121515066753458290),(446,1044956624149086402),(460,12081062063),(462,136905640812658),(463,16376160370),(464,139104664068210),(469,136354878693581),(474,1013415481824919616),(482,309512515282083774287235506198),(483,71334297747797115429912608),(486,8486524694388450672815),(494,134154512908402),(505,129208120270962),(508,139104597401693),(511,9187537021627140530343),(516,1121499123901980838),(517,15100969135),(518,8338910223695779127410),(534,6863013050369298194547),(538,103916131229862),(539,15705333875),(557,37783212025555599678210098),(560,139104933027954),(562,69823841746828046554751146),(564,4665484103398464278820578323070990),(567,57128423450335020332531856),(573,455616342022563348727372857480),(578,846816880043695580120248672326),(586,1008911880251637793),(603,455617246170867498827846516767),(604,104584701379487791386869786),(605,75264192524140601371189414),(606,539798078636118969273008988295),(607,819754099772031030),(625,1058448728514551943),(628,105564860842000),(638,124258908258418),(661,1441220604597854240),(667,15436898419),(670,9150643509288452178040),(691,1017928977057505394),(698,15705358563),(708,71032989125549185368973426),(728,614088687900872197106937569428),(729,55012581589788971782889498),(732,13023797680638599102495),(735,581901641973829659772786368626),(737,123157383340128),(743,1058473471284658290),(773,138555109695602),(777,9297807598024261525520),(790,623996741834566266351730892914),(817,13651153631026661179442),(819,15772237997),(821,3449143),(822,3514655),(832,3383583),(837,3547423),(841,846779546028261515),(842,1040455773099180175),(843,6490985159134950370192605347315744),(845,37783211917454912755327005),(849,36574286156372784414244886),(851,124257498996850),(865,3547457),(867,837770147750289523),(877,3383639),(880,3514711),(886,3514715),(889,8265123215508995792923),(894,3514721),(900,1540278906819624975),(907,436897544447148049),(911,287236849089221411937397956634),(922,107214867447922),(924,1058449279075868826),(928,842273747041992818),(971,8671010166015588909170),(990,115461405974642),(1005,1053928079074238523),(1012,134155587002482),(1019,1139547609687826589),(1022,56524034345510701504708722),(1023,842273745968218226),(1034,1288047087694561297),(1046,10551929453568162258958),(1047,1139531664151781490),(1050,138551015858300),(1068,9150593984536695742522),(1075,1121515066619011186),(1080,824258247879999602),(1083,134702456807590),(1086,1098993770350157938),(1150,19647258430245742634549270),(1154,238048629948448),(1155,157784281120800),(1157,3449209),(1158,71334297747781722267123744),(1174,194068164837408),(1176,1058448728514674830),(1178,37783396492986989851140125),(1179,1058439931279917086),(1180,1896063827473735702),(1188,837768498281513018),(1208,3383643),(1212,1058448728715944075),(1218,36574286084320138514333728),(1219,309519768837001462063827255318),(1223,3449175),(1230,9150593984536427307062),(1232,3416445),(1233,9150593972441799458873),(1246,3416411),(1249,12765664863547799822362),(1256,1040432130981970062),(1260,1135035759427330109),(1261,15503745190),(1262,2398328948755641057294),(1263,136904835317790),(1264,86441553801713007995387935),(1271,12987052816778589241376),(1272,1135030266030686301),(1274,3383667),(1275,3039553),(1277,104576695600647841765384221),(1283,1058448728514699406),(1288,9298275992726473170974),(1290,455612715245090992391564951686),(1296,129207784136843),(1299,1441218405574565920),(1304,9150449851754554531870),(1306,139104060407989),(1309,11585073225236054728730),(1332,981904030141407378),(1334,1008923976825790611),(1336,3579082729848245288992),(1344,100617461899411),(1346,9150449853955188408377),(1384,1121530462130856089),(1395,129207783481387),(1413,139103993299125),(1420,1058448728716075162),(1432,169),(1437,12617964804669589348383),(1447,309521584107429388863228280864),(1451,102816485294234),(1471,7158124910807975280774),(1475,76473561110659443088392348),(1480,1878064273109434418),(1484,1121508470421790873),(1489,810742502202261534),(1491,824256600088977543),(1495,102816283992218),(1496,1040455773099180166),(1500,12765664862997775466522),(1521,8670987648018593210506),(1522,1058470170803527855),(1525,98967791845406),(1527,129207784300717),(1533,139104597401788),(1543,1058465771280498856),(1547,12802603403636021887036),(1562,124806650757288),(1565,9150566931049000927325),(1572,102816283967549),(1579,1040432681274720431),(1584,8523413693229625106566),(1585,11437499272096421175318),(1586,1022419932166848682),(1594,824254950418882710),(1600,193),(1612,86871284777103),(1613,126455918198952),(1620,7158160958848662446218),(1623,1058470171944280203),(1624,6863017558368784269427),(1626,8043613682685285965914),(1628,26297162157928485549760526),(1629,136905574113464),(1633,1121530462734844057),(1638,8043744286519219970071),(1640,29319661151888348744564767),(1641,1540340479806816278),(1655,136903694557337),(1677,7158165463548002771082),(1691,284753715345052498618726211606),(1703,8043618171438351753274),(1710,126453501124623),(1715,819734300642762767),(1734,15975272211790069907487),(1735,986391134678147211),(1736,11437814554856864014358),(1743,702640711069343775),(1746,173),(1747,145),(1750,1950127362490720288),(1759,123158188507169),(1764,12987052816778924843040),(1766,1116971880478400527),(1767,864778000343892001),(1768,129207784399021),(1769,9335151504415446753448),(1774,8670987648018593210537),(1777,129207247470767),(1784,56826192049474558835769484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088310 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8fc34a837908c9 0xac465885d1262 0xd40408205005e 0xae02c80390a9e) (w 0x3262018c1190b65 0x2d4057818d012a 0x40c58c87390152 0xa34000823f0062)) (q (w 0x7841a583808063 0xc040b980e305ee 0x4a438086c30d16 0x10a438b855f024a) (w 0x1fac4228d670eae 0xe400f82b90502 0x19413a84be80cb 0x20e413d8031106e))) (q (q (w 0x213c421899d1096 0xe40158059006a 0x216402988528063 0x394029406581ca) (w 0x1be01c8067803e 0x16e4342893913dd 0x1bc43f887b004e 0x1642a780350022)) (q (w 0xac00f803101ca 0x14ac04e406f8072 0x13fc35c822700f3 0x1dc4416822d0d02) (w 0xa0425480e51b9a 0x153c01a84a910fe 0x7c037806500b2 0x19601880390056)))) (q (q (q (w 0x21fc2dc824713dd 0xc4072806500ce 0x19601c802b003e 0xe400f8907004d) (w 0x53435c8a26804f 0x232c013885d18c6 0x19446788751346 0xac00f803101ca)) (q (w 0x32c2013c039006a 0xc4c10284090336 0x2dc115402b8002 0x7c41b885301ca) (w 0x14c14640318072 0x7c05684a100cb 0xa34056406f8072 0x76c11f824e8107))) (q (q (w 0x2b4037886f10f6 0x7c018808301ca 0xae00080390056 0x153c01a802f0101) (w 0x13a2017c0590072 0x14c2dc855f0852 0xb7c05b808301ca 0x28d2018c0390056)) (q (w 0xbc01840538ba2 0xe42a780350056 0x48a015c02700b2 0x210c416834f0526) (w 0x12ec03d885d013a 0x8fc1248a3505c6 0x199c2cb8765045e 0xffc140824f0b9a))))) (q (q (q (q (w 0x135c0ed837d07d6 0x232c2cf827b015a 0xac4538875111a 0x153c0008035004e) (w 0x2e8a013c0590072 0x2842015c275008a 0x18dc6e4860107f2 0x1af4360890b0dfa)) (q (w 0x1f340158a310706 0xe43e987e30952 0xd3c22d402b80b2 0x171c1478a11013a) (w 0x10d40308c5717f6 0x15bc654830710ee 0x10b413a8bb11746 0x9ec3e88001040a))) (q (q (w 0xbe02c87cb0072 0x1f4c25480e100d5 0x2d3c04e40318072 0x28c43e480311422) (w 0x12a401587cb005e 0x1f4c3ef87cd0fc6 0xae01c805904f6 0x24dc3618b0b00f1)) (q (w 0xdf4127870117d6 0x128426b81db0abe 0xac01689df015a 0x1f443e687df0fae) (w 0xd401c854f004e 0x722013c0590002 0x401c80550132 0x32c418789488057)))) (q (q (q (w 0x47c067402d8002 0xc64838228805f 0x9a022c1f10fed 0x7a013c0591b7e) (w 0xb2015c0390056 0x24c2016c94903f2 0x16c0e483390116 0x4654802d047e)) (q (w 0x3264054402d995e 0x8fc5f284fb0206 0x5b429b886300b3 0xb40f9885680b7) (w 0x14dc0b6805b005b 0xb740758c7480b7 0x1860008ca916fe 0x4c1c980490b89))) (q (q (w 0x10b404580610027 0x2122024ccaf0002 0x21e447484a900ce 0xac02d832f0092) (w 0x5b42a78caf04ea 0xd401385370072 0xb601680588057 0xa04013802b1191)) (q (w 0x16a407c402b806a 0xdcc140805880b7 0x16629b800103e6 0x326a024c2810091) (w 0x76c323864500b6 0x11a444982f51732 0x5b401c80011aba 0x26004801280b7)))))) (q (q (q (q (q (w 0x164024828100b5 0xd40158bef06a6 0x14dc01c816d0a9e 0x27c40144013804e) (w 0x16f40c285c7035a 0xd404382411442 0xcf401c854f0002 0x3bc63a8c0f1502)) (q (w 0x14dc5f7854f02f6 0x10b401c8055004e 0x122014c001006a 0x14dc01a80290a96) (w 0x2324013811d004e 0x152c3ee4029804e 0x4c01380290057 0x128403e88c88053))) (q (q (w 0xbb460782c915a2 0xc4c077824501fa 0x154000803517de 0x14dc0bd80390a9e) (w 0x12408e88c88093 0x4c0158029004e 0x3bc0e44013804e 0xd401c854f0122)) (q (w 0xcbc01640298002 0x4c01482810a96 0x9c29b803517de 0xa60728d368027) (w 0x5c009802711c9 0x2c62009c0271192 0x2f8c6ee82251442 0x7ac51840278a86)))) (q (q (q (w 0x2784435402b85ea 0x214411488c510a2 0x21044fd87a4805b 0x6dc2b640498166) (w 0x64009405989aa 0xa3c5c886828033 0x3d4175836b0ade 0xc1028307022a)) (q (w 0xfc01a816b0002 0x20d45ab405b8026 0x106c5dc815d0232 0x1a144de898f091e) (w 0x214401680e50d06 0xfc01a816b00b6 0x6422180130a86 0x1c943458172805b))) (q (q (w 0xa3c4e885f100ea 0x15bc06882eb0482 0x2ec402583071952 0x9ec102811713b6) (w 0xc000803904ea 0x6422180350026 0x30ec072802e8097 0x2cea017c84f0f7e)) (q (w 0x1bb40ad8049083e 0x1c94391868b0dc2 0x110c01786030bd6 0x106c08c81908093) (w 0x205465c853d0d06 0x110c3b88dcd10d2 0x20b202dc0e5006a 0x1c8c34586e10e12))))) (q (q (q (q (w 0x180c2f580618e4a 0x2cc072801500b6 0x150c2b780490502 0xb400c84430026) (w 0x1e9202dc0350096 0x14346a782db0052 0x305c4e140298a16 0x15ec0ea87070052)) (q (w 0xbc024804301ce 0x4cc43440298886 0x394030402f81ca 0xa040c487588087) (w 0x10c1938853150a 0xa405980e5005e 0x150c01f805b0122 0xb400c84430026))) (q (q (w 0x2b2014c0350096 0x401a802909aa 0xc63040298026 0x177c1e3402d8072) (w 0x180c016884b05f6 0x21ec47780350296 0xa421b818f11e2 0xa6009803f0046)) (q (w 0xd3c6078307096d 0x401388630d8e 0x21e401f88eb0a6e 0x150c472803504ea) (w 0x1e92013c0130052 0x24d403b802f8166 0x1c7c0174043869e 0xc6466186010d36)))) (q (q (q (w 0x10c4748b31181e 0x244431812d069e 0x21e401a8275004e 0xa429b88e511d6) (w 0xfc2a180010886 0x14aa013c0190026 0x180c42d85ed13ee 0x15bc4618693051e)) (q (w 0x66c6548c57086a 0x465a8205005a 0xfc462888910e6 0xd413a88bd00a2) (w 0x216a014c0130a86 0x230a017c9870062 0xbc17a82fb03d6 0xd40148841199a))) (q (q (w 0x21cc45f88c5117a 0x150c0008039004e 0x9e00c8013007e 0x22040cb83310069) (w 0x14d40344029807e 0x17c0a880570a62 0xb1c14089d11b3e 0x10d462b82410d26)) (q (w 0x30d41838a811952 0x150c000827504f6 0xe5c1028547007e 0x4c0138081005a) (w 0xb401a402f806a 0xbe009802f086e 0xc60cb82810ed5 0x9c0178879006a))))))) (q (q (q (q (q (q (w 0x10e1408758805f 0xcfc392828f1b19 0x1dc4309835f0bd6 0x8fc1408d9f01da) (w 0x151c2b780150086 0x64221802f00e2 0x8c01f818700b2 0x9d413d81170002)) (q (w 0x12601381970026 0xd3c3b886130e3d 0x65c0218281025a 0x4011818700b2) (w 0x9c01780710052 0x10e009803f0032 0x10a004c00f0011 0x4c2a180490122))) (q (q (w 0x107c0ba400f805e 0x1b845ab848f0232 0x1c94391823f0d16 0x15bc00a85eb10a6) (w 0x9c017807101ca 0x2ee200ac0190886 0x1fc006809f15ce 0x180c00a809110a6)) (q (w 0x6400787f310fe 0x164014802f00e2 0x8c01f8027030e 0x9d413d81170002) (w 0x1662006c0130a86 0x1cb40fa86db19a6 0xbec2cd86350d46 0x21ec477814b0c06)))) (q (q (q (w 0x3421b818f11e2 0x394009803f006a 0x110c013802f00e2 0x3644661400d8032) (w 0x180c35888e90cd6 0xd3c38f8a3b0c02 0xd40488863025a 0x14dc47288eb10f2)) (q (w 0xfc2a18001001a 0xbc03880e50026 0xdd2006c019004e 0x150c013800d1b4e) (w 0x1f2a006c0130a8e 0x17ac34987251b5a 0xb4102856f086a 0x1f943e680011952))) (q (q (w 0x284400c87d50886 0x45c01f87d10082 0x150c6d2803504f6 0x4c2a3800d0fba) (w 0x1f2c49b8c48801f 0x198c193864d051e 0x1ae435d89f51342 0xac1e385c70706)) (q (w 0x8c000800f0f92 0x1f943ef87cd0fba 0x1f8c00c87d50886 0x150c3e880411422) (w 0x4c2a3800d007e 0x5f402b8df0801f 0x10d41378c571b9e 0xc1c08a82410502))))) (q (q (q (q (w 0x1f440008ca9040a 0x12842424015830e 0x4c42b681a10dc2 0x142c2848723025e) (w 0xb34193871f09fe 0x840864027869e 0x4ec10384e304de 0x2446328b57018a)) (q (w 0x9c3e589370422 0x3c0c3801500e2 0x284401a827b022e 0x1f543f280410fc6) (w 0x1f0c3e68da50fbe 0x343ee87d90fa2 0x8c01f85470032 0x3600080130a86))) (q (q (w 0xe400383571761 0x36640800c800f 0x814183829f05d5 0x32ea007c00d0002) (w 0x340008319073a 0x6f413883348027 0x5600680010072 0x3c00cc27b01f5)) (q (w 0x2aa010c00d0072 0x1f6c0744027801a 0x212c43288ef0386 0x154013802990f6) (w 0xae01a80210072 0x166c2c482a70c65 0x58c24483b10b9e 0x242c1f9810f0876)))) (q (q (q (w 0x1bec01486db12e2 0xac4f8855b0dee 0x11c01c8055001a 0xae0cf80350042) (w 0x12e4465843b021d 0x1ae437986db12e2 0xac34b88b710ba 0x11c01c8055001a)) (q (w 0xd9c0cf80350042 0xa402a402b806a 0xac6f180210072 0xd401585c3006a) (w 0x24b2014c03506ce 0x23bc425855b05f6 0x20bc01384ff10f6 0x3401080470052))) (q (q (w 0xdda013c035033e 0x6ec3cb81e504da 0x401c800b0b7e 0x2e00680210e6a) (w 0x219445f82fb0201 0x21ec47788f11096 0x8402380270016 0x9e0cf8029006a)) (q (w 0x9c005c00b1195 0x5c0cf8029006a 0xa40cf80350016 0x2c13d81c48017) (w 0x2e0cf8035001a 0x1a9c1d087e90cb9 0x3bc4384017801a 0x1ef2013c00d0002)))))) (q (q (q (q (q (w 0x2fec1d5853f08e6 0xa600683a11616 0x23a4015c0e91091 0xe4005805510f2) (w 0x39c141819f004e 0xa6005802913e2 0xb61d0837117f5 0x23ac044834f0055)) (q (w 0x15443c886311d2 0x2c00280270072 0xa40168281033e 0x2c4648035001a) (w 0x9aa013c00b11ca 0x67c01a827504f6 0x2e00588e5004e 0x6600680390031))) (q (q (w 0x9fc0054027806a 0xa6009800b806a 0xa4015cda50569 0xa60068b31033e) (w 0x13fc1418a7110f1 0x1145c38053068e 0x135c26781db0aea 0x3344338017008e)) (q (w 0xe7c014819f0002 0x714006800b08c2 0x34598819f006a 0x23ac0448036802f) (w 0xa0443c8863000a 0x67c01a80cd008e 0x5c014800d0016 0x34598819f0056)))) (q (q (q (w 0x2852002c0291192 0x219c3de82d106b6 0x12f41c28271066a 0x6d4093831f002a) (w 0x67c0058b31000a 0x401a800d0072 0xe841568dd2800b 0x3401c835d06c2)) (q (w 0x212c4ec80e88017 0xfcc4f8887b11de 0x340f4835d0016 0x8401c801f000a) (w 0xd400c8283006a 0x7a4047835c8017 0x4dc0138015801a 0x1401a819f0016))) (q (q (w 0x2cc400980fa8017 0xe401a800b001a 0xb44534803a8017 0xcfc1ee81dd08de) (w 0x6040bf817704de 0x2c6411f81d1027e 0xd74151857512f2 0x5e00680010072)) (q (w 0x2e9c3a0813f03b9 0x401c840d0552 0x9423d4019801a 0x5fc0bb820f04de) (w 0xc94078813f0302 0xe419a82330032 0x5c1a4800d0002 0x15d411b8a068033))))) (q (q (q (q (w 0x71a010c00d072e 0x341a48021052e 0x67c00b801903ce 0x5e01a80050016) (w 0xe400b8b31020d 0x2c0028035001a 0xa8c1af83cc802f 0xcd200cc00d06ba)) (q (w 0x2cc400680390182 0x5c00c819f026e 0x2e00280350016 0x1400680c306b9) (w 0x232200bc0270016 0xcd2005c0170016 0x67c0da8277062a 0xe4002800b04e2))) (q (q (w 0x160008035001a 0x140008da70035 0x5e61a80068017 0x13b40b4835300e5) (w 0x369c3538caf09f2 0xd400683f3021e 0x406281ed000a 0x34296882e8037)) (q (w 0x1b8c38081048043 0x16040e7801d05fe 0x334447e890514e2 0x3941a7898513ba) (w 0x23bc425886505f6 0x3402e803d10f6 0x125404e803900aa 0xd400780050a96)))) (q (q (q (w 0xa04002800b0042 0x4c005801b006a 0x2c00d88ca803b 0x6bc465400b803a) (w 0x2e006801d0016 0x2cc40058da5002d 0x13c27b84fc8017 0x5e0068c3503f6)) (q (w 0x17200dc03904c1 0x862a5801d801a 0x6c43c4025800a 0x152c24a800b004a) (w 0x9601a8281000a 0x8aa013c0e50149 0xe402a88e90952 0x154006802710f2))) (q (q (w 0x14012800b0072 0x142a5800d00ba 0x14005854b0126 0x31a012c00b1192) (w 0x93a00dc00b0036 0xdec65481db0482 0x40028035001a 0x9cc13c80168053)) (q (w 0xa600280350052 0x82004c3970011 0x152c01484950036 0x260028009004a) (w 0x2c250806510f1 0xe402a8009004e 0x5a004c005001a 0x1401a8cef04ea)))))))) (q (q (q (q (q (w 0x24000800d10ce 0x142a58093004a 0x152c006805d0016 0x239400588c9000a) (w 0x13e43a040098016 0x340ee87fd0ace 0x3ac53687fe8017 0xaa46c78ba70016)) (q (w 0x401a800d0072 0x374400b400b800a 0x4f400a83f31662 0xd4006826510f6) (w 0x5600480050a96 0x2cc46e8835d000d 0xe62003c00d07e6 0x10ec30083dd0546))) (q (q (w 0x1b8c39b848b0c6e 0x23bc07282fb120a 0x3400880151096 0xe400f8005006a) (w 0x8400480070016 0x2400388cb000a 0x2cc400980d6800f 0x2122003c007006a)) (q (w 0x4600380090016 0x8a4336815710f1 0x7c0088007006a 0x239401c80090016) (w 0x36fc0028021000e 0x1664080050a96 0x72003c00f00c6 0xf12004c0050a8e)))) (q (q (q (w 0x21ec47788f105f6 0x240728865117e 0x15401f8007017a 0x142a180330072) (w 0x2e2003c035001a 0x8c00384d51662 0x1e0028001001a 0x6c42e381710ad9)) (q (w 0x3142d8804d0bca 0x9ec13a8c0f060e 0x8c43c886311d6 0x40ef81bf0a86) (w 0x1401f860b000e 0x1c4728035001a 0xbec1e288bc8017 0x21e443188e911d6))) (q (q (w 0x2c05e800901ca 0x1401f8543001a 0x1e003803900aa 0xe4000818b01e5) (w 0x150c00680071662 0x18b2003cc81000a 0x2ebc05d806d061e 0x103415483970276)) (q (w 0xfc00080390006 0x3400285430066 0x2ec1878d1a8013 0x28c1cb85750486) (w 0xe4001840d0552 0x142a1800d0002 0x2e20580048007 0xcd2001c0090005))))) (q (q (q (w 0x10ec2ec860110fa 0x1cdc245890d0c6e 0x241425081b10dc6 0x23bc16b82fb0ada) (w 0xaec07b8b310c16 0xed401f80230066 0x2f40728001037e 0x320400381df0006)) (q (w 0x3400285430142 0x6400540018072 0x32040ef8001006a 0x1740038005001a) (w 0x60028547001a 0x32a001c03110f1 0x151c019887b0502 0x142a1800d0002))) (w 0x401a8003006a 0x32040028547003a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h39 h55 h59 h88 h95 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2088310 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,(R u98 Z1936 98),Z2965⟩,⟨⟨Z329,Z4078,Z329,Z329⟩,(R u120 (R u88 Z1218 88) 120),(R u98 Z2163 98),Z3460⟩,⟨Z560,Z1412,Z2330,Z3764⟩,⟨(R u111 Z765 111),(R (R (R Z1630 u24 24) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3924⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4021 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R (R u39 Z1980 39) u47 47),Z3007⟩,⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,Z2223,Z3561⟩,⟨Z627,Z1440,Z2357,Z3839⟩,⟨Z792,(R u98 Z1732 98),(R u120 Z2679 120),Z3942⟩⟩,⟨⟨⟨Z184,Z4040,Z184,Z184⟩,Z1065,Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z486,Z4130,Z486,Z486⟩,(R u18 Z1308 18),Z2255,Z3618⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),Z2380,Z3875⟩,⟨Z818,Z1799,(R (R Z2750 u119 119) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2116,Z3317⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,(R (R Z1366 u31 31) u59 59),Z2276,Z3722⟩,⟨Z718,Z1533,(R u111 Z2462 111),Z3907⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u120 (R u88 Z2901 88) 120),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4005 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,(R u98 Z1943 98),Z2977⟩,⟨⟨Z343,Z4084,Z343,Z343⟩,(R u120 (R u88 Z1227 88) 120),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨Z588,Z1424,Z2335,Z3774⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4026 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u39 Z2020 39),Z3015⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,Z2229,Z3578⟩,⟨Z632,Z1444,Z2363,Z3849⟩,⟨Z796,(R u98 Z1739 98),(R u120 Z2690 120),Z3946⟩⟩,⟨⟨⟨Z194,(R Z4044 u51 51),Z194,Z194⟩,Z1074,Z2083,Z3177⟩,⟨⟨Z501,(R Z4135 u51 51),Z501,Z501⟩,(R u82 Z1323 82),Z2259,Z3633⟩,⟨Z666,Z1501,(R u127 (R u111 Z2420 111) 127),Z3881⟩,⟨Z823,(R u34 Z1811 34),(R (R Z2776 u53 53) u56 56),Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1158 88),(R u34 Z2125 34),Z3328⟩,⟨⟨Z539,(R Z4156 u51 51),Z539,Z539⟩,Z1381,(R (R Z2300 u47 47) u61 61),Z3735⟩,⟨Z722,Z1538,(R u111 Z2468 111),Z3911⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),Z2922,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1955,Z2992⟩,⟨⟨(R Z377 u24 24),(R Z4091 u51 51),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1247,(R u111 Z2197 111),Z3495⟩,⟨Z614,Z1429,Z2343,Z3800⟩,⟨Z782,(R u98 (R u65 Z1689 65) 98),(R (R Z2641 u119 119) u123 123),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4031 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1046 u23 23) u53 53),(R u120 Z2054 120),Z3087⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1283,Z2235,Z3593⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),Z2368,Z3860⟩,⟨Z807,Z1746,Z2697,Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1093 18),Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u82 Z1331 82),Z2266,Z3641⟩,⟨Z670,Z1510,Z2435,Z3898⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2787,Z3968⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R u88 Z1210 88),(R u98 Z2145 98),Z3341⟩,⟨⟨Z546,(R Z4161 u53 53),Z546,Z546⟩,(R (R Z1392 u95 95) u123 123),(R u111 Z2306 111),Z3742⟩,⟨(R (R Z748 u31 31) u47 47),Z1545,(R (R Z2511 u51 51) u53 53),Z3916⟩,⟨(R u82 Z914 82),(R Z1900 u103 103),(R (R Z2938 u59 59) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4017 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z986 18),(R u55 (R u39 Z1968 39) 55),Z2998⟩,⟨⟨(R u88 Z399 88),Z4097,(R u88 Z399 88),(R u88 Z399 88)⟩,Z1259,(R u111 Z2207 111),Z3524⟩,⟨Z618,Z1436,Z2349,Z3830⟩,⟨Z786,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3938⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4035,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,(R Z2059 u103 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2250,Z3614⟩,⟨Z650,Z1478,Z2374,Z3866⟩,⟨Z813,Z1782,Z2745,(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2106,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1341,Z2270,Z3706⟩,⟨Z695,Z1528,(R (R Z2456 u47 47) u64 64),Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R u120 Z2795 120),Z3973⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4073 u51 51),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u88 Z1214 88),(R u98 Z2157 98),Z3434⟩,⟨Z554,Z1400,(R u111 Z2315 111),Z3759⟩,⟨(R u111 Z757 111),Z1552,Z2539,Z3920⟩,⟨Z948,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1937 98),Z2966⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,(R u120 (R u88 Z1223 88) 120),Z2166,Z3462⟩,⟨Z564,Z1413,Z2331,Z3765⟩,⟨(R u111 Z768 111),(R (R (R Z1631 u24 24) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3925⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 (R u82 Z1007 82) 88),Z2011,Z3010⟩,⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,Z2224,Z3572⟩,⟨Z628,Z1441,Z2358,Z3840⟩,⟨Z793,(R u98 Z1735 98),(R u120 Z2680 120),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,Z1069,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z488,Z4131,Z488,Z488⟩,(R u82 Z1316 82),Z2256,Z3619⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),(R u127 (R u111 Z2411 111) 127),Z3876⟩,⟨Z819,(R u34 Z1800 34),(R Z2751 u125 125),Z3961⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4059 u51 51),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2117,Z3318⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3724⟩,⟨Z719,Z1534,(R u111 Z2463 111),Z3908⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u120 (R u88 Z2904 88) 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u51 51),(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R u98 Z1944 98),Z2989⟩,⟨⟨(R Z348 u103 103),Z4085,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u120 (R u88 Z1228 88) 120),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨Z590,Z1425,Z2337,Z3794⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),Z2623,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4027 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u120 Z2051 120),Z3016⟩,⟨⟨(R u65 Z434 65),Z4117,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,Z2230,Z3579⟩,⟨Z633,Z1445,Z2364,Z3854⟩,⟨Z797,(R u98 Z1740 98),(R u120 Z2691 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4045 u53 53),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1075,Z2086,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z504,(R Z4136 u53 53),Z504,Z504⟩,(R u82 Z1325 82),Z2261,Z3635⟩,⟨Z667,Z1502,(R u127 (R u111 Z2424 111) 127),Z3895⟩,⟨Z828,(R u34 Z1812 34),(R u120 Z2781 120),Z3965⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R u88 Z1161 88),(R u34 Z2128 34),Z3333⟩,⟨⟨Z541,(R Z4157 u51 51),Z541,Z541⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3737⟩,⟨Z723,Z1539,(R u111 Z2470 111),(R Z3912 u51 51)⟩,⟨(R u82 Z909 82),Z1886,(R (R Z2933 u59 59) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z973 18),(R u55 (R u39 Z1961 39) 55),Z2994⟩,⟨⟨(R Z378 u24 24),(R Z4092 u51 51),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1248,Z2198,Z3496⟩,⟨Z615,Z1430,Z2344,Z3813⟩,⟨Z783,(R u98 (R u65 Z1692 65) 98),(R (R Z2642 u119 119) u123 123),(R Z3934 u51 51)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4032 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,Z2055,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1285,Z2240,Z3595⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),Z2369,Z3861⟩,⟨Z808,(R u39 Z1751 39),Z2732,Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2096,Z3220⟩,⟨⟨Z517,(R Z4141 u51 51),Z517,Z517⟩,(R u82 Z1332 82),Z2267,Z3680⟩,⟨Z671,Z1514,Z2448,Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2788,Z3970⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4069,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1211 88),(R u98 Z2148 98),Z3351⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3745⟩,⟨(R (R Z749 u31 31) u47 47),Z1546,Z2525,Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z2946,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4018 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z997 82) 88),(R u55 (R u39 Z1970 39) 55),Z3001⟩,⟨⟨Z401,Z4098,Z401,Z401⟩,Z1262,(R u111 Z2209 111),Z3525⟩,⟨Z620,Z1437,Z2354,Z3833⟩,⟨Z787,(R u34 (R Z1729 u2 2) 34),Z2647,Z3939⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,Z1059,Z2064,Z3111⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),Z2252,Z3615⟩,⟨Z652,Z1479,Z2375,Z3868⟩,⟨Z814,Z1792,(R (R Z2747 u119 119) u125 125),(R Z3956 u53 53)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2109,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z524,Z4148,Z524,Z524⟩,Z1344,Z2271,Z3716⟩,⟨Z701,Z1529,(R (R Z2458 u47 47) u64 64),Z3903⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2804,Z3974⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4074 u53 53),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u120 (R u88 Z1215 88) 120),(R u98 Z2158 98),Z3439⟩,⟨Z555,Z1401,(R u111 Z2317 111),Z3760⟩,⟨(R u111 Z759 111),Z1618,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z950,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1938 98),Z2968⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,(R u120 (R u88 Z1224 88) 120),Z2170,Z3463⟩,⟨Z565,Z1421,Z2332,Z3771⟩,⟨(R Z771 u95 95),(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 (R u82 Z1008 82) 88),(R u39 Z2013 39),Z3012⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1271,Z2226,Z3574⟩,⟨Z630,Z1442,Z2361,Z3841⟩,⟨Z794,(R u98 Z1736 98),Z2681,Z3944⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,Z1070,Z2077,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,(R u82 Z1319 82),Z2257,Z3620⟩,⟨Z663,(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3878⟩,⟨Z821,(R u34 Z1803 34),(R (R Z2752 u119 119) u125 125),Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4060 u53 53),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3325⟩,⟨⟨Z531,(R (R Z4153 u51 51) u53 53),Z531,Z531⟩,Z1369,(R (R Z2297 u47 47) u61 61),Z3730⟩,⟨Z720,Z1535,(R u111 Z2465 111),Z3909⟩,⟨(R u82 Z903 82),Z1852,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4008 u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u98 Z1948 98),Z2990⟩,⟨⟨(R Z350 u103 103),Z4086,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u88 Z1229 88),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z612,Z1427,Z2339,Z3795⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z2624,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4028 u23 23) u51 51),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),Z2052,Z3017⟩,⟨⟨(R u65 Z437 65),(R Z4118 u51 51),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2231,Z3589⟩,⟨Z634,Z1446,Z2365,Z3858⟩,⟨Z804,(R u98 Z1742 98),(R u120 Z2692 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4047,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),Z2088,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1328 82),Z2262,Z3637⟩,⟨Z668,Z1503,(R u127 (R u111 Z2427 111) 127),Z3896⟩,⟨Z830,(R u34 Z1813 34),(R u120 Z2782 120),Z3966⟩⟩,⟨⟨⟨Z262,Z4065,Z262,Z262⟩,Z1167,(R u34 Z2131 34),Z3337⟩,⟨⟨Z543,(R Z4159 u53 53),Z543,Z543⟩,(R (R Z1390 u95 95) u123 123),(R u111 Z2303 111),Z3739⟩,⟨Z724,Z1541,(R Z2487 u128 128),(R Z3913 u53 53)⟩,⟨(R u82 Z910 82),Z1888,(R (R Z2934 u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4014,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z984 18),(R u55 (R u39 Z1964 39) 55),Z2995⟩,⟨⟨Z384,(R Z4093 u53 53),Z384,Z384⟩,Z1251,Z2200,Z3498⟩,⟨Z616,Z1432,Z2345,Z3817⟩,⟨Z784,(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),(R Z3935 u53 53)⟩⟩,⟨⟨⟨Z146,(R Z4033 u23 23),Z146,Z146⟩,Z1053,(R u120 Z2056 120),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1286,Z2242,Z3596⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),Z2370,Z3863⟩,⟨Z809,(R u39 Z1764 39),Z2733,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u82 Z1103 82) 88),Z2100,Z3221⟩,⟨⟨Z518,(R Z4142 u51 51),Z518,Z518⟩,(R u82 Z1334 82),Z2268,Z3684⟩,⟨Z679,Z1516,Z2450,(R Z3900 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R u120 Z2793 120),Z3971⟩⟩,⟨⟨⟨Z300,Z4070,Z300,Z300⟩,(R u120 (R u88 Z1212 88) 120),(R u98 Z2151 98),Z3395⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,Z1394,Z2309,Z3756⟩,⟨(R (R Z750 u31 31) u47 47),Z1547,Z2537,Z3918⟩,⟨Z917,(R u34 Z1906 34),Z2947,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4019 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R u55 (R u39 Z1974 39) 55),Z3003⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1264,(R u111 Z2214 111),Z3559⟩,⟨Z621,Z1438,Z2355,Z3835⟩,⟨Z789,(R u98 Z1730 98),(R (R Z2670 u51 51) u56 56),Z3940⟩⟩,⟨⟨⟨Z175,Z4037,Z175,Z175⟩,Z1063,Z2065,Z3112⟩,⟨⟨(R u65 Z452 65),(R Z4127 u51 51),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),Z2253,Z3616⟩,⟨Z654,Z1490,Z2376,Z3873⟩,⟨Z815,(R Z1794 u103 103),(R (R Z2748 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2111,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),Z2273,Z3718⟩,⟨Z703,Z1530,(R (R Z2459 u47 47) u64 64),Z3904⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R u120 Z2897 120),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4076,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u88 Z1216 88),(R u98 Z2160 98),Z3456⟩,⟨Z557,Z1404,(R Z2327 u125 125),Z3762⟩,⟨Z761,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),(R Z3922 u23 23)⟩,⟨Z951,(R u34 Z1923 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1942 98),Z2971⟩,⟨⟨Z340,Z4083,Z340,Z340⟩,(R u120 (R u88 Z1226 88) 120),Z2179,Z3464⟩,⟨Z571,Z1423,Z2333,Z3773⟩,⟨Z777,Z1659,(R u98 (R u82 Z2586 82) 98),Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4025 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u39 Z2016 39),Z3013⟩,⟨⟨(R u1 Z423 1),Z4115,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,Z2228,Z3575⟩,⟨Z631,Z1443,Z2362,Z3848⟩,⟨Z795,(R u98 Z1737 98),Z2682,Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,Z2080,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R u82 Z1322 82),Z2258,Z3632⟩,⟨Z664,Z1500,(R u127 (R u111 Z2418 111) 127),Z3879⟩,⟨Z822,(R u34 Z1810 34),Z2753,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1156 88),(R u34 Z2122 34),Z3327⟩,⟨⟨Z532,(R Z4155 u51 51),Z532,Z532⟩,Z1370,(R (R Z2299 u47 47) u61 61),Z3733⟩,⟨Z721,Z1536,(R u111 Z2466 111),Z3910⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),Z2912,(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4011,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,(R u98 Z1950 98),Z2991⟩,⟨⟨(R Z351 u103 103),Z4090,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z613,Z1428,Z2341,Z3799⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z2636,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4029 u23 23) u53 53),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u120 Z2053 120),Z3071⟩,⟨⟨(R u65 Z440 65),(R Z4119 u53 53),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2233,Z3591⟩,⟨Z637,Z1447,Z2367,Z3859⟩,⟨Z806,(R u98 (R Z1745 u66 66) 98),Z2693,Z3950⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4048,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),Z2089,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1329 82),Z2265,Z3639⟩,⟨Z669,Z1504,(R u111 (R Z2430 u103 103) 111),Z3897⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),(R u120 Z2783 120),Z3967⟩⟩,⟨⟨⟨Z287,Z4066,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3339⟩,⟨⟨Z544,(R Z4160 u53 53),Z544,Z544⟩,(R Z1391 u123 123),(R u111 Z2304 111),Z3741⟩,⟨(R (R Z747 u31 31) u47 47),Z1542,Z2488,Z3915⟩,⟨(R u82 Z912 82),Z1898,(R (R Z2935 u59 59) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u18 Z985 18),(R u39 Z1965 39),Z2997⟩,⟨⟨Z386,(R Z4094 u53 53),Z386,Z386⟩,Z1256,(R u111 Z2201 111),Z3505⟩,⟨Z617,Z1433,Z2348,Z3823⟩,⟨Z785,(R u98 (R u65 Z1695 65) 98),(R (R Z2645 u119 119) u123 123),Z3937⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,Z1057,(R u120 Z2057 120),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1287,Z2247,Z3613⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),Z2371,Z3864⟩,⟨Z810,Z1780,Z2736,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),Z2102,Z3223⟩,⟨⟨Z519,(R Z4144 u53 53),Z519,Z519⟩,Z1337,Z2269,Z3697⟩,⟨Z694,Z1527,Z2453,Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R u120 Z2794 120),Z3972⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4072,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u88 Z1213 88),(R u98 Z2154 98),Z3399⟩,⟨⟨Z550,Z4167,Z550,Z550⟩,Z1399,(R u111 Z2313 111),Z3758⟩,⟨(R u111 Z754 111),Z1548,Z2538,Z3919⟩,⟨(R (R Z940 u23 23) u51 51),(R u34 Z1916 34),Z2948,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4020 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R u55 (R u39 Z1977 39) 55),Z3004⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R Z2220 u123 123),Z3560⟩,⟨Z622,Z1439,Z2356,Z3837⟩,⟨Z791,(R u98 Z1731 98),(R u120 Z2678 120),Z3941⟩⟩,⟨⟨⟨Z176,Z4039,Z176,Z176⟩,Z1064,Z2067,Z3113⟩,⟨⟨Z455,(R Z4128 u53 53),Z455,Z455⟩,(R u18 Z1299 18),Z2254,Z3617⟩,⟨Z656,(R (R Z1495 u95 95) u125 125),Z2377,Z3874⟩,⟨Z816,(R Z1795 u103 103),(R Z2749 u119 119),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2112,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),Z2275,Z3719⟩,⟨Z713,Z1532,(R (R Z2460 u47 47) u64 64),Z3905⟩,⟨(R u18 Z890 18),(R u98 Z1839 98),(R u120 (R u88 Z2898 88) 120),(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4077,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u120 (R u88 Z1217 88) 120),(R u98 Z2161 98),Z3458⟩,⟨Z558,Z1407,Z2329,Z3763⟩,⟨(R u111 Z763 111),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z952,(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
