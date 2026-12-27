import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (lf 155659) (lf 96768768688270) (lf 6241869851) (lf 10201284632)) (node (lf 10035389090457605750792) (lf 31339772715033) (lf 136904835915977) (lf 12483264570)) (node (lf 102814874558603) (lf 127007486189767) (lf 876635) (lf 16107143280)) (node (lf 96218610196615) (lf 114912858316945) (lf 3547567) (lf 96218610196615))) (node (node (lf 10134610055) (lf 97318524493969) (lf 123709890928797) (lf 131951865233436)) (node (lf 117110136316053) (lf 9150449853405433594024) (lf 68727060930605) (lf 1876163)) (node (lf 10671546511) (lf 14027399367) (lf 3162371) (lf 10671546511)) (node (lf 3825606697) (lf 1744981) (lf 3375457) (lf 3825606697))) (node (node (lf 11476787339) (lf 133603213598867) (lf 106994141370980030466244642) (lf 1597603)) (node (lf 87421443301511) (lf 106115557187757) (lf 7852679219) (lf 14362034262)) (node (lf 12953264273) (lf 6241755211) (lf 3244315) (lf 12953264273)) (node (lf 129205167038635) (lf 118211661586583) (lf 3539313) (lf 129205167038635))) (node (node (lf 96216999387275) (lf 1396146674501828646) (lf 128108608413863) (lf 131953073193006)) (node (lf 7896026202252887867526) (lf 1630403) (lf 1693419988130136120) (lf 131956428636256)) (node (lf 1417379) (lf 114912858300559) (lf 3457327) (lf 1417379)) (node (lf 12685025453) (lf 123709622509781) (lf 113259361976336) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 35737416622125) (lf 12765561280206010400794) (lf 126454038577176)) (node (lf 1812127763) (lf 106115288719541) (lf 9150666052578913616040) (lf 12885639232)) (node (lf 10537361557) (lf 127008023109831) (lf 8389566557) (lf 10537361557)) (node (lf 127004935774343) (lf 132506252353743) (lf 3162443) (lf 127004935774343))) (node (node (lf 13355901063) (lf 132503030833297) (lf 123160135041180) (lf 113260301500446)) (node (lf 1237015) (lf 102816351084699) (lf 1080994217999302828) (lf 16644595832)) (node (lf 12953313437) (lf 15638077641) (lf 3293443) (lf 12953313437)) (node (lf 12416524455) (lf 14295916693) (lf 3514795) (lf 12416524455))) (node (node (lf 13624500363) (lf 7852171315) (lf 827491) (lf 737315)) (node (lf 118207768879239) (lf 1581121) (lf 134156727894194) (lf 136353804124246)) (node (lf 1008911880251736208) (lf 15906480331) (lf 3473695) (lf 1008911880251736208)) (node (lf 129205167022219) (lf 118211594469526) (lf 3424633) (lf 129205167022219))) (node (node (lf 113810124972175) (lf 101717107957927) (lf 127558852591782) (lf 113261912113206)) (node (lf 10330573028832560988180) (lf 11953940565911115726914) (lf 16712114361) (lf 15435874405)) (node (lf 1876137) (lf 114363102445710) (lf 3309875) (lf 1876137)) (node (lf 15906218125) (lf 136904298930391) (lf 131951059927056) (lf 15906218125)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 68725987057755) (lf 136349643374616)) (node (lf 10403094675) (lf 106115288719513) (lf 129207851638955) (lf 131954281152576)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 8389369917) (lf 14832607389)) (node (lf 127005875298439) (lf 132505178546321) (lf 3539279) (lf 127005875298439))) (node (node (lf 110511187370119) (lf 92487031319405306755432466) (lf 193520556802136) (lf 126454441230366)) (node (lf 47830836387863) (lf 846779546229620890) (lf 1657386792527724592) (lf 13825163342)) (node (lf 15100797081) (lf 58829979639883) (lf 3482023) (lf 15100797081)) (node (lf 15637815465) (lf 16443482325) (lf 3424615) (lf 15637815465))) (node (node (lf 25840603766799) (lf 12685058227) (lf 1876195) (lf 15704809578)) (node (lf 118209782145171) (lf 175926222979120) (lf 112434676543674628493180980) (lf 1876058)) (node (lf 417827) (lf 15906480269) (lf 3227941) (lf 417827)) (node (lf 4094009387) (lf 66526963769431) (lf 3416479) (lf 4094009387))) (node (node (lf 113811198697611) (lf 101167352037526) (lf 62129454243881) (lf 12214640694)) (node (lf 7969822186296669536392) (lf 1679561) (lf 16711884985) (lf 1876092)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 3506487) (lf 1026919682631073954)) (node (lf 1360113478899417102) (lf 136903762043033) (lf 86871619387416) (lf 1360113478899417102)))) (node (node (node (lf 1006706695) (lf 106114751783085) (lf 53332555767837) (lf 10469720092)) (node (lf 12013756563) (lf 136901614297241) (lf 1062978719843958954) (lf 14362894422)) (node (lf 157232243359758) (lf 4899528713) (lf 1974497) (lf 157232243359758)) (node (lf 8486322024707295297670) (lf 133605092925651) (lf 3539287) (lf 8486322024707295297670))) (node (node (lf 5033287691) (lf 133602810945683) (lf 1843421) (lf 12214255651)) (node (lf 30238650327047) (lf 35738221912093) (lf 16175145169) (lf 126457662455886)) (node (lf 12953297049) (lf 129206509461643) (lf 3326217) (lf 12953297049)) (node (lf 90068884532266470469812234) (lf 1540279456911474710) (lf 3375473) (lf 90068884532266470469812234))) (node (node (lf 43432789794827) (lf 12685058197) (lf 1892455) (lf 1015843)) (node (lf 118209782145159) (lf 1581241) (lf 1117027413064843444) (lf 16241279066)) (node (lf 1466531) (lf 1504246261309063238) (lf 3162411) (lf 1466531)) (node (lf 11879686315) (lf 53332287332377) (lf 86871082516496) (lf 11879686315))) (node (node (lf 113811198828687) (lf 31339772813337) (lf 108807751488355205353373736) (lf 12482986042)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 1024091) (lf 133056611369066)) (node (lf 56628540153895) (lf 62128917192781) (lf 3440961) (lf 56628540153895)) (node (lf 97318524477583) (lf 136903761928345) (lf 105563317338136) (lf 97318524477583))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 6107586635) (lf 123155503644696)) (node (lf 14027202705) (lf 66524279136281) (lf 136904835915945) (lf 13087801408)) (node (lf 102815008776339) (lf 113812943986823) (lf 876603) (lf 136355683172466)) (node (lf 127005338443943) (lf 123709085573321) (lf 3178821) (lf 127005338443943))) (node (node (lf 11208351879) (lf 132503030849705) (lf 123709890863261) (lf 10469998620)) (node (lf 954862087250813074) (lf 9150449853405299277976) (lf 132507057873101) (lf 15436636262)) (node (lf 87421510402190) (lf 14564270279) (lf 3187075) (lf 87421510402190)) (node (lf 3288670217) (lf 14564368595) (lf 3440993) (lf 3288670217))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 133606435250403) (lf 13825064995)) (node (lf 100615985504407) (lf 106115557187741) (lf 134706483716307) (lf 123159664394326)) (node (lf 15100747921) (lf 7315628109) (lf 3359007) (lf 15100747921)) (node (lf 102816082649227) (lf 118761685926086) (lf 3309941) (lf 102816082649227))) (node (node (lf 113809185431691) (lf 1396146674501828630) (lf 127008828350631) (lf 11677958190)) (node (lf 7896026205551489900678) (lf 1663171) (lf 1693419987324829752) (lf 133055940280416)) (node (lf 1482915) (lf 113813078204559) (lf 3506479) (lf 1482915)) (node (lf 15906250925) (lf 136903762043093) (lf 9664413712) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 1810525) (lf 128653061865496)) (node (lf 3422773267) (lf 101717107974297) (lf 1925227) (lf 123158187999296)) (node (lf 12684861595) (lf 118211393151111) (lf 8389566525) (lf 12684861595)) (node (lf 100617059360903) (lf 123709085573265) (lf 3359055) (lf 100617059360903))) (node (node (lf 13356032135) (lf 132503030800529) (lf 121510263619740) (lf 117658348077086)) (node (lf 17044108140563) (lf 103366643826858) (lf 1974385) (lf 1015875)) (node (lf 15100797085) (lf 14027399305) (lf 3326211) (lf 15100797085)) (node (lf 11342766217) (lf 14832836821) (lf 3539297) (lf 11342766217))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 860261) (lf 1335386)) (node (lf 118209782161559) (lf 1441187618913452080) (lf 134156727763122) (lf 14362312790)) (node (lf 1008911880117485712) (lf 13758980237) (lf 3490079) (lf 1008911880117485712)) (node (lf 6862972516324592599178) (lf 1777753) (lf 3449251) (lf 6862972516324592599178))) (node (node (lf 113811198713999) (lf 100617327796375) (lf 127008761233574) (lf 117659958689846)) (node (lf 10330573028832560988168) (lf 1646787) (lf 136905641107641) (lf 15436914790)) (node (lf 1482925) (lf 113813011087502) (lf 3359031) (lf 1482925)) (node (lf 8707709976289488486540) (lf 123709622509721) (lf 136349106503696) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 53332555816989) (lf 10201563160)) (node (lf 10403111059) (lf 136902151184567) (lf 129758144512202) (lf 136352327729216)) (node (lf 8117414155484147122316) (lf 8486430125394151096454) (lf 2040049) (lf 8117414155484147122316)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 3359063) (lf 6715398561535624495238))) (node (node (lf 1138699) (lf 102816619602099) (lf 193520556802128) (lf 131951999451166)) (node (lf 30238247673863) (lf 102816283967642) (lf 1657386792259289136) (lf 123159127523406)) (node (lf 15100797073) (lf 99740291233316286277107722) (lf 3514795) (lf 15100797073)) (node (lf 15637881001) (lf 16443416725) (lf 3506535) (lf 15637881001))) (node (node (lf 43432789811215) (lf 16443154611) (lf 1908965) (lf 16107044899)) (node (lf 100615985488007) (lf 12953559225) (lf 136905641320661) (lf 15435874394)) (node (lf 811043) (lf 1695823) (lf 3260709) (lf 811043)) (node (lf 7315234859) (lf 53332287348761) (lf 3383707) (lf 7315234859))) (node (node (lf 96217938911367) (lf 100617260679318) (lf 66527500755017) (lf 131953610063926)) (node (lf 1269787) (lf 1745097) (lf 1121530463204868280) (lf 131956831289446)) (node (lf 1368103) (lf 62128917192783) (lf 3522871) (lf 1368103)) (node (lf 1360113478899384334) (lf 123709622493337) (lf 10200834072) (lf 1360113478899384334)))) (node (node (node (lf 2617319431) (lf 97318524526737) (lf 68725987057741) (lf 123155772080156)) (node (lf 14161240211) (lf 106115288703129) (lf 129207784521898) (lf 737347)) (node (lf 157232243326990) (lf 7047094345) (lf 1974465) (lf 157232243326990)) (node (lf 1384489) (lf 133604958691475) (lf 3359067) (lf 1384489))) (node (node (lf 2885902347) (lf 102816619585683) (lf 1843417) (lf 12215148598)) (node (lf 47832447049751) (lf 68723839311917) (lf 16175145137) (lf 131955220676686)) (node (lf 15100780697) (lf 927853687049044106) (lf 3457297) (lf 15100780697)) (node (lf 102816082665643) (lf 1540279456911376406) (lf 3457393) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 16443220149) (lf 1612345848116297798) (lf 1335420)) (node (lf 6715326495144419672198) (lf 1581233) (lf 2039929) (lf 16643981402)) (node (lf 1859747) (lf 1504246261309063182) (lf 3244331) (lf 1859747)) (node (lf 12684992683) (lf 66526963769417) (lf 95667175669776) (lf 12684992683))) (node (node (lf 6420178585566483398790) (lf 35737953558569) (lf 136905372803303) (lf 123157785346106)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 1024059) (lf 136355146301546)) (node (lf 56628540203047) (lf 62128917192721) (lf 3473729) (lf 56628540203047)) (node (lf 96218744414351) (lf 9150593986187708924056) (lf 13087473688) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 6107586587) (lf 10201374744)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 8855486620552901755048) (lf 113262583201856)) (node (lf 102815008776331) (lf 127008023060679) (lf 745531) (lf 16241361010)) (node (lf 100616656707719) (lf 132505178595529) (lf 3293509) (lf 100616656707719))) (node (node (lf 13355835527) (lf 132504104607919) (lf 123160135106764) (lf 100066161770526)) (node (lf 954862087519248530) (lf 1531963) (lf 132507057873069) (lf 15705071722)) (node (lf 10671595673) (lf 15638012103) (lf 3227907) (lf 10671595673)) (node (lf 7046897705) (lf 14832804051) (lf 3473761) (lf 7046897705))) (node (node (lf 11476885643) (lf 3825639475) (lf 8634112179769926238370) (lf 13825761358)) (node (lf 118208171548823) (lf 103916399599773) (lf 133605898215603) (lf 126458199326806)) (node (lf 15101075609) (lf 14027432139) (lf 3408159) (lf 15101075609)) (node (lf 129205167055019) (lf 118761685926038) (lf 3252619) (lf 129205167055019))) (node (node (lf 87420906365063) (lf 1396146674501730326) (lf 127558852821190) (lf 105565330604086)) (node (lf 7896026205551422750854) (lf 1728707) (lf 16712114409) (lf 136354475212896)) (node (lf 1417385) (lf 114363102478534) (lf 3522863) (lf 1417385)) (node (lf 12684992653) (lf 119311441764505) (lf 123154966773776) (lf 12684992653)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 53332555817045) (lf 131951596797976)) (node (lf 5570256915) (lf 136901614297269) (lf 130307900334251) (lf 12885729344)) (node (lf 14832345243) (lf 127007486173319) (lf 8389501021) (lf 14832345243)) (node (lf 127005875364007) (lf 132505178595473) (lf 3457359) (lf 127005875364007))) (node (node (lf 9740205152083657170950) (lf 8855301943827363070096) (lf 1843297) (lf 10603937822)) (node (lf 30238247673875) (lf 103366643826842) (lf 1657386792527921232) (lf 1597564)) (node (lf 10671562897) (lf 15638143177) (lf 3350935) (lf 10671562897)) (node (lf 15637749927) (lf 16443449557) (lf 3342691) (lf 15637749927))) (node (node (lf 1171471) (lf 4094074901) (lf 893029) (lf 15033720928)) (node (lf 100615985488019) (lf 175926223011896) (lf 133605831098546) (lf 15033172058)) (node (lf 319523) (lf 15906513101) (lf 3522847) (lf 319523)) (node (lf 8633859947400709554314) (lf 53332287348821) (lf 3539321) (lf 8633859947400709554314))) (node (node (lf 96217938911371) (lf 101167352135846) (lf 1908841) (lf 12214550582)) (node (lf 14563877013) (lf 1679555) (lf 16712016089) (lf 16107044965)) (node (lf 1876141) (lf 1712209) (lf 3424567) (lf 1876141)) (node (lf 1433647) (lf 136903762043081) (lf 9664692240) (lf 1433647)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 68725718605853) (lf 113260167282716)) (node (lf 12013723795) (lf 101717107875993) (lf 129758144512170) (lf 12885917760)) (node (lf 1302559) (lf 8486466154191170060422) (lf 2040033) (lf 1302559)) (node (lf 8486285992611741450374) (lf 8855446076609772716176) (lf 3424599) (lf 8486285992611741450374))) (node (node (lf 1812062219) (lf 133602945179827) (lf 193520556769360) (lf 136350046027806)) (node (lf 47832447000599) (lf 1548349) (lf 132507057856721) (lf 13825253454)) (node (lf 15101075615) (lf 129206509478091) (lf 3547567) (lf 15101075615)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3539303) (lf 8560118009301034123400))) (node (node (lf 43433863553039) (lf 12685090997) (lf 1941733) (lf 16107462768)) (node (lf 118208171532423) (lf 1581245) (lf 136905641320629) (lf 15704342618)) (node (lf 1368227) (lf 44535523139655) (lf 3309861) (lf 1368227)) (node (lf 4094042157) (lf 66526426882073) (lf 83572547584016) (lf 4094042157))) (node (node (lf 113810124955783) (lf 1515577) (lf 66527500754985) (lf 136351656640566)) (node (lf 50029859676187) (lf 1876169) (lf 1024115) (lf 136354877866086)) (node (lf 30239724216359) (lf 53331750412305) (lf 3350935) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 136903762026649) (lf 10939990040) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 53332555702301) (lf 10469810204)) (node (lf 14161436819) (lf 106115288604825) (lf 1941613) (lf 1597530)) (node (lf 1288046537603203086) (lf 7047159881) (lf 1843393) (lf 1288046537603203086)) (node (lf 3825541159) (lf 133605092909203) (lf 3391835) (lf 3825541159))) (node (node (lf 13624254603) (lf 133603213631667) (lf 1843409) (lf 12885426211)) (node (lf 100615582834835) (lf 68723839311901) (lf 1085497268139327664) (lf 136353267253326)) (node (lf 15100780689) (lf 1053954476615417994) (lf 3424537) (lf 15100780689)) (node (lf 129204361732267) (lf 1540278906820018198) (lf 3482023) (lf 129204361732267))) (node (node (lf 43432789794823) (lf 16443154581) (lf 1612345848116297766) (lf 105564793733166)) (node (lf 7895918115861830975622) (lf 614467) (lf 1693419988130267224) (lf 1015898)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 3359023) (lf 10773348927599370633250)) (node (lf 11611234445) (lf 53332287234073) (lf 100065222246416) (lf 11611234445))) (node (node (lf 7600770206283894702214) (lf 35737953558553) (lf 132506789404873) (lf 128655343566906)) (node (lf 102815008792731) (lf 56630687948871) (lf 942187) (lf 15704490090)) (node (lf 56628003266567) (lf 123709085573325) (lf 3506497) (lf 56628003266567)) (node (lf 792729753094504590) (lf 6241869907) (lf 113259898847256) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 6107521051) (lf 15369175064)) (node (lf 1812111379) (lf 66524816023577) (lf 9150634525732254580904) (lf 117660629778496)) (node (lf 711654513434574986) (lf 118210990497927) (lf 8389566573) (lf 16644014200)) (node (lf 127005875314855) (lf 114912858284177) (lf 3342661) (lf 127005875314855))) (node (node (lf 11208417415) (lf 132503030849681) (lf 123160135106716) (lf 105563719991326)) (node (lf 954862087519273109) (lf 103916399648939) (lf 130307900154029) (lf 16107724912)) (node (lf 10671595665) (lf 14564335817) (lf 3285391) (lf 10671595665)) (node (lf 11879653543) (lf 16443416787) (lf 3490145) (lf 11879653543))) (node (node (lf 13624369291) (lf 4094074931) (lf 8929260084949279064226) (lf 14362632278)) (node (lf 100615582834823) (lf 864795044384964764) (lf 134156727894226) (lf 131955757547606)) (node (lf 15101075601) (lf 14832738507) (lf 3440927) (lf 15101075601)) (node (lf 129204361715851) (lf 118761685827734) (lf 3375481) (lf 129204361715851))) (node (node (lf 113809185431687) (lf 1396146124410372118) (lf 127558852821158) (lf 13087719478)) (node (lf 1253401) (lf 1859779) (lf 16712114393) (lf 15033401440)) (node (lf 1482921) (lf 114363102478478) (lf 3277107) (lf 1482921)) (node (lf 15906349229) (lf 123709622509769) (lf 126453501706256) (lf 15906349229)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 53332555817037) (lf 133051108442136)) (node (lf 5570453523) (lf 106115288719529) (lf 130307900137643) (lf 126456722931776)) (node (lf 12684861589) (lf 127008023044231) (lf 8389500989) (lf 12684861589)) (node (lf 127005338427527) (lf 132505178579089) (lf 3490127) (lf 127005338427527))) (node (node (lf 84122371432583) (lf 1466419) (lf 1585320401323098192) (lf 123155906297886)) (node (lf 30238650343447) (lf 103366643761306) (lf 1657386792527921200) (lf 117661569302606)) (node (lf 12953313433) (lf 1663051) (lf 3449251) (lf 12953313433)) (node (lf 12416589993) (lf 14564368533) (lf 3359079) (lf 12416589993))) (node (node (lf 25839664226315) (lf 12416622771) (lf 958565) (lf 15436374118)) (node (lf 118208171532435) (lf 175926223011888) (lf 2007157) (lf 827482)) (node (lf 352291) (lf 15906611405) (lf 3178789) (lf 352291)) (node (lf 3288703019) (lf 53332287348809) (lf 3187075) (lf 3288703019))) (node (node (lf 113810124955787) (lf 101167352135830) (lf 66528037642343) (lf 123157516910646)) (node (lf 14564139161) (lf 1745091) (lf 16712016057) (lf 1015909)) (node (lf 1876149) (lf 53331750412365) (lf 3473719) (lf 1876149)) (node (lf 1360113478899417126) (lf 119311441666201) (lf 85772107743256) (lf 1360113478899417126)))) (node (node (node (lf 873787397950750854) (lf 62126769446929) (lf 68725987057749) (lf 117658213859356)) (node (lf 14161207443) (lf 136901614297257) (lf 129758144315562) (lf 13826023502)) (node (lf 157232243359766) (lf 7047028807) (lf 2040001) (lf 157232243359766)) (node (lf 8486322021408760414342) (lf 1728595) (lf 3490135) (lf 8486322021408760414342))) (node (node (lf 2885804043) (lf 133603213615283) (lf 15101305049) (lf 10604216350)) (node (lf 30238650327059) (lf 68723839311925) (lf 16175177905) (lf 15369617486)) (node (lf 10537345169) (lf 113813212455051) (lf 3383707) (lf 10537345169)) (node (lf 1400875) (lf 1540279456911474758) (lf 3342697) (lf 1400875))) (node (node (lf 25840603750411) (lf 16443187381) (lf 2007269) (lf 16644333688)) (node (lf 118209782210711) (lf 12953526449) (lf 134706483601589) (lf 16107044954)) (node (lf 1400995) (lf 43435743043599) (lf 3326245) (lf 1400995)) (node (lf 7315365933) (lf 66526963769429) (lf 85771570872336) (lf 7315365933))) (node (node (lf 113811198697607) (lf 35737953558581) (lf 108807751456828358694338600) (lf 12214829110)) (node (lf 50029859659787) (lf 1745101) (lf 1024107) (lf 15436054630)) (node (lf 56628003282983) (lf 62127843434513) (lf 3375425) (lf 56628003282983)) (node (lf 97318524510375) (lf 123709622395033) (lf 100065759117336) (lf 97318524510375)))) (node (node (node (lf 11208302727) (lf 106114751783081) (lf 68725987057693) (lf 126454307012636)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 68727060930637) (lf 15033983072)) (node (lf 10671579287) (lf 5973286921) (lf 136355549806784) (lf 10671579287)) (node (lf 2751782921) (lf 963886882651390098) (lf 3318163) (lf 2751782921))) (node (node (lf 10403045515) (lf 133602945163411) (lf 1859683) (lf 12886237248)) (node (lf 118207768879251) (lf 106115557187765) (lf 1990771) (lf 13825441870)) (node (lf 15101075613) (lf 1679437) (lf 3522841) (lf 15101075613)) (node (lf 102815948431499) (lf 119311441748119) (lf 3506545) (lf 102815948431499))) (node (node (lf 43433863667727) (lf 1499191) (lf 1612345298024710182) (lf 11677679662)) (node (lf 7896026205551489900690) (lf 811075) (lf 1693419988130267192) (lf 126458870415456)) (node (lf 1384611) (lf 1504245711217672206) (lf 3440943) (lf 1384611)) (node (lf 15906218155) (lf 66526963769369) (lf 105562780467216) (lf 15906218155))) (node (node (lf 1187857) (lf 66524816023607) (lf 132506789404841) (lf 136351925076026)) (node (lf 102814874558611) (lf 118211393167559) (lf 942171) (lf 136355548954736)) (node (lf 100617059377319) (lf 132505178595533) (lf 3522881) (lf 100617059377319)) (node (lf 96768768688294) (lf 6241869899) (lf 117657945423896) (lf 96768768688294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x197610882170cb9 0x19742ed820f0bbd 0x19761b983588bb7 0xd9a384c32705f1) (w 0x16ba385c36b0642 0x1c3e2bb870d8ba6 0x15dc2a1c5d30a85 0x157a389c1170e23)) (q (w 0x1c5e2d887158b96 0x1c6636f846f0dc9 0x45a38dc5d30aed 0x10403d40f981f2) (w 0x1c7e04982ac8e3b 0x15fa390c38106cd 0x1c9616887238a6a 0x1c9e2d885cb0a8d))) (q (q (w 0x152c16885330af9 0x1cae07982ac8e53 0x15e4396c5cb0b91 0x1cc619383fa8e5f) (w 0xbe2399c44308c9 0x174c2ae43ef87de 0x17242e585a28e6b 0x168239bc4350b93)) (q (w 0x1cee08d87398a86 0x141433f473d886a 0x1d062e985c68e7f 0x10d23a1c5d30b41) (w 0x167c2aa47458e72 0x1d1e174815d0b0a 0x15723a4c745022d 0x1d042b5471b8e36)))) (q (q (q (w 0x1d2e0d684888e83 0x1c223a6c02106d1 0x16e2384c369068a 0xe1c17c474f8ba6) (w 0x8fc13743818702 0xcdc17c4387817a 0x14dc2d08434866f 0x15323a8c59306da)) (q (w 0x71410247538a6a 0x1d5e11e826e8eab 0xb423acc23d0555 0x104c310475b841e) (w 0x16f42a4475d8dae 0x2ec07c475f8ac2 0x90408182ac81f3 0x1d8e06483c68ec3))) (q (q (w 0x140e28085030cf1 0x9b2384c70906d5 0x1d960c384690366 0x17fc20981250c2d) (w 0x10cc1e883df0d82 0x90400b4617886a 0x9fc130476782b2 0x1dae12b84d88ed3)) (q (w 0x1db61008043092d 0x1caa3b7c75f0231 0x15241668119056a 0x158429b85310aee) (w 0x2bc08d455d8aba 0x14c42b081f28e57 0x1dce08d85490ee3 0x46a3bac18d08cd))))) (q (q (q (q (w 0x5a3bbc2cf0e22 0x169a323c6990c8e 0x1de62be86998b52 0x16f42c6477b8866) (w 0x158c2d4858e8efb 0x14be297856c8b1f 0x166a3bfc7390865 0x13e4340459b8ba6)) (q (w 0x192c00b47818cf2 0x3fc080864b8d3a 0x1ab400b47838cf2 0x18fc00b47858cb6) (w 0x1a7c00b463f8d06 0xf941f7464d8c9a 0x1a0e3bc82ce87df 0x15ea2b0c5310ac1))) (q (q (w 0xdf417c469f8ee2 0x1dc62e9856a86fb 0x15da3c3c72f09c1 0x1e2e13287898ee2) (w 0x152c13285330ae1 0x16562e585948f1b 0x1e461dd878f8a8e 0x171c3c9c5d30b25)) (q (w 0x1e5e29785468f2b 0x1e6625985350b81 0x18ec00b457f8afe 0x14d42b2463b8cce) (w 0x199e0c682728a6b 0xeec3cdc7930b41 0x14cc2a5479d8866 0x8c429385668a67)))) (q (q (q (w 0x160c17445278aa6 0x1bc432d81708a97 0x57429685568aa7 0x155e22b84c88a5b) (w 0x159e15680450555 0x160e0f987350b41 0x196e0aa815904e5 0x1bc608281030c95)) (q (w 0xf223cfc1c503fd 0x125a3d0c2e105ca 0x1e409147a3838a 0x1e9e22184948f4b) (w 0x162a3d4c69f059d 0x17442ce47ab8ba6 0x174622184cc8b3b 0x15b23d6c77d0a91))) (q (q (w 0x10c03d456d8e2a 0xc5238ac36906ca 0x1e4408d47af85c2 0x19f428286d48f63) (w 0xb9c23545038a06 0x1ca408d467d85c2 0x1e8432d80168f67 0x1a5c32280168cb7)) (q (w 0x114422b84c68c8b 0x6560aa81948d2f 0x1ed615f82330555 0x1ede05e823b04dd) (w 0x1b323dcc5310b75 0x105630d86e7082a 0x1eee0ed81e7092d 0x1ef622a834d0951)))))) (q (q (q (q (q (w 0x1efe17982f70729 0xb423e0c30d06d1 0x5ec36947c3841a 0xdb41b447c58cda) (w 0x93c12a82ac8f8f 0x1f2e2bb82cc8f93 0xc2a785cf0a41 0x11b426f47cd82ba)) (q (w 0x1f461ef84e08f9f 0x1f4e0f8871b059d 0x148629185210005 0xda2190c3210f5d) (w 0x1d0427145238052 0xc841b3474184ca 0x14dc3e5432186d6 0x9fc30845378ad6))) (q (q (w 0xe1417c456b84fa 0x1f4614187d08f97 0x111a3eac17b08bd 0x126a223c15b08a2) (w 0x126a3ebc045008e 0xb423ecc0410086 0x1d3c2c547db84fe 0x14c6298857a8b17)) (q (w 0x16ea3a7c1c50401 0x16ee16885318a62 0xb343eec78904c5 0x76c0f082008fbf) (w 0x1f8e0d382008fc3 0x16223f2c17b04c1 0x2d430145898b9e 0x198410685e88fcf)))) (q (q (q (w 0x1fa60f6820f0cc3 0xda2330c5db0cc1 0xa0c34947eb887a 0x1fbe17f83c68fdb) (w 0xdaa2d8c5cb0b61 0xac1e447f18612 0xbfc1b247f3804e 0x1fde0b5822c8feb)) (q (w 0xf9e1f083e705f1 0xf1a3fcc30b0791 0x59415147fb8876 0x1ffe1d282f88ffb) (w 0xdaa1bec38306f9 0x1e642b2438380f2 0x1e660d481948acb 0x200e139880184de))) (q (q (w 0x17d62fd85f5002d 0x13220afc15f002d 0x8f413945fb887e 0x201e11e82b2900b) (w 0x1112404c2c1055d 0x1a0c218444588a2 0x109c17b84288d07 0x10a62d485be884f)) (q (w 0x131a2dfc3ef0ec5 0x149c0ae43b18762 0x130612484c10a4f 0x1d8e08b878f0771) (w 0x198610382010cc1 0x45c39cc7390861 0x203605881169017 0x131a407c23d0999))))) (q (q (q (q (w 0x1e5c08d48118886 0xaf4166481384c6 0x1e1e3c382cc902b 0xeec40bc79b0869) (w 0xfdc1f982f89033 0x94c12d82aa87e7 0xf7c39b84e287ef 0xc241e4473788de)) (q (w 0x1f8e3f182049037 0xd9a40ec51d058d 0x169a40fc047007e 0x8f426444298852) (w 0x208627c86628b4f 0x45c411c79704c5 0x45c20283b8904b 0x16042e9854d0b26))) (q (q (w 0x46a202c5ab0b42 0x12b22a6c3b90f1e 0x1e4408b44ad86e6 0x1e460e488068b27) (w 0x197a413c3710869 0xa5413848219042 0x2840784829830a 0x161e2c382e88143)) (q (w 0x48a415c02b08cd 0x1bc1b5482d80de 0x20c605d811a905f 0x1d9a2cbc5a90b2d) (w 0x4c407045a98392 0x16ac39188149067 0x15ce2c08572906b 0x20de1e180290789)))) (q (q (q (w 0x20e61b3802506c9 0xf0a41ac8350861 0x10ca41bc8370626 0x20e418a483b86e6) (w 0xdcc258431586ca 0x20f601381949073 0x20f241fc26d04de 0x20f6136826f02ce)) (q (w 0x45a420c37b0865 0x167c2e148438176 0x134617484d10b0a 0x10fc22dc46f08b5) (w 0x2116147826c8b87 0x1322423c09704dd 0x10c2424c4d5046a 0x11aa2e9c5d30b42))) (q (q (w 0x1d2c235484b861a 0x8c1b4474b88ca 0xdf419a8314909b 0x6b4242484f85f2) (w 0xf2406583fa890b 0x161417448518786 0x133412984d885d3 0xa1c1664585898e)) (q (w 0x21562e484dc90a7 0x46242bc3ff06b5 0x16362c685bd0a92 0x16ba1f0c3e1106d) (w 0x12419d45d38ba6 0xb3242cc4950926 0x16ba42dc4e30e5e 0xbf432e45af8e86))))))) (q (q (q (q (q (q (w 0xa9c0ed81ca8cbb 0x1d0e18483c2854f 0x111a42ec27d05a1 0x56c222444785ce) (w 0x64e0aa8192888b 0xe7a0ccc1550331 0xb84188439f85ca 0x72e0ab81ca8623)) (q (w 0xcea0e6c1570399 0x5540cb433b85c6 0xc4e1708312832f 0x1daa121c1590485) (w 0x115c26c476b88ae 0xcf6171833c89b3 0x12a2244c4530911 0x114c24344a988aa))) (q (q (w 0xa9e0ac82a6890f 0x6e2199c2dd0665 0x112c23b41b9829e 0x11e6225847888ef) (w 0x1102118c1510461 0x31c414444182a6 0xb2616486609053 0xa227c44f0981)) (q (w 0x14ac00144c18a52 0xe29280028a53 0x572292c54f02b9 0x15540ae452b8aa2) (w 0x14f62e5853c82bb 0x14fa29dc5bd0a75 0x173c2ac453f8b02 0xe2e280028a9f)))) (q (q (q (w 0x1302295c5c50a55 0x167c17444c18b3e 0x14e62ba853885d3 0x5a294c5750a51) (w 0x58c00b415582aa 0x56e0ad801682c7 0x5a0abc157002d 0x58400b415982b2)) (q (w 0x1546327801682c3 0x5a2aac655002d 0x194400b45598cae 0x260048170802f) (w 0x5c2007c00f02e1 0x19040b840138026 0x112416f844082e3 0x1106173844485bf))) (q (q (w 0x5c20adc2e702b5 0x1a8c2a841718d42 0x11263538554888b 0x5a2a8c6a90ab1) (w 0x54422740178d4a 0x564187839e889f 0x7c0ca4555813a 0x3c00481588ab3)) (q (w 0xe7c04e84c88aeb 0x167e02281cc8b03 0x7322dec79904e5 0x171615982ad03b6) (w 0xb3c298c5310961 0x130626085688b97 0x13321d8c3a50761 0x14b22b4c4c9074e))))) (q (q (q (q (w 0x3340ad45cf8576 0x1ee4258464181a6 0xb4439784e28c9f 0x16362c6835a8ca3) (w 0x9ba2fdc22f0bf5 0xb3232ac23f019a 0x77c25446578e46 0xf1a350c49b0cc3)) (q (w 0x2d41dc46a38152 0x1aa601181548d4f 0x127e250849f0e8d 0xf22250c57f05a1) (w 0x1a6421a457f804a 0x1e6c1db472f8afa 0x217e22185848f37 0xf1a430c4430925))) (q (q (w 0xe419948638196 0x10d201cc35d06b2 0x14b42db433386e6 0x219e3bc843090cb) (w 0x142c1664869859a 0x205e40b83b890d7 0x21b6235832508cd 0x20f626c876b1079)) (q (w 0x2162437c25b09b1 0x21662218861068e 0xf1a438c0a90791 0xc1c1e34873861e) (w 0x21de3bf811690eb 0x12a21dbc397076d 0x21e624d84930382 0x198243dc23d04d9)))) (q (q (q (w 0x1986249849b069e 0xe601c85890a95 0x119c232802b0325 0x21f625184928b13) (w 0xfb61f683e305f1 0xbe243fc48108c9 0x9ca1fac3f907ea 0x70415543f98476)) (q (w 0xad432b4881847a 0x220e11e82ac8caf 0x20fa2c0c581098d 0xc242324885847a) (w 0x22260ef81ca910f 0x1d36185874d078d 0xab2353c3d30d4d 0x1041b3488b84b6))) (q (q (w 0x223e19c849b111b 0x10c243ec33510f9 0x5e422e45c98b92 0x8c0c9417988ea) (w 0x224619c836688eb 0x224e1ce80d10789 0xe6444ac4d3098d 0x1c8619a8720912f)) (q (w 0x1f2a44cc33506c9 0xe143fa47cb86fe 0x1c9639285aa870b 0x1ffa3fac2410565) (w 0x172427147ff868e 0x1f1e17d87c69137 0xc241e380970e85 0x1194196874a913b)))))) (q (q (q (q (q (w 0x215642a8434913f 0xbe243fc30110fd 0x10a425948a1869a 0xc0e18183689147) (w 0x12a452c46f0965 0x110c3a5404b8696 0x13640b584a88e97 0x9c04b8154914f)) (q (w 0x22ae06a81229153 0x19b4456c4f90ced 0x125c25b8200915f 0x20d620f88349163) (w 0x22ce15e841f0d05 0xaca45ac2870ce9 0x110c24d48b7838a 0xf1c1d187089173))) (q (q (w 0xaca3fcc7f90616 0xa1c43448bb8392 0x82c292486987be 0x108417c48bd8412) (w 0x94415948bf8846 0xe8c26348c1855e 0x71415743ad875a 0x231622183ac9187)) (q (w 0xe7a463c07106d5 0xd3424b48c98746 0x65c10248cb85f2 0xac10248cd8fc6) (w 0x1ec605887b0919f 0xda2468c18308cd 0xd1419e48d380f2 0x235e11b82aa91ab)))) (q (q (q (w 0x236624a83490675 0x1c3c22e48db8936 0x237612082ac8e1f 0x1946107846f0ca1) (w 0x1a8643084430d41 0x237e11b84d50991 0xaaa0c1c18303fd 0x462470c2af0132)) (q (w 0x19c1b448e381ea 0x22a41e340678616 0x5cc3a048e58786 0x1d06232846b08da) (w 0xb1a2b2c56503e5 0xb42473c1e104a2 0x2540ac478b8f16 0x131c129824291d3))) (q (q (w 0x23541b448eb899a 0x23b6191831291ab 0x1f32477c3c9078a 0x63413848f183a2) (w 0x55c0aa820491e7 0xb84171838291eb 0x1e2e13e878a8707 0x23de06a80cf0c95)) (q (w 0x119423581ad0325 0x1b841c685e491f3 0x124a47dc20f041a 0x17d2444c49b1112) (w 0x11aa47ec5ff019e 0xbec22f48ff8612 0x240e18488f89203 0x5de0be81770f99))))) (q (q (q (q (w 0x1baa0bec54f0a49 0x14962288453110e 0x7ba375c20f10b9 0xc941e3471b8e36) (w 0x1dc4130485d865a 0x9447649058aee 0x12a2476c3c9078a 0x94235490783ce)) (q (w 0xc141e349098046 0x243615a87d29217 0x243e002800d01c1 0x9c413680d311d1) (w 0x244e0bd86de9223 0x119a48ac0970995 0x1d43e0447b88f6 0x24662678786922f))) (q (q (w 0xd2624a83490935 0x246e02a805f0bb1 0x246c31480510bc1 0x1a2427c8694923b) (w 0x248627c86cc923f 0x13e435849238dce 0xd72493c6bf124b 0xddc259492985fa)) (q (w 0x1c0427c86d69257 0x24be27c8688925b 0x1e2a489c9130cdd 0x24ce107893182f6) (w 0x24d636984f90ded 0x204a49bc4a50929 0x13e431648138176 0xdcc1ad49398c6e)))) (q (q (q (w 0x125448382ae86b7 0xca427949078692 0x17c313493b864e 0x864004493d8d0a) (w 0x8642ba493f843e 0x5540ff4941843e 0x5c4007800902ae 0x7fc01f86a89287)) (q (w 0x41415746a98402 0x251e47086a8928b 0xaba4a1c0131285 0x15a43b54947928e) (w 0x172427049498992 0x252e43683108b93 0x1a1a4a6c44308d5 0x119a343c68f05fa))) (q (q (w 0x954155494f8886 0x6bc0d481fe92a3 0x6ec3f082ae92a7 0x93e127895092ab) (w 0x25461ba837b0d75 0x255e20884130c45 0x19ec08281030c99 0x1b6c1ef860092b3)) (q (w 0x217642e848692b7 0x48a477c39d11dd 0x1b724aec0d500e6 0x255e4ab8619083e) (w 0x10aa46dc1c511b5 0x10524afc2f105e6 0x9c101441592ae 0x6f449b49618042)))))))) (q (q (q (q (q (q (q (w 0xc7c00d802c92c7 0xb623784ae8037 0x18b218fc39105f1 0xc8c39943918822) (w 0x12242c44323865a 0x25960b281bd065b 0x259e1888007073d 0x9ba2c7c58f03e5)) (q (w 0xbdc19d49699292 0x128c23e82f892d7 0x25b6194848888fb 0x25be1e883d50c05) (w 0x25bc30883d30dc9 0x1b0c1ef85fe92df 0x1bf2361c96f0d92 0xf4c35743318662))) (q (q (w 0x196c32349718bfa 0x196e02081fe8c8f 0x80a3b6c1c70ed9 0xe4c48e465b8cb6) (w 0x6b410143898712 0xe0c32243938362 0x17c334497382aa 0x22a617288a892eb)) (q (w 0x121201ec03d0095 0x67c00d404b88a6 0x67e17287fe8037 0x1552242c0130ae9) (w 0x2c3fc455585ca 0x11f622a847c8aeb 0x16122dfc00b0b7d 0x113424f45858d2e)))) (q (q (q (w 0x5de0a68176893f 0x37e06f800701c5 0x124c24a80490675 0x12160b8848481c7) (w 0x132234bc2bf09b1 0x15fa3fcc56909b2 0x20ac188457f8042 0x17b2188c7330886)) (q (w 0x250a3ffc6bf06ea 0x1bda415c28f0512 0x20624a1c6bf05fa 0x11435449778152) (w 0x119c436848892f3 0x1bdc237870692f7 0x11de432847692fb 0x2196488818b02a9))) (q (q (w 0x24462f283770d65 0x25fe24a83490951 0x3c4c0c01311e9 0x86410f8171127e) (w 0x252e4a5846a927f 0xab24c1c093020d 0xafc0b587b50b3e 0x1ed6065826e8b3f)) (q (w 0x11024a4c23d1291 0x21ec4c2c7f9030e 0x108c1f34987847a 0x108e228882a87cf) (w 0x24007801302b5 0x8cc242482b88a2 0x262e00981549313 0x251a4c6c171001e))))) (q (q (q (q (w 0xbb443c498f838a 0x80243cc2e705c6 0x24c1594227844e 0x21ec013826e9323) (w 0x26241374993847a 0x1f824c4c027030a 0x265615582b3007e 0x78e4bf81e30929)) (q (w 0x11724cbc0d104dd 0x254c415499988de 0xa5c4154953849e 0x222c2d3499b851a) (w 0xed406a88fc9117 0x3c00985f491fb 0x181e30380090c0e 0x55a4cec1bb11c1))) (q (q (w 0x1fe24cfc0130012 0xa4c14789a19056 0x3c00486448527 0x19a2322c6b70026) (w 0x117235bc6b902f6 0x2bc2ff49a38e2e 0x2c433545ff8176 0x1dca2ffc5ff0bee)) (q (w 0x5ec37a466b82f6 0x17c39d46758cea 0x17c1af46f59076 0x1cee05d826486bf) (w 0x17ea165c70f0595 0x137c3b4845d099e 0x17ee396852f0b62 0x19422ddc5bb1255)))) (q (q (q (w 0x13a42d34651850e 0x2204149470f9292 0xb3a4d2c2d30512 0x2d43c549a7841e) (w 0x125425b81e29353 0x8fc48a826e896f 0x245647489149357 0x1aca1a8c3510951)) (q (w 0x17c3b949ad80be 0x26c602f811a935f 0x1b8e37384f50dc5 0x26ce10680510f65) (w 0x176e3f485db0d21 0x7fa3f4c00d0485 0x1612134c2ab04d2 0x26d617382e505de))) (q (q (w 0x6fe16081bf0eb1 0x1baa4dbc23d0995 0x1ff23eec27d0fba 0x13e436047fd82d6) (w 0xadc2e749b98d96 0xd6e3d5835a856f 0x161a2e7c0370371 0x7ca20bc41b082e)) (q (w 0xfda2e7c1ef0b9e 0x21ec3fc88a90392 0x169c11e880f0eae 0xf6c41349bb9292) (w 0x209e0c7884a87b7 0x2652425c47f11a1 0x9447449958386 0xe4c32d88f304da)))))) (q (q (q (q (q (w 0x11ac4bd81b10366 0x10ca0d8c775031a 0x15ec3dc84b10a1a 0x22423bac57d0d32) (w 0x71c100489180c6 0x251a4dfc7d9137b 0x125a4e0c2d505b6 0x24aa4e1c4a3066a)) (q (w 0x15a41cf492b842e 0x2e429049c5899a 0x1f3e26787ce8a43 0x11e239bc3730e6d) (w 0xc5e22e845f062e 0xc5a23cc0b70a41 0x81c0f9431785be 0x271e2ff862a8a43))) (q (q (w 0x252a4e4c75f03e1 0xdb418a49cb8886 0x273e0de8496939b 0x23a218fc38f063d) (w 0x23cc136865b12c2 0x954136438f831a 0x13dc383425184a2 0x13dc36a465b8df6)) (q (w 0x9fc16648f389f2 0x1c1c27c86da92c3 0x1b624e9c3d113a3 0x1c124eac4f909ea) (w 0x1c164ea86dd09fe 0x1b6a118c4c10461 0x1e1a260c7070822 0x13dc37d45098a12)))) (q (q (q (w 0x1ce620887388df7 0x178a3edc20d0fb5 0x1cea4eac5ed09f2 0x76c16347978f2e) (w 0x3ea4ebc2ad0566 0x7d2001c0030a82 0x80a07dc11b0ebe 0x1443b9454180ee)) (q (w 0x27660e288208ebf 0x8c24edc2031041 0x2082045c1510116 0x84c16841518d52) (w 0x208c421421384f6 0xff43b142318176 0x129e253849687fb 0x2082411c2bd0c29))) (q (q (w 0x70425349dd92aa 0x277e03b8204894f 0x25442f083730bd1 0x202e07a880a92a3) (w 0x436088810d0559 0x10d420883750d61 0x13e430049e18862 0x1bf428086dc93c7)) (q (w 0x1892479c8f30dfb 0x13dc305497592ea 0x15ac45a85f689ef 0x15ac3f685f88c17) (w 0x17fc05a85f08ad7 0x13e430947ed876a 0x70449b48b58c02 0x13d627a860e93cb))))) (q (q (q (q (w 0x267a307c0b11361 0x1b624cfc171001e 0x41a27ec6d509fa 0x1be236ac013001e) (w 0x13f627e84ff0a02 0x202a36cc4ff0e05 0x15740fa44138826 0x83402a87d28df3)) (q (w 0x17ac13f85dc8fa7 0x279e3bc87da9017 0x9b241cc20f1071 0x10a441d49e982aa) (w 0xecc05244299072 0x10442f140918122 0xe4431b43b38bda 0x188415e87008723))) (q (q (w 0x150c08c89388c43 0x20ec3bc875a9073 0x16462c888568ef3 0x215e4cf86d50565) (w 0x106620e84190b0d 0x10760fa856d0ed1 0x10ca2b6c20d13a9 0x13ec36e45918b22)) (q (w 0x1e063c089eb8a0a 0x24a227dc4fb0cf5 0x113a2c7c17b0b1e 0x2ec336408f811e) (w 0x1e2439d444f8d82 0xff620083fc8cf7 0x142233dc67b05a1 0xff421845098a22)))) (q (q (q (w 0x1c08343fd880a 0x1d6c3104405800a 0x121442b4621859a 0x215e15b84168f13) (w 0x7aa129c2530909 0x5644f441eb856a 0x1c5e38b81f493d3 0x27b614582350f69)) (q (w 0x27be220819102b5 0x27c6334827f0d79 0x1b3c324869b0e8d 0x6ae0d585588e8f) (w 0x238a0ecc1d9133d 0x4c4e2455980be 0x12144e248e3890a 0xff61e983fc93e7))) (q (q (w 0x20ac4f949f58162 0xdcc3a249f38026 0xf7c35e49f78c1e 0x1d7421849f98bfa) (w 0x17ac1ef85d493f7 0x10c421989f906ea 0x184c1ef87068bab 0x10c420887fe8bd7)) (q (w 0x10442f549f9886a 0xf4c36549fd8baa 0x27f44fc49ff8c26 0x188c2ac86be93f3) (w 0x1ac402a85e28ab3 0x28064fa868893fb 0x26ea4fbc9f70dad 0xb044404a038886))))))) (q (q (q (q (q (q (w 0x281e0108804940b 0x8f450189a5107d 0x1e040f6851711e6 0x27dc35849a58e0a) (w 0x21524fbc3d313ea 0x1b6c23782f3139a 0x1b4c26786970dae 0x1c7c4fa849113ee)) (q (w 0x3404987f5122a 0x3744da87f9130e 0x264c28d8517030e 0x39c11e875710f6) (w 0xa3c0b383d3076a 0x1a5e3828781134a 0xecc36e895b13c1 0x21122eac5d513f2))) (q (q (w 0xa4a422c167130a 0xb542b342938512 0x26ec4cb815b10ab 0xa4c4c989b90a2e) (w 0x56a4c2c23d140a 0x191a4cbc0d101b2 0x118c0c883c9073a 0x20ac0df8997100a)) (q (w 0x26e428b87f90882 0x6fe11e89850b3e 0x6fc1478517130d 0x1e0411e89850b3e) (w 0x1cf20dfc69703da 0x11922cfc05f06e6 0x6fc382469788a6 0x1cf618483c6837f)))) (q (q (q (w 0x262a4c3c1c90935 0x262e00781710012 0xc243f882e30e11 0x6fe0df89388e13) (w 0x269644084411291 0x16844ddc4150865 0x27860158194939b 0x17d24fbc51713a1)) (q (w 0x264c2b382ad01fe 0x1e0416184f5047a 0x1e0450184f693f3 0x6fc30989f709b6) (w 0x13de0df861309ea 0x11724fcc1bf13f1 0x261421f896f0ba6 0x5cc0b388450ff2))) (q (q (w 0x10b411e887b110a 0x27e42f7841f09ea 0x182428d860d08de 0x136c3c081ed09ee) (w 0x174e0df861313ee 0xb0427b89a509e9 0x174c144828f0c0e 0x184c4fb84db0f02)) (q (w 0x1dbc0f841bf837e 0x26d442a89e88513 0x1edc26d823d1326 0x27dc0df87050522) (w 0xf4c36341bf8f02 0x7a41a8428f8c1a 0x24612e809083d3 0x23f212ec1ed0bb5))))) (q (q (q (q (w 0x97c3f64291818a 0x25604a871e86a3 0x245227ac2331115 0x112c23b44f7800e) (w 0x13de00a84f688ef 0x9bc08f82d50559 0x1e0438282d9047a 0x3340ab41bf837e)) (q (w 0x77c4cf45d381a6 0x181e0df86e28bb7 0x162e259858b1251 0x131a363c77d1251) (w 0xddc49446e385ca 0x1dbe0f3897e8e3f 0x1e7a10fc21f1041 0x8ec0ac479f82fe))) (q (q (w 0x71443c89468fdb 0x1b9c1e886ca908b 0xb84177885090ab 0x1a8e17d86a290a3) (w 0x198e33181bf0dcd 0x181e410851d0c0d 0xab42b3809302ad 0x26d43ab87591326)) (q (w 0xb5416c8607047a 0x20840df84fa85b3 0x6fe28e866305b2 0xb5416d884509f9) (w 0x27a216ac1bf0a36 0xb6615685670126 0xb6415f82c11341 0x1d5c43d899302fe)))) (q (q (q (w 0xa4a160c9b5047a 0x8f416082d3134a 0xbac17288508527 0x6fc14982d48583) (w 0x8ec11989408527 0x8ce0c6826d071e 0xb4c21181bb04d1 0x6c4228823305ae)) (q (w 0x146c149818d0cfa 0x26f20d8c781037e 0x55c4bf41bf80c2 0x110427a87f88467) (w 0xa4e11e879104d3 0xb4e11e88011009 0xb5621681b10a3d 0xb5e11d80d11005))) (q (q (w 0x2f43db879907f1 0xb6e065864685b3 0x26d40ad894913d1 0xe3e40083f885d7) (w 0x24321c1c38311e9 0xacc15683f9836e 0x13ee38d82ce8847 0xa8a16dc2db0be9)) (q (w 0x27a40af816301ce 0xb061da82c105b6 0x13fc33f87910e05 0xb6e36d865b0a0a) (w 0x89a27ec0491119 0x8ec1c7422780c2 0x13fe16b82c0871f 0x8f415981c504d1)))))) (q (q (q (q (q (w 0x71c25b89be84d3 0x58c0ac87f88beb 0x5fc0ff460782b6 0xe1c30046478446) (w 0x184a32dc275050e 0xb64365863707fa 0x1e1435684ff0ba6 0x13e421681b10526)) (q (w 0xb4c054823d0566 0xff6382878104d2 0x196c27b895b1231 0xb4c149864b05b2) (w 0x8f415682b504d2 0xff434487050f02 0x27442343fd8362 0xa4e14982ea813b))) (q (q (w 0xd9227fc6870d09 0xfdc3fc45d38f96 0x26c1cf82c1008a 0x8f440785a70ad2) (w 0x1c141fe842d0362 0x26c26642c18882 0xb0428143f78132 0x59c12788848583)) (q (w 0x4042b387bb058e 0x8f41758047008a 0xb041fe81b10f02 0xe3c3c045038e0a) (w 0xe3e1fe85030126 0x11c01f80451161 0x125c1b0833a8a07 0x12940de8201097a)))) (q (q (q (w 0xbdc4158487043a 0x95c3b5817f05e6 0xfdc13782730996 0x181c04c80930136) (w 0xff41c789b50a06 0xb0638282c105aa 0x109216ac38d1121 0xb6c2a843618762)) (q (w 0x16f432a42db8582 0xb6c0668705047e 0xff616086d8871f 0xff4134c2690f01) (w 0xe3e16086db071e 0x1842134c2690e09 0xb5c16c86c913ea 0xe3c31a86db0e7e))) (q (q (w 0x9a613482db0582 0xe0a16bc9491325 0x10c1b442d980f2 0xb9417083c28087) (w 0x9cc06182a285b7 0x57c0aa815913d2 0x83c34f438382c6 0x1a5c44f438f8eb6)) (q (w 0x23940ad88fe87fb 0x12ba243c309113a 0x14d40fa4567841e 0xd461a889c68b7b) (w 0x198232dc3e905b5 0x67e1d88585033e 0x25ea119c1610465 0x8ca330c15502be))))) (q (q (q (q (w 0x70c466423382b6 0x19f619e836a8cc7 0x199233fc1c902ad 0x19ac332456b8ad6) (w 0x1a1e313893d0d1e 0x960128021078d 0x1d0234bc3c70626 0xec421546c98506)) (q (w 0xec642c8443069e 0x1b6617882f30849 0x2164221834f06c1 0x5bc22887f886c3) (w 0x1c6e34c883a8e07 0x1b5a37ac0af0de9 0x16fa39fc6b106e6 0x114c2c44307860e))) (q (q (w 0x45a229c45102d2 0x36443a45bf8f1a 0xd561aa85c28e83 0x21b41e3802711f1) (w 0xb422e1c443060a 0x196c21247b78c16 0xbb617682ef136a 0xbbe2d3823d1079)) (q (w 0xf8232dc8230d7d 0xa1c2dd43e1874a 0x4c4099861313aa 0x10241aa84b28b77) (w 0x16742d887b90932 0x15142a38549036e 0x3d402f85590512 0x25f410785bb1272)))) (q (q (q (w 0x188c38386950dee 0xe5c27c892d0d7e 0x14642058437106e 0xd1c3c087a31042) (w 0xec41f0842b069e 0xd564af842711e6 0x137c0a182870c01 0xb449585070bc6)) (q (w 0x15e42bd872d0f72 0x2084107846f134e 0x10ac1a783470f46 0x14641f086d30dae) (w 0x1a2415e88f30762 0x1b7433c86db0c32 0x257c4f583550d62 0xb6213851d084e))) (q (q (w 0xd56306827d0ce5 0xec62f3817b0bb9 0xb21f0c0550d3d 0x2012016c4270a2a) (w 0x56a213c19101b2 0x63c235442b81fe 0x219c3754437861e 0x1aec33485fd08d7)) (q (w 0x10aa24cc6b30d0a 0x2bc4d8442b8202 0x141e07e88aa89bf 0x55a2a2c0fd12b9) (w 0xad44a345598386 0x1e8a2cec2cd040e 0x20da2ddc34f068e 0x10941d2c3a50756))))))))) (q (q (q (q (q (q (q (q (w 0x1b641b085bb0757 0x17763c088f30872 0x114c0cf83e70b85 0x9fc2fd44538886) (w 0x170c2bc875a8b87 0x1c1c4be817b04fe 0x24b434a86f70cee 0x1464229882109f2)) (q (w 0x4fc01688f30bba 0x10ac149413f805a 0xf9c45f88930e82 0x8f4501870305de) (w 0x23cc0168421027e 0x1be209fc5dd0f02 0x94283863700be 0x20dc1ce84c50c0e))) (q (q (w 0x8bc2ae42938d7e 0xbbe02f81f5083a 0xa4c1fd81250c6e 0x19dc383817b04fe) (w 0x13e435f86950dee 0x125c24981b70392 0xe94212834f068e 0x208436c8781005a)) (q (w 0x23cc09f83610bba 0x7c21f3c51b0527 0x10fc4d1441d923a 0x1bd409c86128843) (w 0x1afc37386770c6e 0xf9c20584f9125a 0xa4c0948821027e 0xb209fc5dd005a)))) (q (q (q (w 0x4fc086c23d021a 0xa4e28a813f8f02 0x48c0ab81110129 0x19ca088c0fd0a0e) (w 0x158a1f3c6f302f6 0x1de2229c1ef0e36 0x5ec229450784fa 0x1bdc3738677041e)) (q (w 0x13e449686bf0d2a 0x20842898497036e 0x4fc20587810b76 0xe942128347069e) (w 0xa4c36c88f306c2 0x1e2a229c13f0a2e 0x265c3ab45dd815e 0x1e0425381c91336))) (q (q (w 0xd3c1a38493092e 0x1b6409f83a5084a 0x114c479829306c2 0x4441fd8696827f) (w 0x4461d2812511ee 0x5ec08882ef0c59 0x125c32f81b70392 0x10941a783470b76)) (q (w 0x1b641b086d3074a 0xb4344827f0872 0x27ac33c86b111e6 0x44609f86db0cda) (w 0x5ec02f871708b9 0x16ec24b865f036e 0x10fc212834f068e 0x18b436983a508de))))) (q (q (q (q (w 0x1b641b086d7033e 0x44428e851b0252 0x1b44479802d0db6 0x19b44f586790d62) (w 0x67e28a8111827e 0x17c214850f0f51 0x141c30081250c5a 0x1b5a149c689041e)) (q (w 0x197c0bd82930a26 0xeac33c840b0b76 0x1b641b086cd0da6 0x1ac4479802d033e) (w 0x4fc33689eb0dba 0x43408885170222 0xb609f89eb0cf2 0x2bc086c78d1361))) (q (q (w 0x4fe2ce82d08223 0x432088c17b0221 0x1143ac419f8506 0x1c444d342939106) (w 0xb6176802c85df 0x1b8a176c2011041 0xd44312434785ce 0x1542f6434f8bfe)) (q (w 0xd8602f87b086a3 0xe962c084d511c5 0x46a1d5c023032d 0x1a8c1ae43fb80a6) (w 0x109632b85aa8817 0xf661ec83dd0b0d 0x12c2031c06306d1 0x16842dc84330686)))) (q (q (q (w 0x103c219434386f2 0x272408d437986de 0x1400680dc87bb 0x740ce88f081bb) (w 0x7cc0f880890076 0x1d4c29a811b0232 0x69423b401d8496 0xb4400e82ce8077)) (q (w 0x21c08b401d8e46 0x22ea043c0ab01d2 0x344bc4089820a 0x67615e89a68157) (w 0x6964ef807102b1 0xdaa0f8c23b1321 0xb04349423b91aa 0x10e614b826e8853))) (q (q (w 0x114e06a80cf0c7d 0x260223bc9b11041 0x15aa253c00f0012 0x3cc3b144d58c16) (w 0xd14071450f872e 0x27c4342456b8926 0x16e610b84b08b3b 0x4622ddc4110861)) (q (w 0xb0c15745e78e52 0x8041d581fe8bf7 0x17fe10785dc8757 0x4fa305c2470a4d) (w 0x1a64420463f838a 0x197e15b82cc8caf 0x1062034c06906d1 0x116c34744198a72)))))) (q (q (q (q (q (w 0x75412687cc8a73 0x21c07481a30032 0xb3408d80eb05a2 0x3a638982cc8033) (w 0x6344548441101d 0x3ae0e181c510f6 0x20820d1c5170361 0x83c0f741b18756)) (q (w 0x60e111818283ab 0x126a126c3270729 0x3c2193c339038e 0x1cbc42940318062) (w 0x9f405787b28cf3 0x19461ea86508d2f 0x71410081a70ea9 0x3cc0db8288834f))) (q (q (w 0x462351c4230556 0x1a8c07982b505de 0x6a177c20f0846 0x10cc21a83190832) (w 0x1a640f9835d0102 0x15f439a87ab0a76 0x6e1ba85770af6 0x1b32040c1c91289)) (q (w 0x1a7c3e143198866 0x276a1aec20d00a2 0x121220cc207041e 0x8f4382421d843a) (w 0x107612e841c8a77 0x1b2c309894306c1 0xd4c373863713fe 0x1b7c4fa860886c3)))) (q (q (q (w 0x1a7e36986310d8a 0x1a52147c28f0dc1 0x18ba351c701041e 0x1eb41af43918722) (w 0x244437046c59362 0x40420a46d992a2 0x7243eb89068dbf 0x1bae11a87048dc7)) (q (w 0xe9201dc31b0075 0x25c04e876b0872 0x203c4e2856908ae 0x267a21cc23d0b4e) (w 0xeea379c1a90f92 0x1be61e986f5816a 0xc0e1be8303109d 0xdf617082e306d5))) (q (q (w 0xd161b5834506d1 0x6560ca89e11099 0x174a025c4610095 0x1d0c1cc87cb0086) (w 0x265440144618612 0x1ed40658295001e 0x1184160861113da 0x8f4381889305d6)) (q (w 0x110c37d4461936a 0x1c1c17583870e1e 0x11844e989b8870f 0x2012230c5130796) (w 0xbec23189b912ee 0x1f2c1b587f10ad2 0x13f4020804906da 0x144c4da823d0e06))))) (q (q (q (q (w 0x2014054879c8df7 0x15a44dc82fb08c6 0xdb43e587f106d6 0x207c36f8047007e) (w 0x8f438186fb0566 0xe1a36fc513136a 0x133c12b82a30b92 0x255c4db818704ea)) (q (w 0x10ac04d827304de 0xbac11e809307ee 0x9d448c85f88df7 0x199c43d80bd09ee) (w 0x220c15a823d031a 0x171422184388ccf 0x76c11e83b50cce 0xf2221cc8071106))) (q (q (w 0x346184839d01a2 0x26e421c83870c21 0x1b7c17586fb01a2 0x2742068c4610a26) (w 0x144c06883878582 0x207c15940d19246 0xdb433c443989fa 0x8f41498439056a)) (q (w 0x1bcc139446187be 0x133c27bc4f71356 0x220c0ed82b50f0e 0x118417586fb100e) (w 0x8f438183df050e 0x76c11e84f685d7 0x2742230c883100e 0x34448f851305d6)))) (q (q (q (w 0x26c23040d19246 0x3441c342eb936e 0x1f02068c5131246 0x201423480210972) (w 0x20121c3c191061a 0x1d62230c02b0052 0x1244212c435084a 0x1b0c1b4836b06da)) (q (w 0x9d406380d90042 0x109227bc4611326 0xdb44dc849107a2 0x8c0ca857506d6) (w 0x13dc13981850316 0x8f438189d1123e 0xe1c220899304ea 0x344230851305ae))) (q (q (w 0x68c28c89271246 0xb5e002833c81a3 0x260c162899b0a3d 0x271424887590566) (w 0x841a2836b05ae 0x1411e80d901a6 0xe1e2308993000e 0x166c34c84090631)) (q (w 0x18841cb85770afa 0x1054274891f136e 0x3cc41582c50a3e 0x12443ac82b3049e) (w 0x20840c2899304ea 0x8f4139832f0316 0xdac16b836d0e1e 0x8c0c88195068a))))))) (q (q (q (q (q (q (w 0xe1c13981850316 0x6562308993047a 0x6560ca84610fd5 0x26da16bc023140d) (w 0xf5412b87c90a1e 0x11a427786bd0546 0x8f438784410eca 0x68c35788050152)) (q (w 0x194435e42a38bfa 0x19143b282970d72 0x201c44187c903b6 0x15dc2a1880d01e6) (w 0xa8c3aa88210eb6 0x34c2fe86af0c52 0x8f440280c701b2 0xb5c4c9827508c2))) (q (q (w 0xa8e0d186850d76 0x6dc2d3842103a9 0xb2a18cc24f04ae 0x269438782b5087e) (w 0x1af423783190c8a 0x1a1410786b904ea 0xb1430a42cb8346 0x1afc4b888351102)) (q (w 0xa64359864511ca 0xb2c28a828d09e2 0x9d4230800b000a 0x5cc34286bb1326) (w 0x6440c58821030a 0x68c16b81950546 0x110438742cb81a2 0x65415181910596)))) (q (q (q (w 0x3440d1899305ae 0x7c40ed80948323 0x13a44cd85a6832b 0x147c095881c8547) (w 0x1c3c22087f101ba 0x21ec151829304a2 0x122423387ae81bb 0x37414a80cb1056)) (q (w 0x1241b5870b0546 0x21ec0ed81c90082 0x24e2065c29304a2 0x15dc06ec543022e) (w 0x2a4079891f0eb6 0xfc1028821020a 0x21ec13a823d0566 0xb3438986328257))) (q (q (w 0x3cc082891f0256 0x21ec13a80cb0566 0x2a411e8293056a 0x269c3ae84328197) (w 0x2ac1c5882111f6 0x4416782070592 0x15dc01f804506da 0xa4c15a80dd0b42)) (q (w 0x247c082810101e6 0x116054823d0872 0xc8422083c1101d 0x115c4c640dd86d6) (w 0x61c23184c909ea 0x104024836b01ba 0x114403879103b6 0x116149823d0196))))) (q (q (q (q (w 0x76c379882b0aad 0x9540d4823d100e 0x20ac4ca87988197 0xfc1b5870f08c6) (w 0x6a412a80cb008e 0xa4c022827304de 0x118c33e4045847a 0x130c3f082d30ba2)) (q (w 0x9cc0d482571056 0xbac274876b05ee 0x8f4137845102b6 0x4ae41c857681bb) (w 0x13409582cd123d 0x3cc08180dd0257 0x56c13a82b50196 0x8f4139826f008a))) (q (q (w 0x18cc1c7862681bb 0x7d42b185330232 0x118c11d8275009a 0x3cc0db882105a6) (w 0x1d644ce87611102 0x95c41580dd1106 0x114228815b05d6 0x9cc13781a902e6)) (q (w 0x8f4137870f047a 0x56c172880e81bb 0x1d6404a81db82ae 0x1c3c454887a812b) (w 0x46c49c423b901e 0x1340fa85630a66 0x20840e684910642 0x21ec0758173030e)))) (q (q (q (w 0x6dc06689970152 0x96c0ca882b03e2 0x8ec228815b05d6 0x94602280dd012a) (w 0xc8418a838b00f5 0xb9c0e684430922 0x7340e288f2839b 0x13a426c851f05e6)) (q (w 0x3340ca825b04a2 0x265c0ad82eb03e2 0x37404a823b08a2 0x68c0c88927008a) (w 0x32c441404581a2 0x32e11e826f04e6 0x10c2068c9050eb5 0x17c00e40dd87a2))) (q (q (w 0x65629d826c8323 0x6520e6c2fd076d 0x208211dc185052e 0xa4c04a42518316) (w 0x18b40748688812b 0x9b622a85da81d3 0x2392055c0110155 0xbc4183429385b6)) (q (w 0xb2616d88368547 0xc0a0b8c171094d 0x15400d42cb8016 0xb0626d82c08037) (w 0x1382151c2f50545 0x5a047c3b9011e 0x5e08186f10a02 0x1a9216dc3d10b91)))))) (q (q (q (q (q (w 0x3c2175c69d0a02 0xe0403341098212 0x14384829285eb 0x240c47f89090612) (w 0x1c2c45083668607 0x12e192804a860f 0xf4c4ff84110c01 0xc561da84350866)) (q (w 0x80218cc4a901c5 0x2bc336432183c6 0x2bc33b43258c02 0xd9e19284f90c26) (w 0xe1e30c84f90c45 0x72a0dec1bd0755 0x90426641cb8fd2 0x3403e43ab873a))) (q (q (w 0xcc436e407d800e 0xede122808a8663 0x172c2be850d0cad 0x21ea210c217059e) (w 0x10960bf879f035e 0x1afa21cc9ad0c5d 0x17c35d44558822 0xa0c39b44638c66)) (q (w 0x5ec45687c488d3 0x11543584491926a 0x876111821c88ab 0x126a0d2c1a50409) (w 0x25ca111c49304da 0x9b63aa81030056 0x18220c0c1811041 0xdcc34244a7816a)))) (q (q (q (w 0x1e6c21744e98d22 0xd0416e8038885f 0xdc420b403986b2 0x18d216ec431086a) (w 0x1ed406b85f1050e 0xe121a0c27504de 0x10e17f87cb0086 0x1a4a1b8c46f0b15)) (q (w 0xddc348868f114a 0xe1634885df0d0a 0x1c1220bc8c31041 0xbf422d44bf897e) (w 0x2082278c6d30db6 0x7743ac44f5834e 0x1dd416841dd83ca 0x13de00388ee83cb))) (q (q (w 0x71417382e30935 0xfda280c63f09fb 0xf941e2450d8886 0xa4c43643e58732) (w 0x143e22183050646 0xdd402986c70a91 0x6dc2de455787f6 0x16f63b388b68b17)) (q (w 0x231a15fc2bf11ad 0x171624383090672 0x119623284ed07f9 0xc8e462832305f1) (w 0xd4c022c0450e09 0x1bdc15e861e89db 0x18464a687048bb7 0x264c3824615861a))))) (q (q (q (q (w 0x169e2d387048c3f 0xf601e81e90925 0x22220f4c37b0841 0x13b43c04421866a) (w 0x13b601085228927 0xb44166820703d5 0x26c04b80ca83d7 0x8f611e880f138a)) (q (w 0x198a291c5b508bd 0x2082322c00500e2 0x83c176465180da 0x59c3fb42ed840e) (w 0x8de11b87048caf 0x242410184bb08cd 0x6cc4bd44bb831e 0xe3427641b388ce))) (q (q (w 0x16ac391886a8cc7 0x81216dc2db0862 0x62c09182730552 0x1dbc24a466780e6) (w 0x262c415847a8cf3 0x11d4013857488f7 0xbe223ac8ff1206 0xe64164469d868a)) (q (w 0x206a164c2f307c6 0x1bc0ad839d019e 0x1be228870900ea 0x114618485250d39) (w 0x111a11ac2351389 0x89449f8321057e 0x48a112c1c50e9e 0x228c21943218152)))) (q (q (q (w 0x19e40f18844888f 0x160c4204525838a 0xf441dd45838422 0x843aa469d85fa) (w 0xa0c13246a5804e 0x1b7e1ea86f48d8f 0x14da378c29904dd 0x10d229bc76904fe)) (q (w 0x16542d083bb0f8e 0x10a21ac5470a86 0xce4479404385e6 0x1034207854a8de7) (w 0x1bee3f3866e8deb 0x1c0e17e83751031 0x7ca385c94f0e09 0x14bc0ba873b0342))) (q (q (w 0x5d62a485610a8e 0x19aa0d0c0af1169 0x14438086f70422 0x1c4e47681228cd7) (w 0x16fa129c45704a5 0x133438240f581ea 0x14e029871e88af 0x1c12266c7f50e09)) (q (w 0x13dc38247178eb2 0x15a443788dc89ef 0xfde12083f70992 0x1f8238dc8b71041) (w 0x13c4360412b8256 0x1c1c4a1845a89e3 0x24d427884f90d96 0x14e629c869089e3)))))))) (q (q (q (q (q (q (q (w 0x135e42f84d71021 0xfee1ba877f07f5 0x1c1238fc7a70e09 0x132438242398472) (w 0x131e26387048993 0x1c12265c4cb0e09 0x1d9c38244438886 0x131626287048e53)) (q (w 0x1c12261c4c30e09 0xe6c38243998732 0xe761ce87048737 0x1c12269c4d30e09) (w 0x8fc38242418482 0x16162c28704847f 0x1c122d4c5a90e09 0x217c382472f900a))) (q (q (w 0x1cce39987048e6f 0x1c1232ac6550e09 0x225c38245698ad2 0x1d6643087048e83) (w 0x1c122c0c5810e09 0x1d2c382475d910a 0xeb61d687048e97 0x1c123b0c8c50e09)) (q (w 0x237c38246a18d42 0x1d9646e87048ec7 0x1c123b3c9490e09 0xc4438247698ff2) (w 0x1dbe4db87048623 0x1c123bac8eb0e09 0x220438247578eae 0x1c3e38787048eff)))) (q (q (q (w 0x1c123c6c8490e09 0x22e43824791938a 0x1e6e4b487048f33 0x1c123cec9ed0e09) (w 0x181c38242d385a6 0xb601687048c0f 0x1c12213c4270e09 0x201c38245c38b86)) (q (w 0x1e8e4f987048f3f 0x1c121d2c3a50e09 0x3ac3824347868e 0x1e9e441870481d7) (w 0x1c120edc1db0e09 0x25438240cb8196 0xb5e16b8704812b 0x1c12230c4610e09))) (q (q (w 0xeac38247ad912a 0x7760ee87048757 0x1c12212c4250e09 0xafc382450f8a1e) (w 0x8d611a8704857f 0x1c12286c50d0e09 0x1bc38243238646 0x16f62de870480df)) (q (w 0x1c121f2c3e50e09 0x8f438242c98592 0x1ed64e58704847b 0x1c122e8c5d10e09) (w 0x135c38243f787ee 0x1c1640585de89af 0x127c3dc831d0965 0xc7616785cb0af6))))) (q (q (q (q (w 0x23ca24fc0d50ccd 0x172e039857b8eaa 0xad446d84c50555 0x248c48f868311e6) (w 0x81c0fb808311a6 0x110415484c883ef 0x52c0fb874f0d52 0x1fcc1e583f109ce)) (q (w 0x172c0c7802b0526 0x1c0028515082a 0x1cc4ae85450016 0x4fc13f89d083ef) (w 0x10c42d58723038a 0x2c49188f3123e 0xf2c24f88af03ee 0x1401582930876))) (q (q (w 0xac149843b082a 0x1cc2bd8545000a 0x23cc0e289c083ef 0x1b9a0fbc00b03ee) (w 0x236c00b443b8bd6 0x7dc081815b05b2 0x13f42de4017820a 0x43c12c80a6893f)) (q (w 0xf1404f80ed075e 0x33c1208765073a 0x7dc24f88f2813f 0x20ac2fa40a7802e) (w 0x230447981a712aa 0x5c053806d0386 0x1b40e388cc802f 0xec257406d800a)))) (q (q (q (w 0x18fc410403b8962 0x183c1e98744814f 0x26604c84ca81db 0x1622087c2550541) (w 0x110c29241f78a4a 0x966106858e8483 0xa6e14d829d001d 0xa76154848d0991)) (q (w 0x10ca150c39302e1 0x1aca154c6e70ffe 0x1304372439392e2 0x123627e898e875f) (w 0x1b4224fc1d30371 0x16e2257c55309f2 0x5a425744b186f6 0x138a0b4c16f02da))) (q (q (w 0x174a0b6c3b90f2a 0x10e0b48043066e 0x1c1a0b7c66b0bd9 0xf4440b433790aa) (w 0x1306108875e895f 0x1d7a0b7c16f0ced 0x275435288210922 0x9c30880a90f02)) (q (w 0x150441044fd8052 0x9c27e820704ba 0xbdc19e8939028a 0xa4010800506d6) (w 0x37c04b839f01ca 0xe5427644fd8926 0xbcc24980e509fa 0x13f604b839f05ee)))))) (q (q (q (q (q (w 0xece2f283b30865 0x1d7c106851b123d 0x275435288210922 0x9c05486110f02) (w 0x13f424980e50052 0x1433e44fd812e 0x24e22a0c0210052 0x124c072854109fa)) (q (w 0x13f604b839f05ee 0x12be36d84af0d99 0xcdc20981370c45 0x26e405484af09f2) (w 0x105422344139246 0x9d4279846d026e 0x1a94410817b0cf6 0x1a5420c85050d02))) (q (q (w 0x9c27c86f70cee 0x111a09bc5170042 0x13cc18e846d10ae 0x79413a827704f6) (w 0x1a2440b8419079e 0x1924367866d0dba 0x2a449681370d36 0x84276836d004e)) (q (w 0x24e420989230a2e 0xdac1b6833d0c22 0x144dc839709da 0xbdc0108029004e) (w 0x198c1cf83a70742 0x37c27e88c90286 0x86249809701ca 0x192c06fc4f90f09)))) (q (q (q (w 0xe0417a806301cb 0xe641e0809705ca 0x1e02031c1690042 0x130209bc7bb0562) (w 0x18b42f186d70f8a 0x152432783e683cb 0xac6026811b0ee6 0x5ec17ac46f0ac9)) (q (w 0x189431886330c6a 0x6d2158c04d0562 0xac4103825d0536 0xbe41948137001e) (w 0x6641b6849d069a 0xd9424b84c51042 0x10c038803f0082 0xb9430383390fb2))) (q (q (w 0x23e209bc1690732 0x232a0ccc5c50886 0x1c5438e83390656 0x13220dac16900f6) (w 0x1c4303429b914e 0x4da158c09705ca 0x25c05482b1036a 0x3240cc80630732)) (q (w 0x124c01083bf0782 0x1ecc49c413785ca 0x9d414f825d123e 0x130c1a682f91276) (w 0xce43ec8043092e 0x208403d87150e3a 0x5a402682e50732 0x1ec03880e480f7))))) (q (q (q (q (w 0xf0404b80a9026e 0x1c601080c900c6 0x1041b287bd092d 0x5ac0b183390086) (w 0x3241cc809700e2 0x10617280210782 0xda419c87cb0465 0xb94064804106d6)) (q (w 0x841cc83c1012e 0x13e40b7404182d2 0x2084054893903ca 0x1f2c013861100c6) (w 0x1d3417283990782 0x25c249804101b6 0x860b48021077e 0x36c01086a50f01))) (q (q (w 0x23cc04b84930082 0x1062d088408043 0x20ca021c5190465 0x4841b44063812e) (w 0x10f427680630782 0x1b9c031c4930042 0xee2038c0631242 0x38436184ed0ea2)) (q (w 0x25c1cb80a91372 0x144c03dc49300c6 0x37c47b40c980e2 0xce406480d501cb) (w 0x326010809711e6 0x18ec22289331041 0x114c243829105b2 0x25c17280a90892)))) (q (q (q (w 0xefc01080d50926 0xe7a064c0c90de6 0x278c4ff412185ee 0x16843c983b90d4e) (w 0xda41b68315115e 0x26e407080750052 0xe5c05480710192 0x1c62498021012e)) (q (w 0x1b9438c828302d9 0x1b0c33786030dc2 0xe5c054851700f6 0x146c24989b900c6) (w 0xa401380710c22 0xcf404b849301c2 0x124c04b890f0242 0x23cc19c80e480c7))) (q (q (w 0x8404b806301aa 0x57c0b187a280c7 0x25c172833902c2 0x8403180c50182) (w 0x1a82031c8f302d2 0x90c0b38589096a 0x71c2b4888f130e 0x1e64221875902ae)) (q (w 0xbcc3d788f305ee 0xb941e08029073e 0xa60318493012e 0x55c0ad849b11e5) (w 0x1c6031809705ca 0x840318029105d 0x1c403a836a80f7 0xa4031802100f6))))))) (q (q (q (q (q (q (w 0xa60b482f88043 0xfca031c16907dd 0x5a439b407182d2 0x4e0b4801280f7) (w 0x22007c169001d 0x5a41f6400982d2 0x3060b483f4812f 0x15d2064c1690e95)) (q (w 0x5a424240e182d2 0x4860b4894081cb 0x1e2209bc1691311 0x5a436a415f82d2) (w 0x5b60b4899e82c3 0xc7a0b7c1690e11 0x5a40b8419982d2 0x6d60b487a282e3))) (q (q (w 0x7620e3c1690749 0x5a44c541d982d2 0xa460b4830283cb 0xc1a14fc1690595) (w 0x5a410e42b182d2 0xb2e0b48322843b 0x11ea172c16908e9 0x5a411242f982d2)) (q (w 0xc0e0b484d6844b 0x1b1a0b4c1690541 0x4dc0ca42a1816a 0x1cf20b5c16b051a) (w 0x25c183c7430042 0x1aac27c869a812f 0xc760548876862b 0xa4218fc3e9060d)))) (q (q (q (w 0xc8e2218307075a 0x1742195c07701c1 0xc9c3d2802111d2 0x273a193c443104e) (w 0x191c415433d894a 0x1d9a19ec33d0936 0x110c479436592a6 0x5ac11d816c8703)) (q (w 0xbcc1cf807a82d7 0x119406482930477 0x184422185190a2a 0xa4a1d0c007000a) (w 0x184428c84650bea 0xe961d0844311f2 0x229c24a81fb06d1 0xbcc35085810676))) (q (q (w 0x17d4244896d05e2 0x1ccc0d685190a2a 0xe8422188f90c22 0xe6c3d643a1874a) (w 0x324179807a874b 0x115c12989370a2a 0x1ccc0d68443098e 0x24dc06442538c22)) (q (w 0xe6411a81e50a2a 0x1ccc0d6844305e6 0x7961d082530c22 0xf1c240826b0535) (w 0x7941cf802908fa 0x1c7c1a482cb04a6 0xe8439986110886 0x1a820f2c00d0022))))) (q (q (q (q (w 0x15a423e848905e2 0x1d6411186eb0f1a 0x110c00881e50092 0xe843088733035a) (w 0x2224249833a83cb 0x122414982f1047a 0x1ccc0d6844307fa 0x79430883a1031a)) (q (w 0x1ea0c6c5150a32 0xcec006839f0a2a 0x1e640148301060a 0x63417084430692) (w 0x55419c831083cb 0x5944bd84890056 0x8d617084430952 0x1c7c1cd83990a32))) (q (q (w 0xbcc0c683490f32 0x94e28a844303ca 0x122413581f70ee9 0x8d40b283c512f6) (w 0x1e6438f85190952 0x63417083490596 0x110c0f2856905e6 0xcb20fbc2530a2a)) (q (w 0x12a40f1820102ca 0x8fc19d83630a32 0x1e6438f81f7001a 0x15a4179818d0692) (w 0x3628a844303ca 0xb8418083350051 0x796138824283c7 0x1da4187839d02c5)))) (q (q (q (w 0x145403d855512ce 0x110c0f180e305e2 0x1d64024818d05c2 0x5a44684163801a) (w 0x8e44b281cb02da 0x16a40218515047e 0x38c28c8363061a 0x58c17982f70ad2)) (q (w 0xb8422187590092 0x1a82021c00d031a 0x123c17b80498a32 0x1622071c00d0086) (w 0x58e22181670dd6 0x58c11181870485 0x7920b1c4430e16 0x12c24481b302ce))) (q (q (w 0xcb2025c44302c6 0x12c3b4879b02ce 0xe740ab85f50392 0x1ec4b383c1061e) (w 0x110c01484a30a2a 0x10c247818d05c2 0x122025c0e3001a 0x34021848f05e2)) (q (w 0x59c28a84d88093 0x7ec210823d0326 0xa41a6888f061a 0xac422183090b02) (w 0x63417080490096 0x38c0068043091e 0x59c24184d880f7 0x58c0e3897a82c7)))))) (q (q (q (q (q (w 0xc2403d858108ce 0x124014804b10fa 0x3402181df01c6 0x36221818d05c2) (w 0x10e02c80f70231 0xf1a024c4550931 0x11840b586c301b2 0x12e1e581db0382)) (q (w 0x3fc15280df0f05 0x164c49c40598202 0x165c0e684ca80f7 0x117c0b685b304ae) (w 0x2a41398173030a 0x1a7c4dc82fd00f6 0x14ec11e843f0886 0x11447981c10c3e))) (q (q (w 0x17c103828880f7 0xa7428f8939097a 0x5b442e873104ae 0xf1c1e481850746) (w 0x1ec06c842704e6 0x14ec07980450096 0x5ac230861f036e 0x71441081c103b6)) (q (w 0x1fea025c1a311e6 0x47203dc46101b2 0x17c27880b10e4e 0x26e449c892d116a) (w 0x342498519008a 0x1ec11e843f11e6 0x76c0b580f30096 0x23cc0e288210382)))) (q (q (q (w 0x20a4145816c8097 0x76c0e0861f0096 0x42c38b404b91e6 0x40407f804b00f7) (w 0x2034357404b81fa 0xcbc36240b18bfa 0x70409b815681bf 0x39c00d40e38392)) (q (w 0x17b40a5820d0f86 0x1afc0d186950dde 0xc5437386230926 0x19603281228037) (w 0x39e3aa81a7032d 0x23040b840f79042 0x4060e281a712aa 0x6f2085c38d00cd))) (q (q (w 0xd41db411d82ca 0x210c41882670e76 0x4de18a87530ae6 0x13420b1c7251081) (w 0x5a618a840f081a 0x61621689570551 0x110c38587cf0991 0x994117817311e6)) (q (w 0x636297872d04c6 0x1e8401482cb1215 0x13741d784308327 0x157c2b1872d0d32) (w 0x81c042856c832f 0x248c48f819703de 0x133c3ac856b0696 0x32426484a30a36))))) (q (q (q (q (w 0x7040b68763046e 0x143c21b88210f02 0x1d840b783cb000a 0x5cc399846d1212) (w 0x6dc3088189003e 0x1e8443982cb0692 0x5be187800d0886 0xb2c0c983990789)) (q (w 0xeac33f41898f42 0x5bc0c483490f02 0x17a20c4c7a10886 0x133c2644193827a) (w 0xcfc0144197845e 0x1340798100834f 0x18420d9c8311086 0x9e0b78027061e))) (q (q (w 0x1e642218047120d 0x1b64219416f8392 0x33e0678188837b 0x71e370828f13f5) (w 0x20c20e4c17b0541 0x5a20e5c9610e22 0x10c42dd82490636 0x1cb42d084e109c6)) (q (w 0x1d2441285470a86 0xc5429441cd822e 0x77e18a82e883b7 0x161a0f1c3150a95) (w 0xc540bb41e5862a 0x7de18a847882ef 0x22a001c3150005 0xc5400e408b862a)))) (q (q (q (w 0x80618a83d8803b 0x64200cc3150031 0xc5416e4191862a 0x8d618a86f48447) (w 0xe0a03dc07b0f3d 0x9b408042398346 0x125c2c585b4847f 0x90e21f844108be)) (q (w 0x94e21180f30bcd 0x454340804b020d 0x364063836084c7 0x1400382630196) (w 0x11408a84590582 0x1bda06cc42d0d02 0x144c38380d90702 0x9d438782530d46))) (q (q (w 0x17c0d186950a76 0x1bf206cc681008a 0x1e1416080470f32 0x144c3cf81f10e0e) (w 0x1dcc07d86a3036e 0x65430f80a902e6 0x17c0d180d90eae 0x1c02023c681008a)) (q (w 0x11c373851905de 0x17c0d186950a76 0x2084023c681008a 0x1a0412781c501b3) (w 0x208402f804484a7 0x98e08c804d0e9e 0x78416685770a86 0x94c2a9877f056a)))))))))) (q (q (q (q (q (w 0x6a413a81a30d2a 0x1a0406580f30e5e 0x1ff4096801a84a7 0x208407e82750346) (w 0x32c08187850316 0x6e397853b0112 0x7d4204835708bd 0x1afc29a859b0e1a)) (q (w 0xe5c24985ab0b42 0x6dc2f584cb0862 0x154c127828b04ae 0x1e140c588210036) (w 0x40c07e86dd082a 0x1bdc12986370112 0x1d9c21f853b0886 0x3cc39781a902e6))) (q (q (w 0x6e21686810196 0xd9415a80f30255 0x20840e282ab116e 0x14ec0d18115008e) (w 0x11e47982750d02 0x1c040998351071d 0x62c02285191042 0x5cc08186e70f0a)) (q (w 0x190439780cb0036 0x23cc02386370112 0x1a54340853b0ece 0x1b9a00dc2750346) (w 0x2141b681331376 0x83402a87a8808f 0x6ac0b980470bda 0x1afc3a7872f1042)))) (q (q (q (w 0x1e1424982d701a6 0x1a5429d80890206 0x11e03d879f0346 0x1a6402382630c6d) (w 0x1c7c2bb857d0a86 0x79c0f080f3059a 0x7043bf879f056a 0x11e0ee81a30d2a)) (q (w 0x9ba042c2a501b1 0x36629d861f012a 0xb3c103874f11e5 0x45c01f85430aee) (w 0x1e7c0f880f30f0a 0x36405480eb056a 0x1a5429d861f04de 0x23ca042c0850346))) (q (q (w 0xa3414b8553008e 0xa9404282750036 0x8f427583c6810b 0x1e144f784610b4e) (w 0x1cbc06581050206 0x154c02380850c6e 0xa9400d8297051a 0x4144eb404784ea)) (q (w 0x34c04a8785058a 0x11c29d81a3019a 0x6c14682970aa6 0x6e0428637054a) (w 0x144c383895710d1 0x17b409381330dce 0x208427d87d30d46 0x184c15981b70386))))) (q (q (w 0x1e1406182b5020a 0x187c13780d902e6 0x11400d8655032a 0x1a5429d80850c6e) (w 0xc40d3401b8346 0x574269809103be 0x11b413a827709e6 0x12cc16882cf03ae)) (q (w 0x1c0410b837b0962 0xf3c1e683370a26 0x196435686ef0796 0x11e10983b50dce) (w 0x2d436589ff0e05 0x962042c6cb0c26 0x5580aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222846737750257574251306500102),(4,98967590600839),(6,15772475617),(7,98967590600843),(9,98967590600851),(11,118210050777247),(12,3568508561317665567577431767834423411974782986),(13,12550856828),(14,1072086299564922611997169934350),(16,14161666199),(18,118761685377159),(19,129208120172679),(20,116561924391106),(22,14832820430),(24,65289410679054060817121415),(28,55497419007054343473973257905663180870),(29,61146921975065661993044060364001869858),(30,8855495625549374685325),(32,1855545175393927185),(33,1288079526508879883),(34,12550856782),(35,275399525029981846483914011015848449689139623387127825),(36,39881383643388025501506794757380751407),(37,102816619405467),(41,100949475365900790123454481),(42,255041945181199826715679252497),(44,102814874558598),(49,977399330331181209),(50,716157013214765191),(51,968388282986668167),(52,936862535235395729),(54,8671005642625087955083),(55,69823841881953629843873951),(56,1013429226861772953),(61,102816619511965),(62,927828394523099279),(64,1058449279075737739),(66,529884280570544567938667962385),(67,86448526675474818955157523),(68,1058448728715944075),(69,34456525915544701768908806),(71,511841506800300719987525046715560516452374),(74,846779546565009542),(75,9187518998432672481474),(76,134154512720019),(78,116010826260627),(79,968376734893424787),(80,65289853400927223210492040),(83,96722736412686113875361838),(85,96768768565387),(88,86446092236734625036361754),(96,1121515617918664857),(100,9150666053678626570438),(101,102816619380886),(103,1058472920454783123),(104,34154552733074675485499430),(108,103366643876023),(110,1585333595798208599),(111,7489733916782701568022),(112,968387729405624455),(113,581890458266291085233161035922),(114,98968060395688),(115,71032878246906568029356166),(116,58034268917986448174694422),(118,29319661219454987001913369),(122,27505128679287941501263894),(123,71032878246906565814698030),(124,10551947485560669921311),(125,1734183115005848895502),(128,1058448728514576526),(132,65288783368159464466333832),(133,1085485721588998279),(134,23878351220449002249248790),(135,9150449855604658192552),(136,31132754692872166214721561),(142,8671005642625155195053),(144,58640023505268317957251218),(155,8782565635006407006921443971874822),(159,96721223748140282277273656),(168,7158129427602614665262),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(175,6899893026069574566044),(176,6641602578040927518875),(177,34155733486830477442940945),(180,2515308503280075556285756197109812),(181,9187320822454533054599),(182,98967590625448),(183,1080993118688862347),(184,810744151738220686),(186,86743637538542289527496718),(187,255045873156951779398740230154),(188,13208413748962376736809),(190,11031603344631304355874),(192,92919940833326),(193,1085494515534741673),(194,12987435655186334318689),(196,129208120172694),(198,15533198908101577072662),(200,1072086300081508007805330931743),(201,1080987616164053008),(202,102816686727334),(203,15167561779),(204,1085484072456175761),(206,11806479219254303776797),(207,299605367821352953635127107606),(208,83566574952471),(209,1581239),(210,62569069307998211073687698),(216,8486322025807008301102),(217,86446866914429972905386015),(218,117659825176744),(220,10994736881380184383498),(222,106394327572162323852042332),(223,1058442681200550027),(227,106394327572166722704310384),(228,93696215596118192817561625),(229,36573216069578322816000014),(230,164715609117155299606559870837244756705302),(234,11142342363015744405542),(236,98967926169768),(237,1841990940500246534),(238,102816619536525),(241,1747451636638908488),(242,1837523629186318408),(244,4612194978515957284881),(245,96722773211589328304087096),(251,14351814606019314769930),(256,15052993577442018426905),(270,1085466478256726191),(271,106114751733806),(273,123323420671525002857349199),(274,8671005648673207345294),(275,1085463728873414795),(280,3209985700644520189978),(281,8855495607955443761286),(282,14315123814493904920648),(283,12550840499),(284,74960558977053760920043654),(285,9150643533480325619858),(286,124259176767671),(287,581891969423525057926897156174),(288,1080993118688862383),(289,4787218187493858706623236904632334),(294,8855446081008154804368),(296,100616522227758),(302,1080969473349263407),(308,9150620989089882620001),(328,69823804979456633566838958),(329,972895730300936330),(335,581901340000755290431814746247),(337,118210990121095),(339,851278747542053002),(347,123617277192009961460531234),(351,106115422920874),(352,1035928528602734689),(356,1121522765482598606),(361,8486344547653704138886),(362,1085496716705276043),(363,102816619290759),(364,7637740263871517638790),(365,309521583406471141107037642808),(367,194621209395299),(370,69823804979453883109982376),(373,1917123),(374,765690009562390577),(375,56523849616816649693028366),(378,299615645461855733345564278798),(380,9187564043223227007144),(385,1117021915708014773),(387,127008090284239),(392,8671014676764995207368),(393,1035941177416278150),(395,59822521789457141373682874577469112358),(396,8855495625551656878252),(398,5571353610007043366938),(399,1121523315909517519),(400,87421510336535),(401,8671010164368804855982),(402,819738701105192983),(403,71032915230473305065775258),(405,968387731083411591),(408,128651182596171),(409,1585329197751664719),(411,1117015867252506713),(414,72846451511323793389117610),(416,74961333740315296645193758),(417,1855545175393804336),(418,113813212414094),(419,1999043),(423,963870386419859479),(426,8855256894083166642233),(429,15237519564973598654478),(430,2398328957002448101393),(431,12322780866295170981919),(435,100065758928919),(440,299615645461887276137289482254),(444,1585320401255915597),(446,13893132430),(450,7464540824947335871627681333772336),(451,1277980),(452,8892344068353730928655),(455,4169256925423617753102),(456,123155906273310),(457,8265105228602035347534),(460,14430150867),(462,14430134419),(466,136904366006419),(469,124259243876499),(472,8486322008206566809616),(473,1585390223801057296),(493,1585333595798102089),(494,1771099123350428106766),(496,11843165506083527901201),(498,118211795427478),(507,136354609979539),(508,6973639411135840378894),(509,3579082724898160951313),(514,86871888846983),(517,100953275899579284265820174),(522,15033663581),(523,1058449279075696686),(526,747788326878469900157426458666),(530,1058448729051619497),(532,74961887183172657987985472),(533,1022419930287661190),(535,29319845722928921512116294),(538,86748065148960638346387478),(540,8265069173412978876431),(541,1117015863091757145),(545,15772475619),(547,4169432588352093814832),(551,963870381855465495),(552,571993285735001815661434486886),(555,15168323762),(557,13208413754460270772294),(560,109413957820551),(561,8855364983772758269967),(564,36574175471427284128686105),(565,279803768724218858952274075673),(571,1288125156241432598),(582,1058449279075877039),(584,126456051392551),(585,1695927),(591,10994750418568285085706),(592,4169432579004432842800),(595,8486186877130685997079),(596,131957301805228),(598,13577312604388730871887),(603,129207784317098),(605,1085494518957334663),(607,115),(610,15235440819),(612,16376414386),(614,102815746965651),(617,16712114389),(618,1116998272919207993),(623,10551893424772149927961),(628,8855365002463449587776),(634,1058448728111824942),(635,1035946125620854931),(639,8486466157489234174016),(640,11806974655902626881592),(641,1085496714557874315),(643,279803768724178326555627741209),(644,4612231005115496538168),(646,129208119681171),(656,1360184397399375886),(657,1945611670450126886),(658,1080993118353318063),(659,2312442300355490579888528234397714),(661,14647165183078376472610),(662,15089887040847405711394),(663,3449143),(664,1445717610041311280),(665,3514655),(666,3547439),(667,4464404832802530803750),(668,886437612163876186140134916160),(669,12550856883),(670,3449113),(671,3547417),(673,3383583),(678,3247018815222519611406),(679,3186987),(680,1116972981198831736),(683,31133418915283601272782865),(684,7158178969948368552070),(686,91583030719768198914498574),(688,3481903),(691,13577312604388730609711),(692,15168348338),(697,3547447),(703,118211594018951),(705,34155733486820580630077454),(706,136354610184402),(710,2951834876848101343246),(711,255041945181199821217651351566),(712,130576975463107039395962894),(714,3449175),(715,3514711),(718,9150512907648506642489),(719,34155733468823774910734358),(723,134155586724023),(724,8670843515787550220422),(727,2941281),(728,3449191),(733,1585335794821455960),(734,71031550081329411241623686),(735,2066283055127776673814),(737,127243907094936548807204902),(740,4464634536726975152184),(743,747805852612901954708832616486),(744,129208120131762),(746,12987624833859011608673),(749,1035913683047817277),(750,2398324453952576544793),(762,129207784300683),(765,869297543829495962),(767,34154552728566677006180377),(771,1116999370014802054),(773,2312442301262406305528384630046738),(776,129208120033446),(778,1058472919917969543),(779,12987471685631076999248),(784,11806997156850951454767),(800,1022417731398590602),(802,8486434621845811880075),(805,80273610948698),(806,1008886590141939808),(808,87420772114478),(810,101167351980179),(811,1080969475833340048),(813,927827290380312637),(814,100949475365906288218857546),(815,1012731670813146649329471389730),(816,614090803558139176332473483398),(826,9150620988537844391975),(828,1080993118353334442),(829,26296534905579585715617823),(835,4665464298171224442130085615886358),(843,2398324453952106733582),(844,3514721),(846,103367622153040725921095702),(850,1058448728514551943),(859,8486430115490425069607),(865,1117015867252736089),(868,571996609764109550677863374870),(876,1080987069696835665),(879,12618117929805699014681),(881,1080993118353318027),(885,12282405043),(888,1121496924475826326),(892,12618009843414642122777),(893,8264961083723387428887),(898,9150449851753615007760),(901,129208187412646),(902,3383655),(903,124257364811959),(904,2629919),(905,69521167673662054769836182),(907,103366643867818),(909,1058448728715903022),(911,129758144553130),(912,1058459725644046478),(913,3547457),(916,873801144060690566),(917,1288059732078305294),(918,3449209),(919,102816619479190),(921,129208187412678),(922,3383599),(924,1292601819042373720),(925,11437373169657520111647),(927,1080977166776877137),(928,136904366022869),(931,27203930336646697224339496),(932,3579064711049407315990),(935,1058448728581857422),(937,3547423),(938,1058448728514674830),(941,1441214007528063023),(942,8486344548204064129192),(945,136904365793461),(948,136354609922226),(949,136355885252793),(950,1062978716488294539),(951,134154512982199),(952,3383607),(953,1771099121151404851214),(955,2398346971950243561486),(956,34155733486838174628380719),(957,176478126571600),(958,3481935),(960,186),(963,4464634531777360658488),(965,2398324453952576495638),(967,2810143),(968,124259176693906),(969,3383639),(971,10588822942266880737311),(972,129208120066218),(974,118209782390937),(975,102816619511962),(979,103366643867802),(980,2398346971951317434382),(981,3383631),(982,136904366006482),(984,3247018808625449869326),(985,2398328957551734079502),(986,8671010163818981802118),(987,11807033199947460124720),(988,3481969),(991,1080987070167130256),(993,1441187618644942865),(1000,13872496542762679066649),(1002,13208332681418425950255),(1003,129207784136843),(1004,129207784038539),(1005,11806461178466844139537),(1006,34154552728568326877552662),(1007,2398346976349900914710),(1008,103915594293390),(1009,96218677321870),(1010,11437445227251558137903),(1013,123708951281806),(1014,7158178974346951868550),(1015,972895730905194646),(1028,869297544030929050),(1033,3209985700644520189966),(1034,1441220604597829661),(1040,1425454),(1045,124806650757288),(1046,932332544376094859),(1048,1288077325875011598),(1050,4612122915974116999197),(1053,1585329197751697487),(1055,8486331036855090659496),(1056,1585329197751697425),(1057,1288077325875011610),(1061,1085494518957334697),(1069,4464580488581832212536),(1070,9150634525731381903510),(1073,972895730301067417),(1074,58639691477383589835980938),(1076,4464548965583463874585),(1079,136355885252797),(1080,118211594469399),(1086,1085496717980852429),(1087,1121523315976560841),(1091,1044962122311327951),(1096,1058460275534078091),(1100,1058460275534569670),(1101,4464580493531446706232),(1108,116009685147786),(1110,12214558774),(1111,1490998),(1113,4612122915974116933661),(1114,1245208),(1118,117269494144196338226946082),(1120,102816485294234),(1126,8486322025257252274310),(1127,896312544523829383),(1129,936862535235526815),(1132,8670987641422597144714),(1133,8670987641421523443850),(1136,103366643761299),(1139,864795044317896860),(1142,8486470663288824971407),(1145,234),(1148,8523413684433464967302),(1151,1040455773166624934),(1152,1612398074918617126),(1155,8855495625550381531290),(1156,127008760782983),(1161,8486511180284925698087),(1163,1040445877024710791),(1165,711647911263723535),(1166,927828394320977935),(1167,1572928),(1168,15033409632),(1169,1835104),(1170,13825450062),(1171,1687630),(1172,12322888959833724805134),(1174,1966192),(1175,12885925952),(1176,31132238179530654429159446),(1178,1884262),(1179,1085496717980573866),(1180,1294366),(1182,7600923336362504347663),(1185,1035941172315086919),(1189,8523413693231168536710),(1193,8375664084311025746090),(1195,10469777501),(1196,8264857502583775559738),(1197,1116976276981891161),(1200,1441218405574606903),(1201,1085496717980590253),(1205,117111814447242),(1206,1117024664621293736),(1210,7600878300365559554063),(1214,1117019159747502185),(1217,711654513434615946),(1219,1058470170803527819),(1223,8670843516337842946223),(1228,13208413754460270772262),(1235,1441214007528095791),(1236,3210026233041032364057),(1239,2914801762269296582678),(1240,1288072927291629590),(1241,2398328957001978265617),(1244,1753174),(1249,1085496716705767594),(1254,1855606202248732752),(1256,2031736),(1258,1179664),(1260,129205167022126),(1262,842268248410013742),(1263,932341341542989959),(1266,1085496717980688557),(1267,13023946287331674546193),(1269,59),(1274,436899197472727065),(1278,927820694115704847),(1280,7083986621301373788185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x404073811f008d 0x1e0421787230f72 0x105420185ab0b4a 0xd4c36e8331030a) (w 0x97c22c807f085a 0x154410812505fa 0xd641ba812f0d2a 0x1b2c1ba808505fa)) (q (w 0x1eac2d08184808f 0x49403f8353008e 0x1eac4e64047810a 0x494023804d1252) (w 0x2143658375085a 0x18dc05d8556808f 0x19da023c6cb008e 0x11e3c080470036))) (q (q (w 0x177a00dc01b0f01 0x1a3c348862700a6 0x1fe16b878080ab 0x62c03f87550f01) (w 0x192c27c86ac80ff 0x7dc11a408582ae 0x14cc34c804307b6 0x24620886590dde)) (q (w 0x78a066c01d0b55 0xb0c24640e787ae 0x2661ce809881d7 0x80c10281af03b1) (w 0x55e1cc83c28257 0x20820aec0210785 0x2fc27b406b80d6 0x62e1138820830b)))) (q (q (q (w 0x1b320d3c17303f9 0x186434486dd1166 0x6ae0dd88208353 0x20820d7c1b31041) (w 0x404410413f827e 0x6ee0d984768203 0x20820e1c2411041 0x49c20a41c58a02)) (q (w 0x75e27c801a824f 0x7660d182190239 0x77e0d987110a01 0x5417180850935) (w 0x19dc07c8680802b 0x21633b81b30dba 0x3e60a7814d03e9 0x6ce05d827f0399))) (q (q (w 0x1af20e6c21b0239 0x20c20f1c83b01ba 0x76c2d641e78f2e 0x8bc13041f185be) (w 0x6cc33b41fd84ea 0x1c1c37783370dce 0xdbc20d84328367 0x80610082228407)) (q (w 0x81610182850a5a 0x1bfa109c18d0af1 0x12b20f1c0dd03c6 0x88a10cc44b089a) (w 0x80c1ed81e507ae 0x86e05c811a83cb 0x88e0a681d50ca5 0x58a0d3c1a71041))))) (q (q (q (q (w 0x11c2f64163842e 0x85e2e18578808f 0xa2113c32b1041 0x39211ac0630fde) (w 0x9bc13886eb02fe 0x9ec10a82d08483 0x17602e821a842b 0x16ac3a9840b0235)) (q (w 0x114210dc5a10f56 0xdf422c830707c6 0xdac46788cc849f 0x54e0a981f084a7) (w 0x22a0f8c17b1201 0x16c1338265048a 0x8d201ac03502f6 0xa417f806302ba))) (q (q (w 0x45c01a811a8117 0x520aec7530ae6 0x1b5a008c00b0022 0x5636986db1332) (w 0x20ec17e82190071 0xe61e783cd06e6 0x208210cc15b0cc1 0x1dc410417f82fe)) (q (w 0x63e0c7882080ef 0x2082039c0731041 0x7ec41041ff83fe 0x7e60fc882083f7) (w 0x208203cc0791041 0x884410406180c2 0x8d63f088208443 0xa9a122c7e31041)))) (q (q (q (w 0x7b43ae425783da 0x98e0f688f884b3 0x2082090c1211041 0x258c410426b91b6) (w 0x9c63aa882084db 0x2082142c8651041 0x1db4410428991a6 0xa6e0f6883e851f)) (q (w 0x208214ec9531041 0x277c41042a19096 0xa9e0f682d2854b 0x2082154c5031041) (w 0x6fc41042b18bea 0x5c60b88820837f 0x2082055c0ab1041 0x60c41042c3931e))) (q (q (w 0xb2e3a788208307 0x2082148c1ed0521 0x87441041a5834a 0x8fe11f8820843b) (w 0xb92169c4251041 0x16f441042d783da 0xb7e322882085bb 0x2082170c5251041)) (q (w 0x12ec4104225844a 0xb96352882085c7 0x2082174c5591041 0xb64410406d80da) (w 0x5e00b882085b3 0x20820f6c1ed0645 0xcf441042ff864e 0x47608e8820860b)))))) (q (q (q (q (q (w 0x2082095c12b1041 0x1fc4104085810a 0x7660ec882080ff 0x2082075c0eb1041) (w 0x90441041df83be 0x94e12988208483 0x420e6c1cd1041 0xf94045401185ce)) (q (w 0xc3e390802885cf 0x1a218ac2e70c25 0x23643cc4069871a 0x22a409181fb0637) (w 0x4c17f83031296 0xa8430380cf0a1a 0x4e221826d05c6 0x4c0fdc00d0a3d))) (q (q (w 0x1382009c4430562 0x15cc3968261032e 0x1c2a0cbc5ab0b46 0xea130c17308da) (w 0x78c4dc403b893a 0xbdc037829083c7 0xc1a037c097060e 0x13434b426d87e2)) (q (w 0xc243098637068a 0x97c136806f012e 0xc04014425f8d5a 0x1a617d806884db) (w 0x25e04b82f1049d 0x1322060c0c101e1 0x3c61a3815b02b2 0x1d603a80d501c1)))) (q (q (q (w 0xa1413986eb0255 0x2c12880d300e6 0x802005c005000e 0xb0432640d58406) (w 0x11e02386f681c3 0x1e02095c2370f01 0x27643c041c18382 0x80e39487808403)) (q (w 0x1e02082c1050f01 0x40c3c040fd81fa 0x3fe07f87808207 0x1e0211bc2ab0f01) (w 0xab43c0424f855e 0xa8615987808523 0x1e020dcc9eb0371 0x6ac3c042ab8a76))) (q (q (w 0xab616287808357 0x1e02157c55d0f01 0x1cbc3c042b18b52 0x96612c87808567) (w 0x1e02160c4cd0f01 0x241c3c042c591c2 0xbde3b1878085c7 0x1e0217fc9eb12b1)) (q (w 0x9ac3c043019012 0x9c6138878084d7 0x1e02184c9dd0f01 0x1c5c3c043238b4e) (w 0x6560ca8780864f 0x1e02195c9eb0b9d 0x1c3c3c0432d8ede 0xa7614e87808663))))) (q (q (q (q (w 0x1e02001c9eb0005 0x10ac3c042a7854e 0x4fe09f8780866f 0x1e0219dc9870f01) (w 0x57c3c0433d8f3e 0xcfe20b878082bf 0x1e02044c0890f01 0x17ec3c043478e36)) (q (w 0xb0e16187808693 0x1e021a5c7a70f01 0x29c3c0434d89ea 0x23e4f5808e814f) (w 0x1e02040c0810f01 0xb2c3c04045808a 0x32e06587808597 0x149a04ac0950f01))) (q (q (w 0x27943c0435193d6 0xbbe177878086af 0x1e021acc4610f01 0xeac3c041c5838a) (w 0x7760ee878086c3 0x1e0211fc23f0f01 0xafc3c042d385a6 0xb7616e8780857f)) (q (w 0x1e0216fc2df0f01 0x8943c042e185c2 0x8f611e8780844b 0x1e02172c2e50f01) (w 0x23043c0436387ee 0xba6174878086cb 0x1e021b5c9eb093d 0x5c3c0409f813e)))) (q (q (q (w 0x70e0e18780802f 0x1e021b7c7ed0f01 0x1643c0416b82d6 0x12e025878080b3) (w 0x1e0203dc07b0f01 0x3dc3c040e381c6 0x406080878081ef 0x1e0209bc9eb026d)) (q (w 0x5bc3c041af835e 0xdd6371878082df 0x1e0206cc0d90f01 0x3ac3c041bb8376) (w 0x77e0ef878081d7 0x182a01ac9eb0069 0x27ac0ae437d93d6 0xc24122817082bb))) (q (q (w 0x99c02681a68613 0x15cc3a980bb1062 0xa5c0bf8194834f 0xa5e10088f282ff) (w 0xb3c33288430c4d 0x1afa1c0c7230ea6 0x1542023c6e7008e 0x1dc18440e181c2)) (q (w 0xb041b282a102b2 0xc2616f829702b3 0x16cc0df86990379 0x5cc0c0845d0466) (w 0xb8423781ff087e 0x57c479892d126a 0xd24180812112ae 0xd9416089d10612))))))) (q (q (q (q (q (q (w 0x248c28f82970542 0x150c4ab80408243 0x1ac08c833713aa 0x24b449c804d00ee) (w 0x3cc47982e1044a 0x9aa020c1210a3e 0x16840f141818fae 0x150c04984f712ae)) (q (w 0x87c08c815101d6 0x764112882b009a 0x60410080f3057e 0x10409089390a3e) (w 0x89c07b404191e6 0x10602089228127 0x3ae4c182e5066d 0xf12090c02b04e1))) (q (q (w 0x8cc04d809909ce 0x2661008159044e 0xcdc4ea89571081 0x1d1a0dec07700d6) (w 0xf341a182cf0576 0x6f421a82ed079e 0x9ec13b85770b42 0x1a2442181df0a86)) (q (w 0x80433686dd089e 0x4220dfc9b901e6 0x10d4202801f0796 0x9d40de80f704e2) (w 0x2ec2a181df0b42 0x19dc0428695116a 0x26e40df84f913ea 0x3ac49689390132)))) (q (q (q (w 0xb7c10082e102b2 0x21647980410a2e 0x10cc026835b0b41 0x3cc20384010202) (w 0xffc18e409986e6 0x134262858d11da 0xf1a084c101068e 0x1d22012c0250242)) (q (w 0x4861e583f10342 0x3ac27b80250465 0xfc07b41bd85c2 0x1609081bd000a) (w 0x1afc1b980990212 0x26649682e10dba 0x15fc4ea80610465 0xb0415a84c503d2))) (q (q (w 0x804080833f068e 0x12030c92d05c2 0x13e439f806101e6 0x145c48f88af0132) (w 0xcca002c041010a 0x197201cc6b10072 0x13e435f883b07fe 0x168449689350072)) (q (w 0x15242a187b90efa 0x22bc00289b9035e 0x402002c48b010a 0x45c08d80f3009a) (w 0x24e400288f28073 0xb9c19240059246 0x26e42a180390152 0x9fc0e281df0aee))))) (q (q (q (q (w 0x270c336851b0d12 0x2bc18a40418402 0x15dc2a180390152 0x18634a827f038a) (w 0x1a5403081b31371 0x3cc27c86770a36 0xb7c25f81590082 0x8044e880051386)) (q (w 0x10600285131272 0x2440fb80e70861 0xe402183db06f2 0x15dc2be85430d32) (w 0x1c1c34a827f038a 0x196436e86ef0d7e 0x142421840438cee 0xcc32580250796))) (q (q (w 0x2a405b81db09ee 0x1a6401c805d03ca 0x15dc2be89b90a86 0x1a2413f81c503be) (w 0x1ac436d86490d9e 0x24e402184f90cda 0x248c00280410a36 0x1647980050a26)) (q (w 0x9543b5896b0609 0x260c04d826f065a 0x101428f82a90c0e 0xcf4193807b06a6) (w 0x68c10080450556 0xba2020c8f3000a 0xbb2021c1ab02d6 0x18608c82cf009a)))) (q (q (q (w 0x1d4c27c862d0d12 0x105441d85ab0e46 0x1ec00d80f3056a 0x68c1008347064e) (w 0x144c49682ab008a 0x106002804111e6 0x1402081d70d99 0xb740398100800b)) (q (w 0x9fc053404180da 0x214112891e810b 0x5c30b85ab0e46 0xa241b689d1115e) (w 0xd4c0368079047e 0x4fa042c923000a 0x247c2d5827f0e46 0x248c10089d101ba))) (q (q (w 0x56c0398415044a 0x3f408180850302 0x26e4457806d0082 0x2164798005002e) (w 0x9a406980730245 0x40c00580e08123 0xdba048c091020a 0x4041a380730ca2)) (q (w 0x26400582fe8133 0x214002809111e6 0x1402088f28017 0x15cc0fe8236810b) (w 0x2942d582350062 0x10cc116814b0cae 0x20c1ca824d0f7e 0xa241a2817306da)))))) (q (q (q (q (q (w 0x8fc138834d0596 0x145c47984150402 0xb6408f88af0a26 0x3f4005835300f2) (w 0x140428103020a 0x11c15e81e88063 0x26a445a404793aa 0x9c40b98047025a)) (q (w 0x247c1c38073040e 0x80428b823302a2 0x144c479892d115e 0x3f408281030062) (w 0x5c4dc800b010a 0x23ca018c923000a 0xc400280478132 0x21632a82848107))) (q (q (w 0xc9c0da81e102a1 0x40c0428043051a 0x5fc00b8083020a 0x16002800b0062) (w 0x1672005c77d00a9 0x15cc39d813700ba 0x21c44dc40318176 0x16d43a981a70072)) (q (w 0x5cc49a846f08ba 0xbc4189893903fe 0xb7416f828f0952 0x4740ff8023115e) (w 0x10fc080822f13a2 0xa84170892d098a 0x4ec06d4023852e 0x1672021c57f11da)))) (q (q (q (w 0x204c0e585490016 0x10c4dc8939035e 0x3940d288af0442 0x8c0f081f911ce) (w 0x13417084c50a3a 0xb044e880050202 0xad4150822f06ca 0x14644798297049e)) (q (w 0x1c4050400b800a 0xa7c0b8810f066a 0x89411a834f003e 0x3dc122825304e2) (w 0xe408c804d0126 0x3ac10080f3000a 0x7e16f800b05c2 0x8e15f821f02c1))) (q (q (w 0x1640118657058d 0x7fc152806b03c2 0x11bc22e817304e2 0x151c2d88935125a) (w 0x8044e8800b003e 0x1faa00fc2e1087e 0x8cc0d280770056 0x1400f82c5046e)) (q (w 0x146449c82df0402 0x39200fc8f3000a 0x14e2011c1cd0442 0x16d4167869309fe) (w 0x13da015c9b90702 0x804055815101d6 0x13dc08340438302 0x3dc19b803f01d6))))) (q (q (q (q (w 0x1edc48f403f8302 0x68401c85430aee 0x9445783eb1272 0x10c103803f05ca) (w 0x7c00580050a3a 0x87c03e8150804b 0x76415f882b028e 0xe61008005044a)) (q (w 0x6c407f8167058d 0x80408e82c302a2 0x2754029859c807f 0x8bc09580230462) (w 0x24d401582b5046e 0x15242a1877d0aee 0x24b44dc8201035e 0xfc4578939040e))) (q (q (w 0x60421f80250072 0x146400f800b01e6 0x93a005c8f3000a 0x2a00fc2b5036e) (w 0xa22005c0050a2a 0x1e41a9823f087a 0x2c00282df11e6 0x2d43c5891e8047)) (q (w 0x4d40988173116a 0x544039820704e2 0x104135810302b6 0x14100806d115e) (w 0x8c00580171372 0x5e249800b91e6 0x8e100833d0015 0x10c3ce81e102bd)))) (q (q (q (w 0x804193807f066e 0x8c00b818105a6 0x1d4c03040258016 0x1b6c22d85b50e46) (w 0x24d427c82fd0d12 0x1140d189b91272 0xae00d8327056a 0x1a2436d828701d1)) (q (w 0xa7412080a909f2 0x10c01281e1116a 0x145415a801b0056 0x24b40c0843f064e) (w 0x80400580050346 0x146401180f3002e 0x55200bc8f3000a 0xd04315402384a2))) (q (q (w 0x5c023800a804b 0x8e406982728057 0x41408180230556 0x145400b800b0056) (w 0x70c4794005800a 0x62c0a4400b800a 0xab40ff818f0406 0xd9415080e5043a)) (q (w 0x146414b8183049e 0x5e002800b0a36 0x143422184b702a1 0x5c14b88f3000a) (w 0x146c00988f2802f 0x5c002800b0a26 0x2e1c58066800b 0x4e33b87e50ded)))))))) (q (q (q (q (q (q (q (w 0x5e0e8817d0655 0x8e0e9817d06d5 0xdb41c4838d0765 0xae026800506d2) (w 0x8540ea8017134d 0x8c2984017841e 0x8e10781d5002e 0xe60a782230c79)) (q (w 0xb5a01fc37f1131 0x10647f8887035a 0x197a021c13d0cb5 0x354104820b040a) (w 0x14e2bb85a1008f 0x1a7202ac1b903e9 0x15202cc9b10f1e 0x82445e81770a9e))) (q (q (w 0x7629a80f9003a 0x1bb202ac3750465 0x176225844d0ace 0x176a030c3390675) (w 0x10a43454067827a 0xa640ca406b8346 0x6241b080da80db 0x25d408d40718886)) (q (w 0xeec2cc87530062 0x1ed4131817305f6 0x12fc00284431272 0x9c03840319372) (w 0x1a14088868e80e3 0x17fa039c6270cca 0x17e203bc4df0d6e 0x3cc065407380e6)))) (q (q (q (w 0x144d881190152 0x114002805f008a 0x17e427480ec80f3 0xa03ec68b0d0a) (w 0x27d40588087106a 0x190c2fe83930d7e 0x17c21c85430a7a 0x15dc2bc805700b6)) (q (w 0x26e4107875b0f66 0x150c0294003869e 0x1c0433988310f66 0x1aec30686ed0ca6) (w 0x26e400184630dc2 0xec38f4003869e 0x6dc0e8824b0f72 0xf743bb8549029a))) (q (q (w 0x116402f89b1135e 0x19a201dc005041e 0xd5203fc5fd04fa 0x1f4001807f0076) (w 0xd3c4dc8939000a 0xee26d851300e2 0xe4dc800300f9 0x1a4c0dd818d0a8d)) (q (w 0x1f649c86650d0a 0xbcc004847f0621 0x110c1ab85850606 0x190c00c85fc8013) (w 0x1c8c3a9853f0d6a 0x15342cc805700be 0x1f400483970772 0x135436180310006))))) (q (q (q (q (w 0x26e449c80050076 0x1d6a001c071069e 0x3400140198426 0x17c248838e8007) (w 0x17f403b86688077 0x1d6c2bb85430076 0x1400180731272 0x12444d7403b925a)) (q (w 0x9f44564077800a 0x83c03b88b5064a 0x1de03f892d000a 0x1dc2f8827d0c49) (w 0xee001803b123e 0x16840e7852d01a9 0x5ec2a1868701f6 0x1cac1408279015e))) (q (q (w 0x1a5449e868f00e6 0x1a2c33286850bf2 0x1de313863d0d1a 0x182437480470ded) (w 0x1ecc086891302f6 0x150c2d0857700be 0x11c33b407d9362 0x1f4338866f0bee)) (q (w 0x15842bb85a101f2 0x1ecc4d885490a86 0x11e002836700be 0x16b42db87d1062d) (w 0x15dc16682b70a16 0x1dc410585b50b9a 0x2bc13285dd02ba 0x19a435b86b90d7e)))) (q (q (q (w 0x1ad432186b30bfa 0x1424584bf008e 0x22d2023c9390956 0x11c03ec8af04fa) (w 0x1400180770076 0xd4400081b88077 0x14bc29582670ab6 0x1a1c2a380fb039e)) (q (w 0x68413c84df02f6 0x24f434780730502 0x1a3433286850bf2 0x1425f86270c7a) (w 0x5ec03383b08003 0x15dc16688af021a 0xd9c4d889b30a86 0x10c1664047800a))) (q (q (w 0x26cc3b885e10aee 0x19a435b81a104ca 0xec0008005008e 0x1f449c848b0006) (w 0x624580030002 0x21bc33c893705f1 0x364071818704b6 0xcc42b4809d032a)) (q (w 0xaac22185d10646 0x4497801a8007 0x17bc30e80528077 0xad41a5804b0c36) (w 0x15dc40a82cd05a2 0x15242b080f90a86 0x14022805f00f2 0x7d40db807a8087)))))) (q (q (q (q (q (w 0x59c0b28173058e 0x1412c819501b2 0x11c13a8042808f 0x17c03c85490ac2) (w 0xc00280450036 0x10e000803b1272 0x1d6c3e181930c41 0x15842bb804704ea)) (q (w 0x17c03c85490a86 0xec49c8045000a 0x402185190006 0x9c02a400191e6) (w 0xee2898443019e 0x171c132826109c5 0x1be42cc87930ae6 0xf4c22186c905f6))) (q (q (w 0x22d43c588ae8087 0x83c054804b8922 0xa8402683f880a7 0x15600281230522) (w 0x22d44918507115d 0x44a033c0fd082a 0x70412b814b007a 0x28c11982e300ca)) (q (w 0x154262812b0fb2 0x83c16481230e26 0xb4002891f125a 0x19c000803b09ee) (w 0x24b448f800500a6 0xb649380010076 0x5b417884830621 0x110c17b81c10632)))) (q (q (q (w 0xee221816f0636 0x247c002820f0095 0x22bc2c784a6807b 0x48c02686fb06e6) (w 0x14107803d0152 0xf6496891f0002 0x12635983930091 0x12401e80671259)) (q (w 0x401689b90076 0x23cc28f8005123e 0x1f7a01ec513005b 0x224040822f056a) (w 0x62401380a90c0e 0x49c2184049819e 0x15c4106869913aa 0x5a2025c2650f16))) (q (q (w 0x21a442d824908e6 0xa42029c7870a6e 0xdf202ac713098a 0x15cc386801302f2) (w 0x10c415c85ab0b42 0x15407e8957070e 0x22bc25f8005087e 0x15615a86590dde)) (q (w 0x65c21881270ba9 0x2a4056805300aa 0x1bbc36e843b0096 0x24d445784bf0e0e) (w 0x14e45a80050922 0x1424434850b0b91 0x14c27c86db12b6 0x248c4578049116a))))) (q (q (q (q (w 0x247c01e84d511e6 0x8ec18840498002 0x1e4409580e508fe 0x14e221835706c6) (w 0xeec4a182fd1249 0x2d413285710b2e 0x142488935116a 0x14c36189b909aa)) (q (w 0x22bc016803d0092 0xf628a802d91e6 0x124445a820f1351 0x13e44be4049925a) (w 0xdc0a9801508ba 0x7bc1c780ad0166 0x1c3424889350f16 0x83c3ad85770e6a))) (q (q (w 0x14006848b125a 0x247c45a8519097e 0x22bc01e84d5005a 0x1de4490401591e6) (w 0x9bc07e8275082a 0x1406b892d0196 0xb600d80450556 0x1a640e3883b1241)) (q (w 0x9d420a86210afa 0x14065826f01fa 0xb400d80450556 0xde000891f002a) (w 0xdc320808911e5 0x247c000802d047a 0x2482016c0150556 0xa4c1e58037906a)))) (q (q (q (w 0xa9c07e8359070e 0x35c1a082b30196 0x6c1558115000a 0x9d401b8386807b) (w 0x1904065826f01fa 0x144c01e86c3047a 0x6c15580890006 0xb448f800111e6)) (q (w 0x13e44fe402d802a 0x4cc0b98275071e 0xde49682b304de 0xf6155800501ae) (w 0xf411e8641006d 0x6c00282ab0112 0x5448f800111e6 0x14640164001805a))) (q (q (w 0x280434540018002 0x564dc86270bf2 0x17dc33689f50cdd 0x2bc39c811a805b) (w 0x199434586890d2a 0x16ea01bc6270bf2 0x17cc300803d819a 0x97c34b86030c0a)) (q (w 0x25c026831f000a 0x19da02ac3070796 0x19c4336866f007a 0x11400280550c72) (w 0x25c026831f06a6 0x18ba01ec3070796 0x17c4312839108d6 0xf2c01b820f007a))))))) (q (q (q (q (q (q (w 0x25c183892d009a 0xd4c0228005063e 0x15a418740378002 0x1f7434b822f009a) (w 0x26cc49689d5041e 0xb445a800504fa 0x110c006887f002a 0xdc1a789b91272)) (q (w 0x23cc0008353008a 0x12442ee40158a26 0x22bc00288b5041e 0x41a98045005b) (w 0x24e400a891f125a 0x18944988630802b 0x24b4107802d0be2 0x5201bc005069e))) (q (q (w 0x7b447940158a26 0xf61a98045000a 0x80c131856904d9 0x1561a98045000a) (w 0x184409581ad01c9 0x1c18687910e66 0xd5c43e800780aa 0x4221806103f6)) (q (w 0x400a803d11e6 0x10fc0f8802a807b 0x181c29983610236 0x42c2d585b50ae2) (w 0x27540ae826505aa 0x11400289350922 0x144d984bf06a6 0xb449688af0057)))) (q (q (q (w 0x5401e891f09aa 0xd9c0008353008a 0x23cc0008353008a 0x16541ea808e805b) (w 0x5d433a82090e5a 0x204c0f387b30a8e 0x2340a940559062 0xda417d83bd0faa)) (q (w 0x16c02b85990b6a 0x5742df838d009a 0x24d424889d500aa 0x12fc1a98045116a) (w 0xdc45780051366 0xd3c4dc803d0916 0x11400a84d5005a 0x23cc48f800106a6))) (q (q (w 0x139438540159272 0x1e2c11781730992 0x110c002820f0fba 0x144c49688b5016a) (w 0x1bc48f88f31372 0x11400a88af000a 0x25b2016c00106a6 0x1ccc30884b9035a)) (q (w 0xd8c3038917061a 0x23cc01bc44300c2 0xb60008015005a 0xc8404481030465) (w 0x1e2c03a804d045e 0x9f44dc838f01a2 0x22d40248491041e 0x22bc0168005125a))))) (q (q (q (q (w 0x400a8353008a 0x23cc289803d923e 0x27c41686068093 0x414081860680ab) (w 0xf7c02580a900aa 0x124428c892313a2 0x540028075116a 0x114016804909aa)) (q (w 0xf4000891f06a6 0x275403486de8097 0x1e2c2b8820d0b2e 0x12444e880b50392) (w 0x12c4dc8935116a 0xb40248015000a 0x247c0008353008a 0xd4c02288af007a))) (q (q (w 0x1b92000c8f30002 0x5635e86ff0b3e 0x17f4301859f0c19 0x10c21c87b0805b) (w 0x14364828305f6 0x19ba01ec4431272 0xf433486730b3e 0xd3c3618015005a)) (q (w 0x146c038851d1372 0x68c00285171272 0x145c00040158002 0x249c0cf89d0805b) (w 0x22d400280af0922 0x40d18015005a 0x18d4234862e807b 0xf42f886290c62)))) (q (q (q (w 0x428d892d002a 0x40d188af005a 0x5647980010a3a 0x1ccc064832906d1) (w 0x1e44101830d1212 0x7b4221816f06c6 0x145c28d81a3000a 0x54000803d91e6)) (q (w 0x138c0ae85cc802b 0x11bc14183df015e 0x248c49a89d1116a 0x24b400a802d000a) (w 0x147425f80010a36 0x68c45789390002 0x2d402140158002 0x274445a89230506))) (q (q (w 0xd8c10c80271372 0x428d844302de 0xa0c1ef889a8087 0x22d420a892308de) (w 0x146c496893513a2 0xb402180010252 0x5409a88f3002a 0x3cc00f40158002)) (q (w 0x68c00a88ae803f 0x142416d40018002 0xd4421401587a2 0x142a18771005b) (w 0x67201ac0bb097e 0x22021c41f0ef6 0x24e4018854d072e 0x86c2c840099372)))))) (q (q (q (q (q (w 0x1afc02f83730322 0x83c37786590dba 0x20ec28887a88063 0x17c1b9821b0922) (w 0x140188927041e 0x24b448f800107e2 0x8ca018c9391246 0x126221802706c2)) (q (w 0xbbc0b986150405 0x12e002820f0ee6 0xbc39984ef0181 0x3c401083a9061a) (w 0xa426983a50f5a 0x13402889d50e42 0x4002892d0096 0x5bc024803b10fe))) (q (q (w 0x26e449c80bb0886 0x247c457816f0092 0x1314158849a8043 0xf1c1e283350616) (w 0xbbc3b980a905ce 0xbe002820f0002 0x10fc17d815d0a45 0xb9c3a081570152)) (q (w 0x1444ea87210116 0x124449a802f009a 0x41f884bf000a 0x2244119402f925a) (w 0xc401788ae8077 0xb2017c91f0042 0x157c2b1852f0a66 0xb605d84bf000a)))) (q (q (q (w 0x15dc0168039002d 0x1dcc02e8277006a 0x57410785c10cf6 0x12fc2488935125a) (w 0x26e445780bb000a 0x84245891f005e 0x37c49340219272 0x2a4131833b05f6)) (q (w 0x6240f680270092 0x62016c443000a 0x2ec00289d104fe 0x24e448f802d1372) (w 0x6649688af0042 0x85a016c40101b9 0x1d6c248893508de 0x247c00289d104fe))) (q (q (w 0x8400c892d115e 0x59403d82c68033 0x25414d80e302ce 0xa6403680bd018e) (w 0xaac00080050de2 0x6600c851f0006 0xd7c49340218a26 0x5cc133856f0efa)) (q (w 0x3c117847f0e16 0xcec1818457065e 0x98c30382fb0782 0x62401383610152) (w 0x3e2218357000a 0x249c1e8805f0011 0x64002892313a2 0x26e405d89b90042))))) (q (q (q (q (w 0x22bc0108019001e 0x21f403080068013 0x110c1ab80090082 0x12f2003c019000a) (w 0x1da2004c4a50452 0x2174004882b01ca 0x117c2d781e48013 0x181c019815303b6)) (q (w 0xa41e382a305f6 0x41f2848b00c6 0xadc0f2400f897e 0x170c2bc85a312c2) (w 0x3c25184bd08da 0x9e32486cf0dba 0x744b082470025 0x117c2da87230ae6))) (q (q (w 0xbec303803302a6 0x18c01483c70546 0xf9413f848b000a 0x4e37784bf0002) (w 0x25840fa801f0231 0x170c2bc855f0a8e 0x4c25184bd08da 0x66c115802709f2)) (q (w 0x2e405b805f126a 0x43405483e50332 0x9fc1ae89d50002 0x148200ec0050922) (w 0x1425184bd055e 0x1924367800e803f 0x4ac00f801309f2 0x66400e885d0012)))) (q (q (q (w 0x2a405b80b907ca 0xd7402f810d13aa 0x248c2488935124e 0x274413f8001030a) (w 0x1644934009800a 0x2ec49189d1126a 0x247c45780091372 0x840038019000a)) (q (w 0x13417d82428013 0x21f4390803f066a 0x2a44ea82e70946 0x1413f802b06ba) (w 0x22bc49a89d10002 0x247c007c0050922 0x2401080070032 0x16ac01686dc8013))) (q (q (w 0x9fc0ae85bf002a 0x22bc25f80050176 0x248c24889d1126a 0x244dc891f000a) (w 0x1e49c8021000e 0xcf403d840500d5 0x7740e084a503d6 0xa5414583311056)) (q (w 0x15842bb804704ea 0x1e402f85490a86 0x144c0228001000a 0x24e400380190006) (w 0xe3a003c5150007 0x2744493827f00be 0x1428c892d0922 0x247c0038003001a))))))))) (q (q (q (q (q (w 0x9fc33a4009915e 0x175a009c7b30ee6 0x178c1d8870501ea 0x14410680128033) (w 0x2fc1e240138032 0xea00cc001073a 0xfac00c838b0016 0x9fc1c7400b8002)) (q (w 0x275402889d10922 0x34002892d0016 0x247c004800d001e 0x4a004c003000e) (w 0x26e405d813b0286 0x1c00080050012 0x22bc48f8003001a 0x1ddc1c240079272))) (q (q (w 0xacc03682b50152 0x7cc0db8173064e 0x15243dc8561083a 0x246c1a9800100f2) (w 0x26002825d008a 0x11bc1b880250941 0x17641bb85150c6a 0x2431386310c66)) (q (w 0x50c006891b04ba 0xc28c82ab0002 0x23cc0028007008a 0x1c2c0b980168007) (w 0x196423687230a6a 0x111c2d582770dde 0x105442081630086 0x14107848b070e)))) (q (q (q (w 0x4b44ea812506f6 0x22bc491891f125a 0x23cc00180010a26 0x14c0628188800f) (w 0xc00080370a3e 0x2003c00711e6 0x2004c003025a 0x14d4011400b824a)) (q (w 0x160c0b1804f04ee 0x16ac22584710cb2 0x10c49a849113aa 0x10541c38433088e) (w 0x2c49189d506f6 0x1c004825d0916 0xc457891f000a 0x1f6a006c8f3125a))) (q (q (w 0x2744493849107c2 0x22bc48f89d5041a 0x340048513000a 0x40c0ad4007800e) (w 0xb9c02a887d020a 0x144c00080c500ea 0x3744f38676801f 0x2c0d4841509f2)) (q (w 0x2744491820d07a2 0x144c004800513aa 0x3400789b9123e 0x4c44798003000e) (w 0x1b02003c0030002 0x13e436686db002a 0x3bc431801b123e 0x9d411c83590262))))) (q (q (q (w 0x9bc37881050206 0x1c15580c30196 0x2001c0010006 0x2752003c0030282) (w 0x1054491892707f6 0x445780bb0272 0x1244dc8939000e 0x2600181a302de)) (q (w 0xbd2005c5170005 0x275449a84910422 0x274400181a3000a 0x2c36c891d125a) (w 0x260028009000e 0x23cc004851b0005 0x260018001025e 0x26004803d0005))) (q (q (w 0x275424880510b05 0x68c00289391246 0x1054003892d0006 0x400181390012) (w 0x409780030a36 0x400181450006 0x417580110003 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h80 h95 h109 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1179 u95 95) u119 119),(R u61 Z2286 61),(R Z3930 u109 109)⟩,⟨(R Z378 u16 16),Z1402,Z2681,(R Z4064 u126 126)⟩,⟨Z652,Z1778,(R u63 (R u61 Z3138 61) 63),(R Z4164 u126 126)⟩,⟨Z949,Z2041,Z3620,Z949⟩⟩,⟨⟨(R u65 Z125 65),Z1214,Z2368,Z3957⟩,⟨Z501,Z1442,Z2768,Z4090⟩,⟨(R u80 Z755 80),(R u98 Z1826 98),Z3317,(R u80 Z755 80)⟩,⟨(R u18 Z981 18),Z2117,Z3758,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2513,Z3992⟩,⟨Z543,Z1528,(R u61 Z2919 61),(R Z4114 u109 109)⟩,⟨(R u80 Z820 80),(R u34 Z1910 34),Z3445,(R u80 Z820 80)⟩,⟨Z1058,Z2211,Z3832,Z1058⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u59 59),Z2630,Z4030⟩,⟨Z562,(R u98 (R u65 Z1689 65) 98),(R (R Z3094 u59 59) u64 64),Z4137⟩,⟨(R u82 Z902 82),Z1988,Z3540,(R u82 Z902 82)⟩,⟨(R u82 Z1113 82),Z2250,Z3906,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1184,(R Z2298 u47 47),Z3934⟩,⟨(R u1 Z417 1),Z1421,Z2699,(R Z4069 u109 109)⟩,⟨(R u80 Z698 80),Z1789,(R u61 Z3183 61),(R u80 Z698 80)⟩,⟨Z953,Z2045,Z3661,Z953⟩⟩,⟨⟨(R u65 Z129 65),Z1224,(R (R Z2379 u109 109) u126 126),Z3969⟩,⟨Z512,Z1490,(R Z2805 u126 126),Z4100⟩,⟨(R u80 Z806 80),(R u98 Z1837 98),Z3325,(R u80 Z806 80)⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3763,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),(R Z3997 u109 109)⟩,⟨Z547,Z1606,(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨(R u80 Z827 80),(R u98 Z1937 98),Z3464,(R u80 Z827 80)⟩,⟨Z1069,(R (R Z2222 u111 111) u123 123),Z3860,Z1069⟩⟩,⟨⟨Z335,Z1369,(R (R Z2645 u119 119) u123 123),Z4038⟩,⟨(R Z588 u16 16),(R u34 (R Z1729 u2 2) 34),(R u128 Z3110 128),Z4141⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),Z3560,(R u82 Z909 82)⟩,⟨(R u82 Z1121 82),Z2255,Z3914,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,Z2332,Z3938⟩,⟨(R u65 Z437 65),Z1426,Z2745,Z4075⟩,⟨(R u80 Z713 80),Z1794,(R u61 Z3187 61),(R u80 Z713 80)⟩,⟨Z963,Z2056,Z3688,Z963⟩⟩,⟨⟨Z176,Z1260,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3975⟩,⟨Z519,(R Z1498 u125 125),(R (R Z2883 u55 55) u64 64),(R Z4104 u109 109)⟩,⟨(R u80 Z810 80),Z1866,Z3335,(R u80 Z810 80)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3787,(R u82 Z1009 82)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),Z4008⟩,⟨Z554,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2990,(R Z4126 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3491,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),Z2229,Z3875,(R u18 Z1081 18)⟩⟩,⟨⟨Z342,(R (R Z1392 u95 95) u123 123),Z2654,Z4042⟩,⟨Z615,(R u98 Z1735 98),(R u128 Z3116 128),(R Z4152 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3578,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2259,Z3919,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1210,Z2342,(R Z3951 u109 109)⟩,⟨(R u65 Z449 65),Z1430,(R Z2751 u125 125),Z4082⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1803 34),(R u128 (R u127 Z3298 127) 128),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z969,Z2093,Z3724,Z969⟩⟩,⟨⟨(R u1 Z207 1),Z1271,(R u128 (R u80 Z2477 80) 128),Z3983⟩,⟨Z529,Z1514,(R u128 Z2902 128),Z4108⟩,⟨(R u80 Z815 80),Z1894,Z3359,(R u80 Z815 80)⟩,⟨Z1048,(R (R Z2193 u47 47) u59 59),Z3826,Z1048⟩⟩,⟨⟨Z315,(R u82 Z1331 82),Z2594,(R Z4015 u126 126)⟩,⟨Z558,(R u128 (R u80 Z1651 80) 128),(R Z3017 u126 126),(R Z4130 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),Z3517,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2236,Z3897,(R u82 Z1103 82)⟩⟩,⟨⟨Z346,Z1397,Z2673,(R Z4055 u109 109)⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),(R u63 (R u61 Z3127 61) 63),Z4159⟩,⟨Z926,Z2025,Z3616,Z926⟩,⟨Z1161,Z2269,Z3925,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R u61 Z2293 61),Z3931⟩,⟨(R u80 Z399 80),Z1404,Z2682,Z4066⟩,⟨Z656,Z1779,(R u63 (R u61 Z3139 61) 63),Z4165⟩,⟨Z950,Z2042,Z3632,Z950⟩⟩,⟨⟨(R u65 Z126 65),Z1215,Z2370,(R Z3960 u126 126)⟩,⟨(R Z509 u66 66),Z1446,Z2782,Z4092⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1827 98),Z3318,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z982 18),(R u98 Z2145 98),Z3760,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1282,Z2525,Z3993⟩,⟨Z544,Z1529,Z2946,Z4115⟩,⟨(R u80 Z821 80),(R u34 Z1922 34),Z3460,(R u80 Z821 80)⟩,⟨Z1063,(R (R Z2217 u111 111) u123 123),Z3848,Z1063⟩⟩,⟨⟨Z330,(R (R Z1364 u31 31) u59 59),Z2636,(R Z4033 u126 126)⟩,⟨Z563,(R u98 (R u65 Z1692 65) 98),(R (R Z3096 u59 59) u64 64),Z4138⟩,⟨(R u82 Z903 82),Z1997,Z3542,(R u82 Z903 82)⟩,⟨(R u82 Z1115 82),Z2252,(R Z3908 u109 109),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1187,Z2329,Z3935⟩,⟨(R u1 Z423 1),Z1423,Z2700,Z4070⟩,⟨(R u80 Z700 80),Z1790,(R u61 Z3184 61),(R u80 Z700 80)⟩,⟨Z960,Z2046,Z3680,Z960⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R (R Z2380 u109 109) u126 126),Z3970⟩,⟨Z513,(R (R Z1495 u95 95) u125 125),Z2859,(R Z4101 u126 126)⟩,⟨(R u80 Z807 80),(R u98 Z1838 98),Z3327,(R u80 Z807 80)⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3764,(R u82 Z999 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),(R Z3998 u109 109)⟩,⟨Z548,(R (R Z1628 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z4123 u126 126)⟩,⟨(R u80 Z829 80),(R u98 Z1938 98),Z3465,(R u80 Z829 80)⟩,⟨Z1070,Z2223,Z3861,Z1070⟩⟩,⟨⟨Z336,Z1381,(R (R Z2646 u119 119) u123 123),Z4039⟩,⟨(R Z590 u16 16),(R u98 Z1730 98),Z3113,Z4142⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3572,(R u82 Z910 82)⟩,⟨Z1126,Z2256,Z3916,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,Z2333,(R Z3939 u126 126)⟩,⟨(R u65 Z443 65),Z1427,(R (R Z2747 u119 119) u125 125),Z4077⟩,⟨Z722,Z1795,(R u128 (R u127 Z3295 127) 128),Z722⟩,⟨Z964,Z2057,Z3716,Z964⟩⟩,⟨⟨Z194,Z1262,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3977⟩,⟨Z520,(R (R Z1499 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z4105⟩,⟨(R u80 Z812 80),Z1877,Z3337,(R u80 Z812 80)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3791,(R u82 Z1011 82)⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z4009⟩,⟨Z555,(R u128 Z1645 128),Z2994,(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z3493,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1083 18),Z2230,Z3881,(R u18 Z1083 18)⟩⟩,⟨⟨Z343,(R (R Z1393 u95 95) u123 123),Z2655,Z4046⟩,⟨Z618,(R u98 Z1736 98),(R Z3121 u123 123),Z4154⟩,⟨Z917,Z2019,Z3579,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),Z2262,Z3920,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1211,Z2343,Z3952⟩,⟨(R u65 Z450 65),Z1432,(R (R Z2752 u119 119) u125 125),(R Z4083 u109 109)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1811 34),(R u128 (R u127 Z3299 127) 128),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z970,Z2100,Z3733,Z970⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u128 (R u80 Z2480 80) 128),Z3984⟩,⟨Z531,Z1515,(R u128 Z2903 128),Z4110⟩,⟨(R u80 Z816 80),(R Z1900 u109 109),Z3395,(R u80 Z816 80)⟩,⟨Z1051,(R (R Z2195 u47 47) u59 59),Z3829,Z1051⟩⟩,⟨⟨Z317,(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),(R Z4016 u126 126)⟩,⟨Z559,(R u128 (R u80 Z1652 80) 128),Z3071,(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),Z3521,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),Z2240,Z3900,(R u82 Z1107 82)⟩⟩,⟨⟨Z347,Z1399,Z2678,Z4056⟩,⟨Z643,Z1746,(R u63 (R u61 Z3128 61) 63),Z4160⟩,⟨Z935,Z2031,Z3617,Z935⟩,⟨Z1167,Z2275,Z3927,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u61 Z2295 61),Z3932⟩,⟨Z402,Z1406,Z2696,Z4067⟩,⟨Z658,Z1780,(R u63 (R u61 Z3140 61) 63),(R Z4166 u126 126)⟩,⟨Z951,Z2043,Z3639,Z951⟩⟩,⟨⟨(R u65 Z127 65),Z1217,(R (R Z2376 u109 109) u126 126),Z3964⟩,⟨(R Z510 u66 66),Z1447,Z2783,Z4094⟩,⟨(R u80 Z804 80),(R u98 Z1828 98),Z3321,(R u80 Z804 80)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3761,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1290 18),Z2537,Z3994⟩,⟨Z545,Z1534,Z2958,Z4118⟩,⟨(R u80 Z822 80),(R u98 Z1932 98),Z3462,(R u80 Z822 80)⟩,⟨Z1064,(R (R Z2219 u111 111) u123 123),Z3854,Z1064⟩⟩,⟨⟨Z331,(R (R Z1366 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z4035⟩,⟨Z564,(R u98 (R u65 Z1694 65) 98),(R u128 Z3108 128),Z4139⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),Z3543,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),Z2253,Z3909,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,Z2330,Z3936⟩,⟨(R u1 Z424 1),Z1424,Z2733,Z4071⟩,⟨(R u80 Z701 80),Z1791,(R u61 Z3185 61),(R u80 Z701 80)⟩,⟨Z961,Z2047,Z3684,Z961⟩⟩,⟨⟨(R Z165 u2 2),Z1234,Z2435,(R Z3971 u109 109)⟩,⟨Z515,(R (R Z1496 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R Z4102 u126 126)⟩,⟨(R u80 Z808 80),(R u98 Z1839 98),Z3328,(R u80 Z808 80)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3774,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z4000⟩,⟨Z550,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R Z4124 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3467,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1072,Z2224,Z3864,Z1072⟩⟩,⟨⟨Z340,(R (R Z1389 u95 95) u123 123),Z2647,(R Z4040 u109 109)⟩,⟨(R u80 Z604 80),(R u98 Z1731 98),(R u128 Z3114 128),Z4145⟩,⟨(R u82 Z912 82),Z2011,Z3575,(R u82 Z912 82)⟩,⟨Z1129,Z2257,(R Z3917 u126 126),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,Z2339,Z3949⟩,⟨(R u65 Z446 65),Z1428,(R (R Z2748 u119 119) u125 125),(R Z4078 u126 126)⟩,⟨Z724,Z1796,(R u128 (R u127 Z3296 127) 128),Z724⟩,⟨Z966,Z2063,Z3719,Z966⟩⟩,⟨⟨(R u1 Z205 1),Z1265,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3979⟩,⟨Z522,Z1500,Z2897,Z4106⟩,⟨(R u80 Z813 80),Z1881,Z3339,(R u80 Z813 80)⟩,⟨Z1021,Z2170,Z3792,Z1021⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z4010⟩,⟨Z556,(R u128 (R u80 Z1648 80) 128),Z2995,(R Z4128 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,Z3495,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1087 18),Z2233,Z3895,(R u18 Z1087 18)⟩⟩,⟨⟨Z344,Z1394,Z2656,Z4048⟩,⟨Z622,(R u98 Z1737 98),(R u63 (R u61 Z3125 61) 63),Z4156⟩,⟨Z922,Z2020,Z3613,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),Z2265,Z3921,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,Z2344,Z3953⟩,⟨(R u65 Z452 65),Z1437,Z2753,(R Z4084 u109 109)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R u128 (R u127 Z3300 127) 128),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2106,Z3735,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R u128 (R u80 Z2481 80) 128),Z3987⟩,⟨Z541,Z1516,(R Z2908 u119 119),Z4112⟩,⟨(R u80 Z818 80),(R Z1903 u109 109),Z3434,(R u80 Z818 80)⟩,⟨Z1053,(R (R Z2196 u47 47) u59 59),Z3830,Z1053⟩⟩,⟨⟨Z318,(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z4019⟩,⟨Z560,(R u34 (R u1 Z1666 1) 34),(R (R Z3092 u59 59) u64 64),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),Z3536,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1108 82),Z2241,Z3901,(R u82 Z1108 82)⟩⟩,⟨⟨Z348,Z1400,Z2679,Z4060⟩,⟨Z647,Z1763,(R u63 (R u61 Z3135 61) 63),(R Z4161 u126 126)⟩,⟨Z936,Z2039,Z3618,Z936⟩,⟨(R Z1176 u95 95),(R u61 Z2282 61),Z3928,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u61 Z2296 61),Z3933⟩,⟨(R u1 Z411 1),Z1413,Z2697,Z4068⟩,⟨(R Z666 u109 109),Z1781,(R u61 Z3182 61),(R Z4167 u126 126)⟩,⟨Z952,Z2044,Z3641,Z952⟩⟩,⟨⟨(R u65 Z128 65),Z1218,(R (R Z2378 u109 109) u126 126),Z3966⟩,⟨(R Z511 u66 66),Z1478,Z2789,Z4096⟩,⟨(R u80 Z805 80),(R u98 Z1836 98),Z3324,(R u80 Z805 80)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3762,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1293 18),Z2538,Z3996⟩,⟨Z546,(R Z1552 u126 126),(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨(R u80 Z823 80),(R u98 Z1936 98),Z3463,(R u80 Z823 80)⟩,⟨Z1065,(R (R Z2221 u111 111) u123 123),Z3858,Z1065⟩⟩,⟨⟨Z333,(R (R Z1367 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z4037⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),(R u128 Z3109 128),(R Z4140 u126 126)⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3559,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2254,Z3912,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,Z2331,Z3937⟩,⟨(R u1 Z426 1),Z1425,Z2736,Z4073⟩,⟨(R u80 Z709 80),Z1792,(R u61 Z3186 61),(R u80 Z709 80)⟩,⟨Z962,Z2053,Z3686,Z962⟩⟩,⟨⟨Z172,Z1235,(R (R Z2456 u47 47) u64 64),Z3972⟩,⟨Z518,(R (R Z1497 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z4103⟩,⟨(R u80 Z809 80),Z1852,Z3333,(R u80 Z809 80)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3784,(R u82 Z1007 82)⟩⟩,⟨⟨Z303,(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z4006⟩,⟨Z551,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2965,(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3488,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),Z2228,Z3866,(R u18 Z1077 18)⟩⟩,⟨⟨Z341,(R (R Z1390 u95 95) u123 123),Z2652,Z4041⟩,⟨(R u80 Z610 80),(R u98 Z1732 98),(R u128 Z3115 128),(R Z4151 u126 126)⟩,⟨(R u82 Z914 82),Z2013,Z3577,(R u82 Z914 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2258,Z3918,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1202,Z2341,Z3950⟩,⟨(R u65 Z447 65),Z1429,(R (R Z2750 u119 119) u125 125),Z4080⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1802 34),(R u128 (R u127 Z3297 127) 128),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z967,Z2064,Z3722,Z967⟩⟩,⟨⟨(R u1 Z206 1),Z1268,(R u80 Z2474 80),(R Z3980 u126 126)⟩,⟨Z524,Z1513,(R u128 Z2900 128),Z4107⟩,⟨(R u80 Z814 80),Z1882,Z3341,(R u80 Z814 80)⟩,⟨Z1023,(R (R Z2191 u47 47) u59 59),Z3800,Z1023⟩⟩,⟨⟨Z314,(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z4014⟩,⟨Z557,(R u128 Z1650 128),Z3001,(R Z4129 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,Z3496,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1094 18),Z2235,Z3896,(R u18 Z1094 18)⟩⟩,⟨⟨Z345,Z1395,Z2671,(R Z4049 u126 126)⟩,⟨Z633,(R u98 Z1739 98),(R u63 (R u61 Z3126 61) 63),(R Z4157 u126 126)⟩,⟨Z924,Z2021,Z3614,Z924⟩,⟨Z1156,Z2267,Z3923,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1213,Z2345,Z3955⟩,⟨Z455,Z1439,Z2767,Z4086⟩,⟨(R u80 Z751 80),(R u34 Z1814 34),(R u128 (R Z3316 u126 126) 128),(R u80 Z751 80)⟩,⟨(R u18 Z973 18),(R Z2112 u109 109),Z3756,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1277,Z2488,Z3988⟩,⟨Z542,Z1527,Z2912,(R Z4113 u126 126)⟩,⟨(R u80 Z819 80),Z1905,Z3439,(R u80 Z819 80)⟩,⟨Z1057,Z2200,Z3831,Z1057⟩⟩,⟨⟨Z320,Z1341,(R (R Z2620 u55 55) u59 59),(R Z4024 u109 109)⟩,⟨Z561,(R u34 (R u1 Z1669 1) 34),(R (R Z3093 u59 59) u64 64),Z4135⟩,⟨(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),Z3539,(R u82 Z901 82)⟩,⟨(R u82 Z1109 82),Z2242,Z3903,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,Z1401,Z2680,Z4063⟩,⟨Z650,Z1777,(R u63 (R u61 Z3136 61) 63),Z4163⟩,⟨Z948,Z2040,Z3619,Z948⟩,⟨(R (R Z1177 u95 95) u119 119),(R u61 Z2284 61),Z3929,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
