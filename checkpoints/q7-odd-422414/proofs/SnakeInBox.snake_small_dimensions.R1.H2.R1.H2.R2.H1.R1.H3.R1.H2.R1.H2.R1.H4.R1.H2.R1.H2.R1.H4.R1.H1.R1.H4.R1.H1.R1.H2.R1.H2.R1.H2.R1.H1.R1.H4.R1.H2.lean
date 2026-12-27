import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (lf 1288046537603203086) (lf 3959840795) (lf 1567303803253391388)) (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 11953940565911115726914) (lf 1974509)) (node (node (lf 1812127763) (lf 15369355310) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 7315628109) (lf 942139)) (node (node (lf 101715094462601) (lf 16107044960) (lf 101715094462601) (lf 101715094462601)) (lf 3825639475) (lf 7852433491) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (lf 35736342732825) (lf 35738222026781) (lf 1941733)) (node (node (lf 43433863536651) (lf 10940039198) (lf 43433863536651) (lf 43433863536651)) (lf 2751782921) (lf 118211393167559) (lf 132507057856689)) (node (node (lf 10182981059645284720658) (lf 136351656640566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622125) (lf 936862535504150670) (lf 3350935)) (node (node (lf 17044376608779) (lf 136355683172466) (lf 17044376608779) (lf 17044376608779)) (lf 16443154581) (lf 1540279456911474710) (lf 3506497))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 864779649745649808) (lf 12684992669) (lf 1908841)) (node (node (lf 113811198697611) (lf 11678277678) (lf 113811198697611) (lf 113811198697611)) (lf 32438747504683) (lf 5973352521) (lf 133605898215603)) (node (node (lf 30238650327047) (lf 12885729344) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 132505178595533) (lf 3522841)) (node (lf 12550627475) (lf 35737953558569) (lf 53332287348809) (lf 3457359))) (node (node (node (lf 1812062219) (lf 86871619387416) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 1441187618913452080) (lf 136904835670185)) (node (node (lf 114909770817679) (lf 15435874339) (lf 114909770817679) (lf 114909770817679)) (lf 7315234859) (lf 1663051) (lf 9150688575524852891828)) (node (node (lf 118209782145171) (lf 13825253454) (lf 118209782145171) (lf 118209782145171)) (lf 32439284424723) (lf 12470512451469814947906) (lf 3309863)) (node (lf 103914654638221) (lf 136901614297257) (lf 136903762043033) (lf 3473761)))) (node (node (node (node (lf 9518817198302440800262) (lf 3285391) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10671579279) (lf 12685107371) (lf 1585320401323032608)) (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 1745101) (lf 1941677)) (node (node (lf 82814444134824463330082835) (lf 136351119769646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360113478899417126) (lf 13758980237) (lf 16376496316)) (node (node (lf 119309428007061) (lf 15436914790) (lf 119309428007061) (lf 119309428007061)) (lf 7852204085) (lf 7852433429) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 53330676293661) (lf 12953559227) (lf 1612345848116297798)) (node (node (lf 43433863667727) (lf 105563719991326) (lf 43433863667727) (lf 43433863667727)) (lf 7046766601) (lf 118210990497927) (lf 132506990543024)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 1712209) (lf 3547567)) (node (lf 10404224881745549475850) (lf 31339772698647) (lf 119311441748119) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 102264245534736) (lf 92918464454791) (lf 92918464454791)) (lf 417827) (lf 1581231) (lf 108807456308923179341512744)) (node (node (lf 113811198828687) (lf 12483584058) (lf 113811198828687) (lf 113811198828687)) (lf 11745468587) (lf 5973286921) (lf 1099011914909499570)) (node (node (lf 84023517438318590189256710) (lf 133053792796736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751733905) (lf 132505178595473) (lf 3359007)) (node (lf 33537051025429) (lf 66524279136281) (lf 66526426882073) (lf 3293523))) (node (node (node (lf 5033385995) (lf 100065759117336) (lf 5033385995) (lf 5033385995)) (lf 1876141) (lf 12953559225) (lf 9150666052578913616040)) (node (node (lf 114910844559501) (lf 16241279011) (lf 114910844559501) (lf 114910844559501)) (lf 7315234829) (lf 13893214411) (lf 1693419988130267224)) (node (node (lf 118209782145159) (lf 133054732320846) (lf 118209782145159) (lf 118209782145159)) (lf 92487031319405306755432466) (lf 118211795902611) (lf 3326251)) (node (lf 846764701413228692) (lf 106115288604825) (lf 977398781112287384) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (lf 18144022470673) (lf 12550824107) (lf 16309346531)) (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (lf 127005875298439) (lf 47834058006599) (lf 15906480301)) (node (node (lf 14161191059) (lf 113261912113206) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 1062963875027697804) (lf 16376496316)) (node (node (lf 6789122479188201341064) (lf 16242221170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058227) (lf 16443449557) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3244411) (lf 10134560903) (lf 10134560903)) (lf 53330676293649) (lf 12685107373) (lf 128108608643271)) (node (node (lf 113809185431691) (lf 10603986974) (lf 113809185431691) (lf 113809185431691)) (lf 15637749927) (lf 127007486173319) (lf 7852679251)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 62127843434569) (lf 3457297)) (node (lf 102814874558611) (lf 1396146124410372118) (lf 972895731106496662) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 1466531) (lf 1532063) (lf 132506789404873)) (node (node (lf 1187857) (lf 1335363) (lf 1187857) (lf 1187857)) (lf 12550791339) (lf 15638012103) (lf 13724904574675183108148)) (node (node (lf 87421443301511) (lf 786499) (lf 87421443301511) (lf 87421443301511)) (lf 7084346957107568115856) (lf 941365585509941392) (lf 3522847)) (node (lf 85835946946058649289785356) (lf 66524816023593) (lf 66526963769417) (lf 3473751))) (node (node (node (lf 11476770955) (lf 113259898847256) (lf 11476770955) (lf 11476770955)) (lf 30239724216359) (lf 12953460897) (lf 15235375275)) (node (node (lf 7674566190327676371080) (lf 100067235512366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611234445) (lf 13893197963) (lf 136905641238745)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 133602945163411) (lf 16309215443) (lf 3440943)) (node (lf 1302559) (lf 7084382990303170461848) (lf 14161633435) (lf 3342691)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 53328528793625) (lf 846779546229620890) (lf 893029)) (node (node (lf 43432789811215) (lf 131951865233436) (lf 43432789811215) (lf 43432789811215)) (lf 8486322021408760414342) (lf 47834057990151) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 15369420854) (lf 12013756563) (lf 12013756563)) (lf 11745452175) (lf 1504246261309030414) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 133056342933606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622741) (lf 1761367) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 106113677893785) (lf 106115557073053) (lf 127558852821158)) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (lf 15637881001) (lf 1035945575462789254) (lf 7718199347)) (node (node (lf 47832447000599) (lf 12885450816) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446929) (lf 62128917192781) (lf 3178773)) (node (lf 12550643867) (lf 828762948696850582) (lf 118211594469526) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 131951059927056) (lf 110512261243017) (lf 110512261243017)) (lf 10773348927599370633250) (lf 864793395251757214) (lf 128108608430249)) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (lf 1417261) (lf 14027399305) (lf 16443662517)) (node (node (lf 118207768879239) (lf 16241279043) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497287824) (lf 1728595) (lf 3260709)) (node (lf 86322065875085) (lf 101717107974297) (lf 136903762043093) (lf 3244381))) (node (node (node (lf 13624270987) (lf 126454038577176) (lf 13624270987) (lf 13624270987)) (lf 56628540203047) (lf 614467) (lf 129757540335786)) (node (node (lf 7674638256168252833928) (lf 113261375242286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 6241755211) (lf 136905574121656)) (node (node (lf 84628054252200188107210772) (lf 136353804124246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929043885775664726162) (lf 1089988771796639890) (lf 3162419)) (node (lf 17044242358287) (lf 4094124083) (lf 14094516378) (lf 3506535))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (lf 10805829787) (lf 3959775259) (lf 53332287299617)) (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 96218610196615) (lf 1679561) (lf 16175177933)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 6241755149) (lf 25368084538)) (node (node (lf 119307817394325) (lf 16241279072) (lf 119307817394325) (lf 119307817394325)) (lf 4094074931) (lf 6241853525) (lf 3408183))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 53328528777241) (lf 35738221977629) (lf 2007269)) (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (lf 3825606697) (lf 127007486189767) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 26941189365777) (lf 114363102478478) (lf 3449251)) (node (lf 32437673631771) (lf 9002857885867424759956) (lf 1540279456911376406) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864779649745617040) (lf 7084401006900703232156) (lf 66528037642343)) (node (node (lf 96217938911367) (lf 12214255651) (lf 96217938911367) (lf 96217938911367)) (lf 32438747488267) (lf 7047094345) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 15369502784) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766673) (lf 114912858316945) (lf 3244315)) (node (lf 12550627467) (lf 35737953558553) (lf 66526963769431) (lf 3490127))) (node (node (node (lf 2885804043) (lf 10200834072) (lf 2885804043) (lf 2885804043)) (lf 1482921) (lf 1441187618913452064) (lf 9150666052579048063176)) (node (node (lf 114910844559503) (lf 15436374118) (lf 114910844559503) (lf 114910844559503)) (lf 4094042157) (lf 43435877294091) (lf 2039929)) (node (node (lf 100615985488007) (lf 15369617486) (lf 100615985488007) (lf 100615985488007)) (lf 63225878470707) (lf 12470512450370236071954) (lf 3326247)) (node (lf 103914386137229) (lf 106115288703129) (lf 136903762026649) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (lf 720663361889681550) (lf 12685107355) (lf 1585320401054597152)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (lf 127004935774343) (lf 1876181) (lf 15906480301)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 1360113478899417102) (lf 15906513101) (lf 1999036)) (node (node (lf 101715631349897) (lf 16107044965) (lf 101715631349897) (lf 101715631349897)) (lf 7852236853) (lf 14564368595) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3162491) (lf 4764917767) (lf 4764917767)) (lf 35736342700049) (lf 103916399665309) (lf 1612345848116297766)) (node (node (lf 81605370651179753903570950) (lf 10603749406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11879653543) (lf 127007083520135) (lf 132506722107568)) (node (node (lf 117110136348821) (lf 12483035194) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622097) (lf 53331750412365) (lf 3178761)) (node (lf 87421711769747) (lf 1396146674501828646) (lf 119311441649815) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (lf 811043) (lf 1581215) (lf 108807751456828358694338600)) (node (node (lf 6420178585566483398790) (lf 12885426211) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102815948431499) (lf 7047028745) (lf 133605831098546)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 132505178579089) (lf 3440927)) (node (lf 51129237069837) (lf 35737953542169) (lf 66526963769429) (lf 3342675))) (node (node (node (lf 5033517067) (lf 102264782405656) (lf 5033517067) (lf 5033517067)) (lf 1876149) (lf 12953559217) (lf 15906660555)) (node (node (lf 114910844559497) (lf 16241680498) (lf 114910844559497) (lf 114910844559497)) (lf 90673421238059478307651596) (lf 1679563) (lf 1693419988130267192)) (node (node (lf 6715326495144419672198) (lf 136353267253326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133602945179827) (lf 16309199059) (lf 3375405)) (node (lf 846764701413228684) (lf 136902151184553) (lf 1117012018962530456) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (lf 35736342749213) (lf 12550824091) (lf 1089997568963535010)) (node (node (lf 1171471) (lf 10469769244) (lf 1171471) (lf 1171471)) (lf 6715398561535624495238) (lf 56630151028807) (lf 1974385)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1695823) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170901) (lf 14564368533) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3277179) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 12685107357) (lf 128108608643239)) (node (node (lf 87420906365063) (lf 10604027934) (lf 87420906365063) (lf 87420906365063)) (lf 12416589993) (lf 127008023044231) (lf 7852679219)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446957) (lf 62128917192783) (lf 3490065)) (node (lf 10537361555) (lf 12416639155) (lf 118761685926038) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 9664462864) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 1499311) (lf 132506789404841)) (node (node (lf 44532435656719) (lf 13825064995) (lf 44532435656719) (lf 44532435656719)) (lf 11745452171) (lf 13490512009) (lf 16712114419)) (node (node (lf 100615985504407) (lf 827459) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320616) (lf 1080978823360118928) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 66524816023577) (lf 53332287234073) (lf 3490135))) (node (node (node (lf 13624254603) (lf 117657945423896) (lf 13624254603) (lf 13624254603)) (lf 56628003282983) (lf 106115557171377) (lf 15839543498)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218155) (lf 13893197963) (lf 136905641238713)) (node (node (lf 31338296188951) (lf 126458199326806) (lf 31338296188951) (lf 31338296188951)) (lf 133603213598867) (lf 14430134419) (lf 3457327)) (node (lf 18144022454295) (lf 9150449853405433594024) (lf 1720522) (lf 3359079)))) (node (node (node (node (lf 1006706695) (lf 3342709) (lf 1006706695) (lf 1006706695)) (lf 35736342749201) (lf 1548349) (lf 958565)) (node (node (lf 43433863553039) (lf 133051376877596) (lf 43433863553039) (lf 43433863553039)) (lf 8486322024707295297670) (lf 56630151012359) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 11745419407) (lf 1504245711217672206) (lf 3285391)) (node (node (lf 7969822190145161560200) (lf 136354877866086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443187381) (lf 48934106488855) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 106113677893777) (lf 12953559213) (lf 1044962122311188646)) (node (node (lf 113810124972175) (lf 133051511095326) (lf 113810124972175) (lf 113810124972175)) (lf 15637749897) (lf 1035945575865442438) (lf 134706483716307)) (node (node (lf 30238650327059) (lf 113262583201856) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849709) (lf 62128917192777) (lf 3162391)) (node (lf 10671579283) (lf 1515577) (lf 1777753) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 133050571571216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384611) (lf 1581121) (lf 136905372803273)) (node (node (lf 97316511015053) (lf 786467) (lf 97316511015053) (lf 97316511015053)) (lf 3288703019) (lf 15638143177) (lf 16712114389)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 63227757764691) (lf 3309861)) (node (lf 103914386186389) (lf 136901614297269) (lf 119311441764505) (lf 3318163))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 56628003266567) (lf 680003) (lf 15168258218)) (node (node (lf 1204243) (lf 117659421818926) (lf 1204243) (lf 1204243)) (lf 12684992653) (lf 7315497035) (lf 136905573990584)) (node (node (lf 84628054252200188107210760) (lf 827488) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8929061900174174208146) (lf 1744981) (lf 3277107)) (node (lf 1288047087694594070) (lf 4094124075) (lf 14094516378) (lf 3539303))))) (node (node (node (node (node (lf 548875) (lf 3309933) (lf 548875) (lf 548875)) (lf 10805829775) (lf 11584825526706189451290) (lf 1585320401323098192)) (node (node (lf 95117487743115) (lf 95667980976156) (lf 95117487743115) (lf 95117487743115)) (lf 127005338443943) (lf 1745097) (lf 16175177901)) (node (node (lf 3422773267) (lf 131953073193006) (lf 3422773267) (lf 3422773267)) (lf 26941189316623) (lf 14027432139) (lf 16443613373)) (node (node (lf 101715094446217) (lf 16643981408) (lf 101715094446217) (lf 101715094446217)) (lf 7852171315) (lf 7852499029) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (lf 35736342732817) (lf 35738221912093) (lf 1892455)) (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (lf 7046832169) (lf 113812943986823) (lf 132506990739664)) (node (node (lf 117108257235091) (lf 12482797626) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688749) (lf 114363102445710) (lf 3482023)) (node (lf 32437673615379) (lf 1499191) (lf 1540278906820018198) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 95667175669776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 319523) (lf 1581243) (lf 66528037642313)) (node (node (lf 113810124955783) (lf 12215148598) (lf 113810124955783) (lf 113810124955783)) (lf 10994466657705893576714) (lf 5436416009) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 132505178595529) (lf 3326235)) (node (lf 6862900449933387776138) (lf 66524816023607) (lf 53332287348761) (lf 3539279))) (node (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (lf 1876137) (lf 1441187618913386528) (lf 8855486620552901755048)) (node (node (lf 97316510998665) (lf 16107044899) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 1486229663507824650) (lf 66528306077785)) (node (node (lf 118208171532423) (lf 126457662455886) (lf 118208171532423) (lf 118208171532423)) (lf 63225610002451) (lf 14430150867) (lf 3162411)) (node (lf 6936696433977169445004) (lf 136902151184565) (lf 136903761928345) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 1318945) (lf 103916399648923) (lf 1859683)) (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 127005875364007) (lf 125358554317000) (lf 16175177933)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 1360113478899384334) (lf 14027432077) (lf 1933500)) (node (node (lf 119307817394313) (lf 16108003440) (lf 119307817394313) (lf 119307817394313)) (lf 7852171285) (lf 16443416787) (lf 3211577))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 53328528744465) (lf 12685107381) (lf 1612345848116068390)) (node (node (lf 87420906365067) (lf 113260301500446) (lf 87420906365067) (lf 87420906365067)) (lf 12416524455) (lf 127008023109831) (lf 1990771)) (node (node (lf 954862087250813074) (lf 12483076154) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446959) (lf 62127843434573) (lf 3326217)) (node (lf 87421711769739) (lf 1396146674501828630) (lf 118211661586583) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 9664225296) (lf 92919001325703) (lf 92919001325703)) (lf 1368227) (lf 1532087) (lf 108807751488355205353373736)) (node (node (lf 7600842263877932630150) (lf 12886237248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12550774955) (lf 14027399367) (lf 2007157)) (node (node (lf 100615582834835) (lf 13825065027) (lf 100615582834835) (lf 100615582834835)) (lf 132503030800529) (lf 132505178546321) (lf 3473695)) (node (lf 51131384569883) (lf 66524816023605) (lf 53332287332377) (lf 3359063))) (node (node (node (lf 9597722763) (lf 105563317338136) (lf 9597722763) (lf 9597722763)) (lf 1026919682631073954) (lf 12953559201) (lf 15906660523)) (node (node (lf 114910844690577) (lf 16643981347) (lf 114910844690577) (lf 114910844690577)) (lf 11879686315) (lf 13758980235) (lf 1693419988130136120)) (node (node (lf 7896026202252887867526) (lf 14362083414) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816485367955) (lf 14295916691) (lf 3359023)) (node (lf 846763051944411276) (lf 136902151184537) (lf 1117012018962432152) (lf 3260771)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (lf 53328528793629) (lf 12550758555) (lf 827491)) (node (node (lf 17043571204107) (lf 15369207836) (lf 17043571204107) (lf 17043571204107)) (lf 8486322024707362447522) (lf 56630687899719) (lf 62129454063665)) (node (node (lf 12013723795) (lf 12214599734) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 1504246261309063238) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 16644874360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443154611) (lf 16443416725) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3309947) (lf 13355786375) (lf 13355786375)) (lf 88521357598865) (lf 106115557138589) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 15369224222) (lf 96216999387271) (lf 96216999387271)) (lf 11879653513) (lf 963883583378350214) (lf 64329148424243)) (node (node (lf 30238650343447) (lf 133053390143546) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 53331750412305) (lf 3522833)) (node (lf 102814874558603) (lf 12416639143) (lf 972895731106496662) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 15369109520) (lf 110511187435657) (lf 110511187435657)) (lf 368681) (lf 1499295) (lf 136904835915977)) (node (node (lf 82209907429036952849072140) (lf 13825761358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12550758539) (lf 14564335817) (lf 136905641320629)) (node (node (lf 118208171548823) (lf 15435874371) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 1080978823360086160) (lf 3195173)) (node (lf 88521223397517) (lf 94298575369917379513745432) (lf 66526963769369) (lf 3539287))) (node (node (node (lf 10403045515) (lf 10201333784) (lf 10403045515) (lf 10403045515)) (lf 56628540153895) (lf 869298094524989600) (lf 15839543466)) (node (node (lf 7674638256168252850316) (lf 105564793733166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 1663115) (lf 136905641107641)) (node (node (lf 48930482233367) (lf 131955757547606) (lf 48930482233367) (lf 48930482233367)) (lf 6863008549520194945170) (lf 133605092909203) (lf 3506479)) (node (lf 18144022454287) (lf 1531963) (lf 1720474) (lf 3424615)))) (node (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 53328528793617) (lf 35738222026805) (lf 1876195)) (node (node (lf 25840603750411) (lf 136349911810076) (lf 25840603750411) (lf 25840603750411)) (lf 1384489) (lf 98530627489893313900199942) (lf 1657386792259289136)) (node (node (lf 14161436819) (lf 131953610063926) (lf 14161436819) (lf 14161436819)) (lf 792729753094504590) (lf 114912858300615) (lf 3293443)) (node (node (lf 1269787) (lf 133057014022256) (lf 1269787) (lf 1269787)) (lf 12685058197) (lf 47834326425623) (lf 3440961))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 106113677861009) (lf 12953559197) (lf 127558852591782)) (node (node (lf 113811198713999) (lf 136350046027806) (lf 113811198713999) (lf 113811198713999)) (lf 8560118009301034123400) (lf 1646665) (lf 134706483716275)) (node (node (lf 47830836371475) (lf 117660629778496) (lf 47830836371475) (lf 47830836371475)) (lf 97318524493969) (lf 62128917192721) (lf 3293463)) (node (lf 10671579275) (lf 35737953558581) (lf 53332287348821) (lf 3359055))) (node (node (node (lf 900812294652502150) (lf 136349106503696) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417379) (lf 35738222010417) (lf 136905372803241)) (node (node (lf 114908697059469) (lf 1335392) (lf 114908697059469) (lf 114908697059469)) (lf 4094009387) (lf 15638012041) (lf 16712114357)) (node (node (lf 100615985488019) (lf 117661569302606) (lf 100615985488019) (lf 100615985488019)) (lf 32439284441139) (lf 47834460741651) (lf 3326245)) (node (lf 103914386186381) (lf 106115288719513) (lf 136903762043081) (lf 3375457))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 88858040197222780681601030) (lf 811075) (lf 1941613)) (node (node (lf 1812111379) (lf 11677728814) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 6241787981) (lf 136904768684216)) (node (node (lf 84122774184073) (lf 1876064) (lf 84122774184073) (lf 84122774184073)) (lf 8929061901273685835922) (lf 5973385299) (lf 3309875)) (node (lf 1288047087694594062) (lf 4094124059) (lf 53332555767837) (lf 3211625))))) (node (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (lf 10671579287) (lf 12685107379) (lf 1585320401323098144)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707719) (lf 1876169) (lf 1941709)) (node (node (lf 5570256915) (lf 133052584837166) (lf 5570256915) (lf 5570256915)) (lf 25841409253391) (lf 15906480331) (lf 1999084)) (node (node (lf 119307280490633) (lf 15435874405) (lf 119307280490633) (lf 119307280490633)) (lf 4094107701) (lf 6241820693) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 53328528777233) (lf 11658617006051033448476) (lf 57731273252903)) (node (node (lf 43433863536647) (lf 102265185058846) (lf 43433863536647) (lf 43433863536647)) (lf 7046897705) (lf 127008023060679) (lf 132506990739632)) (node (node (lf 99516339658901) (lf 113262180548666) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 113813011087502) (lf 3514795)) (node (lf 32437673615371) (lf 31339772796951) (lf 119311441748167) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 352291) (lf 1581239) (lf 66528037642281)) (node (node (lf 113811198697607) (lf 12482723875) (lf 113811198697607) (lf 113811198697607)) (lf 10994520700901422022666) (lf 7047159881) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 131954281152576) (lf 47832446984199) (lf 47832446984199)) (lf 132503030833297) (lf 114912858284177) (lf 3391773)) (node (lf 1286173) (lf 66524279136297) (lf 66526426882121) (lf 3244369))) (node (node (node (lf 2885902347) (lf 95667712540696) (lf 2885902347) (lf 2885902347)) (lf 1482925) (lf 1441187618644951072) (lf 9150634525732254580904)) (node (node (lf 97317584773261) (lf 16107462768) (lf 97317584773261) (lf 97317584773261)) (lf 7315365933) (lf 13893214411) (lf 66527500640313)) (node (node (lf 118209782210711) (lf 131955220676686) (lf 118209782210711) (lf 118209782210711)) (lf 92487031301390908245950482) (lf 133605092925651) (lf 3309867)) (node (lf 720662262378037388) (lf 136901614280857) (lf 1117012018962530504) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 18144022470681) (lf 103916399583387) (lf 13060808269526108487714)) (node (node (lf 918828891648401546) (lf 113260167282716) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338427527) (lf 1630279) (lf 16175177901)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 1360112928808026126) (lf 15906480269) (lf 16376496316)) (node (node (lf 119309428007049) (lf 16241279077) (lf 119309428007049) (lf 119309428007049)) (lf 12416622771) (lf 14295916693) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 53330676293657) (lf 103916399599773) (lf 1612345298024710182)) (node (node (lf 96216999387275) (lf 117658348077086) (lf 96216999387275) (lf 96216999387275)) (lf 11342766217) (lf 118211393151111) (lf 7852679267)) (node (node (lf 954862087519248530) (lf 15369453626) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688721) (lf 53331750412361) (lf 3211535)) (node (lf 10671595675) (lf 1396146674501730326) (lf 118761685926086) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 113259361976336) (lf 110511187370119) (lf 110511187370119)) (lf 1400995) (lf 1532079) (lf 136905372803303)) (node (node (lf 7600842271574514024582) (lf 548899) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11611234443) (lf 14564270279) (lf 66528306159701)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607889) (lf 1080978823360118984) (lf 3490079)) (node (lf 51131384569877) (lf 35737953443865) (lf 66526426865689) (lf 3424599))) (node (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (lf 1368103) (lf 12953526449) (lf 15906463915)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 1695947) (lf 1693419987324829752)) (node (node (lf 7896026205551422750854) (lf 14362124374) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133603213615283) (lf 133604958691475) (lf 3408175)) (node (lf 846764701413179532) (lf 136901614182553) (lf 1117012018828214424) (lf 3309923)))) (node (node (node (node (lf 89070240874630) (lf 3277173) (lf 89070240874630) (lf 89070240874630)) (lf 35736342749209) (lf 102816351084699) (lf 860261)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 8486285992611741450374) (lf 56630687948871) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 12214640694) (lf 14161207443) (lf 14161207443)) (lf 96218744414351) (lf 1504246261309063182) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685090997) (lf 1098997070630109332) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3342715) (lf 10134610055) (lf 10134610055)) (lf 88521223381137) (lf 12953559221) (lf 127558852821190)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 15637815465) (lf 1035941177416278150) (lf 7718330419)) (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 62127843434513) (lf 3391763)) (node (lf 10537361547) (lf 12282388647) (lf 118761685827734) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 126453501706256) (lf 110512261177481) (lf 110512261177481)) (lf 434221) (lf 1433759) (lf 136904835915945)) (node (node (lf 82209907429036952849072136) (lf 14362001443) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6862972516324592599178) (lf 15638077641) (lf 16443662549)) (node (node (lf 100615582834823) (lf 16107044931) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320592) (lf 1080978823225868432) (lf 3227941)) (node (lf 103914654638235) (lf 94300641405253634983526424) (lf 103972048106303450790821912) (lf 3277145))) (node (node (node (lf 11476787339) (lf 10201374744) (lf 11476787339) (lf 11476787339)) (lf 30239724199943) (lf 581699) (lf 15839346858)) (node (node (lf 7674638256168252850312) (lf 11677491246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 5436448843) (lf 136905574121688)) (node (node (lf 48929945346057) (lf 133055269191766) (lf 48929945346057) (lf 48929945346057)) (lf 8929061901273753084066) (lf 16309182611) (lf 3522863)) (node (lf 18144022421519) (lf 33539064487963) (lf 1654938) (lf 3457383)))) (node (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 53330676293663) (lf 35738222026797) (lf 1908965)) (node (node (lf 43432789794827) (lf 10603487262) (lf 43432789794827) (lf 43432789794827)) (lf 3825541159) (lf 98531217821732469624815622) (lf 132507057856721)) (node (node (lf 7748434236364146507923) (lf 133053121708086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 114363102478534) (lf 3326211)) (node (node (lf 17044376608787) (lf 136355548954736) (lf 17044376608787) (lf 17044376608787)) (lf 16443220149) (lf 1540279456911474758) (lf 3473729))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 864779649745649816) (lf 12685058205) (lf 127008761233574)) (node (node (lf 113810124955787) (lf 11677319203) (lf 113810124955787) (lf 113810124955787)) (lf 1400875) (lf 5973286983) (lf 134706483585203)) (node (node (lf 47832446984211) (lf 12885688384) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 101553310987325458780586000) (lf 3424537)) (node (lf 12550660251) (lf 66524279136309) (lf 66526426882133) (lf 3440975))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (lf 1482915) (lf 35737953509409) (lf 132506789159081)) (node (node (lf 114908697059465) (lf 1876131) (lf 114908697059465) (lf 114908697059465)) (lf 3020251149) (lf 8560262142083443769480) (lf 16443416757)) (node (node (lf 118208171532435) (lf 13825212494) (lf 118208171532435) (lf 118208171532435)) (lf 63225610018867) (lf 63227757748243) (lf 3162407)) (node (lf 103914654638229) (lf 101717107875993) (lf 119311441666201) (lf 3440993))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 88859811120682653817520134) (lf 696397) (lf 1639370194458083372)) (node (node (lf 3422724115) (lf 11677769774) (lf 3422724115) (lf 3422724115)) (lf 15906218125) (lf 7315529805) (lf 1121530463204868280)) (node (node (lf 101715094462613) (lf 15435874400) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 6241820755) (lf 3326259)) (node (lf 1288047087694561294) (lf 3959840811) (lf 53332555702301) (lf 3309929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa4d1c5710b5d 0xce447a49a58c32 0xcb442549a7865e 0x14524d3c9a7108a) (w 0x135424649a98a66 0x149c26685229357 0x26be04b830a935b 0x1d223f9c83b0fe5)) (q (w 0x26c63cc87499076 0x208c3b849b383f6 0x26124dbc7f5136b 0x1e624dcc97f0c86) (w 0x1dc06549bb9076 0x26f62a185228197 0x1ca43d149bf817a 0x1fd4411874a8f47))) (q (q (w 0x119c39387a09383 0x208c41049c38e9e 0x1bac4e3c79d138b 0x20324e5c4671393) (w 0x17ba4e6c8211046 0x184431b49cf89aa 0x274e2ef848c93a3 0x1f7a4eac83b0ed9)) (q (w 0x182c4ebc8211046 0x182a4edc6ed13b3 0x190c37449dd843e 0x27863a487dc93bf) (w 0x20ec40f49e383fe 0x1c8c41086ec93cb 0x279e41d87dc9043 0x18a44f4c7f3103d)))) (q (q (q (w 0x1e3a4f5c64313be 0x14f4420478f9076 0x1f6c3ad49ed9172 0x27be24082590f5a) (w 0x1db24f8c7250fed 0x27943c0476d9376 0x27d627785f293e7 0x14924fbc2b10cd1)) (q (w 0x14144d549f9806e 0x202a4fdc5251357 0x151c24649fd9076 0x1ca43a849ff8a86) (w 0x200e40e88028ea3 0x1d5e12c867f0eae 0x120433f88030f51 0x1cce3f287328cff))) (q (q (w 0x9e418448039026 0x280e35d86729403 0x27544054a058be6 0x28261968466940f) (w 0x282e3b988110e99 0x2262506c48f0a4d 0x8b43054a0f8842 0x5642db4a118a7a)) (q (w 0x27ee4fd85269427 0x285610f821b10a5 0x119c30586e70d39 0x285e3cc87dd1016) (w 0x28661288373002d 0xeaa3bcc82d0ef1 0x191c34c4a1b878a 0x13542db4a1d8652))))) (q (q (q (q (w 0x282c0fe4a1f899a 0xfec1fe830f1443 0x86409a81fe9447 0x289e1c78374944b) (w 0x28a617782f30e11 0x1a92515c78f0f31 0x1a0433b4a2d8d02 0x28c62c589aa945f)) (q (w 0x1bf2519c81d0f51 0x1b4c3634a358bc2 0x28e63408672946f 0x28ee23289b103fd) (w 0x28f621e84331245 0x28fe22584491145 0x642520c8d9002d 0x1f943f14a4387be))) (q (q (w 0x1f02523c7a1148b 0x1f943e147c19022 0x1e12524c7750f87 0x27843044a4b8e46) (w 0x6cc0db8016949b 0x1e4641c8790949f 0x29460dc88c9149d 0x5a466c8cd002d)) (q (w 0x232400b48dd91ba 0x294e256851e9193 0x11924e9c5db13a5 0x1c943b94a55948e) (w 0x295e3cf830d0ee7 0x237e24688df002d 0xeba52cc83b0f01 0x271c3764a5b93e6)))) (q (q (q (w 0x297e52c879894bb 0x1c9c3c44a61875e 0x29963a783af14c7 0x299e31086230e0d) (w 0x1d2c3e7c8230f9d 0x1f32535c5a314d3 0x29be40f8a6d9076 0x2052538ca4b0e95)) (q (w 0xec2539c69d0e52 0x5ba53ac74f14c6 0x231400b4a778226 0x29e63948776918b) (w 0x25e253dc7cf0f7d 0x29f649e8913078a 0x245448985c31241 0x2a0653687dc94ff))) (q (q (w 0x1f32393c7270e9d 0xf144c2474f9376 0x1d524ddc915127e 0x2a0e12c878d105e) (w 0x1d641b4871b0ef5 0x25c446c826c8e37 0x23663d384808ef7 0x2a1631086230e11)) (q (w 0x1c8612c87210eb9 0x1bea3aec4f10bed 0x15cc2d94a878da6 0x24ec05f88cc9513) (w 0x2a3636986c49517 0x1192547c6110ce9 0x6ec00b4a9194ae 0x2a5641d87bc9527)))))) (q (q (q (q (q (w 0x1fd43164a978fba 0x2a6e36986f69533 0x2a6254ec7c10e99 0x1a3435447238e46) (w 0x1e164da87849533 0x1efa4daca6b03fd 0xa3431e4a9f9046 0x24c42108896851b)) (q (w 0x226c21089349543 0x2a96321862c9547 0xf5a553c9c303fd 0x230400b43d79506) (w 0x235646a80169507 0x2aa61868a0b03fd 0x2aae2ed85690b65 0x1aaa14bc24d052d))) (q (q (w 0x199a556c2ab0562 0x2abe35486a709ae 0x24c445b81a3112d 0x187c31186f89563) (w 0x135426d86aa9567 0x2ade392880e956b 0x242255cc07d0ced 0x19da55dc8fb0b86)) (q (w 0x155a55ec2ef05fa 0x149255fc4850912 0xcac2334ac18962 0x1c403b80ee9587) (w 0x16c62b285b0958b 0x2b1e130826707e5 0x1232564c2b306a1 0x12bc2934acb8aca)))) (q (q (q (w 0x2b3e15c84de959b 0x2b460b2815f002d 0xc3a569c5290a49 0x20b43894ad58f0a) (w 0x964004875315af 0x2b6e32086ea95b3 0x2122367c6cf0dd9 0x2b7649388a70176)) (q (w 0x119256fc5d50dd9 0x22570c30b0eda 0x12e2389c7150e26 0x6ec46e4715899a) (w 0xebc4f986ee95c7 0x149c38a852293e7 0x2b9620d84628e2b 0x2b9e1e183c510fd))) (q (q (w 0x23d214ac24d0529 0xb5a574c8f1078a 0x1dc0dc8a4f018e 0x2bae2a2848c949f) (w 0x1bb2394c7290f25 0xf2456f47938792 0x2bb613c862e95bf 0x184e129861d0c25)) (q (w 0x19ea577c7250f0d 0x149a578c07b00fa 0x135c2a84af389de 0x19ea57ac6a70d52) (w 0x1a7203bc07700f2 0x19d257bc53d065e 0x27f43de4af98d02 0x1c96392879e93fb))))) (q (q (q (q (w 0x203a57dc6cd0e0d 0x2bf623387258e4a 0x1b3457fc41b0e15 0x2c0e34087069603) (w 0x17ea582c3c51151 0x1b82583c1c10ae6 0x297c1d64b098b22 0x1c2a586c4631617)) (q (w 0x19f457d4b0f872a 0x2c46366870a95f7 0x1c1a589c1c10be9 0x1fda58ac70d073e) (w 0x16342bc47f795de 0x2c5e1a480ee95df 0x1c3231dc2850c75 0x2c6e20d8b198cfa))) (q (q (w 0xc2a58ec6510d49 0x20b43da4b1f940e 0x3140648a828f6b 0x2c8627785fa8193) (w 0x2162591c6db0e15 0xcb4592c9050656 0x269c5924b278606 0x2ca6536880a964b)) (q (w 0x16da595c3c91295 0x15c42fd44a18942 0x2cbe41187f4965b 0x1baa598c4ad0a4d) (w 0x3145454a5b94b6 0x27943de4a8b9276 0x279651885b68f7b 0x1a9435482b70ccd)))) (q (q (q (w 0x28c62c8848c8ccf 0x16e2599c2f50885 0x1e141844b35895e 0x2cde267848c8f0b) (w 0x1bb259cc3910885 0x9841ab4b3b8b92 0x2964405435786b2 0x18b43fb83ae86b3)) (q (w 0x1bec15c8664967b 0x2c7c34d4b3f8dee 0x1dde5398776963f 0xeb2432c865002d) (w 0x2b5c3d34a739496 0x2b623d3c4810012 0x5a56bc35d06c2 0x135c246425b84b6))) (q (q (w 0x2d0e30686c49683 0x12325a2c5910e0d 0x12d202bc26500ae 0x29543034b47899e) (w 0x2d2e29e860a9693 0x16ca5a6c7e51025 0x13ac2fb4b4f8ae2 0x284e4e98a1296a3)) (q (w 0x147a5a9c56b0be9 0x177437b4b5589de 0xae437d4b578cc2 0x133c2d94b598dee) (w 0x25c4234b5b8b72 0x9625afc8f116bb 0x15c44ce471b8e36 0x29a42d04b618e02))))))) (q (q (q (q (q (q (w 0x27ba5b2c1fb16c7 0x19ac36142e985d2 0x15c42f94b678e0e 0x2dae09b81fa96d3) (w 0x2db626b84cd0c79 0x7fa5b7c6110d85 0x9b25b8c3ad14e2 0x2d64383839705fa)) (q (w 0x29742314b738df6 0x190436686e894bb 0x1a9a5bac6370d86 0x134c02e4b778696) (w 0x193c355405d806a 0x168c540860a96f3 0x2df65af81fe96f7 0x14fc2408a330f8d))) (q (q (w 0x1f1e4f0860a8a7f 0x26429a8a3383fa 0x2e060d181fa96ff 0x190c2ea89d90ddd) (w 0x4dc2e28a6a93b3 0x12b42dc4b8396d6 0x1f403a8522970b 0x2e263438672970f)) (q (w 0x2d343f14b8b89d2 0x182c54b85148fc7 0x298e53187d2969b 0x7ea538ca710759) (w 0x14cc34b4b8d8f8e 0x29ae53581fa971f 0x1b5c3614b91828a 0x2e56297860a9727)))) (q (q (q (w 0x219a5cbc2ab052d 0x19ac5c94b998432 0x2e7621988849737 0x219a3d7c7af0901) (w 0x5ce0b9820d032a 0x1bba5cfc0470321 0x2414321862913d2 0x279c3c04ba19206)) (q (w 0x279e4808b3e8f03 0x2dea5d1c69f0ded 0x1f4a5d2c139045e 0x273434b47d38fca) (w 0x240c482864313be 0x1e2e3d2878a8fcb 0x2e9e2d7803f0b65 0x2ea6291803b0a3d))) (q (q (w 0x1f9648285330fc9 0xb5a5cdcb9b0be5 0x12dc2d74417882e 0x28fc47a4bab974e) (w 0x211405d88a2975b 0x147c5d484b8975f 0x2ece299869a9763 0x123220bc07b082d)) (q (w 0x24045cd8bb58d0e 0x2ede10f88a29737 0x12342c5858d167d 0x2ee65cd89010d0e) (w 0x1a5c5ddcb290b3d 0x5ca5dec533092e 0x168430583bb0262 0x20943e887e10dde))))) (q (q (q (q (w 0x5ce34b880f1022 0x2ef447c8bb10a52 0x163c2c588fb1576 0x190c343848d0ace) (w 0x24044828bb91212 0x240c5cd85590cfa 0x279a407c68111fa 0x279e5cd858d0b16)) (q (w 0x27ac5d083890da1 0x1fbc40c848f0c1e 0x1eb405b87db0a4a 0x14f429c8481108a) (w 0x22fc47b85290a76 0x5cc482890311fe 0x2ef447c84f3002e 0x279c4848abb0c86))) (q (q (w 0x19f435688c1120a 0x163c2b7857b0ab2 0x12342b388fb0b16 0x240c5cd89010a0e) (w 0x5ce47e880f0d02 0x18a22b7c14503f5 0xab437e480f8c86 0x18e24f3c6570c72)) (q (w 0x2ee632b8ba18512 0x12342c58b730e15 0x17da5b9c6870da6 0x141c345867b082e) (w 0x105e308856b091a 0x23044808b731735 0x1ea63d484808d17 0x18dc31c80410969)))) (q (q (q (w 0x18fa5dec64116e7 0x27dc31f4bbf8962 0x2ea45de49f78c6e 0x1ec36680170dd2) (w 0x15c420b85f70d8a 0x141c33d850b0aee 0x207c308856b091a 0x2aec2cf87cd1076)) (q (w 0x1564460857111f6 0x27dc24789091736 0x24040b986110d16 0x193c37b417391fa) (w 0x5ce3408172882f 0x228a345c6d30e0d 0x2b440a787cd9732 0x2eb241dc8c1002e))) (q (q (w 0x17ca460c21d0462 0x23044224ad189d6 0x168c54086049183 0x1eb63d684809733) (w 0x2e6e366860d0d85 0x1ba25dec2e50cfd 0x8c45d74bc193ae 0x2b442464baf843e)) (q (w 0x119447a4bc39202 0x2f1e22888a2978b 0x277a5e4c1450759 0x2f0a3dec9a90f7a) (w 0x8bc5d64bc38dae 0x5cc3834bcb8432 0x203c4824bc39786 0x2a7c3fa4bcd9206)))))) (q (q (q (q (q (w 0x2a7e24b89a88feb 0x1a925e7c4ad0b5d 0x29bc2cf4bd18c9e 0x2f561e98a5c97a7) (w 0x14625ebc09903f9 0xf0c2334bd9891e 0xdee128837a97b7 0xa6a149c24d0525)) (q (w 0x188c370429b849a 0xde612883788dc3 0xa6216bc24f05ad 0x9441be4299849a) (w 0xdde128837686fb 0x198a1bac25106e9 0x187c33246638c3e 0x19a630f86688ccb))) (q (q (w 0x2c92513c251144d 0x2fc0644b2588b6 0x2c263118b088193 0x1922162c2470589) (w 0x186c36846498c2e 0x127e23b849e8da3 0xb1a272c47909c9 0x185c32542c7848e)) (q (w 0x193630b864c8c97 0xd9a1b4c24906d1 0x91413e43678492 0x158e23d856284fb) (w 0x9fa2b0c47b0ac1 0x11dc24e427f848a 0x183e125860e893b 0x2a4a555c14f1555)))) (q (q (q (w 0x93c5274a9391de 0x2e962e28ba4949f 0x2238ec71d0011 0x1c5c004471f8e3e) (w 0x2638c80088e2f 0x962084c7370211 0x1d5412c47198ea6 0x1d4e3ac82588e6f)) (q (w 0xbaa12cc75b04b1 0x1eac24042eb8ed6 0x1d5641887028903 0x1c0a3acc8330e05) (w 0x20dc381475b906a 0x1c0e41587028ed7 0x4223a3c8390e8d 0x208c39f41099072))) (q (q (w 0x1cc640887308e7f 0x1d0239ac7a50e69 0x20b43f447418f4a 0x1eae41687b08f4b) (w 0x1d7a39dc82d0e75 0x20b43b2475f905a 0x1c0e41687028ecb 0x1cda38bc82f0e2d)) (q (w 0x20743f54737905e 0x2640e80088f63 0x1fb23d4c81d0f51 0x20243a947e99012) (w 0x120640484808ea7 0x1ee239ec7db0e79 0x1f6c3e447b98fb6 0x1c763ed871c8f93))))) (q (q (q (q (w 0x1cb23d6c7db0f59 0x1e5c3a2472d8f2e 0x1d8e3cb87628e8b 0x1dfa3b4c7970ed1) (w 0x1e5c38f477f8f2e 0x93612680168e3f 0x5a12fc25f002d 0x93c00b425384a6)) (q (w 0x9461288016849f 0x5a12ec25d002d 0x228400b479791a2 0x1fae47180168fb7) (w 0x5a3f6c8eb002d 0x220c00b480991ce 0x207647780169023 0x9b200bc843002d))) (q (q (w 0x4c136400f801e 0x5600a826c8027 0x9b630a847d0c1d 0x2dfa307c07b1571) (w 0x8645c14615843a 0x20ae5e989de9047 0x942416c29106e9 0x118a417c013001e)) (q (w 0x1e8c23248318842 0x20d6392869a9067 0xeb241bc71d0ef9 0x163436548398f16) (w 0x2a740fe48438d8a 0x228a450c51b1107 0xa4412648d183fa 0x239e38f87f091c7)))) (q (q (q (w 0x119c475c9c70ddd 0x1a9418f864111df 0x3c5414ab98d52 0x18f25bfc013002a) (w 0x220c28b4b8384de 0x2f4e04c85371107 0x1c325a1c35b1685 0x15642fa4bdd8852)) (q (w 0x16845f0c19d17bf 0x2f9609b8b6497c7 0x24041f283eb16fd 0x1a5c4fe851497cf) (w 0x2fae2c6870a97d3 0x16da5f6c4330e15 0x4e42d04bef8262 0x2fce3d687fe97e3))) (q (q (w 0x2fd62318b010dd9 0x1f5453687a3103e 0x1cdc3fe864897ef 0x2fee0df85f697f3) (w 0x44c5414bfd9146 0x2a0a5ffc5b3174e 0x17cc2fa811300fa 0x1594600c5b3174e)) (q (w 0x2e1c5d48a829807 0x10f40f44c058be2 0x1a241cb8b7e980f 0x2d6437d87070e16) (w 0x17d2604c9010db6 0x6742fb4c0b833a 0x1c1a607c4e1181b 0x13842f94c118db6)))))))) (q (q (q (q (q (q (q (w 0x1a7260ac5591827 0x1c3260bc4670e4a 0xe7c3704c19873e 0x307601d85b89837) (w 0x306e3838c1b0e19 0x2dfa60fc5290d49 0x8a45a44b7f9202 0x308617a8b7e9693)) (q (w 0x127a611c44d11e5 0x2943d34c25804e 0x30a61538648984f 0x1c32615c1550b65) (w 0x221447a8c2d887a 0x1c32617c215043e 0x30ce3548c3185ea 0x2dfa61ac2bb0331))) (q (q (w 0x2d1460d4c37868e 0x30ee11784629873 0x1a9261ec6510c6d 0x1a9a61fc4d1099a) (w 0x1452620c6a909ae 0x1aaa612c517184a 0x1a342464c43869e 0x168c011851a988b)) (q (w 0x184433944998932 0x1bbc1c486d0988f 0x1b5c2b386c29893 0x312662486e89897) (w 0x1b12626c43d08e9 0x31461b58c4f8db2 0x145232cc6590c79 0x1c7a629c4fd09f2)))) (q (q (q (w 0x146428a80650046 0x8541148bac98ab 0x158c62a87ca975b 0x40e2cf85a30206) (w 0x12343298c3f13a1 0xe7c36b84eb16fe 0x1c1c5478c4705de 0x315e48086810e1a)) (q (w 0x2404246856b1785 0x1ba461486ec98b3 0x1ea43ec86009853 0x13ac4e98bfe8c03) (w 0x24042f985f509ea 0x1a0c27586728fb3 0x306c2c88c0298b7 0x139262ec6811606))) (q (q (w 0x317e28c851500ca 0x1f32630c50901e1 0x1f3641d816502b2 0x1a5c34e85011779) (w 0x16da5dec6431077 0x15c46004c63891e 0x31965d688849803 0x181a633c7211001)) (q (w 0xb5a634c463148e 0x6dc5964c6b85de 0x31be0ad8b4e98db 0x29b41d686b90b41) (w 0x182c3f387dd0f16 0x51410f8ab90a52 0x23d457488f11146 0x1a04222844d08a2))))) (q (q (q (q (w 0x1c7a638c70111e6 0x1d443d781fd013e 0x2d343f3813d0922 0x85400c860b171a) (w 0x228c54185fd0bfe 0x6e40df81c1110a 0x17d427084f5033a 0x22fc47b88ff0be6)) (q (w 0x308e3808c2298e7 0x1acc3208b831435 0x23c457486ed0dde 0x111447a8c231707) (w 0x1f7c4e287e70f16 0x1c044798c730c0a 0x308e63889050a66 0x308c2478c131351))) (q (q (w 0x31cc30287dd152a 0x2414299870111e6 0x27744514c1398e2 0x209c611ca4508a2) (w 0x31de27a85f698eb 0x2e0c47a4c798386 0x1114484844d1707 0x31ee483870111e6)) (q (w 0x26a44ee84e117f9 0x1f443e787c10fbe 0x1e2463d848f0b3e 0x304c2ac8c751846) (w 0x2aec63889050a66 0x111447a890911f6 0x2ff6483870111e6 0x27142cf86b113bd)))) (q (q (q (w 0x1ac63ee87df14da 0x1f4435789f11799 0x31cc2ac859f1056 0x241429986b10c0a) (w 0x2ff4481849718e2 0x23cc55d88fb1212 0x145a358c9070e02 0x12ac31f4bfd89c2)) (q (w 0x13d41ba8a83076e 0x17cc3618119072a 0x18445e186cb0bea 0x1ba436686c49827) (w 0x274431f8641076e 0x29b44e2859f091e 0x23d44ee87dd0fbe 0x184422a84471146))) (q (q (w 0x6bc059820a876f 0x22144228c2382a2 0x2f2c114823110ce 0x28fc47a88a3041a) (w 0x31ce32089d098e3 0x167c4e2848f0dde 0x31c43058bf70fbe 0xedc51f88f515d2)) (q (w 0x1a5c2558c7298eb 0x10f4386867d02e6 0x1f7c3058215110a 0x16843e887cf156e) (w 0x31d40f8814508b2 0x304c2ac83b711e2 0x17dc03d867a876f 0xedc54184f518e7)))))) (q (q (q (q (q (w 0x14cc3088c130aee 0x123c2ac8b74876f 0x1f7c2d185a1138a 0x87c4ee8bf7028a) (w 0x114447a8ae91146 0x1844226844511e2 0x315c4828533076e 0x1ac455d88fb1212)) (q (w 0x18fc2688638876f 0x2dd6205870c95d3 0x310436c865f186d 0x24143408b03145a) (w 0x2d3442285290a66 0x228c47a821f0c2a 0x1ef2422c455088e 0x1ef64828b670d9a))) (q (q (w 0x211627088451785 0xbd422181af08b1 0x1c3462086d908d6 0x2f0c3de86811606) (w 0x21142f985f509c2 0x240c2fa85f3033a 0x1b6432f8c208f7b 0x2c0c516870d1882)) (q (w 0x14a429989050d02 0x240c24b87bc96cf 0x21145c888f08f7b 0x6fc44288a3042a) (w 0x17d42f9819d0372 0xedc3de8903092e 0x242447d8abb0d62 0x167c2c089de8f7b)))) (q (q (q (w 0x2a5453689c50206 0x14cc30287dd0fbe 0x10845a44845892e 0x304e3208c429693) (w 0x138462c8b670a29 0x2d9e24b85f716a2 0x30863408a031605 0x314c3f787b918bd)) (q (w 0x2f34299884504da 0x2d9c2f88c21120a 0x1f0435688bf11ee 0x15642cf87d113e2) (w 0x1e9a3dcc903092e 0x1ee44844845813e 0xedc55d87bd0d62 0x4c42dc43b791f6))) (q (q (w 0x2d345c686b1891e 0x138444288a3042a 0x17cc0ce81b9037e 0x27145c147b98bea) (w 0x27743f387df0f16 0x23cc22684511146 0x12cc22288f50e02 0x182a3dec70111e6)) (q (w 0x1c2c522843318ca 0x1f9434b86cd1026 0x190c2998c1b0cfa 0x1ef448489051206) (w 0x1ee42b985651506 0x317448285331212 0x241c38088f318f2 0x12cc2db47b9876e))))) (q (q (q (q (w 0x123425485b68f7b 0x2a0c2dd89010d0e 0x241c38088f318f2 0x159454181591836) (w 0x175443387d90ae6 0x1c044798c790f72 0x1ee61db8909120e 0x14cc0b28b8d1145)) (q (w 0x44c3e689051506 0x136c2dc8a2d0262 0x16ec5e184cf09aa 0x17d42f9807d033a) (w 0xedc3dc85711802 0x1ee661f85ae876f 0x28b23e6ca4d03f5 0xeb23ecc4d509b6))) (q (q (w 0x111447a47e58d66 0x1a043ec87b8949b 0x27264e484628f73 0x2d9e36c836f0d89) (w 0x2e0e2fb811b0af1 0x184a5e6c4e10bed 0x42c0974c018ca2 0x2dfa61bc1990336)) (q (w 0x2c042314c438862 0x315e3408ab89603 0x2f121dbc3b711f9 0x196c6208b77063e) (w 0x13ac177848d16fe 0x19d436d86dd0836 0x1a04581870d0ce6 0x1ed446c4bc59202)))) (q (q (q (w 0x2e7416b4c5998be 0x19d427a82ef175a 0x2e76340870d0ce6 0x14cc482865b1459) (w 0x1041494c5d8a52 0x182a632c6390c6e 0x11444794c758b76 0x31ee48388a30e02)) (q (w 0x279c37e83b518c9 0x4f42d24c7d8c72 0x1a0c339455f8abe 0x14bc295884498ff) (w 0x167c28a851b0ab6 0x126624b84990abe 0x156e2ee85d90919 0x18da2ecc07b05ad))) (q (q (w 0x15cc2d748458caa 0x13d42468a83094e 0x2dca640c90109d6 0x1232641c637099e) (w 0x32162f285e38bc6 0x302e2ac8c0b0add 0x146c2de809f184d 0x14bc24b855f0932)) (q (w 0x10542ec44998a56 0xbd41598b7e8abf 0x1c3435386dd0dfa 0x17663408b030c9e) (w 0x18f25c1cb830be5 0x1ef42598655007a 0x24042758c81091a 0x32061cb8b7e984f))))))) (q (q (q (q (q (q (w 0x321e3448abd0e19 0x1bf436e83ef16fd 0x219c41d86410dee 0x182c2c185c50b82) (w 0x20ee47b88ff0c12 0x23d2644cbb50e19 0x182c5bb87e71066 0xc7c17a852916fe)) (q (w 0x1a9436e8c2f0836 0x2c0c327870d0d4e 0x2f12419c5bb0d02 0x157c33d4b9d973a) (w 0x1bf22afc5f7190e 0x6cc2fa4bc587da 0x1f0c24c8514985f 0x2e2224cc4970fa6))) (q (q (w 0x10c43864b8989d6 0x10b43854c8b8d12 0x7045414c8d8dba 0x309c2598c790bee) (w 0x23d42478ba511f6 0x2f9c43388f10c7a 0x1bf41f783e1055a 0x322c6468b7f0cae)) (q (w 0x30242ec89050a66 0x138424c45d9876e 0x1a045ce86730f42 0xedc45f88f711fe) (w 0x204c3f0883a973b 0x23fc54f84990f82 0x126629988bf11ee 0x23d44338ba511e1)))) (q (q (q (w 0x20ee5f383ef07c2 0x302424c84e11705 0x2e7448288fb120e 0x176448189070c26) (w 0xedc47e8c8b11f6 0x126410f8a4c8933 0x19e224cc8f311fa 0x2d44343870d081e)) (q (w 0x15cc1bc467989d6 0x2ffa45fc5f50832 0x31e433788bf0be2 0x1c14483870111e6) (w 0x1c342048674917f 0x1c04479855f117e 0x198437e83e1120e 0x300c5ac8679091a))) (q (q (w 0x322c6468b7f0932 0x176430983b71202 0x23f4483870111e6 0x176641d8b7e8933) (w 0x2f8a24cc49918f5 0x5143ee8b8d14da 0x23d4478821f13ba 0x24142998445089a)) (q (w 0x23ec1db85bb1066 0x86409b8b7a8cf3 0x17945c485e29067 0x2414299883310ce) (w 0x240c3098497173a 0x241c48088fb0cf2 0x2dd22f1c5bb076e 0x156c33ccb510d0e))))) (q (q (q (q (w 0xedc48085e31077 0x31ec38088f30932 0x1eea24cc90711fa 0x110438645e38e3e) (w 0xf8437e48bf8d12 0x1bf247fc65711e7 0x1a0432e86a70566 0x29360298198920b)) (q (w 0x2e7621f844116fd 0x133c64185a71785 0x1b2a5d2c9d10c22 0x5cc3454bc38aee) (w 0x2f8e17e870a82e7 0x17ca5f3c13503f5 0x156c3458bff8a0e 0x17740b94c038ae2))) (q (q (w 0x1762613c499076e 0x1a2c3858689072e 0x1be45d28903092e 0x23ec0b984db18ba) (w 0x1b4c47e8513184e 0x13920b9c499076e 0x8c23f855d0bc6 0x1464081859f00ca)) (q (w 0x1f7454a8a6d1352 0x176629986051732 0x2f1a2f1c08701dd 0x1a3c3844903843e) (w 0x2e961cb8c429733 0x15ac246868d0d15 0x1c2c17e8c80978f 0x1b4c5ac86fb0d16)))) (q (q (q (w 0x5ce1db849902e6 0x9b41dbc7a50e31 0x309e15b86648933 0x27d2621c4ad0c6d) (w 0x3244684c5d8b16 0x139c5c140c98126 0x31ee274848c91a3 0x16da640c2f305ad)) (q (w 0x2cfa4fcc4af13f2 0x2a0a59fc4850db6 0x27d2641c0b70162 0x17145f84c8f8b1a) (w 0x234624488d097e3 0x12322afc4ef0abd 0xd40cb4c119822 0x32225cc4b9007e))) (q (q (w 0x16345814c91833a 0x1f645a285e69927 0x323c5814c958d02 0x325e2a08545091a) (w 0x324263fc4e918fd 0x13bc4fa85f70ae6 0x17dc08d8c049923 0x2832602c4ef13ea)) (q (w 0x67408d859f0192 0x13bc4fa85f70ab2 0x2836092811e8193 0x1c824ebc9d70c0d) (w 0xeb264cc333066e 0x5140ff46b58d6a 0x221421e870a9937 0x327e2948a2c993b)))))) (q (q (q (q (q (w 0x111c22a8bb711e9 0x328601c8292976f 0x328e320831f0d31 0x23d2652c5710d85) (w 0x1162481c4451206 0x32760f88215193a 0x148a653c1190be9 0x7042fd4ca989e6)) (q (w 0x13a44de4cab8aee 0x18ac016849c937b 0x294c28386a4805b 0x2baa656c5410c9e) (w 0x13a45d84aeb8a82 0x2d142464bb18906 0x1aaa5a2c6810fb2 0x12242f34caf8566))) (q (q (w 0xe441ba4cb18906 0x2dde3298b769967 0x310265acaff08c9 0x10342fa4cb78d02) (w 0x1b5c2b5870b0d92 0x1b263d68818881b 0x1a5c65cc7e30c15 0x2b4e2478ad29977)) (q (w 0x32265ec4b10a4d 0x1f9c3ee875114da 0x301429488fd0c16 0x17d2064c17311f2) (w 0x15dc6174cbf8ada 0x16dc08b8bce9983 0x16445e74cc3895a 0x13cc16b4cc58b1a)))) (q (q (q (w 0x18dc26d89f6998f 0x2f065e0860a9993 0x332e244868d1835 0x195c666c3ef0df9) (w 0x1f7463a87bc999f 0x32445418749006e 0x15cc2fb852700ea 0x30144fa84ef0a52)) (q (w 0x5cc47c84ad11fa 0x16ec6048aba98eb 0x23f427780c91706 0x31d447d817311f2) (w 0x211625188449813 0x184c0b9855f11f1 0x142c246455f9812 0x31d635d8b029813))) (q (q (w 0x18a2648c11103cd 0xe2c375402d805a 0x157c2b889f499a3 0x23ea669c17311f2) (w 0x1a72064ccd30192 0x335629e8b4b0fc6 0x110a66bc4a50a49 0xf9c1f68ba505fa)) (q (w 0x1bec433870b173a 0x1714369868b16b2 0x32447d85bb1576 0x32647e855f19a6) (w 0x1a722afc1ab0415 0x301447c4abb8c86 0x323c64e4b9d82e6 0x24042468bb7147e))))) (q (q (q (q (w 0x52c2788a829203 0x6bc1058c710bee 0x240447a8459043e 0x8345ce85430a8e) (w 0x2f2c4338903176e 0x23f4064817311f2 0x6cc0918c069203 0x24045d78c8311ea)) (q (w 0x3245e58867041a 0x22140b988f911fa 0x230447e80c9175a 0x792064c0c911fa) (w 0x1b7437d4173886a 0x221609a8b7090cf 0x1c22460c6d90e15 0xfac37e48fd8db2))) (q (q (w 0x1c1c37886a49203 0x184436249038d1a 0x136c15b86689507 0x1426284808e973b) (w 0x2e9601e81170499 0xb1a5d6c4af0b6d 0x23125d7c7190eca 0x15dc2fd4bb78356)) (q (w 0x8a448a4bcb89de 0x301e1e98920980b 0x2452638c6110cf5 0x162c4fd4c9d8a66) (w 0x334e59a84af0b6e 0x31a25dbc1ad176d 0xc2a634c5d507a6 0x69c38f4cd98eda)))) (q (q (q (w 0xc9c38c4cdb834a 0x152c54c4cdd8642 0xc8419382589533 0x5400988c499bf) (w 0xf443904ce19232 0x33860078ce099c7 0x33962c8858b0d85 0x19ea673c21d1229)) (q (w 0x18446724ce98c26 0x33b6120819099d7 0x2472540ca8113b9 0x46c2f94cef968a) (w 0x10fc3854cf18bee 0x33d622588a499e7 0x8c410e8cf7921a 0x26d609b89b499f3))) (q (q (w 0x17b267dca970a2d 0x31222f5c5eb090a 0x246467045ed8d92 0x229410c89148d93) (w 0x10cc0d881e89893 0x3d415a805c99c3 0x190c477405d81e2 0x27a431648ef865a)) (q (w 0x4340f749e98dde 0xbe4386410d83d6 0xac414c4cfd85ea 0x34064e289de99ff) (w 0x1aa2681c4db0919 0xbec0474d0585ea 0x1b22683c1e703d2 0x1232684c3e307d2))))))))) (q (q (q (q (q (q (q (q (w 0x20643684d0b8946 0x13ec34b4819870a 0x1fe43e1852d0a2a 0x220227dc7f31016) (w 0x2dc2904d0d844e 0x2e942db4521895e 0x9bc4f94d0f8b5e 0x344631b863f0c82)) (q (w 0x15423bbc7770619 0x29842334d138a0a 0x45608a825094c3 0x1b2c361839506e9) (w 0x27964f285249a2b 0x16cc68bc4cf096d 0x15c43654d198b72 0x1b0c1ca86ca9a37))) (q (q (w 0xb7456c4d1d8ae2 0x34741ba86ca9a3f 0xf0c5304d1d8ae2 0x18fc158829294c3) (w 0x8942324d218c6e 0x162c2db4d238842 0x214a692c4af166a 0x15244294d278a86)) (q (w 0x34a6196832b1302 0x2b02571c1bd15c5 0x32043394d2b818a 0x136c31e4c818cf6) (w 0x21cc0af88649a5b 0x34c6256863e9a5f 0x19ea699c4a70919 0x9cc56c4d3589de)))) (q (q (q (w 0xcbc424427384f6 0x34e633e86769a6f 0x1c6269dcab31329 0xd8c1d54d3d8eca) (w 0x187c62189889a7f 0xcb45ed4c438c3a 0x2cc44f28b8497b7 0x1db418449e5895a)) (q (w 0x3506256863c8edb 0x350e26d84d10b6d 0x35163cc8a590755 0x345a1c8c391161d) (w 0x2c3e2dc85b30076 0x345e01c803b0c7d 0x34e26a3c1af0bed 0x440b64d49857e))) (q (q (w 0x115448a416d8016 0xb041618ad89a97 0x353613c897e95b3 0x17d26a7cb530919) (w 0x193c31c4d5197d6 0x35562518d2c9aa7 0x20ba6abc65b0d49 0x187c20886750d12)) (q (w 0x2d6437b8a27071e 0x101c38544118df6 0x1be26acc6d30d8a 0xdd4513826b1a06) (w 0x1b0c08e84111ab2 0x1c1a208c6d30d8a 0x10c43844d038d0e 0xe3c30f882f0d12))))) (q (q (q (q (w 0x1bec5ac86f7144e 0x356467284109ab3 0x1b14361811d1a06 0x141c33d44118da6) (w 0x2a44204d038cea 0x25c4274d598136 0x32ea6adcd59115a 0x353448a4cbb8a66)) (q (w 0x14cc67d860a9a9b 0x35760a285a099f7 0x24fc454821d1095 0x22b40d1888e9abf) (w 0x68c44c4d61924e 0x2a9a6b1c9331172 0x1a1433a4d65826a 0x35a60a28b709acf))) (q (q (w 0x146a6b5c5330a2d 0x35b64b38997092e 0x14cc6b7c32d1275 0x1efa6b8c6970d32) (w 0x125c54f87238e46 0x24ec05488a89ae7 0x4c00787ec9aeb 0x3c4644d779322)) (q (w 0x35e600a892f0026 0x22d400780130fb5 0x23326bdc8b5002a 0x250c0078013002a) (w 0x275e4eb86ec9afb 0x18fa6bfcae90969 0x125c49e4d818c22 0x184431c4d83928a)))) (q (q (q (w 0x361e3f9862a9b0b 0x19d25f1cbe30e0d 0x362e1648d898d12 0x363629a853d12cd) (w 0x145a6c7c08b01f1 0x1a043534d91952a 0x36562ba8d189b27 0x24426cbc6d30e11)) (q (w 0x14340484d99892e 0x5aa6cdc0ef01ee 0x11826cec5b3174e 0x1a7c2a74d9f9a8a) (w 0x35ea6d0c50b09ae 0x19da6d1c33f0676 0xb246b346858d0a 0x13d40db85f69acf))) (q (q (w 0x132400f80449b4b 0x154c2418554803f 0x155624485508aa7 0x369e05880b70fb5) (w 0x1a626d4c5330c11 0x36b61968dab8c86 0x18e431b84cd1559 0xd346bd465f8cbe)) (q (w 0x1540c94aad868e 0x167c53d85149b5f 0x119458d869a9b63 0x1f843d18ab71637) (w 0x11d26d9c60b0fce 0x2baa6dac2ad0556 0x840224cc5998a 0x35c30585190992)))))) (q (q (q (q (q (w 0x306458140218a6a 0x193c3534c198d02 0x34163478d049b6f 0x31026dcc68f0e19) (w 0x36ee3478db905ea 0x36f66dd8d13190d 0x331445785c31781 0x1c1c45e8aaf0d9a)) (q (w 0x22d42a085291822 0x36f435386411162 0xbd41308841044a 0x10ec45484411102) (w 0x33163478dbb0e1a 0x17cc2fa807d0389 0x21846dfcaab1b7b 0x2f042e185d5115e))) (q (q (w 0x1b3445e86a70c82 0x8a460887070b1a 0x33142a588b1091a 0xbd421d88811152) (w 0x36ec38684310882 0x331634788b50a52 0x36ee36e842d0e11 0x182a657c65d195d)) (q (w 0x307e3d08a45183e 0x307c232831f0d4d 0x106c21988810452 0x19742dd86810e1a) (w 0x307c22288a8983f 0x32346bd89051162 0x370638088ba983f 0x2d6460f88a70da6)))) (q (q (q (w 0x370e1cb870a983f 0x1a043844dc58dba 0x37166e286fa9b8f 0x307c6bd8dc98dba) (w 0x307c3788b02983f 0x8c452a860a9b97 0x16ec386841b1162 0x1a8c42088a90a52)) (q (w 0x28b418f8aad0696 0x118c1dd86f88d47 0x8bc30587e70f46 0x37361f586f894ab) (w 0x1c2c20d8a551152 0x123443088b10db6 0x1a8c353868d190a 0x135429485bb116a))) (q (q (w 0x372c60f8d7b145a 0x1c2c1cb86f88d47 0x1a8e6e586a30dba 0x17d252ac54d0919) (w 0x133c4e84c1f8372 0x1a1c6234dcb89b6 0x15ac5c94dcf89d2 0x128c6e78b93891a)) (q (w 0x329a6e7c611116a 0x114c16b4dd1823a 0x12ac2758b929ba7 0x184445a8dd10fb6) (w 0x13ac2464dd180fe 0x12ac2bb87da9bab 0x374436588431baa 0x374630888b500fe))))) (q (q (q (q (w 0x37562bb84f50fb5 0x146c524ca490619 0x3cc2228d59134e 0x4403b807306ea) (w 0x329c3ed4dd789c2 0xa2414288a31bae 0x1a2445c8d7b0556 0x1b0c36583950d02)) (q (w 0x134c574826f1baa 0x22b424784cd0956 0x18446e886751b9e 0x22d46e88d031726) (w 0x18446254ca78c22 0x329c62388b5176a 0x14c429685ec9ba3 0x29b455b881f0d2e))) (q (q (w 0x21842e4859f0fa2 0xae42ac858f032e 0x1b5c45c86690d86 0x2ed42bd8ceb0d02) (w 0x12d43208035007e 0x22d46e888af16e6 0x184435688b31156 0x22f46e788ad091e)) (q (w 0x14c66538c470cfa 0xc246ad831f01e5 0x14d4458457b861e 0x3cc4208d590a32) (w 0x35ec6288c649ba3 0x1dd43e18dd10556 0xb4c03888a30af6 0xbcc456848f00ee)))) (q (q (q (w 0x329c33d82bf188e 0x373c26984d1099a 0x18442988ae904de 0x1b2c08c85f880e3) (w 0x12ac03887db0aee 0x1c63088ca70a62 0x35ec3448a29151d 0x1044362836b1772)) (q (w 0x1c4298c6110da6 0x34846288d7a80e3 0xac400582d3059e 0x1c44e886110c7e) (w 0x1f6c14782d6859f 0x1b0c362811d06de 0xbcc6bd836f8db2 0x2744308863f0562))) (q (q (w 0xdba2bdc2cf00e2 0x1c4308863f04ce 0x20b43ed436f859e 0x341b88d208bf3) (w 0x2f0c2fcc63f0bf2 0x35ec16682cf0592 0x184431f82b106de 0x1aa2416c07113a2)) (q (w 0x14f44584a29998a 0xc244ea880b0d3a 0x345c0798841065e 0x20b426b84dd0fb6) (w 0x1b4c51488b90cd2 0xb3445185f90d8a 0x35ec17682f10592 0xafc167857b06de))))))) (q (q (q (q (q (q (w 0x18fc158826f0c82 0xb3e03889d10c22 0x1c842e7881b0da1 0x287437786eb064a) (w 0x296455b881f0d32 0x21841e483ab0f0e 0xc0c690803d032e 0x18fc13788b3113e)) (q (w 0xa3c6ea42f1914a 0xe3c1c982f11146 0x1b0c362835b06d6 0x35ec26e837f0db2) (w 0x22f445c86691992 0x22d429886810d12 0x18fc15886410d5a 0x19f433d807113a2))) (q (q (w 0x1c630882cf0cea 0x19a2167c4ef0a45 0x172443a42f189ae 0x17144c2436f8b86) (w 0x21ca1c7c36f10fe 0x21821c9c96d0baa 0x4741bd45318baa 0x25e21bdc3950d7e)) (q (w 0x2eaa2bdc38f0726 0x252a2e7c5af09a2 0x143c04745f98b86 0x7bc386806f0d87) (w 0x1c445d482d83d2 0x2eae1078be69147 0x139416387690f75 0x113422a88a68ed3)))) (q (q (q (w 0x210411888b09773 0x1b646794a15942a 0xd2c1a286c897cf 0x3316343870c994f) (w 0x373e2358919190a 0x24426e8c46b1989 0x12326eac91d0a66 0x375e48c846b1646)) (q (w 0x125c2ac89f51221 0x376648d89b50b42 0x375c26d84cf0c7a 0x2aa43a5826f0f9e) (w 0x1124478831f03fe 0x156c48981370b76 0x24646e889150432 0x112c4528dcf10d2))) (q (q (w 0x46456082509baf 0x1be40f483a30cca 0x1cc24685910b26 0x148c36484cf00ba) (w 0xd3c1a183490a4a 0x24c0548b5f1222 0x11bc23889191bae 0x229422488f108d6)) (q (w 0x164e6e88dcf0896 0x1d2c3e785bb1bb1 0x864222890b1702 0x112c4528913026e) (w 0x1bc6378870a9baf 0x1be431e8591166d 0x2aa41378dd70de2 0x245410c844911e2))))) (q (q (q (q (w 0x24642ad8913026e 0x242378c44b114a 0x148c02e8b3780e6 0x2d7c48883430a4a) (w 0x221c37880930152 0x11c418f8dd10b26 0x1124478846b08de 0x373c434844b114a)) (q (w 0x164e285870c80bb 0x164438546f188d6 0x2464378848d1b9f 0x176235805d09aa) (w 0x6740d181eb110d 0x20543a881fd0de3 0x87429e82f70d3a 0xc7c5af884706aa))) (q (q (w 0x329a6e8c343123a 0x1744334dd78dba 0x37443644dd988de 0x24546eb8dd91ba3) (w 0x1bec37e8641056e 0x11ac237847100ba 0x242c22588a50892 0x329c6e8405d888a)) (q (w 0x13242c187ae9ba3 0x18240148cdb0a06 0x7f406a80d71696 0x1cd4522830d16fa) (w 0x20544098a790ea2 0x2d7c423853d0d3a 0x230c4878dd10692 0x329c48e831f122e)))) (q (q (q (w 0x204378450391e2 0x1ccc39380d503fa 0x1cd6380891e8de3 0x1a6c15f867d151e) (w 0x1bc43ba88130616 0x23c45af88470a7a 0xd0c1a486c88de3 0x1bc4321891a96bf)) (q (w 0x329c48e831f0a06 0x11ac238891516be 0x17449084451216 0x339c224844b114a) (w 0x2d7c423844b114a 0x140e093819a80bb 0x1c7a378c0a91221 0x1b7c6794b5f813a))) (q (q (w 0x1b6439a4b7d891a 0x1114485846b0e16 0x1b7c246405d80ba 0x1c34285870b194f) (w 0x1c2c2858a3099cf 0x140a518c4d50e1a 0x23126e8cc8507ce 0x1c326ebc14b02a2)) (q (w 0x376628780890886 0x376e24184890bd1 0x172039c0730a11 0x2f4641405d888e) (w 0xf761ee8d088a13 0xe4a50aca151abd 0xa8400f436f86de 0xa8605d8da6803f)))))) (q (q (q (q (q (w 0x1c1a1c9c1531bad 0x544174c838dae 0x20663598818905f 0x2cfa684c5451aad) (w 0x1714419448b8916 0x2cfe1358dd09067 0x3762139c24504e5 0x8bc634408b8116)) (q (w 0x14d404d851898d3 0x24bc6bc4d5f892e 0x307601b8c1c9af3 0x369e005800d0389) (w 0x33fa6e8c4ef0bed 0x18b2020c0410c6a 0x18843534635892e 0x1b4c37c4cff8c3e))) (q (q (w 0x3766111888a9baf 0x377631c8ae90cd1 0xb5a6efc43b0ef5 0x378633a867300fe) (w 0x311c03f82ed05ad 0x11cc3844de3951e 0x319e633864a9bcb 0x257a6f3c39f0df1)) (q (w 0x22f26f4c8530a6e 0x190c4d04deb8c86 0x5440e4ded9332 0x26564ca800f0026) (w 0x1c526bfcd7f0c7d 0x28a26f7c00b09e6 0x16342d94a298d1e 0x37ce089816a9be3)))) (q (q (q (w 0x2f72287c50f0121 0x200c06b4bdd8d02 0x4c00a82529007 0x9326fac61d001e) (w 0x1d4c3ca4df7802a 0x37e632186ea8f2b 0x2e9a65ec0c71979 0x67c38f4dfb8ae2)) (q (w 0x6e42fb4dfd8342 0x135c26a86fc9bff 0x380e27c87ac9c03 0x1f6a702c32f1081) (w 0x125c4564e078226 0x40e24b81029c13 0xf242e4813913e5 0x38361b183ac9c17))) (q (q (w 0x1be46e683e51be9 0x16640b28d2e9b9b 0x5740b188649a5f 0x54007824e82bb) (w 0x4c00788d482c7 0x2442707c963002a 0x1a9a708c96504f2 0x1aaa709c6f90e0a)) (q (w 0x197470ac6fd1462 0x385270bc2650696 0x1c3270ac6e31a76 0x1c2c36d848d0d1a) (w 0x1b8c69d8e150cb6 0x1c2435086f89c2b 0x26de4db830c8d43 0x3192350c6a11c29))))) (q (q (q (q (w 0x93c57c4e198c9e 0x54009800f1c37 0x188c36e8e1d9bea 0x38541a28e170d42) (w 0x2dfe2248b7e8d43 0x10a470ac7011af1 0x37d44178a8d1aee 0x10ec3718d3b002a)) (q (w 0x384a69dc6a1086e 0x34ec1a586a10cba 0x19365f9864c8d43 0x386a5f9c54b0919) (w 0x1a841f283eb1bea 0xfd416b8af89a77 0x1a841f283eb1bea 0x10a43844e138606))) (q (q (w 0x3c3118e13125e 0x1a841f583e51a76 0x37946c94d3b8d02 0x34ec00986230c3e) (w 0x1a841f283eb0d02 0x187c23986a69a77 0xfac3408d3b002a 0x188c38486a107ca)) (q (w 0xf943408d3b002a 0xf945bf86a107d6 0x2e62239c6a107d6 0xd1435086a70de6) (w 0x11ce34084730876 0x21ca350c09b12d1 0x2cf2379c145026a 0x3c46e4b3d84f2)))) (q (q (q (w 0x24a25bfc013002a 0x2e6643588a7026e 0x1bcc43481371225 0x34ee00980168de7) (w 0x1faa5bfc97d16fd 0x26240098015001e 0x35de00a8d769313 0x266a6f2c2791551)) (q (w 0x1aaa709c92104f2 0x15c42fa4e178a92 0x133426a89a29c3f 0x36a405489e29c43) (w 0x388e054851a93c7 0x5141d74e25892e 0xc240318d1e9c4f 0x68c5d54e29861a))) (q (q (w 0xcb457e8dac9c57 0x1bac357862a95fb 0x18ac3668b428d5f 0x292c59786eb1436) (w 0xb346c44b43938a 0x1fde3fb862a9c5b 0x1192717c2bf0611 0x85c2314e31865a)) (q (w 0xd841d84e338786 0x240271bc1011c6b 0x2a44af49018cae 0x38ee0548aa89c73) (w 0x38f61958097154d 0x16a3bfc77f1035 0x1bda06fc4d901be 0x251a40dc6230c3e)))))))) (q (q (q (q (q (q (q (w 0xd4a593cb27134e 0xfbc7074e3f8566 0x2c2c5ed4e4187ce 0x125c28c4b0b8786) (w 0x1a041a786a89c87 0xbfc17c80f49c8b 0x392604b88ae9c8f 0x30ea725c4ef12b9)) (q (w 0xf4c61d4e4d8f46 0x1c0420f84989c9f 0x39465de86088933 0x19ea729c063058d) (w 0x394c1864e5589ea 0x17445ca4e538612 0x2efe1478bbe972b 0xc24185802504fd))) (q (q (w 0x396617089a49caf 0x282420f841d19c5 0x1c82671c32d08ca 0x22ba72dc3c7077e) (w 0x24c1674e5d8152 0x39866788a409cbf 0x395a731cae90919 0x2572732c7190ebe)) (q (w 0x399e294853316aa 0x257442880bd059d 0x39a629485330a7a 0xb3c05b80b104a5) (w 0x14cc29e895d10a2 0x396472b4e6b8a52 0x1ebc3d68763100a 0x191c32285cb0a02)))) (q (q (q (w 0x1a7434d860b0c12 0x1e7c3d08ab7148a 0x12740a98e5c8c8f 0x201667882528ec7) (w 0x395e13f8001058d 0x2b0272cc5771625 0x140433f4ac1816e 0x39762778cf08cff)) (q (w 0x3da68bcd171afd 0x13bc5d44e6d846e 0x39c60588ca89cdf 0x1be2739c1a70e25) (w 0x13a433b46f98c9e 0x19da73bc6831ceb 0x39ee3418e7989d6 0x1c4a73ec21f12d9))) (q (q (w 0xafc18e4e7f8282 0x1dea740c09304de 0x25d2741c43f0882 0x29f419c8dd70cba) (w 0x24f423184650776 0x3a1e3298d929d0b 0x160c2e885010c01 0x25e43048b4b0d36)) (q (w 0x375c55b8a450a7a 0xacc3cf87a112ea 0x3a0c232833f056e 0x71c4b7894f0836) (w 0x23043bd4e89863e 0x3a3619d833f1d17 0x1e7c55b8b190d35 0x3a3e369870a9633))))) (q (q (q (q (w 0x14f458c846714fa 0xc7c7448e8d12ea 0x1b3456d4e8d927a 0x1a9c4bc8a7d15b7) (w 0x1c32748c68b0e0e 0xfc0b74e938d02 0x6640cd81230c7a 0x297432185bb12e6)) (q (w 0x14f44b64e958dd6 0x1b944ee896c9d2f 0x291474a8e970d3a 0x1e7c3d089c5156e) (w 0x25e453e8e850f3a 0xad44ba8dd710a2 0xadc159833d0556 0x24f420d8e83067e))) (q (q (w 0x25b2372c31f115e 0xd04742c8511d1a 0x2adc74b869a9d1b 0x119c19e879f10a2) (w 0x19f417c8a7d0ef6 0x1c2c38686d30db2 0x3a344ba893d063e 0x2a0c4b946e58dca)) (q (w 0x2adc73486970c86 0x25e453e84630f3e 0x18445744a83927a 0x1a5a746c973050a) (w 0x1bac4128ab71cd2 0x1a1c2468e8d0c86 0x3a364b6867d12e2 0x2a3c7348e5112e5)))) (q (q (q (w 0x1e7c3d08ab7148a 0x118c17785d10b96 0x25e453e844314ba 0x1b3436986d90e0a) (w 0x2244210896f129e 0x39464b6893d1252 0x29f474686890ef5 0x1b4c36b86d912f2)) (q (w 0x39a6385870d0d9a 0x3a0c19e8e8910a1 0x2b7c4bc4e8992da 0x20e2746c6cd0da6) (w 0x25e456f882907f2 0x21cc48986cd0da6 0x10040fd483992da 0xfe45394e958e92))) (q (q (w 0x3a5e0fd8a738e96 0x25b471589b11875 0x3a1274cc4210786 0x642372c6e5046e) (w 0x75c0ed8059055a 0x17dc2b5848d063a 0x4c404986870cda 0x19ac60681fb03fa)) (q (w 0x25c423187990e92 0x1b143838e830836 0xa146c24e858d8e 0x25d4320864312e6) (w 0x1e744e28e910dd6 0x1b4c382897908c6 0x22bc49e8e850d9a 0x3212742ce830836)))))) (q (q (q (q (q (w 0x1bec74dc68b0d0e 0x3a141dd8a7d0da6 0x3a4c4ba4e8592e2 0x3a14734ce691d3b) (w 0x3a0c74546e58dca 0x1b1433587069d07 0x27140fd8c0d1d1a 0x25b43cc879d0e92)) (q (w 0x20e641c870a9d0b 0x1bcc7428e330836 0x22bc48988730786 0x1b9649e86e51252) (w 0x15dc4ba8e6b0d35 0x1b1c33e8ab71832 0x1b646278b150f3e 0x25b4734844308ca))) (q (q (w 0x24a4448893d0842 0x1b9418f8cfd1d0b 0x141c4df895c9d17 0x19042dd8c851976) (w 0xce46eb86fb10a2 0xe5c58189751506 0x19f417e84431d0a 0x39a44b689710e0e)) (q (w 0x24a4448893d0842 0x118c4e38e90937f 0x39443828a7d12ea 0x108473489bf0da6) (w 0x3a2c4948891127a 0x3a6443949bf8dca 0x24a43728891137e 0x1b96457893d1226)))) (q (q (q (w 0x36da4dfc70112ed 0x26fc49449c78d02 0x394613783aa9507 0x39a2742c6e51505) (w 0x39a64df893d1d12 0x74c0e885870241 0x1d9c162825705be 0x18c389871d0e72)) (q (w 0x2e040fe813b0282 0x39a444881a3080a 0x1e6c3a4878f0e8e 0x235c4a784650f32) (w 0x22bc49e83031226 0x4861ad831f02e2 0x3a0c1318cc106e9 0x7467428a83117e))) (q (q (w 0x7f450d8e810809 0x1e643a48a590f1e 0x244c4bc8a7d08c6 0x2ce20e9c1a3127a) (w 0x1b4c345870b05fa 0x74444889bf03a6 0x3a14090835b115e 0x8dc36141219252)) (q (w 0xe540f481ed0e22 0x4408c810f04ce 0x1b0a0e8c37d06ee 0x7a40f6823705fe) (w 0x34540088119021e 0x1c2c38686bd06f6 0x106c210889103a2 0x24f44948e850242))))) (q (q (q (q (w 0xd8c3728976821f 0x486489892906b6 0x244c37983c31619 0x20e20e8c8af10e6) (w 0x21cc1e188af0de6 0x24f40e8841b1226 0x43e4948121021e 0x26fa090c28f0639)) (q (w 0x22bc73e8929021e 0x1b34581410f927a 0x112422b810e83a3 0x25dc3448d96821f) (w 0x6f42fb41d38e02 0x18ba1b1c4ef1902 0x1cec0a4802b04da 0xd741b08cdd0f4a))) (q (q (w 0x9e41d583af1a7e 0x1af61a78e1686ef 0x31c4640807b0bed 0x1b9608786110d87) (w 0x1ce61e382710755 0x1c6413682a50c55 0x28c38f87130fe2 0x9e4184830f013a)) (q (w 0x1e6e0d28e728e8f 0x18aa41cc13b1cfd 0xc841844b3984da 0xd741b083ff0e8e) (w 0x275452c87f31436 0x87c23187010f32 0x74456f474784f2 0xc24196837712ea)))) (q (q (q (w 0x275452c87f3138a 0x1d1c13c87990f3a 0x25bc46b896d129e 0x31045a88d4e86ef) (w 0x25d44488681035e 0x118c18f832d0452 0x286a69fc97108c2 0x1e641bb8a5907fe)) (q (w 0x22bc38089771a7e 0x253c4bc8a7d0e8e 0x24f44b688d712de 0x11621bbc91304f2) (w 0x196c6c94747821e 0xc7c1968975178e 0xeec6eb465b92e2 0x1e643158d3f0c82))) (q (q (w 0xc243b889d5165e 0xffc36387470cb6 0x244c13c896d06b6 0x25dc208860d0da6) (w 0x23ec49e83770e02 0x1a2a32dc929021e 0xcb44ba8bc78d02 0x2a1c74d88729cd3)) (q (w 0x39a46cf83bb0786 0xddc38089770cb6 0x244c494897104f2 0xdde49e810f11f6) (w 0x3374011873b0291 0xc2418783af15be 0x1e744ea8a59138a 0x1b340f88d3f0f32))))))) (q (q (q (q (q (q (w 0xd841ff86c50e8e 0x235c4b7835b06ba 0x25b408788fb1226 0x1c044bb89730c22) (w 0x24f41bb897914fa 0x87c457465b9252 0x286a39dc4631a7e 0x1e6452c89130cb6)) (q (w 0x25e438089770e76 0x23ec4b6893d14fa 0x2e4a32dc929021e 0x196c39dc26f15d2) (w 0x1c044bb86111712 0xddc4b9892912e2 0x1d1e30884108cb7 0x25cc32d870112ee))) (q (q (w 0x286a1bbc92906ee 0xd6613c8dad06b2 0x2ba413787851435 0xcb41ac89730c22) (w 0x1a043438975091a 0x1c2c38686d70cfa 0x1c041fc83fb12ee 0x23ec489897112f2)) (q (w 0x24a41bb841b021e 0x1b4c4bb4359927a 0xd6432dc7010e16 0xd6649483770836) (w 0x7e41bbc44b115d 0x2e4e21b8dde8f0b 0x25d269fc83906ed 0x320c5f94d9f8d32)))) (q (q (q (w 0x214434086a91882 0x25c4192832312ea 0x2741bb4323863e 0x25d43408aae97e7) (w 0x2fcc56b829d0652 0xc24011831f0646 0x25c44b7894f061e 0x377e13c862511ae)) (q (w 0x190c4ba834b1b25 0xac4734e698c82 0x239e315862d04da 0x2e4c3bd868111f9) (w 0x39a63218e6912ea 0x172c3f488170da1 0x18ac37586ef04da 0x25d41a28d92902f))) (q (q (w 0x39a632086431cd2 0x39ce4e28b2f102d 0x377e13c8ddf075d 0x29644f8881f102d) (w 0x39cc3b88ddf0f0e 0xd7413c897712f2 0x2b5c05183769bbf 0xc3c1848bf30646)) (q (w 0xf1c46b896f129e 0xd8c4574e7392f2 0x9c24d820112ba 0x2fcc10083768937) (w 0x9b43f7849b0e3a 0x1c9c315862d0c1a 0x39cc3b88775165e 0xd8413c88d7129e))))) (q (q (q (q (w 0xffc6ef83a70802 0xd6438089771cd2 0x24a408788fb12da 0xdda6efc91312f2) (w 0x1014187802719b6 0x1b12013c8d7129e 0x253c47380fb06ea 0x18ac306897711ae)) (q (w 0x43c47d891304f2 0x126c084871c9ce7 0x9c16184031ce6 0x1fbc3f887c90ac2) (w 0x1b342e5837f071a 0x1bbc40b860d04da 0x207c315862d0dd6 0x1dcc4f887270f22))) (q (q (w 0x1e1c3c4878314b2 0x25b446b894f0756 0x43c47d891304f2 0x24a438089771cd2) (w 0x9e6ef835912f2 0x1ca41d887850809 0x9b431587fb0f16 0xc241918e5b0fe2)) (q (w 0x25dc46b896f061e 0x1cf40a4410984f2 0x9b447387ef034e 0x18ac3168e370056) (w 0x292c59784050762 0x4243b787710f22 0xf2413c88d7129e 0x1e2c69f83b08057)))) (q (q (q (w 0x1fc4136862b0ff6 0xb0c1608e5b0e32 0x9c1df83c70056 0x253c13c8e691bbe) (w 0x23ec48988d712de 0x25dc4bc8359021e 0x25d2013c9290e02 0xa741948c650ca2)) (q (w 0x8c56b402b91f6 0x25bc4a783af17e6 0x8f407b410991ae 0xcbc26984cd10a2) (w 0x1904324887313a2 0x296440f86eb15be 0xac39088010212 0xc24049831f0646))) (q (q (w 0x23ec46b896f061e 0x244c1ae89730c22 0x8e4097402b897a 0x134c1f48199032e) (w 0x21cc09889d118ca 0x1bac56f83af0c82 0xac3b889c51496 0x372c1ad8c4f1226)) (q (w 0x25c43088b89091a 0x128c4ae402b92e6 0x23ec00c80a71a42 0x2847258c808213) (w 0xc8c0848ad700be 0x25bc4a7830f0612 0x23ec489892911ae 0xd6c421848d021e)))))) (q (q (q (q (q (w 0x4264b886111712 0x2a44ae84ef0dc9 0x4243ba87270402 0x15dc01583c7074e) (w 0x1b1436588430d9a 0x244c1ad840107fe 0x18444b6810f11f6 0x25dc4b9844b115e)) (q (w 0xae1ac89290e02 0x2a44ae84ef0d85 0x1c62084c61111f6 0x8041d58839077e) (w 0x35ac3e287510f16 0x13bc4ba895d0652 0x100c6388af909c2 0xc3c19182bf0586))) (q (q (w 0x235c4b7894f061a 0x1c044bb861112da 0x19f404082ea8293 0x8e4191870d03d6) (w 0x1e6c4488719087a 0x253c202819d0346 0x4ec56c88d712de 0xec41df81410de6)) (q (w 0x1e4452587390756 0x5243b7877113aa 0x235c4b7894f0056 0x4244bc88fb1226) (w 0x25cc1ac844b115e 0x24a43808977004e 0x18445c4873b021e 0x1c044bb802712e6)))) (q (q (q (w 0x1c72013c92912e2 0x1dea015c0a3013a 0xf941f58b9303a6 0x123462e895c8103) (w 0x19f4343880b171e 0x136c315868b0fe6 0x2045438dd70c82 0x1d1c306897304f2)) (q (w 0x25d438089770822 0x24a44b8802708e6 0x25b408788fb1226 0xb04184402786b2) (w 0x2ce20e9c2e30103 0x1c2a175c6ad1cd2 0xe3624683238dae 0x367a1bbc13b06ed))) (q (q (w 0x74c4ea880b1d26 0x74e20d82e305ce 0x27c440f8cd1102d 0xe9e1d5878714b2) (w 0x2fcc1bb80230e39 0x29e43c5830f0762 0x9643f882eb0ff6 0xe9c1df83c71cb6)) (q (w 0x253c13c8e6903a6 0x25dc48988d712de 0x11d41a48e828047 0x22441d583bb117e) (w 0x87410a8a4b10a2 0x5245118771041a 0x25dc1fc841b12da 0x2ba41c641498e02))))) (q (q (q (q (w 0x22bc084814904de 0x25cc308844b1712 0x23ec48989710046 0x106c1ac896d021e) (w 0x25dc01383fb07f2 0x25e2011c9290e02 0x1c044bb80231d1e 0x8e49480270836)) (q (w 0x398a013c6810d51 0x22ba084c6110dae 0x20e438c410f8de6 0x74e505830a8293) (w 0x1dea175c6111afd 0x29521acc3db07c2 0xd1c3bd43778a96 0xe5c384438d869a))) (q (q (w 0x316c60843a78736 0x126e0a68a4087cb 0x2a1c6eb84db184d 0x8c22988fa8ac3) (w 0x1dec17a8db88c93 0xe9e34083a70566 0x1e744e281d10dd5 0x1904386841b08c6)) (q (w 0x25e434083a71b26 0x13bc55e43a78776 0x14cc384877b12ba 0x19f436683d907be) (w 0x2bf4375857b0d3a 0x8c4b988ef0c86 0x1e744e2832d12f2 0x25d4504879f156e)))) (w 0x1b0e1dd896d074e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(15,1188999232510689289),(16,3925385817382702699704222881551757502893400078),(17,117660227911766),(19,16174940336),(21,122406174417886809864421391),(22,886463599420017561080559157320),(32,128106460790951),(43,954875282531164297),(46,12953460790),(56,133606166216734),(57,111611974123661),(59,15167774859),(64,11142099159290017587238),(69,7564029863616033464461),(100,1425454),(101,6420237140058287759494),(111,941344690694856838),(129,465561775529117575319551556915063255744546),(132,9039999097836026822822),(134,846764701413171340),(135,7896026205551489368087),(138,98416425255046),(144,8523188491806907154567),(164,16616688722534411402086030355577626634),(174,6752224486891466080280),(177,8412526040113959207050),(182,963870386017198219),(185,58337349238422802915295372),(232,1974389),(233,1292559484488859662),(294,91819019944070),(295,94018043199622),(296,98416089710726),(297,124804368777350),(300,14905419600110310195234),(301,92918531571846),(302,95117554827398),(303,99515601338502),(310,23757471843),(313,2089335797133173826439968242941962),(318,10846928735012546469894),(319,10847144912192706764806),(326,1044962120432017583),(329,819750800968704134),(330,1035927981531660455),(331,1035923583082487942),(332,1035927981128999046),(333,1035927981531652230),(336,932325396946477086),(354,1342097980676988938),(355,1342104577746755594),(359,13960339598),(363,837765199746654346),(372,18112759891526742782501742838389424141),(373,8966158068998334627974),(376,1117024664621293736),(401,16309199036),(427,1080969475564880016),(428,9187442420744721891414),(433,1017927327722881183),(435,11289920813158069854226),(436,11289920815357093109778),(439,117657945710681),(442,837769598330101906),(443,1085492868750647441),(444,1089971177462849682),(445,134704335896755),(446,1089973376620322962),(454,8892294512816187121750),(455,136349643120727),(456,1482931),(457,716156463526002742),(467,74962293110622567690412064),(475,13097638680886774136866),(491,2434136757675242939008448914014232),(494,869296444452053046),(498,9187564045975227744456),(518,133605831123131),(520,136905506963638),(523,1121530463808970968),(569,16712081601),(576,14794739153262386675778),(581,1121528264047395029),(588,247617931169462998650493141026),(589,64684283546847403920375894),(590,12027664488512367419398),(591,12027736550504451858438),(592,972895730905194646),(604,569517707961641409315949715604),(626,181424519471114),(637,13245271208861257801798),(641,65288783476248604570755208),(644,932325396946477102),(647,1067447680156934282),(656,7933036814230610911367),(664,5829855740962542395422),(671,2028478670243140771177216585777168),(681,131955422773392),(682,959381633421082768),(685,1121521666105204940),(687,5903674262249538740366),(688,9187573055373639614641),(689,1522279351851835410),(695,10551929453568162258970),(701,136353804386393),(713,14027432124),(728,972895731307823254),(743,8597218685024632193230),(748,18943791092408439989870880025708347426),(753,53199119357155448965939336),(757,136354006220952),(758,62476170255734852596722090179832643650),(764,9150449805020680085568),(768,30226576963107594317611036),(775,15838961803),(777,16242229475),(778,3579064710499651502097),(794,13208337187767973437478),(797,8560329705973257461929),(803,29324744176191660924783874002538035527552736813088),(804,117660227125294),(805,13282196222757367775272),(806,2434166482744992868098160277864488),(812,1040442028130115750),(813,1121513967576596539),(815,1085494518957547689),(817,1117024664621465800),(818,1080992019110232232),(819,74962293209726508034818248),(820,1117024664621220008),(828,1679547),(831,32946918352194336587268140),(834,132504708554922),(837,16712098028),(848,8929151935873978343439),(849,1121528809910419486),(855,931039112868091513011654033446),(856,118211593429015),(858,93696068076206599713513494),(862,1085495067438227601),(865,5030607098808079911456667142053920),(868,819754099772031030),(871,13872496542212319518776),(872,1675403390463148084),(880,1117027414004367540),(888,7600878243190485016591),(889,963870386016215063),(892,1121530463808970936),(897,26106282042),(905,14351864145614343323654),(906,8486466158039661658246),(907,14499438098204019736582),(908,14315123789751604543522),(909,2312442300355490579888528234397714),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,1508763056686546982),(914,3023169),(915,3514655),(918,3350793),(920,3481873),(921,3514641),(922,133053121257526),(923,14499591230488700059682),(927,3449113),(928,3547417),(930,3350811),(931,136905507004598),(932,3383583),(935,2810177),(936,3547423),(937,14794739135668052885538),(938,26576044090),(939,32946918275615548856664098),(940,26844479546),(941,27112915002),(942,13892796555),(943,3186983),(945,443763767025850815616240533607492740046854),(946,3186987),(948,2804242901064694980618),(949,27381350458),(950,1445681871819456550),(953,3481903),(955,34155991687194967395319822),(956,3186995),(957,963869287847886934),(959,3055923),(960,2892087),(965,3547447),(967,3383611),(969,13872496542762075086873),(970,11695686131284848214050),(971,80273610948675),(973,117570471193471488694116358),(977,3547457),(978,3187043),(979,2028448957264014187361744988487686),(980,14647165200672710262850),(981,3187015),(982,14942313105852063088706),(983,15052993570294320398402),(984,3252579),(986,3187019),(988,132505581273289),(990,1040450275608019079),(992,3481935),(993,3514703),(995,1292586425275514912),(998,29319845686869884500394006),(999,3449175),(1001,3514711),(1004,16175014089),(1005,711649014735487006),(1009,3023201),(1010,11437508310082001494038),(1012,3285347),(1013,1035908187906162790),(1014,1089951383434608754),(1017,3383655),(1018,2941263),(1019,1400676665629884454),(1025,111526358554691710335696904),(1026,124808126873734),(1028,1080944184179867760),(1031,13208413754460270772294),(1032,702641815480746012),(1036,222109201236019),(1037,16711983320),(1038,1116972981198831736),(1040,1896081971361808440),(1041,3579060201952221806617),(1045,299616552525258930575983132742),(1046,6936750478822166659216),(1047,1026919683100868776),(1048,11806208973589243494429),(1049,3579060207452397232153),(1050,1445717610041311280),(1051,11326598117525976858630),(1052,117570471175457090184601610),(1053,1121521666105204923),(1057,133605831123122),(1058,1121523315976560841),(1074,684627416971264024),(1075,136903694680245),(1089,24181431311140196295327758),(1090,16926990841650492131713038),(1104,23879015370781403396653070),(1105,127004197142558),(1119,1417373),(1120,16308994229),(1122,819735405792378934),(1124,837749804301860922),(1126,864771402066083904),(1128,133055269953741),(1130,927821796849270862),(1132,14315123807345938333762),(1134,80273610948704),(1135,7822338331537795268742),(1137,1040432130444902538),(1141,1445722007819452472),(1143,299615645461891771489036132384),(1145,1121523865061089449),(1150,133606502006965),(1151,1121523315305275561),(1152,1121523315305357481),(1153,1121528812930728141),(1154,136905372663977),(1220,1035926881885814886),(1226,1116991675178483832),(1233,133605160050886),(1234,200118431744044),(1235,864786795631353905),(1236,12322934001327489499206),(1237,1026940026280878283),(1238,113813011112078),(1239,11142049619144025038865),(1240,2629919),(1241,1445673074652561430),(1242,26599578080260235488075790),(1243,1616818657659502606),(1244,1117019159009239136),(1245,1116998272918749241),(1246,113813211979918),(1247,133055268962363),(1248,2941215),(1249,1292568830941724704),(1250,3449209),(1251,136905372786864),(1252,36574286156377732552261664),(1253,36574286156377732283760672),(1254,3088753),(1255,1117012018828288152),(1256,133606233923782),(1257,1026940026482163865),(1258,3383599),(1259,36574286124867380446691360),(1260,299615645461932312132019552281),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1263,13872496542763753201752),(1264,2892063),(1265,279803768724178316658479456278),(1266,8523422700980246069390),(1267,1121523315976634537),(1268,36573843430029008950460454),(1269,36574286196931022469922886),(1270,8855148803293056737310),(1271,2028448957264014187371642338213922),(1272,3481959),(1273,36573843362457421347078166),(1274,1720527),(1275,74962256293719262832951494),(1276,972895730972352647),(1277,8412692695292820635790),(1278,3023183),(1279,1026937277300465809),(1280,11142297321521979711530),(1281,1103515515207966922),(1282,134706483790026),(1283,3023151),(1284,11806425149669892284448),(1285,2482463),(1286,64383048328715367900954771),(1287,8855139778499468304443),(1288,12987016787981636935697),(1289,8412683683694915035271),(1290,105563720646689),(1291,1020099166546597742856454406176),(1292,1094477525801844870),(1293,11437526296992653131814),(1294,13577348635934796931113),(1295,118211527385238),(1296,1364608281359892494),(1298,10551974489564368805902),(1299,837771247731761298),(1300,1085464278830661662),(1301,2629947),(1302,16175136976),(1303,16174891178),(1304,125358889902268),(1305,29319698112917294823981070),(1306,1121523864993988761),(1307,136905506832562),(1308,16175087818),(1309,19647258394216945615552526),(1310,103914385440826),(1311,12952387614),(1313,55314591967526261657600136),(1314,3514721),(1315,2892097),(1316,1508732266602610702),(1317,3449143),(1318,65288783422205408773849233),(1319,7637726759670443630735),(1320,86322065752122),(1321,1040449725382910154),(1323,1445681871819423758),(1324,3383607),(1325,36574286156372784414244886),(1326,36574286084320138514333728),(1327,2629943),(1328,19647073926779507122053142),(1329,2810167),(1330,1292563883072208918),(1331,229),(1332,2810143),(1333,26599578080260235488083990),(1334,3383639),(1335,3088727),(1336,1292563883072307222),(1337,10588705850325903794198),(1338,1292563332980850710),(1339,7896026205551691227270),(1340,3547439),(1341,2810191),(1342,9150548936445525671993),(1343,1117010367546597430),(1344,12654903332112488210463),(1345,133055269781590),(1346,1876156),(1347,136905506881720),(1348,118761685434515),(1349,7084265876919165763648),(1350,136905506963634),(1351,133606502359210),(1352,19647258394225192422604814),(1353,9150301218122102784120),(1354,3383631),(1355,2892111),(1356,132504909906065),(1357,136905507012824),(1358,2744607),(1359,100949475365906288218857546),(1360,8486340029205837258813),(1361,8929061886975671803965),(1362,13208413754460270542886),(1363,19647110820264355939139598),(1364,14508844000472858901004302),(1365,118211795427475),(1366,8892141388778314014750),(1367,74962293209726508034556072),(1368,8486340030308973068315),(1369,16711983288),(1370,132505715417264),(1371,3481969),(1372,596758433233301074223644999712),(1373,13577348635934461657136),(1374,13557538989),(1375,131955691233424),(1376,1040445877024596103),(1377,11806208971939372072977),(1378,6494024117452704669832),(1379,1116998273120780461),(1380,7084382987553988771984),(1381,1026938926702100680),(1382,968387732895285383),(1383,65289669010057027776749704),(1384,1720525),(1385,113808983597127),(1386,1400645325454360590),(1387,16616688732438838669006218255830958086),(1389,1693488165703065656),(1390,6862832853051513225232),(1391,13872496542762679066649),(1392,19647258394225192691040270),(1393,87421577379936),(1394,1441255788969918496),(1395,1116976274834137143),(1396,127008761258150),(1397,1085492868750647503),(1398,13208332681418425950255),(1399,1103514963975757970),(1400,15167873163),(1401,13893157006),(1402,8892393606303452627088),(1403,13577312602189237444625),(1404,16175087786),(1405,958573),(1406,299615645646426766220542205984),(1407,1998909),(1408,1441216206551318560),(1409,1999089),(1410,7084261359569871495198),(1411,118211057508499),(1412,1117027414004408500),(1413,279794095952431733781381193750),(1414,19647258430258388293386262),(1415,8486470663288824971407),(1416,1540213),(1417,14094393491),(1418,1933493),(1419,58336906516558436010918024),(1420,1445758842062897200),(1421,111232981829703800906448928),(1422,1085497268072218825),(1423,34156139261147557071765518),(1424,14094557338),(1425,16711852220),(1426,1080959577744744497),(1427,8855301942176215605295),(1428,3023191),(1429,9150449786876590481433),(1430,133605092835482),(1431,3449191),(1432,1040449725315760270),(1433,7084401006900703273116),(1434,968389382498336903),(1435,918845935957803149),(1437,13872496542762007986201),(1438,31435871654542306642878486),(1439,75263159357832243644145800),(1440,1049464071731683532),(1441,8539496118570289373311757392994342),(1442,132506453745868),(1443,977398780709625990),(1444,29319845722916825340444701),(1445,12987016787981636993041),(1446,29319698112943136233275424),(1447,133605160050838),(1448,1679514),(1449,16309199002),(1450,13960339654),(1451,1121530462063894697),(1452,136905573990569),(1453,118211594494102),(1454,6715263390866586460175),(1455,1012654901145611788608533028870),(1456,1080982122229792827),(1457,1292581477406097430),(1458,26599578134303431016529942),(1459,133605830910133),(1460,16309215434),(1461,10551929440923711389721),(1462,127007620407462),(1463,134156727935186),(1464,16926990841650492131688462),(1465,8560329705974331457736),(1466,15839223963),(1467,1085497268072095913),(1468,1121528813870252208),(1469,29319698144468883111936022),(1470,1026932878649761949),(1471,98967590600800),(1472,10551803340134145040406),(1473,133055269994698),(1474,1040449725517127830),(1475,114363102093451),(1476,1851597),(1477,15168299213),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,26599578080272879938953242),(1482,12987052816778052313120),(1483,1035925232752582790),(1484,7896044219949998620695),(1485,133604756594787),(1486,1117024664621359281),(1487,55616491349509745386070151),(1488,1044962122311065769),(1489,9187577559523492823249),(1490,116009685147786),(1491,118761685926023),(1492,114363102478471),(1493,10551785325185745502233),(1494,972895730904776839),(1495,247605539200120032794440384522),(1496,1035945575999725773),(1497,13577312604388260962352),(1498,130307430449352),(1499,6715331001493094449206),(1500,12281397278),(1501,1661876646850478150),(1502,61146942257473754413815136910865662018),(1503,1040455772629491847),(1504,36574286156395326617550880),(1505,133605830836371),(1506,1121523865061171353),(1507,16712098033),(1508,11437373169657520209951),(1509,133604555571347),(1510,1261643),(1511,1040450275608510671),(1512,1121528814205984976),(1513,34155069322960886986653713),(1514,36574286084320138514137113),(1515,10551893412126692425745),(1516,1504311682318065678),(1517,96718234826095207838384153),(1518,16174817467),(1519,1261651),(1520,679963),(1521,1999021),(1522,26599578134303431016529945),(1523,16308936861),(1524,34156139369251542462447686),(1525,14295916732),(1526,16376094877),(1527,118761685827607),(1528,12618009843415447429145),(1530,113650833504966254321401888),(1531,12655011418502538395680),(1532,2271889873848535090615370251567138),(1533,13557522591),(1534,1504313881341321230),(1535,15906521293),(1536,1090003616613032137),(1537,1121529913180627159),(1538,819690869933482013),(1539,9150404751430072582169),(1540,1067478470241165512),(1541,10551929468962868559903),(1542,1654811),(1543,614427),(1544,1121526064889823432),(1545,1085481872358776937),(1546,680011),(1547,34155991687204313848217632),(1548,1974453),(1549,136355684122836),(1550,118211594018951),(1551,14094393501),(1552,133606837739722),(1553,5903674262249740050567),(1554,827042477460455760500823244872),(1556,931039717331005828323848421448),(1557,972895731106177177),(1558,15839273117),(1559,14094147731),(1560,15839142061),(1561,132506990543021),(1562,70427898814747242860322966),(1563,534854176828936409132123234440),(1564,136355684122841),(1565,11806353092076122865689),(1566,1085494518957547718),(1567,132506990485703),(1568,132506990485680),(1569,125908511481958),(1570,1085497817626738888),(1571,133606502359242),(1572,819741997224173593),(1573,133605831139541),(1574,869295894964732061),(1575,133605830860978),(1576,133605830877365),(1577,1504253408134668358),(1578,8296332496021207130562548075782162),(1579,72845455022300008735506464),(1580,6774572421017909044438524787998786),(1581,16175087821),(1582,14564368591),(1583,12323911273100780077126),(1584,62871706699349633019265160),(1585,118761685434439),(1586,8560329705972183711912),(1587,2434149150677748454006948261855266),(1588,4464548965583463874585),(1589,851282595832750218),(1590,1094492920508293259),(1591,1094493471136735385),(1592,133606166577322),(1593,15168258187),(1594,133606837870803),(1595,1261707),(1596,1532043),(1597,1026937277166215368),(1598,9187523510829668040878),(1599,132506319446221),(1600,1017924578943811722),(1601,16309387477),(1602,1121521666105114777),(1603,1654957),(1604,125358554284220),(1605,1532077),(1606,16711639221),(1607,16443416783),(1608,7785246661367808811148),(1609,16174981331),(1610,136355616858326),(1611,132506453680335),(1612,123616834470152191827386402),(1613,10551929453568162258958),(1614,819717260024864822),(1615,16175136849),(1616,819750800968704143),(1617,1657452767856173164),(1618,134156727894231),(1619,1103507266723184821),(1620,114363101986955),(1621,133604220297363),(1622,9187564043225576104141),(1623,1121528812326559913),(1624,136354006221005),(1625,851282596369686674),(1626,1441286025539616800),(1627,16174882992),(1628,1661881594719895584),(1629,34156139369260888915304480),(1630,1040445326933483655),(1631,14295449747),(1632,16308740243),(1633,1040450275608486035),(1634,1679548),(1635,7637866379506370314411),(1636,74962256293719262833090758),(1637,136355684163789),(1638,1121523865060974745),(1639,1121523315305160857),(1641,8412683685340961161351),(1642,34155991763778151360233489),(1643,936862535436583047),(1644,1445681871819456526),(1645,123615100291544634567647238),(1646,117269494144196338226946082),(1647,122105197422654854925770786),(1648,842261101785809043),(1649,67963271955192637887850520033454473248),(1650,133605831155925),(1651,1026935627428888757),(1652,133056343654570),(1653,133606166700245),(1654,3894678253593903689401101198688392),(1655,8412692690893095698486),(1656,1654931),(1657,16376045725),(1658,106115086336030),(1659,100059853537310),(1660,819708462119526417),(1661,34155733468823776722681870),(1662,1450157),(1663,16175112368),(1664,15532703509397612847192),(1665,15168282794),(1666,132505111339181),(1667,61661120465599488792330378),(1668,1121528814205788361),(1669,8523422699330979070151),(1670,5829873742162616893457),(1671,972895730300936330),(1672,571996609764109550677930729494),(1673,941365585442832528),(1674,8966135548799832473746),(1675,8523413693231168536719),(1676,8486470663288824971398),(1677,133605831139506),(1678,8966135551548611543186),(1679,16616688737389691836617105506075492358),(1680,8523413684433464967302),(1681,11806208973588706598929),(1682,968391031765778567),(1683,941366135332012048),(1684,7711671320714378879023),(1685,1040445877024710791),(1686,1040450824424702118),(1687,7932816107608877383704),(1688,1040455773166624934),(1689,8523422700980582056135),(1690,15168299178),(1691,6862837375892594237487),(1692,13557383277),(1693,564555065922452710034360025104),(1694,11031603344631304355874),(1696,1044962121573064870),(1697,128107534688406),(1698,1445686270402904102),(1699,13557293213),(1700,13556883499),(1701,10671095862),(1702,1035927976296177703),(1703,1094500067468443802),(1704,14295728282),(1705,1121528813870399654),(1706,1040450824827379878),(1707,1121528814205796553),(1708,711647911263723535),(1709,927828394320977935),(1710,12617969311018801094687),(1711,100949106403997718168330257),(1712,7600896314770914394139),(1713,8855274911783164182555),(1714,160949132097932079029763121166),(1715,132506319184045),(1716,26296202859679909463449614),(1717,12322934001327489499150),(1718,827016490278240978391219650574),(1719,7600923311624432263215),(1720,911186135677808726171221499951),(1721,279805884750272098667825020966),(1722,7600923336362504347663),(1723,8929251051358054056050),(1724,837768498281513018),(1725,810742502202261534),(1726,864790096045736000),(1727,8523413693231168536710),(1728,133606166544550),(1729,8486466149785069477952),(1730,133606233923750),(1731,1860043827621675046),(1732,15168020650),(1733,15168037037),(1734,1080977166776803345),(1735,62871706577759590912499848),(1736,1860030631871332366),(1737,16175136944),(1738,73450730012249808406995078),(1739,136905507045564),(1740,7600878270131204579382),(1741,435806883542358030672054009992),(1742,65289927304997658451706002),(1744,130307765969102),(1745,8892141388779454971934),(1746,1286283),(1747,837756402579759239),(1748,12987016787981905813536),(1749,13577348635934797389872),(1750,111225640025577860217970735),(1751,65289410570967669760229521),(1752,26599578134329822517215302),(1753,34155733468824325874647072),(1754,869298093518282912),(1755,1121528814205984944),(1756,16174776493),(1757,136905036882101),(1758,945858186933665938),(1759,64987622063119905343111321),(1760,133051510644766),(1761,16376078517),(1762,136905573990581),(1763,16376537276),(1764,16711876789),(1765,133606166700233),(1766,9187577554575019221164),(1767,14564368572),(1768,1695898),(1769,837770147548979338),(1770,8855364996965891448886),(1771,136905507012792),(1772,7084252339176946802713),(1773,119311374590104),(1774,9150666051479267508390),(1776,1062973769357050028),(1777,8966180596340978229422),(1778,255032272593907155633241767950),(1779,1121523863249158325),(1780,927820695659610193),(1781,9150296691430516383774),(1782,9150675058121249792105),(1783,1035945575932084363),(1784,1103500670391722134),(1785,6715326496793754263686),(1786,124806650757288),(1787,68915413320611904489603206),(1788,13872496542763753201720),(1789,133605160050823),(1790,123615100178952994481725446),(1791,13557522589),(1792,136903225057464),(1793,122407429003676895716900930),(1794,5829819707764255350814),(1795,5829869268256850755614),(1796,7600770183740147687454),(1797,4464580488031405129753),(1798,11437499272096421175318),(1799,927840490828922958),(1800,8486430115490425069607),(1801,9150620988537844391975),(1802,837768498281513075),(1803,1085495067438088337),(1804,75264524642109965081100456),(1805,1085491764809252998),(1806,1085492866602860712),(1807,16309215386),(1808,133605092892873),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1812,3367548648892260790728930442054176270729756678),(1813,10551803352778528759833),(1814,15168135341),(1815,1360181098931675174),(1816,11806425149670160719904),(1817,11806208974138932191257),(1818,11437247068317056942099),(1820,927794302950825999),(1821,23878056036510077672480790),(1822,19647110815760756311769105),(1823,8855301948225745174700),(1824,9187406391946964574286),(1825,12322888959833724805134),(1826,132505111371921),(1827,8744693534779314937998),(1828,7895918079570966880271),(1830,15975317252734481530905),(1831,11806461196059701379097),(1832,1396207697464320050),(1833,91284893901607603404111910),(1834,15167996043),(1835,6044886001461046055642087851098151),(1836,16308986003),(1837,123617129618052973334986786),(1838,1695891),(1839,13960339471),(1840,963881380193812566),(1842,411078048925814595148352666896638757109794),(1843,7896098238402824683601),(1845,68614436127181427865993297),(1846,62870636581023926715531400),(1847,13960339591),(1848,114363102011531),(1850,129756265291946),(1851,132505044361386),(1852,15839371434),(1853,16174915754),(1854,963817603619627039),(1859,132506654736553),(1863,16712097980),(1865,1974460),(1866,15237276345301798739990),(1867,151046518514938761147261861910),(1870,117660361556054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e82372c39b1b85 0x38bc54747298572 0x1dec6ee868904de 0x26fc01186110e52) (w 0x1e644ea86c30dca 0xe9c4ba832d1412 0x145a1d3c9290776 0x18044ae84f90136)) (q (w 0x320c2e885cb15d6 0x2a5452286090c16 0x11940e387990f42 0x25bc4a7841b0886) (w 0x14a449e896d12e2 0x2144516870d0d87 0x1a043bd834d056e 0x19243408c31063e))) (q (q (w 0x214419586c28dcb 0x2c0c36b848d0a96 0x2abc62082610e1a 0x25e44b886e5004e) (w 0x30643248681127a 0x1b961778db88d87 0x2be4339807f05ae 0x192418186c30c26)) (q (w 0x1844628407f8d02 0x8c49489bf0d87 0x1ce6177870c8e53 0x378c5478e870ef6) (w 0x1fc39489bf0d02 0x1fe32483031252 0x1a7440a87a31969 0x1b1c62785771cd6)))) (q (q (q (w 0xcb4011836b0db2 0x27d42778a0286d7 0x19f4299870712ba 0x1e7c55b8dad0d3a) (w 0xcb44b6841b08ca 0x1ca63218649127a 0x16ec2e887630331 0x9ec2478e671b66)) (q (w 0xc24185880f046e 0x10841fd84991122 0x21cc67184650f66 0xf343d18a790fe6) (w 0x2bf440a880b07a6 0x1ca4386867d1b5a 0xe9c1a9829d056a 0xcb438089770046))) (q (q (w 0x25cc494896f11ae 0x24f44b6897512f2 0x1fc324830306ae 0x39b4428435799fa) (w 0x127415e809b09ae 0x18a4137827b0126 0x126444883090616 0x1643d9842107f6)) (q (w 0x1fcc4398ce308ca 0xf3425e87a314f2 0x123440a880b07a6 0x1a1c36b8dad15fa) (w 0xa74386870b0cfa 0xdac4b8877b0e52 0x235c196870112ee 0x1924321892912de))))) (q (q (q (q (w 0x1a7213dc93d12da 0x1e7c4ae8ab70a66 0x106c55e846509de 0xd5c13d86890e1a) (w 0x25e44b689730c86 0x1fc4ba832d074e 0x311a13dc649127a 0x19f44ae8a8f198e)) (q (w 0x2adc32386990a66 0x253c3cc879f13aa 0xc0c01183a512de 0x1a1c08443578c4a) (w 0x106c386870b0213 0x18e4320835708ca 0xcb44b8877b0512 0xd5e01186c30c22))) (q (q (w 0xd5c3448739151d 0x9ec4df897512f2 0x24f44b6892900fe 0x1154457407f8c92) (w 0x24a45e389be84f7 0xdae2a58c1086af 0x190434c867d0d15 0x1a2434543a79bae)) (q (w 0x25dc1d383590933 0x2adc4ba80230e02 0x24a420d84650f3e 0x1fc1ab8975065a) (w 0x24a21abc649127a 0x1fe03f83570cb6 0x8c03f821f04f5 0x2f0a03fc93d12da)))) (q (q (q (w 0xf14443427b86e2 0xd6641b836886af 0x6a21d3c48f0c79 0xc3a24ec0090e86) (w 0x19260ff86479416 0x158c0d487450f95 0x11ec2d24107820e 0x4141ac41a988ee)) (q (w 0xcd423343598492 0x109e3ca84268cb7 0x25c51d47298706 0x1cf624b8aec8e77) (w 0x1d0e04f80a50939 0x1bf23a2ca6d1ab9 0x1dbe24687638cc2 0xbf617e82f51b6d))) (q (q (w 0x12442e0852f16f5 0x1cee195873a8923 0x216202dc4dd00b5 0x1e0e6c6884f0a66) (w 0xeb23c2c6570c79 0x22424647818f02 0x1bc637888a48f23 0x1e565738c0710d1)) (q (w 0x1ece5738b2b10d9 0x1664379813910c1 0x1fbe05481fe8f93 0x4c0b14801826e) (w 0x1b741f386fa82c7 0x20de3438e74902f 0x65a473c32d1339 0x31ec3394a0387de)))))) (q (q (q (q (q (w 0xaac6324a0b976a 0x29066c387dc9447 0xf441e6842504b1 0x29561968a0908ca) (w 0x2b8256cc9911aed 0x9a57ec32b0136 0xcb45d94b2b8a52 0x2e4e27a86769673)) (q (w 0x2e8649d809b1095 0x36a25d9c34d1d0d 0x35d23f1cb390fc6 0x291c5044bb5865a) (w 0x1eb466f4bc39b52 0xb7414f8426978f 0x14042724bf3870e 0x301e59c8d6b1b52))) (q (q (w 0x309e2ff85fd0f5d 0x390a4dbc9b70c59 0xf5a524c2791492 0xc342118425053e) (w 0x1dd43d0846508ce 0x311e29489dc87af 0x186e30d86170dd1 0x1bf2374c2ab0d4d)) (q (w 0x297c7134c518c9e 0x150c04480f094bf 0x297c2334543990a 0x15240134cb5843e) (w 0x334604381ea998f 0x127266fc05301dd 0x48c6704ce380ce 0x3c00a8d3a99c3)))) (q (q (q (w 0x34fe1ca882e9a77 0x33426bbc70112d1 0x49c0c84d878882 0x49c21f81e89b1b) (w 0x29361ef8a4c9b3f 0x36ce34484411b2d 0x370e23b84791141 0x19da6efc5bb0b2d)) (q (w 0x2b541d84de38d0e 0x38be04180f095ab 0x20fa71bc0530321 0x1bea725c2290462) (w 0x40a36ac3e70daa 0x18d2731ca9514da 0x170c377463584f2 0x10ac3bd4e67878a))) (q (q (w 0xd5e1ab889c9cd3 0x39ae48883c512d5 0x4c00780151021 0x110421f8d789cdb) (w 0x3c00a88089ce7 0x8a44474e758026 0x262c4ab89ee9cff 0x15fc2cf49ef91ca)) (q (w 0x1a744058a6d1cc6 0x170c29986430bb2 0xfcc0cc45d9892e 0x3a0e15781989d03) (w 0x222a3b7c48b0edd 0x1c044914e85842a 0x3a2e17681629d13 0x22da746c2151111))))) (q (q (q (q (w 0x36e2748c8ad1c86 0x8544474e998876 0x24cc6fc89369d37 0x10dc6fa4df99262) (w 0x87441f4e9f8876 0x381445c4ea1842a 0x3a8468688409c0b 0x249c05488a69a1b)) (q (w 0x34de69b89329d43 0x82751c2151701 0x2c7a010cc270e5a 0x224a58fc2bf0cfa) (w 0x68c41f4ea58422 0x20fe6b1832f1092 0x22f2753c4f504b5 0x22e445788b70bb2))) (q (q (w 0x1766456889f1156 0x3aa610f821910d9 0x3aae10f822f10c1 0x217a756c43f1af9) (w 0x2202757c219042a 0x3abe75788610446 0x39d2758c68116ed 0x125c4cb498d931a)) (q (w 0x21c42ea896a9ceb 0x190c182862c9d67 0x22dc74885d9092e 0x2a543f988bb00e2) (w 0x14cc30587dd0e02 0x22f445388ad1172 0x175449b4071915e 0x18b61ed88668bb3)))) (q (q (q (w 0x251242ac8551a75 0x17644354d3b8c86 0x3a4631e89308bb3 0x3ad611d834308e9) (w 0x320275bc43515b1 0x20bc5464eb989de 0x339433085e8951b 0x26d275dcdd7150e)) (q (w 0x1a046f049b5892e 0x26d605489b49d7b 0x3ad275fc52916a9 0x197415e4eb58872) (w 0x1b0466485b69d83 0x18945c284ad1886 0x332624485ee9887 0x33ea761c52914a5))) (q (q (w 0x106c0f44ec58152 0x364629a8d909d8f 0x37da764c4ad0b6d 0x24ca6fbc013001e) (w 0x1a243864ecb96c2 0x37c43704ecd8876 0x8ec0f44b099612 0x3b3e29988709be3)) (q (w 0x2bda768c2f906a9 0xcbc66a4af78c86 0xa2415b86389da7 0x3b5e127867a9dab) (w 0x39b2510ca210615 0x17144ba4895912a 0x14943c14e6d90f6 0x6f470f4ed98a52))))))) (q (q (q (q (q (q (w 0x1a86350885a9db7 0x37a17fc2ff0a1d 0xc0c59340df805e 0x2c9e0aa8d2e8a1f) (w 0x1f220a9c15302b9 0x10cc739415d874a 0x2abe67f8aae8f93 0x19fa633c61718cd)) (q (w 0x188c084467f8c32 0x1cee10d873a8213 0x381267fc21b1c79 0x92456b483f907e) (w 0x17b630d85ec95af 0x145a30dc4411b71 0x12142aa4d2f8a6a 0xbce17981628aab))) (q (q (w 0x1c1a66ac64319a9 0x332c6534e058b1a 0x2d52653c26b0e16 0x382445b4e3d891e) (w 0x39ce2478af29c13 0x216c76ec7011091 0x3b86380886a9dbf 0x10d423a4ee390fa)) (q (w 0x3b9e31b89309dcb 0x277a774c1a9129d 0x24aa775cdab139a 0x1fb2494c9290b86) (w 0x170c6804eed99e2 0x214c75288b09a03 0x83c4494ea59a1a 0x37066e088a69ddf)))) (q (q (q (w 0x3bc66bc870115b1 0x3bce49587011305 0x210277ac09315e5 0x335645e88b119aa) (w 0x267477bc7011265 0x25d42e189809df3 0x1c0449b4efb933e 0x24a277fc9a11dfb)) (q (w 0x3bcc77f85c3137e 0x3c064948936937f 0x2d2a781c9c50bd9 0xd2423a4f05843a) (w 0x3c2627a85f29e0f 0x5845444f0b8ae2 0x3c3e2998e429e1b 0x2192788c3d311dd))) (q (q (w 0x22a2789c8cd07a6 0xa5a78acea91d56 0x8b44254f17855e 0x3dc0f080f2845b) (w 0xc245da830e83c3 0x282469d86ee976b 0x1f9c3ef87a3138a 0x8bc4354d3b8c16)) (q (w 0x2c46f74f199246 0x181c2c287ac9e37 0x1e643ee89df14aa 0x1d2429c853b138a) (w 0x3c760fd8b8d0e96 0x119224dc15b0935 0x3c6c038476d8eda 0x32e434e407199aa))))) (q (q (q (q (w 0x335638089489973 0x25926bbcd77124d 0x8b44364f1b9d8a 0x21b40ad8a88845b) (w 0x16ec2e185d500fe 0x1c045e589489e3f 0x17ec2bb89489e43 0x24ec67d84e10e02)) (q (w 0x115478f8f211aea 0x111c46689230192 0x361c75681e89e3f 0x11040f24ead80a6) (w 0xf641ef8015010e 0x222c0918ead0322 0x2854454814d042a 0x3c7c10684551e2a))) (q (q (w 0x11342238943119a 0x8dc0c843df98ee 0x3b8a78fc1231d5b 0x3c4e78988711796) (w 0x5360a68dd111a9 0x946128824d0771 0x2f2c790c6131d71 0x137c0c180f69797)) (q (w 0x15414b82b1172e 0x353c1dc84bb023e 0x2d4470f83710aee 0x258c427870112d2) (w 0x9445e580cf124e 0x14a42998f13029a 0x3b4c65c83bb07a6 0x1154321832d11de)))) (q (q (q (w 0x387c778411f8192 0x3c3412d825d04be 0x47c2dd85c300fe 0x15dc2fa411f888e) (w 0x1fac3808999029b 0x31dc226811f1262 0x11543ed411f87be 0x11546608dc08307)) (q (w 0x87c0c184551102 0x31dc1ef811f0452 0x39c449d411f889a 0xf520c1c5290a66) (w 0x7f4015878d0266 0xc943a882590e6e 0x2e343f383890652 0x182c5e08d3b1972))) (q (q (w 0x24e4769884b0306 0x251432188cb1282 0x1fc637886c8307 0x60c2dd85c30baa) (w 0x1c044a481bd1152 0x248c0ce80c9074a 0x170c2d9807e8307 0x2d5449d43718b76)) (q (w 0x27ac2948533091e 0x1b1c30686cd1782 0xdc438089490d96 0x233408c81130236) (w 0x251432189230306 0x8540db888a8307 0xe260c184551152 0x6cc1eace851151)))))) (q (q (q (q (q (w 0x60c1c488cd0376 0x218478e885e8307 0xf4c43b886310de 0x15642f9438991de) (w 0x1fc0388b6507bf 0x111c098838902b6 0xb3c4274071865a 0x2e5c78b80f28713)) (q (w 0x17cc36083b88977 0x249c38089690cf6 0x1c41c484bb0a46 0x32e41dd85290a66) (w 0x67432188ef1da6 0x1ec037807d065a 0x60c03a81b7037a 0x47c22380c9089a))) (q (q (w 0x7f4054896480df 0x1e642b887491bde 0x1c0423285f31332 0x1bc49888b71542) (w 0x6f403e832d033a 0x11340c18075036e 0x1be08f84470192 0x1c60ad8f0b1dc5)) (q (w 0x1c42d9857119d1 0x16ec2e185d500fe 0x47c03e807b00de 0x27d2037c447089a) (w 0x126c5b283898ab2 0x54c43288d50fb6 0x54e0ce81310226 0x27aa25dc1bb04a1)))) (q (q (q (w 0x1b1c30686cd1c7a 0x1e723c6cf210d96 0x2d2423285fd1e06 0x253444787010842) (w 0x46408d878d124e 0x9423c6c643038a 0x54c25d878d0366 0x14a429985390a76)) (q (w 0x23bc65c83bb07a6 0x3c6a0a9c32d0c86 0x33c44fa88b709c2 0x54c3f5811b0376) (w 0x126c43241538192 0x1c043f642518226 0xdc408d85711192 0x170c2ea807f04a2))) (q (q (w 0x47c0c1806f02a6 0x2202037c447089a 0x22020a9c455036e 0x54c22a87db0366) (w 0x60c0378229043e 0x1be2268447023e 0x2d840548def12cd 0x1e643a485f303fa)) (q (w 0x3b2c2f9411f88ca 0x17f45e341539bde 0x47c4ee86070a56 0x10844c5895711ca) (w 0x2a40fe87490fba 0x1c47658d18823f 0x2e541e6811f1df6 0x1e643ee84631c9e))))) (q (q (q (q (w 0x259c05481fd0e92 0x22e444c842102a6 0x1f403a81bd036e 0x251c0648c77033a) (w 0x11340378933088e 0x1c040a6899c80e3 0x1c3208fc8091266 0x110c2f981538cd6)) (q (w 0xeec1dc829704c2 0x1b3436c842114ba 0x6cc36586c71132 0x46c1b88701133a) (w 0x202408f81190226 0x24cc223894700e2 0x22e2038c06f089a 0x1c410f811f88aa))) (q (q (w 0x1be223806f128e 0x1b1a038c2d31ca9 0x1c0449341838ace 0x1be229806e84a3) (w 0xa5e114821f1101 0x87c456437187aa 0x87c45b43d59276 0x87c3ed449b928a)) (q (w 0x114c48444bb919a 0x218e27787148f1b 0x2074226814d1dfd 0xf5a43bc06f18ee) (w 0xcb40548e430f86 0x14cc24b88330f1a 0xe944bc8def12d6 0x2da44cd899311da)))) (q (q (q (w 0x6f40db88bd113a 0x252c4cf807d00ea 0x218c4b543d7888e 0x1d240fe80930152) (w 0x1e3419684650f32 0x34623c6c4471296 0x2274210878d13ea 0x44c08d81b3117a)) (q (w 0x3bfc1eb881d1526 0x21dc0ce844d126e 0x111c037894b133e 0x87c22a88bc87af) (w 0x111c037894b07ae 0xf5e02980f280df 0x3c232dc3d10cb5 0x1b9457c478d8126))) (q (q (w 0x94c70d46e59d7a 0xac415c83b890c7 0x21de3408d93155e 0x3af2484c3b9172e) (w 0x21f24f5caf905de 0x24ea1ebc85b07ae 0x11343724a939b06 0x2a86229861300de)) (q (w 0x30825a4caeb0a3d 0x17d42bb886309ea 0x3225cbc06f1542 0x46c3654bc788ae) (w 0x1ec5174bcb8232 0x1bc5cb886300fa 0xacc67e8df4945f 0x1b1c36c890910ee)))))))) (q (q (q (q (q (q (q (w 0x464089811b1796 0x2a845cb806f145e 0x8bc41e487788a6 0x8a4408483d8462) (w 0x242666a89229023 0x212a517c447089a 0x89e725888b044e 0x22d645a821f1285)) (q (w 0x184a550c5491ce1 0x13bc5798c810962 0x3c444304b978016 0x1b5c0c14c6f9172) (w 0x33560e185f68307 0x32fa69dc58f0325 0x6f43ae4cbf8376 0x187c31086a49c37))) (q (q (w 0x13b62768cd48c3f 0x38f62788b870bed 0x295e504832d14ad 0x34c2654c0bf1951) (w 0x12b46618d0f04a6 0x392e2b98b129987 0x33525bacb750bed 0x5740874cd589e2)) (q (w 0x294c2798cc2821f 0x106c52e415d93f2 0x3772279c70d0d9a 0x31da4fcc24d04b6) (w 0xbdc0484c77837a 0x330e07880f705ef 0x1fb2699cd331345 0x4440964e71837a)))) (q (q (q (w 0x3c0e2588af29d0b 0x187630e86210ce5 0x64c0cc8399025d 0x21ac11088889e17) (w 0x3c4e3d9890c9e1b 0x3c5e01d80370b6d 0x213a1eac3d512bd 0x3c6e4af893b0462)) (q (w 0x222c436820f1151 0x3c7610b885e841f 0x26ca688c3c91a21 0x214a790ce33026a) (w 0x8ae41e88750456 0x23ca41ec4490191 0x9d41d74f238cba 0x84c78e4275878e))) (q (q (w 0x3c962548a129e3b 0x24fc44982131161 0x29940fd437186e2 0x48c0a781929e4f) (w 0x22b429988b89e53 0x3cb61e687189e57 0x24fa797c32d08c1 0x140a116c22b045a)) (q (w 0x24ea798c375144e 0x283c4a34e7f9cfe 0x3cce3ca8466941f 0x3c7443082211101) (w 0x9e4423420f841e 0x5643de488190ae 0xd1c1a68d789e3b 0x1e1614287849e6b))))) (q (q (q (q (w 0x3cde259828f0c7d 0x2d0a79cc60d1901 0x9e448e4b43878a 0x3a841854f3b932e) (w 0x5fc0f24f3d865a 0x299653287ee9e7f 0x9e45a14f41826a 0x39fe73f895e9e87)) (q (w 0x3d1644c82291301 0x3d1e4c2821f1179 0x3d2648a821f1149 0x1582520c60d1481) (w 0x37d454645618566 0x24ec55388ac951b 0x3d364d88e309e97 0xc7c049826f0639))) (q (q (w 0x1e2c23381ff075e 0x2b627a7c7a30ea2 0x43c4524f518566 0xecc513410f8de6) (w 0x289e13c8ad48767 0x16927a9ca690b49 0xbc26f4f55892e 0x37944b94f578076)) (q (w 0x21426f2c8af1226 0x2640ff4e499c92 0x3d6e2738a529eb3 0x28ea7aec5331305) (w 0x105a7afc0990672 0xe6c1f84f618db6 0x25245ed890687e3 0x25a27b1c44b08ae)))) (q (q (q (w 0x112c4a44f659eba 0x3da6523860a9ecf 0x38c47b5c4530191 0x3dbe35089069edb) (w 0x348c7b8c9b103f9 0x113448f4d238346 0x3dd60548f6a9ee7 0x202c30485010d35)) (q (w 0x2eb27bbc5390fba 0x2a428c4bad82d2 0xee4226837a9ef3 0x14f406b437b8df6) (w 0xee6282854e81af 0x119a7bdca9d1ad5 0x68c0fe4b199632 0x3d461768f509efb))) (q (q (w 0x7fa7bfc34110b5 0x115448f41d383a6 0x1fbc29987c69f03 0x3e1614f83089f07) (w 0x161e2c380fd0f4d 0x19c014829f1a3d 0x7f4186830b0202 0xe1c3a88a7903fe)) (q (w 0x2e162b98b848f4f 0x40401480670e3d 0x1fbc0fe830d0616 0xa6054874913aa) (w 0xbe65e882f916f1 0x319a5bccf691585 0x3e147324c67854e 0x399645f8ad89a3f)))))) (q (q (q (q (q (w 0x1e8c23387a708c9 0x5e407e81fa8f4f 0x107423040fd8266 0xb0c38e8259077a) (w 0xc2c13882770582 0x4ce3d18a79061a 0x36c6b58cb71339 0x2d440f384e1091a)) (q (w 0x26443e28d47197e 0x2ec4b480930356 0x1aac15c8ad88587 0x36406e843f1e3e) (w 0x186c09181e703d2 0x4cc18f832d133a 0x6ac10580930586 0x25644c780fb0246))) (q (q (w 0x24d422a891f11d2 0x216c22b890708a2 0x21f4114889b0462 0x87c45d820d045e) (w 0x2cc05687ec81b3 0x4cc0d7820a8267 0x226c118885b01b2 0x83410f88bb0452)) (q (w 0x4ce27a8d4681b3 0x3640a581510fda 0x8a445d887d1136 0x2b6206cc21f045e) (w 0x10e421a81dd162e 0xb0e06c8f668357 0x3bc75a834915b1 0x5f60be817f024e)))) (q (q (q (w 0x7ba58bc3e315b1 0x3bac4cc4f6782fa 0x1b3461c867d0c7a 0x2e740dc837d0746) (w 0x2cfc0cd89a10b76 0xd244ce8ad907c6 0x21c0d5831f069e 0xdf644d81d90112)) (q (w 0x11d41d1c3e9162d 0x6ac7b3808706fa 0x55c01e8031007e 0x44c0db87ed006e) (w 0x226c42d887d1292 0xdf61d18c4c8357 0x10d46f84b17810e 0x2c5c1a48ad9024e))) (q (q (w 0x337a58bc89b010e 0x10e421a8ad90692 0x226c58b817d03ca 0x2b64093817282fb) (w 0x5ce1be80db0692 0x21c21c8f3f1d69 0x226c0d5817d02e6 0x87410a887d10b6)) (q (w 0x83416188bb0432 0x7aa0b9c0d91292 0x31320bec0870872 0xe8c0938ad90692) (w 0x14c75b42c382fa 0xe8c161819103ca 0x3c1c56c42c382fa 0x78e1d1812703c6))))) (q (q (q (q (w 0x14c0728ee515b1 0xe8c16181e30322 0x85442d889b02fa 0x83422588bb043a) (w 0x5f60b980d91292 0x76423a80e50321 0x9e44f441e383ba 0x170c4cc8ded092e)) (q (w 0x241c4bb89690c7a 0x3c5c05b803b0072 0x1d417887ed016a 0x48c0c480ef01f2) (w 0x26844ce83bb030a 0xb0c1bb80f88587 0xfb40f781850252 0xd0c04384391d6a))) (q (q (w 0x111c48f899104c2 0x76c71b8ad8830b 0x7ba161c3a3086a 0x11d41a48ad9024e) (w 0x6141d181e30586 0x87410a885b1136 0x5cc06c8949041a 0x112c45d417382fa)) (q (w 0x3644a4817302fb 0x21f410c817c82e7 0x36606c894902e6 0x19da0b9c0e903dd) (w 0x3644c1417d8a16 0x6160588e2e81b3 0x2240f3818701f1 0x20c0d681e6830f)))) (q (q (q (w 0x2dac2dc89768587 0x2662178c13101b2 0x25dc0218a9f051e 0xbc443e89d3008e) (w 0x4c42478751152a 0x2e345a687e70fba 0x14cc04980c90c16 0x216c4c18cfb1d8a)) (q (w 0x13bc4ce896917a6 0x6bc3f688bb1606 0x17d40d984e1033a 0x16ec06c89910be6) (w 0xbc62c585910912 0x23a1becded1975 0x2c5e0f681e90466 0x156c4c1863706f9))) (q (q (w 0x19ac58b81110af2 0x36445f870d0cfa 0x123426d84cf0b76 0x2cfe4c88b45133a) (w 0x393c5cec5331ed1 0x156c43e89831342 0x2f4e2dd899113a6 0x82c22b82331edd)) (q (w 0x45c4c18cfb0126 0x10f44a48bd30af2 0x2d144ce8b3f0836 0x138427585f512d2) (w 0x26446a381af09de 0x2cfe17885bb01b2 0xa3448f8c0b1ab9 0x125c3a88a6d1332))))))) (q (q (q (q (q (q (w 0x182c5a687e70fba 0x267476285330192 0x12345a284cf09b6 0x264427784eb12d2) (w 0xa3627085bb01b2 0xa32605c66f0e19 0x25dc59f88bb05e2 0x1d440ff428d9306)) (q (w 0x1e645808b3a989b 0xf4c3a58749138a 0x267479b837c9603 0x2d1433580c90fda) (w 0x25a43f785f50ae6 0x7ec049819d0a4a 0x26ac2dd80d903fe 0x1234267867d1306))) (q (q (w 0x2fd21bec9910a0e 0x1d2c3a489c50f32 0x2ad4473890697eb 0x364233831f08a6) (w 0x13f42c2860091cf 0x2914376860b0c0e 0x239c3ce87a1138a 0x2fd41be8135123e)) (q (w 0x3644ac898f07a6 0x2cfc45d85bb038e 0x123425e89a11306 0x141c4e9887d05e2) (w 0xdf614689911872 0x5ec00d80610b0d 0x1d0451281fb02f2 0x275c41484fd0ea2)))) (q (q (q (w 0xf2409a86ed13b6 0x111c385891f0d9a 0x21f41be8949087a 0x141c24689d3097a) (w 0x263c4c889a11872 0x16ec06c88e912b2 0x260c59f88bb05e2 0x13ac2ad437d851a)) (q (w 0xa36146899106fa 0x25a21bec53d13b5 0x2914529860b0a66 0x282478887a11332) (w 0x135443e899d07a6 0x264424689d3168a 0x2fcc23248e78b76 0x1dcc3cc830d08ce))) (q (q (w 0x7f4510874d0e92 0x37fa5f9c32d0152 0x4d47c14cdf851a 0x111c5aa891f12d2) (w 0x267426a887d1306 0x1a1c340848d13a6 0x10f4224870d120e 0x22ec2dd80d91322)) (q (w 0x2e0c2f985a7167e 0x268259fc2f1051a 0x26442ad898311ce 0x239e48382d71bc6) (w 0x14cc20d8b1113b5 0x2d541e9896917a6 0x267443e89831342 0x2d144e9855b09aa))))) (q (q (q (q (w 0x2c462dd8991091a 0xae415d8191139d 0x77456c85110f0a 0x331421f81d703b6) (w 0x2e24309828f0c7a 0x22fc4738b110d0e 0x169c3f68b3f1292 0x33c45c185f70b52)) (q (w 0xbc41468cdf0be6 0x1fb2178cda501b2 0x6ec73845118376 0x11445cb84ef0bee) (w 0xf147c045a98176 0x182c3f387a31412 0x3642d489690a66 0x2f0a2d4c9071342))) (q (q (w 0x123c62c83c518a6 0x2a5422a85b7123e 0x25644c78533142e 0x239e0aa832d01b2) (w 0x82c0de8cd30a21 0x264447389690176 0x25dc43e8155046a 0x170c2ea85cb0ba2)) (q (w 0x241c4d085a90b76 0x15945c4848c8a23 0x28822d4c9910be6 0x36433b82bf181a) (w 0x1daa473c67d09c2 0xa418581fd0806 0x20544058a790ea2 0x23a44ac88e70d36)))) (q (q (q (w 0xb5a473c51701b2 0x1a0433b8c8708a2 0x182c54b85189623 0x1dfc1b44b3f8a66) (w 0x1c0c46c46d18da2 0x170c0ae89768e07 0x1d3c61d415d8b76 0x1d2c5258e268e9f)) (q (w 0x13542678b548eff 0x26be19789ae97a7 0x145a61dca7b0a35 0x3d4c1004c5393fa) (w 0xdae2a6836a99bf 0x153617a82fb01f1 0x3226f1c6a31179 0x30542d24df1861a))) (q (q (w 0x1e243e087d30a2a 0x2a742b74e2f8f0e 0x17d4270819d0a2a 0xf9c0b14e378be6) (w 0x2f445d843e787de 0x2ec66848aeb091a 0x2432657ccaf0df9 0x3c4a684c86d0272)) (q (w 0x85c4004e718f2a 0x3b9622780c89d6f 0x220a783c5cf0ded 0x17cc2fa84e1033a) (w 0x2e8e36d8ba29e27 0x1f042d28c150a35 0x5143a5874d0f9e 0x6744504c159936)))))) (q (q (q (q (q (w 0x3cde2f985f509c2 0x1c321f2c68107c9 0x2414707868f05fa 0x237a17ec4170dba) (w 0x4c007868d108a 0xbe45e88df5002a 0x188c36e82fd15d6 0xbe620b8f61120a)) (q (w 0x28b432e861f1c39 0xbf66e486811866 0x165a422ccbf0919 0x237e1ce825f0ada) (w 0x15042a2881b1821 0x1c1437b454585fa 0x151617e85450d3e 0x2a143868ba315d5))) (q (q (w 0x1c1a17ec2fd0a8a 0x3c8c3168e0f0d1e 0x1c0422689268a8b 0x15162a286d312d2) (w 0x1512316c96307c9 0x106c386454585fa 0x23e4708876d0d3f 0xddc4938f1b05a2)) (q (w 0x32dc6ab8701063e 0x18b44b482bf090a 0x24ec4b1841115f2 0x1a2c309462d8d02) (w 0xbf42a286810c5a 0x2f8c70742f985f2 0x1b4c20883db0572 0x257a17eca871536)))) (q (q (q (w 0x27543cc8467045e 0x23e4708832d0612 0x1c0449382bf05a2 0xeec720867510e2) (w 0x198447986fd12d2 0xbe44b3893b1c1e 0x2e244b18c111b76 0xbf44b48701124e)) (q (w 0xf6c166867487b7 0xbf44b48701124e 0x4d410b8a6087b7 0x39043b18e0e8a8b) (w 0xcb42a28871102e 0x244447c848d1c22 0x22b4226844f0916 0x2e244b3896308a2))) (q (q (w 0xbf44b48701124e 0xf6c49d82f90d12 0x37d41cb8e8e87b7 0x2a6c15c868b0d12) (w 0xf6e1ed8613150e 0x249a17ec61105f9 0xbf44b48701089e 0x1c0464589268917)) (q (w 0x18b61ed82fd12d2 0x1d8e386866b1705 0x29b458586b90b49 0x118444787990442) (w 0x4e43b1841b0866 0x24ec4b3832d12ba 0x24444b48701124e 0x19e4246476390e2))))) (q (q (q (q (w 0x18f42478763094e 0x1bf436d83bb055a 0x23fc4f38ccf16b2 0x32343168e0f0cae) (w 0xbf44b48701124e 0xbe41ed848b11f2 0x85c79042fd92c6 0x122e1968c1687b7)) (q (w 0x146a316ce6b1275 0x16763e182010b3a 0x1aa232bc0a90401 0x39240fe47638a92) (w 0x114445748f9915e 0x23fe22d8e7d00fe 0x11144b1c4470045 0x1fa47fc8ff127a))) (q (q (w 0x112c03f496392c6 0x55c521407f88a2 0x6e44b14a43809a 0x1ca6171872894c3) (w 0x1bd637a839b07e5 0x3dc0ec80370325 0x39a2542c04701f2 0x3740f34ba3885e)) (q (w 0x1e64394846297c7 0x7fc5b88aa70e92 0x66c0c983bb0262 0x244c47f88d712de) (w 0x24f414e81c707ea 0x24c4578023088a 0x96c03c8dfe8e53 0x14c39481230046)))) (q (q (q (w 0x137c3c84c33846e 0x338a65fc0f90f23 0x1d243f781fd0276 0xcb450b89d50616) (w 0x32fc294837712ea 0xfbc15982b912f2 0xec47d895d0332 0x6405a80b7006e)) (q (w 0x235c39481291866 0x244c47f8971129e 0x25b411b81c707ea 0x8c222893d00a6) (w 0x1eba394c093115e 0x1bb43cc85850052 0x32144bc8a7d08ce 0x14ac4ba838d030e))) (q (q (w 0x181c294852f0a66 0x1e9c3f388290c16 0x25c44a788d712de 0x98c4b6823711fe) (w 0x29840118445127a 0x4a42f341878b76 0x30ce15c84db0322 0xaf40c48be30d55)) (q (w 0x32fe02982371866 0x25d465f83ef1d81 0x25740c3831f065a 0x2dc01b803911f6) (w 0x111449e8053016a 0x32fe0498a610046 0x152e044854b01f1 0x8dc5f1812906ed))))))))) (q (q (q (q (q (q (q (q (w 0x4c4626882899c7 0x1aac3208c330dde 0x32144bc8a7d19c6 0x8dc47f89710a96) (w 0x2984011844500a6 0x22bc39485bb0126 0x119c34a860a9867 0x27143cc87dd0dde)) (q (w 0x96a671c74b0e92 0x8dc0368ce199c2 0x22bc3948cbf0046 0x2bc71888fa80db) (w 0x1f9c20d825b0f46 0x2f8c4ee81eb0246 0x25d403680f90a52 0x25b411b88ff1866))) (q (q (w 0x8c222893d00a6 0x1ca465f85bb14c2 0x48c0f3406d915e 0x25740c2825b17c7) (w 0x36c07188fb030e 0x32fc036831f067a 0x14c11b80930e52 0x3382036c8af14c2)) (q (w 0x29f447789731582 0x20c0448c8512f2 0x14a429980f112ba 0x8dc47f89710c16) (w 0x111449e805312da 0xcf447d806d0046 0x29f42a1895c81c7 0x1e8c3d38a090152)))) (q (q (q (w 0x235c4b780e30fce 0x8dc47f8971129e 0x8c222893d00a6 0x23ec18f806d115e) (w 0x1bf453e40e3867a 0x61649e88ff1412 0x182c294879101e1 0xfc0c287a1148a)) (q (w 0x664094812302de 0xadc47d80e30336 0x23fc4b8833d0566 0x1114029896d046e) (w 0x612071c06d0046 0x282434e83bb0c82 0x61e49e88ff065a 0xa0c021817f0579))) (q (q (w 0x123412d84d7099a 0xd622a1c1290246 0x184012838b0d66 0x7fc4ed83ad075e) (w 0x4c42318979171a 0x66c0c983bb07de 0x253c0c380c90a86 0xfd448988ff12e2)) (q (w 0x1f9c3c587510f46 0x14a44ee87e1156e 0x61e0118445127a 0x4a42a1cec708c5) (w 0x1354642848d14fa 0x27743f387a3030e 0x3bc29480830112 0x23fc4b880e301ee))))) (q (q (q (q (w 0x24f4029896d046e 0x22bc5308023088a 0x29f457240e380da 0x23fc4b88c8503d2) (w 0x1fbc7724187927a 0x61c0c981310e53 0x25743f387a30ea2 0xddc2a489dd0252)) (q (w 0xe342a580f70a52 0x23fc4b880e312ea 0x14c131896d046e 0x29840118445127a) (w 0x1272071c06d115e 0xebc0128061020a 0x29640ff81fb075a 0x4c42a187990e92))) (q (q (w 0x235c0cd81930776 0xfd448988ff129e 0x24f40298237038e 0x22bc5308023088a) (w 0x10a0c3c0e30b76 0x22412d848d099a 0xacc15680ef0106 0x4a4029823702fe)) (q (w 0x2245a0417f8246 0x1fba2a1c0ef057a 0x6144ae87990e92 0xcf415b88fb13fe) (w 0x4c40b7803d0a86 0xddc4ba817f0332 0x111411b88ff12e2 0x1b445780530046)))) (q (q (q (w 0x48c09480e30b76 0xfc26f417f830e 0x2240cc825b091a 0x3c415982b70106) (w 0x4a4091817f01ee 0x1b407185bb030e 0x1fc029823712e2 0x1fe227802280db)) (q (w 0x8c0368ba319a1 0x7a2071c23714c2 0x2e8c071877b024e 0x8dc530802300da) (w 0x38e1cb8de680db 0x5fe131826706a5 0x61637b83f10df9 0x33620c3c305075d))) (q (q (w 0xd4e1968a090152 0x15121f8c0390535 0x114401144df865a 0x151622280228a87) (w 0x394c1d5825706d1 0x28243cc89d514b2 0x1ab46744257865a 0x1d9c3be825709de)) (q (w 0xebc15f813b0056 0x1e644ea8a590612 0x23fc4a788d71412 0x2a44ae82790c4a) (w 0x163c25c4257865a 0x32144d689ff0be6 0x26f427782cf15e6 0x21cc12b8a7d12e2)))))) (q (q (q (q (q (w 0x18941fa893d09be 0x3924049891304f2 0x150c45780a912ba 0x8c222802311f6) (w 0x7f40d088388a97 0x253c46b88af1bca 0x1c64228891311fe 0x1c9c0368891084a)) (q (w 0xf041de877510e6 0x295c1868a910786 0x25bc011893d065a 0x9e431288ff11ae) (w 0x111437bc8fb1226 0x1123c8c54b0046 0x35c3bb82a90996 0xc343ba87330a7a))) (q (q (w 0x1cb43d74045865e 0x132c0bb8583008a 0x2d2c3bb8609003a 0x25b429e8f7701ae) (w 0x1ccc47f894f12de 0xc344ea8775148a 0x23ec13c8851065e 0x132c2c182e8803b)) (q (w 0x1a6c30480d50552 0x3ddc06b8b4b0eee 0x1dd452287330a7a 0xcbc18689d51016) (w 0xebc1d8838112da 0xc343b88a4b003a 0x152c3c88851065e 0x253c46b896f04f2)))) (q (q (q (w 0x7647d891311fe 0x148c29284e71a15 0x102c385404593fe 0x5de2778c8f0bee) (w 0x24c054895d008a 0x744b988fb12e2 0x1160118543115e 0x1234154c4a316a9)) (q (w 0x2a9a0bbc17713fe 0x23fc439810f0786 0x2dd2174c8af1226 0x2ce46b5867d09c2) (w 0x19e40bb895d12da 0x1143d387c5102a 0x23fc4a788d712de 0x22bc00e897312e2))) (q (q (w 0x151449e832d0a86 0xde200ec02311f6 0x12c47304045823a 0x18220bbcaf309de) (w 0x37f447c44cb8a7a 0x1cec44887490282 0x175c20d8433142e 0x12043d787d70e1a)) (q (w 0x160c280867d098e 0x14f4265869b0d3a 0x20540b8896d1e0a 0x39243d382e90fce) (w 0x24f4196801d10a2 0x8c2a188af0a8a 0x23fc4a788d712de 0x35a00ec8fb1226))))) (q (q (q (q (w 0x1cac4b68f05003e 0x295c03381351072 0x392447c8cff135e 0x244c4a788d7115e) (w 0x1e644ea8749065a 0x1e84522879f0e62 0x23ec00e83bb1412 0x8c228885111fe)) (q (w 0x244c12b86f6803f 0xeec22d802307ea 0x257206bc8fb003a 0x17dc3dd84ef180e) (w 0x5040ce80671bfa 0x235c55381fd0616 0x27543a4832d129e 0x1e7c55b8799152a))) (q (q (w 0x23fc50487a1148a 0x2a40bb895c84af 0x224463c82570126 0xeec47d891300da) (w 0x25b406b8973003a 0x8c00f8543115e 0x1b60ce8dd0803f 0x43c3f781fb12ba)) (q (w 0x1d242a188af003e 0x23ec47f8a090f32 0x24f200ec01d0776 0x76011801d088a) (w 0x182a00fc3830e35 0x113c00e40d78a66 0xb4457c401d8046 0x95e1528bf882ef)))) (q (q (q (w 0x165425a803f032d 0x123428e8b4505d2 0x2db431e85051c92 0xacc516831f071a) (w 0x194c74382ab056a 0x25d4581897104c6 0x10b438642a5803a 0x1a04645877b05a3)) (q (w 0xc7c32089ca8707 0x24f415283828903 0x23ec33b8451088a 0x1a04011861300fe) (w 0x1a92152c01d12ea 0x3a721c1c6a90902 0x8c2048481803a 0x1dec2168480896b))) (q (q (w 0x12d4152451d8046 0x12d62c685f4854b 0x103c57e885106ee 0x2f74386893d0836) (w 0x25c447f80231606 0x744ba868111f6 0x19cc277895d057e 0x744ba8af90d02)) (q (w 0x147203fc2a500fe 0x9c51682cd056e 0xa9400e897515f2 0x8203fc07f0046) (w 0x2e54195860915be 0x2574428896d0136 0x2a544e28731148a 0x1e842948aeb06ee))))))) (q (q (q (q (q (q (w 0xe0c3cc879d0f3e 0x10cc38284631122 0x23fc4a7896f0836 0x375a010c6cd12e2) (w 0x25d41dd8a7d0cba 0xa962a2807f003a 0x25d4166c4311b71 0x17d21c1c023003a)) (q (w 0x311228ec6bf0826 0xacc2c586a7156a 0x19746eb8a9b0d8e 0xacc6c945438da6) (w 0x15ac0978cec8a97 0x33fc17481310aee 0xe3415a88511c92 0x1b1c2a58d93063e))) (q (q (w 0x22bc03f801d12ea 0x101c22788fb08a2 0x10b43bd82a50866 0x24f424083830046) (w 0x1b5c01042b58a8a 0x194c7a189728043 0x25e401082b50c82 0xa94231879d0a86)) (q (w 0x10b4203877b053a 0x23ec1c184810836 0x23fc2a2893d089e 0x744ba89711226) (w 0x251200ec02300fe 0x17043d74021901e 0x31543dd40238b7a 0x167c23f855d18be)))) (q (q (q (w 0x1f7454a8a6d1cc6 0x7ba03fc4970c16 0xcd479642a581ca 0xad623284630662) (w 0xba621684311319 0x2602198c9b308c5 0x5a44044335843e 0xf14491416182c2)) (q (w 0x36464d4383926e 0x28221c6c91f1176 0x247c4a489a1078a 0x150e754893e8903) (w 0x1516130868f155d 0xbe22a5c32d0611 0x37b4016455d968a 0x170c136815d1332))) (q (q (w 0x172c46c87ab0f4a 0x14e4260898f12b2 0x14a44d0853312d2 0x5764ec887c805b) (w 0x158a260c66f0639 0x175e2d185a50afa 0x216a341c6831761 0x144606c8b4b0a22)) (q (w 0x29144a485bb1306 0x115c06484810f42 0x112c06c86e308aa 0x30ac2b28c1a8d7f) (w 0x175434d887d0cfa 0x260c28889bf005a 0x1fcc55b8a450d7e 0xcb43cc879f0f42))))) (q (q (q (q (w 0x32406c899d0902 0x2524228845508ae 0x21f2240c6e30896 0x170c2ea89771856) (w 0x1b3420d858d14ba 0x364581870d1836 0x115448f83c50dc6 0x1204340844b1292)) (q (w 0x7444ed45119306 0x36462b85bb0a52 0x252422a891f078a 0x14442dd84810896) (w 0x4cc22144819306 0x1c3458a82f51622 0x1a045168d930a0a 0x11444c8864f168a))) (q (q (w 0x112c22b84811342 0x1afe22b86e48a23 0x144437bc61308a2 0x1e642708d908a23) (w 0x119c33b885b0d42 0xe6c18f8f5106ee 0x1a0435386a50776 0x3d843278c51082e)) (q (w 0x144417c85130dee 0x32406c89911306 0x2684225894908ae 0x1c9459c42f98902) (w 0x21f44c18f630a23 0x264433e8687190a 0x12044d08455123e 0x32406c82f9133a)))) (q (q (q (w 0x1a86225894908ae 0xafc54a8bfd0ced 0x106c7188afd0f32 0x351c55146f78e1a) (w 0x1a6c40a87a308ca 0x2674196867d0cd6 0x32422880d905f2 0x1cae225894908ae)) (q (w 0x19fc3ff82550c95 0x140426385830f5a 0x1a6c34e860b1b52 0x1e7c3d08ab7148a) (w 0x1cac386841b1c62 0x263c4ac8f5d1306 0xbe44ce832d0902 0x252422b80c901b2))) (q (q (w 0x2a8a12ac6250896 0x1bec23286dd1cca 0x122c40a83bb0f46 0x279c3208f5d0d3a) (w 0xcb424089a118fa 0x114406c82f9133a 0x112c4a484570192 0xbbc33a448184aa)) (q (w 0x12043508de10e1a 0x95622b845104aa 0x11441b1c45706c5 0x8245cb87ec8903) (w 0x13bc70d85f719e2 0x9544b4845108ae 0x11941fd8a0084ab 0x1a6a350c7a314f2)))))) (q (q (q (q (q (w 0x1c34395c67d1eba 0x184c24089690836 0x9544cc86a1102a 0x252417c899d065a) (w 0x247c22889350896 0x36422b80c908aa 0xafc39586748e5b 0x1a8440a872d0eda)) (q (w 0x24d406c848112d2 0x9544cc82790c26 0x25241968455123e 0x32422582f9133a) (w 0x25da12ac45108ae 0x3d4c0fd42f993ca 0x149c0ce8559091e 0x2f22240c5f70be6))) (q (q (w 0x1e6c56b8719077a 0xe342b7809f014a 0x364474898f12b2 0xe3648f82551176) (w 0x1302395c41d04b1 0x1d8c29185250082 0x114c1a080bd1c2e 0x18c451640418a92)) (q (w 0x152475c8b550c26 0xbe2020caa10082 0xbe64c88131028a 0x6746c98bd71efd) (w 0x163437585f50c82 0x22ec06c8b030d9a 0x27143cc874904aa 0x184c1f244c18f3a)))) (q (q (q (w 0x32dc34089911b6e 0x1cb60cc887c87cb 0x3a8c71582bb0262 0x10dc37e889b15b2) (w 0x22ec234843d0876 0x1cee223891f04aa 0xeec5128135030d 0x19045e286fd10fa)) (q (w 0x95445d86970d36 0x11240648447123e 0x28940498e46830f 0xfb41f5887d15b2) (w 0x11d465186fc8ef7 0x61c29e885b0ef6 0x111c48f82551176 0x38ac44d477b8cfa))) (q (q (w 0x216c11e823b10fa 0x1b740c3877b0a7a 0x22ec386870b0cfa 0x61e223891f04aa) (w 0x61e0c3846d0e75 0x4ec0a08b5f03f9 0x11b675181a3184e 0xb3c5d483190195)) (q (w 0x13bc33b8041192e 0x10634082551322 0x32e51083fd15c1 0x100c39dcf7108c9) (w 0x1dee05480cb07f6 0x241c19d8b1515b1 0x95445d80d90ef6 0x1044b48681126a))))) (q (q (q (q (w 0x28b401382b7063e 0x2b646008ca68f23 0x11cc74c846b0dca 0xadc3c889490892) (w 0x3a4a3c8c027145a 0x4d439647a588d6 0x9bc1498aa9007a 0x1dda396c91f120e)) (q (w 0x18f44cc8ded04f2 0x38044b480a90e5a 0x241c26b84cd0a8e 0x3ac6738529123e) (w 0xc7c06c835515b2 0x3ae4c88a31133a 0x1bf455f86e10e15 0xd5613182b70692))) (q (q (w 0x28c41aa8ecd01d5 0x11c422384491322 0x1822075c46f08d6 0x29142368607005a) (w 0x202c40987510fe6 0x263c4ac88e9102a 0x14cc1548968805b 0xaa634c869b1bda)) (q (w 0x7a443e81ab03c5 0x271444d8adf03de 0x12f4154880d005a 0x1b3436f83a1091a) (w 0x34422d80d91322 0x3b4456c86dd1342 0x1c346628cfd0cfa 0x247c22489070e16)))) (q (q (q (w 0x11ac238831f088e 0xb6075899d08de 0x1d444d7840303f9 0x14f434d881514f2) (w 0xd2433e885b012e 0x26744c1802d0e1a 0x36418f846b0f4a 0x112448382551b82)) (q (w 0x3e0c4b4402d926a 0x268437085d5191e 0x2b6443e83eb026a 0x1c341cd86890746) (w 0x239a075c4750e16 0x2a429981fd153a 0x33c412d41ab81b2 0xb3c2778e3d0076))) (q (q (w 0x17c27242a996aa 0x96c1d1c7b506ab 0x17dc67888d91b4e 0x138427c84bf0b06) (w 0x145c28c860b0c12 0x1d343a487c10fba 0x25a4054853303fa 0x226c56c81a30552)) (q (w 0x256421e84370876 0x241c6e080d9131e 0x11b612a89350892 0x1b84309855b1201) (w 0x2bbc2fb858d15e2 0x264400884f51e12 0xbc4480446f84c6 0x16340e286130dc2)))))))) (q (q (q (q (q (q (w 0x17dc2f98cf11902 0x11c6131844904aa 0x61c0988b0912ed 0x1e2c40581ff1936) (w 0x1f1454a85bb0ea2 0x11c427085171d8a 0x247c06c826308de 0x11b4662870b088e)) (q (w 0x241c12a8dc10152 0x61e29989350892 0x1a6c11e8239107d 0x1d44405887d03fa) (w 0x3b143e28a950baa 0x247c01680eb0a2e 0x1c3433e80d9088e 0x241c12a8dc10152))) (q (q (w 0x11be4ce85330892 0x271411e8adf10f9 0x7f4197874b10b6 0x13842fb819d0356) (w 0x3bc436e89a108de 0xb407580a9030e 0x3646e08447123e 0x1c34344870b0d9a)) (q (w 0x1124483899d08da 0xec776402d84aa 0x2d5416784ef1c7a 0xb601680eb92d2) (w 0x2dc2ab803916d9 0x20dc3098b97030f 0x6ae16b8c810fda 0x2e345778dcd137d)))) (q (q (q (w 0xbe45798b310c62 0x6ac57880750c26 0x111c48f8dc101b2 0x33c42f9802d0a52) (w 0x11242fb819d190e 0xd540e241ab84aa 0x180446c81c70f6a 0x182425f858309f2)) (q (w 0x1f7428b85190c16 0x7f43a687490f82 0x6740d589690152 0x263c4ac85f719e2) (w 0x11244838dc101b2 0x6ae016852904aa 0x326c0988a1f12ed 0x145c3e2875103fe))) (q (q (w 0x13bc2a789690152 0x14a40d584e109d6 0x9546e080d9005a 0x111c48f8449120e) (w 0x2ddc74f402d9306 0x1a04372870d0c26 0x241a016c449005a 0x3c4c04980a9063a)) (q (w 0x306c56c858d05de 0x18cc3868b031832 0x3641f286a71d0e 0x6ae29489690d02) (w 0xcfc19d8c191de1 0x36418f877b120e 0x252412a8dc1126a 0xd560208969005a))))) (q (q (q (q (w 0x1b946b38c1902c5 0xd5474381ab15f2 0x10412a8dc11322 0x130423141ab8f22) (w 0x114c20d891f078a 0x2684372870d091a 0x3644c883e5196e 0x25a4340802d1292)) (q (w 0x6ac3098b890082 0xbb41888ebc8083 0x6ac3098af90082 0x13bc6398eb88083) (w 0x241c3bd89690357 0x9546e080d9126a 0xbb618f802d1292 0x52604f814903f5))) (q (q (w 0xff420f841d0782 0x2a5423284670a2e 0x205440587a30ea2 0x25a47ae83558d36) (w 0x247c27084ef0cfa 0xc44229867b0cea 0x2564474831f05da 0x9546e080d9131e)) (q (w 0x1044ce802d1292 0x17745f742ed926a 0x30442478977075e 0x37b428a84970c4e) (w 0x18e452c8a951332 0x305c23386410f32 0x3bc21f2c0d91322 0x304443386fd0cc2)))) (q (q (q (w 0xf1443e89a1190a 0xc541f283bb0786 0xd5433e86750592 0x26444c7895911d2) (w 0x247c5c48041133a 0x25243bd890708a6 0x36412a8dc1005a 0x5240fe4355926a)) (q (w 0xff420f841d0782 0x1e8c3a8846508ce 0x19cc33e869b102a 0x247c7b2835509c2) (w 0x23a43bd890708a6 0x370406c898f12b2 0x2674016894904aa 0x5264b489350082))) (q (q (w 0x15c12d858d185d 0x110c77881e10092 0xc643868b150e0e 0xbb45c4802d0cea) (w 0x3da1f2cd8b00e2 0x1fb402480f303aa 0x9542fb8cf1038a 0x5744cc41d585da)) (q (w 0x37742468f25078a 0x1b7436f8aef1342 0x7143f68cf31306 0x2b642fb85f319e2) (w 0x19bc18a831903aa 0x252406c82551322 0x2e24020899d005a 0x362c229891f00e2)))))) (q (q (q (q (w 0xff4586415d87ca 0x4d41e18f270802 0x1545be8ad883ab 0x21f411b80f7055e) (w 0x264418e826f03aa 0x756229891f01b2 0x17d41c6857312ed 0x1f140d987510f16)) (q (w 0x24c05a85170fda 0x2dca0eac45303aa 0xa6424686691556 0x15456c8867049a) (w 0xf5c0c6818b0066 0x24c18e80f501e6 0x68c1ed887d1106 0x264444d8aa3166e))) (q (q (w 0x1c44b482ed01b2 0x57433d84e11b16 0x2e24229891f1eca 0x216c49a82551b82) (w 0x52419689070672 0xb44a48041133a 0x57433d84e103aa 0x241c0388f651b16)) (q (w 0xccc196833710b6 0x9546e081490672 0x1044ce802d1292 0x25a417689351712) (w 0x67464885f481eb 0x38405a88830fda 0x14a406c809301ba 0x1f143a8838c8293)))) (q (w 0x125c54f81451c5e 0x52418e8d0f12ee 0x368426686371332 0x267414689830a9e) (w 0x13841d2852912d2 0x293 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,14362787926),(15,2312442301262406305528384630046738),(16,886434588447054839993682411584),(17,123314123386405015691821122),(19,16174940336),(20,8377647825138995449960361045000223),(21,122406174417886809864421391),(22,133053860495474),(32,133057081720946),(34,1089987120515678387),(43,954875282531164297),(45,1049431081818857606),(46,12953460790),(54,1695771),(55,9150666050926625734753),(56,15168037003),(57,111611974123661),(59,15167774859),(63,155185875094005305429377127046687840534551),(64,11142099159290017587238),(69,7564029863616033464461),(100,1425454),(101,160950038534037874867708354574),(107,12987016787981637378080),(108,16241279009),(111,114910240563337),(113,136904768463029),(117,133054866538574),(122,8929242059554243952754),(126,708186330525489717430808944659),(129,465561775529117575319551556915063255744546),(131,34457485285851971472023562),(132,1103515515275239590),(134,846764701413171340),(135,963870386419859479),(138,98416425255046),(143,131953677172766),(144,8523188491806907154567),(153,10671595659),(164,448401253612335541885432163276423313987927613031533010899917020055047146114973727),(166,16308715667),(169,15235375292),(176,8855405529915917942896),(177,1026919682631098536),(182,963870386017198219),(185,63173310847861194681909393),(187,132506319282351),(190,114912724074666),(191,1080969475833340078),(193,133605092925618),(194,75264192533143952200892568),(195,72544072514005939560505479),(212,188022327369750),(213,124258706997422),(232,1974389),(233,14508844018487257410486286),(240,62871116281940435107168392),(241,3914960663802055172129359112839309),(263,864778000343957537),(275,864776900026572833),(277,83572547919905),(278,105563317993505),(294,91819019944070),(295,94018043199622),(296,113262180851790),(297,124804368777350),(298,16241647730),(299,2271889873848535090615370587144226),(300,14905419600110310195234),(301,92918531571846),(302,95117554827398),(303,99515601338502),(310,23757471843),(313,2089335797133173826439968242941962),(314,11437526317883373985814),(317,133605830877331),(318,10846928735012546469894),(319,10847144912192706764806),(329,819750800968704134),(330,1035927981531660455),(331,711654509541597217),(333,1035927981531652230),(336,932325396946477086),(338,56826044389951926367821961),(340,13960339625),(346,7870367244415686452791706793541649),(353,5903674262249404506251),(354,1342097980676988938),(355,1342104577746755594),(358,16174768301),(359,13960339598),(360,15839223989),(363,837765199746654346),(372,1080967826968477808),(373,8966158068998334627974),(374,1089995367121297522),(376,133055470870642),(377,1067478468093370536),(379,918831641232777354),(380,599232802117798418224710410263),(382,1121515068297052238),(383,130302598029450),(401,16309199036),(408,19647258430245742634549270),(410,1080925487582421023),(425,279798327561762288056119066655),(426,599231290185634529362787778608),(427,9150404801458388541468),(428,282270278373146871828672757766),(433,124258706997407),(435,11289920813158069854226),(436,11289920815357093109778),(437,9187564045975227605137),(439,117657945710681),(440,105563720744993),(442,837769598330101906),(443,1085492868750647441),(444,1089971177462849682),(445,75263602214811197378969750),(446,299616552525231908976138125329),(449,9150449853946866901047),(452,1695827),(455,136349643120727),(456,1482931),(457,716156463526002742),(465,213864340357195),(467,127558852329543),(473,102266997989522),(475,13097638680886774136866),(476,1080978823360110792),(490,927847086958428193),(493,2398346975798534291481),(494,869296444452053046),(495,1654867),(499,9187505471138766872729),(504,1035927981531652239),(518,133605831123131),(520,136905506963638),(523,1121530463808970968),(531,247606446115881701997610811420),(569,16712081601),(576,62569364289221816440053782),(581,34155991687204313848209440),(584,3579060206902842753046),(588,16712097965),(589,8486367051903113371681),(590,163425615864559321056148537350),(591,12027736550504451858438),(592,972895730905194646),(602,16443416730),(604,569517707961641409315949715604),(605,58034269170230913495998497),(613,12987016787981905428497),(623,34154552728566677006180377),(626,181424519471114),(630,13758849163),(633,74055413859582765645103136),(637,13245271208861257801798),(641,65288783476248604570755208),(644,932325396946477102),(647,1080969473349263407),(648,97020466474676741000929327),(654,134706483388595),(656,7933036814230610911367),(664,5829855740962542395422),(671,2028478670243140771177216585777168),(673,864774695634083871),(674,1117025214175510701),(677,11142342363015744405542),(678,7674696810111240904840),(681,131955422773392),(682,117112015798416),(685,1121521666105204940),(686,9187564041575570341966),(687,5903674262249538740366),(688,9187573055373639557289),(689,1522279351851835410),(695,10551929453568162258970),(701,136353804386393),(707,16617236399593237087901235419493253126),(713,14027432124),(718,8701861847966236941350088009269262),(724,8929242063402266329202),(728,972895731307823254),(743,8597218685024632193230),(747,103375628089502813068115986),(748,9150422813660022513722),(753,53199119357155448965939336),(757,136354006220952),(758,7626485626920758319577906935300162),(764,9150449805020680085568),(768,30226576963107594317611036),(775,15838961803),(777,16242229475),(778,3579064710499651502097),(781,16174653597),(782,1876170),(783,16175112400),(790,9150512907648506642489),(794,108202698242195238399959087),(797,8560329705973257461929),(803,1292558934397468686),(804,14206428078128464511811598),(805,13282196222757367775272),(806,2434166482744992868098160277864488),(811,10551893420373029634070),(812,1040442028130115750),(813,11806461178465904492561),(815,1085494518957547689),(817,1117024664621465800),(818,1080992019110232232),(819,74962293209726508034818248),(820,1117024664621220008),(828,1679547),(831,4021809089018348453932),(833,75264524628592571142758605),(834,132504708554922),(837,16712098028),(847,1933373),(848,1072087206259336866963938205728),(849,1121528809910419486),(855,931039112868091513011654033446),(856,118211593429015),(858,93696068076206599713513494),(862,1085495067438227601),(863,132506319274143),(865,133606166421685),(868,819754099772031030),(871,13872496542212319518776),(872,35365286459710967164330002),(874,1121529912375025817),(880,1117027414004367540),(882,132506319274158),(884,1085497268139008167),(888,7600878300365559554063),(889,963870386016215063),(890,9039881982802352586920),(891,4786928465092103986609724558811150),(892,1121530463808970936),(897,34458075586175828362805306),(905,14351864145614343323654),(906,8486466158039661658246),(907,14499438098204019736582),(908,14315123789751604543522),(909,2312442300355490579888528234397714),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,1508763056686546982),(914,3023169),(915,3514655),(916,10552379826725038841878),(917,1000285777286429109445917474850),(920,3481873),(921,3514641),(922,133053121257526),(923,14499591230488700059682),(924,15839109291),(925,19647258394216945615585294),(926,108202661326189092844003375),(927,3449113),(928,3547417),(929,1602473784304346536324238242103311),(930,15237406969485557424159),(931,136905507004598),(932,3383583),(935,12654903319466762240025),(936,3547423),(937,14794739135668052885538),(938,26576044090),(939,32946918275615548856664098),(940,26844479546),(941,27112915002),(942,13892796555),(943,3186983),(945,1085497266461343889),(946,3186987),(948,2804242901064694980618),(949,27381350458),(950,19647258394225192691089440),(951,616566683599825468032627966121),(953,3481903),(955,34155991687194967395319822),(956,3186995),(957,23878683279857277890461727),(959,10588822942266880737311),(960,1589801458478759958),(961,1080977169931051089),(962,1121523314097250473),(965,3547447),(966,7674566190327542120463),(967,3383611),(969,13872496542762075086873),(970,1116992773347090489),(971,80273610948675),(973,117570471193471488694116358),(977,3547457),(979,71946493676246668789299004826024402958),(980,14647165200672710262850),(981,3187015),(982,14942313105852063088706),(983,15052993570294320398402),(984,3252579),(985,1116998270905163831),(986,3187019),(988,132505581273289),(990,1040450275608019079),(992,3481935),(993,3514703),(995,1292586425275514912),(996,103915124400186),(998,29319845686869884500394006),(999,3449175),(1001,3514711),(1004,16175014089),(1005,711649014735487006),(1009,279807093454708262015361998880),(1010,11437508310082001494038),(1012,3285347),(1013,1035908187906162790),(1014,1089951383434608754),(1015,10551893420373096783894),(1017,3383655),(1018,2941263),(1019,1400676665629884454),(1024,86441406191725022686732313),(1025,111526358554691710335696904),(1026,124808126873734),(1028,1080944184179867760),(1031,13208413754460270772294),(1032,47153494035810483368894497),(1035,136903694655641),(1036,222109201236019),(1037,16711983320),(1038,1116972981198831736),(1040,1896081971361808440),(1041,3579060201952221806617),(1045,299616552525258930575983132742),(1046,6936750478822166659216),(1047,1026919683100868776),(1048,11806208973589243494429),(1049,3579060207452397232153),(1050,1445717610041311280),(1051,13893214378),(1052,117570471175457090184601610),(1053,1121521666105204923),(1054,1581102),(1057,133605831123122),(1058,1026932878649581715),(1066,810742502202146832),(1073,132500950171782),(1074,684627416971264024),(1075,136903694680245),(1083,1117019163707097185),(1088,8486322008206566809616),(1089,24181431311140196295327758),(1090,16926990841650492131713038),(1098,810742502202245148),(1104,23879015370781403396653070),(1105,127004197142558),(1114,1031429878388105249),(1119,1417373),(1120,16308994229),(1122,819735405792378934),(1124,837749804301860922),(1126,864771402066083904),(1128,133055269953741),(1130,927821796849270862),(1132,14315123807345938333762),(1134,80273610948704),(1135,73752444949302858809950342),(1137,1040432130444902538),(1139,55500177449428805461282218508225339406),(1141,1445722007819452472),(1143,299615645461891771489036132384),(1145,1121523865061089449),(1150,133606502006965),(1151,14362001441),(1153,1121528812930728141),(1154,136905372663977),(1156,133053793386560),(1172,963872582959571002),(1201,14362820694),(1220,1035926881885814886),(1222,1080962878159519856),(1226,1116991675178483832),(1233,133605160050886),(1234,200118431744044),(1235,864786795631353905),(1236,12322934001327489499206),(1237,1026940026280878283),(1238,113813011112078),(1239,11142342353119804121105),(1240,2629919),(1242,255042247670909137507758366745),(1243,31435871654537908059422734),(1244,1117019159009239136),(1245,1116998272918749241),(1246,113813211979918),(1247,1117025762857664601),(1248,2941215),(1249,1292568830941724704),(1250,3449209),(1251,136905372786864),(1252,36574286156377732552261664),(1254,3088753),(1255,1117012018828288152),(1256,133606233923782),(1257,1026940026482163865),(1258,3383599),(1259,36574286124867380446691360),(1260,299615645461932312132019552281),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1263,13872496542763753201752),(1264,2892063),(1265,279803768724178316658479456278),(1266,8523422700980246069390),(1267,1121523315976634537),(1268,36573843430029008950460454),(1269,1085491767695327406),(1270,8855148803293056737310),(1271,594245071879327059109264850984),(1272,3481959),(1273,36573843362457421347078166),(1274,1720527),(1275,74962256293719262832951494),(1276,74962256293718157952106630),(1277,8412692695292820635790),(1278,3023183),(1279,1026937277300465809),(1280,11142297321521979711530),(1281,75263602025642968384438408),(1282,134706483790026),(1283,3023151),(1284,11806425149669892284448),(1285,1026944974083186888),(1286,64383048328715367900954771),(1287,8855301932278463569979),(1288,12987016787981636935697),(1289,8412683683694915035271),(1290,105563720646689),(1291,1020099166546597742856454406176),(1292,1094477525801844870),(1293,11437526296992653131814),(1294,13577348635934796931113),(1295,118211527385238),(1296,14508844018487257410519054),(1297,70126220951324129169359015),(1298,10551974489564368805902),(1299,31131869222130632009891854),(1300,1085464278830661662),(1301,2629947),(1302,16175136976),(1303,16241844288),(1304,125358889902268),(1305,29319698112917294823981070),(1306,1121523864993988761),(1307,136905506832562),(1308,16175087818),(1309,19647258394216945615552526),(1310,103914385440826),(1311,12952387614),(1312,1589895470011703334),(1313,6752269527285920596103),(1314,3514721),(1315,2892097),(1316,255041945181199821217651351566),(1317,3449143),(1318,65288746528717261354746001),(1319,7637726759670443630735),(1320,86322065752122),(1321,1040449725382910154),(1322,67132504457827065467285634022837059613),(1323,34154552733070276633559054),(1324,3383607),(1325,36574286156372784414244886),(1326,36574286084320138514333728),(1327,11843201539279130247199),(1329,2810167),(1330,195611453197918226425913270294),(1331,229),(1332,2810143),(1333,26599578080260235488083990),(1334,3383639),(1335,3088727),(1336,1292563883072307222),(1337,10588705850325903794198),(1338,1292563332980850710),(1339,7896026205551691227270),(1340,3547439),(1341,2810191),(1343,1117010367546597430),(1344,12654903332112488210463),(1345,133055269781590),(1346,4381515510643743258064598974210183),(1347,136905506881720),(1348,118761685434515),(1349,7084265876919165763648),(1350,9187573048773214306472),(1351,133606502359210),(1352,19647258394225192422604814),(1353,8486466157489234174016),(1354,3383631),(1355,2892111),(1356,132504909906065),(1358,2744607),(1359,100949475365906288218857546),(1361,8929061886975671803965),(1362,13208413754460270542886),(1363,19647110820264355939139598),(1364,14508844000472858901004302),(1366,8892141388778314014750),(1368,8486340030308973068315),(1369,16711983288),(1370,132505715417264),(1371,3481969),(1372,596758433233301074223644999712),(1373,13577348635934461657136),(1374,13557538989),(1375,131955691233424),(1377,11806208971939372072977),(1378,6494024117452704669832),(1379,1116998273120780461),(1380,7084382987553988771984),(1381,1026938926702100680),(1382,968387732895285383),(1383,65289669010057027776749704),(1384,1720525),(1385,113808983597127),(1386,16624574905800796888285198),(1387,2028404386284037923462673126735878),(1388,1089970077414260850),(1389,1693488165703065656),(1390,6862832853051513225232),(1391,13872496542762679066649),(1392,19647258394225192691040270),(1393,87421577379936),(1395,1116976274834137143),(1396,127008761258150),(1397,1085492868750647503),(1398,13208332681418425950255),(1399,1103514963975757970),(1400,15167873163),(1401,13893157006),(1402,8892393606303452627088),(1403,111225640025575111036100625),(1404,16175087786),(1405,958573),(1407,1998909),(1408,10588976081697312604185),(1409,1999089),(1410,7084261359569871495198),(1411,118211057508499),(1413,279794095952431733781381193750),(1414,19647258430258388293386262),(1415,8486470663288824971407),(1417,14094393491),(1418,1933493),(1419,505136361888353159748890296458),(1420,56823682846371937645887520),(1421,111232981829703800906448928),(1422,1085497268072218825),(1423,71635164107590728847581198),(1424,14094557338),(1425,16711852220),(1426,1080959577744744497),(1427,968361341193633816),(1428,3023191),(1429,16174678097),(1430,133605092835482),(1431,3449191),(1432,1040449725315760270),(1433,7084401006900703273116),(1434,968389382498336903),(1436,111225344855148633803726895),(1437,13872496542762007986201),(1438,31435871654542306642878486),(1439,34155733468823776454246414),(1441,1042418959786412277015595376678),(1442,132506453745868),(1443,977398780709625990),(1444,8892357580805170086086),(1445,12987016787981636993041),(1446,29319698112943136233275424),(1447,133605160050838),(1448,1679514),(1449,16309199002),(1450,13960339654),(1451,1121530462063894697),(1452,136905573990569),(1453,118211594494102),(1454,6715263390866586460175),(1456,1080982122229792827),(1457,1292581477406097430),(1458,26599578134303431016529942),(1459,133605830910133),(1460,16309215434),(1461,10551929440923711389721),(1462,127007620407462),(1463,134156727935186),(1464,16926990841650492131688462),(1468,240186966941167111731060932625),(1469,29319698144468883111936022),(1471,98967590600800),(1472,10551803340134145040406),(1473,133055269994698),(1474,1040449725315334291),(1475,114363102093451),(1476,1851597),(1477,15168299213),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,26599578080272879938953242),(1481,15839084683),(1482,12987052816778052313120),(1483,8929156479064548163719),(1484,7896044219949998620695),(1485,133604756594787),(1486,11843318655411645177888),(1487,55616491349509745386070151),(1488,7600923328665922953231),(1490,116009685147786),(1491,118761685926023),(1492,114363102478471),(1493,10551785325185745502233),(1494,972895730905047175),(1495,247605539200120032794440384522),(1497,132506654679185),(1498,747778050492341194612722188326),(1499,6715331001493094449206),(1500,12281397278),(1501,1661876646850478150),(1502,61146942257473754413815136910865662018),(1503,1040455772629491847),(1504,36574286156395326617550880),(1505,279803768724178326555694850080),(1506,1121523865061171353),(1507,1302574),(1508,11437373169657520209951),(1509,133605830647955),(1510,1261643),(1511,1040450275608510671),(1512,1121528814205984976),(1513,14564319433),(1514,36574286084320138514137113),(1516,1504311682318065678),(1517,96718234826095207838384153),(1519,1261651),(1520,679963),(1521,5903665253401217884300),(1522,26599578134303431016529945),(1523,16308936861),(1524,34156139369251542462447686),(1525,14295916732),(1526,16376094877),(1528,12618009843415447429145),(1529,153824246800682805358604214570015801966618),(1530,10588976082247068614688),(1531,12655011418502538395680),(1533,13557522591),(1535,15906521293),(1537,1121529913180627159),(1538,819690869933482013),(1540,1067478470241165512),(1541,13624639659),(1542,1654811),(1543,614427),(1544,1121526064889823432),(1545,1085481872358776937),(1546,26297051477464043292450830),(1547,34155991687204313848217632),(1548,1974453),(1549,136355684122836),(1550,118211594018951),(1551,14094393501),(1552,133606837739722),(1553,5903674262249740050567),(1554,827042477460455760500823244872),(1555,123314123386407213708361757),(1556,931039717331005828323848421448),(1557,972895731106177177),(1558,15839273117),(1559,14094147731),(1560,15839142061),(1562,70427898814747242860322966),(1563,534854176828936409132123234440),(1564,136355684122841),(1565,1544778107864006670),(1566,1085494518957547718),(1567,132506990485703),(1568,132506990485680),(1569,614091710584567810178229362838),(1571,12987449133545864831007),(1572,819741997224173593),(1573,133605831139541),(1574,1950076232918024206),(1575,133605830860978),(1576,1121528813870317752),(1577,1661872248267030542),(1578,8296332496021207130562548075782162),(1580,6774572421017909044438524787998786),(1581,16175087821),(1582,14564368591),(1583,12323911273100780077126),(1584,62871706699349633019265160),(1585,118761685434439),(1586,8560329705972183711912),(1587,297137347494716231541116469282),(1588,4464548965583463874585),(1589,851282595832750218),(1590,1094492920508293259),(1591,39880044870635198900265773264640671774),(1592,133606166577322),(1593,15168258187),(1594,133606837870803),(1595,1302667),(1596,1532043),(1597,1026937277166215368),(1599,132506319446221),(1600,1017924578943811722),(1601,16309387477),(1602,1121521666105114777),(1604,125358554284220),(1605,1532077),(1606,16711639221),(1607,16443416783),(1609,16174981331),(1610,136355616858326),(1611,132506453680335),(1612,123616834470152191827386402),(1613,10551929453568162258958),(1614,819717260024864822),(1615,16175136849),(1616,819750800968704143),(1618,134156727894231),(1619,9150675064174335721653),(1620,114363102126219),(1621,133604220297363),(1622,9187564043225576104141),(1623,9187564043775399035049),(1624,136354006221005),(1625,851282596369686674),(1626,240186664156269352916145717279),(1627,16174882992),(1628,34155991763778153507848224),(1629,34156139369260888915304480),(1630,1040445326933483655),(1632,16308740243),(1633,515044717463179285298995609736),(1634,1679548),(1635,132505044123793),(1636,1117012018358452376),(1637,136355684163789),(1638,1121523865060974745),(1639,1121523315305160857),(1641,8412683685340961161351),(1642,13893066891),(1643,936862535436583047),(1645,123615100291544634567647238),(1646,117269494144196338226946082),(1647,26297162157915291007500302),(1649,710614156725252678529719926816),(1650,133605831155925),(1653,133606166700245),(1655,8412692690893095698486),(1656,1654931),(1658,106115086336030),(1659,100059853537310),(1660,819708462119526417),(1661,34155733468823776722681870),(1662,1450157),(1663,2398328957001978265617),(1664,127243907148985244444270679),(1665,15168282794),(1666,132505111339181),(1667,61661120465599488792330378),(1668,7084369463005371957271),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677863374870),(1673,941365585442832528),(1674,8966135548799832473746),(1675,8523413693231168536719),(1676,8486470663288824971398),(1677,133605831139506),(1678,8966135551548611543186),(1679,411078048925822023393198867443441444667426),(1680,8523413684433464967302),(1681,160950038533970314825782403086),(1682,968391031765778567),(1683,941366135332012048),(1684,7711671320714378879023),(1685,1040445877024710791),(1686,1040450824424702118),(1687,12322861933837510909966),(1688,1040455773166624934),(1689,73450766964290252902662348),(1690,15168299178),(1691,8855274904080005603375),(1692,13557383277),(1693,65289853522512868277403784),(1694,11031603344631304355874),(1695,1103507265045233832),(1696,1044962121573064870),(1697,128107534688406),(1698,1445686270402904102),(1699,13557293213),(1700,13556883499),(1701,10671095862),(1702,1035927976296177703),(1703,1094500067468443802),(1704,14295728282),(1705,1121528813870399654),(1706,1040450824827379878),(1708,711647911263723535),(1709,927828394320977935),(1710,12617969311018801094687),(1711,100949106403997718168330257),(1712,7600896314770914394139),(1713,8855274911783164182555),(1714,160949132097932079029763121166),(1715,132506319184045),(1716,26296202859679909463449614),(1717,12322934001327489499150),(1718,827016490278240978391219650574),(1719,7600923311624432263215),(1720,911186135677808726171221499951),(1721,279805884750272098667825020966),(1722,7600923336362504347663),(1723,133054732910670),(1724,837768498281513018),(1725,810742502202261534),(1726,864790096045736000),(1727,8523413693231168536710),(1728,133606166544550),(1729,8486466149785069477952),(1730,133606233923750),(1731,779210707002671249),(1732,15168020650),(1733,15168037037),(1734,55617266144289887205113992),(1735,62871706577759590912499848),(1737,16175136944),(1738,73450730012249808406995078),(1739,136905507045564),(1740,7600878270131204579382),(1741,435806883542358030672054009992),(1742,65289927304997658451706002),(1743,815239504021635225),(1744,130307765969102),(1745,8892141388779454971934),(1746,1286283),(1747,837756402579759239),(1748,12987016787981905813536),(1749,13577348635934797389872),(1750,111225640025577860217970735),(1751,65289410570967669760229521),(1752,26599578134329822517215302),(1753,136905506529437),(1754,869298093518282912),(1755,1121528814205984944),(1756,16174776493),(1757,136905036882101),(1758,945858186933665938),(1759,64987622063119905343111321),(1760,133053390503966),(1761,2914887322415409610766),(1762,136905573990581),(1763,16376537276),(1765,133606166700233),(1767,14564368572),(1768,1695898),(1769,837770147548979338),(1770,8855364996965891448886),(1771,136905507012792),(1772,7084252339176946802713),(1773,119311374590104),(1774,9150666051479267508390),(1775,1098995421160833113),(1776,1062973769357050028),(1777,1085462078800461854),(1780,927820695659610193),(1781,9150296691430516383774),(1783,1035945575932084363),(1784,1360182748199043086),(1785,6715326496793754263686),(1786,124806650757288),(1787,1026919682631073959),(1788,931005871798895159290219675704),(1789,133605160050823),(1790,123615100178952994481725446),(1791,13557522589),(1792,136903225057464),(1793,122407429003676895716900930),(1794,15839437011),(1795,5829869268256850755614),(1796,8486430102296889712670),(1797,4464580488031405129753),(1798,11437499272096421175318),(1799,927840490828922958),(1800,8486430115490425069607),(1801,9150620988537844391975),(1802,837768498281513075),(1804,75264524642109965081100456),(1807,16309215386),(1808,133605092892873),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1812,3367548648892260790728930442054176270729756678),(1814,15168135341),(1815,11474266671000689623062),(1816,11806425149670160719904),(1817,11806208974138932191257),(1818,11437247068317056942099),(1819,519961113588271208292870783007),(1820,927794302950825999),(1821,23878056036510077672480790),(1822,13960339595),(1823,8855301948225745174700),(1825,12322888959833724805134),(1826,132505111371921),(1829,14429937811),(1830,15975317252734481530905),(1831,11806461196059701379097),(1832,1396207697464320050),(1833,91284893901607603404111910),(1834,15167996043),(1835,6044886001461046055642087851098151),(1836,16308986003),(1837,123617129618052973334986786),(1838,1695891),(1839,13960339471),(1841,68623707732133345900019043124610875426),(1843,113643491624268673533354039),(1845,9150512902143969075257),(1846,8855401009271242760281),(1847,13960339591),(1848,1116998272919207993),(1849,13892698183),(1850,8855473044873370263623),(1851,132505044361386),(1852,15839371434),(1853,16174915754),(1855,927847086824210465),(1856,41210449345230768672792641907717226632),(1857,65288783422209257534333078),(1858,954879131560116373),(1859,132506654736553),(1860,105565599457344),(1861,1026919682966642856),(1862,6862891410292029530143),(1863,16712097980),(1864,8560181065193173598266),(1865,1974460),(1866,15237276345301798739990),(1867,151046518514938761147261861910),(1868,16174817453),(1869,7600761173241753772063),(1871,124807523311784),(1872,7600896314764337471503),(1873,10551974491763392094230),(1874,86871888756769),(1875,111611772813446),(1877,711652310518341665),(1878,55616380669045303128760456),(1879,711654513232846881),(1880,132506654875817),(1881,9150512885652569923662),(1882,869295894763380881),(1883,86441406191734919298015257),(1885,75264598406561664846864536),(1886,1085491767493902508),(1887,13893156945),(1889,1040449725315760209),(1890,279803768576604378913216659487),(1892,1040450275608486038),(1893,1080982122230399088),(1895,7600743167640612773912),(1897,34155991763778151293124625),(1898,1040455771018895529),(1899,1017924576259162246),(1900,8855328947281171587153),(1901,133605092483211),(1902,102264246001680),(1903,133053390389264),(1904,102264782872600),(1905,133053390454808),(1906,1531950),(1907,8560307172581151916090),(1908,188030850195478),(1909,36574286196933771584536624),(1910,1089982169760186482),(1911,702614320642777113),(1912,1089973376486047912),(1913,16241868896),(1914,13893156879),(1915,131953878524016),(1916,133057014612080),(1917,1117024663345430617),(1918,136351925076083),(1919,136355683713144),(1920,1117010367815032890),(1921,127007485706375),(1923,75264635318065312367788238),(1924,1720459),(1925,534854175943384603354314457224),(1926,6862891440529069260833),(1927,100949475365906288218857486),(1928,299615645461891771488432029721),(1929,7747992842361058353166),(1930,864778000075071521),(1931,118761685377159),(1932,7084387477404552478753),(1933,927847086018904097),(1934,1040450275608043655),(1935,55616380669045303061651592),(1938,8412683683695116361863),(1939,16926990787607296603275286),(1940,65289927079803932852248712),(1941,8855364983771751915550),(1943,11806425149670160793647),(1944,4381461043096104420541146531512456),(1945,96723215973969593341706272),(1946,8892168412026620747834),(1947,7747988333813628657678),(1948,909829390988296291),(1949,8855473083357954695207),(1950,6125797787819870336855373083172906),(1952,195611453197918226425913270297),(1954,1080949679992610849),(1955,1116979577060073505),(1956,819741997962543137),(1957,4178651795082777512440015679045646),(1958,10588940040805330313248),(1959,8782716688776668839248514517295126),(1961,1292580927314640918),(1962,12618036865013211848726),(1963,8560262142083443318919),(1964,10551893412126692392977),(1965,1040449725382910157),(1966,1089933789570408527),(1967,279798327561780294207553060881),(1972,1445708812606111776),(1973,1499182),(1974,11806740428032691372064),(1977,133053457252406),(1978,100610615795727),(1980,12322785372643577421855),(1981,10588940058398791647246),(1982,10551803340134145040398),(1985,279803768576604364068803043350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c0a28e2f0761 0x18dc687899912ee 0x368413784cd09aa 0x29418e8ad70a9e) (w 0x68c4418093013e 0x263c4ac81491136 0x24d45c48dc101b2 0xcdc199807105da)) (q (w 0x13841aa833910b6 0x26744b480f50a52 0x116433a89490082 0x52612a802d074a) (w 0x1e6409a8e951619 0xeec1f3846310fa 0x135c26c8c1b057a 0x106c778854f090a))) (q (q (w 0x19bc18a870d162a 0x370406c89910292 0xbb45c480411292 0xe9422c8d8b01ea) (w 0x52649a8255005a 0x7ec1e18a7307b5 0x10c792813110fa 0x121426684d91706)) (q (w 0x17dc0ce80d91322 0x24d467887ed0a9e 0xb44a482551b82 0x19ec18a83190082) (w 0xe9422c80710292 0x3d45c4802d04aa 0x526196877a81eb 0x3d448f8453120e)))) (q (q (q (w 0x370406c893512d2 0x2674016894904aa 0x13bc63940f58082 0x25dc0a2848082bb) (w 0xc6448f89ad0b52 0x19ec0ae8c8108a6 0x370406c80f509de 0x12044bb40f584aa)) (q (w 0x62e06c82f91662 0x62c06380c11009 0x9546e08453123e 0x30627780f50c26) (w 0x32c0fe83fb1e99 0x1c94718418b865a 0x369433e8aa30d36 0xb3c12985290c1e))) (q (q (w 0x6740c58093172e 0x241c19685f719e2 0x24d406c84ef0182 0xb44a482551b82) (w 0x30607a8041133a 0x1c7420287670589 0x27c052813b15ae 0x1d243c781fd03f6)) (q (w 0x18cc164831c831b 0x219c66786fd15b2 0xeec1e285bb1342 0x1e643ee84630c16) (w 0x21f44c18533031a 0x263c4ac88e907b6 0xc7c483861301b2 0x1fb20c6c3370666))))) (q (q (q (q (w 0x36940d9866d0242 0x63420d8aa30e1a 0x247c07a8613033a 0x25a40a4890708a6) (w 0x2524020899d0182 0x36412a8dc1005a 0x17da090c31f126a 0x3d420d870d0cd6)) (q (w 0x2c541428ef083ab 0x17dc338866b063a 0x6340d1889b117e 0x3d4309812103aa) (w 0x5244838453123e 0x1044ce80c112d2 0x9546e0802d1292 0x48618f893501b2))) (q (q (w 0x306c60a8655074d 0x15cc2b68977091a 0x26442fb85f50cd6 0x247c5a8861301b2) (w 0x94c18d809308a6 0x216c09080af016a 0x25a40a489070672 0x2524020899d0182)) (q (w 0x36412a8dc1005a 0x309a0c6c0f5126a 0x18243058519097e 0xef44c18c990a66) (w 0x1f043cc87dd08c6 0x226c551874d0e92 0x6340ce81b303fa 0x24c05780b504a6)))) (q (q (q (w 0x23a419c885b0242 0x247c07a898f12b2 0x25a40a4890708a6 0x2524020899d0182) (w 0x36412a8dc1005a 0x2b444e94121926a 0x1d242b789770b66 0x11941ed879910fa)) (q (w 0x6cc089811b1546 0x241c229891f1322 0x267406089690292 0x370401689490082) (w 0x48449a80d904aa 0x131c3d7418d833a 0x1a744ee85830a02 0x260c29986090d36))) (q (q (w 0x27c052813b0e3e 0x2adc52281fd03f6 0x1e643cf87a10e92 0x263c4ac88e908ca) (w 0x4c40fd428d81b2 0x2bbc40a87bd0ea2 0x1fb47ae85f30d36 0x6dc178867d0cd6)) (q (w 0x106c551870b0e1a 0x184c0ce818d051a 0x241c229891f01ea 0x267406089690292) (w 0x370401689490082 0x48449a80d904aa 0x3bc4142863c831b 0x145458a8641091e)))))) (q (q (q (q (q (w 0x3d74270866b0d3a 0x2adc44d88bf0bee 0x1e643cf81a3152a 0x6340ea8465051a) (w 0x241c229891f0242 0x184c06089690292 0x2524020899d01ea 0x95406c8dc1005a)) (q (w 0x314c34d4041926a 0x3d62828c608183 0x25a2016c4450059 0x1444718412196aa) (w 0x75612a88ba831b 0x182a146c04f032d 0x8dc6d74299952e 0x9c15b8a2c858b))) (q (q (w 0x17641e989da8593 0x4ac6ef42ed9dc6 0x248c77889dd0dbe 0x3b7c0648449067a) (w 0x204c04c80a9148a 0x249c299869b0182 0xc7c2f989f509c2 0x1a0449986890cfa)) (q (w 0x6bc6e08beb0257 0x7a4073808e85e3 0xbc42fa858f03da 0x122402087010d12) (w 0x3222073cef30e1a 0xa0c18e42f1925e 0x2a147714315816a 0x324762820d0432)))) (q (q (q (w 0x26fc30a8edf062a 0x19bc7798ba71b82 0x67452881af09c2 0x17cc493854f1de2) (w 0x1b6c36f85910bea 0x1a24244858d191e 0x1c3438586811266 0x10438082f101ce)) (q (w 0x125c4fb893081cf 0x249c2998db1091e 0x2d6454189bf1de6 0x159427084ef0cd6) (w 0x17d42fb85590b16 0xbc63408933125e 0x153c76f804901f1 0x1a04244812b0c2a))) (q (q (w 0x165c2dd8ef3124e 0x29440ce84ef0be2 0x4ae17881af1b82 0x3b8c098804d0325) (w 0x3bcc10f8be516ca 0x2d6418dca83137e 0x17cc2ac858b0aca 0x75c0ee8dc10256)) (q (w 0x67452881af03b6 0x1f2451e870505e2 0x162c2b2831a8257 0x66c77142f18ab2) (w 0x1b3452e83bb07a6 0x1e3467d431b8b2e 0xc6c5a289330a9e 0x24bc30a8edf0092))))) (q (q (q (q (w 0x87c4fa89270912 0x16ec5d389be8093 0x17cc2708eff0092 0x7746e082f11de6) (w 0x29440d781db03ae 0x1f2451e841b033a 0x1224497812b1822 0x12470285f48093)) (q (w 0x10438080e70256 0xae40ac81908093 0x12cc31e8ee30576 0x2e24485861307b6) (w 0x370416b84530506 0x76c0eb8b830cee 0x13ac0ce8a51035e 0x124246868716a2))) (q (q (w 0x106c2208a3d0f92 0x104380892f01ce 0xb5c2f886768093 0x242c0b484530b72) (w 0x3c942548ee307b6 0x39e0ce8483125e 0x2fcc4418c9f1265 0x249c463892d1d42)) (q (w 0x32dc0778ed88257 0x125c18883191c6e 0x184c498890b0cea 0x4ac064878508a6) (w 0x1442428c1b0cc2 0x249c6e08ef3043e 0xbc60c98ee28507 0x123c01f84cf1046)))) (q (q (q (w 0x15e427084ef0506 0x12140738a831706 0x3bcc6e08051033a 0x242c1ed8ee281cf) (w 0x75c0ee80e68507 0x29440d781b303b6 0x106c02488bf038e 0x10438087c9147a)) (q (w 0xc661ed890a81cf 0x15e479284530505 0x1214241892f001a 0x13541ed82f08507) (w 0x24c22981e11216 0x32dc49985331106 0x4446838057067a 0x324141825b022e))) (q (q (w 0x71c60d86610256 0x1f2420d84850906 0x13bc49384e10bea 0x87c0f880e70bee) (w 0x1c0451e80491de6 0x114c18c40578082 0xa041f0837a83c3 0xf6c5f2890b0b76)) (q (w 0x321450142818ab2 0x2a0c1408ee300b2 0xa0c12d8573022e 0x306c330812b0192) (w 0x71c02b820d03be 0x1242428483125e 0x17d43e48a3d0836 0x39c2fb84ef09c2))))))) (q (q (q (q (q (q (w 0x15e0f880410e02 0x15e408b8111032d 0x16464283ef146a 0x16633084850906) (w 0x1d241b2874303fd 0x4d41e18799161a 0x44610b87011c66 0x24cc07d874319f5)) (q (w 0x17743ec8ef30af2 0x44448588f30b76 0x198402c8ee3042e 0x231c492892f1836) (w 0x2772095c4850e02 0x3b8c2ec8e4f148e 0x3c942bc41df9dfe 0x1214241892f1192))) (q (q (w 0x71c09580568503 0x1f2451e841b0092 0x13bc49384e10bea 0x10438080e70bee) (w 0x24bc02c8c1a80af 0x594021412b890a 0x12a42ad8d0f1e2e 0x24bc464857900a2)) (q (w 0x2fc2028c4850906 0x3bcc48583bb0e9e 0x38c2141c8f30dfa 0x3c6429982f19ed2) (w 0x16ec3ec8ef31266 0x3b8c22b80c90506 0x1442b98a830cc2 0x10f420d84851836)))) (q (q (q (w 0x13bc4938559147a 0x15c6e0812b0bee 0x1243e480e70bea 0x2c5a028c0410e02) (w 0x14cc1764057835e 0x13bc0478927046e 0x3bfc2fb81ed03d2 0x23e02b8dc1043e)) (q (w 0x1c32073c2ed1dfd 0x4c4756405180a2 0x4ae30a8b8d1dbe 0x16ec4df8159032d) (w 0x13bc26a8ba883db 0x4ac0988927051a 0x249a095c04f171a 0x4ac29485331cde))) (q (q (w 0x674528804f03da 0x15c6e0821f011e 0x136c748412b8906 0x140c01f803d1dd6) (w 0xa9452881e303da 0x7a441681ef063e 0x4ac491823908ea 0x24cc33e88bf1de6)) (q (w 0x1b3402087010d02 0xe6c77f80510e0a 0x12424286e10742 0xb3c7c189268257) (w 0x32407480db026a 0x111c22484751216 0x13bc4d640db8432 0x7f4493809301d3))))) (q (q (q (q (w 0x39c0f1cce30a66 0x67406d892307a6 0x22fc0f4882d03de 0x3b8c10c85d91dfe) (w 0x39c0ce81e281b7 0x176477f808f07a6 0x15c6e08ee30432 0xf241be408f8906)) (q (w 0x111c11d890b1dbe 0x86406d808f1246 0x1c0434089330bb2 0xe6c77f86cd0082) (w 0x1b841d080571b82 0x121445f80510e0a 0x4ac77180490906 0xd7c1d6408f9de6))) (q (q (w 0xf6c3a584271496 0x36e09a870103f6 0x15cc33783151191 0x36c0ce85f50bee) (w 0x2c6419683330192 0xfac15989230486 0x24b40e386fd0776 0xa743408933118e)) (q (w 0x23cc485821903e2 0x279c49840e78e02 0x2e0c419866b092e 0x1984073812b9506) (w 0x3bc477985331dc6 0x23c24288bf0dba 0x1a0449980490e0a 0x39e020870100a2)))) (q (q (q (w 0x20cc33584971dcd 0x17742678a831706 0x198429980e703c7 0x22fc36e8ef11de6) (w 0x1a04499808f090a 0x104380804900a2 0x156c78b40e79dc6 0x17dc5c189ad14a2)) (q (w 0x7b6242848309de 0x17d40f485730259 0x2c6419980db033a 0x1bf41dd83eb1246) (w 0xa74463892d038e 0x1c04479890b0432 0x14cc45f8ef10256 0x3b8c38086811266))) (q (q (w 0x14cc33080e703c6 0x3bcc49781ed124e 0x121445f86dd1de2 0x24cc0248705011e) (w 0x10438080510d02 0x3a142fa40db9dc6 0x36c6e081af00ae 0x12424288bf0906)) (q (w 0x23c36e80510e0a 0x15c6428ccc80af 0x23c36e8ef10cc2 0x12445f8483125e) (w 0x1c2c02bc0410e02 0x36e2418f24811f 0xccc1e283bd18cd 0x2a7c5c7846508c6)))))) (q (q (q (q (q (w 0x249c55b87c10f32 0x1384277874d0e92 0x36c5418b830ade 0x76c0eb8a431216) (w 0x231c497819d14a2 0x1f2420d84bd090a 0x39e51e8ef3043e 0x190c247863b1261)) (q (w 0x14cc65d8b4d0c82 0x26fc2b982808257 0x249c0c680c90256 0x1384277866b1dfe) (w 0x39c2fa85f700b2 0x28f43e48ef3043e 0x124497808f0836 0x14434089330cfa))) (q (q (w 0x1802073c0410e02 0x31a40ef86cf09fa 0x1c04492892d0bb2 0xf4c231879d138a) (w 0x3bcc77182171dfe 0x4ae25e81c716ae 0x114c5b581111215 0x3a843cc80c90e92)) (q (w 0x231c4928a3b08ca 0x1c04493821703e2 0x24943a181e08223 0x23cc48541d7918e) (w 0x168471986610b76 0x2c043e787991dfe 0x75c0ff874b0e92 0x294407d85f50ab2)))) (q (q (q (w 0xcb4064831504b6 0x3d7c76f8111063e 0x2e64277866f124e 0x85c0958a831706) (w 0x71c20d8a3d0f92 0x1a044998049090a 0x15c020870100a2 0x1c2c0738ee303e2)) (q (w 0xf141c9405780ae 0x1e8c1058eff08c2 0x3c6440a809300b2 0x63459c80c1041a) (w 0x14cc22b80c9065a 0x10f451e87c91de6 0x13bc493808f0836 0x6bc6a385f509c2))) (q (q (w 0x1a0449980571b82 0x24bc02480510cfa 0x1f9a024c0410e02 0x2a41968da90f4e) (w 0x15e1e18d6480a3 0x2a43d387c511cd 0x3644c7895911d2 0x3061e18f72811f)) (q (w 0x39e1e182171109 0x792088c52d09c9 0xb7c3b4412b8362 0x145c06a806b09f2) (w 0x14cc1968b1883af 0x78629989d883bf 0x1e6435c8a6d17e1 0x5ca0f1cbdb1616))))) (q (q (q (q (w 0x25c55440ed81da 0x4d41e183ae82e7 0x1fec41486ae83db 0x5147a98c9a8477) (w 0xa0665d88b08487 0x22dc4bf821910f1 0xa3610b85428507 0xa9678a88751162)) (q (w 0x26020bec50502f9 0x8bc76742df9cda 0xa0614088b885db 0x388a18ccd6f12cd) (w 0x22da18dc7ef153a 0x22d44be43558152 0x1e0c6f4898086f7 0xe3626b83b886fb))) (q (q (w 0xe8610680ef1429 0x319a1dcc43306e1 0x2ad42f443d78986 0xf9637c8c510b22) (w 0x1714236c1390b45 0x11c62ac859e88df 0x2cec4364481891e 0x27143cc84631296)) (q (w 0x24f2260c74b0e92 0x130e454886d17ca 0x3e226cc1c30fd9 0x170c4ef4503847e) (w 0xa3e1478ae88a23 0x23e1968f5d011d 0x282226cc1c109b1 0x170c303452d9a8a)))) (q (q (q (w 0x155e1a086aa8a87 0x1e9a2cbc5c30c15 0x15942fa45a98152 0x2f2435c8d5c8bbb) (w 0x185624b8c148bd3 0x1272179c62105e5 0x6c0e488c7124a 0x5ec0bc83fd00c2)) (q (w 0x1d0423181ff01fa 0x16843ea87a30ea2 0x6e09b821716ca 0x72636b856b0d8d) (w 0x11d2313cc0f0a35 0xa3231dc34907d2 0x8f431d417182e2 0xb0e11982c2851b))) (q (q (w 0x15a18ac33d0629 0x187c3334057842e 0x18ee1098d228c3f 0x2a1212bc61704ad) (w 0x11cc2ae4667846e 0x16613280588abb 0x142338c39f11bd 0x1b8c43b4051843e)) (q (w 0x36e24380da8d5f 0x121e04b832b0e75 0x3a36bc5bb01ad 0x5ba36fc3e907c6) (w 0x3fc368410b8216 0x5e41d683850b12 0x172409c83c90f26 0x207c3ea878b0e82)))))))) (q (q (q (q (q (q (q (w 0x28245e340ff94da 0x16265fb85a0870b 0x37d200dc5c90035 0x3b92368c431085a) (w 0x35c45846f9865a 0x1cb67bd81fe8e4b 0x95a39dcb051149 0x5147aa47438642)) (q (w 0x1d9e0548ee48e9f 0x148a3b4c2410331 0x23023c1c9ad1812 0x2646bd4437886e) (w 0x1c8c721478590aa 0x1e42fb4723892e 0x24aa3c7c0750f1b 0x3bbc43a47919e32))) (q (q (w 0x1ba431c47939d5e 0xe041ac46538ca6 0x1e967a3894a8dd3 0x242a3e4c73b1179) (w 0xf144cf43838706 0x251a3ebc91d128e 0x25144a5886d03c2 0x22f20f0c93f1276)) (q (w 0x28823ecc8b718de 0x3c7a3ffcd5b0a1e 0x274c7944805829e 0xce619c8b189027) (w 0x22c2411c2bf1441 0x3acc78848339c72 0x25944b3887112d6 0x22e40548966907f)))) (q (q (q (w 0x15dc1b986c690a3 0x215624b859e86e7 0x19ea433c3c51619 0x2a92179c67305e6) (w 0x23323fac5190fea 0x285243bc1bd0376 0x39d44b3489188aa 0x246c0a288b6916b)) (q (w 0x3bc41f584429183 0x1cd448548d7872e 0x9941348ef08e6b 0x3adc064426584d6) (w 0x111c49184531772 0x1f9c3a880410e02 0xbbc024844284d7 0x19dc3868b1500f6))) (q (q (w 0x237e275868716a2 0x16ec135879101ad 0x3214771855b1506 0x104380844711be) (w 0x3bcc5a2893304ca 0x1c04132844711be 0x115c6e0426b8082 0x1e2c53680c90bd2)) (q (w 0xf0c3f387dd03c6 0x3b8c3c880d70272 0x32145418ef31266 0x248c46f855b168a) (w 0x10438085bb04ca 0x37020f1c26b0e6a 0x11cc4998f830896 0x1266d280488bd3))))) (q (q (q (q (w 0x2e0c33b86870ab5 0x17cc2fb858b00f6 0x31ac33b479189ea 0x239e27586870e1a) (w 0x3b8c09c82230bd1 0x9942ad8c851506 0x32413587350b76 0x12444481e30892)) (q (w 0x239a111c0410e02 0x88c779426b8f22 0x9940f1844904d6 0x237c224826a83c7) (w 0x35dc62e8bd3091a 0x239a0f1c26503c6 0x2d4446f807b0892 0x88e27586870cee))) (q (q (w 0x9ae36e81e31b89 0x2c8c34488d70df5 0x9942468c110db6 0x17a6024822303c6) (w 0x1e463098d891de1 0x24c04d80f31dbd 0x1a2439c879091bf 0x17a432a86611de2)) (q (w 0x1a2439c45e984d6 0x1e461358ef10e73 0x334102854d0e19 0x18f47ab84d3019e) (w 0x3363448ca116da 0x3cc11486f71dbd 0xbec299892311be 0x33f43868ef30876)))) (q (q (q (w 0x10438088890d12 0x3be426684d30092 0x35dc13282231822 0x1a243c8867709de) (w 0x612102c26b1de2 0x17d421d82030326 0x15e4097870d1b7a 0xcc687800d007a)) (q (w 0x334102863d0526 0x17a402481e30192 0x9941118c11090a 0x1e4433b84ef09ea) (w 0xce1358ef10d12 0x118c77981cd1b51 0x3c9c52c87e70f32 0x2a0c0a28e271e9e))) (q (q (w 0x84c31e826f1a1e 0x1f144d48ef2819b 0x129c54181451e9e 0x248c10980cd091e) (w 0xcc22b84491b82 0x78c02087011112 0x30442f48ef90092 0x13d427082650446)) (q (w 0x1e4433b84ef1aee 0x1cd41358ef10d12 0x1e4430986748067 0x9ac77886890066) (w 0x106c79740338776 0x388a066c9090e1a 0x19d46e08613074e 0x35dc27083b508aa)))))) (q (q (q (q (q (w 0x1e6454a867709de 0x111c22980c9019a 0x1e442f48ef90066 0xeec1358ef10d12) (w 0xce2f481e30dfa 0xb5a066c53d0671 0x17dc03d81c508ae 0x1cb2097c66f19e2)) (q (w 0x96c6bb8cf109c2 0x24c05780bd026a 0x115c18e83151b82 0x35dc29482a8815f) (w 0x32419681df1632 0x3bcc0668edf015e 0x3643808f0c815f 0x4bc05740cd8092))) (q (q (w 0x23cc39a8ef90e1a 0xab41dd85e903c6 0x98446b8ee30566 0xfac48480cd0092) (w 0x17a437e803307de 0x2ccc386403383c6 0x11cc3408c111882 0x88c024826b0066)) (q (w 0x1b0c3a3403384ca 0x2be13180e30cca 0x224c49f822510a5 0x136c54340cd844e) (w 0x251c299893a825f 0x78e27a8c6c83bf 0x332102c5331265 0x2852112c0470896)))) (q (q (q (w 0x8644da42278892 0x44c12986ca84d7 0x13d42d985f5022a 0xaa65b48571174e) (w 0xbee02382350325 0x145427c847918b1 0x218472688b0862b 0x16845b284c30faa)) (q (w 0xa94087819d0ab2 0x19ac6a385f70be6 0xfac1f084430822 0x3a3c20d84990776) (w 0x258c64285bb04c6 0x1a2c3438b590ab6 0xce653380330da6 0x19ac246858b0be5))) (q (q (w 0xce46eb8ebb09b6 0x299c5ac8c850ab6 0xcc34586870da6 0x38c09780ae8673) (w 0x1a0419c8a8d072e 0x12643458e8f14ce 0x366446040338066 0x38242d0859f1aba)) (q (w 0xe4436340af8b3e 0x37d436540e38db2 0x1a2431080e3105e 0x4be06380e881c7) (w 0xce65d38e070b65 0x16ec2e18dfb12c5 0xf8675788b0876b 0x1a72095c1230255))))) (q (q (q (q (w 0x190c72183eb93fa 0x125c0a28b3c88e7 0x26c1978a48890b 0x251455d894a8987) (w 0xe640c944db928e 0x1e1470743998332 0x17a63698b588a9b 0x188644784211275)) (q (w 0x3de22cec7270b39 0x2a32332c63d091e 0xcfc74346f78bd2 0x216410d87a68f0b) (w 0x23944c589570a1e 0xcb434d421b928e 0x230611489848f23 0x235e4c2823110b9))) (q (q (w 0x1c6246fc00d1b29 0xef41e08cdd0102 0x239e09f8e348103 0x1a72341c4890d05) (w 0x132626384c91006 0x291426581cb01a9 0x2a3206ac53d0e66 0x2a1c2f4881b072e)) (q (w 0x18445e541cb9d1e 0x159c2ed85b2872f 0x21d4114886c8acf 0x884449473390be) (w 0x200e299893e8443 0x123240dcccb1689 0x248a42fcc5d17a6 0x327c30548f3889e)))) (q (q (q (w 0x23ca47cc1710baa 0x23ce09a878b1c1a 0xb3c4258cf10a11 0x251c0ef8a1109de) (w 0x1bbc294864111f2 0x23cc3f388290c16 0x24344a585d50606 0x142643681711ce2)) (q (w 0x1acc16780931109 0x1bbc3208a2d03be 0x5c42ea882915be 0x13142c348858a52) (w 0x5e41d78025013a 0x1e2c51281fb02f6 0x13f444287510e82 0x24e44a0860b0c0e))) (q (q (w 0x4d40b885d51196 0x1b3c0158818804b 0x289407e83ad15be 0x1d443a0878b138a) (w 0x32401287e70fbe 0x24e40b881350a12 0x252c43685d51196 0x2332012ce71121a)) (q (w 0xd4207ec14f02b2 0x2c820b8c0270592 0x24ec54585770376 0xd46226803282f7) (w 0x11cc262c90d1296 0x251c28785370986 0x114401944c39096 0x215449f85c31296))))))) (q (q (q (q (q (q (w 0x360c28d87bf0f9e 0xe401d863f128a 0x13842ac8577119a 0x24f404985f70bea) (w 0x31d42fa450982f6 0x142430889450986 0x34545800b0126 0x24f405980c30192)) (q (w 0x14266c089448987 0x15c460e88771c3d 0x5360a688cc8b0f 0x130e2c384c30f1a) (w 0x14d469785c30531 0x24f4270893f019a 0x142214cc94b1096 0x251c287853708e6))) (q (q (w 0x252c14c85f31842 0x2cc01980c91096 0x6bc01c803b0186 0x24f42618877037e) (w 0x30e049817b0b0e 0x28ca0bdc4551219 0x2d5429485bb00da 0x9042b58f0a837f)) (q (w 0x21b40198dff13ea 0x28cc2e185c51296 0x268c49e8dd1033a 0x2d5449f8529037e) (w 0x3404984ef016e 0x30c454802f006e 0x268c49e41bf8076 0x1f045198e430b76)))) (q (q (q (w 0x3072120c1fd0e9a 0x170c26242998ae2 0x17cc2ac88550486 0x2d40648e2509c2) (w 0x1f0412085351096 0x7f43a5874d0f9e 0x24f406188a90126 0xa64549893b128a)) (q (w 0x6fc01c803b1b02 0x139461d8854816b 0x17e2011c7bb0046 0x1efc3e788550066) (w 0x69c011852b1c86 0x2434226892319b6 0x232c49c89410486 0x24c05a819d17be))) (q (q (w 0x24f406188a90032 0xa64549893b128a 0x6fc01c803b1b02 0x189c1004023927e) (w 0x1f543e887510f82 0x32540ef40b58b46 0x1f443e08e430066 0x6fe49d893f127a)) (q (w 0x251c2888b9b101d 0x209c3fc894b168a 0x1384275859d190a 0x6fc42a85590be6) (w 0x5140f9890d089a 0x24f44a185bb016a 0x2a4c49d893f128a 0x76c071870c837f))))) (q (q (q (q (w 0x156448685f5149a 0x170c05a8855028a 0x36cc0e540b5841a 0x251449e80b51296) (w 0x2a4c49d8371127e 0x285405b81bf0326 0xa64152820d1152 0xe4017803b1b02)) (q (w 0x8c0618093006e 0x138461085f2816b 0x1f04721851b03be 0x251449e80b50fa2) (w 0x2dc549893b127e 0x360414c8023142a 0x24c01c803b0186 0x1d40d988cc8047))) (q (q (w 0x233205ac0230bea 0x8c05a85771b4a 0x1f0427b8e42816b 0x3df4450874d09ca) (w 0x1c7c3dd83710346 0x68c66f813d0286 0x222c45488cb1272 0x24341b8824281c7)) (q (w 0x2a4c0718923089a 0x17ec2ac8dd11276 0x22a4049805f00f2 0x2d431285990186) (w 0x33c203cc023029a 0x2a4c1b888a109c2 0x166445480931276 0x15dc4fa88cd0c4a)))) (q (q (q (w 0x1e40ce8075119a 0x1e60618023016a 0xa1454786891af9 0x35fc0678395062e) (w 0xe5c5908b6f0d96 0x184403b88cd0aee 0x8c2cc8079128a 0xe5c70f40798186)) (q (w 0x8c3088077119a 0x2c3a03bc079127a 0x1d4466811313ea 0x1e449e85710046) (w 0x1e449e8e1f00ee 0x1e624c81ca80ef 0x354c6db82ab1c31 0x19cc58f867a816b))) (q (q (w 0x16e15d805a8187 0x33e6758dcb0919 0x38842b88d130be5 0x2cc0a8820a81c7) (w 0x4b41ce81ea829b 0x2ea2096c0110106 0x250c4ff8cd718f6 0x27d20dfc447016e)) (q (w 0x24240df81cb8ad6 0x111c4668447089a 0x143c4118676837f 0x17dc5758783033a) (w 0x13bc5d488910396 0x25c4a18a2f0046 0x22a442584530192 0x23340df844708aa)))))) (q (q (q (q (q (w 0x25c3d34023888e 0x162c0c941bf8656 0xa1611f8cc28483 0x167a10dc21b1171) (w 0x165c4bf43178b86 0x22e21cac9731336 0x11541524335866a 0x3d4290439d888e)) (q (w 0x2dc2578a1313fe 0x111c22a837b008e 0x130e0ab8d25041a 0x3632262c4471121) (w 0x4a407643d987b2 0x21c17a80f113fe 0x12942f340ed8bc6 0x290c52680430252))) (q (q (w 0xf64076800f050e 0x130c22a837106f6 0x83426280b7008e 0x3b60ab8351088e) (w 0xa1e20183fb090d 0x1aec383437b8196 0x9062c78240890f 0x217449b82871179)) (q (w 0x214c1bd892a850f 0xa64669437b9162 0x2ea430e8c96894b 0xcb465c44c389de) (w 0x317425285e6898b 0x162c0b48b34894b 0x14261a889cf0bd6 0x135428481570949)))) (q (q (q (w 0x3b41ce44a586a2 0x1a1c6e9867681db 0x2c2f9856b091a 0x22f414380ca873b) (w 0x24c06280c9164a 0xe74074812f0a8e 0x130c1a883b51e02 0x3b4005800d0046)) (q (w 0xa1e2528bad09de 0x32416b8d390f21 0x149c24085f285af 0x29b455b82d7018e) (w 0xa1c30587dd0fc2 0x258c005800d0046 0x12945d684ef01da 0x1a1c24342d78a52))) (q (q (w 0x17cc2b5848d1712 0x324592837a873b 0x4bc2a38093018a 0xdee277839d01d2) (w 0x24c062821b0191 0xe74074812f0a8e 0xa1c16b860b0fce 0x3b4294837b09de)) (q (w 0x130c005800d0046 0x281438740ed888e 0x13bc0768abd0d12 0x17dc22a8da681db) (w 0x39bc076804909de 0x13bc30e40ed889a 0xdbc5ea40ed81da 0x13bc678824e825f))))) (q (q (q (q (w 0x94c69a421b81da 0x3b410d8e5d050f 0x86e536859e81db 0x3243c889bf1775) (w 0x19f477c8963091e 0x325c4f28af308a6 0x38f403a860f0a52 0x184c2f985590bee)) (q (w 0x111c132890902ba 0x3b4278844d0066 0x1d46388dee84cb 0x13c45b485f700f6) (w 0x99613282d781da 0xa1a1b7cb290b49 0x1d46e84287849e 0x1e421bdc4ef1662))) (q (q (w 0x17cc77c855906de 0x325c33e80c9091e 0x183c2298af30a52 0x258c2fb8075170e) (w 0xb5c484861306f6 0x13bc30e80ed02ba 0x994098844d088e 0x18e415c8ddc81db)) (q (w 0x137415d866884cb 0xb5e5ce8a088577 0x6b60d680ad0415 0xdbe69085ad1a29) (w 0xdee6fb8df51aa5 0x6b21cec65d195d 0x382c4c241ad8466 0x102240c91510ea)))) (q (q (q (w 0x3543ba4487889e 0x25c19789af1442 0x2eac1e48a7081ab 0xd3c663432f826a) (w 0x2bcc05887ec894b 0x12b4764814f02b2 0x26842dd85c312ee 0x35c29480ea8987)) (q (w 0x28243d08a450c16 0x25241e9822f120e 0x3bb2075c5d5005a 0x2c0a284c4ef1cde) (w 0x371a279c68109e6 0x2672288c6cd0836 0xf4c2ea80eb09e6 0xb44a4887d045e))) (q (q (w 0x148609a87ee89e7 0xc7c340836b004d 0x2524117899108ce 0xb44a480c1005a) (w 0x1c843b545378066 0x3b44b487e305ce 0x38c41e783cb123e 0x14dc4ce8a0917b6)) (q (w 0x23a430387e70f46 0x25241178907131e 0xf2e01983f5005a 0x28940f6830508cd) (w 0x95448f88bb0786 0x1e8c3a8878b089a 0xb44a4822f120e 0x123c09041ed8066))))))))) (q (q (q (q (q (q (q (q (w 0x266413c8b3d14ca 0xf0c320864f026a 0x95448f81851176 0x2524483844d073a) (w 0x1c0a090c87d005a 0x14a4090899d0a72 0x174c0f687e70c12 0xfd41e585bb0b9a)) (q (w 0x8bc4c789590066 0x2684016894910fa 0x1524284412189e6 0x1134020418592d2) (w 0x9e44e3899883db 0xe767a081d4860b 0x1e6445d87490a41 0xc1418f846704aa))) (q (q (w 0xf0c1178907073a 0x9564d0802d1292 0x247c0198c79030a 0x21f427989a103da) (w 0x226c0ce8baa830b 0x2fec6ff85f71176 0x17342e98702860b 0x256459c80d70a02)) (q (w 0xb44a4822f131e 0x13bc182439d920e 0x2adc522839d12d2 0x1e643cf87a10e92) (w 0x247c0c2899d17b6 0x48401983f503da 0x8bc48384f31342 0x486016894910fa)))) (q (q (q (w 0x30601680c11291 0x2a5439881d70615 0x2f0c3cc879f13aa 0xcc1fa80c11586) (w 0x8bc04d80eb1342 0xb44a4832b10fa 0x48442d853d120e 0x1e643a483048183)) (q (w 0x247c4d08bdb0066 0x8bc07684ef01d6 0x25a4483802d1292 0x2de2060c87d0182) (w 0x3ae11783d30baa 0x3ac4d083050065 0xf0c56187990e92 0x241c0168949045e))) (q (q (w 0x9e42568998830b 0x24c237830d12ee 0x14a45aa82cf091e 0x1e644ea8a6d030a) (w 0x13bc48f83c31586 0x21f4117896901da 0x2524090885b0656 0x9520c2c907005a)) (q (w 0xb44a4853501d6 0x26840198f73120e 0x252442d853501d6 0x26740c28907005a) (w 0x260c43e81210182 0xb404789488183 0xfc579408f920e 0x11c05b824101d7))))) (q (q (q (q (w 0x33c428487ed13fe 0x3044c88c7913ea 0x90c4bb412189de 0x123c59085730ab2) (w 0x23c0908968830b 0x338c17c8ea283af 0x62c1e284c30126 0x6ac0d189a10c26)) (q (w 0x30448389350066 0xb44a480d91306 0x23c4b480ed123e 0x9e41dd8cb483db) (w 0x163c4cc84b912ee 0x13644fa84b1095e 0x2bcc6e8885f091a 0x260c4c880e9137a))) (q (q (w 0xb44a4832d0182 0x25a4076891f120e 0x2d5212ac1ed011e 0x38426c87ed030a) (w 0x95404980b70162 0x3b448f81ed03ae 0x23e06c808f12d2 0x30411b81210091)) (q (w 0x1f145e68d6a8163 0x2c44b480a90b52 0x23c44d80490372 0x260c4c7895911d2) (w 0xb44a4832d01b2 0xb44745408f920e 0xb2434086e515f2 0x26743098991004e)))) (q (q (q (w 0x170c2d140b1811e 0x10b465340e1892e 0xd1c56c8b1d0082 0x2c401382c90d02) (w 0x106371808f133a 0x25a40548c931e25 0x104294854906ee 0x267406c89071322)) (q (w 0x323456c4041811e 0xdac01382c9068e 0x1044d080330d02 0x1064c8808f133a) (w 0x1d6c25f85831c05 0x34bc28c860b0c12 0x25a40df87c50fce 0x263c4ac88e9192e))) (q (q (w 0x252406c89831322 0x10442d8097005a 0x23e1fa8529120e 0x24d431d80491135) (w 0xb44a4832b011e 0x241c020885b012e 0x1fb40ac8ec8811f 0x17dc6788b830c1e)) (q (w 0x2d2c3c885bb0cfa 0x30c3f388150c26 0x154c55f84ef037e 0x23a4294808f133a) (w 0x3644c1898f12b2 0xb44a4832b0182 0x241c020885b012e 0x180417080d4811f)))))) (q (q (q (q (q (w 0x13242c185010cfe 0x14f45a584cb0f22 0x5c2058c0970656 0x30634080271862) (w 0x2054058899d011e 0x216c47481bf0fce 0x25244c180d90082 0x25644c78907005a)) (q (w 0x131c373864c805b 0xb40ea4041854e 0x23e27f8756805b 0xeba016c4870059) (w 0x172423640b18792 0x366030810681ab 0x127c612800109c9 0x236462c87ab0f6a))) (q (q (w 0x2e542e585ff177a 0x2adc522860b0c12 0x1e643cf87a1152a 0x2b4c30541078a66) (w 0x1d243e787dd0b46 0x1f2c2eb41218e96 0x111c22988f482e3 0x1bac22f869c830b)) (q (w 0x7566c0802c837f 0x6b2096c12d0585 0x3a3c016416d82da 0x75e208802c835b) (w 0x1ccc0f6c1af1ba1 0x95643a8eab08b6 0x1a042fa8c751bc1 0x6bc22b8049117e)))) (q (q (q (w 0x2e946c042d19d56 0x123c24b820b10f2 0x15644328db10166 0x17d41c78cc109c2) (w 0xbb402480331a8e 0x6bc22882d110f6 0x1ccc22a887302da 0x8ac43a8eab08b6)) (q (w 0x95612a8871041a 0x82c2b980b310c9 0x4b2168cb270bea 0x6bc12a82d10bba) (w 0x116c1158eab0e66 0x30b2096c875041a 0x346c016422b8cd6 0x217404c896a84ab))) (q (q (w 0xbb654a8f7885a3 0x25fc4c086430901 0xc3217cc9851a9a 0x292c1388e270546) (w 0xa8e3a687730e96 0xb2182c6231a7d 0x288c31c436b8db2 0xe762228de0871f)) (q (w 0x1dba1e5ca370059 0xb21e7cab30ab6 0xae40cd441191be 0x342222dc2bb0cd2) (w 0x21b222fc139025a 0x91456a446d825a 0x251a124c2470492 0x203c49840218042))))) (q (q (q (q (w 0x2a3c01644819266 0x127e29888bc890f 0xb2257c5710059 0x1b1c01644b98d8a) (w 0x130e308802c897f 0xb2264c6ad0dc1 0x1b0401644cb9432 0x13ce35d802c89b3)) (q (w 0xb21bcc6ad06f1 0x15ac01645018da6 0x14c635685788a13 0xb229bc5770059) (w 0x2cb401645398aea 0x151e35686128a7b 0xb22a4cb530059 0x1ab460d45538d16))) (q (q (w 0x15c6625802c8ad7 0xb22bac9d10059 0x320c01645779086 0x161e601802c8af3) (w 0xb22c5c6ad1705 0x1ab461c45c99956 0x174e3568cca8b9b 0xb22f3cce50059)) (q (w 0x3304016440d881a 0x17e668e802c8bd7 0xb2307cd4f0059 0x329401646119bf6) (w 0x18766cb802c8c27 0xb2311cc4f0059 0x387c01646279a2a 0x18fe710802c8c77)))) (q (q (q (w 0xb2326cb670059 0x1d1c016465d8d86 0x1aee638802c8d17 0xb2360ce590059) (w 0x310c01641098212 0x1b165b7802c8d87 0x3bca363cedb0059 0x9ec01646cb8d5a)) (q (w 0x60e0c1802c84f7 0xb2367c6ad1b81 0x2da401646d39796 0x1b866d9802c8db3) (w 0xb2381cd330059 0x158401647219686 0x1cc66c2802c8ac3 0x234228ec51d0059))) (q (q (w 0x1ab402c47338d5a 0x7260e4802c80b3 0xb2111c6ad0445 0x1bdc01644998932) (w 0xaa6154802c8def 0xb221bc4370059 0x1ab439a474197ce 0x17a62f4802c8e6b)) (q (w 0xb2024c6ad0091 0x78c01643b5876a 0xdce1b9802c83c7 0xb2191c3230059) (w 0x33c0164397872e 0x1de03b802c819f 0xb21b7c36f0059 0x2d3c016407980f2))))))) (q (q (q (q (q (q (w 0x159e2b3802c8e8f 0x112071c0e30059 0x72c01640458d5a 0x1ab6356881a8397) (w 0xb214cc2990059 0x23f401642eb85d6 0xb636a802c8eaf 0x24ca36ac9a71be1)) (q (w 0x29d4100475b941e 0x1a6c1eb86988edf 0x1e0e2998b4c87af 0x1e3610a822919ed) (w 0x22923d5c4451219 0x20ea3dac21508a2 0x1a1c73c47e39232 0x347c4e982bf0fdb))) (q (q (w 0x282421184251e66 0x24744868e31065a 0x1e8c53c86ad088a 0x230c48b86070fce) (w 0x32444385bb1232 0x206631287e3089e 0x14ee322853b1971 0x29144888ebf0c15)) (q (w 0x1eb452a87a1020e 0x2434259832d0a76 0x1ab422288c5123a 0x243c461891718f2) (w 0x24842cc85bb1232 0x20642ff85fd1c96 0x1f8c22780c9110e 0x14ee48a88870f6a)))) (q (q (q (w 0x274c4348f1119dd 0x243449085bb1232 0x14cc50589108c8b 0x247419686431972) (w 0x191424184890ba6 0x2454222890d0452 0x248429d891b0a8e 0x246422780c90fc6)) (q (w 0x332229dc8870b76 0x14ec39a44838906 0x217a322cc950a77 0x240c5a247338e66) (w 0x182c294891d0c8a 0x2442322c9190b76 0x246432280d70e66 0x2c6a322c53b0b76))) (q (q (w 0x162a37cc5330df2 0x2d14244c48909d6 0x1ccc48886f9123a 0x2adc4858445121a) (w 0x1f9c3f087a30e02 0x1e3429d89190c8a 0x11d229dc915110e 0x1084178405d80ba)) (q (w 0x1b644438a7f0452 0x190c1f542f19a8e 0x15d400e891b153e 0x24441c684cd0c7e) (w 0x138428284ef0a9e 0x24841788529123a 0x242c0198735065a 0x24742258451121a))))) (q (q (q (q (w 0x17143e342f18a52 0x2d142a743eb9002 0x1b6431f85050552 0x33d410a89148a0b) (w 0x24522c5cc05121a 0x20c1c9463f99f2 0xf72322c20b01e2 0x243421e805d117e)) (q (w 0x231202ec20d1e92 0x2b40598bb717c6 0xbc447840dd81ba 0x4a41bb891508ae) (w 0xacc0c842f19232 0x10fc22083930d92 0x3bc17881ef0586 0x28c417d42c381ba))) (q (q (w 0x82c5db81d903ba 0x37416180830726 0xacc37a40dd9232 0xe4c17d81910e16) (w 0x20c5db81d903ba 0x112c07b80f10c8a 0xcb423942c381ba 0x18f448e891b0a66)) (q (w 0x2d1c3558921003a 0xab415c808913a6 0x79c0c982b307de 0x367c0918f1f0d92) (w 0xe4c5db88c51b0e 0x2b405988f11222 0xb0c04980b90176 0x243448c891501ba)))) (q (q (q (w 0x367c36440ad8896 0x11c0298bb71b0e 0x176106805d015a 0x17602e858b110d) (w 0x112c486822f1229 0x21a4624805d10d2 0x18fc423405d80ba 0xddc71f405d80ba)) (q (w 0x1512056c0ef01e2 0x2e6347870d05ea 0x1a3c38682ef090e 0xb3401940dd8932) (w 0xb0e114892a8573 0xdc205cc2b90171 0x39c426042cd88ae 0x29dc00e8c9b032e))) (q (q (w 0x28a404980df1b4e 0x115c18e85f50b5e 0xe9413383f3059a 0x10c420d8e9904c2) (w 0x18c43568d050882 0x1a9c17786750c66 0x12342c685950d9a 0x1a3c5818c410ba6)) (q (w 0x36e417a82690172 0x116206fc0dd0572 0xe9406f8db90862 0x297477e40df9d32) (w 0x81c0ca857b1d12 0xfcc06f85f50406 0x3a6413083a504ce 0x1b3435684310836)))))) (q (q (q (q (q (w 0x174c246858d0b2a 0x9a43478b031882 0x37415c8db905ea 0xe94380838281bf) (w 0xbec7868922832b 0x17d412982070e02 0x37c0668371108a 0x16542c685af032a)) (q (w 0x13d43188b03091a 0x1a9c33b86750d5a 0xbd417780b91882 0x174c6dc84310882) (w 0x9a406e8e990572 0x230444e40b98d1e 0x235c4a540dd9296 0x248c161888881bf))) (q (q (w 0x65e61f8c3c832b 0x5a101c3c51391 0xa4a00bc8dd043a 0x34b2134c4471b6a) (w 0x7c43c94293899e 0x88611782208573 0x11b41108dd9127d 0x111410a86ca8443)) (q (w 0xb0c38088888587 0x8a444b42c3888a 0x7fa114c97f128a 0x160442a42cd96c6) (w 0xbc653685331cc6 0x17e41c9c6d30c75 0x95428e861287bb 0x14cc67743ef87ba)))) (q (q (q (w 0x24442758915169a 0x1742dc8b35091e 0x1b6427084af1232 0x33ba1f9c6110b76) (w 0x13bc275891101ae 0x18442dd86d91232 0x7ec3a487dd122a 0x4c402e8165114a)) (q (w 0x12bc2fa819d07e6 0x24743c1891487e7 0x244425b86310d4a 0x26ac2468bff09ce) (w 0x123c26785bb0b22 0x4642dc8747097e 0x1f41f988c50226 0x17436c85f509c2))) (q (q (w 0x1f61f784af1232 0x1fc08cc03314fd 0x7402e890f1186 0x86a1f7c53300fa) (w 0x36a40eb87dd14fe 0x139423f84f90ac6 0x315403287bb0f96 0x243c46189a90a32)) (q (w 0x14cc03e801d00ba 0x46406b421b8986 0x246c10d8a950fba 0x46603e805d07de) (w 0x1a042bc81970919 0x24640cbc4c318b6 0xfbe2bf88548437 0x23c21f9c6810aa5))))) (q (q (q (q (w 0xd3c1a0890d0ef6 0x14d40138847063e 0xfcc53f807f0a52 0x46448e821b1236) (w 0x242c02e890f1186 0x245403e801d027a 0x14dc65987108233 0x19f436686c50972)) (q (w 0x24542998cbb1782 0x17448e868b1242 0x15d432084c30b36 0x1f400e84971236) (w 0x348210dc119091e 0x189c182800d1ace 0x123428485770d8a 0xac410d8c5b0ca2))) (q (q (w 0x246c26181d50aea 0x246408c848f092e 0x109a08cc07d003a 0x131417382a7070e) (w 0x14cc59c8a091c62 0x1f8455b87e70f46 0x247447887ab01ae 0x217c4888b45089e)) (q (w 0x245c2dd87350e02 0x71c48c805d1186 0x2d420e3c9150a76 0x71c29d87350372) (w 0x86e40888cc838f 0xdea026c04d0321 0xcec62884170736 0xf142314191867e)))) (q (q (q (w 0xc163d18460854f 0xcee0dd81bd1191 0x8ea1bdc2e1058d 0xe6e3218a0114f2) (w 0x23721cec4490739 0x29bc37743f38976 0xdc07544178b42 0x3ae076811702de)) (q (w 0x79a213ca810b41 0x5c3ed41e78472 0x9601288a8802f 0x8e6453821910d5) (w 0x19ea220c78f15e5 0x110423fc24f04a6 0x45c57984ef006e 0x2492075c0eb0b5a))) (q (q (w 0x115c6904441889e 0x12de2dd80788933 0x81e07582070bed 0x123c2d685a50039) (w 0xa1a25fc5590262 0x1f4c25f4117822e 0x149c2f88dd0850f 0x3ac08b80c5007e)) (q (w 0x3ac278820681d7 0x16ac2ed89fa81d7 0x1114024411794ce 0x2c0b7863b040f) (w 0x9720b7c1b7088e 0x299c24644c182b2 0x133e53389aa891b 0x284a273ca6713a5)))))))) (q (q (q (q (q (q (w 0x299c565451d94ce 0x5653380148a77 0x3a009ca670025 0x299c2ad400f94ce) (w 0x156e5338b448a8b 0x32122b1ca670b0d 0x299c669458194ce 0x162e53389e48b0f)) (q (w 0x183a2c6ca67105d 0x299c575459594ce 0x16ae5338a308b37 0x2d220b1ca6702c5) (w 0x299c38145f994ce 0xf9e53383e68c1f 0x27fa1bbca6706ed 0x299c64b461394ce))) (q (q (w 0x1576533855c8c63 0x37da319ca671415 0x299c36f463f94ce 0x1a3e53386f68c8b) (w 0x33a341ca670d05 0x299c42f40cf94ce 0x1ab653386ac8d4b 0x2b2282ca670a09)) (q (w 0x299c40940ad94ce 0x65e53381968da7 0x2c20c8ca670321 0x368c01340b18272) (w 0x182c29489ed1832 0x113448741398b86 0x253c0a28ee88dbf 0x2f3c0758ec88deb)))) (q (q (q (w 0x1bde22888aa81d7 0x87c4a846f99c46 0x1cce18b894e8e07 0x25423c1c54501d5) (w 0x115c455478d8b86 0x15bc1fb84628f1f 0x24e45e48951043e 0x139c2a08f5a87ef)) (q (w 0x6cc0f4454181d6 0x1d445c084408f27 0x1eae0a281a90faa 0x113c49281a31b85) (w 0x36fa108c0990422 0x21bc01383770aca 0x112449c842107b6 0x24940d1834103e2))) (q (q (w 0x844426888d089e 0x8543d5894f111a 0x1542108c951111a 0xc4c0c8817d0526) (w 0x36dc5e883410622 0x106c74941918d02 0x80a2a8c2a70527 0x3a4c320841b03a2)) (q (w 0x121a0e8c6810d4e 0x256c0e883110092 0x1a0422489390322 0x6461088513089e) (w 0x87c101c4491271 0x256a0c8c9510322 0xfdc1dd83c518a2 0x1f543d187510f16))))) (q (q (q (q (w 0x3ac4a781450352 0x31fc06741a99272 0x31742fc42118986 0x6a402482108623) (w 0x11040c8894d07ea 0x2e442a0894e8423 0x10841ed85bb10de 0x113c49281a30352)) (q (w 0x24e4108888d0426 0x11240c8894d08ee 0x130c05c8ebc8323 0x6a638083f50322) (w 0x13bc07584ad0621 0xc4610e89508423 0x2be43298c1902c5 0xf1423043f78d02))) (q (q (w 0x3a1c4ad841b063e 0x2c546fa89051d26 0x1a0433c855b07ee 0x388c3e287a30172) (w 0x111449c8211129a 0x64447b847908ee 0x1e5a1fbc1a9124a 0x33540e086311cde)) (q (w 0x25340d489251ba2 0x3ba43e887c11c46 0x23dc1fb894f028a 0x64623c84770322) (w 0x1bda0d4cae90919 0x2e46f043f78322 0x22ac22b83f70986 0x17320c8c6810322)))) (q (q (q (w 0x3ac340855b195a 0x64638081908883 0x6460c883f71249 0x7ea1fbc4af13e9) (w 0x166a2a0c14500da 0x2132329c2cf0396 0x150432980bd0622 0x51477487d50ea2)) (q (w 0xc464a784571156 0x14a432085571099 0x146c28a86290132 0x3ba43e887c113e2) (w 0x11f423c8477028a 0x1e3c0c88955129e 0x38a188c311129a 0x15e451683410b36))) (q (q (w 0x155e1888d930d02 0xcc4ad459b8c82 0x16ec40f86ef0ca7 0x155c31485cf0fe6) (w 0x113c2cd84af07ee 0x255423e84770622 0x155e38083118322 0x151c2ab81771249)) (q (w 0x24920bbc1910622 0x2b6c58143118e02 0xc24340831f0d4e 0x249401983ff12b6) (w 0x254410f86f68aaf 0x39dc2ae895b0aa2 0x111449c87a30a26 0x29e43f9881f0aae)))))) (q (q (q (w 0x18bc3fd878b0756 0x23dc13c847708fa 0x166e0c8895502ee 0x11e42cd86f91299) (w 0xeac2ab87f90f86 0x29e43f9881f0f16 0x11f413c862f0ff6 0x25540bb88f708ee)) (q (w 0x1d8c426459b8322 0x145449c894d0656 0x9c74985290852 0x166c15f8309063e) (w 0x207c1d585570d02 0x1fcc53c878b0f86 0x9e431787fb0ff2 0x11e423b817711ee))) (q (q (w 0x5de0c8895508fa 0x1d8c49c832b1099 0x280418f8681088a 0x9e431787fb14f2) (w 0x6444aa847d08ee 0xf142ae895a8aaf 0x113c47b459b9272 0xc7c59545578aae)) (q (w 0x29e43e18a010a2a 0x9e431787fb0ff2 0x155c4a6844f11ee 0x255423e847908ee) (w 0x5578322 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14647012050793696149510),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,5829828732011913723937),(13,460550267830307604527801688089),(14,14362787926),(15,2312442301262406305528384630046738),(16,886437612163876186140134916160),(17,932345737978658880),(18,614076294640216613692354863168),(19,16174940336),(20,8377647825138995449960361045000223),(21,122406174417886809864421391),(22,1121515066619011186),(25,2039994),(32,277330306792439746886575341625),(34,950359589014364275),(36,12483534963),(38,55616823422429918951276679),(40,18777373921610477701906416211834716191),(43,2398324453952106733582),(44,9187428918740993122419),(45,128102769434758),(46,12214255649),(54,1695771),(55,9150666050926625734753),(56,15168037003),(57,111611974123661),(59,105562713768000),(60,16711876722),(62,118209714733110),(63,155185875094005305429377127046687840534551),(64,64473683330876377718920003313610309666),(69,7564029863616033464461),(71,32946918298133546993516578),(86,35228436569034580907816840072040382600),(87,846820507706706249576388157522),(88,11437526309087280939033),(90,75264524664630714949877934),(92,16174653495),(96,1085481872291905680),(97,68311761801783068609339406),(100,1425454),(101,160950038534037874867708354574),(102,105563586428961),(103,127008157302898),(106,12618117929805699014681),(107,12987016787981637378080),(108,34457485285851971472023567),(109,118210990121095),(110,1116998271174115361),(111,1116998270368808993),(112,103367622153040725921095702),(113,968388832675364978),(115,2398324455051618361358),(116,13893181582),(117,127008090284239),(118,1695927),(122,7564079388915934544008),(126,7932964726946336424000),(127,849263441162063704976221536281),(129,465561775529117575319551556915063255744546),(131,53337727782236466855428567070469783581),(132,1103512216337170546),(133,7896026205551422775430),(134,846764701413171340),(135,963870386419859479),(136,12175360039941720072202),(138,98416425255046),(139,8006855315719552426126),(140,56221765740376878754291735),(143,131953677172766),(144,710640149700285549333606301718),(149,56826413324833400894414988),(150,83567246057496),(151,529884280459922632698105167897),(153,10671595659),(156,7139841507257020954385614962425886),(164,34155069282443334821085215),(166,5903674260600472608903),(169,15235375292),(174,15168299147),(176,8855405529915917942896),(177,98967590625448),(182,64684246680384153739993227),(183,7121154867514808877195),(184,123323051687096784127180818),(185,14508844000472858901004305),(187,132495647899703),(189,105563787100214),(190,14027432106),(191,1080969475833340078),(193,118211795632242),(194,12281446446),(195,72544072514005939560505479),(197,279794096099992167325771186190),(198,279807093454649707523289243680),(200,132506653843511),(202,864793393505976353),(203,16175128690),(212,1040455772965273766),(213,124258706997422),(214,16711647346),(223,7627097171416228316218063256559649),(227,119309226369078),(228,14295646322),(229,14295883890),(232,8892123343587237093408),(233,14508844018487257410486286),(234,127006881923186),(235,136904365752434),(239,8855365002463449587776),(240,5030631862445306798845111413702688),(241,118208037216370),(243,7121150362266048299148),(246,13892837533),(257,11744600128),(258,8855274878243026100282),(259,12953297011),(263,864778000343957537),(264,132506655056079),(269,58034195383254618657792033),(272,105563586494497),(273,13758840947),(274,5866767261103341756449),(275,96217871810593),(276,1035933477881298977),(277,124808194433181),(278,105563317993505),(284,6862900447730471485473),(285,130568453148416927244681254),(288,7859263322892843270280),(289,26297162157928485549760526),(292,247723820377620494),(294,91819019944070),(295,94018043199622),(296,113262180851790),(297,124804368777350),(298,124259243802738),(299,277330306866150144393750085666),(300,14905419600110310195234),(301,92918531571846),(302,95117554827398),(303,99515601338502),(306,9150666051479267647654),(308,7121289984850552684678),(309,255044967790932804961032200217),(310,23757471843),(313,2089335797133173826439968242941962),(314,11437526317883373985814),(317,124257096065138),(318,10846928735012546469894),(319,10847144912192706764806),(320,594258975411822452470303686686),(321,1035914785915191329),(322,34564065977383691047795050085079924872),(323,1932160251974828183),(326,869298093518168209),(327,1040455772226838663),(329,1974333),(330,1035927981531660455),(331,711654509541597217),(332,118207097659506),(333,1035927981531652230),(336,932325396946477086),(337,86743637538542289527496718),(338,105563720712225),(339,11806461178467179749408),(340,14497276018),(346,7870367244415686452791706793541649),(348,85772107784223),(349,136355549880457),(353,869280497707261983),(354,65289410557456870878118033),(355,1342104577746755594),(356,16174940329),(358,26599578134303431016497166),(359,13960339598),(360,9150512881256066441231),(363,279803768576604373966018437152),(367,1080981568514555993),(372,1080967826968477808),(373,8523359645634908962930),(374,15237370936289686577183),(376,562165912425303196434723913719253702295586),(377,124258371403944),(379,918831641232777354),(380,614090803521047506708350033967),(381,65287861012938631364616327),(382,1121515068297052238),(383,130302598029450),(386,1950094376806318128),(392,12483190851),(394,826974172819597133426425659462),(395,12618117935304398225478),(396,8855365002462174257199),(397,23879015370789649801011222),(401,14295728242),(407,36572035410387666330664985),(408,19647258430245742634549270),(410,1080950779504238625),(412,65289927304984464110731294),(413,837756952268292154),(424,2039991),(425,279798327561762288056119066655),(426,8486213898727913283599),(427,9150404801458388541468),(428,282270278373146871828672757766),(433,124258706997407),(435,11289920813158069854226),(436,11289920815357093109778),(437,16443154546),(439,38386042735230309766337391595998986354),(440,105563720744993),(441,134152969150578),(442,837769598330101906),(443,132505379938449),(444,819754100241612915),(445,1342132616232787978),(446,131955220938833),(449,9150449853955188408377),(450,11806632341641634447392),(452,1695827),(454,1080992017700995275),(455,8560329705972183736494),(456,1482931),(457,124259243548786),(458,106394622747093496196890656),(459,127003996086386),(460,7969808679346279465096),(461,20106906193156853304402915175497547814),(462,129757540262060),(464,58034933307062961994530849),(465,213864340357195),(467,127558852329543),(473,102266997989522),(474,6862796847897752903769),(475,13097638680886774136866),(476,864795044854612001),(485,136903291977842),(487,75264487744112172197150889),(490,927847086958428193),(491,61146921975065661993044060364001869858),(492,55315034689386229911437448),(493,2398346975798534291481),(494,1017931725769457778),(495,1654867),(496,711654513232322590),(498,75264524642103368145567896),(499,1121498023584948377),(501,240186664709775253519741476889),(503,103366958025213128301256783),(504,1035927981531652239),(505,7084261373319203307553),(507,14430101618),(518,124259109658738),(520,8486470661086043594866),(523,36573843362474465589395478),(531,240186967199498103152007438358),(539,12953493618),(544,1085494518219399283),(557,614090803631881119930512515220),(559,58035154640940006470066199),(566,105563317084184),(567,12618009843414642122777),(568,1540347076943732806),(569,299615645461887276137289482254),(575,111060473430150),(576,886437612163849164542370693178),(577,136354006147224),(578,257522661221303457866307723295),(579,129757875617906),(580,14362976371),(581,34155991687204313848209440),(582,14228750536),(584,3579060206902842753046),(588,8523413684433464844422),(589,8486367051903113371681),(590,163425615864559321056148537350),(591,9150296712870456139806),(592,972895730905194646),(594,132505044263057),(599,14430134386),(602,16443416730),(603,16711041113),(604,134155586650226),(605,58034269170230913495998497),(607,1540347084393595031),(608,7932879158553416450186),(609,15504007282),(610,279805884528870633537433624608),(612,1117027411990839411),(613,842271545871089778),(615,119311240405195),(620,124808731189362),(621,911198831170329078187952701488),(623,34154552728566677006180377),(626,181424519471114),(627,119311441690777),(630,13758849163),(633,134705409843314),(637,13245271208861257801798),(640,16712114290),(641,4219216619733198971022679922016392),(642,118211527426162),(644,14295916658),(647,1080969473349263407),(648,16174194749),(654,968386083359498375),(656,86441110935733452277014553),(662,279794095989347741577211330592),(664,963886882650996851),(667,14161174642),(668,118211661160562),(669,118211661627592),(670,118211057238130),(671,2028478670243140771177216585777168),(672,10552469903117176274975),(673,12987052816778924843040),(674,136903762043084),(675,15436898419),(676,14295449714),(677,11142342363015744405542),(678,62266321312731443424788495),(680,11807001641209125330976),(681,16712040562),(682,117112015798416),(683,1085470319030231082),(685,16175014092),(686,136905372565582),(687,5903674262249538740366),(688,9187559539073642471538),(689,136903762042994),(691,968391028141899890),(693,136355281272947),(695,10551929453568162258970),(696,124259244089458),(698,127558852591730),(699,124259109585010),(700,15839436914),(701,136353804386393),(704,136903761952921),(707,968387729405624455),(708,299608089085196348100224221206),(709,1040449725315334286),(710,98968060395688),(713,14027432124),(714,112163609067634),(715,12987052816778589241376),(717,72845307768097495178485815),(718,1062178850905948235338357096462),(724,71946493708433412669367604883407241247),(725,14564335804),(728,972895731307823254),(740,111063224967282),(742,136355281313907),(745,136355616759923),(747,103375628089502813068115986),(748,9150422813660022513722),(750,14430150810),(753,53199119357155448965939336),(755,124259378307186),(756,136903694557298),(757,10537295986),(758,7626485626920758319577906935300162),(764,1085484072322023622),(768,30226576963107594317611036),(775,8523368657785053610098),(776,118761685311602),(777,116562259992721),(778,31133049944360135990435854),(781,16174653597),(782,136905036890226),(783,9150670557827942711496),(784,7600923335263932358715),(785,124256962101362),(787,8338874179505261527154),(790,9150512907648506642489),(792,16174948559),(793,124259042713800),(794,108202698242195238399959087),(797,14429667442),(799,98967590600871),(802,869296444452053127),(803,1292558934397468686),(804,14206428078128464511811598),(805,13282196222757367775272),(806,124257364779122),(809,12483231811),(811,10551893420373029634070),(812,1040442028130115750),(813,11806461178465904492561),(814,127005875413106),(815,1085494518957547689),(817,1117024664621465800),(818,827014072463315075702471385119),(819,534852967607865303783185719431),(820,1117024664621220008),(824,7969952810479152873606),(828,1679547),(831,4021809089018348453932),(833,1121528812729393357),(834,132504708554922),(837,136904701296754),(839,1121515066552057970),(847,1933373),(848,1072087206259336866963938205728),(849,1121528809910419486),(850,14564319436),(854,136355616858227),(855,1035928528602734689),(856,118211593429015),(858,93696068076206599713513494),(861,127007150391410),(862,1085495067438227601),(863,132506319274143),(864,12550561906),(865,614090803558089643885612679282),(866,134155922456690),(867,118208171434098),(868,819754099772031030),(869,12483190880),(871,102265185525790),(872,124807254859944),(873,64987289796530653948436616),(874,91280983714334314741415950),(875,12987485171139580911648),(876,14430060658),(879,12549906486),(880,136900808777842),(882,132506319274158),(884,282270278373169389826809610246),(888,7600878300365559554063),(889,963870386016215063),(890,1540348724801626143),(891,12549906462),(892,100952205375930160650936367),(897,36838001877023),(905,14351864145614343323654),(906,8486466158039661658246),(907,14499438098204019736582),(908,14315123789751604543522),(909,2312442300355490579888528234397714),(910,14942159955973048975366),(911,15089733908562725388294),(912,1042382087290659613793833115686),(913,31435871731116696058249230),(914,106391301806169801298804766),(915,3514655),(916,10552379826725038841878),(917,1000285777286429109445917474850),(918,279803768244540444497489870862),(920,127558852329586),(921,103371053328503228854747203),(922,102266796138550),(923,14499591230488700059682),(924,1417387),(925,7084369466306188484638),(926,108202661326189092844003375),(927,3449113),(928,12147990642),(929,2271889873847502041422045460684834),(930,15237406969485557424159),(931,118761685434482),(932,3383583),(935,103366957998188231465033759),(936,3547423),(937,14794739135668052885538),(938,26576044090),(939,129754990026866),(940,26844479546),(941,8855301948774091194429),(942,13892796555),(943,3186983),(946,3186987),(947,102809639051279),(948,4381475898980263973644066373107848),(949,27381350458),(950,19647258394225192691089440),(951,16624574865262352122691598),(953,3481903),(955,34155991687194967395319822),(956,3186995),(957,23878683279857277890461727),(959,10588822942266880737311),(960,1589801458478759958),(961,1121523315238363340),(962,132506654728361),(965,3547447),(966,66526426882115),(968,13577312604387119996975),(969,846764701413179539),(970,1116992773347090489),(971,80273610948675),(973,117570471193471488694116358),(977,3547457),(978,1116998271308333089),(979,71946493676246668789299004826024402958),(980,14647165200672710262850),(983,15052993570294320398402),(984,3252579),(985,1116998270905163831),(988,132505581273289),(990,1040450275608019079),(992,3481935),(993,3514703),(995,1292586425275514912),(996,9150449851754554531870),(998,29319845686869884500394006),(999,3449175),(1001,3514711),(1003,9150666030035837517881),(1004,41210936217137444710276021427191939102),(1005,711649014735487006),(1010,11437508310082001494038),(1012,3285347),(1013,1035908187906162790),(1014,1679530),(1015,10551893420373096783894),(1017,3383655),(1018,299615645461855750389538013198),(1019,1400676665629884454),(1023,39881018525342561399556333858569052186),(1025,864753256298569792),(1026,64986551913254707258335368),(1028,1080944184179867760),(1031,13208413754460270772294),(1035,136903694655641),(1038,1116972981198831736),(1040,1896081971361808440),(1041,51683349887643250088689678),(1045,299616552525258930575983132742),(1046,6936750478822166659216),(1048,11806208973589243494429),(1049,927828391099752463),(1050,1445717610041311280),(1051,13893214378),(1052,117570471175457090184601610),(1054,1581102),(1055,41210936217151951820151936521968410656),(1064,8855364983772758269967),(1066,12618036865563303231567),(1073,132500950171782),(1075,36572404390318332344270870),(1083,864778550032515136),(1088,8486322008206566809616),(1089,24181431311140196295327758),(1098,810742502202245148),(1104,23879015370781403396653070),(1105,127004197142558),(1114,8855473096552094556231),(1119,1417373),(1122,819735405792378934),(1124,837749804301860922),(1126,864771402066083904),(1130,927821796849270862),(1132,14315123807345938333762),(1134,80273610948704),(1137,1040432130444902538),(1139,11437373171306787553299),(1141,1445722007819452472),(1143,299615645461891771489036132384),(1151,14362001441),(1154,136905372663977),(1172,963872582959571002),(1201,14362820694),(1220,1035926881885814886),(1222,1080962878159519856),(1226,1116991675178483832),(1234,200118431744044),(1236,12322934001327489499206),(1240,2629919),(1243,31435871654537908059422734),(1244,1117019159009239136),(1245,1116998272918749241),(1248,2941215),(1249,1292568830941724704),(1250,3449209),(1254,3088753),(1255,1117012018828288152),(1258,3383599),(1259,36574286124867380446691360),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1263,13872496542763753201752),(1264,2892063),(1265,279803768724178316658479456278),(1268,36573843430029008950460454),(1269,1085491767695327406),(1271,594245071879327059109264850984),(1272,3481959),(1273,36573843362457421347078166),(1274,1720527),(1276,74962256293718157952106630),(1280,11142297321521979711530),(1283,3023151),(1284,11806425149669892284448),(1286,64383048328715367900954771),(1290,105563720646689),(1291,1020099166546597742856454406176),(1293,11437526296992653131814),(1294,13577348635934796931113),(1295,118211527385238),(1296,14508844018487257410519054),(1299,31131869222130632009891854),(1301,2629947),(1302,16175136976),(1305,29319698112917294823981070),(1306,1121523864993988761),(1308,16175087818),(1309,19647258394216945615552526),(1311,12952387614),(1312,1589895470011703334),(1313,6752269527285920596103),(1314,3514721),(1315,2892097),(1316,255041945181199821217651351566),(1317,3449143),(1318,65288746528717261354746001),(1319,7637726759670443630735),(1320,86322065752122),(1321,1040449725382910154),(1323,34154552733070276633559054),(1324,3383607),(1325,36574286156372784414244886),(1326,36574286084320138514333728),(1327,11843201539279130247199),(1329,2810167),(1330,195611453197918226425913270294),(1332,2810143),(1333,26599578080260235488083990),(1334,3383639),(1335,3088727),(1340,3547439),(1341,2810191),(1343,1117010367546597430),(1348,118761685434515),(1352,19647258394225192422604814),(1353,8486466157489234174016),(1354,3383631),(1356,132504909906065),(1359,100949475365906288218857546),(1362,13208413754460270542886),(1363,19647110820264355939139598),(1364,14508844000472858901004302),(1366,8892141388778314014750),(1368,8486340030308973068315),(1371,3481969),(1372,596758433233301074223644999712),(1377,11806208971939372072977),(1378,6494024117452704669832),(1379,1116998273120780461),(1380,7084382987553988771984),(1382,968387732895285383),(1383,65289669010057027776749704),(1384,1720525),(1386,16624574905800796888285198),(1387,2028404386284037923462673126735878),(1389,1693488165703065656),(1390,6862832853051513225232),(1392,19647258394225192691040270),(1393,87421577379936),(1395,1116976274834137143),(1396,127008761258150),(1398,13208332681418425950255),(1400,15167873163),(1401,13893157006),(1402,8892393606303452627088),(1403,111225640025575111036100625),(1404,16175087786),(1405,958573),(1407,1998909),(1409,1999089),(1411,118211057508499),(1413,279794095952431733781381193750),(1414,19647258430258388293386262),(1417,14094393491),(1418,1933493),(1424,14094557338),(1425,16711852220),(1426,1080959577744744497),(1431,3449191),(1432,1040449725315760270),(1436,111225344855148633803726895),(1438,31435871654542306642878486),(1439,34155733468823776454246414),(1448,1679514),(1450,13960339654),(1452,136905573990569),(1453,118211594494102),(1454,6715263390866586460175),(1456,1080982122229792827),(1458,26599578134303431016529942),(1461,10551929440923711389721),(1462,127007620407462),(1464,16926990841650492131688462),(1469,29319698144468883111936022),(1471,98967590600800),(1474,1040449725315334291),(1476,1851597),(1477,15168299213),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,26599578080272879938953242),(1481,15839084683),(1482,12987052816778052313120),(1487,55616491349509745386070151),(1488,7600923328665922953231),(1490,116009685147786),(1491,118761685926023),(1492,114363102478471),(1493,10551785325185745502233),(1495,247605539200120032794440384522),(1497,132506654679185),(1498,747778050492341194612722188326),(1500,12281397278),(1503,1040455772629491847),(1506,1121523865061171353),(1507,1302574),(1512,1121528814205984976),(1516,1504311682318065678),(1517,96718234826095207838384153),(1519,1261651),(1520,679963),(1521,5903665253401217884300),(1524,34156139369251542462447686),(1526,16376094877),(1530,10588976082247068614688),(1541,13624639659),(1542,1654811),(1545,1085481872358776937),(1547,34155991687204313848217632),(1548,1974453),(1551,14094393501),(1553,5903674262249740050567),(1555,123314123386407213708361757),(1556,931039717331005828323848421448),(1557,972895731106177177),(1558,15839273117),(1559,14094147731),(1562,70427898814747242860322966),(1563,534854176828936409132123234440),(1567,132506990485703),(1571,12987449133545864831007),(1574,1950076232918024206),(1581,16175087821),(1583,12323911273100780077126),(1585,118761685434439),(1586,8560329705972183711912),(1587,297137347494716231541116469282),(1595,1302667),(1596,1532043),(1600,1017924578943811722),(1605,1532077),(1606,16711639221),(1612,123616834470152191827386402),(1613,10551929453568162258958),(1614,819717260024864822),(1620,114363102126219),(1624,136354006221005),(1625,851282596369686674),(1626,240186664156269352916145717279),(1627,16174882992),(1628,34155991763778153507848224),(1630,1040445326933483655),(1633,515044717463179285298995609736),(1634,1679548),(1639,1121523315305160857),(1645,123615100291544634567647238),(1646,117269494144196338226946082),(1647,26297162157915291007500302),(1649,710614156725252678529719926816),(1656,1654931),(1658,106115086336030),(1661,34155733468823776722681870),(1662,1450157),(1663,2398328957001978265617),(1664,127243907148985244444270679),(1665,15168282794),(1668,7084369463005371957271),(1670,711654512695975969),(1671,972895730300936330),(1672,571996609764109550677863374870),(1673,941365585442832528),(1675,8523413693231168536719),(1676,8486470663288824971398),(1680,8523413684433464967302),(1683,941366135332012048),(1684,7711671320714378879023),(1685,1040445877024710791),(1687,12322861933837510909966),(1688,1040455773166624934),(1690,15168299178),(1691,8855274904080005603375),(1693,65289853522512868277403784),(1694,11031603344631304355874),(1696,1044962121573064870),(1697,128107534688406),(1699,13557293213),(1700,13556883499),(1701,10671095862),(1702,1035927976296177703),(1704,14295728282),(1706,1040450824827379878),(1708,711647911263723535),(1709,927828394320977935),(1710,12617969311018801094687),(1711,100949106403997718168330257),(1712,7600896314770914394139),(1713,8855274911783164182555),(1716,26296202859679909463449614),(1717,12322934001327489499150),(1718,827016490278240978391219650574),(1720,911186135677808726171221499951),(1721,279805884750272098667825020966),(1722,7600923336362504347663),(1724,837768498281513018),(1725,810742502202261534),(1726,864790096045736000),(1727,8523413693231168536710),(1731,779210707002671249),(1735,62871706577759590912499848),(1741,435806883542358030672054009992),(1742,65289927304997658451706002),(1743,815239504021635225),(1746,1286283),(1747,837756402579759239),(1748,12987016787981905813536),(1749,13577348635934797389872),(1750,111225640025577860217970735),(1752,26599578134329822517215302),(1755,1121528814205984944),(1757,136905036882101),(1758,945858186933665938),(1763,16376537276),(1767,14564368572),(1768,1695898),(1770,8855364996965891448886),(1773,119311374590104),(1774,9150666051479267508390),(1776,1062973769357050028),(1777,1085462078800461854),(1781,9150296691430516383774),(1783,1035945575932084363),(1785,6715326496793754263686),(1786,124806650757288),(1788,931005871798895159290219675704),(1790,123615100178952994481725446),(1791,13557522589),(1792,136903225057464),(1796,8486430102296889712670),(1797,4464580488031405129753),(1799,927840490828922958),(1800,8486430115490425069607),(1801,9150620988537844391975),(1802,837768498281513075),(1804,75264524642109965081100456),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1812,3367548648892260790728930442054176270729756678),(1814,15168135341),(1816,11806425149670160719904),(1817,11806208974138932191257),(1821,23878056036510077672480790),(1822,13960339595),(1823,8855301948225745174700),(1825,12322888959833724805134),(1826,132505111371921),(1829,14429937811),(1832,1396207697464320050),(1833,91284893901607603404111910),(1834,15167996043),(1835,6044886001461046055642087851098151),(1837,123617129618052973334986786),(1838,1695891),(1839,13960339471),(1843,113643491624268673533354039),(1845,9150512902143969075257),(1847,13960339591),(1848,1116998272919207993),(1849,13892698183),(1851,132505044361386),(1853,16174915754),(1855,927847086824210465),(1856,41210449345230768672792641907717226632),(1857,65288783422209257534333078),(1859,132506654736553),(1860,105565599457344),(1862,6862891410292029530143),(1865,1974460),(1867,151046518514938761147261861910),(1869,7600761173241753772063),(1871,124807523311784),(1872,7600896314764337471503),(1874,86871888756769),(1875,111611772813446),(1879,711654513232846881),(1880,132506654875817),(1882,869295894763380881),(1886,1085491767493902508),(1889,1040449725315760209),(1893,1080982122230399088),(1897,34155991763778151293124625),(1898,1040455771018895529),(1899,1017924576259162246),(1902,102264246001680),(1904,102264782872600),(1906,1531950),(1914,13893156879),(1915,131953878524016),(1917,1117024663345430617),(1918,136351925076083),(1920,1117010367815032890),(1921,127007485706375),(1923,75264635318065312367788238),(1924,1720459),(1925,534854175943384603354314457224),(1927,100949475365906288218857486),(1929,7747992842361058353166),(1931,118761685377159),(1933,927847086018904097),(1934,1040450275608043655),(1939,16926990787607296603275286),(1941,8855364983771751915550),(1943,11806425149670160793647),(1944,4381461043096104420541146531512456),(1946,8892168412026620747834),(1947,7747988333813628657678),(1948,909829390988296291),(1949,8855473083357954695207),(1950,6125797787819870336855373083172906),(1952,195611453197918226425913270297),(1954,1080949679992610849),(1957,4178651795082777512440015679045646),(1961,1292580927314640918),(1964,10551893412126692392977),(1973,1499182),(1974,11806740428032691372064),(1978,100610615795727),(1980,12322785372643577421855),(1985,279803768576604364068803043350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe43e184790df1 0x11f447b82790c5e 0x173e0c8895508ee 0x253473b84450b35) (w 0x5dc2e78557057e 0xf143294557889e 0x155c0bb82030b37 0x26c722884c8407)) (q (w 0x11dc28a851b0a52 0x30fc30f409b88f2 0x18c427785f90b9f 0x1a042bc809b129a) (w 0x166c38080331272 0x9e431787f90f86 0x155c492820311ee 0x255423e847702ee))) (q (q (w 0x1c0c455409b8322 0x2534361873282ef 0x11ec23c84771352 0x4c44a8895b12ae) (w 0x296454a8a6d075a 0x2bb20c8c35b0136 0x1bda101c47d08ee 0xcb418683af03ee)) (q (w 0x155e1e2809b12ae 0x25320bbc1771271 0x1a94075459b81d6 0x80c4a689550cf2) (w 0x11dc3e089f11c46 0x29b437a879f08f2 0xcb438184670f32 0x311a2fcc09b12ae)))) (q (q (q (w 0x13bc0758a530b76 0x1bd4101894d12aa 0x29b43f98a451c46 0x119c3cc87a1152a) (w 0x254422888ab0e06 0x255c196847908ee 0x18a64ad83c50136 0x11dc711859b0de9)) (q (w 0x25545368a9508f2 0x1bdc2cdc7f30406 0x1bd433c85448ca7 0x25322cdca6d0b36) (w 0x1a744a88b550a66 0x123432084d109ae 0x2532268c679146a 0x123418d809301d2))) (q (q (w 0x253c24481450486 0x106c4378b2309a2 0x17e42328bdb0776 0x11ec23c84770e06) (w 0x1e6404d8957065a 0x22ac47b859b1016 0x24e431484511272 0xe9434544d191ee)) (q (w 0xb745d7459b89a2 0x119c23283bd0782 0x1e8c53c8a0102ee 0x166c4aa82030ff6) (w 0x14467895308a2 0x255c49c832d07ea 0x28220bbc8f70136 0x1e8c53c878b0aae))))) (q (q (q (q (w 0x11dc13c880f0ff6 0xf1404d895708fa 0x1a644e686ea8b37 0x1cc438c86410716) (w 0x233c4a9826f04e2 0x3da138c09b12ae 0x1cc463282ab055e 0x14a40698641109a)) (q (w 0x24c55b869b0d32 0xe942ab830d0f0e 0x130c04d8957065a 0x2554243867d041a) (w 0x7a155c8f70b36 0x292c40583ab143a 0x9c4155877113aa 0x121c163867d0eca))) (q (q (w 0x233c4a982bf05ba 0xcb41fa8007000a 0x25541e2809b12ae 0x3a0a002c8f70b36) (w 0x1cc4632886f055a 0x1bb432085bb02ea 0xd6c25c86cd0dd6 0xe941d783ab0262)) (q (w 0x292c4e2820d0986 0x1bbc3018950800f 0x9bc39886410d3a 0x27544e2880b000e) (w 0x7e04d89570ee2 0x6641d6817510dd 0x1b1425c84bf06b6 0x1bac37786cd0b76)))) (q (q (q (w 0xe944e28a4b0f9e 0x21320bac20d0986 0x1a7429480d301ee 0xaec15b8175101a) (w 0x1cc46ee82650c82 0xc2c137809303aa 0xcb4002801f0612 0x130c1e2809b12ae)) (q (w 0x23dc4ad859b12aa 0xaec0ba4005841a 0x75439882650c82 0x11843ce800704de) (w 0x26c4ab832d000a 0x166c4aa84c3078a 0x12e2002c8f712b6 0x256c37586cd0322))) (q (q (w 0x33c32940078986 0x9bc2a582bf1a06 0x271400386410e62 0x119c3cc879d13aa) (w 0x166c4aa84c3000a 0xcb40bb895b078a 0x23dc04d89571272 0xa2c0ea400589a2)) (q (w 0x7e4d48950800f 0x80c069c7f90f86 0x5de3e0801e82eb 0x7e23c8477003d) (w 0x2552002c4450009 0x11dc1ee84c302ea 0x255c47b83a508f2 0x249438080050136)))))) (q (q (q (q (q (w 0x141884175800a 0x11dc3c6859e8323 0x1f42138c94f08f6 0xcc4ad827102ee) (w 0x255c23c847702ea 0x6aa0bac0050136 0x80c4aa81778986 0x253400288f70322)) (q (w 0x80e3e889f102ea 0xc5a002c0050065 0x253a155c47b08ee 0x144ad82ab07ee) (w 0x5d44a681910406 0x5d6227800592a2 0xca0c8c4570009 0x27c4407895b089e))) (q (q (w 0x64445586f50fa2 0x1423e847707ee 0x64604d895712aa 0x6440bac1750621) (w 0x256c069880e8323 0x11f423c84770066 0x253404d895712aa 0x34e002844f0322)) (q (w 0x6461cb85371641 0x7c4a68bbf0f2e 0x1c413887d10f82 0x113c019895b07ba) (w 0x26c4ab83a50986 0x160698175000a 0x7e261844f07b9 0x1b7a04dc4eb1901)))) (q (q (q (w 0x5244a640d3800a 0x23dc455821f01da 0x111c49c845308aa 0x24944a88005121e) (w 0x156a069c95701a6 0x1b6406982a909d6 0x1422a890e81a7 0x14229890e82eb)) (q (w 0x39bc71e87968407 0x23dc711894d1cba 0x1f744ee85290406 0xaac3e88a6d0f82) (w 0x253c23c84770b86 0x24e40ba88ab01a6 0x2544002890f088e 0x141a8890e81a7))) (q (q (w 0x2492069c0d312b6 0x144878701089a 0x111449f400581a6 0x5c638f817081a7) (w 0x1c3a0bac3770d51 0x270c0fe42038b22 0x1d7c3b28e5684e3 0xb741e683d10e32)) (q (w 0x3cf45048e31061a 0x3a8449688c7065a 0xc2634f84648557 0x385427082ef0d09) (w 0x1aa42948c191106 0xc2418f870d1d0e 0x1e6415589330d02 0x7f43a687490ee6))))) (q (q (q (q (w 0x3a241288efd1d42 0xe9438081f10066 0x114c06480ed088e 0x1f9437542ab8c4a) (w 0x2992177c9c51496 0x38ca188c2170786 0xc5e10b85211362 0xd465d380db0a75)) (q (w 0x1e0223bc5730be9 0x8644eb86070d66 0x201a23cc3c9026a 0x1b2a23dc9a51cb6) (w 0x28b477b8a09020e 0x287c6a180c91d12 0x115c225820d0706 0x82c22a848d04a2))) (q (q (w 0x16642ee8b511ba2 0x222449680331dfa 0x24c22887010092 0x1ef42a3447d800a) (w 0x12fe01986e50d5a 0x1b2c0ca81071411 0x222449680331dfa 0x3bdc0028e890e02)) (q (w 0xe0c0648251097e 0x2ee422b844b0b0e 0x12401981f10b32 0x24c228847d0676) (w 0x33c40e2433b8e02 0x2cc42a3447d8bee 0x32475084ef0356 0x3ca25fc0930e02)))) (q (q (q (w 0x12a402580430626 0x15ac4648a1f05fe 0x1c042b285730a76 0x3ce11180490066) (w 0x6745fa8bab1dc1 0x16cc2fa85bb09ce 0x94404c884901e6 0xe0c39a847d09de)) (q (w 0x114c1118e8906e2 0x12444484bf0892 0x1c0401988a71dfa 0x1232079c33b0126) (w 0x17d45ad840b1b9e 0x37ac45c42ff8b66 0x20fc0548281116e 0x173433e866b0c6e))) (q (q (w 0x15142d38833054a 0x35d427585bb09ce 0x2a43ed428189de 0xa042db84a911aa) (w 0x14ec50f8d43145a 0x113c0648e4b05fe 0x13ac079833b088a 0x111411f428189de)) (q (w 0x24c6ad82ff9986 0xd561aa8e108627 0x134641f80a90fb1 0x148628e89cf0509) (w 0x287c06d804b0625 0x19ec20a85dd091a 0xcec5668d5b1bfe 0x24c140844f0192))))))) (q (q (q (q (q (q (w 0x148229dc0f30cf2 0x15142b285ef0096 0x12cc3de85b90a3a 0x111433c853b0a8e) (w 0xcec5668d5b1bfe 0x3cc140844f0192 0xa04583847f0126 0x2c1c23f40f381e6)) (q (w 0x1f6c3b388d48503 0x1344054849e8677 0x392c19d447f907e 0xa06228828109de) (w 0x17d219dc5d508f1 0x1c0446485730226 0x11fa140c0f30502 0x135c26a8e3f0dfa))) (q (q (w 0xc4c11f854f01de 0x2446ad80931066 0xde2107c20f1aea 0x2db410743138722) (w 0xf4018854f041f 0x324049803f15e6 0x5640dc8165089e 0x3a23cc0f30502)) (q (w 0x3bc23c8c19069a 0x3246ad8445047e 0x24c01f8af3089e 0x3cc0b2803102b2) (w 0x322c0dc80910502 0x3246ad81b905fe 0x24c01f8af3089e 0x3cc0b2803102b2)))) (q (q (q (w 0x8fe20a87ed0502 0xc41428377041d 0x3246ad8159007a 0xfc5798165089e) (w 0x1774246809301e6 0x1114140823f16a2 0x1062018c4310866 0xc4386866f0626)) (q (w 0x3cc0b4800d0bee 0xcba018c281047e 0x146fe871f06ca 0x14613833a841f) (w 0x123425e820f1256 0x22242ee8b51013e 0x1cd44538ee104a2 0x231c49680491b4e))) (q (q (w 0x2bcc01880331dfa 0x5a40b2803f02b2 0x1c0407982810032 0x67c79340318126) (w 0xc7441c871304de 0x108c18f83370e32 0x41c153846705c6 0x94410980a50d96)) (q (w 0x3bdc74483830e6a 0x1a0422484531662 0xb4c03886770a8e 0x24c2cc88a7097e) (w 0x3bf401884f500be 0x222449688c70066 0x31dc00287010092 0xc60188c790062))))) (q (q (q (q (w 0x14f2079c445128d 0x15a4506420f89de 0x389c03086e8847f 0x1e2c2b78c9b0762) (w 0x12e2140c0050ea2 0x9bc261873115b6 0x27141d683af06b6 0x2e2406742859496)) (q (w 0x16e2171c4c30e8e 0xc4e25982ff895e 0x1405380a10e25 0xcbe22888b8863b) (w 0x2472119c2330abd 0xdac362433b889a 0x11e62298734875b 0x11fe1648c191c1d))) (q (q (w 0x127e0a785e11511 0x12fe019806f1301 0xf4c3ad8d630661 0x85c019899f03c6) (w 0x4c422689471172 0x21ec223816702c2 0x113477b415b82b6 0x15e20adc15b02c3)) (q (w 0x13ac24685e70cd6 0x3b2c3a38b5b0be6 0x56e0b0815b089a 0xc420b0c4b303a9) (w 0xf40b04167826a 0xe2c12b41618626 0xcd44a342178642 0xc4e36d848c8623)))) (q (q (q (w 0xcd60e081c31011 0x226445c82151301 0x135e0e08ef689a3 0x12fe0e0800d097d) (w 0x44c290c9f50821 0x2940b8453b8236 0x27d44b388b5013e 0x5142b7874b0f9e)) (q (w 0x239407d853b12ea 0x6ec45c811b033a 0x1426b84bf123a 0x259c070898082e3) (w 0x25d229dc14513ea 0xcc4cf853b0a42 0x5c40fe874b0f9e 0x70408d8113033a))) (q (q (w 0x24744cb81bb1172 0x6ec26884d7097e 0x70477b83970366 0x46e22a891c8227) (w 0x14dc0b8c1130be9 0x135e08e8170897f 0xc6c2478d211169 0x1c1c27089670cd6)) (q (w 0x44c00685f71cba 0x22e448e81450192 0x15cc4ba8451089a 0x134218dc44f1626) (w 0xc6e18d845117da 0x3ce45c821f01e5 0x2602268c1131ba1 0x3bea079c45101e6)))))) (q (q (q (q (q (w 0x122431e848d0caa 0x90c1378f3b091e 0x15b40798649059a 0x25d40a28b130ab2) (w 0xafc226891d097e 0x114445c80a90832 0x44c26b844f0192 0x44c23b84d112ce)) (q (w 0x21ec18b833a81e7 0x324244848d00b2 0x263422888b9089e 0x10c421684c9128e) (w 0x259c25f831b0852 0x15cc079841b09a2 0x12fc77b81710ada 0x44e0af82e281e7))) (q (q (w 0x326a058c2790161 0xa320afc2a71362 0x53c2d94171887a 0x260028008859b) (w 0x1c7a18bc0050e39 0x14300431b800a 0x113e00287a88677 0x1eba25fc00511b1)) (q (w 0x1438944d1800a 0x1486002871689af 0x17b229bc00519b5 0x14139453b800a) (w 0x14f60028e2884e7 0xaa081c0050205 0x1441c402b800a 0x155e0028ad68a9f)))) (q (q (q (w 0x19fa2afc0050f35 0x146134569800a 0x1276002849c8adb 0x1e9a1acc00506b1) (w 0x140144587800a 0x14600280508053 0x1fa29fc0050a7d 0x142d4407f800a)) (q (w 0x10600280408b23 0xbc2083c005020d 0xcd431d4005800a 0x5e40e7860685e3) (w 0x1d2c3a4873f0fba 0xf0c09a83db1756 0x2b442734179843e 0x22640bc887b039f))) (q (q (w 0x251c31d819d0372 0x18442dd8981088a 0xcbc257844d123a 0x440b7417985e2) (w 0xae615c83e082df 0xfaa020c6170081 0x171413542f18432 0xcbe0f887fe84d7)) (q (w 0xcd60a28f530add 0x210445b8af71179 0x151c36c43db9172 0x1d4278815d1bde) (w 0x85449543e18eba 0xd941d843eb9112 0x70c38083ea86cb 0x1aea1f5c75d036e))))) (q (q (q (q (w 0xf843ae807b09e2 0x166c1f586ce8b37 0xfae3ae81bd0386 0x1d740e181bd0d9d) (w 0x1d741f0807b0d76 0x14242f9407b89e2 0x6741ef8334837b 0x1ec1f58527091e)) (q (w 0x13c40768b31003a 0x1cd41f0875d00ea 0x3b43ae81c30b36 0x1d472e8ed680eb) (w 0x1ee678807504a6 0x3d21f0c4d7097d 0x1b3452e43eb808e 0xf1435a86ec89e3))) (q (q (w 0x29b45ef85a08b37 0xf24438459f8f32 0x135c38c43c992d6 0x16a6277807a8b4f) (w 0x130c31345d59cde 0x8ce0a582328bcf 0x3c4a179cdf505e5 0x170c3e345ed8a66)) (q (w 0x21ec45a80d48bdf 0xb4e1698b9281ab 0x17e607584830d49 0x35c1c384c718cd) (w 0x1e643ee846508ce 0x180e3a881fa8c03 0x2e3a303cc190d91 0xcdc199864b0ad2)))) (q (q (q (w 0x89e19e82268ad3 0x18a60ac80470731 0x229a31bc1290919 0x81c757464b9d1a) (w 0x1b6433583dc840f 0x111c103870d088a 0x81e2258eaf087a 0xf72329c3f50091)) (q (w 0x194c21e86d902a6 0x24aa0a9c44707ea 0x54e1038153088a 0xae2103c4c318c9) (w 0x96a0a9c44b02a6 0x54a15cc15902de 0x62478b417182e2 0x626043825d03de))) (q (q (w 0x37d46bc870107b9 0xf8c0b88653888e 0x54c106843d08ea 0x11c0c485e28cff) (w 0x6dc0f5418984ba 0x54c33f80870312 0x626106843d08ea 0x10f40c481230f25)) (q (w 0x626222820d02a6 0x4322f1c159173d 0x7ba072c80501ca 0x178c072825f0106) (w 0x111432983e3024e 0xd0c0b8820d02a6 0x2dfa072c43d0312 0x43644a8d7b042a)))))))) (q (q (q (q (q (q (q (w 0x5c67858d3b0b65 0x139c0c785ab1b1d 0xb0c29c85b30313 0x8341a18475029e) (w 0x1a44246418f82a6 0x2b1407c8301099a 0x16bc12e8181010a 0x6242578ba70b66)) (q (w 0xecc0a982c30306 0x8341a18475088a 0x394146810d031e 0x53c6de408582a6) (w 0x62438084af0e8e 0x1114325834308ea 0x54c146810d041a 0x21604288b101ca))) (q (q (w 0x10ec04240f988d2 0x6262f085e88303 0x66c0c181251965 0x12bc5684125986e) (w 0x14c223812509ce 0x3941068d7b0852 0x54c07c8181010a 0x22c4380864a81f3)) (q (w 0x3e404280e50852 0x3af4758854681f3 0x39416180f88307 0x63e13783b081f3) (w 0xfc414d800b1b35 0xe7212ec663057a 0x139c12e86870986 0x14c09281890bbe)))) (q (q (q (w 0x3e42248447021a 0x11a4106815301ca 0x21421d808508d6 0x139c0924189888a) (w 0x43402983e91532 0x6241a784450302 0x111c106808501f2 0x205a042c0e502a6)) (q (w 0xb0c21b40f98bc2 0x10da072c0e5010a 0x111404280e50d9e 0x162c08b80ea810b) (w 0x49c133882c81cb 0x54c0428ea5086a 0x1340074117841a 0x5a026c1590c8a))) (q (q (w 0x3a940a9814f02de 0x6cc00b4125810a 0x17da0c0cea5036e 0x1340c081e700e6) (w 0x3a940a9820d0872 0x1232039c117010a 0x64c02780350b62 0x564026808d09ce)) (q (w 0x1cc0f481ef0302 0x2147528153041a 0x4c00b404d822e 0x129c2464013801e) (w 0xfb415c8c34802f 0x16a039c5e1178a 0xd60cc85b7006a 0x4c01a816f0981))))) (q (q (q (q (w 0x17841f68bc500e6 0x1340918117041a 0x4e0428ea502a6 0xd60a981590249) (w 0x1d1a02dc48f05fd 0x1324662807389ce 0xd400981290e16 0x3a9421e8117009a)) (q (w 0x4e2258153010a 0x173201ac5e11e2d 0x147431d85f70a0e 0xec01a82091e2e) (w 0x215c118897e806b 0x6bc066403b928a 0x59401a820b0026 0x33f4077404d841a))) (q (q (w 0x5c412081d9015a 0x4c61582fb0332 0x134023820b001a 0x8340b2803508ae) (w 0x3dc28680ee801b 0x3d411186d8810b 0x11c228800d09ce 0x361068035009a)) (q (w 0x2cc10581af0441 0x340b28013041a 0x36009800d045a 0xa9450a83eb09cd) (w 0x34009820d0db2 0x12401ac2990c22 0x4c00683710372 0x4c00683b8809b)))) (q (q (q (w 0x22402681eb0092 0xdc401a820d09ce 0x4c00682a5142a 0x3c2548ace806b) (w 0x1360448087091a 0x4a40268f1701e1 0xd431481930332 0xdc450a8159008e)) (q (w 0x34009820d054a 0x13624d897e806b 0x23600680131429 0x4c04680470549) (w 0xbd42c9408d801a 0x18a40cc82b3001e 0x3c5c06d848d010a 0x2340ac81930252))) (q (q (w 0x285401a8371054a 0x236006820d0026 0x234273850b0e0d 0x4c0068035054a) (w 0xe7c26486d8815b 0x176c26785e1015a 0x3401a82a5011a 0xd427385930026)) (q (w 0x4c00682a5011a 0xdc42b98c2e801b 0x6ec23b40358026 0x6bc10d8ae2811b) (w 0x3be3098522815b 0x229a07acb5b0919 0x24fa08bc8890426 0x4963218d711b5a)))))) (q (q (q (q (q (w 0x2b2094c14f0821 0x4c046863b0d8e 0x1c040ca408d801a 0x236009808d0092) (w 0x12438081171d11 0xd40f183f2815b 0x4c04680ad06e2 0x6e431d4035801a)) (q (w 0x23601a801306e2 0x45e093842b03c9 0x1134093c3790831 0xfcc0da82cb02a7) (w 0x99c043842f0256 0xa9401a800d041a 0x2340098a1506e2 0xd408b8152810f))) (q (q (w 0x440468433041a 0x4c1528371036a 0x4601a82d5006a 0x441f981b117c5) (w 0xa9401a800d041a 0x8fa008c01306e2 0x14c246801506da 0x6c40a78123058a)) (q (w 0x2241f984e70da6 0x285404380110106 0x4c10682a506e2 0xd42288035001a) (w 0x4615b8084801b 0x1392009c6870aa5 0xcea00ac0090f6e 0x24fa01ac4fd0b0a)))) (q (q (q (w 0x14a455c4025804a 0x20e20f846480a7 0x362042c07f16f5 0x2dac0ff83fd039a) (w 0x275c414857f0ea2 0x1b1436686ed025e 0x4dc1e9801b0ab2 0x21e14287de8037)) (q (w 0x292c3e7859b0b41 0x9141874089938a 0x10fc6e3408d848e 0xd040ba40d986d6) (w 0x4ae08c8910822f 0x150c4b5412f828a 0x4c2c041379b52 0x14d42f78f58829f))) (q (q (w 0x5be3bf8c9a82a7 0x5c6136831b0fe1 0x258a0c0c5cb09a1 0x626098814505c6) (w 0x24ec4b585511221 0x196c20f872a8327 0x6c626b8317056a 0x3c020d9c24d1a61)) (q (w 0x28ca0dac5bb01d6 0x3ac07285bb0126 0x14cc300869c81cb 0x6ee0a48f6a836f) (w 0x7ec3ce83fd054d 0x116a0eccce3050a 0x130c3988ae90c6e 0x1a2424341e3819e))))) (q (q (q (q (w 0xa242a5863f057e 0x2c0a0f2c65d04de 0x174c65b848d096a 0x3042aa856a83cf) (w 0x306479a40c18d02 0xaac0ce81e70182 0x7ae1d2870108f2 0x1e1405c8c191af1)) (q (w 0x1c040f5890b0182 0x3cd47438d7883df 0x242c104c0b91832 0x7ae38081ef03d6) (w 0x22240e680511ed5 0x231c49982ab0092 0x29142cb4051925a 0x3db4083c7a1020e))) (q (q (w 0x24b4024888900a2 0x249c4958533126e 0x14cc08340519266 0x1f9c0528c4c820f) (w 0x67c6d4854f09ae 0x15b20e6c1cd0342 0x7be3e68b8d0ba2 0x28cc27185d10301)) (q (w 0x7bc2a7809f1106 0xcdc64c8719039a 0xa9c23384250846 0x12444481070303) (w 0x24b4028890b0706 0x24ac2998937118e 0x1460f58933124e 0x1420e6c80b036d)))) (q (q (q (w 0x7ae0cb80518e02 0x161c27087c51ad5 0x3a84061c32d0186 0x14cc463892d03e2) (w 0x624043859683df 0x7c485838312c6 0x14cc0f780c908a6 0x24dc49581eb1266)) (q (w 0x150a00fc0510986 0x15ba043cc290b0a 0x1e743a582a707fa 0x267c29980c28427) (w 0x30e054899311da 0x93210dc5710c1d 0x8dc0f180191b4a 0x2e240f88d630abe))) (q (q (w 0x27ba11fc8e50986 0x14ac4e287dd010e 0x28cc3a587490a5e 0x1cdc3fe823f03fa) (w 0xf4c1e6887b19ba 0x258c2e180a90c4a 0x130c5c480cf0436 0xc84193898b11ca)) (q (w 0x2ba46d288e2810f 0x9ec0ce8d630b2a 0x95a11fc4c31712 0x1e643778463083a) (w 0x1d2c3a4852f138a 0x21c11f81fd1466 0x1dec4728b250642 0x86c4b185c30292))))))) (q (q (q (q (q (q (w 0x18940f88b89019e 0x32405484c304f6 0x114c06480c308a6 0x7ac00f80510986) (w 0xa3c2f5881c810f 0x6740d18595113a 0x1e6404181cc8437 0xd741de8b0c8107)) (q (w 0xcdc3fe8737083a 0x2adc04185690666 0x1f343a687490b7a 0x1c410d856f171a) (w 0x14cc5c480c30192 0x264c4768921133e 0x1c624884c30c4a 0x1f5c2f385590b11))) (q (q (w 0xf744b185c301e6 0x2f845c640c38986 0x170c0618533084e 0x130c1ee896300e2) (w 0x21c1ee8963025e 0x7c02884c303d6 0x21e0dd898080e3 0x624142821312c5)) (q (w 0x21c48a89bb07ba 0x7c038898503d6 0x18ea00fc0510986 0x58412a811515e2) (w 0x2352038c4c305c6 0x8dc6d281e30522 0xff41fd8621065e 0x2e2422980c904f6)))) (q (q (q (w 0x199c0e240c38986 0xdf400585951daa 0xbac5748ddd0a52 0x275452281e50b2e) (w 0x30c7b687990f42 0x9ec4b3896b03e2 0x2e2406784530192 0x257c0cb807112c6)) (q (w 0x14400f84c3124e 0x30c00d88708187 0x25ac03889630b86 0x6e028801f12be) (w 0x6244b185c303b1 0x6c488862d07ba 0x25ac4af819712ce 0x144261801f124e))) (q (q (w 0x7e2948e5e8037 0x11f2028c6310ba9 0x13bc0f880c38092 0x93a08ac01b00ea) (w 0x1aec0d58bbf0322 0x13bc03a81150986 0x456744801b8036 0x9bc5da4191832e)) (q (w 0x123c2018a7903aa 0x165c59f8a330fce 0x1c46ba89630b86 0x252c49181f1030a) (w 0x6444a3893f03be 0x61608a801b1276 0x10043c5818f03a9 0x2dec5c687e7091e))))) (q (q (q (q (w 0x6244b185c30b2e 0x130c0c2890d07ba 0x248c0c881df022a 0x61600d893f1296) (w 0x3744294819d01c9 0x2332072c4ef14a6 0x6ac2fb8cbd072e 0x13bc03a81150986)) (q (w 0x179a00dc01b030a 0x4562a48509072e 0x2b20c2c2850f39 0x78a0c7c01b03e2) (w 0x64626182911712 0x2e9414586231d01 0x2e2406781e31e62 0x6460c885e70986))) (q (q (w 0x17ac46e8047032e 0xdc4152820d1b4a 0x6c10f81f1142a 0x2ecc6be41c5831e) (w 0xdc450a8c190c36 0x64400d81c503e2 0x36942f584bb008e 0x28541528371041a)) (q (w 0x71400d893f03e2 0x150c495401b831e 0x4dc4cf418f926e 0x18645c741378a86) (w 0x5040ff41918c2e 0x71631d89628283 0x766122854b11c9 0x6c2a384790dc9)))) (q (q (q (w 0x369c338844283cb 0x79c7498af506ee 0x7ae3568681004e 0xd0442480991a5d) (w 0x1e6454a804903d6 0x249c49b892b0aa2 0x79405c8b8903e2 0x19cc27086e505a6)) (q (w 0x1c0400d85470d02 0x151c2778a388133 0x32204cc0990036 0x249c2a3845303de) (w 0xe0c0c041e59266 0x222408381e51216 0x3bf449385330092 0x26449988c7125a))) (q (q (w 0x13bc06140998036 0x2660f8809900ea 0x262061cefb08e1 0x23a04cc6cb0e02) (w 0x11746d5869d05ce 0x23e32183cd07a2 0x35f204cc0991d11 0x154403e4181867e)) (q (w 0x5a60b486ae83cb 0x388a0f5c19d0c75 0x1564270885514f6 0x6742e185f50bee) (w 0x258c0768927092e 0x114c064893103d6 0x6c04c89371256 0x2cfc0fc8b7a83df)))))) (q (q (q (q (q (w 0x1542109c5c30a66 0x24ac0a285c30b3e 0x86e4858963126e 0x5142e18bdf082d) (w 0x86c49986431256 0x258c0f7890b0706 0x6c49b893103d6 0x167a0f7c19d0132)) (q (w 0x6742328ae103f2 0x2d4465b85948437 0x1c3427989ea846f 0x17d411fc6811606) (w 0x267a126c19d08a6 0x6ee076896b0376 0x33ec29981f9084d 0x18bc1e8827c83f3))) (q (q (w 0x1f044f884631c4a 0x1f543e8826d0f46 0xc5c42a87f10ec2 0x23944cb88b50a6e) (w 0x7e60d281a703f2 0x86a127c8eb08c5 0x114c12c80c90666 0xc5c12783cd07a2)) (q (w 0x25944b088d30c86 0x156427081f912ce 0x644b185f50bee 0x674357863b076a) (w 0x7e61d281a5034e 0x6ec0fc808712bd 0x934076840307fa 0x21e0f780990036)))) (q (q (q (w 0x2c340ddc1450389 0x28ea0e2c357110e 0xc7c19f83410a9a 0x13bc11b823f025e) (w 0x17dc31d861b12c6 0x7e60f885f50e82 0x1f444c287c1153d 0x5144b584970b4a)) (q (w 0x266c4cf892109de 0x37542cb421b89c2 0x1e8c3ee82a7049b 0x170c05787d514da) (w 0x219c48a424f89de 0x86c12784ef025e 0x17dc31d855912c6 0x21c0e285f503f2))) (q (q (w 0x7bc0d1840107fa 0x26400d81f1033a 0x1e640478464810f 0x2824390879c838b) (w 0x25604a81b083df 0x7420d8c6810b9d 0x3a5c19841d18682 0x1a043dc861e83f3)) (q (w 0x86c2948f128437 0x19ac10180f4849f 0xa9c2f9841b09d6 0x12bc03e83dd0e8e) (w 0x9560b4892a8407 0x9542dc848f1e6d 0x24dc22980c90152 0x9560768927095e))))) (q (q (q (q (w 0x9c33b831f1045 0x1f047bc85290d02 0x7f4450874d09c2 0x125c22980c90152) (w 0x3b4493825512c6 0x1fa43ac42579262 0x1d2c597848104da 0x4f4535425d83fa)) (q (w 0x231c3aa80091e02 0x97404f80a512c6 0x9544b1849704ae 0x3b449b8931124e) (w 0x12bc282821a813f 0x344c11f85f284ab 0x15e465b802702ea 0xfec23240278d02))) (q (q (w 0xc7c01340cb8196 0x7f43a487990196 0x26422980c901da 0xd1c1bb847e8197) (w 0x356c34080270af2 0x114c06480cb0152 0x21c04f81f101da 0x3d2065c01b0132)) (q (w 0x20fc0b4856715a2 0x5240c5883312d6 0x12bc0ad84530192 0x3daa0adc0ed03e2) (w 0x30c2f941698316 0x52445a8d6d09c2 0x258c07684530192 0x1f043a587cf02b6)))) (q (q (q (w 0x259a061c1fd0e9a 0x30e07680c302d2 0x1d343a48ab70389 0x38c451584048293) (w 0x9641b3841f0582 0x7ec09e802b0efa 0x23bc1e683d10292 0xcb4419806f076a)) (q (w 0x258446984530192 0x3dd44b5896712ca 0xe940ad89630186 0x32c04f81f101da) (w 0xae04c80870036 0x1abc1da83df10a9 0x30e257824e813f 0x264061861512c5))) (q (q (w 0xac490801b1336 0xb4408b80c88197 0x1a042bc80cb0152 0x2452065c5130132) (w 0x1544097891b01c2 0x258c3a587cf0a26 0x2643a4879903ca 0x38c10d41498036)) (q (w 0x258c0e880e3895e 0x26400d812f0232 0x7f405480c90a26 0x21c065814903f6) (w 0x6c45aa40cb8056 0x46600d81930c62 0x12bc10d80510a09 0x4bc31882ce8293))))))))) (q (q (q (q (q (q (q (q (w 0x24c0a4c14912c6 0x1e643a481fb03fa 0x26400d80cb0232 0x2612065c02b010e) (w 0xaa208cc99f0bda 0x21fa0adc0d70b76 0x4c409a8747039e 0x56c3f3875103f6)) (q (w 0x5a6257899f130a 0x7e4495815b1265 0x1e643ee82030262 0x12320c9c07d078a) (w 0x17cc275866b0af2 0x1d240fd813116b6 0x1f41ee81690326 0x14cc18a4169895e))) (q (q (w 0x15f44c281370922 0x248424b83351722 0x6c4c9899b133e 0x1f0428980cb0056) (w 0x7ec3a487dd0e9a 0x35c4cb4137810e 0x7e20c9c5c301c2 0x64c49589151376)) (q (w 0x1d243e787dd026e 0x258c09781fb0e96 0x21c00d851302d2 0x4de06580990056) (w 0x3240638e7319bd 0x1564277807b0316 0x24c739407b93ea 0x156403d85a5018f)))) (q (q (q (w 0x1d2c3e7807b93ea 0xfdc4b181450ade 0x24dc4cf892112d6 0x1d1c0e7887082d3) (w 0x249c0fc8131026a 0x12bc03e83f7078a 0x18b409781f88317 0x71604c8911124e)) (q (w 0xa9c233838b1931 0xe0c499876b1bf2 0x271449688c71216 0x7963a487990e96) (w 0x1d2c3e7807b1239 0xf140fc407b83f6 0x6c0fd81e500f6 0x14a42ea407b8132))) (q (q (w 0x72c30941e58b2e 0x24c04a82cf108e 0x1f9c3d1875103fa 0x245c461891503ca) (w 0x50c0a2813d1216 0x62c4b181c500f6 0xac043813702d2 0x20c2015c0cb0132)) (q (w 0x138404f407b8f46 0x1d343e787c10a36 0x1a400a40878e96 0x56721851b09ee) (w 0x1a627384a10919 0x60204acc0d03f5 0x8dc2fa823f0c36 0x6740d1888b01b2))))) (q (q (q (q (w 0x2a4c043409f9246 0x2a406181fd12c6 0x25144a584530192 0xac49d809f0036) (w 0x45c22c40878132 0x1f3c070896301c6 0x21c0a481fb0e96 0x7c43408579013e)) (q (w 0x1dc00d89451296 0xac49d893f0132 0x258c5498212810f 0x27e0ce863b1276) (w 0x16e4306848f0041 0x7ec229813107ba 0x35d43a887f30192 0x56c2f687e70fba))) (q (q (w 0x26404f81f1095e 0x252c00d893b128e 0x1fc5c640218056 0x844b1407f8b86) (w 0x251c0ef809f00fe 0x232c04c893b010e 0x24fc00d89451296 0xcd448640218056)) (q (w 0x27d44b180230ab2 0x67424786d91cba 0x1d42778dd115e6 0xac04c802100ee) (w 0x203c05e8f388043 0x8e28f8523091e 0x1a04164857906ed 0x1efc3e785d68057)))) (q (q (q (w 0x69429b80150f96 0x23fc24b81f303ea 0x55c6a64015801a 0x3240cc80a9136e) (w 0x199c18f833d0566 0x16942dd85590bea 0xa94023820d0b46 0x7c40268497142a)) (q (w 0x3da03fc00d11fe 0x195c04980c9044e 0x1fc3ea87510402 0x28541528047041a) (w 0x209c4ef407f83e2 0x1384385859d0d9a 0x15642fa85f303b6 0x492043c00d11fe))) (q (q (w 0x1b3455b87070cfa 0x21c42a882b0fa2 0x114c52680c90b76 0x4c40fb812f1486) (w 0xfcc50a82a5041a 0x7c41b885eb1b4a 0x21e00688ff092e 0x202c38386cd037d)) (q (w 0x1efc54a867d138a 0x6fa04cc51517d2 0x2adc40f869715f6 0x15642d287d114da) (w 0x14a404c84e10be6 0x125c00a808700fe 0x13400688ff12be 0x6449588db0f4a)))))) (q (q (q (q (q (w 0x26e42f58da507e6 0x22fc5bf802b1302 0x2b450a83710e82 0x6c010821f03e2) (w 0x17542848612802b 0x2b450a801513ea 0x35f200ac02103e2 0x1fe30d87410056)) (q (w 0x202c40680051a01 0x2f7c41540058b86 0x1c1c38686cd03ba 0x19f41d0800d11fe) (w 0x1426d8697063e 0x1fc4a381df0c86 0x17ac6d288cd008e 0x24ec54980ad00ee))) (q (q (w 0x6c4a283711196 0x170c0f88a15054a 0x23fc00a894b127e 0xb3a043c021001a) (w 0x1dc04cc1cb0c26 0x7c450a8087015a 0xdda00ac0150042 0x1a0451687070db6)) (q (w 0x29e404685868043 0x27e19b8466810f 0x27a05ec205124d 0x2940a0409f8782) (w 0x30e2c08870814b 0x1edc28c8493089d 0x1cb43a684e50f82 0xcc00a40cb83fe)))) (q (q (q (w 0x14042b18f06822f 0x193c0104125895e 0x4de32a848c8043 0x4f631383970be9) (w 0x16cc2db8565002d 0x88c0a0c4e7002f 0x4d44b1870110d6 0x3b720a4c131028a)) (q (w 0x5a605e85350412 0x138425f83a308f9 0x182428b85ff0bfa 0x1f043ee8b9502d2) (w 0x1fbc750874d0e92 0x12444484490192 0x524380892d126e 0x52612881f10d96))) (q (q (w 0xffc1d841698312 0x2c04d4181861e 0x9bc5748d7f091a 0x130c08a83dd0302) (w 0xf7204dc0c9088e 0x14ea0c0c4470986 0x14a405e857f1826 0x165c2d084fd1092)) (q (w 0x258c780818f02a6 0x24dc4958b950302 0x1f3c3b987dd0136 0x1d343a489c51496) (w 0x3243f780a90e96 0x26e0b481490892 0x23540a9c28b0c7d 0x22fc2f58da5086e))))) (q (q (q (q (w 0x1541d68c368303 0x15641dd83c9047a 0x2e345b28f2706fa 0x2ba413781811ac2) (w 0x258c067848d0b86 0x4540cb83dd1712 0x26c4b5895f0986 0x7c4223814902d2)) (q (w 0x111c39a809b8066 0x111c04d812b0293 0x3247c1891c8257 0x29fc0958449032e) (w 0x52403e8911122a 0x26e01984470136 0x293a095c2530365 0x374423e817d04c2))) (q (q (w 0x13bc5aa86a50cd2 0xe46a08d550422 0x162c03a8b850256 0x5144b180eb095a) (w 0xe604d81f10262 0x1b2c35280e50905 0x252095c09b01d6 0x25627781e513c2)) (q (w 0x4ac4b186cb1dfa 0x1cd4019809b0072 0x11240bb4039888e 0xe601c809b0257) (w 0x26e328865f040d 0x2942067ccb1019d 0x1243254149816e 0xe438081f11256)))) (q (q (q (w 0xadc1c680f682d3 0x18e46ee85f7008e 0x4aa0c4cd7f1a2e 0x100c56a412b82d2) (w 0x23fc0a281f50802 0xffc323418b801a 0x3a6a0c7c76f0402 0x63c05488330302)) (q (w 0x1234574826f0316 0x5140f881151712 0xe400688ff00ba 0x5a426180c90256) (w 0x26a095c449088e 0x3c134409b8986 0x10f421b88bf051a 0x179a0c0c4c30312))) (q (q (w 0x2bc41cb8c810be2 0x8340bb80330302 0x8744248447001a 0x7c4495864b0472) (w 0x4ac0b484c30072 0x11240b484c30dca 0xca419285568073 0x92c0b8412b9402)) (q (w 0x5c60ce81ba82d3 0x25943e787dd0325 0x289c3a587491336 0x190c3fb41819936) (w 0x38444b581690762 0x2a4051885112ca 0x258c03681f10302 0x10040ce80330c76))))))) (q (q (q (q (q (q (w 0x69c0d2840302e2 0x3744419406d8e02 0x5c4036897f144e 0x7c40ce84010806) (w 0x8ac36c406d8e02 0x369c1fb8d1882e3 0x6ec1ee84af02e2 0x4c401c81f1088e)) (q (w 0x5c6380814512c6 0x60679d815b1c21 0xffc4b289610255 0x2a4051809d10a2) (w 0x604095c18f0762 0x1d2c525870103e2 0x1d243ee874d0ee6 0x60638083f703f6))) (q (q (w 0x4ac70981931c21 0x1d2c3e78a4b03e2 0x1d243ee874d0ee6 0x31c0c7412b83f6) (w 0x18344cd8e130c5e 0x258c09581ab012a 0x2cbc01980c90302 0x5a2063c1fb0e96)) (q (w 0x18ac051809d06c2 0x35344dc818f0762 0x31c380897f1302 0x7ec3a58a4b165e) (w 0x324223806d02e2 0x1b601980390892 0x1fcc01181bd0c25 0x1d427781e50fba)))) (q (q (q (w 0x24440978f828047 0x29fc76988470046 0x248403e864312c6 0x1b448d8915123a) (w 0x112406487010066 0x2622036c039088e 0x361c6cf80c7851a 0x22041418ab1087a)) (q (w 0x1124064818b144e 0x83401c81f1043a 0x17400688ff028a 0x1b40fa819d088e) (w 0x322095c4030802 0x4ac4bf8449144e 0xe40fa84010806 0x17400688ff028a))) (q (q (w 0x1232095c44700da 0x1a1c0498d5b01d2 0x10f4616818f0646 0xe40f88ea51102) (w 0x17400688ff028a 0x1124064812b088e 0x4be036821d0e02 0x10f421b88bf018d)) (q (w 0xe40f88283112e 0xa3400788d4818f 0x17ac6d28437117e 0x5a6438888f087a) (w 0x3a607481cb0919 0x24c054809902d1 0x4bc0638279031e 0x23fc0a282150432))))) (q (q (q (q (w 0x4ac223805d001a 0x1b438084490192 0xb3c69380e8818f 0x63c0498833012e) (w 0x112406480c71a9a 0x1740a287010256 0x111c036800d11fe 0x37d2036c03903e2)) (q (w 0xd2c1a28e9f0eae 0x31e34086e5004e 0x14403684490e02 0xe041ac406d80da) (w 0x9e405183b1075e 0x154785406180c2 0x159469b848d047a 0x17b43bb84e70ae6))) (q (q (w 0x6ac49380bd0446 0x24ac2a380490062 0xcc49b89330c86 0x24c422480c904f2) (w 0x5144b181310072 0x111c485813510d6 0x3bc69b405580da 0x29e41878a010126)) (q (w 0xafc306862b0ff6 0x1a427488371716 0xcc49b89330c86 0x24c422480c904f2) (w 0x21ac02a85670072 0x242c0a28963026a 0x1a6098844700da 0x2f4750805b0fe9)))) (q (q (q (w 0x258c02a8069124e 0x24ac0f88131028a 0x9e44998033126e 0x111c48584490192) (w 0x15601c806d1262 0x180a02dc5470355 0x18ac10787fb033a 0x6ac04a860d12c6)) (q (w 0x7ec03081fe80d3 0x1a2030c7510f16 0xcc49b892b00b6 0x1a649880c904f2) (w 0x160c27c806b0195 0x278c7c186490e5a 0x1a449380bd1d42 0x24ac49681f100aa))) (q (q (w 0xcc49b89330c86 0x242c22480c904f2 0xe40368931088e 0x2c840a48af280ab) (w 0x16842d18559091e 0x183431587f90fa6 0x112406482790356 0xe449889330c86)) (q (w 0x5140198f01126e 0x111c485800d11fe 0x154325821d1092 0x1ae03681f11256) (w 0x1f443e08f791079 0x249c05e80e1092e 0x24dc01c893100d6 0x3447f81450066)))))) (q (q (q (q (q (w 0x24ac02a84471216 0xfdc4b1405580da 0x1b4223890b028a 0x1ae01c844900b6) (w 0x14a41d786e70c15 0xc7c3a586ab1496 0x212404b817303fe 0x18432087e70d7a)) (q (w 0x16c13c806b00d2 0xe449884490192 0x24dc49584471216 0x16e02a806d0066) (w 0x1862a384490dc9 0xc3c15f8e7b00e5 0x3a840fe874d0ee6 0x7ac22480c904f2))) (q (q (w 0x4d44b1886b00c2 0x24c40f88131028a 0x154223890b0072 0xda2034c06d00b6) (w 0x1de41d882c70006 0x1d2c38c8a4b0eca 0x192416d83bf078e 0x3a8471d8a650fde)) (q (w 0x18422480c904f2 0x7c402d892700d2 0xe449888c7125a 0xcc49b84471216) (w 0x1c6a001c05500da 0xebc16d81050702 0xc3432b82750762 0x29e43a8878b061e)))) (q (q (q (w 0x249c75080e10faa 0x1240648279094a 0x192c22481451092 0xc00688ff043a) (w 0x24c4463892d03e2 0x24ac223890b0072 0x1540368033126e 0x2ac290872e8007)) (q (w 0xd2421b8d7a8073 0x15621e8eb508ea 0x190c4208ed3147d 0x258c45c80230b86) (w 0x228c1fb88b700a2 0xcc00188bd0d9e 0x16e001844b1162 0x36a424b81910629))) (q (q (w 0x1862e085bd0a66 0x1a6001844b0d9d 0xf72035c5730599 0x212036c15b1482) (w 0x1b44b18e090b86 0x111c456889f0c86 0x3cac45c88a3116e 0xcc45e40738006)) (q (w 0x228c45b827900e6 0x1ce00188b10006 0x28fc0398449018d 0x16c03480030896) (w 0x1a60018cf480b7 0x1a202dc44700b6 0xc3674069888e 0x25e24b808480e7))))) (q (q (q (q (w 0x11f2055c3750971 0x21ea05ec4ef00ea 0x27e2058c0b10c86 0xc0c14a40c784a6) (w 0x3a618184588197 0x3192082c3031591 0xc0c640412b8606 0x5261818d20825f)) (q (w 0x37820b4c3031c31 0xc0c37241718606 0x60618181aa82e7 0x2d20bfc30302fd) (w 0xc0c1b740b58606 0x63e181838e8317 0x3220c8c3030da9 0xc0c0c141398272))) (q (q (w 0x9e18180268307 0x3020bbc30302ed 0x74406440c18606 0x26e181809a8193) (w 0x2f20c9c00d11fd 0xf6c37783bb00aa 0x18ac3f9880b103e 0x20f413c81810c1a)) (q (w 0x190c0c985c3041a 0x1cc45b88bd1172 0x15602d80031162 0x18d44f484fb08f5) (w 0x1a74172883d04f2 0x38247958005171e 0x22cc44f8055115a 0x22e432181930b86)))) (q (q (q (w 0x22c403988b7117a 0xaa02ac05b0006 0x3434086883d0306 0x2e43408c2d162a) (w 0x15400188b100b6 0x37ba02ac44b0066 0xc4c37d405b817e 0x1b3c45140738caa)) (q (w 0x112c0018055017b 0xa8404c400380d2 0x79414b8a150bd6 0x747338827148a) (w 0x22a445883a507ee 0x1b3c45b86430006 0xc00a88bd1172 0x64c1f7810280ab))) (q (q (w 0x29b452280d70c0a 0x1bbc40f8827152a 0xaa445740698c86 0x3cac03485bb0b86) (w 0x22e43678055115a 0x22dc45e88b1113e 0xe9400180150f92 0xc00a86ce80ab)) (q (w 0x36455681748133 0x22a44588297142a 0x4e400e40bf8d02 0x291445880c901c6) (w 0x15e405f85510f42 0x15404c80510d02 0x5445e88a9074a 0xc1d280e90006)))))))) (q (q (q (q (q (w 0x1542a3836280ab 0x2fe0018e888133 0x22240ca81070709 0x24ac49989270092) (w 0x2fc1e28003125a 0x3bf404c80550e02 0x26602a85470d7e 0x8e1fb80230039)) (q (w 0x248a064cbc700a9 0xc1d2838303de 0x40e13c89370c86 0x2adc29285290d39) (w 0x2b744f48825091e 0x64c11889291cce 0x9e41968103001a 0x248c1c186430192))) (q (q (w 0x24ac4988933126e 0x2640018015074a 0x170c769410d8a26 0xfdc011893d1096) (w 0x3ba09cc6430006 0x8942f9803f0482 0x351c2938715019a 0x382c43684ef00ee)) (q (w 0x4e4106800d0326 0x251c3218bc704f2 0xc4a2894b127e 0xfe02a8099074a) (w 0x17cc2478a6d08e1 0x13bc0f28af30fba 0x79400e40ef8b86 0x28243d08a4507ee)))) (q (q (q (w 0x3ba09cc3c5074a 0x1d400e8809018a 0xe9409c80f307ee 0x32401f80550132) (w 0x295c00f8c16818b 0x26046a689b9065a 0xfc1e283a5018a 0x39cc4f4401f8192)) (q (w 0x33432182790176 0xc2778d470452 0x7b47a240c5878a 0x3160c985c3018a) (w 0x18ac21083050ff5 0x6046a3860d1126 0x35344dc832d09de 0x7c062897f1302))) (q (q (w 0x1541d283c50192 0x2a4200fc03f021a 0x18bc210848f1dea 0x1fec6a3860d113a) (w 0xcb435084ef0302 0x308c40e40c5933e 0x16c05d812d0466 0x3406f80dd045e)) (q (w 0x32470980c5041a 0xfc00f89851336 0x1541d28003021a 0x56c030801c803f) (w 0x24f42e18096807f 0x24ec321827900da 0x251449f894703be 0x16e1d280031196))))) (q (q (q (w 0x40c50083ff0a59 0x1e644ea832d04f2 0x56c1ca406d9412 0x291403689650a66) (w 0x7c04c8a090f42 0x1ec3fd40bb8192 0x123c0d78aed1132 0x5942dc860d0bea)) (q (w 0x24cc1d28b6107ba 0x35203dc0f31012 0x2c64cb80b114c6 0x6bc0bf808b05ed) (w 0x8d410580f101ee 0x2cc0588151008e 0x25c4f4852906fa 0xed403d801d092e))) (q (q (w 0x23941e280031012 0xe9479d899701e6 0x15405d8c7712ce 0x7c04c805b078a) (w 0x1b44c0407b8192 0x16c1e2807b12fe 0x16e064801f0132 0x317c47380090f6d)) (q (w 0x1fe427d878b0f86 0x2a9403280a70ff6 0x190c13c8d730e46 0x251c0ef893b1526) (w 0x248c4658945127e 0x98006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1581242),(2,7484508759695528735564744922619938),(3,1040440376916238450),(4,39881505357656919427898409543444914223),(6,1761313),(7,98967590600839),(8,70427492918818678030581896),(9,16711786610),(10,136352328269855),(11,1040450275608461462),(13,1117019714067316767),(14,14362787926),(15,9150666050928236773431),(16,136905372786833),(17,34397547369774979747549850568909135904),(18,74960485185573317101117504),(19,8892258487317635678255),(20,1022662088029581465168818470943),(21,132502493732978),(22,1121515066619011186),(24,14429347855),(25,2039994),(26,4316988524343499227164),(28,193128923104871765245213884422),(29,1035933477075992609),(31,500954136914211406769008276770344097407008),(32,4132543599405718667321),(34,950359589014364275),(36,12483534963),(38,1035933478015516705),(40,1974479),(41,596758430023418982762189094944),(42,1117019163908620343),(43,2398324453952106733582),(44,9187428918740993122419),(45,74962256289192566413778976),(46,12214255649),(48,61151628041264717739068668394278084640),(52,20106885910747251165514141654466363426),(53,118761685459091),(55,9150666050926625734753),(56,15503908978),(57,9187528014428624224440),(58,1695883),(59,105562713768000),(60,16711876722),(62,118209714733110),(63,8892195420977853513792),(64,64473683330876377718920003313610309666),(65,560805281397808215825753889620395223695392),(66,18943588268311194510422012579209822240),(67,1072086299564922611997035716622),(68,1042382087327481035551121268758),(70,166029410197518),(71,7464226349789276661827273373458466),(74,62566375714019892261019670),(75,2312449739784081361135499582128160),(76,1117019163908268087),(77,8892371085555059802159),(79,11806425149669825126432),(82,10551893424771143294983),(85,73752813762583294704238706),(86,864793393640661025),(87,846820507706706249576388157522),(90,75264524664630714949877807),(92,16174653495),(94,127006076551198),(95,12483190848),(96,74962293074597622854869039),(97,9187455943089884610584),(99,9150666051473898553478),(100,1117019163907776558),(101,1035927981128998959),(103,1117019715745267826),(105,12550144064),(107,12987016787981637378080),(108,132503299137650),(109,118210990121095),(110,1116998271174115361),(111,1116998270368808993),(112,103367622153040725921095702),(113,74962293182696662456467570),(114,69823399115025771961516063),(115,2398324455051618361358),(116,864793395251626031),(117,127008090284239),(118,1695927),(119,7637591624189804732448),(121,16107331696),(122,968390482211733654),(124,136903627546777),(126,7932964726946336424000),(127,849263441162063704976221536281),(130,7084382987553854324783),(131,794794079396672052970484138013),(132,1103512216337170546),(133,7896026205551422775430),(135,963870386419859479),(136,12175360039941720072202),(137,1040449722094084210),(138,1040448624394682482),(139,12886425631),(140,614090802782898480446601158670),(141,131952066560054),(143,131953677172766),(144,710640149700285549333606301718),(146,1121522765482541170),(147,465521978768795551508016021619),(148,8486470661086244921458),(149,8560329705972183662639),(150,83567246057496),(151,1017924578943516719),(153,10671595659),(155,1121524415823773900),(158,8523413691030803234930),(160,1040449725114032278),(164,8523413684433464639535),(166,5903674260600472608903),(167,136903761535090),(169,1040430481513177223),(174,15168299147),(175,299607786041985620508739362830),(176,127008022519922),(177,98967590625448),(179,23878683261842329021177881),(180,75264524642109965081051183),(182,64684246680384153739993227),(183,26296202859673312393682958),(184,1062973769357033519),(185,132506319274031),(186,1085497266796888209),(187,1040445325859242031),(188,1080982120619196528),(189,105563787100214),(190,14027432106),(194,97024819964834275916177430),(195,72544072514005939560505479),(196,337599989511240735258279740226730519109777),(197,38386042735230309766233806054984925231),(198,279807093454649707523289243680),(199,8560329705972183736367),(200,91280983579209279060885518),(201,704545),(202,864793393505976353),(203,16175128690),(212,1040455772965273766),(214,16711647346),(216,1117025214175772871),(218,9150625505885796638778),(219,4594454426482128090202614164124268826668056608),(227,119309226369078),(228,14295646322),(230,560805281397808215825753889614347641307168),(231,119311441739929),(233,14508844018487257410486286),(234,127006881923186),(235,136904365752434),(236,11142914320168420458531),(239,8855365002463449587776),(240,5030631862445306798845111413702688),(241,5030631862747464349683287845970034),(242,12987440139541353783328),(243,1117025210551451763),(260,8892371077306239107127),(265,2454451365810391832186183173267483),(267,19442231328228242143259605249863049250),(272,105563586494497),(276,1035933477881298977),(278,105563317993505),(281,5866771764703640297614),(285,130568453148416927244681254),(289,26297162157928485549760526),(292,247723820377620494),(294,7140002453970639841746503871152160),(297,124804368777350),(298,9150670554528401178738),(300,14905419600110310195234),(301,92918531571846),(306,9150666051479267647654),(309,31133418915283602346598425),(310,23757471843),(312,19647110820264355939172366),(313,255045873156951779398740230154),(319,10847144912192706764806),(320,71946777681972486200700469567958466566),(322,127247965455200005283831830),(323,1932160251974828183),(329,1974333),(337,86743637538542289527496718),(338,105563720712225),(339,11806461178467179749408),(340,14497276018),(349,136355549880457),(355,1342104577746755594),(356,16174940329),(359,13960339598),(363,279803768576604373966018437152),(367,1080981568514555993),(369,127008022642802),(372,1080967826968477808),(373,8523359645634908962930),(374,15237370936289686577183),(375,127243907144476693860114454),(376,29319661219454987001913369),(377,111062755410088),(380,614090803521047506708350033967),(382,1121515068297052238),(388,1441281627493105696),(392,1080969474289303585),(395,1823976541990764550),(396,8855365002462174257199),(398,14351922699557398528015),(412,65289927304984464110731294),(424,972895730703474823),(425,279798327561762288056119066655),(426,569514684466311547505743290383),(428,34456525915544701768908806),(434,11437499269896189689875),(440,105563720744993),(441,134152969150578),(443,132505379938449),(444,819754100241612915),(445,1342132616232787978),(449,9150449853955188408377),(452,1695827),(456,1482931),(457,124259243548786),(460,7969808679346279465096),(461,20106906193156853304402915175497547814),(467,127558852329543),(474,6862796847897752903769),(475,13097638680886774136866),(485,136903291977842),(487,75264487744112172197150889),(490,927847086958428193),(491,61146921975065661993044060364001869858),(492,55315034689386229911437448),(496,247613398103517339262421909510),(498,75264524642103368145567896),(499,1121498023584948377),(507,14430101618),(518,124259109658738),(544,1085494518219399283),(559,58035154640940006470066199),(566,105563317084184),(567,12618009843414642122777),(569,299615645461887276137289482254),(578,257522661221303457866307723295),(579,129757875617906),(580,14362976371),(581,34155991687204313848209440),(582,14228750536),(584,3579060206902842753046),(588,8523413684433464844422),(590,17530678889124769464139782),(591,136903627317395),(599,14430134386),(603,16711041113),(604,134155586650226),(605,58034269170230913495998497),(607,1747451636638908488),(609,15504007282),(610,279805884528870633537433624608),(612,1117027411990839411),(613,842271545871089778),(616,1837523629186318408),(620,124808731189362),(623,34154552728566677006180377),(627,119311441690777),(630,13758849163),(632,74051170959814380025741344),(637,13245271208861257801798),(640,16712114290),(641,4219216619733198971022679922016392),(647,1080969473349263407),(648,16174194749),(654,968386083359498375),(662,279794095989347741577211330592),(664,963886882650996851),(670,411077715827796721407849408258558233034758),(671,247617025176164644919093821456),(672,10552469903117176274975),(673,12987052816778924843040),(674,136903762043084),(675,15436898419),(677,11142342363015744405542),(680,11807001641209125330976),(681,16712040562),(685,16175014092),(686,136905372565582),(688,9187559539073642471538),(695,10551929453568162258970),(698,127558852591730),(699,124259109585010),(700,15839436914),(701,136353804386393),(704,136903761952921),(707,8782530966035846037480816169443342),(710,98968060395688),(712,8782530970267713599941270992846879),(714,112163609067634),(715,12987052816778589241376),(723,247603725516224686323537100806),(724,1695878),(740,111063224967282),(745,136355616759923),(748,9150422813660022513722),(750,14430150810),(755,8523341620242357043314),(756,136903694557298),(757,10537295986),(758,63472774930821286742712334),(764,1117019715610992792),(771,1085467577298518070),(776,118761685311602),(777,116562259992721),(782,136905036890226),(783,9150670557827942711496),(785,124256962101362),(790,9150512907648506642489),(793,124259042713800),(794,108202698242195238399959087),(797,14429667442),(799,98967590600871),(804,14206428078128464511811598),(806,124257364779122),(812,1040442028130115750),(818,827014072463315075702471385119),(828,1679547),(833,1121528812729393357),(837,136904701296754),(839,1121515066552057970),(848,1072087206259336866963938205728),(849,1121528809910419486),(850,14564319436),(854,136355616858227),(855,1035928528602734689),(856,118211593429015),(864,12550561906),(866,134155922456690),(868,819754099772031030),(871,102265185525790),(872,124807254859944),(875,12987485171139580911648),(880,136900808777842),(888,7600878300365559554063),(889,963870386016215063),(908,14315123789751604543522),(914,106391301806169801298804766),(915,3514655),(916,10552379826725038841878),(918,279803768244540444497489870862),(920,127558852329586),(922,102266796138550),(924,1417387),(925,7084369466306188484638),(926,108202661326189092844003375),(929,2271889873847502041422045460684834),(930,15237406969485557424159),(932,3383583),(935,103366957998188231465033759),(936,3547423),(937,14794739135668052885538),(938,26576044090),(940,26844479546),(943,3186983),(946,3186987),(948,4381475898980263973644066373107848),(949,27381350458),(950,19647258394225192691089440),(951,16624574865262352122691598),(953,3481903),(961,1121523315238363340),(965,3547447),(968,13577312604387119996975),(970,1116992773347090489),(977,3547457),(978,1116998271308333089),(984,3252579),(985,1116998270905163831),(992,3481935),(993,3514703),(996,9150449851754554531870),(999,3449175),(1001,3514711),(1003,9150666030035837517881),(1005,711649014735487006),(1013,1035908187906162790),(1014,1679530),(1015,10551893420373096783894),(1017,3383655),(1018,299615645461855750389538013198),(1025,864753256298569792),(1028,1080944184179867760),(1035,136903694655641),(1038,1116972981198831736),(1040,1896081971361808440),(1048,11806208973589243494429),(1049,927828391099752463),(1050,1445717610041311280),(1055,41210936217151951820151936521968410656),(1064,8855364983772758269967),(1066,12618036865563303231567),(1073,132500950171782),(1083,864778550032515136),(1105,127004197142558),(1114,8855473096552094556231),(1122,819735405792378934),(1126,864771402066083904),(1134,80273610948704),(1139,11437373171306787553299),(1143,299615645461891771489036132384),(1154,136905372663977),(1201,14362820694),(1222,1080962878159519856),(1226,1116991675178483832),(1243,31435871654537908059422734),(1244,1117019159009239136),(1245,1116998272918749241),(1248,2941215),(1250,3449209),(1258,3383599),(1261,36574286124865180886564896),(1265,279803768724178316658479456278),(1268,36573843430029008950460454),(1273,36573843362457421347078166),(1280,11142297321521979711530),(1283,3023151),(1284,11806425149669892284448),(1290,105563720646689),(1291,1020099166546597742856454406176),(1293,11437526296992653131814),(1296,14508844018487257410519054),(1302,16175136976),(1305,29319698112917294823981070),(1309,19647258394216945615552526),(1314,3514721),(1315,2892097),(1316,255041945181199821217651351566),(1317,3449143),(1323,34154552733070276633559054),(1324,3383607),(1325,36574286156372784414244886),(1327,11843201539279130247199),(1329,2810167),(1330,195611453197918226425913270294),(1332,2810143),(1334,3383639),(1335,3088727),(1340,3547439),(1343,1117010367546597430),(1352,19647258394225192422604814),(1353,8486466157489234174016),(1354,3383631),(1359,100949475365906288218857546),(1362,13208413754460270542886),(1363,19647110820264355939139598),(1364,14508844000472858901004302),(1366,8892141388778314014750),(1371,3481969),(1372,596758433233301074223644999712),(1377,11806208971939372072977),(1379,1116998273120780461),(1392,19647258394225192691040270),(1395,1116976274834137143),(1396,127008761258150),(1398,13208332681418425950255),(1401,13893157006),(1404,16175087786),(1407,1998909),(1413,279794095952431733781381193750),(1418,1933493),(1424,14094557338),(1425,16711852220),(1431,3449191),(1436,111225344855148633803726895),(1438,31435871654542306642878486),(1448,1679514),(1450,13960339654),(1452,136905573990569),(1454,6715263390866586460175),(1458,26599578134303431016529942),(1464,16926990841650492131688462),(1469,29319698144468883111936022),(1471,98967590600800),(1476,1851597),(1482,12987052816778052313120),(1488,7600923328665922953231),(1490,116009685147786),(1492,114363102478471),(1497,132506654679185),(1498,747778050492341194612722188326),(1507,1302574),(1512,1121528814205984976),(1516,1504311682318065678),(1517,96718234826095207838384153),(1541,13624639659),(1548,1974453),(1551,14094393501),(1581,16175087821),(1585,118761685434439),(1595,1302667),(1596,1532043),(1605,1532077),(1606,16711639221),(1613,10551929453568162258958),(1614,819717260024864822),(1620,114363102126219),(1626,240186664156269352916145717279),(1628,34155991763778153507848224),(1639,1121523315305160857),(1663,2398328957001978265617),(1668,7084369463005371957271),(1671,972895730300936330),(1672,571996609764109550677863374870),(1675,8523413693231168536719),(1676,8486470663288824971398),(1684,7711671320714378879023),(1685,1040445877024710791),(1690,15168299178),(1694,11031603344631304355874),(1700,13556883499),(1701,10671095862),(1702,1035927976296177703),(1704,14295728282),(1708,711647911263723535),(1709,927828394320977935),(1710,12617969311018801094687),(1711,100949106403997718168330257),(1716,26296202859679909463449614),(1722,7600923336362504347663),(1725,810742502202261534),(1726,864790096045736000),(1742,65289927304997658451706002),(1746,1286283),(1750,111225640025577860217970735),(1752,26599578134329822517215302),(1755,1121528814205984944),(1757,136905036882101),(1768,1695898),(1770,8855364996965891448886),(1773,119311374590104),(1774,9150666051479267508390),(1777,1085462078800461854),(1785,6715326496793754263686),(1786,124806650757288),(1791,13557522589),(1792,136903225057464),(1796,8486430102296889712670),(1799,927840490828922958),(1800,8486430115490425069607),(1801,9150620988537844391975),(1809,12322780866295170981919),(1810,100949106358957323512569887),(1811,11437373169657520111647),(1814,15168135341),(1816,11806425149670160719904),(1821,23878056036510077672480790),(1832,1396207697464320050),(1833,91284893901607603404111910),(1834,15167996043),(1837,123617129618052973334986786),(1843,113643491624268673533354039),(1845,9150512902143969075257),(1847,13960339591),(1848,1116998272919207993),(1853,16174915754),(1855,927847086824210465),(1859,132506654736553),(1865,1974460),(1875,111611772813446),(1889,1040449725315760209),(1897,34155991763778151293124625),(1906,1531950),(1917,1117024663345430617),(1920,1117010367815032890),(1921,127007485706375),(1924,1720459),(1927,100949475365906288218857486),(1929,7747992842361058353166),(1933,927847086018904097),(1934,1040450275608043655),(1939,16926990787607296603275286),(1941,8855364983771751915550),(1943,11806425149670160793647),(1949,8855473083357954695207),(1952,195611453197918226425913270297),(1954,1080949679992610849),(1957,4178651795082777512440015679045646),(1973,1499182),(1980,12322785372643577421855),(1985,279803768576604364068803043350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cbc032c3f91435 0x125c3d1878b124e 0x9e473389e91052 0x1b62e183c50c86) (w 0x31dc2f5814d0fd5 0xc01d8229035e 0x534404403b841a 0x3d1442c81af18ee)) (q (w 0x4b401d806d01e6 0x83402a8231045e 0x16c00681930012 0x1b604c801f0192) (w 0x13ec2df85c707c1 0x27a409f81470142 0x125c59e89b70c6a 0x35344af89b9065a))) (q (q (w 0x236c4bd897f1302 0x64c00483c500da 0x7c1d2805b001a 0xfc06b40098192) (w 0x1a843e287e7102a 0x266c4b58937074a 0xc4a5899f065a 0x31dc0a6881c807f)) (q (w 0x4b40498233035e 0x37c06e822f1492 0xcb401f820d0326 0x25ac4cf899b0a66) (w 0x324004894b130a 0x26402a8003003e 0x170c02985968013 0xc742bf84be803f)))) (q (q (q (w 0xc3447388550a86 0x1f4c522852b0a5e 0x1fe404b8a790f16 0x7439e85c30ff6) (w 0x24ec013831f04aa 0x252c49f827900a2 0x248c4658941128a 0x183404c83a50006)) (q (w 0xfe00480c902e6 0x952029c0510011 0x257a02dc0090132 0x7400f897f0e7a) (w 0x1fcc522805300b6 0x15441e287990f42 0x5cc3068681074a 0x16e01f80090192))) (q (q (w 0x7435087fb0e79 0x25ac0138255063e 0x16c49b899b00a2 0x183404c83a5007e) (w 0xfe00480c902e6 0x32c43b84dd0085 0x82c51681b10c3e 0x15e40138377069a)) (q (w 0x384425813100ee 0x1fe43e187d31abe 0x24fc028893b0e7a 0xe9400189451296) (w 0x1834340809900aa 0x83400480c902e6 0x383a021c03f0326 0x39fc78d80d9069a))))) (q (q (q (q (w 0x118428886ec80b7 0x1fec3f987a3103e 0x2e418f805b0e7a 0xec01383c50326) (w 0xc11785c3025a 0xee0b9860d0326 0x1e8c3c5806508c1 0x1cf401387fb063e)) (q (w 0x24ac4bf8d4d12be 0xe941e280530076 0x5cc306809900aa 0xfc0c980090192) (w 0xac4ca403b8086 0xec06f80dd01b2 0x26400480b9007e 0x1ac457640098006))) (q (q (w 0x9e452c87f3075e 0x28243d1823a8077 0xf3c6be403f8c86 0x1b84016868e8087) (w 0x15608b88a680a7 0x3a2029c14f00a5 0xcc004405b8006 0x1062de80408013)) (q (w 0xc004801b0d9d 0x291c00f4065978e 0x154203dc01d00db 0x3b0c00e406d80da) (w 0x6d40f284ef0c16 0x24b44958107124e 0x22243d08a45126e 0xe0c4998a090092)))) (q (q (q (w 0x2403283a51246 0x652045c7010006 0x22c024c0030092 0x30646be408b8e02) (w 0x2c605c82c90133 0x2422082090181 0x154403d80650006 0x24dc1c1892b0d02)) (q (w 0x22c3808003074a 0x1c040244065817e 0x16b4688404980ca 0x5542f385d910d6) (w 0xe9417181130262 0x130c001801b1146 0x19649b80090092 0xc00d8bc71145))) (q (q (w 0x96a03dc0490012 0x12e46958ca9023a 0x1b34294812b0d8a 0x1bb430589270c82) (w 0x271452282d71cce 0x1e743d0801d1e02 0x24cc4958a0900ca 0x6c45189230706)) (q (w 0x1ec0b983a50006 0x19600480490986 0x58417181130315 0xd6c728408b8986) (w 0x1e2c24684b915d2 0x1f9c08a8b890d9a 0x24ec0ef80d713b6 0x130c0b9894702ee)))))) (q (q (q (q (q (w 0x22c00e893f0b86 0xc00d88a300f6 0x2ce1d280090092 0x24024817700f5) (w 0x13c26984988177 0x123c0a4404f8332 0x2fe09881510b46 0x13c11a8ba10321)) (q (w 0x1234574826f017e 0x4545c48a7914da 0x24ec06b87e70fba 0x2cc1dd8e710176) (w 0x5cc4a3893f0b86 0x22c067801d0986 0xc00d88a300f6 0x13e02483a50012))) (q (q (w 0x14b41fc83ff0ed9 0xd437640b3865a 0x207c30585431062 0x1e2452c8a450f32) (w 0xfe427884b8806b 0x3bec01a8a1b06b6 0x9bc059898b1302 0x2e2424684bd15d2)) (q (w 0x742618173022a 0x6c451807b0116 0xe9400480490006 0xd602783c500ca) (w 0x4545c4826f0351 0x267c49b83a50166 0x2402484c302e6 0x13e001894b00f6)))) (q (q (q (w 0x204473831d0619 0x2ba44ea8a5904de 0x2e24316848d0106 0xcb40278177022a) (w 0x23b44c9899f130a 0x189401a89371296 0x6c451808b003a 0x1ec26181730006)) (q (w 0xd61d280090092 0x4bc5d285f10415 0x2ba4261813d18ee 0x4545c48077091a) (w 0x1ec106801b1146 0x1241d280090986 0x4aa027c0350006 0x130c15d8731055e))) (q (q (w 0x2b1c156863e80cb 0xeba040c1990732 0x20409880bf14c6 0x2fa041c3a504de) (w 0x19040cc8e6714de 0x11b4041873104ca 0x834261822f0b86 0xf141d280650326)) (q (w 0x52414387888107 0x52c0a883af0bce 0x228c13780810262 0xd410680030036) (w 0x1ec261817300ca 0x22e1d280090092 0x5c40a581090155 0x99413182610332))))) (q (q (q (q (w 0x6c451808b1bba 0x19401a820d0006 0x12403d84c302e6 0x2372045c3a50012) (w 0x45424685eb0956 0x5b4688812f09d6 0x117c11682210af6 0xf14041808b08da)) (q (w 0x64c001801b1146 0x33c03d84c302e6 0xe940048035001a 0x31a041c04f0092) (w 0x6640a581510266 0x8bc236808b0776 0x13c041898501ba 0xc00d88a3019e))) (q (q (w 0x19401a800d041a 0x12403d84c302e6 0x205a004c3a50012 0x1cc37e401b8b02) (w 0xcc00440358b02 0x12600180548013 0xe9a027c67d07ad 0x48c298405584de)) (q (w 0x1ce2fa81e90b1e 0x1ee0c6867d0aa5 0x1ee03d841b0359 0x22b2041c5e101d5) (w 0x22a445888b900f6 0xd42a283e48117 0x63c3468905055a 0x193c31c80b502d2)))) (q (q (q (w 0x247b588a48157 0x2f1c059c003002a 0x3dac02e40b58066 0x1a0c2ae40bb8012) (w 0x3060048734817f 0x8c53f8ed3108d 0x190c02e80b5122a 0x304004807d1242)) (q (w 0x3b4004891d1236 0x2407688a48047 0x8a062c003002a 0x3040bb402380a2) (w 0x31422a8023016a 0x16e02d80b48047 0x2fa011c0330045 0xc0bd40bf8a26))) (q (q (w 0x45c45240c58012 0x32600480031ed6 0x32e1da809712c5 0x1462024c7010091) (w 0x22a202ac30d00aa 0x32e2066c003022e 0x22f40378643076a 0x22e401188ad0a66)) (q (w 0x228c196808b116e 0x33408b88b91162 0xc064804900b6 0x16e5e380498046) (w 0x124037c4550181 0x1154004807c8183 0x29fa064c0c10092 0x375448d809700f6))))))) (q (q (q (q (q (q (w 0xc48688c31222 0x16c06080230012 0x12422a80c912c6 0x2403d8910812f) (w 0x314024407b8046 0x33622a8048818b 0x38c413783fb0a95 0x19044ea87a30e62)) (q (w 0x35c2628a170fce 0x24446ea8a7f1242 0x8c06080091216 0x31419680c9012e) (w 0x1ea04bc0cd00b6 0x25c02d80c50182 0x2408d804908aa 0x240248d4b0092))) (q (q (w 0x1a7405680048093 0x22c479580bb065a 0x22a444f80490326 0x22dc3218023115a) (w 0x160018015117a 0x12400180ad1145 0x11540028003002a 0x47c004804900ba)) (q (w 0x12402e8003002a 0x2a7c45840058012 0xcc00240499c4a 0x1b3c07180ca800b) (w 0x1445885350d5e 0x227c00488a5117a 0x8c42088b7115a 0x2ab202dc003002a)))) (q (q (q (w 0x1b3c013805b1832 0xc00a80050046 0x5405e405b8166 0x16e02d807b8006) (w 0xf6455680ad004d 0x22c43578157008e 0x22f40028371142a 0x8340118009114a)) (q (w 0xc00a80b300b6 0x1ec001805b054a 0x5603780038066 0x174001c4550005) (w 0xd1c58a8df4808f 0x9c34081730056 0x125c0428535108e 0x1403e896314fe))) (q (q (w 0x2d401189111186 0x246c00a8009122a 0x12001c0030012 0x11c0018015032e) (w 0xfd4001c0330012 0x262228002800b 0xa00ac42d0005 0x132c001402385aa)) (q (w 0xae0e18002804f 0xa019c1c10005 0x106400140478372 0x1be219800280b7) (w 0xa03dc005058d 0x3b940014085889a 0x2b62288002812f 0xa059c4130005))))) (q (q (q (q (w 0x101c00140b5882a 0x2f620480028177 0xa060c40b0005 0x103c00140c58862) (w 0x32e63c80028193 0x1d62066c0050ea9 0x143b540d5800a 0x37633c800281b3)) (q (w 0xa06fc5c90005 0x323400140e39916 0x3b6206800281d3 0xa078cdbb0005) (w 0x1472940f7983e 0x42632680028207 0x1272086c6c10005 0x141ac4113800a))) (q (q (w 0x45e2768002822b 0xa08dc6d10005 0x1407f411d9c5a 0x47e1b9800281ff) (w 0xa091c00506f5 0x37fc00140d381a6 0x1600282808257 0xa096c2e90005)) (q (w 0x1ca4001412f82f2 0xe09380028267 0x49e0378c0b0255 0x3cac3e485c300d1) (w 0x227c45688b7117a 0x1d3c4b540699172 0x29fc2e188bd1336 0xdc2057c01d015e)))) (q (q (q (w 0x18406b413980de 0x14052862c80c3 0x160a2878b1c4e 0x267a052c0a50b4d) (w 0x35e48e8947054e 0x5ba09eca5f08c5 0x11c1b8414b878a 0x22a4121890c829b)) (q (w 0x54600e8d751526 0x2f46a884c90e15 0xc2c500835482ab 0x2a920abc32d0a96) (w 0x7459784e718c6 0x4d40a2877110da 0x9e43248bb50262 0x25144a5890d1aea))) (q (q (w 0x4620adc0971152 0xf1402d80a9008a 0x38c4504841b0c5a 0x34d40ab89d50f32) (w 0x205404741198a8e 0x1bc42c8835315c2 0x245c48d89211222 0x151c69a81191186)) (q (w 0x9e41cd4119865a 0x22dc45288bd0e76 0x1fb40ad832d0232 0x55404b80091a6a) (w 0x1e6406b41198a8e 0xc3c00189d50836 0x46479d80f310a2 0x55404b80091a6a)))))) (q (q (q (q (q (w 0x14cc3fa40d78a8e 0x139c2db893f091e 0x2994436801d0262 0x243413c8f41090a) (w 0x35f208cc643012e 0x139c035867b1d4e 0x123c0a880c50a3a 0x156402287f500b6)) (q (w 0x39c449f85ed0a66 0x35d449d82790232 0x22a44a2894b121a 0x25c0048d350fda) (w 0x25fa0adc54702aa 0x19c0898987020e 0x384413c82770276 0x282452b8aa704e2))) (q (q (w 0x25c1968247078a 0x16c02285f4820f 0x384c089ca910836 0xcb42a38d35020e) (w 0x32d44af4165812e 0xc1c054801d0c5a 0x2469a81650062 0xcb406b854702aa)) (q (w 0x24520b2c09702b6 0x20540b4c69d1baa 0x248437885870c86 0x34d40b289171236) (w 0x35c123854702aa 0x35e04b815b065a 0x22f439d8279007d 0x56c06b88b7114a)))) (q (q (q (w 0x3a9a01fc0970012 0x7433d84e706a2 0xc0a5887b025a 0x251c4b3885102ce) (w 0x247479d80f3133e 0x1fb469a803f1172 0x55400480970a8e 0x11409c805a807f)) (q (w 0x554004803f0bea 0xc07d853c807f 0xb7469e8102808b 0x741f383ce81af) (w 0x4d40a2886d01f7 0x35f46e88d750c92 0x2d4401f82bf0e72 0x24344a282791152))) (q (q (w 0x35f2081c0970012 0xc24680c500b2 0x160424f85dd0b66 0x4d40a2886d003a) (w 0xe4868b510262 0x16c0a880c50085 0x292c1d8835b0d72 0x1fbc532874b0776)) (q (w 0x40c69a893b0006 0x22a44a2890d04f2 0xfc0048547012e 0x1794438400396a2) (w 0x326c0548dd105fa 0x12341dd83cf003a 0x1c9c3cc8d511412 0x1db43ba89d50836))))) (q (q (q (q (w 0x2d4413c8a0109be 0x292021c097065a 0xef4212819f0342 0x225c3938ae11442) (w 0x49c3ba80a906a6 0x261c6e8815712ca 0x58c14e804311c2 0xfc00482bf0e72)) (q (w 0x10e04b8003065a 0xbf2052c113012d 0x137c05280a90186 0x29604b832d16a2) (w 0xcb41a983a903a5 0x39543f540c38152 0x177424f848d01b6 0x40e5a88547003a))) (q (q (w 0x28ec16e81b71a99 0x40c64d81450e92 0x21c43c88150186 0x9e4054898700ae) (w 0x34d405282451c22 0x1b8c00485470086 0x25c001832d007e 0x740a183168087)) (q (w 0x40421283cf04b2 0x221c1dd83870342 0xd4c5708a2103a6 0x374448886f1024e) (w 0xafc39c86c9053a 0xc1968b51007e 0x10c48b88c3012e 0x30e08e86c8814b)))) (q (q (q (w 0x354424686fd0cc2 0xd4c57083bb0836 0x244404b832d16a2 0x44471141039a6a) (w 0x16dc3dd848f0a32 0x1e6409880670052 0xcb45048aa704e2 0x25c00e83cf0776)) (q (w 0x3c3c48a40679186 0x1f1408180c300ce 0x34d448886f10b22 0x245c48d81c7014a) (w 0xfc2a380431186 0x25c001832d16a2 0x22b427080488087 0x16400e8b210bf6))) (q (q (w 0x12341dd8861079e 0x1e646a88a0917b6 0x1dd44ea841b0f86 0x1ce4500876d1af6) (w 0xcb45a8803f057e 0x229445b82790006 0x44a024c0970086 0x22c202cc097065a)) (q (w 0x1f0c522880b00c2 0xcb4500877513aa 0x1fcc57640a5812e 0x282429687990d6e) (w 0x34f409140c384f2 0x29e4022410385c2 0x1e440c688150836 0xf044588f2b0206)))))))) (q (q (q (q (q (q (q (w 0x382405280c3077a 0xc405080a7003a 0x12469a88ad00b2 0x22cc45b88a504f2) (w 0xc1968043113e 0x3ea001c0970a8e 0x59c324887b028a 0x26346e8896710a2)) (q (w 0x22e401f82bf0e72 0x244a38f3b123a 0x10e001809716a2 0x21ec382858116b1) (w 0x259c09681670cea 0xde40218d3500b6 0xfc2a38b5101e6 0x25c79d891d1172))) (q (q (w 0xe0048003128e 0xfe1af83bd0755 0xdc4152806f00e5 0xc021c00d041a) (w 0x2f438640038012 0x151c0018af90d02 0x1bfc32086988007 0x248407886dd0cfa)) (q (w 0xeec48b88c3011e 0x12609d8364808b 0x4040d0842504e5 0x288457081d3110e) (w 0x34d427782bf0256 0x2ce448a4059922e 0x5a2039c0f10cfa 0x244403989210c86)))) (q (q (q (w 0x11452b4073923a 0x205403980591522 0x247448b837f010e 0x2c54337805a808b) (w 0xc2fb80150722 0x16605a8af88007 0x2d469a40738a8e 0x13c33a40878a8e)) (q (w 0xafc08383bd084a 0x55c5048e31065a 0x25c4cb8945112e 0x1e643a68773156e) (w 0xcb445a40a58e92 0xc3435c81510b4a 0x92405282790ede 0x240438047012e))) (q (q (w 0x1f3c0a2854700b2 0x15bc3a687730e96 0x29e001819d003a 0x27c01f80490a79) (w 0x25844698e31065a 0x28c4288d751c22 0x1dcc3cc80a70152 0x1d2c3a687491496)) (q (w 0x67404b801d0ade 0xc02c8009010e 0x123c711403f8a8e 0x25c2a282fd0b5e) (w 0x4c427385b48093 0x1f5c0b38f2710f6 0x1eca051c097128e 0x252c46681190a3a))))) (q (q (q (q (w 0x388c24780a3065a 0x13842f880490632 0xc3418782bf0cf6 0x1f0404680a504f2) (w 0xc40fe874d0ee6 0x67404b8b89007e 0x21c0158033008e 0x151c00180590012)) (q (w 0x152c06b8e30807f 0x1a6a024c32d013e 0x14a433e8a01140e 0x34d47378673057e) (w 0x3c3c458408789de 0x23406d801c811b 0x2c8c4308b89091a 0x1f241e1841b0f86))) (q (q (w 0xc3452b8a910eea 0xcb404388ad04f2 0x20d2046c0971152 0xcb42a580490206) (w 0x29144058060813f 0x27c3ba89d50f86 0xf041de88b11e56 0x28400e8e090186)) (q (w 0x21c456808d0062 0x1643ed88b9065a 0x2445480330056 0x227c45988b704f2) (w 0xc2a38097007e 0x13847128066807f 0x47433d89210d92 0x34d47188911011e)))) (q (q (q (w 0x205415f87990fda 0x11413887490f8a 0x151c0fe85871442 0x246c0e389171186) (w 0x11604b891d065a 0x2c8c48a80ef1241 0x7469a86130192 0xc43788b5d059e)) (q (w 0x2448680450126 0x25c01f88a500e6 0xe001819d0a8e 0xfe12381d91195) (w 0x28b431e852917b1 0xbbc1d7864104de 0x22c2022c0170262 0x11402cc8af003e))) (q (q (w 0x1a0445685d30d5a 0x2a5452c879d0d46 0x15443d08a450f32 0x2445480b91bc6) (w 0x22a42208058808b 0x3a1a02cc6810012 0x356460c8d7b155a 0x291402c88ad008a)) (q (w 0x378c3e485510f42 0x22a404b80b90d46 0x1c92022c0030012 0x3c2419c40598b76) (w 0x190431e85ad0bea 0x16400b813105de 0x28243d08a450f3a 0x16604b80091152)))))) (q (q (q (q (q (w 0x1864588f2b0b2d 0xafc3f68059115e 0x9bc4ea8a450616 0x282452b87990f42) (w 0x22e419687c9117a 0xc00488a9008a 0x15202cc8ad012e 0x1e6432089d5152a)) (q (w 0x19e1968a090916 0xeec1e1803510c1 0x22c4795806700e7 0x22e4456805901ba) (w 0xc00488a9008a 0x35243c84059812e 0x1e7c4ea8ab70616 0xd2043c32d0f32))) (q (q (w 0xeec3e480830912 0x21c5ed8ac310c2 0x2bcc29480b71082 0x13bc2d484b11cde) (w 0x24454809700b2 0x16602288b90006 0x28243d08a4500c1 0x22bc45487c9117a)) (q (w 0x11445c80090062 0x35ea030c059012e 0x38c0748861199e 0x22a416b85bb0b8a) (w 0x18441980730012 0x22b401888af0912 0x22e400180091152 0x11602c8097008a)))) (q (q (q (w 0x114030cf030b51 0x11600180590126 0x1662e986ad002d 0x3a1c74980151329) (w 0x1e642a88309063e 0x4c40ff80738e92 0x20e34080b900b2 0x326a046c29308c5)) (q (w 0x2e4041801d00e6 0x8c33b40738d02 0x3f4012402389ea 0x1a04011800900b2) (w 0x2474380988107 0x145c29480b0811f 0xc2c15f867709c2 0x1dcc3e0808f063e))) (q (q (w 0x20c00e8c9b0e9a 0x2404b80731276 0x1a0405c80450006 0x545d98e0e80e7) (w 0x1cc0548d5b1d26 0x2e40228003012e 0x123405e817c80e7 0x41436d8e931c02)) (q (w 0x36dc5e880210e0e 0x25c05c868100e6 0x502010c0030012 0x1b34410407396a2) (w 0x7f438885bb0e96 0x20240ce80c91e3a 0x1a1c08b8b510fda 0x20e43d80f30282))))) (q (q (q (q (w 0x21d4047c7ed0281 0x19c1a98533057e 0x25c09881350106 0x1bb426387428107) (w 0x1acc1af89c505de 0x2a9c5b8874b065a 0x189404181ff0492 0x4c40474083812e)) (q (w 0x15c55382bf10fe 0x20c4cf832d06a6 0x40c1eb4083812e 0x74c51d805f05ba) (w 0x3c740358131018e 0x205406e84e70282 0xcb447689930b0e 0xf141e083bd15ce))) (q (q (w 0x2431280830fae 0x4c40394083812e 0x9c47a58871033a 0x20c18c862d00ae) (w 0x1140108009012e 0x171c3a140838006 0xd7c4cf86ed0dd6 0x35a45538a090d66)) (q (w 0x1e643a589c5028a 0x2612047cc9b0e92 0x38c40e982dd039a 0x39ac3eb83c5065a) (w 0x9243a48799011e 0x20c00e81451936 0x11400180090c4a 0x1b5a041c0970042)))) (q (q (q (w 0x1d2478e893f0fba 0xcc01581fd018e 0x4d44368073033a 0xae00489470262) (w 0x9bc32086950cc9 0x1342019ca6505de 0x1cb45ca85cb09f2 0x396c49f89e31f06)) (q (w 0x232c04b83250066 0x244a589471282 0x1f743a687c10e96 0x152019c1ff0e92) (w 0x2417786411006 0x1d343e087730e96 0xc022809703fe 0x50406580fc80ab))) (q (q (w 0xafc3f680550f66 0x114015803303a6 0x844a3893b012e 0xc00480831296) (w 0x24fc0ef85968057 0x7464d87490fba 0x24041894b0056 0x257a015c021008a)) (q (w 0x1e740a280890b86 0x18b40188467003a 0x2a46ba831912d6 0x8402280090056) (w 0x1a24011402b812e 0x333c78e898d1012 0x18f2011c0f301f2 0x12cc01e8565026e))))))) (q (q (q (q (q (q (w 0x3cc011816b1b3a 0x21d2011c545002e 0xeec16e8035039a 0x28247188bdb03a6) (w 0x1d243cc8023065a 0x5c09881ff0492 0x189406e854505fa 0x25c01080450012)) (q (w 0x8e01580030dc6 0x6c66780e31319 0xb7c6ae401b8b02 0x6c43d80e70d72) (w 0x122400e8097065a 0x21ec0db88748037 0xeec16e803510e2 0x15c233846503a6))) (q (q (w 0x2adc3cc84890036 0x1d2c3a687490f9e 0x740a28c9b0492 0x8402286250046) (w 0xc01586e3012e 0x123468786588037 0x3a406580e305e6 0x17b427085650b5a)) (q (w 0x5c09880d30e5a 0xbca011c0dd0a8a 0x21b407480e3199e 0x1cb417885bb09c2) (w 0x51406981df1f06 0x24ec4a38023003a 0x11400180090036 0x6e01580970042)))) (q (q (q (w 0x2c2c3cc86b90e89 0x16040a2887117b6 0xbf4244801d0b76 0x2a46ba88510062) (w 0x25c010802b0036 0x1e0a00dc0450012 0x61c737402181ba 0x842d480610912)) (q (w 0xc010c021017e 0x39449f40238036 0x8c0228009004a 0x119a012c01b0006) (w 0x26044dd8d29010e 0x17e45aa80e50a52 0x9401884ad09de 0xc00480970882))) (q (q (w 0x96011801b008a 0x240a28095127d 0xc604980608057 0x6c004802b1295) (w 0x114012801d0046 0xbc35287688057 0x2b9c0958037016e 0x16a403084890776)) (q (w 0x6c312808f09de 0x1dcc01f802b0046 0x740228c9b0e9a 0x25c0018009004a) (w 0x14400d80030062 0x2c8c09b401b8036 0x28ec1dd841b0dfa 0x6dc48a4023954e))))) (q (q (q (q (w 0x28ec0e9874905ba 0x205437186250fde 0x245c461832d0b0e 0x32747bc4025812e) (w 0x9409885b7091e 0xcb42c387c5038e 0x245c4618009121a 0x32740334025812e)) (q (w 0x8c37980350776 0x71c196802501ba 0x25c4888009121a 0x241408d870c8047) (w 0x8c48e86810156 0x22940e380970de2 0xc01080030036 0x1d9402f807a8043))) (q (q (w 0x3c740358719018e 0xa7c3ca83cd05ba 0x38ec5538a3b03a6 0xcb406e80170262) (w 0x403d4017812e 0x1c643af876504fe 0x74c14f83cd05ba 0x671d8aa71476)) (q (w 0x5c00e824d1229 0x247419685870fce 0x243448b88c3038e 0x25c48889210012) (w 0x79c0608e92802f 0x604b8001063e 0x1894000813100b1 0x8e74386068003)))) (q (q (q (w 0x165c29482c90c0d 0x38c00e8915004b 0xc7c2c387e71242 0x5c07180010046) (w 0x229404b89110de2 0x2448689171186 0x6c01089210006 0x1f9c0f289148003)) (q (w 0x229404b832d0b0e 0x2448689171186 0x3ac00e80211242 0x6c0e380030002) (w 0x5c028891c802f 0x4018801b0002 0x382000c0850006 0x10a001c7ef14d2))) (q (q (w 0x60048001029a 0x34240ef85c516f5 0x166449f8a9310da 0x60568000802f) (w 0x75c08f80cb04a5 0x28ea00dc0010a02 0x14046ad850f15fe 0x404b82a50116)) (q (w 0x17ec26c805a8043 0x1404384866b0cda 0x158426a85028047 0x1bc08d868f0122) (w 0x12c0118015018a 0x2c0008b510b2a 0x2ec00081ac8017 0x2d9200ac0010796)))))) (q (q (q (q (q (w 0x1564005819d096e 0x5c010801b002a 0x75c092801d021e 0x25c152808b0d16) (w 0x376c2ad400b8002 0x1a2c09280790016 0x18ea005c001010a 0xe4c0b540158002)) (q (w 0x346200bc4c305c6 0x400b8df3095e 0xa44b24015802a 0x1ec4136803b116e) (w 0x12bc03e80cd01b2 0x275401f8001012e 0x7841968a090f32 0x4097801502c2))) (q (q (w 0x25c152800b1ce2 0x1437881fe802b 0x123c2d187d50ea2 0x228c175814904de) (w 0x7400080970986 0x247479d816e800b 0x20fc16b88b910a2 0xa9473881e105f2)) (q (w 0x1fbc377896a8037 0x1f545368751103e 0x754320848f0b46 0x474007828b0e62) (w 0x130c45180050212 0x74087857b0036 0x39c40008097002a 0x952007c2a50016)))) (q (q (q (w 0x58400b40158002 0x251200ac001002a 0x24fc49d886d04d6 0x1e6404640179152) (w 0x65a00dc7ef0e92 0x3fc23740218002 0x22c44528e09117a 0xddc55c402390c2)) (q (w 0x6c427896b0af2 0x8400b802319fe 0x5400e810f0af6 0x25c152800f0d02) (w 0x2140058e710002 0x2adc02784868017 0x91415f82dd070e 0x38ec0e98a3b0e9a))) (q (q (w 0x189400080a90fde 0x1d2a007c097065a 0x24ec4a58133050a 0x5600088a3121a) (w 0xcb44cf82851239 0x2a43f78aa70e96 0x282200bc001012e 0x259c488896b030a)) (q (w 0x228c04b8015002e 0x2d473d40158002 0x5e257863b01ea 0xfda005c0ad0015) (w 0x8e005801b8002 0x171403b81210a81 0x22a4436890d127e 0x2c042810f003a))))) (q (q (q (q (w 0x4c35240298002 0x4e005800100f2 0x128c57481530291 0x188c2bb811d0c66) (w 0x404280970986 0x29b41c485a08057 0x267a017c01d0f32 0xbc50488b9012a)) (q (w 0x15ec087801d05f2 0x16342588006805f 0x4240ae811d004e 0x1e00084c30056) (w 0xa40098e71005d 0x2c0038085012e 0x1b445e40138046 0x8e34088a51162))) (q (q (w 0x2e00580510025 0x12342ca80b30391 0xa9400540138002 0x3532005c009015a) (w 0x1a2a013ce13012a 0x1c2014c001010a 0x3c4a5402b8002 0x1f5c4dd862d0b86)) (q (w 0x44518015000a 0x84c5194005803a 0x247437889111baa 0x51448a892114fe) (w 0xa2c2ba848f000a 0x4c574863f0562 0x1c08e8b890212 0x426188a3012e)))) (q (q (q (w 0x1232002c02b003a 0x3b404b8c5b0136 0xa400280010986 0x1a2430e4005810a) (w 0xb42f4868f0236 0x75c0a7800b0002 0x2aa2007c00b0002 0x35344198981065a)) (q (w 0x3842009c8b1127e 0x5665a8aa70152 0x265c64d89c115d9 0xa645c8851116a) (w 0x24ec0a885590bd9 0xeda015c0971aea 0x299413682db077a 0x326c15186491c76))) (q (q (w 0x3cec4c58029028a 0x251c42888e512ce 0xa604b80011172 0xaa2007c085001d) (w 0x425781cf0002 0x384c71d402d8016 0xcb400a862d078a 0x25c0a280130056)) (q (w 0x1a44584013803a 0xb400e80290026 0x4e00780050002 0xcb46ea84730039) (w 0x2474488891b0de2 0x243448a807d1242 0x1400080970026 0xef40244013801e))))))))) (q (q (q (q (q (w 0x1d2479387730f32 0x23b44cf819d0e9a 0x37442a0894b1326 0xa60a28097012a) (w 0x641c5809d0229 0x5bc2968f2714b6 0x26044dc88dd027a 0xa449f89bb130a)) (q (w 0x1d404b8145004e 0x7400084ef01be 0x170c47740198036 0x22c445b88b9117a) (w 0x2ea2013c8a90f92 0x231432184c50a52 0x248453f891d1236 0x9c00c890d122a))) (q (q (w 0x1d406f801b003a 0x404b801309de 0x5a009c00f000a 0x218c30881590bb6) (w 0x425781291e12 0xc4a240178016 0x1bb2001c93b1296 0x57c7338015042e)) (q (w 0x12444cd83c50b86 0x1d2c4e280a90492 0x168a00ac1450fde 0x125c31a8a650082) (w 0x3c4c295801504f2 0x1f3c59780af0ab2 0x25c05487ef0e96 0x4f200ac01d028a)))) (q (q (q (w 0x543168e110526 0x51434980970006 0x3c0098017003a 0x29944af4003800a) (w 0x51400189bb1a9a 0x4c00b801d012e 0x8a001c005001e 0x7400188a90f92)) (q (w 0x140078013002e 0x1f7429482ec8007 0x211a00ac01f1572 0x25c18f832b02ea) (w 0x1d4c16c80248033 0x642c880d50fce 0x15e400a83d1079a 0x230c00080970d02))) (q (q (w 0x244448d8497122e 0x243448a892114fe 0x5c00e8003114a 0x144009800f000a) (w 0x14a001c0850026 0x12ea002c00b0002 0x36940c4810d0516 0x34106800b008e)) (q (w 0xc1b88005142a 0x1c01080010986 0x130c08e81091afa 0x36c2007c93f0002) (w 0x13841ea81df1526 0x4ac03f8dd10ab2 0x2854006804701ee 0x1e940c9893f0b86))))) (q (q (q (w 0xc0008371000a 0x440f1400f801e 0x130c00587311a2e 0x42c0cd40118002) (w 0x4414582ad0102 0x19408e810916fe 0x25c2618007019e 0x2854006820d0016)) (q (w 0xdc40378e93000a 0x14fa003c0010006 0x2adc6d6869d09fe 0x121424a87870b7e) (w 0x26e459e83af13e6 0x25ec003804d1a9a 0x3c10f83c5065a 0x17450a80d1028a))) (q (q (w 0xc4400287a50326 0xc1b8806f1d26 0x18c01c4007812e 0x125c53c830d1402) (w 0x27a44148147027e 0x9e43218e6713e6 0x22dc3e4832d0b86 0x227c45488a31162)) (q (w 0x1e947498311000e 0xdc404b806f000a 0x17450a80d10002 0x2b404280030326) (w 0x12 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h95 h97 h109 h110 h112 h117 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z750 u31 31) u47 47),(R u61 Z1466 61),(R (R Z2354 u45 45) u62 62)⟩,⟨⟨Z247,Z3940,Z247,Z247⟩,Z948,(R u34 (R Z1729 u2 2) 34),(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1126,(R u34 Z1922 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z599,(R Z4137 u112 112),Z599,Z599⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,Z789,Z1503,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z316,Z3962,Z316,Z316⟩,(R u18 Z973 18),Z1777,Z2898⟩,⟨⟨(R Z483 u2 2),Z4048,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1184,(R Z2006 u111 111),Z3328⟩,⟨⟨Z620,Z4165,Z620,Z620⟩,(R u82 Z1334 82),(R (R Z2193 u47 47) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z827 u112 112),(R u126 Z1546 126),Z2647⟩,⟨⟨Z342,Z3982,Z342,Z342⟩,Z1025,(R u34 Z1810 34),Z2958⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,Z1218,Z2040,Z3439⟩,⟨(R u109 Z663 109),Z1399,Z2228,Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3919,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),(R (R Z1628 u31 31) u64 64),Z2693⟩,⟨⟨Z388,Z4005,Z388,Z388⟩,(R u18 Z1083 18),Z1852,Z3015⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,Z1247,(R Z2085 u45 45),Z3505⟩,⟨Z711,Z1429,Z2259,Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3823,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u95 Z764 95),(R u95 Z1475 95),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,Z952,(R u98 Z1739 98),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z429,Z4032,Z429,Z429⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1938 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,(R u18 Z1303 18),(R u34 Z2137 34),Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z793,(R u126 Z1530 126),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z320,Z3966,Z320,Z320⟩,(R u18 Z986 18),Z1781,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z498,Z4054,Z498,Z498⟩,Z1189,Z2011,Z3339⟩,⟨(R Z643 u45 45),Z1349,Z2200,Z3635⟩⟩,⟨⟨⟨Z173,Z3902,Z173,Z173⟩,(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1588 95) 127),Z2670⟩,⟨⟨Z346,Z3986,Z346,Z346⟩,(R u117 Z1053 117),(R u34 Z1814 34),(R Z2963 u125 125)⟩,⟨⟨Z534,Z4076,Z534,Z534⟩,Z1225,Z2047,Z3460⟩,⟨Z677,Z1404,Z2233,Z3704⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3923,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z912 82),(R u95 Z1633 95),Z2699⟩,⟨⟨Z395,Z4011,Z395,Z395⟩,(R u18 Z1095 18),(R u117 Z1881 117),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z558,Z4111,Z558,Z558⟩,Z1260,Z2094,Z3525⟩,⟨(R Z720 u110 110),Z1437,(R Z2271 u112 112),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,Z779,(R u95 Z1484 95),(R u117 Z2525 117)⟩,⟨⟨(R Z298 u66 66),Z3950,(R Z298 u66 66),(R Z298 u66 66)⟩,Z963,Z1751,(R u126 Z2799 126)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1157 95),(R Z1955 u110 110),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u82 Z1319 82),(R u98 Z2157 98),Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3869,(R u65 Z116 65),(R u65 Z116 65)⟩,Z797,(R u126 Z1535 126),Z2623⟩,⟨⟨Z330,(R Z3972 u112 112),Z330,Z330⟩,(R u82 Z1000 82),Z1791,(R u61 Z2918 61)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1196,Z2017,Z3395⟩,⟨Z650,(R (R Z1367 u31 31) u59 59),(R Z2218 u111 111),Z3642⟩⟩,⟨⟨⟨Z177,Z3907,Z177,Z177⟩,(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1595 95) 127),Z2679⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,(R u117 Z1064 117),(R u98 Z1828 98),(R Z2990 u62 62)⟩,⟨⟨Z543,(R Z4085 u112 112),Z543,Z543⟩,Z1229,(R Z2059 u112 112),Z3467⟩,⟨Z692,Z1412,Z2240,Z3721⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3928,(R u65 Z226 65),(R u65 Z226 65)⟩,Z922,(R u95 Z1640 95),(R u117 Z2745 117)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R u82 Z1108 82),(R u109 Z1893 109),Z3111⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1277,(R u109 Z2102 109),Z3539⟩,⟨Z724,Z1441,(R u109 Z2320 109),Z3774⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,Z784,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z309,Z3957,Z309,Z309⟩,Z967,Z1764,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1169 95),(R (R Z1983 u47 47) u55 55),Z3321⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,(R u82 Z1328 82),Z2170,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,Z815,Z1540,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,(R u82 Z1011 82),(R Z1796 u97 97),(R u61 Z2931 61)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,Z1202,Z2025,Z3412⟩,⟨(R u109 Z654 109),(R Z1391 u123 123),(R (R Z2222 u111 111) u123 123),Z3668⟩⟩,⟨⟨⟨Z187,Z3914,Z187,Z187⟩,(R u18 (R Z900 u2 2) 18),(R u95 Z1600 95),Z2683⟩,⟨⟨Z380,Z3996,Z380,Z380⟩,Z1076,(R u98 Z1838 98),(R u126 Z2998 126)⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,Z1233,Z2064,Z3493⟩,⟨Z702,Z1423,Z2252,Z3745⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3934,(R u65 Z233 65),(R u65 Z233 65)⟩,Z935,(R u34 (R u1 Z1666 1) 34),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z405,Z4022,Z405,Z405⟩,(R u82 Z1115 82),(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,Z1285,(R Z2114 u97 97),Z3553⟩,⟨Z735,(R u61 Z1454 61),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u95 Z753 95),(R u61 Z1467 61),Z2453⟩,⟨⟨Z275,Z3942,Z275,Z275⟩,Z949,(R u98 Z1735 98),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,(R u34 Z1923 34),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨⟨Z604,(R Z4138 u112 112),Z604,Z604⟩,(R u18 Z1293 18),(R u34 Z2128 34),Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z790,Z1512,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z317,Z3963,Z317,Z317⟩,(R u18 Z981 18),Z1778,Z2901⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,Z1185,(R (R Z2008 u111 111) u119 119),Z3333⟩,⟨Z621,Z1337,(R (R Z2195 u47 47) u59 59),Z3619⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,(R Z828 u112 112),Z1547,Z2652⟩,⟨⟨Z343,Z3983,Z343,Z343⟩,Z1037,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4072,Z530,Z530⟩,Z1222,Z2041,Z3445⟩,⟨(R u109 Z664 109),Z1400,Z2229,Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3920,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z907 82),(R (R Z1629 u31 31) u64 64),Z2694⟩,⟨⟨Z389,Z4006,Z389,Z389⟩,(R u18 Z1087 18),Z1856,Z3071⟩,⟨⟨Z555,Z4107,Z555,Z555⟩,Z1248,(R Z2089 u45 45),Z3506⟩,⟨Z714,Z1432,Z2265,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z772 u111 111),(R u95 Z1476 95),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z289,Z3946,Z289,Z289⟩,Z953,(R u98 Z1742 98),(R u117 Z2789 117)⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1943 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z608,Z4145,Z608,Z608⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3865,(R u1 Z103 1),(R u1 Z103 1)⟩,Z794,Z1532,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z322,Z3967,Z322,Z322⟩,(R u82 Z997 82),Z1782,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z504,(R Z4056 u112 112),Z504,Z504⟩,Z1190,Z2013,Z3351⟩,⟨Z645,(R (R Z1363 u31 31) u59 59),Z2205,Z3637⟩⟩,⟨⟨⟨Z174,Z3903,Z174,Z174⟩,(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1589 95) 127),Z2671⟩,⟨⟨Z347,Z3987,Z347,Z347⟩,Z1057,(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,Z1226,Z2053,Z3463⟩,⟨Z680,Z1406,Z2235,Z3706⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3924,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z914 82),(R u95 Z1634 95),(R u117 Z2732 117)⟩,⟨⟨Z398,Z4012,Z398,Z398⟩,Z1100,(R u117 (R u109 Z1886 109) 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z559,Z4112,Z559,Z559⟩,Z1265,(R u109 Z2096 109),Z3527⟩,⟨(R Z721 u110 110),Z1438,(R Z2272 u112 112),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,Z780,(R u95 Z1485 95),(R Z2538 u97 97)⟩,⟨⟨Z300,(R Z3952 u112 112),Z300,Z300⟩,Z964,Z1752,Z2859⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1160 95),Z1958,Z3317⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R u82 Z1322 82),(R u98 Z2158 98),Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3870,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,(R u126 Z1536 126),Z2624⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u82 Z1007 82),Z1792,(R u61 Z2919 61)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1197,Z2019,Z3397⟩,⟨(R u109 Z651 109),(R u95 Z1368 95),(R (R Z2219 u111 111) u123 123),Z3651⟩⟩,⟨⟨⟨Z184,(R Z3909 u112 112),Z184,Z184⟩,(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1597 95) 127),Z2680⟩,⟨⟨Z362,Z3993,Z362,Z362⟩,(R u117 Z1065 117),(R u98 Z1829 98),(R u126 Z2992 126)⟩,⟨⟨Z544,Z4087,Z544,Z544⟩,Z1230,(R Z2061 u112 112),Z3488⟩,⟨Z695,Z1413,Z2241,Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3929,(R u65 Z227 65),(R u65 Z227 65)⟩,Z924,Z1643,(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R u82 Z1109 82),(R u117 Z1894 117),Z3112⟩,⟨⟨Z571,Z4118,Z571,Z571⟩,Z1280,(R u109 Z2103 109),Z3540⟩,⟨Z725,Z1442,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3849,(R u1 Z89 1),(R u1 Z89 1)⟩,Z785,Z1500,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z310,Z3958,Z310,Z310⟩,Z969,Z1765,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1172 95),(R (R Z1984 u47 47) u55 55),Z3324⟩,⟨⟨Z617,Z4156,Z617,Z617⟩,(R u82 Z1329 82),Z2179,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,Z817,(R u126 Z1541 126),(R Z2643 u119 119)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,(R u82 Z1012 82),(R Z1798 u97 97),Z2946⟩,⟨⟨Z524,Z4067,Z524,Z524⟩,Z1212,Z2028,Z3422⟩,⟨(R u109 Z657 109),Z1394,Z2223,Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3915,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z901 82),Z1606,Z2690⟩,⟨⟨Z382,(R Z3999 u112 112),Z382,Z382⟩,(R u18 Z1077 18),(R u98 Z1839 98),(R u126 Z3003 126)⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,Z1235,Z2067,Z3495⟩,⟨Z703,Z1424,Z2253,Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,Z936,(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z406,Z4023,Z406,Z406⟩,(R u82 Z1119 82),(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z590,(R Z4133 u112 112),Z590,Z590⟩,Z1286,Z2117,Z3559⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1456 61),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3816,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u95 Z758 95),(R Z1468 u31 31),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z276,Z3943,Z276,Z276⟩,Z950,(R u98 Z1736 98),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1135,(R u98 Z1932 98),(R u126 Z3221 126)⟩,⟨⟨Z605,(R Z4139 u112 112),Z605,Z605⟩,(R u18 Z1297 18),(R u34 Z2134 34),Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,Z791,Z1514,Z2594⟩,⟨⟨Z318,Z3964,Z318,Z318⟩,(R u18 Z983 18),Z1779,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,Z1186,(R (R Z2009 u111 111) u119 119),Z3335⟩,⟨Z630,Z1341,(R (R Z2196 u47 47) u59 59),Z3620⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3900,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1583 95) 127),Z2664⟩,⟨⟨Z344,Z3984,Z344,Z344⟩,(R Z1046 u53 53),(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,Z1223,Z2043,Z3449⟩,⟨Z665,Z1401,Z2230,Z3688⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3921,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z909 82),(R (R Z1630 u31 31) u64 64),Z2696⟩,⟨⟨Z391,Z4009,Z391,Z391⟩,(R u18 Z1089 18),(R (R Z1877 u45 45) u53 53),Z3085⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1251,(R u109 Z2091 109),Z3517⟩,⟨Z718,Z1433,Z2269,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z777,Z1479,Z2488⟩,⟨⟨Z293,Z3947,Z293,Z293⟩,Z961,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1944 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3582⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,Z795,(R u126 Z1533 126),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z328,Z3969,Z328,Z328⟩,(R u82 Z998 82),Z1789,Z2912⟩,⟨⟨(R Z509 u66 66),Z4057,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1191,Z2014,Z3359⟩,⟨Z646,(R (R Z1364 u31 31) u59 59),Z2211,Z3639⟩⟩,⟨⟨⟨Z175,Z3904,Z175,Z175⟩,(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1592 95) 127),Z2673⟩,⟨⟨Z349,Z3988,Z349,Z349⟩,(R u117 Z1058 117),(R u98 Z1826 98),Z2965⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,Z1227,Z2056,Z3464⟩,⟨Z681,Z1407,Z2236,Z3716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3925,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R Z916 u66 66) 82),(R u95 Z1635 95),(R u117 Z2733 117)⟩,⟨⟨Z399,Z4013,Z399,Z399⟩,(R u82 Z1103 82),(R u109 Z1887 109),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z562,(R Z4115 u112 112),Z562,Z562⟩,Z1267,(R u109 Z2097 109),Z3536⟩,⟨(R Z722 u110 110),Z1439,(R Z2274 u112 112),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z781,(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z302,Z3954,Z302,Z302⟩,Z965,Z1754,Z2878⟩,⟨⟨(R u65 Z446 65),(R Z4041 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1166 95),(R (R Z1979 u47 47) u55 55),Z3318⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3871,(R u65 Z118 65),(R u65 Z118 65)⟩,Z808,Z1538,Z2630⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u82 Z1008 82),(R Z1794 u97 97),Z2922⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,Z1199,Z2020,Z3399⟩,⟨Z652,(R u95 Z1372 95),(R Z2220 u123 123),Z3661⟩⟩,⟨⟨⟨Z185,Z3911,Z185,Z185⟩,(R u18 Z890 18),(R u127 (R u95 Z1598 95) 127),Z2681⟩,⟨⟨Z377,Z3994,Z377,Z377⟩,(R u117 Z1069 117),(R u98 Z1836 98),Z2995⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,Z1231,(R Z2062 u112 112),Z3489⟩,⟨Z699,Z1415,Z2242,Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3931 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z926,(R Z1658 u128 128),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R u82 Z1113 82),(R u117 (R u109 Z1898 109) 117),Z3113⟩,⟨⟨Z572,Z4120,Z572,Z572⟩,Z1282,Z2106,Z3542⟩,⟨Z726,Z1447,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z786,Z1501,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z314,Z3959,Z314,Z314⟩,Z970,Z1768,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1178 u119 119),Z1985,Z3325⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R u82 Z1331 82),Z2185,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z820,(R u126 Z1542 126),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,Z1021,Z1799,Z2947⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1214,Z2031,Z3428⟩,⟨(R u109 Z659 109),Z1395,Z2224,Z3680⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3916,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z902 82),Z1617,Z2691⟩,⟨⟨Z383,(R Z4000 u112 112),Z383,Z383⟩,(R u18 Z1081 18),(R u98 Z1841 98),(R u126 Z3004 126)⟩,⟨⟨Z550,Z4103,Z550,Z550⟩,Z1236,Z2068,Z3496⟩,⟨Z705,Z1426,Z2257,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,Z938,(R u34 (R u1 Z1669 1) 34),Z2753⟩,⟨⟨(R u1 Z411 1),(R Z4025 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1120 82),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z593,(R Z4134 u112 112),Z593,Z593⟩,Z1287,(R u34 Z2119 34),Z3560⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 Z1457 61),Z2342,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u95 Z762 95),(R u95 Z1474 95),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z951,(R u98 Z1737 98),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨(R u1 Z424 1),Z4031,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1141,(R u98 Z1937 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z606,Z4141,Z606,Z606⟩,(R u18 Z1299 18),(R u34 Z2135 34),Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z792,(R Z1525 u62 62),Z2604⟩,⟨⟨Z319,Z3965,Z319,Z319⟩,(R u18 Z985 18),Z1780,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1187,(R (R Z2010 u111 111) u119 119),Z3337⟩,⟨Z632,Z1344,Z2198,Z3632⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u18 (R u1 Z836 1) 18),(R u127 (R u95 Z1586 95) 127),Z2665⟩,⟨⟨Z345,Z3985,Z345,Z345⟩,(R Z1048 u53 53),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,Z4075,Z532,Z532⟩,Z1224,Z2044,Z3452⟩,⟨Z671,Z1403,Z2231,Z3691⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3922,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z910 82),(R (R Z1631 u31 31) u64 64),Z2697⟩,⟨⟨Z393,Z4010,Z393,Z393⟩,(R u18 Z1094 18),(R u109 Z1880 109),Z3091⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,Z1259,Z2093,Z3524⟩,⟨(R Z719 u110 110),Z1436,(R Z2270 u112 112),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,Z778,Z1481,(R Z2513 u53 53)⟩,⟨⟨(R Z296 u66 66),Z3949,(R Z296 u66 66),(R Z296 u66 66)⟩,Z962,Z1746,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1950 98),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z611,Z4147,Z611,Z611⟩,(R u82 Z1316 82),(R u98 Z2152 98),Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,Z796,Z1534,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z329,Z3970,Z329,Z329⟩,(R u82 Z999 82),Z1790,(R u61 Z2917 61)⟩,⟨⟨(R Z510 u66 66),Z4058,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1192,Z2016,Z3384⟩,⟨(R u109 Z648 109),(R (R Z1366 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3641⟩⟩,⟨⟨⟨Z176,Z3906,Z176,Z176⟩,(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1594 95) 127),Z2678⟩,⟨⟨Z352,Z3989,Z352,Z352⟩,(R u117 Z1059 117),(R u98 Z1827 98),Z2968⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,Z1228,(R Z2058 u112 112),Z3465⟩,⟨Z690,Z1411,Z2239,Z3719⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3926,(R u65 Z225 65),(R u65 Z225 65)⟩,Z917,(R u95 Z1637 95),(R u117 Z2736 117)⟩,⟨⟨Z400,Z4014,Z400,Z400⟩,(R u82 Z1107 82),(R u117 (R u109 Z1892 109) 117),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z564,Z4116,Z564,Z564⟩,Z1268,Z2100,Z3538⟩,⟨(R Z723 u110 110),Z1440,(R Z2275 u112 112),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3847,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z783,Z1490,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z308,Z3955,Z308,Z308⟩,Z966,Z1763,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1167,(R (R Z1982 u47 47) u55 55),Z3319⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,(R u82 Z1325 82),(R Z2166 u110 110),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3872,(R u65 Z125 65),(R u65 Z125 65)⟩,Z814,(R u126 Z1539 126),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z333,Z3975,Z333,Z333⟩,(R u82 Z1009 82),(R Z1795 u97 97),(R u61 Z2930 61)⟩,⟨⟨Z519,Z4063,Z519,Z519⟩,Z1200,Z2021,Z3403⟩,⟨(R u109 Z653 109),(R u95 Z1378 95),(R (R Z2221 u111 111) u123 123),Z3665⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R u18 Z894 18),(R u127 (R u95 Z1599 95) 127),Z2682⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,Z1070,(R u98 Z1837 98),(R u126 Z2997 126)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,Z1232,(R Z2063 u112 112),Z3491⟩,⟨Z700,Z1418,Z2247,Z3729⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3932,(R u65 Z232 65),(R u65 Z232 65)⟩,Z934,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R u82 Z1114 82),(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,Z1283,(R u109 Z2109 109),Z3543⟩,⟨Z729,Z1453,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,Z787,Z1502,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z315,Z3961,Z315,Z315⟩,(R u18 Z972 18),Z1770,Z2897⟩,⟨⟨Z455,Z4047,Z455,Z455⟩,Z1182,(R (R Z2005 u111 111) u119 119),Z3327⟩,⟨⟨Z619,Z4163,Z619,Z619⟩,(R u82 Z1332 82),(R (R Z2191 u47 47) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z826 u112 112),(R u126 Z1545 126),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z341,Z3981,Z341,Z341⟩,Z1023,(R u34 Z1801 34),Z2948⟩,⟨⟨Z528,(R Z4070 u112 112),Z528,Z528⟩,Z1215,Z2033,Z3434⟩,⟨(R u109 Z660 109),Z1398,Z2226,Z3683⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,(R u82 Z903 82),Z1623,Z2692⟩,⟨⟨Z386,Z4004,Z386,Z386⟩,(R u18 Z1082 18),Z1850,(R u126 Z3010 126)⟩,⟨⟨Z551,(R Z4105 u112 112),Z551,Z551⟩,Z1239,Z2080,Z3498⟩,⟨Z709,Z1428,Z2258,Z3760⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z941,(R u34 Z1723 34),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1121 82),(R u34 Z1917 34),(R Z3123 u128 128)⟩,⟨⟨Z594,(R Z4135 u112 112),Z594,Z594⟩,Z1288,(R u34 Z2122 34),Z3561⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 Z1465 61),Z2344,Z3799⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
