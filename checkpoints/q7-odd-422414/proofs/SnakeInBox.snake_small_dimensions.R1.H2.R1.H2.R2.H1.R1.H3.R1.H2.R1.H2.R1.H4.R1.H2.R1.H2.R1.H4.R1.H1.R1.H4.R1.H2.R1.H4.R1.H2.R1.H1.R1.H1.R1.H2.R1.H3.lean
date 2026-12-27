import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2481268 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1425454) (lf 141838208024582) (lf 141838208024582)) (lf 11342766217) (lf 58829979607051) (lf 129207851638955)) (node (node (lf 96216999387275) (lf 123157785346106) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 132505178579089) (lf 66528306159669)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 53332287348809) (lf 3260675)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 1585320401054597152) (lf 3490135))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 7315529805) (lf 1135037413930401964)) (node (node (lf 7600770206283894702214) (lf 138551351017536) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607919) (lf 118211795902611) (lf 1135043461982863540)) (node (lf 963870385950048390) (lf 66524279136297) (lf 1117015867454570696) (lf 3359007)) (node (lf 53328528777233) (lf 106115557105825) (lf 1892455) (lf 3309923))) (node (node (node (lf 9597722763) (lf 117658348077086) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 5436465223) (lf 7584194609)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11289920813158069854226) (lf 6241853525) (lf 136905573990584)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 53332555816989) (lf 3326251)) (node (lf 1008911880453062800) (lf 47834057990151) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 138550143057966) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 62128917192783) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 1540279456911474758) (lf 68727329235005)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 123709890928797) (lf 3375425)) (node (lf 127005875314855) (lf 7047094345) (lf 7315742819) (lf 85771570872336)))) (node (node (node (node (lf 9799024774) (lf 1687630) (lf 9799024774) (lf 9799024774)) (lf 12416524425) (lf 113813212455051) (lf 68726792478765)) (node (node (lf 113809185431687) (lf 133053390143546) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 132506252353681) (lf 68727597867061)) (node (lf 10256632915856606773254) (lf 100617327796375) (lf 66526963769417) (lf 3350935)) (node (lf 87971601793174) (lf 139100905906333) (lf 123709823844560) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 119857237147676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837765199746654346) (lf 14832738507) (lf 925775)) (node (node (lf 114908697059469) (lf 126457662455886) (lf 114908697059469) (lf 114908697059469)) (lf 132503030833297) (lf 133605361377491) (lf 2039929)) (node (lf 50029859676187) (lf 136901614297269) (lf 1558296054712647706) (lf 3522847)) (node (lf 106113677910173) (lf 106115490054304) (lf 7047274535) (lf 3309933))) (node (node (node (lf 10403045515) (lf 128653464518686) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 114912858300615) (lf 132507057856721)) (node (node (lf 3422724115) (lf 128657491050586) (lf 3422724115) (lf 3422724115)) (lf 102816485367955) (lf 14832804051) (lf 2072819)) (node (lf 120407060603019) (lf 103916399648939) (lf 68725987057749) (lf 3326259)) (node (lf 1417385) (lf 113812943986823) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 918828892453732493) (lf 117659958689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524510375) (lf 62128917192721) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 131957099724906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 1540278906820018198) (lf 1711436585126035516)) (node (lf 121506840682651) (lf 68723570860061) (lf 139103053717661) (lf 3522881)) (node (lf 127005875298439) (lf 15638012103) (lf 59930564976683) (lf 102264245534736)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 129206509461643) (lf 132507057873101)) (node (node (lf 96217938911371) (lf 117660629778496) (lf 96217938911371) (lf 96217938911371)) (lf 91882494582086001678942224) (lf 8855446076609906933904) (lf 139104933028083)) (node (lf 118209782145171) (lf 828762948696850582) (lf 136904298930391) (lf 3383707)) (node (lf 1318945) (lf 1581121) (lf 1013430876934635680) (lf 3375457))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 15906513101) (lf 876591)) (node (node (lf 114910844559503) (lf 136353267253326) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607889) (lf 981902380739747986) (lf 1693419988130136120)) (node (lf 32437673615371) (lf 136902151184565) (lf 14832853195) (lf 3260709)) (node (lf 123708011454623) (lf 630857) (lf 128108608413863) (lf 3359091))) (node (node (node (lf 13624369291) (lf 138549069316126) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 114363102478534) (lf 132506990739664)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 837769598330101906) (lf 16443449557) (lf 1990891)) (node (lf 102815008776331) (lf 12685107355) (lf 123709890977997) (lf 3506487)) (node (lf 1368103) (lf 127007486173319) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 25840603766799) (lf 128655075131446) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 123709085573321) (lf 16309313747)) (node (node (lf 117108525670547) (lf 133057014022256) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 118211661586583) (lf 16980484317)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 9298167940976811344028) (lf 3293509)) (node (lf 1384489) (lf 14027399305) (lf 15906726115) (lf 123154966773776)))) (node (node (node (node (lf 11208302727) (lf 2031736) (lf 11208302727) (lf 11208302727)) (lf 10994736874783114616842) (lf 5436448843) (lf 132507057627309)) (node (node (lf 113810124955783) (lf 128655746220096) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 63228026216531) (lf 139104933028053)) (node (lf 118209782145159) (lf 35737953558581) (lf 9150593986187843240136) (lf 3277079)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 133606435250403) (lf 3514795))) (node (node (node (lf 5033287691) (lf 100066161770526) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 15906480269) (lf 13503521123394619293742)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 1744981) (lf 136905641107641)) (node (lf 50031738707979) (lf 1116994424628740264) (lf 1810525) (lf 3309863)) (node (lf 123708011454609) (lf 1745101) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 95117487743115) (lf 126455514972206) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 113813011087502) (lf 1085497268139327664)) (node (node (lf 12013707411) (lf 133055940280416) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 16443416725) (lf 1925307)) (node (lf 120409073868939) (lf 846779546229620890) (lf 121510733455517) (lf 3440955)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 1080992019110232232) (lf 3506557))) (node (node (node (lf 43432789794827) (lf 105565599039546) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 123709085573265) (lf 1099011914909499570)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 118761685827734) (lf 1139544861982818492)) (node (lf 1302559) (lf 103916399665309) (lf 53332555800657) (lf 3342667)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 15906726059) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 1490998) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 12175328513094859710474) (lf 15772246187)) (node (node (lf 113809185431691) (lf 126456320278586) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 132506252353737) (lf 68727329415253)) (node (lf 47830836371463) (lf 101717107957927) (lf 66526963769431) (lf 3285391)) (node (lf 88521357615255) (lf 139101174472877) (lf 123709890961617) (lf 3539287))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 5436448781) (lf 1135039063399170220)) (node (node (lf 7600842263877932630150) (lf 117661569302606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 133605361361107) (lf 1117027414004367540)) (node (lf 963870386419851398) (lf 66524816023605) (lf 1117015867454554312) (lf 3408159)) (node (lf 53330676293661) (lf 106115288670369) (lf 7047274595) (lf 3342691))) (node (node (node (lf 10403029131) (lf 119857371365406) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 5436465167) (lf 7584161873)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 5973385237) (lf 1121530463204868280)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 68725718605909) (lf 3211569)) (node (lf 368681) (lf 12027736546106405347334) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 53331750412305) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 12617969311018801217558) (lf 1711436585663037532)) (node (lf 8043618172539877081226) (lf 68723839311931) (lf 139103322218701) (lf 3408193)) (node (lf 100617059360903) (lf 7047159881) (lf 7315742795) (lf 86871082516496)))) (node (node (node (node (lf 1543626759) (lf 1753174) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 129206375243915) (lf 68726792233005)) (node (node (lf 96217938927759) (lf 136351925076026) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 8265082710607389065360) (lf 13724918087124272185396)) (node (lf 10256777044238822162438) (lf 828762948696850582) (lf 123709622509781) (lf 3449251)) (node (lf 87971601793166) (lf 7084401006900703232156) (lf 123709823844512) (lf 3490139))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430763) (lf 15906480331) (lf 925743)) (node (node (lf 88520417992841) (lf 128656685744206) (lf 88520417992841) (lf 88520417992841)) (lf 106114751733905) (lf 120410953375891) (lf 66528305946681)) (node (lf 50031738724379) (lf 106115288719529) (lf 1558296054712582170) (lf 3178789)) (node (lf 123705863954589) (lf 106115489988768) (lf 6913024071) (lf 3342701))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 114912858300559) (lf 132507057856689)) (node (node (lf 5570207763) (lf 131956025983066) (lf 5570207763) (lf 5570207763)) (lf 102816619585683) (lf 16443416787) (lf 2072811)) (node (lf 120409073885339) (lf 12685107379) (lf 68725987057741) (lf 3359031)) (node (lf 1482921) (lf 127008023060679) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 123709085573325) (lf 134706483716307)) (node (node (lf 1220629) (lf 133056611369066) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 119311441748167) (lf 16980549869)) (node (lf 103914386186381) (lf 68723839311925) (lf 139103053652125) (lf 3547567)) (node (lf 819750800968704134) (lf 13490512009) (lf 7181459531) (lf 105562780467216)))) (node (node (node (node (lf 4764917767) (lf 1917034) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 981897982156300426) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 119859653066816) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 8855446076609772716176) (lf 136905641320661)) (node (lf 100615985488007) (lf 101167352037526) (lf 136903762043081) (lf 3244303)) (node (lf 18144022470673) (lf 35738222010417) (lf 1859683) (lf 3408225))) (node (node (node (lf 1006739467) (lf 133051376877596) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 14027432077) (lf 843855)) (node (node (lf 114910844559501) (lf 138552290541646) (lf 114910844559501) (lf 114910844559501)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 1693419987324829752)) (node (lf 50029859659787) (lf 136902151184553) (lf 120410684874907) (lf 3309861)) (node (lf 106113677893777) (lf 178126521466952) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 936862535504150670) (lf 132506990739632)) (node (node (lf 5570256915) (lf 126458870415456) (lf 5570256915) (lf 5570256915)) (lf 1089971177462849682) (lf 14564368533) (lf 1990875)) (node (lf 120407194820747) (lf 12550824107) (lf 139103322218715) (lf 3522871)) (node (lf 30239724216359) (lf 127008023044231) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 43432789811215) (lf 131953610063926) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 132505178595529) (lf 16309313715)) (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 16443220149) (lf 118761685926086) (lf 16980484285)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 9298167940976811278492) (lf 3342661)) (node (lf 3288670247) (lf 15638143177) (lf 130307900334283) (lf 126453501706256)))) (node (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 6241755211) (lf 139104127393965)) (node (node (lf 113811198697607) (lf 131954281152576) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 63227757748243) (lf 139104933028021)) (node (lf 819742003734659206) (lf 66524279136309) (lf 1008925627905638600) (lf 3391773)) (node (lf 53328528793617) (lf 1441187618644951072) (lf 15705358563) (lf 3539297))) (node (node (node (lf 2885902347) (lf 102265185058846) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 128657222615126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 6241820755) (lf 136904835801273)) (node (lf 87421711769747) (lf 1116998273120780456) (lf 53332555817045) (lf 3326247)) (node (lf 864779649745649808) (lf 14228750536) (lf 127558852591782) (lf 3309941))) (node (node (node (lf 112709673787531) (lf 128654538260526) (lf 112709673787531) (lf 112709673787531)) (lf 26941189349415) (lf 1712209) (lf 1990771)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 7852171315) (lf 9003002018649834406036) (lf 1794235)) (node (lf 8043492070650799079562) (lf 1548349) (lf 139103053766861) (lf 3506491)) (node (lf 96218610196615) (lf 5436416071) (lf 1117020816129196200) (lf 3539325))) (node (node (node (lf 43433863667727) (lf 113262180548666) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 132505178595473) (lf 2007157)) (node (node (lf 30238650327059) (lf 138555109113976) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 118211594469526) (lf 3162371)) (node (lf 1288047087694594070) (lf 103916399599773) (lf 1585320401323098192) (lf 3359063)) (node (lf 7046832169) (lf 1663051) (lf 130307900137643) (lf 138548129792016))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688721) (lf 123709085524113) (lf 68727329415221)) (node (lf 47832447049751) (lf 101717107957911) (lf 66526426882121) (lf 3293443)) (node (lf 88521357615247) (lf 139101174472861) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 7315628109) (lf 925803)) (node (node (lf 7600842271574514024582) (lf 119860592590926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751766673) (lf 120410819158163) (lf 1135041812513849524)) (node (lf 1269787) (lf 66524816023593) (lf 1794139) (lf 3440927)) (node (lf 53330676293649) (lf 869298094524989600) (lf 57731273482279) (lf 3211625))) (node (node (node (lf 11476770955) (lf 123155906297886) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 5302214727) (lf 7584161841)) (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 7852433429) (lf 136904768684216)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 68725718605901) (lf 3162419)) (node (lf 434217) (lf 118211393167559) (lf 13282160193960348811304) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 105565330604086) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154468879) (lf 53331750395921) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 1540279456911474710) (lf 1711436585663037500)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 123709890863261) (lf 3440961)) (node (lf 127005875364007) (lf 14027399367) (lf 7315742763) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 1785946) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 129207314800843) (lf 13429734148749316948012)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 8855378520966094717072) (lf 13724936101522781667380)) (node (lf 100615985488019) (lf 101167352135846) (lf 136903762043093) (lf 3514795)) (node (lf 87971601760398) (lf 9298023808194401697964) (lf 123709823778976) (lf 3539291))) (node (node (node (lf 92368641532038) (lf 126454307012636) (lf 92368641532038) (lf 92368641532038)) (lf 1053937981860438154) (lf 13758980237) (lf 876647)) (node (node (lf 97317584773263) (lf 131955220676686) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607913) (lf 133605092909203) (lf 1693419988130267224)) (node (lf 32437673615379) (lf 136902151184567) (lf 1558295504352788506) (lf 3195173)) (node (lf 106113677910161) (lf 106115221553312) (lf 128108608643271) (lf 3211631))) (node (node (node (lf 13624270987) (lf 133051511095326) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 114912858267791) (lf 132507057660081)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 14295916693) (lf 2072795)) (node (lf 102815008776339) (lf 103916399583387) (lf 68725987057693) (lf 3408183)) (node (lf 1482925) (lf 127008023109831) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 17043571204107) (lf 123157516910646) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 132505178595533) (lf 134706483716275)) (node (node (lf 1243039680132456466) (lf 136355146301546) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 12416622741) (lf 119311441748119) (lf 16980549853)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 9298167940976811344076) (lf 3178821)) (node (lf 1035923583082487942) (lf 14564335817) (lf 7181459499) (lf 113259361976336)))) (node (node (node (node (lf 4765048839) (lf 1966192) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 1053955576194228362) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 123158187999296) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 1728595) (lf 136905641320629)) (node (lf 118208171532423) (lf 100617260679318) (lf 136904298930389) (lf 3277077)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 63229100089443) (lf 3440993))) (node (node (node (lf 2885787659) (lf 136349911810076) (lf 2885787659) (lf 2885787659)) (lf 4094009387) (lf 15906611405) (lf 843823)) (node (node (lf 114910844559497) (lf 119861129461846) (lf 114910844559497) (lf 114910844559497)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 50031738740763) (lf 864792845495992488) (lf 14698504347) (lf 3326245)) (node (lf 123705863938193) (lf 1679561) (lf 127558852821190) (lf 3424627))) (node (node (node (lf 7453250302387237781643) (lf 113261375242286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 114363102478478) (lf 132506990543024)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (lf 1089973376486105234) (lf 16443482325) (lf 1990843)) (node (lf 120409073901723) (lf 12550824091) (lf 123709890977949) (lf 3359035)) (node (lf 30239724199943) (lf 963883583378350214) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 114912858284177) (lf 16309182643)) (node (node (lf 98966516703378) (lf 138554572243056) (lf 98966516703378) (lf 98966516703378)) (lf 16443154581) (lf 118761685926038) (lf 139104664527069)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 9298154428528259072156) (lf 3342663)) (node (lf 3825541159) (lf 14564270217) (lf 130307900334251) (lf 128652524994576)))) (node (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 7315497035) (lf 1135039063399415980)) (node (node (lf 113811198828687) (lf 133053792796736) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 120410953392339) (lf 136905641074869)) (node (lf 963857191810515078) (lf 35737953558569) (lf 1117015867454570708) (lf 3490077)) (node (lf 53330676293663) (lf 106115557171377) (lf 16242229475) (lf 3162467))) (node (node (node (lf 5033385995) (lf 105563719991326) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1695823) (lf 7584194665)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 7852433491) (lf 136905574121688)) (node (lf 87421711769739) (lf 1116998273120764072) (lf 53332555817037) (lf 3244331)) (node (lf 1008894837821505680) (lf 1630279) (lf 127008761233574) (lf 3342709))) (node (node (node (lf 95118293049483) (lf 131953073193006) (lf 95118293049483) (lf 95118293049483)) (lf 3288719403) (lf 53331750412365) (lf 64329148424243)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 1761367) (lf 1135040162709586106)) (node (lf 8043618172539944263826) (lf 35738222026805) (lf 121510733389981) (lf 3522875)) (node (lf 127005338443943) (lf 5973286983) (lf 1117024664621220008) (lf 3383707))) (node (node (node (lf 81605370723237347941498886) (lf 117660227125306) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622125) (lf 132506252353741) (lf 68727597867123)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 1777753) (lf 3187075)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 1585320401323098144) (lf 3408215)) (node (lf 11879653543) (lf 58829979639883) (lf 15772442827) (lf 1277980))))) (node (node (node (node (node (lf 1204363) (lf 1572928) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 129206509478091) (lf 1941613)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 132505178546321) (lf 68727597867093)) (node (lf 47832446984199) (lf 101717107859607) (lf 66526963769429) (lf 3326211)) (node (lf 88521357582479) (lf 139100905971869) (lf 123709622460577) (lf 3391835))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 14027432139) (lf 925799)) (node (node (lf 1187857) (lf 123159127523406) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 133604958691475) (lf 1135043461982617780)) (node (lf 32437673631771) (lf 106115288719541) (lf 1558296054712647754) (lf 3490079)) (node (lf 88521357631633) (lf 106115490054320) (lf 7047274567) (lf 3244397))) (node (node (node (lf 13624254603) (lf 126454441230366) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 5302214671) (lf 7583965233)) (node (node (lf 1543675923) (lf 126458467762266) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 14564368595) (lf 1121530463204868280)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 68725718605853) (lf 3277107)) (node (lf 160532187676712) (lf 127007486189767) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 113261912113206) (lf 918828892453707914) (lf 918828892453707914)) (lf 3154436111) (lf 53331750363153) (lf 16443662563)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 1540279456911376406) (lf 1711436585662906428)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 139103322218653) (lf 3506497)) (node (lf 127005338427527) (lf 14564270279) (lf 59930565173323) (lf 100065222246416)))) (node (node (node (node (lf 4764852231) (lf 1835104) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 120410416439435) (lf 139104396091627)) (node (node (lf 113811198713999) (lf 113262583201856) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 8855446076609906966672) (lf 13724936103172250435636)) (node (lf 118208171532435) (lf 101167352135830) (lf 123709622509769) (lf 3547567)) (node (lf 87421510402190) (lf 9298010295745849426076) (lf 123709555343520) (lf 3318163))) (node (node (node (lf 109962438189190) (lf 128653330300956) (lf 109962438189190) (lf 109962438189190)) (lf 1053944578930204810) (lf 14832771277) (lf 876623)) (node (node (lf 114909770817679) (lf 133054732320846) (lf 114909770817679) (lf 114909770817679)) (lf 132503030800529) (lf 1089990970954121427) (lf 1693419988130267192)) (node (lf 50029859659795) (lf 136901614297257) (lf 121510733439179) (lf 3227941)) (node (lf 123705863954577) (lf 869298094524989600) (lf 128108608643239) (lf 3285391))) (node (node (node (lf 11476885643) (lf 136350046027806) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 113813078204559) (lf 132506789224625)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 14832836821) (lf 2072763)) (node (lf 120407194820755) (lf 12685107371) (lf 123709890978005) (lf 3424567)) (node (lf 12081004712) (lf 118211393151111) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 96218744414351) (lf 114912858316945) (lf 134706483585203)) (node (node (lf 99516339626131) (lf 138554169589866) (lf 99516339626131) (lf 99516339626131)) (lf 16443187381) (lf 119311441649815) (lf 16980549821)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 8265136760400524181660) (lf 3195205)) (node (lf 1035927981128999046) (lf 15638077641) (lf 7181262891) (lf 119856431841296)))) (node (node (node (node (lf 9597689991) (lf 1982578) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 1053962173263995018) (lf 139104396091565)) (node (node (lf 96217938911367) (lf 126456722931776) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 63227757764691) (lf 134706483601589)) (node (lf 118209782210711) (lf 1515577) (lf 136904298930377) (lf 3162391)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 194620672491619) (lf 3490145))) (node (node (node (lf 2885804043) (lf 138548935098396) (lf 2885804043) (lf 2885804043)) (lf 3020251149) (lf 14832738445) (lf 647215)) (node (node (lf 114910844690577) (lf 123159664394326) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827363070096) (lf 1089990970954113170) (lf 136905641238713)) (node (lf 50031738707987) (lf 1116998273120780468) (lf 990912328639266970) (lf 3162407)) (node (lf 123708011454621) (lf 1745097) (lf 127558852821158) (lf 3506547))) (node (node (node (lf 42333143965709) (lf 123156980039726) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 114363102445710) (lf 132506722107568)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14832803989) (lf 1925339)) (node (lf 120409073868947) (lf 12550758555) (lf 139103053766869) (lf 3391803)) (node (lf 10847144907794660253702) (lf 1035941177416278150) (lf 1117024664621465768) (lf 3441021))) (node (node (node (lf 25840603750411) (lf 138550679928886) (lf 25840603750411) (lf 25840603750411)) (lf 96768768655502) (lf 132506252353743) (lf 133605898215603)) (node (node (lf 116560313360530) (lf 136355683172466) (lf 116560313360530) (lf 116560313360530)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 139104664527037)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 1843297) (lf 3162443)) (node (lf 7046766631) (lf 15638012041) (lf 15906726091) (lf 131951059927056)))) (node (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 6241787981) (lf 1080994218401956012)) (node (node (lf 6420178585566483398790) (lf 136352327729216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 133605092925651) (lf 1135043461982863572)) (node (lf 963870386419851410) (lf 66524816023607) (lf 1117012018962530504) (lf 3522845)) (node (lf 35736342732817) (lf 106115557171361) (lf 16242262243) (lf 3195235))) (node (node (node (lf 5033517067) (lf 113260301500446) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 5436465227) (lf 7584194641)) (node (node (lf 7674638256168252850316) (lf 133055269191766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11289668611578937106450) (lf 5704933397) (lf 136905574121656)) (node (lf 102815008792731) (lf 1531963) (lf 68725987057755) (lf 3309867)) (node (lf 1008911880453079184) (lf 56630687948871) (lf 1908841) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 136351119769646) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 53331750412361) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 3825639445) (lf 48934106587159) (lf 2072701)) (node (lf 8043618172539944263818) (lf 35738222026797) (lf 139103322218709) (lf 3350935)) (node (lf 100616656707719) (lf 5973352521) (lf 1925227) (lf 1179664))) (node (node (node (lf 87420906365067) (lf 119859250413626) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622121) (lf 123709085556881) (lf 66528306159701)) (node (lf 47832446984211) (lf 1396146674501730326) (lf 53332287348821) (lf 3227907)) (node (lf 1288047087694561294) (lf 139101174472885) (lf 1585320401323032608) (lf 3424599)) (node (lf 12416524455) (lf 50033081278475) (lf 15772442795) (lf 1294366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa16142828f10a5 0xa143f282830fd5 0x189c31488a8850b 0x23f61f683ba8fcb) (w 0x23fe22c83e508a9 0x2406470862b10b1 0x2404313863510b9 0x240e3ee87209203)) (q (w 0x4d40bd49058ec2 0x23c2378454920f 0x1da638787689213 0x1c9c1cd870d0ecd) (w 0x24363e387c49217 0xe6c357890f8eca 0x244e09a88809223 0x16d248ac3ed0a45))) (q (q (w 0x1f1c3ca49178b32 0x16043e2c7c51233 0x74004491b8d62 0x247e4818790923b) (w 0x1e42490c7dd0f81 0x1f743aa49238fba 0x1fca492c7910eab 0x1f8a493c8e108d2)) (q (w 0x22494c84b08d2 0x24843a5492b859e 0x24b618b830e9243 0x1772497c3ef0bb9) (w 0x7422b49318406 0x24d602680089267 0x115c49bc42711f9 0x11bc23a83ba9273)))) (q (q (q (w 0x24ee20483ba88df 0x9e2394c70f0e51 0x414483493d844a 0x20c24a0c19d127f) (w 0x189c40a494386c2 0x9e40fe81ee928b 0x18b4470494784ea 0x4d40be49498c4a)) (q (w 0x24e649c84589297 0x25360ce81990fe1 0x253e45a83cd118d 0x6324a8c47908ad) (w 0x1f343a24953835e 0x1d160e382c10e56 0xbea4aac117031d 0x16c42ed4957863e))) (q (q (w 0xd8c1ca495987d2 0x1a9e17786a692b7 0xd9634483650dc9 0x257632b84310ca5) (w 0x13e200cc019005d 0xeea4afc3e507da 0x25861f283d708da 0x1d824b1c2e305a1)) (q (w 0x6c40c649658eaa 0x1c0c39881c692cf 0x183c32847038e2a 0x1cc626389368e2b) (w 0x5fa49bc1e50b6d 0x224b4c399120a 0x1f543c9496b8446 0x25be2bf896d8fa6))))) (q (q (q (q (w 0x62a4b8c4770b1d 0x1c443e84973813a 0x1e5e3cc879692eb 0x25e62bf89778ece) (w 0x163a4bdc2ad0759 0xdfc0e7497d8906 0xea412582ad12ff 0x1c2c3a74981875a)) (q (w 0x1c864ba87208e17 0x1d8a3a7c91f0afd 0xe644c1c7d30faa 0x5140a48008930b) (w 0x50c0a38008930f 0x262e3ee87849313 0x1c343ad498d8f22 0x1d5e3ea8756931f))) (q (q (w 0x263c3c549918e46 0x26244c3887e931f 0x264e4c587d0930f 0x224cac9790731) (w 0x3b24cbc13b027a 0x1c243b940ed8e06 0x266639a83b30e07 0x157c4cdc4710775)) (q (w 0x26762c5858f0ac6 0x266a4cfc3cd08a1 0x157c1dd499b8aa2 0x12a427949a18ac6) (w 0x2404988a69347 0x269e0498008934b 0x5760af800702b9 0x220afc46b0775)))) (q (q (q (w 0x1d2a4d4c14f02a6 0x248417f49ab8fba 0x26be48786b0935b 0x1d424d8c9ab0ec1) (w 0x1f1c3bf49b38e1a 0x139c4dbc725136b 0x1dee3ee877a9373 0xc024ddc70b0e49)) (q (w 0xeaa4dec7271366 0x27061c189bf8526 0xeea4e1c1e50629 0x140c43a49c58ab6) (w 0x1e424e3c86d10d2 0x1f543e949c98ef6 0x1c3638687268fa7 0x21b444a831f11b5))) (q (q (w 0x272e2a783ba8e4f 0x73a4e6c0930315 0x274643089cf8526 0x21824e9c09d04e9) (w 0xeca4e8c9d10532 0x18ac47a49d58eda 0x18a441f49d193a2 0x1c2439a49d79096)) (q (w 0xb7c3b98709838e 0x25413c47358766 0x276e048818a93b3 0x273a4eec6910d81) (w 0x1cb40e349cf8532 0x277e4bb83988e5b 0x27860a8814d0011 0x63a4f1c22504e5)))))) (q (q (q (q (q (w 0x279e0a889e58122 0x63a4f4c9a7111d 0xa841d349eb813a 0x27be369881693db) (w 0x204c4f8c6311001 0x27d63ab874c93e7 0x224fbc3010686 0xb2c00449f9881e)) (q (w 0x200404e880893f7 0x27fe0a7818893fb 0x2682500c0e113f1 0x1f543c34a038906) (w 0x14a4503c77d140b 0x239c2e388f49413 0x28361e684569417 0x283e43082a111e9))) (q (q (w 0x22e2508c6910d79 0x210a509c8bd0b8e 0x16ea50ac84d0932 0x217250bc1dd0b96) (w 0x163250cc8590b8e 0x27423584550852 0x287615383aa9437 0x28860e78a1f8706)) (q (w 0x26064c0832b064e 0x115c4acc20312b1 0x13404f4a2384ee 0xeea512c45708a2) (w 0x289e2c684510852 0x289a514c2e50619 0x28a44e74a2b88d6 0x18944244a2983ca)))) (q (q (q (w 0x7942dd4a2d9096 0x28c60f28278945f 0x115c22a83d900a6 0x18cc41f4a33812a) (w 0x12644634a35908e 0x18bc4244a3791c6 0xd8441b4a39907e 0x1b5450a4a3b86c6)) (q (w 0x126444e4a158db6 0x1b6c36a8a3d9126 0x20bc1b788ee947f 0x290e31b888e9483) (w 0x924139485390a6 0x291623b82970caa 0x28f636b86d11479 0x275a523c90b02fd))) (q (q (w 0x9d2524ca350b8e 0x293604a8a4b8446 0x13d2527c9610cad 0xfbc2ed4a518942) (w 0x23a2529c6550ca6 0xb5252ac62d0c4e 0x9da334c2e90cd2 0x20b252bc1d90532)) (q (w 0x29664418847024e 0x296e1f683f30cad 0x11641f684270925 0x18c442e4a5d88ae) (w 0x189442d4a5f91d2 0x235252fca5f0c56 0x215e42b8a618c62 0x20ac46e85471189))))) (q (q (q (q (w 0x2996218862294c7 0x299e1db83b90925 0x115a534c67d0d61 0x8541a24a6b87a2) (w 0x72c19b4a6d86d2 0x73419c43378676 0xa041cd433b8392 0x1ed63e387b494df)) (q (w 0x1ec23e3c427082d 0x29c63b087dd8fba 0x195c32984310c41 0x195a53ac20b14e7) (w 0xed42188a778bb6 0xaca53cca530c42 0x260c1cb4a7b840a 0x1f543a64a7d8dce))) (q (q (w 0x1ec2540c7b314ff 0xbac1c747b192ea 0x2a0e087800892eb 0x116c22b4a85822a) (w 0x2a263e987c2950f 0x73a545c6af0dc6 0x25941a14a8d8486 0x8140e74a8f872e)) (q (w 0x2a4e3e686fa9523 0x213a33fc67f0d61 0x1f543d94a958cfa 0x2a5e04e88008f67) (w 0x226254cc09d0ffd 0x214254dc8ed063e 0x1bec0004a95952a 0xf941ec46fb8dfa)))) (q (q (q (w 0x2a7608680088dfb 0x9422b4a9f8226 0x2a8e33e86629543 0x2a9617f89210d65) (w 0x1bf622c86fd08a9 0x9e413b8243045d 0x2aa618f8818954f 0xe9a555c9650689)) (q (w 0x72c556c2ad071e 0x11cc1dd4aaf8392 0x2ace06e80089563 0x1ba2387c70f0eb9) (w 0x19f4373475d8c0e 0x2ade3aa87d0956b 0x116255cc0990319 0xe6c44a4abb881a))) (q (q (w 0x2afe18f839a957b 0x2b060e8821104f1 0xbea561c22504e9 0xc7c41e4ac593ea) (w 0x2b260fe81ec958f 0x2712565c0970011 0x134435149c58aae 0x9141258274959b)) (q (w 0x2b460fe8274959f 0x9e40fe802303dd 0xaf41a14ad384ea 0x2b5e19583a695ab) (w 0x187a56cc2e905a5 0x17243284adb8c9a 0x2b7e30b81ce95bb 0x22ca3bbc7cd0eed))))))) (q (q (q (q (q (q (w 0x153c4cd4ae18cfa 0x16224cdc58b0b1e 0x16fc2dc4ae388ee 0xfac1f4820e95cb) (w 0x2b9e0d887fe841f 0xa0c42e82810fed 0x8c0c7485d84b2 0x142c1dd4ae98132)) (q (w 0x2bae27d84f5078a 0x13ec27a83e707ad 0x2bbe072800895db 0x2bc628783c509f1) (w 0x13242c4844909f1 0x2bc457583bb098e 0x2bc616a830e95d7 0xeea579c3cd08b1))) (q (q (w 0xda44114af58aa2 0x26b64d686ae95ef 0x13d457cc4cf0775 0x115257dc42f12be) (w 0xf142284afd813a 0x223c04c89e895ff 0x2c060e682b693d3 0x176a398c73109f1)) (q (w 0x2c0e3288655040e 0xeea582c4d10775 0x13d4583c50b0a1e 0x2c2e1e784fa9613) (w 0x1e1a586c5170775 0x72419e4a7f94fe 0x2c4658384f8961f 0x1a92589c4c90775)))) (q (q (q (w 0x2c5635e86c505de 0x176257ac54f15e9 0x2c5e35e86c10416 0xadc10282070d89) (w 0x2c6613b8279043a 0x2a1258dc22704f1 0x11c40af4b1d8822 0x2c7e04e845882bf)) (q (w 0x7b2590c47708a1 0xc541878b2383fe 0xeb417583aa964b 0x1c443e886e8964f) (w 0xaac01780ba8e23 0x1db2594c07f017e 0x2a4e1d980011526 0x258c16882e50751))) (q (q (w 0x2cae24183ba85a3 0x162a596c07f0315 0x147c597c58f085e 0x259a598c3b50772) (w 0xeea599c18b01ba 0xcac1d44b35890a 0x26664cc81c6966f 0x2ce62c683ed0b15)) (q (w 0x62a107c20f07b1 0xeea59dc07f035e 0x384090402b8056 0x2cfe1f383d4967b) (w 0x15ca4efc9df0af9 0x16022b8c5710772 0x7fc0e7457388d2 0x12400f80089683))))) (q (q (q (q (w 0x2d1620684509687 0x2d1e35e820b0d81 0x2d2608881190011 0x16725a5c91f0af9) (w 0xc9c4e74b4d8b66 0x2d46162830e969f 0x5f25a9c7d50e45 0xd8c0cc83431322)) (q (w 0x6e423f858c96ab 0x14a453f82fc96af 0x16ea53fc499057a 0x13d25acc3ef07ca) (w 0x26ec0bf4b5b8a22 0xdbc1cb4b5d85fa 0x26be4d7839696bf 0x1e125b0c4350c41))) (q (q (w 0x194a388c5270e22 0xfac0174785855a 0x195a00dc2090036 0x27242c042098b8e) (w 0x1e1a5b1c4e707d7 0x14ac483878796a6 0x16fc32b4b53826a 0x14545864b6584f6)) (q (w 0x2cae23e8b2a961b 0x2d9e1fe81290a55 0x195c328824f16c1 0x2dae10e81ce96d3) (w 0x2db60f381dd0012 0x296c32986190775 0x1b5c36884b496df 0x2dce48f858096e3)))) (q (q (q (w 0x49c0bd4b7582fa 0x1f7c0c987fc96ef 0x2fc00b802e96f3 0xf3427d4b7b8186) (w 0x2dfe09d800896fb 0x2892568cad104f1 0x11525c0c457003e 0x15f25c1c0510092)) (q (w 0x1de25c2c529131a 0x420187070ebe 0x2e260a0818a970f 0xbf24d9c9b30f01) (w 0x184c0e74b8b9376 0x2e3e19981ce971b 0x1dfe3bf89190af9 0x5ea48ccb7302f5))) (q (q (w 0x2dce08289b99372 0x2e460f085cb0b6d 0xeb25c9c45f0b01 0xe141d44b958556) (w 0x1dce3b983b2972f 0x1ba23a5c9230e95 0x192435e49239306 0x1e063cc87809733)) (q (w 0x2d7a5cdc4110011 0x1d4a5cec79b0ed2 0x9427a47538ed6 0x116c2284b9f89e6) (w 0x115401084509743 0x2e961b483429747 0xeb25d3c02508b1 0x11dc5d14ba98416)))))) (q (q (q (q (q (w 0x2eb63a983009757 0x2ebe5cf83d709e5 0x2ec62288ba307b1 0x2ece2bf891f02f9) (w 0x7b25dac5110b11 0x2ede186830f0046 0x16225dcc10502f5 0x16225ddc4350862)) (q (w 0x1f343b64bbd9732 0x73a3b6c3b30f3a 0x1e3c3dd4bbf865e 0x1a361d9868d0ee2) (w 0xc3a3ddc2050625 0x7fc3624bc181c2 0x73a5e1c5cf0b6e 0x7842db4bc585c6))) (q (q (w 0xf525e4c5cf178f 0x2f2e2da85b7004e 0x16f25e6c3d10b79 0x1af2498c5b51262) (w 0x101c5d84bcf8b8e 0x2f4e1dd815f17a3 0x1b9a5eac2030bb1 0x4d42954bd78cf6)) (q (w 0x2f6e29184f297b3 0xeca5eec52309e9 0x1c0c39d47718ee2 0x1f1435647038766) (w 0x2f7e2888bae8e77 0x1e2a5f0c5d3039d 0x90c5e2478b8f32 0x2f8e08282fc978b)))) (q (q (q (w 0x73a5cecb9d0af9 0xd6c1d34be5854e 0x1634267858e97cf 0x2fae2df865297d3) (w 0x16025f6c0df0011 0xf342794bef88b6 0x2fce55b86e697e3 0x1b025fac5c70ca1)) (q (w 0x80400c4bf7865a 0x8060488b1a8033 0x28aa514c39d1451 0x24458c4a2b876a) (w 0x1c1638280009633 0x2383c7070001 0x1c0400046ff8dfe 0x1c0639581c68003))) (q (q (w 0x71a395c72f038d 0x1dbc1d941c78e66 0x18e63d686388767 0x1c7238dc7d50e35) (w 0x1dac38f471d8f32 0x1cbe3e6879c8e3f 0x1cda38bc7cd0e2d 0x1f3c3cf47338f9a)) (q (w 0x1cb63e7872c8e6f 0x1bfa1d9c7cf0765 0x1efc39546ff8f7e 0x63d780008e57) (w 0x1dc2382c78f0e09 0x1d7c3a0476b8f1e 0x1d263af87488e83 0x2b6a383c75f0e0d))))) (q (q (q (q (w 0xc519475f8862 0x1dc61de84508edf 0x29da3c7c245039d 0x1e66310824f0392) (w 0x4ac5d2479d9606 0x1eb618289628f3f 0xe5a3d7c24b039d 0x10d432a47bf86c2)) (q (w 0x17042e189988f9b 0x140708b248b83 0x1f5615681ce8f9f 0x2c0a4b1c4051761) (w 0x13420b49998c2a 0x29de22b84511467 0x194432b824f0c41 0x2e961b6870895b7))) (q (q (w 0x14aa5fcc1510011 0x151c09586e91326 0x1a4c5e74bfb86d2 0x2ffe0f4800897fb) (w 0x2d9a600c3810755 0x248c1cc4b678a8e 0x301607084b09807 0x5cc06a82f101ed)) (q (w 0x1e8a603c18902de 0x6d42c64c098e0e 0x30362b2847f1817 0x303e1cd890f0d65) (w 0x1954328827b0b7e 0x304e00281609823 0x3056167810d061d 0x24b260bc5c716d1)))) (q (q (q (w 0x9ec601492d8572 0x171c32886570c0e 0x2f9e18b8be69807 0x13ea60cc1fd0619) (w 0x14545fe4c1b87a6 0x307e4c98528983b 0x1b9a5c7c331171d 0x307e1b4812b183e)) (q (w 0x149c32f85e70dc5 0xf6422b45e78fa6 0x105c610c04d0006 0x14a2612cbb11847) (w 0x309e373879f0cba 0x73a614c905072d 0x26143734c2b854a 0x261633e854706de))) (q (q (w 0x30b6042807f0011 0x30be306876b0f51 0x1e942e24c31847e 0x165a3d2c72d0b8b) (w 0x16ac32f4c099812 0x216042818c9867 0x73a60fc547183d 0x92c15a4c3586fa)) (q (w 0xeaa61bc3ad0752 0xf0a61cc2a706e6 0x2f2a61dc7070eea 0x125427a4c3d8b8e) (w 0x31063098652987f 0x309e2a3812b184d 0x310e09485470a51 0x1e223e7c0e70f9d)))))))) (q (q (q (q (q (q (q (w 0x35c07b4c458f6a 0x31260bb8c4782e6 0xeea625c02109f5 0x148a626c5690ad6) (w 0x38425a4c4f8772 0x1832628c4f909e6 0x17242da47a78f4e 0xeaa62ac3cb18a7)) (q (w 0x165c3304c578562 0x316e1e585b498b3 0x31761f483e50ca1 0x317e32a83ef0ca5) (w 0x73a630c2b10cad 0x3840044c63858e 0x306e08c8c1a98cb 0xeba633c3e70a45))) (q (q (w 0x183c62e43af8562 0x31ae4b6857c98d3 0x1ce40eb4c6d8dce 0x16f41f485b698df) (w 0x31ce3828c6e98e3 0x13e263ac45b0ca1 0xed46274c7787a6 0x31e63a7817a989f)) (q (w 0x1c561f683f30e29 0x163263dc0e3061d 0xefc2704c7d9656 0x31f4285858a877f) (w 0xedc1f28c5098ff 0xedc1e58c509903 0xed42e48ada9907 0x321e166830c990b)))) (q (q (q (w 0x15662ae85590775 0x1afa644c2b10759 0xe5c37383170cf6 0x1e6c3c987690fa6) (w 0x300e601845b0afe 0x1cf6395873d0431 0x45463b4c8b8466 0x300e2e38c02991b)) (q (w 0x1ba2647c32d074d 0x32462bf896d92da 0x7aa649c54d06d2 0x32562db85b5004e) (w 0xc5418982e305a9 0x326608981e9192f 0x326e1e5851309f1 0xeea64ec5d10775))) (q (q (w 0x8a264fc5130a1a 0x17342da4ca1809e 0x316e2e68c5a9947 0x2f2a652c11918ed) (w 0x2c52653c5b507ce 0x171c5e78ca989aa 0x133c21788fc9957 0xedc2e88b1491fb)) (q (w 0x32be3088650995b 0xe62658c363072d 0xca435f4cb386c6 0xfbc58a4cb58d36) (w 0xb2c18a4cb7876e 0x32ee19486c09973 0x2265ec2f30d49 0xcbc3624cbf8092))))) (q (q (q (q (w 0x438c810a9983 0x194c10286c48217 0x73a38cc60f0ba6 0x90c1594cc38d36) (w 0x18cc3148a18998b 0x109c2148bb49433 0x17640e586a4998f 0x332e1b189de9993)) (q (w 0x784666c2c3039d 0x334622d8656999f 0x32ba1dfc499077d 0x1a5465d4caf9656) (w 0x334e1b18c029977 0x146a66ac3ed1909 0x5d266bc3b50772 0xdcc1d34cd981ee))) (q (q (w 0x33761668bb699b7 0x46a66fc59918b5 0xfec3b84ce18006 0x309e1b48c268ee3) (w 0x338e04681a70315 0x262c27087710a4d 0x81c2ec47718ef6 0x297c2e3885899cb)) (q (w 0xeea42cc85b0c5a 0xf342da485b8c22 0x33a6046818a99cf 0x33ae22883e71761) (w 0x2e1c3ba83b10785 0x4c01e80cd0e0e 0x139427085270a52 0xec634e86c0807b)))) (q (q (q (w 0xa46148872d0e85 0xf0e1e7893309f1 0x1cb61db8699162d 0xeea3a1c08308b1) (w 0x20c00447758996 0x1ddc20149338112 0x171c0f6477793aa 0xaa432a4ced8ba6)) (q (w 0x33c649a845699df 0x19f4356863d0dc5 0xf624c803c8c7b 0x33ce1db83c518a1) (w 0x18f267ac04b08a9 0x1e4c3ca87d3121a 0x19141cd463d8af6 0xae418746458d66))) (q (q (w 0x4445be4cf78cc2 0x1f163e2857c99f3 0x1c224bfc38312fd 0x1ab2144c289051a) (w 0x18fc32186e31512 0x5fa146c67d0c7a 0x12643b8463d820a 0xb6616c87448ee3)) (q (w 0x33ee0ab81590011 0x7aa67ec3fb08a9 0xcb41d44cff803e 0x340e2148af89a03) (w 0x1152682c3e908a1 0x44427a4d078822 0x10ac3284d09895a 0x11b42e3899f1a17)))))) (q (q (q (q (q (w 0x343e20384509a1b 0x2b6a558c46d1561 0x34461dd84730ba2 0x13d257fc47315fd) (w 0xed45e84d13895a 0x3456102865697a3 0xf344cf8a3308ad 0xed41dc85189467)) (q (w 0x1164028818a8a33 0x34661e28a769a2f 0xeaa3ccc42b0f31 0x342c56d4d1b84a6) (w 0x1e663cc8b029a17 0x2b6a68ec5cb0f09 0x1b4c3688a7707d2 0x60268fc473076a))) (q (q (w 0x348609a852b0f0e 0xf2589c4291625 0x15f43c8877b1316 0xafe3a382be807b) (w 0x339a3a3c5030b01 0xef45434d238b8e 0x34961e88458950f 0x16ea693c1e91799)) (q (w 0x34ae0f48d2987a2 0x2fc2696c4c70969 0x34be1e684f901c2 0x34c607280dd16f9) (w 0x34ce2da83f31261 0x1eda39dc73b0b01 0x3c40ba4d358f02 0x328e1e38ca29a6f)))) (q (q (q (w 0xeea69cc1fd03d5 0xcbc35f4d3b8862 0xf2422b4d3d8b9e 0x34fe24c84e48793) (w 0x26ba6a0c49909c1 0x12b427949af8cfa 0x4340c44d43878a 0x149c50384e89a8b)) (q (w 0x35261f38a769a8f 0xed41f3871514ed 0x352e34d86c08e2b 0x26826a6c4d50775) (w 0x353e2c7858d0a2e 0x19426a8c2a70fa9 0x2e3a6a9c3bb086a 0xaf44fb4d558c2e))) (q (q (w 0x355e2e385b493ef 0x1b126acc46b1619 0x1ad43284d5b8666 0xea426a8cbc9abb) (w 0x25b42be4cbd8d82 0x357e1b881ce92db 0x1afc6b0c4d10d49 0x15340d08c6c9ac7)) (q (w 0x359e046818c9acb 0x14a26b4c42d00c9 0x8c6324d6b8256 0x35be1e784f89adb) (w 0x21c46b8c62f10cd 0x332e29f8cca9ae7 0x130c16f80cb01d9 0x59429481f90476))))) (q (q (q (q (w 0x262c1cb839902ce 0x1e6c3c887690e3e 0x130c39a40cb86c2 0x5940fc823b0846) (w 0x15345ce40ed82ce 0xdbc2a689de8477 0x14fc4bc8cb285bf 0x1c7e14f82768987)) (q (w 0x24e239ac3690dd1 0x2c2c1e784f9098e 0x248e4918cb292f3 0x2e761bd8379039d) (w 0x35d609681310e0d 0x35de191836b072d 0xdac1cb82e10dcd 0x9f413f870085c3))) (q (q (w 0xd8c5558cb29af3 0x15942b083ba9557 0x71a6bec5891af7 0x242213ec27d04fe) (w 0x9b469c427f880e 0x15045c24d39803e 0x21e04382769aff 0x73a6c0c3631569)) (q (w 0x36161be8d838702 0x9da6c3c64d04e9 0x362e2d78d898c9e 0x226c6c29704e9) (w 0x364604a8d8f8136 0x12c26c9c09508b1 0x14fc2bd4d95898e 0x350424c8a089b2f)))) (q (q (q (w 0x366e01c8b869b33 0x2c326cec02704f1 0x16da6cfc515195e 0x17e432a4da183ba) (w 0x36960d5818a9b47 0x27422b4da7827e 0x30162638c049b53 0x13824c6c98d0a4d)) (q (w 0x14826d5c52d140e 0x163228ec51d076e 0xa94600452188f2 0x36b60a181709803) (w 0x9da6d7c37d0751 0x3bc6d64db1811e 0x5cc06b81769b5b 0x36ce10181ee81af))) (q (q (w 0x9ca6dac1ad0759 0xdcc6af4db783ba 0x5c412880649b73 0x4ac5364dbb82de) (w 0x36fe094817c9b7b 0x32fa6e0c3c70775 0x74413c4cbf81ba 0x37160d0881c9b87)) (q (w 0x371e1e7808908ad 0x2c5a654cca90d79 0x1142664cb151992 0x2a0417f4dc988e6) (w 0x1b1433d83170cbe 0x35b427c4dcb8d7a 0x7445524dcd89e6 0x2a962da85bd0b7e))))))) (q (q (q (q (q (q (w 0x373e0e4829714a5 0x13e26e8c4270915 0xa840e04dd39a5a 0x1f1e3e384569bab) (w 0x9240e74dd7963e 0x376e0278aa69bb3 0x2c7c398c73108ad 0x29726eec3cf1616)) (q (w 0x43c4ff4ddf879a 0xa4c14c8cc293ff 0x378e0f283129bc3 0x377604e81151bb9) (w 0x14c0f783cd163d 0x27413b827503fe 0xf3402989469bcb 0x345a6f3c45708aa))) (q (q (w 0x80c0f54d178126 0x13e26f4c5b50b7a 0x37ae1e78b0b098e 0xa0446b847b0fe1) (w 0x2b141a14ded8506 0x37be0878188958b 0x62a6f8c3cd0b79 0xf2c1dd4df382a6)) (q (w 0x37de1e68de89beb 0x7b40e581ff15e1 0x374c27d4af1992e 0x37ee17486be9bf3) (w 0x124a6fec2bd0cc5 0xaf417d4dff885e 0x2bcc3988b7c9c03 0x13ac49c4731879a)))) (q (q (q (w 0xa9c66d44eb898e 0x38161e685ba9c07 0x381e1f983e909f1 0x3826578801f192d) (w 0x382e00f80210b79 0x3462706c67d0d5d 0x32ca707c3b512be 0x1c0904e118502)) (q (w 0x2a7c0c74e138006 0x33f622d8cfc9c2b 0xc4c186811317d9 0x2a2654486e49c2f) (w 0x115a70cc59f0b79 0x386e2398adb07d2 0xf6270ec5c70b6d 0x15840af4e1f88e6))) (q (q (w 0x17f420b4e218b1e 0x389604c8a6a9c47 0x2682713cd030b19 0x296c42d4e29878e) (w 0x38ae6ac858c90b7 0xf62716c429082d 0x95c0e74e2f87d2 0x38ce1f383d89c63)) (q (w 0x1f8a71ac5d10ca1 0x1fb203ac07500f6 0x1d603a883f00e2 0x1faa71bc10509c9) (w 0x38e644a883d0336 0x203471dc53f1035 0x20fc09388249c7b 0x49c4184e3f90f6))))) (q (q (q (q (w 0x15f2720c8871096 0x4145ae4e438a9a 0x163c0b485749c8b 0xfbc36141698b12) (w 0x91411746c387da 0x25c0c64e4784e6 0x392e3cb87b69c93 0x2d0e13a8b4304e5)) (q (w 0xb4a726c4991709 0x1aba727c3590daa 0xd3c1394a899512 0x394e0488aca9ca3) (w 0x126472ac67d183d 0x9dc10e8aca9caf 0x1ac2565c29704e6 0x2740f64e598f8a))) (q (q (w 0x31c41ea4e5b803e 0x397e2cc85bc9cbb 0x9ca730c499183d 0x9e2731c20503fe) (w 0x13242584ddb9bb6 0x399e07183149ccb 0x39a613c821f154d 0x22b2735c6171b9d)) (q (w 0x20da234c46308d2 0x294a736c53f0a82 0x151c4464e6f8c26 0x39ce19381ce9ce3) (w 0x176a73ac4c70a45 0x2cac32b4e779c0e 0x39ee29b86dc9cf3 0x113427d4415882a)))) (q (q (q (w 0x22042a088209cfb 0x3a0630786529cff 0x9cc04b81ff03dd 0x4ec6f74e8384ea) (w 0x163421981769d0b 0x5346f74e878aca 0x45404b818e9bdf 0x3a2e33e8e589d13)) (q (w 0x2e12746c1e30629 0x16c435e4e8f8a7e 0x3a4e0ba81c09d23 0x63a74ac331039d) (w 0x3a665f68e978146 0xed41dc84b517b9 0x3a761958e729d37 0x39b4414854d11a1))) (q (q (w 0x2b8657088ae9cdb 0x15ba466c67d1199 0x1b546fc456f899e 0x3a7e36c822c9bf3) (w 0x393a750c2051519 0x34fa751c35901be 0xdc41d4477f8efe 0x3a9e10d8b8e9d4b)) (q (w 0x398a754c35704f1 0x10dc0324eab869e 0x3abe0b681711d5b 0x3ac61da83b70ae9) (w 0x2ce2531ce6d14c5 0xccc1d64eb39d62 0x13d45cf811a9d6b 0x3ae60f382769d6f)))))) (q (q (q (q (q (w 0x2040044ebb9c16 0x1b542cf85b69d7b 0x11fc59a4ebf8db2 0x74011827688ff) (w 0x73a761cbed1d83 0x3b1e14e8ec5852e 0x3b2630286d10b39 0x18b440081e5108d)) (q (w 0xfcc5ea4ecb8c62 0x3b3e35f86c11d9b 0x13441db8bd50d89 0x1242768cecf0d4a) (w 0x122a247c48f076a 0x12c11744918772 0x7fc0e48e6304ee 0xddc1d34ed3840a))) (q (q (w 0xedc5958c849dab 0x3b662e386529daf 0x1be276dcb2b0b11 0x1afa5dec9a1177a) (w 0x3b7634d86f905d6 0x2fb276fc47b0379 0xc3418980950136 0x11dc76f4ee184ee)) (q (w 0x57a771c6551dbf 0x1f4c3be4ee58996 0x314400283d69dcf 0xfcc2ee4ee9896a) (w 0x3bb635d820b1dd7 0x245a777c53f1085 0x16da48bc3f307ce 0x23c22a4ef18b9e)))) (q (q (q (w 0xcb466d4ef388f2 0xf642148a769deb 0xe2437c4ef79762 0x12646a34ef9989a) (w 0x37360138dcc9df7 0x1b1277ec25314a5 0x140c4074eff865a 0xcac1d64f019032)) (q (w 0x4347338d449e07 0x19bc07382d49ccf 0x193c13a466f85d2 0x202a782c3ef0bb2) (w 0xba41864f079e02 0x3c2e337830e9e13 0xe9a786c1110011 0x9ca787c2930706))) (q (q (w 0x37c16a4f118096 0x73a789c313061a 0x7945294f1583b2 0x724122825304e6) (w 0x379e04a8de69e2f 0x1d2788cf1104ed 0x216a78cc4770912 0x1b1453986bf09a2)) (q (w 0x3c4c1a5830c90b7 0x34fc69a86649e37 0x80c13b4d358932 0x3c1422b4f1d840e) (w 0xed470d4f1f9c5e 0xed420b88fe9c37 0x3c8e2e98a729e43 0x3c9627983e90d89))))) (q (q (q (q (w 0x3c9e08682cb061d 0x3c1a794c0911495 0x1de2795c4fd0d8a 0x69442247798e82) (w 0x19a4a6c94d0fc6 0x1a741dd4f2d808e 0x1634285815e9e5f 0x3cce583858e9e63)) (q (w 0x3ac15c867b05ed 0x1f4c0b283430dce 0x3ae1b4871b0eae 0x26561b081a31329) (w 0x30123afc24f0ebd 0x11c6b44c0589da 0x286631b8a189ad3 0x36b24a6c94d1c71))) (q (q (w 0x11cc71a4dad86f2 0x38e610f8d8c9c6b 0x3202746c1191d19 0xfb438a4c8187da) (w 0x3c962898f248e2b 0x3262515c3b91455 0xc6f24c99800a 0x379e0018de69bcb)) (q (w 0x39ba16fc1a305bd 0x7247914e6f8392 0x2ca60018b289e47 0x48a4b1c3b512c5) (w 0x33ca08fc11f000a 0x1b6c6fc41238a26 0x2ca60d68b289bf3 0x3c7a6ebc09d1bad)))) (q (q (q (w 0x4ac0654f1f95a2 0x3cd6124861e8197 0x1f637f871300f9 0x325a37fc01d1895) (w 0xdbc53e471383c6 0x3cde01181209897 0x3aba79cc0230319 0x1c1be80ef0276)) (q (w 0x3cee78e81ce9d5f 0x39362a0812b1c99 0xe9a609c0031825 0x16c46d94f3d8676) (w 0xdfc1d34f3f804e 0x3d0e0e78f41864e 0x3d1645984630ff5 0x3d1e3f084631049))) (q (q (w 0x14c7a4c249045d 0x3c447a44f4b8bf6 0xc9c1d34f4d84e6 0x2fda7a8c1cf1e9f) (w 0x3ac476d4f53961a 0x2d427abcb451eab 0x16fc6204b51821a 0x180c13a4c41839e)) (q (w 0x2bf470f8b1e9eb3 0x3d6e1c08e9c9c3f 0x3d7616a800503d9 0x19e27afc2e5061d) (w 0x16f27b0c67b092a 0xf5c27c4f63889a 0x3d962c0884487af 0x3d9e0f281d914a5))))))))) (q (q (q (q (q (q (q (q (w 0x6f27b4c01d0625 0xca45df4f6b815e 0x3db609d8d44977f 0xc527b7c1e51d9d) (w 0x3dce0868f71859e 0x1bf27bacf2107b1 0x32d40e74f7780a6 0x3dee7b783129ef3)) (q (w 0x11541de83fb1b55 0x3dfe0278b429efb 0x17727c0c5ff0b3d 0x1f8a7c1c5b718e2) (w 0x73a7c2c8450372 0x31ec6a24f8796a2 0x4f40c54f89821a 0x163457c858e9f17))) (q (q (w 0x19f46b24f8d9662 0x12342c44f8f86d2 0x3e461db83b90992 0x36ba5cbc1a9172d) (w 0x10c5944f938352 0x385c0f180089653 0x36665318d989f2b 0x254a7cbc2f30d7d)) (q (w 0x25400449538116 0x3e6e04d8aa09f33 0x3e7635f82e9061d 0xc2a7cfc3691569) (w 0x16f27d0c1e30226 0x43463d4e5d9cba 0xc20886fc98f7 0x2a7c63d89ea9f47)))) (q (q (q (w 0x4340c74c7b9f2a 0x3e9e368859a9f4b 0x230a7d4c679102d 0x299c28d4fab8cfa) (w 0x39743278afc9f5b 0x10e456d4faf8b6e 0x116c3ce4fb18ca2 0x3ed634b86789f67)) (q (w 0x1aca7dbc13d0381 0x132c27a47c58f8a 0x3eee10f82729f73 0x264e62189930dcd) (w 0x2fda1fbc3f7005d 0x23c05e4fbd8a1a 0x3f061538ef49f7f 0x1c06e8e9f06b1))) (q (q (w 0x2b5e1568ad69d3f 0x4727e1c565160d 0x7f46434fc5804a 0x357c1d44cdd99ba) (w 0x73c74e8ea49f8f 0x336e1498cda9f93 0x23c27e5c4cb0d49 0x233a7e6c8f50cfa)) (q (w 0x36e27e7c8350a8e 0x19f443a4fd183b2 0x17641f78d049fa7 0x349604d8d249a0b) (w 0x1b027eac02708ad 0xa8c13a4bd797ae 0xde416183589faf 0xdd40a183589fb3))))) (q (q (q (q (w 0x3f7601283129fb7 0x8c0ef8ccd061d 0x3f7e288811c83bf 0x32fa7f0c4ef0239) (w 0xf9c57c4cbf803a 0x211257cc4f509f6 0x3a347864fe38b12 0x2b961de8ae49d1b)) (q (w 0x1b12786c01f1ed1 0x1a927b4c3ef07da 0x9e27f2c2cd0586 0x51c7ec4fe783c6) (w 0xd6406e830e9fb3 0x3c340044fe98596 0x3fb6088830e9fd7 0xc4a7f7c1e50619))) (q (q (w 0x2ad2667c30f199e 0x358c77f47b18f62 0x36da7f9c5d31fe3 0x35843624ff58532) (w 0xccc2e78ff78d7e 0x3fee1128ff49ff3 0x378a7fec3330d7d 0x14c7d74fff822e)) (q (w 0x2745188277154e 0x167c64c81e51cba 0x400615e82fc9f5f 0x3a5635f8ffd1d29) (w 0x27f27fecd2f0011 0x288a4fec62b0c52 0xab41d34a23813a 0x4016162830ca007)))) (q (q (q (w 0x401e31a863111bd 0x49c41450099002 0x40360be894b2017 0x403e442862d1105) (w 0x1afc2e386cb2011 0x18c4409501193da 0x40562e38c94a027 0xa9c8018cc32021)) (q (w 0x25fe4bf9003874e 0x174c35f86f70f09 0x1afa37bc97f2006 0x1bcc32946918d22) (w 0x400e09a900a92ff 0x162a6aacd550ded 0x174435d900b9342 0x1bdc1ce839f0ca6))) (q (q (w 0x174435d8bbca023 0x160c32850178d6e 0x162a80cc6bd0df2 0x1ae437686530746) (w 0x1bdc80890172032 0x39e41d18590a023 0x1af434c86f51656 0x1bdc8088615161a)) (q (w 0x26841cf85908deb 0x1adc2e88649177a 0x404430a8b0d0dea 0x2e3c37b46f58dee) (w 0x122c04e81bc977b 0x7bc77c8277015e 0x7bc7885011800a 0x84413950178012)))))) (q (q (q (q (q (w 0x3114332501983a2 0xaf42ca812b0a52 0x204c3fe880b0932 0x2e7c40b880d1006) (w 0x405c77c83bb0992 0x10bc29c8c5f1022 0xeac80888050caa 0x1b2c3668801085e)) (q (w 0x171c35d86cf0df2 0x194c62f86550d6e 0x1bd437b8333065a 0x2ef41c186c9054e) (w 0x41440545959aaa 0x1bde31a88108deb 0x3116438862d10dd 0xa9c32985c70ded))) (q (q (w 0x16562ca8d55177a 0xa9c5dec2ef039d 0x35563c286530df2 0x20042cf8c95200d) (w 0x6843ef50119ce6 0x5c402180648343 0xa84808501782ee 0x35044345011840a)) (q (w 0x21bc2da8ce7077a 0x21ac317862d10ce 0x1e6c3a98e0110e2 0x20142c087910ef6) (w 0x167c40b8191062e 0x2024673881090d3 0x167c409862f0c5a 0x37360018dcca037)))) (q (q (q (w 0x744434901b1e0d 0x406e31788a690d3 0x37340f7901d99ce 0x9d280fc4fd1e0e) (w 0x4086001801f045e 0x40741de8d41116d 0x407c81081ef0b6a 0x21b470087510f02)) (q (w 0x220446a88d9118a 0x3b4c7a681d110d2 0xc5c2cf89f31d3a 0x4ac09a881c90d3) (w 0x40763178808916f 0x208280fc62f1149 0x407440950238252 0x1bd637a8802a04b))) (q (q (w 0x116c43484772049 0x185c80886570756 0x1b3c36585951aaa 0x25fa434c6c90d9a) (w 0xa9c74e4d55873a 0x355443486f10ca6 0x404464a9008a023 0x1bc43c286530542)) (q (w 0x1b2c2cf8d5510d2 0x25fc1d348698d92 0xdfc1d4486990d2 0x355603887de92ff) (w 0x2004808c6cb2025 0x21a643490278542 0x2212814c63111d9 0x11ec32b502b8c62))))) (q (q (q (q (w 0x40be08282fea05b 0x1a9a818c1ad0755 0x740c4503389a2 0xa0e1418398a06b) (w 0xd041a1803b0431 0x40e6196830ca06f 0xbfa81dc7871885 0x1d5c385834504c6)) (q (w 0x37f281ec7230e4a 0x1d243de4dfd8932 0xb0616d82c10d16 0xb6e02580411c61) (w 0xa1642e82851135 0x1a2e31b86311155 0x264a3a4c29f0755 0x3e5242ec36f0a8e))) (q (q (w 0x3f5a4c9cf291e4e 0x7345874e318116 0x57c04c83c8961f 0x40fe29c81729e4f) (w 0x9da820cad11001 0x1c40be41db83b6 0x6c40c55043826a 0x1ea63d4860ca08b)) (q (w 0x1dca5d2c36b1749 0x2e4a2a4c54b0a92 0x196c7894b938a12 0x2f360f38bcca08f) (w 0x3e0a824c01103ad 0x1c22825c5b71e3a 0x29aa18dc3210636 0x22c0c54a6b8112)))) (q (q (q (w 0x413e1138274a09b 0x9d2525c0811495 0x392c3305051812a 0x414e7058e5c9c97) (w 0x2a9a383c7070a91 0x78c13b50558136 0x4f459650578136 0x416e2078d6ca0b3)) (q (w 0x20c82ec40f08a9 0x418609886faa0bf 0x1afa831c40d1755 0x77477850658b8e) (w 0x1cae39587a69de3 0x1e9e76c824914e5 0x3442833cab10ca9 0x11e42c7506992c6))) (q (q (w 0x41b614e81cea0d7 0x163c2c5856108fd 0x41c62a78d10a0df 0x17a637485e90a55) (w 0x9da60ecc1d1655 0x11ac4b1507380d6 0x41d623b820892c7 0x60283bc7410431)) (q (w 0x41ee1a290799322 0x41f634a83310d81 0xe6283fc1010df5 0xf7c549508184f6) (w 0xcc26280c70016 0x15f42bf86e70846 0x59c0b2817d02f6 0x1c7438687970fa2))))))) (q (q (q (q (q (q (w 0x15341a1875b0eaa 0x31e2019c369024e 0x27b2063c1350a7e 0x3a02211c2e505c6) (w 0x7c6d944c58b96 0x420e31388b88e3b 0x1a3a842c15f0b11 0x1ccc380468f897a)) (q (w 0x421e31688b88e67 0x42264a5806b04e9 0x39e2845c7a30b2d 0x14542c5508d8ba2) (w 0x134c0bb508f98fa 0x3747098160a123 0x1d843aa8ad4a127 0x23fc6ff8454a12b))) (q (q (w 0x82c7408ed29bff 0x42663ab8ad4a12f 0x195452d84350775 0x4276158902ca137) (w 0x1c04830c12d20c1 0x3ee07d907ea13f 0x41fe5f4909b0b19 0xda46b250a18562)) (q (w 0x429619883a8a147 0x1b9a853cd85039e 0xcec4ba50a98a7e 0x42b6586897ca157) (w 0x57c857cb0d0b1d 0x2c32858c5610aca 0x42ce2c6858f0aca 0x41fe23b907f12e1)))) (q (q (q (w 0x2ac285ac72f0b2d 0x1a3c33250b78d32 0x1cbc3de85970cc2 0x2b72347c7010e12) (w 0x183c32a47bd96b2 0x42ee244858ca173 0x6e429050bd835e 0x4306267909aa17f)) (q (w 0x195a861c4fd0b11 0x186464e50c588ee 0xb6264ec6550cae 0x3461a2834101a2) (w 0x241a16ccb6b04e9 0x17c05f4b6b81f2 0xc347888ec2a18f 0x3b42761c1e51bc6))) (q (q (w 0x425a864cecf05d2 0x8bc1395097853a 0xfcc67250cb9e22 0x1b024eec9dd0d22) (w 0x32d434d85d907e6 0x2f1e1058bc699cb 0x228a866c48715b9 0x121c32b50cf8c6e)) (q (w 0xbac18644878b92 0x155460550d185ca 0x2fa484d858e9817 0x134209509b8b1a) (w 0x43560ec8f12a1a7 0x162a86bcb2b17e9 0x2d2c82150d9961a 0x216c32950db8a7e))))) (q (q (q (q (w 0x171c1508bb690b7 0x19f441b50dd865a 0x237a419c83321bf 0x22ba4a4c94914aa) (w 0x233a52ac8eb0c5e 0x198a870c8fb0a7e 0x108437446638932 0x9f618c827d0ed6)) (q (w 0x9da871c62d11d9 0x9dc40050e58136 0x43a62e98656a1cf 0x1522875c09b1d71) (w 0xe6a876c58108ce 0x2e2c5dc50ef8516 0x2545684b8b820a 0x43ce0388968a1e3))) (q (q (w 0x3b6287ac36f1049 0x18f287bc2530496 0x26c13c50f99696 0x43ce14090f2a1f7) (w 0x22b287ec6251195 0x1fda87fc62f0c4a 0x118623487ed08c2 0x11a631b86351151)) (q (w 0x146a880c5cf0b75 0x1b0435f84cf07e6 0x441629f877ea207 0x86c883c29504e9) (w 0x23a631488e8a213 0x201a885caa91005 0x1bd43ff510d9552 0x204a887c4dd0deb)))) (q (q (q (w 0x18d401e51118c5e 0x2294457853f0c62 0x444e40086371166 0x445614d81d904ed) (w 0xf288bc1fd1929 0x4466475882f0a82 0x22b288dc3bd1a81 0x334288ec6370c56)) (q (w 0xabc2624cd18b7e 0x18d488e81cf1152 0x2392157c6370d16 0x14fc3f750e3a1c6) (w 0x10bc245511f8ff6 0x3bbe7778850a243 0x200a891c7291b7d 0xe6287cc4fd21f2))) (q (q (w 0x1d5c3b0834504ba 0x2092892c7231206 0x309a893c8a50256 0x3c4a894c98b0fa6) (w 0x994555512b83c2 0x4d4892894b04c2 0x171c362426186c6 0x22d4082886a9557)) (q (w 0x1b9c2108c30a25b 0x26c48174c318dc6 0x2eb65d68782a25f 0x2eda863c2a9218d) (w 0x140c88c5131999a 0x152288cc8ed1192 0x140b14ba5974a 0x166452f51338006)))))) (q (q (q (q (q (w 0x3cbc36051359202 0x44de34c86c09e5f 0x31d289cc2031e25 0x3f943604c758b7e) (w 0x44ee5ff859a9fcb 0x44f618f85030d65 0x22c289fc8fd02dd 0x19928a0c867063e)) (q (w 0x29ca8a1c2bd0932 0x23228a2c65304a6 0x1b9a8a3c8ef0a7e 0x4e438251498fb6) (w 0x1a5435f4137826e 0x45360cb8822a297 0x2fd28a7c5411045 0x94c32951518c2a))) (q (q (w 0x4cc200852ca2a7 0x22ac1df88de8803 0x45563878346877f 0x1fb641f90430fd9) (w 0x455e2a0874f1b7d 0x45660cb819b0fc1 0x23ec41a8dbd119d 0x29b28adc88b11da)) (q (w 0x23ec41a884f024e 0x252c4284a6d9116 0x73415a515d911a 0x37143f1515f8396) (w 0x1ec41d4dc5a2b2 0x18a4443515990f6 0x458e0cb8b76a2c3 0x22ea8b2c1931055)))) (q (q (q (w 0x66c86d5119a232 0x459e15383a6a1b7 0x1b9c06484bf0581 0x5943cf8c43184e) (w 0x1c6c3ab8a050fa6 0x1c40c98dbf0e46 0x67440340c986d2 0xb060ce87fe82cb)) (q (w 0x1ffc25fc1970ff9 0x45ae3158814a2d3 0xea41d382b10379 0x202423187dea2db) (w 0xca46a5516f8afe 0x40c61529030a2e3 0x1ff28b9c6371011 0xe0c81841a18342))) (q (q (w 0x45d62a68834a063 0x45de412854d1165 0x16042be853f1e89 0x45ee71d916ea2f3) (w 0x44628bad17511f5 0x6cc75a51198c62 0x6cc1d6517d8556 0x81c6438ff0a2ff)) (q (w 0x321e19581cb03fa 0x46063ef819b0ffd 0x6a41d48f931b05 0x36145f283aaa307) (w 0x25ee195897aa30b 0x433e12c9113219d 0x2024889c6291029 0x46268688f12a30f))))) (q (q (q (q (w 0x5b40b984d701ed 0xc3c0f4811c89af 0x146a8c5cbb7061a 0xa941d2518d8d3a) (w 0x6cc644518f8366 0x18c436b88ee9913 0x464e0d98c56a323 0x465669f89b7120d)) (q (w 0x238c8cbc53f0079 0x13d28ccc8c711ce 0x9c576519b89a2 0x6f28cec31309f6) (w 0xe3c1d483a70556 0x20328cfc1c90396 0x457446851a1a2f6 0x463e1c0918ea2bb))) (q (q (w 0xe9a8d1c5b109f5 0x25728d2c2a722a6 0x148c1dd84f90b62 0x19e28d3cc55054e) (w 0x45fc8cf51a989a2 0x4d4468517f8556 0x10ac32a519f911a 0xac48d5ca33133e)) (q (w 0x30d41d451ad88f6 0x13e28d7d18f0366 0x1740ba51b19a66 0x30060d98c0080bb) (w 0xbc00d83f509f1 0x1fbc09a87e88037 0x46ce0bf817b00e2 0x2bca8dac37d1e9d)))) (q (q (q (w 0x29b447651b78106 0x46e60a4853694db 0x46ee1968f9d1fe1 0x1fb643d87ed1149) (w 0x339a8dec6311175 0x24207899f0c9e 0x38244bc51bf83d2 0x3d3c8de91bf03da)) (q (w 0x167c12c82e5058a 0x2e40268604a37b 0x95c329839f0b5e 0x73c02c82210c26) (w 0x128427d42218562 0x194c24089590776 0x240e786130caa 0x7a4243801b0442))) (q (q (w 0x105200dc2b1064e 0x14da110c59f1be2 0x195c36e82578892 0xa9c1108aed1cee) (w 0x148c26783b9039e 0x39c27d84f507ce 0xc54002800701c6 0x16c432b4221992e)) (q (w 0x148e31588bc882b 0x46c2841d0831179 0x10443a151b1879a 0x320c82d899e8e87) (w 0x34cc498892f17e2 0x416e7c183cd19ce 0x46fe476862511e5 0x2bc25ffcbff192d)))))))) (q (q (q (q (q (q (q (w 0x3f5664b8e091faa 0x44c2895c1cb2255 0x3c6a898c32d1f82 0xab41d381cb03c2) (w 0x72c7f951c18656 0x132c6284ff38656 0x13e28e1c3cd17e2 0xe0c8b351c5879a)) (q (w 0x1be43258868a2cf 0x471e1bf8f4f05d2 0x1ec8ac81351149 0x13ea03dc17f02f6) (w 0xe9a633c4f518ce 0x45661868bb703fa 0x39c3378fbd0969 0x39fe73f887e8cdf))) (q (q (w 0x3ee65668fb90d45 0xab47dec5cb14e5 0x10ac53b51c98392 0x37c28e6c6552397) (w 0x3fcc89851cf9702 0x474e3689012a3a3 0x2cfe01284ef167d 0x47560e7837d22d1)) (q (w 0x47528ebc6251029 0x92c2bb87df22fe 0x45fe0c883a9075a 0x1e4c3fe870f2251) (w 0x15f4644879b0f22 0x14fc86d917f0fbe 0x201440d8817101a 0x44a68b586d723a6)))) (q (q (q (w 0x23b43fa8f8f105d 0x18c48c8888511d6 0x44a689490129f1f 0x15fa8bfc5c71dfd) (w 0x1f4c3c891919862 0x66c82187231206 0x2fc440451d58a7e 0x1ff460f8637092a)) (q (w 0x14248ea87df1912 0x2034783867d0a0e 0x201440d88171032 0x476631d84fd0aee) (w 0x20d446781270191 0x476e47d888b0ff2 0x45fc2ef86d723b1 0x404c8e9912909fa))) (q (q (w 0xbcc6475129a2d6 0x18ac47951d9a2be 0x477e7688f12a3bb 0x3c4a894d1290ded) (w 0x1ffa7aecbb71eba 0x14248ea5129a252 0x1b5c40690db0a0e 0x19f43ff86311026)) (q (w 0x30043ef863b1032 0xcac19381cf100a 0xcb440d91d3102e 0x2ad286dd16b2252) (w 0x195440b845b12de 0x45ac15386130da2 0x15341b486311026 0x206486d84bf0ffa))))) (q (q (q (q (w 0x73c3ff88051036 0x44a4193832d0656 0x241c41444bfa022 0x1b64809496f96ee) (w 0x30040e744bf897e 0x78410385b6a1b7 0x19f42818d64a253 0x238c41687f31172)) (q (w 0xac48b54d6591ce 0x3c340b08e14a3ab 0x7245564e158006 0x2b742f88d56955b) (w 0x45c28d8f6907ce 0x171c83291bb09a2 0x269c22c4f69a2fe 0x22d24d3c4e7077a))) (q (q (w 0x22fc41388c3184e 0x2e6c4d348b590fa 0x115245fc0f9021a 0x136c00480931562) (w 0x2e6c16a866905ce 0x419a4d3c6d7096e 0x3e1c26d82a70c26 0x2d4406c80e70d42)) (q (w 0x22d445f830f134e 0x1c3c3bd898b0fa6 0x433c3cd87910f26 0x3264783851d0afa) (w 0x1b5c2b88a632382 0x1a862bb84bf1ed2 0x13e426380e716e1 0x229245fc3cd16fa)))) (q (q (q (w 0x22bc41288b3184e 0x262c3e9863710f6 0x1e6c3c887930e1e 0x45c18788bf22de) (w 0x460c53181a10d42 0x12fc8e986d72382 0x13bc28d46a18aee 0x33548dd89a789a2)) (q (w 0x45fc2e390651aae 0x3c1c7c74b718b3e 0x12fc8e086dd2306 0x15dc8e986a116e2) (w 0x46f425582d49ed3 0x1a2c26e91c116fa 0x3da408b830f0626 0x474c35084bf0dba))) (q (q (w 0x19bc7ea919c8d43 0x18dc8cc4f69822e 0x1c3c45a90678c6a 0x1f4c3c8898b0f36) (w 0x15dc531857d0f26 0x13f43278f69219f 0x6841d38bf70d7e 0x2d447c982e50cd2)) (q (w 0x9647f98f5d176e 0x177c35091d3097e 0xab47ae4f698dae 0x460e0d48f93075a) (w 0x433e2bb8f07219d 0x3d740f68b511c29 0x2abc86781170626 0x1b5c7b491830342)))))) (q (q (q (q (q (w 0x1a848e984bf04b2 0x15347a34b518bbe 0x2d448034e159e8a 0x115c23046a18d42) (w 0x1b4452f4b5188b6 0x3d1e12c86a11e8b 0x3d127b4c25914bd 0x4f44e650cf84b2)) (q (w 0x460e12c8900939b 0x9640d48c372256 0x46767a386a1097e 0xc4c8dd866f2345) (w 0x232a337c117061e 0x18dc31588f1007a 0x262c3e988b52347 0x1e6c3c887930e1e))) (q (q (w 0x22d62bb8a630afa 0xc3c15c879f1019 0x1e5c2bf8b51030e 0x1b9c3ed87d90e1e) (w 0x1ff440281a106d2 0x19ec8ec8f130b62 0x13f440d8f2b0d82 0x68425f866f116a)) (q (w 0x3d1c8958c370b42 0x15dc53182590d42 0x468c291466fa33a 0xc3c45f911c8a47) (w 0x1b9e35084bf022e 0x19bc3738f070a45 0x15dc2d086d714c6 0x46740d08f470d42)))) (q (q (q (w 0x1a8412c89010bbe 0x148e12c86a114be 0x20c47e690a30fed 0x477431588f5110e) (w 0x1a8603f8df28cdf 0x1b9e00481e91c2d 0x202245ac1130109 0x47541d648bf8c52)) (q (w 0x148e25f8523035a 0x2d4661681170319 0x12fc0d48f6d0011 0x1047ad84d6985b) (w 0x3db4193813d0316 0x19cc7054df38352 0x2ae4368868a9e57 0x37cc61681130352))) (q (q (w 0xeea616c4bf0a46 0x195c3388b5909b6 0x16fc33d85b712ba 0x24348ad86b30d62) (w 0x15f43cd87950e1e 0xc5c3698a630ae2 0x3c1c1d18c2d0342 0x148c19685770a3a)) (q (w 0x1b448038df38da2 0x43418380f5219e 0x30b419384bf022e 0x324c4174f478a46) (w 0x18c4649c88511de 0x195c329845b0c0e 0x24348ad86b30b7e 0x15f43cd87950e1e))))) (q (q (q (q (w 0x298c0d08f071eb7 0x16cc8d44fcd8aee 0x342418a84fb18ce 0x3f3400482cf095a) (w 0xcb418b85770da6 0x3d1c29183a3185a 0x24ac18a4fcd8da2 0xcac12c8fcd03da)) (q (w 0x24ae8678f470a46 0xc5c3698a631eb5 0x1b4461683a30342 0x148c19685771e0e) (w 0x3f3631b88249eb7 0x3f3439a86371165 0x469a7e6c7930fa6 0x194c24585af0772))) (q (q (w 0x3f34303865518be 0x24c39850a394c6 0x122c1dc8c66a33b 0xc5432a8c5f0cea) (w 0xcb47e690a30c0e 0x20143698a630746 0x1b4c0e7919d2342 0xcac19384bf0aee)) (q (w 0x3d1c2918c2d0342 0x13e2851cf5b1256 0x181c32c8961122a 0x2bb48d08fcd093e) (w 0x15dc5318e770342 0x1e6c10a9154922b 0x494303857f1926 0x195c4aa8a5308b6)))) (q (q (q (w 0xe8c0d089150126 0xcac73b84bf0da2 0x3d1c12c8b250572 0x3d6c85186d314c6) (w 0x15dc291832d1256 0x8568678805185a 0x3d46f986751835 0x148c1938c2d000a)) (q (w 0x85408981e9062a 0x401a07ad0cf097e 0x3d607a82158da2 0x19d615391530755) (w 0x245635985bf039e 0x1e54387890d22b6 0x298c783857d0f36 0x14051492b8aee))) (q (q (w 0x63402481611a62 0x1b4c49581170312 0xc5c25f82590da2 0x684195832d064e) (w 0x433c07a8523185a 0x28c698800881eb 0x7b4733492b8092 0x3d410a4961800a)) (q (w 0x2434359915a81eb 0x15ec3cd87950e1e 0x94c2df865508b6 0x36144ba8a630cea) (w 0x315c18b85771e0e 0x256433a42158562 0x12b473381cf09f6 0x1b4c10a811716a2))))))) (q (q (q (q (q (q (w 0xcac19683270da2 0x12fc07a81ad0a46 0x30b60a78d44842b 0x4340c6808d230d) (w 0x6b445a80091927 0x85610a84bf01ea 0x2e405f83f1005d 0x10c74e82a50173)) (q (w 0xcac10a807f0316 0x3d40d688b50a46 0x30ac05c40f5897e 0x2403f818b0086) (w 0xfc636b8f8e842b 0x20d447b8c27119d 0x1aca47bc88b11f6 0x1f4c48688f71882))) (q (q (w 0x1e4c3ca870f1316 0x1b742be879b0f22 0x15dc78383f114c6 0x6a41d1832b064e) (w 0xcb407a8191097e 0x28a615c523062e 0x2be45be8537009a 0x73a051c3b9093a)) (q (w 0x26a40c780a3234e 0x326436b859f0442 0x309c40b40a3822e 0x206c3fe8805101a) (w 0x1e4c387898b0fa6 0x116c2bf879b0f22 0x298c0e786130caa 0x30ac05186dd0aee)))) (q (q (q (w 0xcb4193857704b2 0x148c1d181910656 0x28e25f80f50352 0x30ae2bb8f070cdd) (w 0x28c12c86d714bd 0x37ce3c891a09883 0x12546b583cd1316 0x201440684f509f2)) (q (w 0x298c33784fd0ffa 0x28c61581171882 0x64425f81a90aee 0x28e291832d01ea) (w 0xc9c5298b8d200e 0xcb405183a30656 0x96405189010a46 0x28761c08a1c8147))) (q (q (w 0x2e3619583272309 0x1f4c486891511ed 0x1e4c3ca870f1316 0x298c2be879b0f22) (w 0xc9c2bb8f0707e2 0x3d40d080a30656 0xfc62918317065a 0x45c0c4892b0319)) (q (w 0x148c5c683f0922b 0x28c07a8c99122a 0x135a615c259097e 0x4f40c580411b06) (w 0x30ac3378f6d0012 0x96464c89151e0e 0xcb419384bf0aee 0x28c07a85230656))))) (q (q (q (q (w 0x148c0518b8c8cdf 0x38240c643f187e2 0x24024b0c11712c2 0x28c337896107e2) (w 0x148c19584bf04b2 0x2348b940a381ea 0x2e344ba82510172 0x315c45a85230656)) (q (w 0x28c15884bf035a 0x3d40d68c9281eb 0x22d410a84bf0146 0xc9c19580a3035a) (w 0x2dc2051c523097e 0x3d619691d10db2 0x63a10ac6372231 0xd540c742518126))) (q (q (w 0xd560f48e0b062a 0x168407a81910429 0x1b6c12c86d50db2 0x12fc0d485770146) (w 0x148e7018cce87e3 0x23b44758a6911dd 0x15f43ca890d0c62 0x13e41e6868a8cdf)) (q (w 0x148c18b866f09fa 0x1b6c53183f1022e 0x3d40d481910db2 0x15dc05184bf0daa) (w 0x8341fb40f584b2 0xfc63648d1e841b 0x443a142c2590509 0x69c82c43f785f2)))) (q (q (q (w 0x19be1948f9c8a47 0x3aba45ac0df1d3d 0x72c7fc4a69839a 0x2e362e990dc96e3) (w 0x3d7a615c5951fe5 0x131c7c84c4185d6 0x347e1db908c9927 0xca6c1c19921e5)) (q (w 0xcb47f84033832e 0x3a7e1db8f269c07 0x2cca757c1a91711 0x6a45344b338362) (w 0x32de1f68cb694d3 0x455a11dc1a30475 0x47047394f27832e 0x47047e386d51872))) (q (q (w 0x28c07a8c390daa 0x6241aa8bf881eb 0x401a1aac1171bde 0x38542be4e738db2) (w 0xedc2484e158b02 0x28c07a8e728923 0xeb41b887d481eb 0x30e474e8c390752)) (q (w 0x96407a8a5e8fab 0x323a051c0a30db2 0x321c0e740f59abe 0x846e94c8786e2) (w 0x15043f046ff8dfe 0x4ac6bf4d5f8fde 0x85631a82149aff 0x19526e9c6cb0145)))))) (q (q (q (q (q (w 0x1b3410a4e9d8c2e 0x6a40c880a31ba6 0x374c7b44215897e 0x28c10a89811ba7) (w 0x8542ca8a5e842b 0x3d3a10ac2590146 0x8524c0c37f22be 0x3c0a10ac0a30d96)) (q (w 0xc9c4bf4f038556 0x287c4bd81ce92ff 0x40c478181ce9e8f 0x28c36482149eb7) (w 0x39c5be8e98842b 0x3a6616a800701c6 0x44e27afc6cb1ed1 0x3e3e73b81cb0656))) (q (q (w 0x374c36486cf10d2 0x28c10a84bf022e 0x3a6c2b784f89f23 0x3e1c0e791c712b2) (w 0x45c18791670626 0x1b248e086cd0352 0x39d427d456f90d2 0x3a6418a895909f2)) (q (w 0x3264703856f064e 0x1b3c7c886c910d2 0x28c2bb82591ba6 0x12fc0d68215022e) (w 0x7f43778c8e8adf 0x1474c8ecf1eba 0xc4c18786cf05aa 0x16544c08117065a)))) (q (q (q (w 0x9642b786c9035a 0x15be25f82150146 0x2584704832b1f11 0x24aa4b0c117031a) (w 0x1b3c4b08c991eb6 0x45c0c4818d12fe 0x1247c48fea9257 0x258608b8189031a)) (q (w 0x8542b786c91255 0x28e12c84bf0146 0xd0210ac633114d 0x1ecc2f344bf8472) (w 0x28c407456f940a 0x24ae33e881a8bcf 0x203424c8c1f1035 0x1b6436b88050ffa))) (q (q (w 0x16f2495c92b2026 0x205a4c0cb810bfa 0x3984406492b9256 0x24ae495880a9ba7) (w 0x2062703c6d711ed 0x3a662f381b71256 0x3a6e12c86d110ad 0x3a6680891d31d31)) (q (w 0x231c064c5470191 0x474436b8a591106 0x1fcc416884711ce 0xbe412c8901200e) (w 0x45fa7adc6350d52 0x212c7c3c5c71b3e 0x20c406488ca9f23 0x390447a87f7110e))))) (q (q (q (q (w 0x1b6436b8f911f0e 0xbe43158f5b2026 0x3a640dc81b70d52 0x297a7adc5e70362) (w 0x3d6c2ca8f878d96 0x3227adce9904b2 0x1fd444288c9024e 0x1b4c4778849105e)) (q (w 0x1aa417c86310da2 0x3d6c36a81b9036e 0x1b2474c85e70362 0x3e2437340c99eb6) (w 0x3a6661c8fc88dcf 0x30da7adc1131571 0x374c3fe4f91a256 0x206c6e9c67d100a))) (q (q (w 0x3f1e09588369f3b 0xea41d5832717c9 0x14da7e6c97b1f93 0xb2c7ed4feb898e) (w 0x1584848858a9fb7 0x3fce36c8a5e9fe3 0x24aa5bccb790ffd 0x45ac064897b1b0a)) (q (w 0x3248b58fcd1032 0x321e1258c869257 0x28c7e6c62b11ad 0x72c1038e029ff3) (w 0x41668d7838ea023 0x10dc51580a50175 0x1c7a9847f16ae 0x145435f820d2316)))) (q (q (q (w 0x2cea052c32d0d82 0x3e24004847f1652 0x16c42e68515014a 0x2edc35f86c103d2) (w 0x416417282f321a2 0x92c12c8ff9186e 0xeb48088d01190e 0x29649580c9065a)) (q (w 0xb941798b8d0d7d 0x171c7ae420d865a 0x4044052820d1c06 0xcb468083ad190e) (w 0x29606482591256 0x2944bf8f471ebe 0x32459b40a58192 0x163c6a48f8c9257))) (q (q (w 0x433c0524b299662 0x3244958fc9166f 0x256486881ce9257 0x43045b48a270496) (w 0x25c423b858d17d2 0x3a6c803868b1dae 0x24ac59b86d112f6 0x32605280c90146)) (q (w 0x29606486c90149 0x326416812b118d 0x2002495c5530b19 0x61c08e4b378532) (w 0xd241388f0d1677 0x3c4c18683130596 0xe9c0e5880103b2 0x2cde19580a5166e)))))))))) (q (q (q (q (q (q (w 0x239210ac21511a5 0x278a5abc8f30c4e 0x189c46949e383b2 0x7947c14d4991ae) (w 0x2cdc2cf89491c07 0x46627a3c0a51002 0x64440a86290c4e 0x3d7e6a490831e0e)) (q (w 0x21f643e85031101 0x22b27e4ce571055 0x1f963f288e10c66 0x3d1c2ef86d71ebd) (w 0x2386394900c915b 0x378c78690051675 0x9cc14983a3039e 0x7947c185ff1462))) (q (q (w 0x2944008f47115a 0x415f48ad966e 0xafe31388108003 0x380c4004b3b902a) (w 0x4727afc59f1e8f 0x378c1868f0d01be 0x17fc51882730746 0x3d7c40081e51c06)) (q (w 0x29445681b11676 0x434478d48ad966e 0x1b5c6e94b3783ca 0x206440588171036) (w 0x20026e9c9491b72 0x6141ac4f5f9d86 0x92413982750606 0xa841938a53039e)))) (q (q (q (w 0x200482ccad713da 0x298c3e28214a107 0x2bc32b86db0b7e 0xc9c0e79109011e) (w 0x6f48b682a1062e 0x64405290831002 0x438c78388ad15ae 0x3f6c5a18358a107)) (q (w 0x184c13990830606 0xc9c52981cf0492 0x2b5c40089ed0542 0x2202841c0a5115a) (w 0x1b9470a882b06d2 0x1f0c3e487d30f2e 0x239a846c67d0d62 0x4234848c8ef0c5a))) (q (q (w 0x6b472d90e314aa 0x396e78381910352 0x5f4404863314b1 0x1acc51c87cb0e52) (w 0x195c2df90e31e0e 0x6440de808f015e 0x212252cc06b0542 0x35d48764ecb9d96)) (q (w 0x2014081880f0fbe 0x1e5c0bf817d0dc6 0x1f0c3e487290fa6 0x238a846c6b10f96) (w 0x4232475c8eb0c5a 0x421c45d508d8cfa 0x23ac848908d1177 0x29640d988191d96))))) (q (q (q (q (w 0x9cc13a806b1cb6 0x73c30382490c26 0xa8418b832714a6 0x644841880113da) (w 0x2944568f0715ae 0x16f42268e5c94b3 0x9247c08e0b0caa 0xc9c1398277039e)) (q (w 0x20044f681e50542 0x22b40528ad714b2 0x396e0ec8f1a94b3 0xe7c05288011b72) (w 0x1cd278dca5906e2 0x21ec41291770fa6 0x359470a86330f26 0x420e31988b29c2b))) (q (q (w 0x359610a8d651c2a 0x29440085fb1c3e 0x2746b24e158c0e 0x2944008e1504ea) (w 0x45d44b64d658c0e 0x35924b6c8db11f6 0x29440081ad1f42 0x25b60c8860712da)) (q (w 0x1f6c394817f1469 0x94c868838e9acb 0x387e31988109c2b 0x17ec37e8fa19012) (w 0x23c7d0508784ea 0x38540f181bd210e 0xe3c2118a7912da 0xe841ad8a5304a6)))) (q (q (q (w 0x2abc78380a51002 0x22b452c839f1e36 0xe0472d81ce92db 0x200459b896d06fa) (w 0x25b652c839f014a 0x3b7c59089590cad 0xd6402480a1082e 0x78c18186db0c32)) (q (w 0x9cc13a86d91ece 0x27b47a781cf0436 0x6e40d881b715ae 0x3b7c3cc4a598542) (w 0x3b0410780a11642 0x3c442ea83490616 0x76452b8a7304e6 0xdcc6dc8b3713c6))) (q (q (w 0x6c40db8a59073e 0x382a107c2a10372 0x87c0508dcf0b3e 0x9dc7888a450492) (w 0x14c476d430b84e6 0x25641db8a5b1642 0xd2676f86570f3a 0xdce409862d1021)) (q (w 0xc2c7b381e50c26 0x6e456b8f4f039e 0x2940d888010542 0x195a185c8ad12da) (w 0x2845908edf1c5e 0x9dc78885fb1e1a 0x296c7aa45d584e6 0x25642ed8b45076e)))))) (q (q (q (q (q (w 0x20ca2fdcedf0cae 0x233437486e50a8e 0x18cc3f948338dca 0x18cc40448cd80e6) (w 0x17542fd8fa093c7 0x2abc529825314f2 0x83c185839f166e 0x6c40dc88010542)) (q (w 0x294456896d036e 0xc2e19383a8841f 0xa4c14c81cf1452 0x1fc48b288448bab) (w 0xa646e948ad9b8a 0x20042ea8b4f0752 0xea46c2820f014a 0x2944008299169e))) (q (q (w 0x2547d1496d841e 0x7947c08272966f 0xeb41958b3b1c06 0x83c052880112da) (w 0x2d1659381ce92db 0x2d3e4bd88010542 0xa9c1d58f171001 0x294107896d169e)) (q (w 0x25b63688948841f 0x371646e85031185 0x204a6e9c53f0af9 0x3c5e40a8e158c4a) (w 0x26fa78dc20f0da2 0x3d560e789bf8702 0xeac723cf111c8d 0x29e2843c5d503ca)))) (q (q (q (w 0xa844f68aaf1dfa 0x423610190ca9dfb 0x20ba851ca7314f2 0x852867c82d0c5a) (w 0x40342be8ecb013a 0x1f6c3ec87290f2e 0x1ac7838a630e6a 0x232286ed0cf2122)) (q (w 0x1f6a876c8c70c5a 0x6c439a8ecb11c2 0x1ac86790dd0a8e 0x238687681912122) (w 0x14a446985450b81 0x19e422d84950b02 0x16fc33d86870cae 0xd961b286b30d62))) (q (q (w 0x1e441b28dd311b5 0x240c50287d3121a 0x252c09a87230e4a 0x6a40db8ecb1e0e) (w 0xc0c80790ed11c2 0xeac4f68191062e 0x9d403582532122 0x373c30382491e9a)) (q (w 0xa8436990a30462 0x2942cd86d51002 0xd961078f1b0da2 0x1a1e54f8f711595) (w 0x9dc7608f2b0629 0x2202470c2a103ca 0x3d923e2c88b0f8a 0x1f24394879702fe))))) (q (q (q (q (w 0x31c47d4f2b8f96 0x1acc46d88cf109e 0x5d429c87c51e56 0x3c1c07880f901ba) (w 0x29147718ab1062a 0x238400480a1059e 0xeac0c880af0d0e 0x116c18b8245048e)) (q (w 0x3b0c117806b0b7e 0x3c4413b86530caa 0xa840f28f4d04e6 0xd9436986d51002) (w 0x83c78d86d1014a 0x3bf41c090a2841f 0x1b5440082a113da 0x1c43fa42478da2))) (q (q (w 0x1f161618f1486cb 0x231a6c7ca4d1b1d 0x8441a24f158a7e 0x9ac22a4f1b84ea) (w 0x179c4004f2b9d92 0x23d431388e69ecb 0x43560e590d49ee3 0x43761c08293074d)) (q (w 0x3a1a146c53f0519 0x311e5838565188e 0x37c48d8820320b5 0x44a47614e8799ce) (w 0x167c7f98e030656 0x200282dcb3b0db2 0xcac89550f38c56 0xda44c88342a21f)))) (q (w 0x21ec412912716ee 0x25431489d71166 0x3c3407c8bed0572 0xe8c7ff8de3061a) (w 0x17fc36b8a3104e6 0x43cc0f28e030b3e 0x416c8878191041e 0x11199676))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(12,13423141001),(13,2765620475870267199402109450976707700910637201),(21,954875282531164297),(25,4612122900030191558685),(30,19109802627395240610011181250073182240),(46,66497856833785376934101131),(58,927828394320977935),(61,5801308950768048777592174132060182),(62,23575750664013640577925126),(66,720663361621205127),(67,792729752825897095),(81,106115153797167),(82,1117010368285564975),(92,53198934889708114599313542),(99,309514329630138465305336471574),(100,8486484144393913065499),(101,874013476387037888069861900317),(104,6368958884011645846577117779017768),(107,8117414157133615882380),(117,69289822828910869351608530264234631194),(118,386576056749472643801173466243810168381466),(122,75262753556496865457176744),(125,1751930493697449994),(133,3173083187703512645638),(143,117659959279767),(145,9187568539678377894089),(155,1824007880823758854),(174,981886983952629915),(175,123709286916303),(178,105559626096671),(180,623989789920938291659305222299),(208,85771571437601),(227,222104838832168),(237,792729753027199111),(239,6899911046515666509959),(256,1058442130840871051),(260,1121528813870252208),(262,75264524470952838343073969),(263,1135043459902087351),(266,126458871267424),(272,188591443229079287221924242608455089961205555034112150),(285,4612122915974116999197),(291,623996742166850879347819479086),(296,932332544376094859),(299,66499000698579723998519450),(304,37782289463144991374442527),(318,4237311744192104740624806865147942091033550895),(319,1058459725644292241),(321,11806425149670160719904),(322,1080969473349263407),(324,1842034374364004401),(326,37783396492999085485940824),(328,33851841631294956146851856),(343,9334980341787861852207),(351,1884273),(352,86867928686625),(360,7121280982050149761170),(364,6641620596288398672011),(365,71333560143779537324466315),(367,4612122915974116933661),(368,114859759342597481028821024),(389,869298094457921696),(397,1842038771873669164),(411,136352328261814),(413,136351858475181),(420,188591443217919386051791439185608190257341412043636892),(426,69823804979442888060698783),(434,8633724803119682150415),(441,1917158),(471,8892199941622528737425),(472,1121515068766748853),(473,216059672625224),(479,6937163509908092047330395982331991),(481,972895730972352647),(484,936862535436583047),(491,69521204589668203077222534),(501,1544788004408262688),(504,133606837706953),(507,86867257516055),(512,12765628834200420605963),(522,8892371089404491858087),(529,1085473625216540847),(560,1080977169931051089),(564,15436726319),(567,116562259992721),(575,123709286916241),(579,1085494517279621265),(583,1080987069898670224),(584,1008923428546789520),(607,11585046203638290464813),(609,309514329630138468605683433504),(610,9335137998015349260457),(619,56826155070416369027793036),(629,977399330801049742),(652,1117015867454570701),(654,136354476007638),(656,1013430876330262673),(657,87421711687819),(676,1837537373954220104),(684,121510733349021),(695,1032479775976032704315389599826),(696,1135030266232520860),(697,12987016787981636993041),(714,139104932995265),(736,36573880323514957748928556),(738,14462751814677760114728),(746,8523265057399088996512),(755,123158255820847),(756,7708172341677700124820318760296474),(765,23021416408437591208649791652774731152163349971100),(796,14462751815227515977774),(798,10551929453568162258958),(802,931027628072796158036596424736),(817,13651113095329869389874),(820,134702658117778),(823,1121523862846480534),(826,1085495066498539680),(831,13872496542212319518776),(835,601711703625623151040133324938),(837,15705161775),(838,37481017459623294560436276),(839,61479310120983581885907971940762877992),(840,1139547611231748280),(848,986376289995858059),(851,1135043461982617785),(865,1121530461661241528),(883,8523224525001301680266),(890,117659959279639),(891,1884207),(893,213856219643910),(894,8486466158039661658246),(895,73148055835457595490033799),(896,213308745809960),(897,162183602864200),(898,222652312666118),(899,37782510950181810334679046),(900,224853617901608),(901,3449143),(902,3514655),(903,3547451),(904,37782916774058281973399612),(905,73146875099735434166681735),(906,9335137988668561154249),(907,3186967),(908,9335174030111171870889),(909,3416349),(910,1049465169229701263),(911,869290946491195534),(912,3121439),(915,9150593972441799458873),(916,3547423),(917,33853944816841031007174696),(918,9335174029561080512725),(919,3187043),(920,1040449725315334286),(921,162181455118376),(922,14020088505352482938909),(923,3219811),(925,36574286156395326617550880),(926,32038452888361113923944458),(928,3350827),(929,1058459725174284427),(930,34456378341592113233592338),(931,12987052816778589241376),(932,869298093920878737),(933,2892087),(935,1292586425543950368),(937,3547447),(938,3383611),(939,3416379),(942,1711498158918041660),(943,130307833077937),(948,3547457),(949,222656742391880),(950,195168951697480),(951,64685206127272410331078795),(952,1022601344229814078840305811543),(953,224306009833544),(954,134704336044232),(955,32039633624114613744893962),(956,2711851),(957,3383639),(959,284755528881373903497283764246),(960,3514711),(962,1085497268139204777),(963,2842911),(965,3514715),(967,103915929821352),(971,3514721),(972,623996742093032377856596467912),(974,623996742093032377856596476104),(975,11585118278274758623261),(978,33853797224871843798024232),(979,623997044324487282614945054891),(980,14905473674646081077292),(982,837771247530205330),(983,103915929870504),(984,13688047119174080364604),(985,3416435),(986,3449203),(989,824256049930616982),(990,1085497268072161446),(991,11806208973589243494429),(994,6899906540717217251495),(995,70730204160228680669446282),(998,1085489020191482032),(999,1035943925054292115),(1001,3416445),(1002,1085473625619226784),(1006,3383667),(1010,16108011726),(1014,5801308950768048777645503533146144),(1049,7707939644315490162489976549113916),(1065,113262583988288),(1067,128657894260832),(1068,1121524965713494062),(1069,76171514199765411257778348),(1070,37783211917454912755327005),(1076,139104396050625),(1086,8265105217604838694970),(1110,1008893188419747873),(1114,6936818040514165268627),(1115,711654509138894875),(1117,128658297241686),(1119,1687665),(1126,1035907084434268175),(1136,73451135912669879444299911),(1140,131957099675727),(1141,133056612319346),(1147,63145348291008883589427106915930046584),(1150,14832836817),(1151,113813011112078),(1152,16108011694),(1153,3383583),(1154,2629919),(1155,10551947470165694996502),(1156,932357836364963985),(1157,1292568830941724704),(1158,3449209),(1159,3088705),(1160,36574286156377732283760672),(1161,8264979067335235330075),(1162,571993284664942018605995917446),(1163,1094503917571219657),(1164,29319698112917294823981078),(1165,36574286124865180886564896),(1166,83022926962826),(1167,2892063),(1168,3088695),(1169,309517654212968340240143351840),(1170,2892091),(1171,8855473062466563088465),(1172,8855148803293056737310),(1173,1139534415481405600),(1174,100615380738099),(1175,1117024664621293736),(1176,9150666051479267770566),(1177,113809252556943),(1178,111610229284998),(1179,1044962122311065775),(1180,977397681265098894),(1181,954876934080757899),(1182,1058448728514674830),(1183,86441553801713007995387935),(1184,708131022280062442320593084447),(1185,8855139778499468304443),(1186,1966183),(1187,8486322025257252274310),(1188,16108044518),(1189,10551947470165694996494),(1190,1008911880251637793),(1191,8043712770668483002454),(1192,1013423728900579470),(1193,1013406134097330321),(1194,968374535870169230),(1195,11437526296992653131814),(1196,136355079839911),(1197,11806479192865622130736),(1198,132506722082992),(1199,118211527385238),(1200,968375087236645023),(1201,8486515704233438339277),(1202,2629947),(1203,1013416029701980302),(1204,19647258394216945615552526),(1205,842269349062525062),(1206,16309420262),(1207,86446239585456102966550550),(1208,1085491219751624864),(1209,932341340871843994),(1210,9298010295746184970396),(1211,2892097),(1212,968387729405624455),(1213,1085473625350676640),(1214,1085491219751575712),(1215,1139516820879220896),(1216,4766938248028072881661427972292752),(1217,3121473),(1218,309521584070549411513952895005),(1219,707150362641645626),(1220,102814874558598),(1221,3383643),(1222,1589821252104241226),(1223,2842939),(1224,2580767),(1225,6899911046515935010975),(1226,29319845686888028321480733),(1227,87421711769734),(1228,76473708761179823231574216),(1229,1013430327178813600),(1230,1139534415280070816),(1231,1040449725382910154),(1232,139103322218696),(1233,1094495120471548102),(1234,67705712620638843091812430),(1235,9039913521744646299799),(1236,120407194820742),(1237,3383607),(1238,36574286156372784414244886),(1239,309521584070535900715876286496),(1240,2629943),(1241,2810167),(1242,3449175),(1243,2810143),(1244,26599578080260235488083990),(1245,2547999),(1246,1292563332980850710),(1247,869290946961080477),(1248,1139516820342284448),(1249,1040432131183337622),(1250,139103053766856),(1251,9150593984536427307062),(1252,2892119),(1253,1013431426891743432),(1254,932333094467510411),(1255,106114953126063),(1256,9298239983175136059516),(1257,932341891634380959),(1258,213310893555784),(1259,131955221053470),(1260,932341341542989963),(1261,788217906391629963),(1262,76473745663680668939780273),(1263,29319845722916825407553568),(1264,102815008776326),(1265,1687655),(1266,788217356300238987),(1267,842269348257251467),(1268,7084265876919165763648),(1269,932341340804694166),(1270,1085473625686343855),(1271,1794162),(1272,1425515),(1273,1917102),(1274,2580791),(1275,34758831188952051053969430),(1276,986402131471908998),(1277,842273747645841542),(1278,10671480945),(1279,986406526632845459),(1280,8080624277619236593798),(1281,1139543211977187537),(1282,3416411),(1283,2842967),(1284,1544785255830536218),(1285,9298280537558256320614),(1286,1040449725382910094),(1287,9298028305192797995054),(1288,1139547611231748312),(1289,9187528005075795230806),(1290,842259997576028190),(1291,1085494517078286505),(1292,136904835448911),(1293,8301967191003851128991),(1294,1085473624679514269),(1295,1139543209829310624),(1296,9335137974922182459552),(1297,74961997935707891241967775),(1298,62871780463815627174445190),(1299,68009899709672679297040544),(1300,8523265060698026549423),(1301,1013423729370775712),(1302,131957100101662),(1303,1044962120432017583),(1304,1040432130981970062),(1305,70730683825120790760251596),(1306,126457662914590),(1307,8929260079443331440723),(1308,128656686170142),(1309,1134992872366907451),(1310,1058451471387484224),(1311,864793938631483456),(1312,9298212941231439749181),(1313,113262583087151),(1314,8892344067255361183910),(1315,19647110820264355939139598),(1316,1121524414145609758),(1317,842269899086766219),(1318,932347939015483531),(1319,72846340956976084891861126),(1320,972895731307430035),(1321,9150670557827942449320),(1322,133056612122738),(1323,869295345141883022),(1324,5030634336813748461746309226160289),(1325,132505715417264),(1326,72543814295617704243101838),(1327,16108044462),(1328,128657893621807),(1329,1135030266030686301),(1330,1135039063399211180),(1331,1080987070167130256),(1332,7121258451406152687760),(1333,1040445877024596103),(1334,6369300612288459074867893543829551),(1335,11806208971939372072977),(1336,3039553),(1337,9298244509318241452204),(1338,76171219020309195453202601),(1339,8634058125577939419334),(1340,623996742093032377854448730280),(1341,7084382987553988771984),(1342,37783211921949166198521888),(1343,2332704912893443004169322554933270),(1344,3039543),(1345,968361341193633926),(1346,118208171532426),(1347,113808983597127),(1348,37783396497499936803749944),(1349,37783396497499936804012088),(1350,98967926169768),(1351,19647258443769736931311642),(1352,101716906614956),(1353,3099395317538511470598),(1354,9298275992726473170974),(1355,113810124955694),(1356,113811198697502),(1357,9150639008432972570679),(1358,824246153117778054),(1359,100615985488010),(1360,936862532081139847),(1361,13651153631026661179442),(1362,571996609764109550677930729494),(1363,8633913992245169733770),(1364,136343804387383),(1365,1121528813870317752),(1366,623994624701744423106663227548),(1367,76171218835662161023672476),(1368,132505379938511),(1369,85222285721734),(1370,14020088512500852293692),(1371,3121467),(1372,932333094467453063),(1373,1058466322848465038),(1374,96722330575259264627376160),(1375,11806461178466844147744),(1376,96216797241383),(1377,1058448728581857422),(1378,18136064262251954405949466),(1379,7084261359569871495198),(1380,1035925232752582790),(1381,8892118868581690892434),(1382,1117027414004408500),(1383,103915594293390),(1384,96218677321870),(1385,8486322025257252348046),(1386,11585073225236054728730),(1387,1085473625686335657),(1388,1103514961828012178),(1389,9298244509318241714380),(1390,1085497268072218825),(1391,1139543212782157992),(1392,9298248997517256466510),(1393,1085491220020134095),(1394,1040455769877454919),(1395,123708011454494),(1396,932336942758183047),(1397,8302003220902328230038),(1398,8486470663288824971398),(1399,116008879734918),(1400,599232499111764944048062873734),(1401,1040449725315760270),(1402,123709890977992),(1403,7084252354570109820987),(1404,995413729243398294),(1405,995413729243439254),(1406,936862535503962271),(1407,1085485721589465289),(1408,8855301946026721869968),(1409,9150670557827942711496),(1410,134704738697416),(1411,123709622509772),(1412,1013428127752880278),(1413,968389382498336903),(1414,136904298930380),(1415,136352328261805),(1416,1013428127350177942),(1417,121510196502728),(1418,9298280542513307254996),(1419,9187577558973267247304),(1420,5050914267817201515230301978230923),(1421,1058442130840731787),(1422,8670938102376451793047),(1423,932356186829086879),(1424,1085491219147604166),(1425,1035929630799093894),(1426,8486326530506415587462),(1427,106115020226720),(1428,614088989948012807706455433376),(1429,132506252378321),(1430,720663361889640587),(1431,123709555318944),(1432,1117016417008984224),(1433,1013416029701955726),(1434,1013426478418329745),(1435,8671005660219421614219),(1436,123709823721632),(1437,1966310),(1438,963886330949066886),(1439,119310837670039),(1440,101716906573991),(1441,792729753094414482),(1442,869291496649851040),(1443,136905573990569),(1444,118209782145162),(1445,1292586425544015904),(1446,133056142303399),(1447,8892199938872944361518),(1448,7932924198398517723281),(1449,27808651491856696322809878),(1450,309504657042854804172140847118),(1451,136355549855864),(1452,127007620407462),(1453,1121520016703504534),(1454,16926990841650492131688462),(1455,11806479192865420607517),(1456,1135037413930541228),(1457,29319698144468883111936022),(1458,132505110650929),(1459,104576695564619044209549341),(1460,9298244509318241820880),(1461,10552217703737335218207),(1462,8523206506205483950226),(1463,8892375597952793968813),(1464,9298280542513239957673),(1465,26599578080272879938953242),(1466,29319698112917294823981070),(1467,10551803340134145040406),(1468,86871888756769),(1469,62871522110316105037914252),(1470,1040449725517127830),(1471,716158662817693830),(1472,62871780463815627778539664),(1473,114363102093451),(1474,29319845736440270149648410),(1475,32039412254177976394006534),(1476,986376289995956366),(1477,26296202859679909463449626),(1478,75264524651099022461124785),(1479,136902151184556),(1480,1085494518957400233),(1481,12987052816778052313120),(1482,869295894494970001),(1483,1139516820946149533),(1484,9187577559523492823249),(1485,1058459725509836934),(1486,103916399558813),(1487,118761685926023),(1488,113813011087441),(1489,114363102478471),(1490,37782510950181813489213480),(1491,932356183674699911),(1492,1049444827861950624),(1493,1085491219147604103),(1494,1544764912113598486),(1495,8486475169637500305608),(1496,8486466158589753508040),(1497,29319845686869884500393998),(1498,1121520017039089872),(1499,8486331036855090659496),(1500,10551929453568162258970),(1501,130307229155533),(1502,134702590951592),(1503,136901614297260),(1504,950360688727310483),(1505,1121523315976634537),(1506,833264349233897640),(1507,1040455771153162409),(1508,1121523315976364201),(1509,8560329705974331457736),(1510,1040455772629491847),(1511,1121530463808970968),(1512,8671005660219488985293),(1513,71032878418060948539039944),(1514,1080992019110232231),(1515,114857140314817161924935740),(1516,12765561280205473407007),(1517,74961665925842512922607814),(1518,74961665925842512922607766),(1519,75264118786712700272099528),(1520,1121528814004240556),(1521,11437373169657520209951),(1522,1085473625149415592),(1523,106114683740217),(1524,123709354016928),(1525,132506990280809),(1526,98416425255046),(1527,1585381974309797920),(1528,1040450275608510671),(1529,1418702609883824188),(1530,1121528814205984976),(1531,1121530462130938039),(1532,842260551895761030),(1533,4612172457219889520669),(1534,9187573055923462799573),(1535,73148535320217264954949770),(1536,106114483200145),(1537,5050916748228279694518374927663136),(1538,119861331779735),(1539,66498742218955219549765772),(1540,3911169165215450349574),(1541,1013430326641533073),(1542,123708816728209),(1543,36573843362462369216593952),(1544,596758433233301074223644999712),(1545,981886983818403975),(1546,1094475876803010707),(1547,76171514199766513923891408),(1548,828762948696940713),(1549,1040449725516931207),(1550,9187573055923462873297),(1551,4612208486017445355549),(1552,69521130771167260804972683),(1553,4746653365566915466453483746058440),(1554,579425459663930110651060027592),(1555,940939013525403965817992208413),(1556,1292568831210225696),(1557,9187568552321285021865),(1558,986388934446801043),(1559,33853944816845430664527916),(1560,7707625169460437423097580949741640),(1561,13651113095330674655303),(1562,869298643475431581),(1563,72542670448848202592682128),(1564,1085473625619144864),(1565,30830486416546749686562822),(1566,75264524642109967228846280),(1567,118761685434451),(1568,103916131229846),(1569,12765709898993713274909),(1570,128658296979510),(1571,4564079491786260770976705480466572),(1572,66498742345067554189582476),(1573,37783211921949165929889821),(1574,139103053611165),(1575,136354476007629),(1576,8929206035155875692742),(1577,1085494518957547718),(1578,1085494518957662409),(1579,1085473625686147217),(1580,111838699131638170830815282),(1581,1121523315976626377),(1582,132506990485703),(1583,132506990485680),(1584,1085495067505336465),(1585,1094475326778867880),(1586,116008611299462),(1587,9150593985088197378198),(1588,1139543212648112327),(1589,1715924790516842528),(1590,37783211944482009621430304),(1591,14905428604010761609222),(1592,127008761258150),(1593,30829305680793252013359110),(1594,132506989699153),(1595,1040450275608019079),(1596,29319845686869884500394006),(1597,7637780809464249835658),(1598,1085491220020101280),(1599,1085491220020125856),(1600,1089990971021205705),(1601,8929264583050610270409),(1602,9298244509318174605513),(1603,76171513983568989845381297),(1604,1085473625417687185),(1605,32038452901873012317683722),(1606,1040450275608092807),(1607,1121502422705299632),(1608,37782916796576829731733536),(1609,8855450582408893153424),(1610,8560329705972183711912),(1611,8929061901822569136274),(1612,8929264565456209174663),(1613,1121523315238314134),(1614,9187564032779745624237),(1615,136903762043084),(1616,837765199746654363),(1617,1121523315976560841),(1618,1040450275608289415),(1619,8560329705974532849870),(1620,9298280542513307295960),(1621,76171514204273961841959128),(1622,9298280542513911234761),(1623,8892389116998885998797),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1139547610493149365),(1627,1135044011537080521),(1628,842273746773524627),(1629,1121529912375042229),(1630,623997044361322215168565248160),(1631,10403111055),(1632,1121523865061089449),(1633,1139547611365474472),(1634,7084346957107501006992),(1635,1121520016703463627),(1636,623997044361407791259610415304),(1637,309514329630174497402702397472),(1638,842273747646120104),(1639,8523238036351483216022),(1640,132502963167313),(1641,5050916748228279694518374927654944),(1642,9298244509318174679241),(1643,123159866687693),(1644,544757697290793402271590924428),(1645,869297544769167533),(1646,73450729886136926427553966),(1647,9187573052624927908041),(1648,819742003734659211),(1649,932332544577454225),(1650,626472924366146514227314466984),(1651,1044962122311327951),(1652,932333094467485841),(1653,8486479672687237652682),(1654,9187564044322335940742),(1655,1085497266528428177),(1656,7674777891399758135430),(1657,8929206035155875651785),(1658,936862535503929483),(1659,111832427540413526741770338),(1660,8523364151436311453843),(1661,120409073868934),(1662,113808983597131),(1663,819750800968704143),(1664,1121502422705299616),(1665,121510599155912),(1666,8855486620551492485288),(1667,1058460275534053515),(1668,1094493471136735379),(1669,9298244509318241714379),(1670,9187564043225576104141),(1671,1058460275534569670),(1672,76171514199766512648708300),(1673,1094493471136465043),(1674,1085495067505270953),(1675,932353985255563403),(1676,70730204196260227071967433),(1677,1067459226371465376),(1678,1085497268072095913),(1679,1121528813467541680),(1680,27808651491856696255627278),(1681,9187564043226314367183),(1682,1040445326933483655),(1683,1040455772629557383),(1684,1044962121035858055),(1685,1044962121035997319),(1686,1089990971155439762),(1687,1040450275608486035),(1688,1040449725315375251),(1689,9150666051479267909830),(1690,34760233285634986286137366),(1691,66498779238543056822231180),(1692,100067437764751),(1693,130306356682952),(1694,1121530463137489065),(1695,12618090910408166268950),(1696,12618090910408166268998),(1697,8966090515553747280019),(1698,824246703410593939),(1699,27808651550416138681237526),(1700,131956832206944),(1701,1139547609419415733),(1702,134705007132872),(1703,1139547610023592096),(1704,132504104632497),(1705,8892375600151817486536),(1706,79167991570447),(1707,1121528813870399686),(1708,1121520016837714127),(1709,1121523865061171369),(1710,9187582063123053093072),(1711,8043483056850581823504),(1712,1135041812513890484),(1713,76171514204269013099806900),(1714,115158670748395722089086990),(1715,932333094467453073),(1716,111611974123661),(1717,12765561280206010277917),(1718,116009685147786),(1719,972895730904776839),(1720,113261912350774),(1721,128656686366774),(1722,1842004685268148230),(1723,11806479223652350337056),(1724,1747432393037717551),(1725,123709890822301),(1726,1013428677374443677),(1727,29319808829438023770046493),(1728,114852565094406981989965883),(1729,2398346971400487747601),(1730,106115557032093),(1731,8892398111550401233038),(1732,8892380097151891718286),(1733,72846377854976078946623630),(1734,1085463729074946190),(1735,7637794316414841143439),(1736,113811198722191),(1737,932356186829086859),(1738,981904030141407378),(1739,12987070831177367224400),(1740,41875225666765077449196669880588877850),(1741,32039412254177976394047494),(1742,896312544523829383),(1743,9187564045425740357849),(1744,1044962122311000233),(1745,1085496716772638891),(1746,1013397337870123150),(1747,1013412731167154318),(1748,936862535235526815),(1749,27506309415048039130251290),(1750,8117409665079062012051),(1751,869295895300276381),(1752,932341891634348177),(1753,1049465169229701254),(1754,869295894964723857),(1755,1040428282691272873),(1756,106115557187752),(1757,544755278406032920444406988938),(1758,94905289007702009469853725),(1759,10551947455322220896270),(1760,1040448076048335047),(1761,96218677100583),(1762,9298167937122211668057),(1763,968388282986668167),(1764,1085481323207401670),(1765,5050894460773731803735194545209366),(1766,118761685573767),(1767,9150670557827942441133),(1768,8265082710607321956496),(1769,12987070831177367224352),(1770,72846045570359781772984464),(1771,70730204160225930347012234),(1772,130304208887976),(1773,8633913992245169840270),(1774,968387731083485319),(1775,594281042588184021138830131342),(1776,9335174032307376234671),(1777,1040432681274695830),(1778,532376785629993634439898587275),(1779,7933036814229268979851),(1780,8523413684433464967302),(1781,968391031765778567),(1782,67707557569739948162424879),(1783,968376734960574611),(1784,1040455773166624934),(1785,124528657561217932737650720),(1786,1040449725651321031),(1787,69823804979453883109982342),(1788,968382784086392978),(1789,1121523862913589427),(1790,111829918476942290041921591),(1791,72543814313632103021019278),(1792,11437499272096421175334),(1793,74962256293718160435437736),(1794,1044962121573064870),(1795,63145348291008883589427116261778882680),(1796,599232499111764944048062873743),(1797,127008760782983),(1798,13872514559911175979064),(1799,8634058129426230091926),(1800,96718677547955175890878481),(1801,117659959222411),(1802,1917041),(1803,828762947891486858),(1804,1089999768187879590),(1805,9298244509316563935374),(1806,1121528813870399654),(1807,1884239),(1808,8302030247448095752349),(1809,1022436975872401546),(1810,1040445877024710791),(1811,8302012228651271651488),(1812,9335092956520846581959),(1813,9187491979584358441120),(1814,1053963823470960778),(1815,1049465171377447046),(1816,1085463728873529489),(1817,1035947225669755014),(1818,1121528814205788361),(1819,12617969311018801094687),(1820,1085496714558021774),(1821,138544975421531),(1822,138553095626845),(1823,7600896314770914394139),(1824,8855274911783164182555),(1825,12987070831177165439005),(1826,26296202859679909463449614),(1827,8633927509092037157030),(1828,788217906391597191),(1829,1589834447854518322),(1830,284755528844466903999347687453),(1831,56826413423925238221193362),(1832,851283145722814630),(1833,96217938935951),(1834,37783396492986989851140125),(1835,37783396492986990186684445),(1836,36574286124867380446691360),(1837,73146985784707876111376553),(1838,8523413693231168536710),(1839,1094503917571063974),(1840,37783212025546253091168285),(1841,101716571013289),(1842,995415378779332754),(1843,824250002012627091),(1844,6862977020473640075402),(1845,9335169526511208620205),(1846,1135026963334570077),(1847,9150670557278186635437),(1848,9297996733813703000093),(1849,15436570671),(1850,1117015867454546120),(1851,9150634525731381903510),(1852,1085495068646342832),(1853,623994928445985477490598428826),(1854,7933045822529712865423),(1855,8265123232005697019962),(1856,1139543212648366256),(1857,69520060742900351029821599),(1858,968361891486474387),(1859,74962330121229603585056975),(1860,968370137823658119),(1861,309521584070576447957808644128),(1862,7932924208295196156042),(1863,37782510941183411468107802),(1864,9187577554024525258919),(1865,4543804502870635784723267415310476),(1866,1121530463204679852),(1867,510083890325488161882828259462),(1868,8892199941072705880224),(1869,133605695946799),(1870,1139543210835968173),(1871,1013423729102020743),(1872,101716906614955),(1873,56826413423925238221193367),(1874,869297544769216672),(1875,9187347846252192981163),(1876,842269348727054478),(1877,851283146326794409),(1878,995390085313699978),(1879,986394431937814670),(1880,1135028616763613340),(1881,9298172442926029996188),(1882,1121502421899878560),(1883,7969961829223346978962),(1884,1040428282691043463),(1885,1040455770549117063),(1886,788210208870621318),(1887,127558852501670),(1888,96768768532615),(1889,1040432681274704047),(1890,1085466478122492072),(1891,132503232192687),(1892,1062978720112394410),(1893,1053942929327112222),(1894,1080992019110371495),(1895,9187577558973266985127),(1896,623997044361407791257462669479),(1897,1053944579802652841),(1898,1139516821147680944),(1899,9298244509318174744777),(1900,1121528814205984944),(1901,1085491220020134100),(1902,9335174027362191507637),(1903,8892272009660383608988),(1904,7637780809464317075622),(1905,72846488427326089379168412),(1906,1103505617925578959),(1907,3121495),(1908,4908912642396202648349303235002568),(1909,1117024664621359272),(1910,131957033476281),(1911,9298140884736309698590),(1912,1121523315976298665),(1913,1013423729169260689),(1914,9187347846252058771629),(1915,4746653366473757432139193024839814),(1916,9335151509361906786461),(1917,34760011924705551143452694),(1918,41875712501564385193107380526655070364),(1919,1121523865061171383),(1920,136354474958935),(1921,869295344739156113),(1922,70428415436174596618125454),(1923,136354475982937),(1924,1103483076057931942),(1925,9039854957905986379926),(1926,101167351849095),(1927,1139516820946280621),(1928,96768768655499),(1929,8929061902373466046630),(1930,8486484127351483146333),(1931,1966314),(1932,8892344068353730928655),(1933,94907170881870340119027738),(1934,128104850071694),(1935,576949579437753854169768378502),(1936,8634058125027780444298),(1937,9298280541963685331113),(1938,1121514518809747640),(1939,3579078221848289452046),(1940,842269899086880907),(1941,584378731421040985658298343599),(1942,918845935957803149),(1943,9187451438390478045365),(1944,8302025744398761451680),(1945,1013428127618662560),(1946,1080994218401956011),(1947,963870387023831186),(1948,752189109372567687),(1949,1049437680969285774),(1950,9150454358654328373421),(1951,128106460790951),(1952,1139516820879220912),(1953,9334921796642242134184),(1954,16309420206),(1955,74962256293718160435380270),(1956,1067481767030907018),(1957,130305752514731),(1958,8744810635517526139046),(1959,869298094457921712),(1960,7121289989798959087784),(1961,9187577550725185020087),(1962,7121253956603356643485),(1963,343044673616602386927390417769985681703068),(1964,1058457524674879630),(1965,932345738918355079),(1966,599232499111769452597506064552),(1967,1040432681274703918),(1968,1094498966211305555),(1969,8523413690482456576143),(1970,123158255820974),(1971,74962293209700666021634215),(1972,16108044335),(1973,8265082685865290072207),(1974,824246703410618515),(1975,75264635363083714307678375),(1976,138554573111420),(1977,1094475325906346131),(1978,4746653365566915461945481910894726),(1979,69521130766643865874161798),(1980,9335174025159879524520),(1981,75264635363083714307678358),(1982,4219253764885110406635521900691482),(1983,792729752087707787),(1984,16242204843),(1985,9150666051479267508390),(1986,7121168378859754864656),(1987,16980508846),(1988,828762947488833683),(1989,720663362090942603),(1990,9150598488137800417440),(1991,5030636815113043852398060555919510),(1992,40214015222785217239901562143245598864),(1993,869295895300268189),(1994,6789226074074862731402),(1995,1121523863249158325),(1996,932341339932188806),(1997,936862533691826311),(1998,76170370253893076089987159),(1999,114852565094406981989916701),(2000,1884366),(2001,8671005660219421343883),(2002,824246153319178382),(2003,16309338339),(2004,1099002567986659442),(2005,9298122849998177460310),(2006,72543814295621553272455312),(2007,4908939881913323602978183843274911),(2008,9298244509318241714317),(2009,623996742093032377856328007761),(2010,8966135550450710519986),(2011,67706930173310499835478155),(2012,9150688575523980214422),(2013,1058442681200779430),(2014,76171219020334484220641449),(2015,62871780364736984255660168),(2016,9187564022332975931565),(2017,1013431426757615773),(2018,963879732268687506),(2019,9297861642867312123931),(2020,4543646026293627706599692049244219),(2021,1135041812513841332),(2022,131956428505135),(2023,9150566931049000927325),(2024,7121294495598079500455),(2025,9150404784419448447030),(2026,4908912639373555927299068930474130),(2027,1085463728873414798),(2028,6899906541816393212043),(2029,7121285486198928941203),(2030,896317493198766215),(2031,75263934283211826116313222),(2032,8006783231187345358982),(2033,8117540284311528013854),(2034,623997043402050974995499638963),(2035,824254950485901447),(2036,6936818046012461760659),(2037,8117553800061904306330),(2038,968375087236792467),(2039,1040432681274720431),(2040,8301994203254759858316),(2041,16107659438),(2042,1040437628540108969),(2043,9298280542513306992820),(2044,1080987068824739887),(2045,8671010152272834715817),(2046,8523368657784717525126),(2047,8523364137141049614495),(2048,11437499272096421175318),(2049,981870484633411611),(2050,828762948898177171),(2051,15705358383),(2052,15705358510),(2053,1139534415280013472),(2054,86446239585456102966550542),(2055,128658297012282),(2056,76171514204247570341306537),(2057,1916975),(2058,75264524642109965081100456),(2059,544755279439118145865691332752),(2060,96768767647783),(2061,123159127613536),(2062,1687659),(2063,119860592730202),(2064,70729023428980979902242951),(2065,6862891406993494630427),(2066,1917134),(2067,139104395731121),(2068,136355146301487),(2069,128655343173679),(2070,1085495067438088337),(2071,11437373169657520111647),(2072,1139516820207952017),(2073,1135043461982658745),(2074,720663361889624199),(2075,777516413555760094553181634604),(2076,1121502422369714342),(2077,10588994098295986184221),(2078,710595718614070529746301829142),(2079,6936696433977169379421),(2080,93469830922286),(2081,86441553675605619815735313),(2082,1013416029702013070),(2083,6863017558368784269427),(2084,10847144907794660253719),(2085,74962256293718159898493070),(2086,788217906391629969),(2087,1058442681200525451),(2088,932341891634380939),(2089,8523413693231168536719),(2090,70729798237268071574225031),(2091,932345739992227975),(2092,41210956499557627791479567929696329887),(2093,9150675063624110137527),(2094,986402681496125579),(2095,986402681496150155),(2096,1751932692720738310),(2097,8892389113150192607367),(2098,1121530463808970936),(2099,41875590779867242140303082551891058720),(2100,41875732783973988844894913459260096719),(2101,1013428677307007121),(2102,1085466478122492076),(2103,1013428674152865937),(2104,5111783787106199787650937825910988),(2105,96768768655375),(2106,9187564043226247192752),(2107,15089914059146635075594),(2108,1418650926796947470),(2109,18136064199188363872485390),(2110,1121529912375124149),(2111,1085491219147391136),(2112,1441249191900184608),(2113,138552290541671),(2114,1013430876934668495),(2115,70730683712514855479402656),(2116,708154901664426648692720926751),(2117,224307486441571),(2118,70730757467960454830981289),(2119,1121528813467697312),(2120,138554170458236),(2121,65894353213230434428870807),(2122,11843327642267988451354),(2123,9335137971074227364009),(2124,15385102504420222361626),(2125,1085491219214500000),(2126,1085495067438227601),(2127,17833574498879822037737478),(2128,72846082644010058376282257),(2129,5111781311226121239389141825085612),(2130,1121502422705283232),(2131,9187347838004714799261),(2132,14020088509750865256508),(2133,76171477072064794515128476),(2134,9187564039926302974112),(2135,1121520016233693344),(2136,9187491980133442781341),(2137,1121520016233332893),(2138,213862125977699),(2139,9335174032310597722319),(2140,1139543212648169648),(2141,1085491220019675281),(2142,1085491220019667089),(2143,1013430876330533009),(2144,1085489020795486384),(2145,123709823778905),(2146,1085495068646301872),(2147,72845455256526777952116878),(2148,623997044361407791257462661287),(2149,8633913992795529773222),(2150,1085497268072161425),(2151,128658296766492),(2152,103916131229862),(2153,981897982156300431),(2154,8929061902373466005673),(2155,9187564045975429062868),(2156,1121520017038999712),(2157,869293695404581009),(2158,869295894897729693),(2159,9297861641219789971484),(2160,9298276025712023183453),(2161,136355147202680),(2162,932341891634348167),(2163,96768164479022),(2164,1121528812326486185),(2165,1040445325188653191),(2166,128658297274458),(2167,11806208971938969419793),(2168,932341341543014539),(2169,1425521),(2170,7600761188634916823101),(2171,1121528813870096557),(2172,537320986753730234229943689230),(2173,932341341542989959),(2174,131956025942106),(2175,16107815019),(2176,1121523314097201318),(2177,9187577550176570228920),(2178,309519770017737215563647942678),(2179,788225053955334286),(2180,842269349196734606),(2181,136351656190009),(2182,136352327213111),(2183,8929264569304701395113),(2184,1917007),(2185,1966159),(2186,824254950418817166),(2187,70126220951324129169359015),(2188,5111781311528573888586847146442865),(2189,12618469225971206258775),(2190,16107814959),(2191,9298140877039728304144),(2192,8265136755452319170704),(2193,15975290212992829071374),(2194,86742825904327641916506138),(2195,8043708243427744768027),(2196,1040455771018895529),(2197,8929264565456276480169),(2198,8043744286519219970071),(2199,11843201539279130247199),(2200,616566985831122729758635704488),(2201,981886983952621703),(2202,133606770761902),(2203,1139547609419653304),(2205,8634098644228005576842),(2206,113643491624268673533354039),(2207,65591937173778705698422924),(2208,9150512902143969075257),(2209,111829881506892948957519927),(2210,9298244509318241558704),(2211,9298212975316300472413),(2212,1945623766286172220),(2213,1121529913448792245),(2214,7084252339176946802719),(2215,7084252339178893434944),(2216,9335174030110903369933),(2220,69520355917831526730317998),(2222,708177872841491411418101317646),(2223,1080963428250927248),(2224,131953878229050),(2225,10551974491763392094230),(2227,1139543209829400749),(2228,86871888371745),(2229,1966127),(2231,12987435648586110173216),(2232,1139547609419407541),(2233,1687599),(2236,871585957584250565214088134688),(2237,106394770212921211573985312),(2238,1121502421430018193),(2239,9187564043225643098295),(2240,86871083065377),(2241,16108011567),(2243,1966286),(2244,8929075414271926919334),(2246,75264672184532411711291573),(2247,869295894763380881),(2248,517287686287229437162144277877113368412192),(2249,1085473625686122641),(2250,284753715345052498618726211606),(2251,20771520173717849972199756823442079776),(2252,343044839668672447613547360238777735430176),(2253,1103500120501665942),(2254,8523364149783822516363),(2255,9298140900131283918875),(2256,106394770266998495117058080),(2258,1085495066498629805),(2261,596757829619378413292138127536),(2262,596757829619378413292070903953),(2265,708167595791243854139286085654),(2266,869295345544593565),(2267,8523364149786708156555),(2268,8117553796212875042955),(2269,76171514204269011489185942),(2271,136355549888632),(2272,8929309626192165789865),(2273,74055635715979087561023695),(2274,1040450275608486038),(2276,9298244509318174482601),(2277,71637488870292356540752070),(2278,596757829139718026981033951408),(2279,4685796232328730441991036960227472),(2283,1966187),(2284,616568195125877223662843969680),(2285,343045836346201158007240103939156910399519),(2286,136355548954671),(2287,5111783787408652625982233968566452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481268,get4 s2481268 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481268 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x309c52f86d71195 0x1c8c3ab8a050fa6 0x212c3fb807102fa 0x235c0d881b91c82) (w 0x20c40c888010146 0x1c8c4a54e41910e 0x3ffc78980eb1096 0x28a41d185470256)) (q (w 0x28c413988cb00d6 0x380c2cf85ff0dae 0x221c4188e4103ca 0x443c88c88f111ea) (w 0x64459d820f20b6 0x3906093834281d7 0x3d14075505b86d2 0x19cc14c8f82a233))) (q (q (w 0x44e60f2830d1d86 0x3c443398b490629 0x44e419583a31c06 0x83c075911903ca) (w 0x46dc5a440eb9676 0x3fb452f911d1736 0xe3c0f482e51882 0x3fcc7c888012312)) (q (w 0x83c1d483ad0496 0x1b7288cc0eb1676 0x62448a8b51029e 0x2c425a8cc99022e) (w 0xf342dd8a2b060e 0x28ac75985dc9457 0x1b5c315911d11ae 0xcac40080a314be)))) (q (q (q (w 0x3ac59d820f2232 0x23d431488b29457 0x28ae7a28a2a9623 0x9cc1a7824512e9) (w 0x7942ea83ad0756 0x3ae59d80eb1456 0x28c515d01b11a9 0x2280dc1b71002)) (q (w 0x28ac7f884b51836 0x3f6c26b814b028e 0xc9c15a824d0486 0x200405183ab0656) (w 0xdd436c901b0752 0xea4193832b21b6 0xdd42cf8e872036 0x2cec10786d90daa))) (q (q (w 0x6dc407414b81d6 0x200405180eb0487 0x2cbc64183ba856b 0xeac1268ff1188e) (w 0xc9c40781cf0702 0x2004051910f1f22 0x52c15a8a5f0dae 0x311e1078b3b01d6)) (q (w 0xc2e6c2830b039d 0x52c59d82b5221e 0x3d140758c471802 0xcac14c8ec281d7) (w 0x2d2404a91868297 0x9cc2ea83a31bc6 0x380c2cf85ff1462 0x2cec10781e50296))))) (q (q (q (q (w 0x3c445a442b581d6 0x44e418a90870746 0xad42cc86730daa 0x3ac0f2814b1c06) (w 0x2452075cb3b041e 0x39cc40042b59932 0x218405188dc8bab 0x186468c85da90c3)) (q (w 0x3b8c32b8a790db6 0x18d446949159dbe 0x200405181b1188f 0x410c3908ab49a33) (w 0x231c44183690a8e 0x238c3f9882d108e 0x6e40db81910c6a 0x346480486d7188e))) (q (q (w 0x34662ea88010146 0x34646c2c63511cd 0x28741854d199002 0x176c65785749ce7) (w 0x11dc759850b0b1a 0x18dc45486d712e2 0x3ac4bd90070c6a 0x200468c820f0bce)) (q (w 0x28744bd830a8bcf 0x206468c85e701d6 0x3c6450680748617 0xf34590407580d6) (w 0x2e02506c3fb0bcf 0xf346f884770362 0x28c3458857235a 0x1b642cf830b0db6)))) (q (q (q (w 0x346640080eb041e 0x200405186d714c1 0x12545be88a69e33 0x3c644628c1f0c6e) (w 0x218446c882b0cfa 0x83c08b81b11102 0x346440080a30616 0x2df43948b6a9e33)) (q (w 0x307c55a84950fb6 0x229c36b88c514c6 0x19f41b4863710ae 0x218442288d91056) (w 0x218640080a31102 0x473a46cc49d1cf1 0x167c34583cd08ee 0x11dc4c08b20983f))) (q (q (w 0x151c7cf4981879a 0x1c8c3e988b31f23 0x1fb4452887b104a 0x18dc60f86d71302) (w 0x3c6443081b9102e 0x644075830b041e 0x28c1218d191002 0x283445842439002)) (q (w 0x1c8c5028b670a56 0x233c7e781291b7e 0x20d436c86db11da 0x1f4c7038a6c8fdb) (w 0x5f43918757140a 0x1d43f6888b024e 0x6c40dc8835109e 0x217c05188db036e)))))) (q (q (q (q (q (w 0x83c0c8824311f6 0xd52121c0eb0616 0x399a1aac6d90b3e 0x2d4415a8bff0036) (w 0x6240c6804906aa 0x6e8e0811712c2 0x25d215ad1c11d31 0xeb45bd865504aa)) (q (w 0x315c15884870912 0x5f43908f9086ab 0x38fc43d882516f2 0x229445988af107e) (w 0x18dc60f86d71302 0xad4407835500ea 0xc2c121801b2382 0x1d605180eb041e))) (q (q (w 0x1d215ad0a10b1d 0xc2c12191c11ce6 0x3b5c1dd407581d6 0x1b5c390c54f0aa2) (w 0xbe41aa91da8fdb 0x31fc3f685390faa 0x3ac05188db041e 0x200403a884f1ce6)) (q (w 0xc2c8e082430036 0x2ab200dc0eb041e 0x36fa03ac1cb0656 0x21fc41087e900e2) (w 0x6c36889f28487 0x36e482c8c388037 0x264c193832b039e 0x18b4424430b8542)))) (q (q (q (w 0x23c52b4355908e 0xc2c36c82a1122a 0x18b431788a88fab 0x22ac31988de90bf) (w 0x6f43ea885f90be 0x83c00d830b0db2 0x76418647d581d6 0xe7e1cf8db90696)) (q (w 0x363c050814706b1 0x9d47ed81e30606 0x1f546ec81b304e6 0x27b452c8f4f14a6) (w 0xc2c150839f15ae 0x2d3a185c0eb0036 0x964075830b1872 0x17e47a4430b8036))) (q (q (w 0x27ac04e8275009e 0x195c4ae895f0916 0x45c0d881ad1f1e 0x2bc32b439f8542) (w 0xc1c13a81bd1f1e 0x428c77e8f4d0492 0xa8403a8a53073e 0x3fb475e81bc8fab)) (q (w 0x9d4211832703c6 0x184c2fc81cf04e6 0x1d4529839f0faa 0x83c00d830b0542) (w 0x236457647d581d6 0x78c18383491f1e 0x428c77e8f4d0c32 0x1d4529839f0dba))))) (q (q (q (q (w 0x420c47343498542 0x281447b883310c3 0x28d40bf87230eae 0xc3c1ad80f91aca) (w 0xc9c7a785fb00d6 0x73c13982750846 0xd2436b8e6f0bf2 0x294c303839f0faa)) (q (w 0x3ac00d82a100ea 0xd260c8830b041e 0xeec245849d1cf9 0xc1c7c7865712be) (w 0x92430c8f4d04ea 0x1b748518dcf21ba 0xcac86a439f8542 0x184c8da81ce8bf7))) (q (q (w 0xd240db81b3073e 0x83c18585fb14a6 0xd26075801b0542 0x294c1a48d1b169d) (w 0xa8412c830b0bf6 0x19e2185c0eb0036 0x257c1dd849f2336 0xc1c1818e770cae)) (q (w 0xcac6e786191e9a 0x1b54123859b2146 0x964107830b0da2 0x91e075801b0542) (w 0x28408b81b10441 0x8867c08df11c16 0x284181c4ad19f1 0x88447086870012)))) (q (q (q (w 0x91432a83ab015e 0x73c6ec821b043e 0x3c440a58ec3064e 0x91c0f2827304ee) (w 0x83c075801b0542 0x3ae36c89488037 0x2b5c1508e6b1ea1 0x8867c3801a841f)) (q (w 0x220a123cc19176d 0xd02185c8870c4e 0x76486543498422 0x186688a81ce873f) (w 0x23cc45e850311ad 0x1f5643e888a8d0f 0x210a16cc9cf05b1 0x401a419c8b72006))) (q (q (w 0x200400d887d8d96 0x23664bf8a20917b 0x396a121c2431075 0x1b240e7820f0656) (w 0x22f41508e6b1e82 0x380a107c01b1676 0x1b24367859f0bf6 0x6c10786cb0442)) (q (w 0x28c36588568443 0x307a195c01b1002 0x1b2419581b10372 0x88440080a50d96) (w 0x470446c801b041e 0x83c110801b0d92 0x39c2488c66814b 0x44405083150362))))))) (q (q (q (q (q (q (w 0x24057844d07aa 0x9dc50f8e9d0042 0x3d040e785bd1e22 0x172405282a103ca) (w 0x1b2443491c10b3e 0x6c10786cb0442 0x2961658fec8037 0x3c42107c19b0ae5)) (q (w 0xb3c7f6422183b2 0x17ee040904e8657 0x22f60b282c11079 0x351246cd16b1001) (w 0x2c8c73348e1834e 0x22c0d048f79f12 0x2c9248acf6d031a 0x2992165c2cb0222))) (q (q (w 0x9d47648455049e 0x257e1138411012a 0x258629f8c6b2151 0x25fe18a80e7192d) (w 0x341a4c0c08b0381 0x453441e49938106 0x140c27a880a941b 0x2acc5778a2189fa)) (q (w 0x14a425e877694b3 0x241c40644bd8a56 0x1dde07c87ff100a 0x262c22b879117dd) (w 0xfec6d5852d077a 0x24343224a6d8dfa 0x19163cd87950ed2 0x16043238643181d)))) (q (q (q (w 0x453c44946438c8a 0x68c0ce881c8c8b 0x68c3fe4a0d941a 0x22f4556c807027a) (w 0x2406e89149567 0x3c6a48acab30322 0x2444aa4ab38e1e 0x2bbe08689ea95af)) (q (w 0x3a40ec82ed0679 0xb3c256832b062a 0x1b248194b238222 0x18b444c4b4f8cf2) (w 0xedc26383d696a3 0x2d4444b43d7896a 0x2d9e234880096a3 0x23ba034c46d00d1))) (q (q (w 0x293413d86cf130a 0x204431686331156 0x402447590cf16a2 0x33d25bdc01b0db2) (w 0x2047eb4bff80a6 0x29348788ec4981f 0x18b431988ab1833 0x30644544c1f8446)) (q (w 0x3f6460f88df0c5e 0x2dec59d90090446 0x2dee40686d50db2 0x4662165c2cb0011) (w 0x18c445c85030d9e 0x200416586350c6e 0x26040c742cb96f6 0x16ac46f48b98312))))) (q (q (q (q (w 0x1f742b78d410cbe 0x15f43c887930ef6 0x23ac29f867d0932 0x22ea4c0c8bb2122) (w 0x1b6436789810a06 0x23ac29f8e8a9177 0x9ec5274981a122 0x15bc8c84a4f8736)) (q (w 0x4244475853f0cfa 0x1d8c3b387d30f2e 0x12542508b51149e 0x141c28484f509f2) (w 0x44431d898109fa 0x39dc36780a5062e 0x240888cb903b2 0x6c16586d91176))) (q (q (w 0x203436a8b7b1676 0xb2e08b8776814b 0x18d431b86cb2331 0x177c400880b0a06) (w 0xf5e1eb8aec8eef 0x239c08b8261108d 0x220c40086cb15e2 0x1ddc45dc635112e)) (q (w 0x1c00d88012012 0xc948774777814a 0x293e31688129303 0x1812576c1bf02e1) (w 0x104404a84551b0e 0x23340bf4b7b844e 0x28d43cd88090e52 0x2dec7d048cda2f2)))) (q (q (q (w 0x2cec2ce877706e6 0x28d64cc83ba8eef 0x8f406885e50e79 0xe5c3748d77064a) (w 0xd8c3b4870f0fa6 0x2d443cd87931996 0x140c40d853f0afa 0x18d444140d185f2)) (q (w 0x88614e8220847b 0x1dde3bb86d106e5 0x258260cc50320cd 0x239c33e8c1f86c6) (w 0x225c44188e318d7 0x288267ac8010c6a 0x33d400481110f9e 0x1ddc3658c191016))) (q (q (w 0x177c00d80a51002 0x1f3e80486d12012 0x11441da842b1605 0x10040844cf594ee) (w 0x1c5c67a83bf0df6 0xef400983db13aa 0xbe424c8d3f1a82 0x1e442c080c508b6)) (q (w 0x1c944818a05136a 0x14f4035894b0e46 0x4d45c28a6d0a76 0x22ac57788490027) (w 0x2cec3e7862d0c66 0x1ddc004900f0a06 0x426052880b0932 0x22a45778013108d)))))) (q (q (q (q (q (w 0x126408488df0c5e 0x1ddc80788eb0012 0x202c2818b3b0f9e 0x169c3564013814a) (w 0x1e543bd890d1a82 0x19f429f857d0f22 0x140c4418889111a 0x2b8460f888e8213)) (q (w 0x2a5432f43bf9166 0x2e143c881350fba 0xfec5d045a78afa 0x28143c8852d0b02) (w 0x1ac4a587231206 0x169c777813514da 0x169e24c83bd0b56 0x457409a806b14d9))) (q (q (w 0x1e442be853f1dde 0x35043c1877b0e52 0x18cc1df8aef0b4e 0x1f3c08485030012) (w 0x6c40584990eee 0x31ac44b45a7814a 0x202c08485030b4e 0x366a2d3c0a50036)) (q (w 0x252c5ec86e9083a 0x262c3e989070206 0x1e443c9884d0e52 0x22bc2be8aef0f36) (w 0x23e4319853f06c6 0x4242d3889d11c6 0x177c2818009018a 0x1ddc3e7880b0026)))) (q (q (q (w 0x4c365801b014a 0x168c18b8cf68027 0x1f7448686ad0d62 0x15f42d1c7910f2a) (w 0x22342d3c53f0cfa 0x42a38bc8831112 0x2f64483800b0072 0x168c33e8a9522ba)) (q (w 0xbe431983bf15de 0x1ca408880c509ba 0x15f43c8898b0f36 0x225c6c088e68217) (w 0x15f43c987d30216 0x6c71d81110e2e 0x11b451a410b902e 0x1b2c52745a38772))) (q (q (w 0x73c84b90d49113 0x13d426980e9058a 0x383c2d183bb0942 0x222446f862f1152) (w 0x2940858e6b0d96 0x1ddc00481111676 0x29f2085c0130f9e 0x14fc33e84a186c6)) (q (w 0x6c18b88071036 0x1b2c1b945a3902e 0x3fb440285a31113 0x4440858a2101ce) (w 0x1ddc05280130012 0x1ac1fd86fc8027 0x1ca44c5894b17b2 0x2bbc3cd8791107a))))) (q (q (q (q (w 0x18cc29f888f0afa 0x2e12085c8971142 0xd8c09c89611ec2 0x166c84880d1228e) (w 0x18b436885a38cb6 0xb3c085880b04b2 0x2943bb88050012 0x6c3e780130d92)) (q (w 0x4e410b83449153 0x1e6c06885a30e1e 0x14fc1b1857d0da2 0xb3c08588a911ce) (w 0x96400d880b0012 0x4c40286c90cb6 0x29605287770f9e 0x292068cb230011))) (q (q (w 0x4c068880b0a06 0x4e00d87770f9e 0xb5417482e50df1 0xa740ec8272814b) (w 0x42e3098dce81a3 0x2262009c0131019 0x31b209cc8a10d96 0x18d444b42178cfa)) (q (w 0x1dde37b88008b47 0x1f3e441863310f5 0x293a454c0e71781 0x4e00988110dae) (w 0x37ca455cab108a1 0xb2e1eb82cb1206 0xdca457c45b1705 0x332c47348e38db2)))) (q (q (q (w 0x4241df8633112e 0x3064400827504f6 0x177c405880d1f46 0x4c1b9804f0092) (w 0x2002084c01b11c6 0xdcc003880d1176 0xefe084801b11c6 0x3e408b88cd1019)) (q (w 0xefc6078b7b07ae 0x2cec02780070212 0x426009859d06e6 0x1ddc6078b7b0595) (w 0x13c08485031016 0xdcc2ce8013000e 0x1d12084c8e31676 0xd1419282cb8466))) (q (q (w 0x1da438783970686 0x15f410b86890f36 0x332c1b1853f12c2 0x22742d388a0877f) (w 0xefc38b43d7912e 0x4941eb881b05f2 0x42400480dd018a 0x2034009801b11c6)) (q (w 0x426009810914b2 0x4221dfc369042d 0x632084c3730dae 0x6fc80b43d78382) (w 0x42644481088b4f 0x1a2602880490df9 0x217a38bc6d50211 0x3eca3a2c0090d12)))))))) (q (q (q (q (q (q (q (w 0x1a9c48d83b70772 0x19e4187867b062e 0x1d1407180dd01ca 0x2cec40585030d92) (w 0x1a9e2cd81090026 0x2d4442f88af0985 0x9ec40d90ed201e 0x24024804f04ea)) (q (w 0x42480486c90026 0x3fb238bc01b0e2e 0x3946848745969e 0x4c353871701c6) (w 0x424369859b0212 0x1f7a009c1090da2 0x201c5968109834a 0x6446a280090322))) (q (q (w 0x1a9e009801b117a 0x209238bcaad0011 0x20b43f08633011a 0x6342d181a3034a) (w 0x64438b80dd0276 0x1a9c400801b0026 0x1c5e009801b117a 0x22f2444c47b1325)) (q (w 0x4c00d86a7122a 0x11ec22b40138e2e 0x1c5e00988188d4f 0xd0a44ec47b20bd) (w 0x1d9c3ad8397125a 0x325c00e8aa6915f 0xc36986db0dae 0x6ac0b048bb800a)))) (q (q (q (w 0x23ae0d5818c919b 0x1ff247cc4051619 0x78c82a491586c2 0x37ac25a8b0a925b) (w 0x1437f4961800a 0x16ec77683108dff 0x115a4c9cdf10cee 0x35f40dd4a21809a)) (q (w 0x29661638fb4946b 0x2002536c2751001 0x32dc2464aad9b86 0x2c8e0498d0695df) (w 0x20fc412905b10f5 0x2d3e24f8bf0965b 0x197a5bdcbc72255 0x8944004a7194e2))) (q (q (w 0x2f060928ad49743 0x2b525e3c31f1005 0x101c5834c1986b6 0x2c0c3088b06983f) (w 0x2b8c2878c1f133e 0x31b607c8b7c98d7 0x33de4cf84291465 0x33e6439862510e1)) (q (w 0x212683c19f0fbd 0x2bd42c44085822a 0x344e0878d129a33 0x105a683cd070ff9) (w 0x19f453e4d1b8006 0x9340334d4586de 0x20026b2c0bb0182 0x7fc1d64d819b52))))) (q (q (q (q (w 0xc5c33d8a7c9b0f 0x329a6c7c6c50d7a 0x7f47914ca78b8e 0x40542e385b71b37) (w 0x28ee51d88049b87 0x171c34e83350d89 0x19e26f9cbcf1786 0x162a703c4c909aa)) (q (w 0x2c1c4ce4e3f8362 0x399e11189469cb7 0xeaa737c41708b1 0x73a739c3ad2156) (w 0x3da73bcb271d6a 0x2640c74e7d81b6 0x3a6634588009d17 0x200275ed0fd1191))) (q (q (w 0x18bc4474efd9462 0x221278dc8991e33 0x3d4643d8f498c5e 0x23427b0d10d10c9) (w 0x43fc4744f899f8e 0x3e3e7a6865491d3 0x13e27cfc6291061 0x22ca7d1c021003a)) (q (w 0x1f827d9c8ef0c5e 0x20ba3f0c199032a 0x3f1e4128fb58c5e 0x14a2474c8e91011) (w 0x241c3c38fcf826a 0x202436891109faf 0x3f6e8c0880e9fb3 0x73a80dc8bd101d)))) (q (q (q (w 0xcc47c950338416 0x413e14b8800a087 0xedc2b65059839e 0x1a545e7505f876a) (w 0x426084880ea0cf 0x2322841c2ad1d69 0xc5c5eb5087a03e 0x1f3621787cc97af)) (q (w 0x425e4528633118d 0x2d12850cc571fb5 0x10d458150a3943a 0x2ea43294435885e) (w 0x42ae4f688009753 0x1f7a660c5d31981 0x12142c750db8332 0x1eb606f87aca1df))) (q (q (w 0x1ff287ec1b72165 0xa6475a50ff832a 0x20ac0ca8844a22b 0x9da506ca0d112a) (w 0xa8c24351198546 0x44ae31488d6890f 0x232a89cc3230e01 0x20028a6c8a50c52)) (q (w 0x424403514f844e 0x43be0dc90eea2a7 0x45560c887491fb5 0x229a8abc0a314c1) (w 0x143c4d0512ba256 0x250e4a1889aa2b7 0x1ffa8aed10b0735 0x45b64039165a1fe)))))) (q (q (q (q (q (w 0x45d64428625110d 0x90a87ad0f51165 0x2234410883b2076 0x310c41f424390fe) (w 0x18dc400503b904a 0x3ef60e48fbca2ef 0x76a043c1e7010d 0x77488041db853a)) (q (w 0xf4c0f385bca203 0x13242678baea2f3 0x12140d7858ea30b 0x20740cf87e2a317) (w 0x466e10289dca333 0xc3a8d1c5d30ca1 0x1f848cc51a7980a 0x2ebc8c28ee88fc3))) (q (q (w 0x2b844584baf9fb2 0x22c431788ec95c3 0x3e4455b879e9dd3 0x35ec7e18c82a30b) (w 0xd0c55b8ab49907 0x111c21f8bb2956f 0x5f4221857e888f 0x1e344c587290f22)) (q (w 0xc52223c4470a56 0xae45474bb39d1a 0x7946f18315062e 0x3f0e00e8fe6951f) (w 0x19545d8842b1845 0x29144004c2388ee 0x2ebe57a8bae9fcf 0xec28ccc5d31ab5)))) (q (q (q (w 0x358c8cc43b18662 0x16540e585d30666 0x11dc47c8cea9ac7 0x94c32a51a98a22) (w 0xeb46478587235b 0x19e28d7c32d054e 0x46bc63191a7a34e 0x1b4c19686bf0ba6)) (q (w 0x46c61508800a35f 0x115c7eec0271fb9 0x46de1538c9ca36b 0x38b2833d067039d) (w 0x46f677b8bb10006 0xfe28e0c9b709d1 0x3d728e3c021002e 0x44c68988bb705ca))) (q (q (w 0x2b8a8e7c01f03dd 0x347c83a91a915ea 0x263e4c78d6aa0eb 0x47463918a050a51) (w 0x474e27484991019 0x1c76139871d04e9 0x22cc45284992075 0x241c81148a39146)) (q (w 0x3c2c5fb502382f6 0x1f342ba4f0b865a 0x1cc0bf503b9db6 0x476e038817ea3ab) (w 0x3f2a37fc01d0dfd 0x47865e78aab05de 0x320a8f1c5531901 0xbbc19a4c838aaa))))) (q (q (q (q (w 0x1b646cd8ebe85df 0x11f48a84d9b8b8e 0x2cac30b8bf4a2a3 0x2f3c6608699039e) (w 0x454665a9151161a 0x47964a589051961 0xe5c18b827b1ebd 0x1b02141c3990506)) (q (w 0xeb28f3c3291e12 0x20c22b47af8f5e 0x3cbe64f8f2ea3d3 0x29428f5c2c51fd9) (w 0x4646b751ed8222 0x1b042e887749adf 0x1a740e747758d8a 0x14f42bf51ef8776))) (q (q (w 0x9540ba51f188ba 0x47ce093817c84ab 0x41928fac20521a9 0x472784c3291e12) (w 0x2a4a8fbc003000e 0x2df2069c4bb01a6 0x1a645e744bb8956 0x2fd412782089527)) (q (w 0x47ee3098ed8a3f3 0x36328feceff0035 0x1c7bf51ff8122 0x4806394817e9eff) (w 0x40ba017c3f5005d 0x24f2901c7250e16 0x34fc449520583c6 0x482687d8f98a40f)))) (q (q (q (w 0x1523e3c7c708b1 0x149a034c45500d2 0x16f2905c77d140a 0x3aa40c7520d83ca) (w 0x483e23b91f89d53 0x602908c0b70925 0x26cc2735213a382 0x485e24c852ca42b)) (q (w 0x14b290cc29d1001 0x367c5e7521b8f0e 0x38e40e7521d8b8e 0x9b43648e189c73) (w 0xc04a8f76a43f 0x1be27bbc22b045e 0x6ea910c617048a 0x38a453b522395fa))) (q (q (w 0xeec5fa8bd09c53 0x2002912ce351562 0x174c68a522784e6 0x18542e88c24a453) (w 0x42e432a82090cae 0x1be436591bc984b 0x17442e3864b0d6e 0xaf444350b9984a)) (q (w 0x48b65a18800a457 0x1392917c2791001 0x346c67549b7936e 0x346e53b8c9f1c66) (w 0x8fe11f82390689 0x2b127b0d10b1ec1 0x24dc4005231857a 0x6bc8c5900aa467))))))) (q (q (q (q (q (q (w 0x159c0d5858aa317 0x402e4be900aa46b 0x2002569cad31001 0x1c642cf52379d8e) (w 0x1c662e98a111786 0x2f0e09a921b1295 0x1be286bca9321ad 0x1b2c34552399732)) (q (w 0x185c76c829710aa 0x2f3c34d8719039e 0x2ac48fc81ce90ab 0x2a4c38c869b10aa) (w 0x48a46614855979e 0x194436286bd0c2e 0x2a4c2e98ade9527 0x2f865f08a9295bf))) (q (q (w 0x2f8436582972011 0x14a256fcadf0caa 0x3e3c8044be18932 0x7bc367860f0c96) (w 0x1a6c36083290ba6 0x4022661ca9315be 0x1ac55352298e3a 0x1d84481900d1bce)) (q (w 0x403c5a888590736 0x48ee3ff916d200e 0x40246f3809d154d 0x1b2c13d8c4d2476) (w 0x7bc66186550df2 0xc5c2e990b90786 0x1b0417586cd0652 0x2a4c2e88adf0d36)))) (q (q (q (w 0x26441a24a938d9e 0x330e049905c95bf 0x2352549c8551525 0x15fc82ec8d30c5a) (w 0x2d4285cc7670f2e 0x116c36590b9072e 0x2a4c23d8477129a 0x2ac291dc35b10aa)) (q (w 0x2a4c91d8317226e 0x22043df882aa477 0xd84867523d912a 0x225c3168138a47f) (w 0x4e291fd23f0273 0xc5c807923f072e 0x1b3c36586c12172 0x116c36f8ab10d32))) (q (q (w 0x4e623d8477129a 0x2ac462686992471 0x2a4c91d813908e6 0x408c43f413990aa) (w 0x48a435e502392de 0x1b2c0e782450496 0x48e436082eb168e 0x191285cc539216e)) (q (w 0x2b3a322d23d072e 0x4034803885900d6 0x150442148599206 0x1d8442c881d108a) (w 0x73c1c48e7f0c8a 0x330435e86cd0d9e 0x11ec23b894d2172 0xbac18b835b0d96))))) (q (q (q (q (w 0x14e485b92390d82 0x4e654988550272 0x19160d081091129 0x3cfc42cc0030f8d) (w 0x1af432782771b66 0x21f4400809d216e 0xf5a43ec6cd0d96 0x9dc0e783071df2)) (q (w 0xc7374e7f813a 0x325a85ccced004e 0x22914c0050226 0x48e620b86fd23da) (w 0x45c0e086890315 0x1c0e78af11df2 0x330485c92292472 0x48e636083290d7a))) (q (q (w 0x73c47b8ef90381 0x24c04c8a9d1c12 0x11ec5588e7f2472 0x1b3c236847308ee) (w 0x330436486cd0d96 0xca435e864f1732 0x4e485b887d0d82 0x202442ac8551526)) (q (w 0x2f2c1f285b490fb 0x2a4e8a0888e91ef 0x100e20187790431 0x14b411a803f0836) (w 0x1e2c1a383431f9e 0x19943dc87b70e1e 0x87c8834779826a 0x76478880a09733)))) (q (q (q (w 0x11ec32a4e0994ae 0x2a6054913e9cff 0x3e5a883c5cb0cad 0xcc48a54f9785d6) (w 0x452e01083d4a27f 0xbbe35e82ef0d89 0x9ca91cc331074d 0xb4a8e7c275239e)) (q (w 0x1504295523b81ce 0x49060f390faa47f 0x9dc32b844d0b71 0x48269048278a487) (w 0x452a0fdc1fb0f49 0x441c13b85b907ca 0x9da3d2c5cb03ba 0x452e04e8dd712b2))) (q (q (w 0x194413d85bf1221 0x34740e749118caa 0x41946b08aaaa48b 0x492669c8456a48f) (w 0x459a925c08d08ad 0x178c29551678676 0x1aac6fe45e38dd2 0x1d4c0828e372002)) (q (w 0x1e243da89b50f1a 0x10a422847b58932 0x13fc2808772a49b 0xeac75083a8a49f) (w 0x48fe095923ea4a3 0xe5c143828b2271 0xf9c681428b8732 0x41ea89cc45508ae)))))) (q (q (q (q (q (w 0x14445d7525386b6 0x17a41a25255976a 0x2ac00b802c8bd3 0xfe42dd845703fe) (w 0x17341e3858f0d8a 0x30fc29440178a2e 0x2ae7058a30805b 0x3c4413c8081056d)) (q (w 0x350424c920a87f3 0x23bc2a3882e987f 0x139c8968842a417 0xc7c43c52579a82) (w 0x2f6441052599116 0x221a92dc81d1052 0x225292ec8cb026a 0x14c13a525f82ca))) (q (q (w 0x379c6738af30c9e 0xe9a930c091022e 0x185c52952638672 0xe9c39352658392) (w 0x321c1d64727862e 0x416a643c32d1a02 0xa746db505b9322 0x49a64d99000a4cf)) (q (w 0x26c4658526b89ce 0x13c782526da002 0x3dda937c09d1706 0x255459b8f1f0446) (w 0xca463d800324de 0x49be0e681cb013a 0xc5ff8db31b11 0x43c7544d89813a)))) (q (q (q (w 0x36a43018e2f045e 0x2413b864f08aa 0x38be6c4809d1b66 0x180c79f8ea9045d) (w 0x27422a8da91f36 0x14d43018416a4e3 0x9dc79f8ae908b2 0x38bc938846d0c9e)) (q (w 0x36a2574c09d1b12 0x2ba413c8f051e7e 0x72c04e85c724de 0x160455e4ae9839a) (w 0x1d444d587970ec2 0x13c70989ea957b 0x38be1f684929b13 0x3c1636686cb082d))) (q (q (w 0x72c938c3f30bb1 0x4892939d1df0d7e 0xd740e352258c22 0x49d65e78f06838f) (w 0x304061804100cd 0x30e0d58b388183 0x89413a81fd1279 0x49de384924e9673)) (q (w 0x18f28edc19923b5 0x430293cc1052382 0x81c78850c191fa 0xc1416182cd1fee) (w 0x1b64474527b8612 0x49fe04a924724fb 0x17641db83f31fc9 0x3f9616182cd1fee))))) (q (q (q (q (w 0x3b141395281860a 0x49ec93f92811d8b 0xc2418282c3059a 0x344762527b8446) (w 0xd4c13c4ec58586 0x247e48f8dd2a4ff 0x260e1cc89832151 0x237a940c637114d)) (q (w 0x18d431886d91c32 0x27ec16680250612 0x237c93f880091bf 0x27ec1828f0d0612) (w 0x30340da90d891bf 0x10b479650d99af6 0x57c6ac872c9e5b 0x224690388908e5b))) (q (q (w 0x472903c2231d89 0x491c2ea527f993e 0x481c16682c30d9e 0x175618488df060a) (w 0x28de3198a3709c9 0x481e22b858714b9 0x491e049822304f1 0x3f92941c4cb0969)) (q (w 0x49ec5188271040e 0xc1416182cd1fee 0x237c11185d50612 0x34b494186c084e3) (w 0x44de28a913691bf 0x211293dcfdf0d81 0x10442cf4eef9dde 0xf62941cdf115e6)))) (q (q (q (w 0x9c47f9528589de 0x2e2138c5d50d9e 0x3fda02cc00300b2 0x432205cc32f0ba6) (w 0xcbc05c8313199e 0x9c416182cd039e 0x11843a7817e8173 0xb0e58d809500d6)) (q (w 0x2142166c4471011 0x1186446883723e6 0x175624c853f1fad 0x21ea667c5031c85) (w 0x466c7895161a2c2 0x11fc859519b83fa 0x2cd2943c561036a 0x4a1c2c5858d0a2a))) (q (q (w 0xa544004b35981a 0x303619a9064852b 0x419260ecc1d23f1 0x32ea943c3290d2a) (w 0xca41638695234e 0x469e35a91a69977 0x6e4944c29f0759 0x296c595851aa517)) (q (w 0x4194555820909a2 0x4a3e5798120a51b 0x36e410d8b8f074d 0x3740c6529184ea) (w 0x2f4a949c09d12e6 0x321a1e4c15f0792 0x28c2643cd0106ee 0x45c54f8b37044e))))))))) (q (q (q (q (q (q (q (q (w 0x134449c4b37813a 0x1a22268c6bf1c66 0x13448fe52958006 0x31ec001809d24de) (w 0x1a22268c01b065a 0x2e0a344c04f1462 0x481a94bcf7f016e 0x48c78f4fe19fc2)) (q (w 0xa7c7f091fd1992 0x6c01181e504da 0x4a6e0f28800a533 0x3e6294ec4ef1c65) (w 0x336c3e24f99803a 0x43223e2c313061e 0xba40e78f0f12da 0xc3c7bd8de303b2))) (q (q (w 0x3dee00d832d0626 0x21021cfc39f039d 0x3b0c4b64e8d9d1a 0x477a4b6c01b065a) (w 0x46247b786ef05e6 0xcb476183a712da 0x45c268496d8036 0x47f4719893889a3)) (q (w 0x27e4682529f9e3e 0x3fb47f091fd2532 0x1a7468084d1253e 0x9a413691df05e6) (w 0x8c18481e51ede 0xa6414f801b065a 0x2ffc0d88fac89a3 0x941e680091fc2)))) (q (q (q (w 0x3e644fcc279240e 0xba435f927307e6 0x3c4c06f8d0123ce 0xcb426890392312) (w 0x472268c29f0036 0x37c44fc8025013a 0x32d41f985d90b7a 0x3c4c06f8d0123ce)) (q (w 0x6c19690392312 0x3dba2ecc6cb0b3e 0xcb426885d91bc2 0x134614c829f0036) (w 0x40e47b78695139d 0xa6414984d118c6 0xcb47bd880912da 0x109c22b44d18036))) (q (q (w 0x16c490345d988b2 0xcb45fb86bf12db 0x3e1c6b049f98036 0x221c7308a129a0b) (w 0x2744465883111e2 0x2fc452f86d70c56 0x124c34c84cb036e 0x16c422b85d90776)) (q (w 0x19ec68291fd0b9a 0xa946808f4513f2 0x7f42d081cf0496 0x200400d832d048e) (w 0x398446549d18612 0x221c47a8a130dae 0x18ac52f883111e2 0x132c3498bf111e3))))) (q (q (q (q (w 0x16c433d85d90776 0x20048fe8bf70b9a 0xe9c1c083830b42 0x1a92509c01b065a) (w 0x6e428a89f91e8a 0x73c50983a70706 0xcb44e883ad03c2 0x2004051880f0036)) (q (w 0x3fdc0db8e9a9427 0x72410186ef071e 0xe9c5098bb71d9e 0x6c19689d1075a) (w 0x1bbe18488010146 0xcb48ec89f9186d 0x41aa4e8c1cb0036 0x27e623c90bf2272))) (q (q (w 0x274431588d70372 0x28c37781cb03da 0x2fc2377c0231002 0x49ec8fb899f1dca) (w 0x1c0268fcd1fbe 0x78461b8187013e 0x28c4808023065a 0x2b468049d19002)) (q (w 0x6e47e64a13991e 0x203a6b0c0a31a0b 0x2c42288d030b1a 0xfcc2d88d61164e) (w 0x7b41798f9717ee 0x8c40080a30396 0x6c37789d11426 0x358478187ae8163)))) (q (q (q (w 0x1bbc4e88a130162 0x2c6400801b065a 0xa946808c632311 0xcb46da81ad0556) (w 0x92c63142a5a072 0x3c0c68083ad2312 0x3414377d039065a 0x2dda3d7c01b0146)) (q (w 0x9449c49d1a0b6 0x2fdc93d85151e1a 0x3d147894a138cd2 0x6c1968c8f22be) (w 0x1ebe40080b10f5e 0x37c00d832d1425 0x1ebc7a291889427 0x2c6058801b065a))) (q (q (w 0x6c2888f0b09e9 0xeb40fe8c368f5f 0x2fdc33d88f0986f 0x30dc51281b70b0e) (w 0x7a42d087af1002 0x1b4486491bb0b62 0xc4c52f86cb061e 0x1ebe00d832d0162)) (q (w 0x6e423c8be9144d 0x30dc0d887ae91e3 0x46ec2e685b111e2 0x297c36586d12192) (w 0xcb4058830f0626 0x2004051880f0036 0x2c62688801223a 0x2742268c1b11fbd)))))) (q (q (q (q (q (w 0x40e418982b901f2 0x3b3481c47af865a 0x23c6163907d227e 0x48a40c3928508ad) (w 0xc9c86883a8986f 0xc9c5f283ac864f 0x19cc8d791569a0b 0x19a45fb82d50da2)) (q (w 0x311a6b0c01b01be 0x323c3278c371426 0x34146b090d1058e 0x41945fb86bf0ba2) (w 0x40e418980df0cd2 0x2c400d80a3065a 0x41943278fd481bf 0xb1416382e90cde))) (q (q (w 0x2892184c32d0612 0x146a509c11d09de 0x61c08b8b231c36 0x2ac426880091426) (w 0x11542fb8d0a9427 0x284c003810d013e 0x419434e8ab117ea 0x91c5c6802322fe)) (q (w 0xcb41588309061e 0xbcc8328bb68613 0xcb41848c8f05ca 0x1b4c23690b88613) (w 0x44c432a8f0d0da2 0x469487b825319da 0x2f941968c8f039e 0x340410683ac9427)))) (q (q (q (w 0x6c1968a130612 0x37e058880101be 0x14ac92d836911a1 0x1c8c3ab8a050686) (w 0x3c8a184d003201a 0xab400d8d630da2 0x268206fc0b101be 0x2674495858d0e2a)) (q (w 0x165400d492b88ee 0x37e40480b101be 0x34041d6820d17c9 0x42a2106c32d12f6) (w 0xd0c4bdcfcf0cba 0x1c8c3ab8a050fa6 0x267629f894b026a 0x3d0a509c32d0035))) (q (q (w 0x23c22b4b8d9e1e 0x2fdc9428edf037a 0x78c18785d124de 0x108c7cb82f306fa) (w 0x3b0c1d689ed21a2 0x2f9600d82a11426 0x91412989d31dc5 0x27b45f281cf21ba)) (q (w 0x2f961508a13075a 0xe7c3688c2b0035 0xa845f281cb0392 0x1d4307839e97cb) (w 0x3d5a03ac2a10396 0x176c1db8a5b07d2 0x195486286111ea6 0x469c36e4c3788ee))))) (q (q (q (q (w 0x166c53c907517ee 0x73c21182f3186e 0x19541298075171a 0x2f9423b90c5036e) (w 0x284c4f683ad1d86 0x2c406f82a11012 0x3f92058c6cf00eb 0x323c8ac8cdd2022)) (q (w 0x3fe440040df865a 0xc340f289489427 0x284c36c8cdb0172 0x1d4058801b065a) (w 0x4747928cc88163 0x1b6c7f484d111be 0x23c434d869d04d2 0x7940e783711e9e))) (q (q (w 0xc340ec8f6f03c6 0x336c3e281b104e2 0x6c3e2c32d190e 0x2f52058c0b100ea) (w 0x2c47f948df8b62 0x9c418940b180ea 0x284e196903911e3 0x269a5c6c6d500e9)) (q (w 0x41946ab8cd509a2 0x91c2cf88b522fe 0xdc47a786d913da 0xc3c5c68c2b039e) (w 0x284c7e080b903be 0x1d41968c870b2a 0x200203ac01b0162 0x59440740b18c6a)))) (q (q (q (w 0x77e281857c82cb 0x2152123c8f10619 0x289242ac43d193e 0x64c3f548b5a3d2) (w 0x1f863f08823107a 0x21f23f5c3b9195d 0x11c400b48f18b2a 0x238609d88e0802f)) (q (w 0x366a4d3c21d23fd 0x72402c4b8d8d9e 0x2f5654f8e8c80b3 0x2ec2377cc870ddd) (w 0x5e403d4be59842 0x1fb62a987ec80f7 0x31aa45dc1e31175 0xed421a4c2188ee))) (q (q (w 0x1a260248688886b 0x495a45ac0031169 0xa743d24c2b89ba 0x264e4c98b7c8f4b) (w 0x115213ec39304f9 0x181261bc479011a 0x13476486530b5e 0x87c13986131b1a)) (q (w 0x9494e4c6b852e 0x4e3548012990f 0x3392344c0030d11 0xf344c94caf8652) (w 0x332614c8e089327 0x200242dc5c710b5 0x140c72c4cd593a6 0x2b1e563883899bb))))))) (q (q (q (q (q (q (w 0x75a672c97703bd 0x285c40041d78e06 0x341613d9072942f 0x371a6b0c8fd133d) (w 0x34ec22a4d9b88de 0x19ac2794d3b91fe 0x37860db858a9b6b 0x2002704c4991fad)) (q (w 0x2b3c1d54e619b1a 0x46b41d54e8d8526 0x12646b54e9b854e 0x3b3e0c988289d9b) (w 0x14b42938125207d 0x3c0e31b80749dcb 0x466a785c43d0fc9 0x3c960e5801b065a))) (q (q (w 0x443a0ecc1d91001 0x6c19685cf0d22 0x237a792cf250d23 0x2cfc70c48df87d2) (w 0x72c6a58caf058e 0xc4c81c8075087a 0x28627a1c01b065a 0xc9c1798f971ede)) (q (w 0xeb41258075039e 0xc9e00d8d01065a 0x19b45e48e1f00e9 0x404481c82070d7e) (w 0xc9c19683ad03fa 0x3c2c03a43278036 0x28660f291768cdb 0x221c47a884b0f5e)))) (q (q (q (w 0x64400d80751062 0x19b419381b70362 0x2a9a193c0750c52 0x1ebe7e185bd0bfe) (w 0xcb41938a19048d 0x3d2785c0750036 0x37a07ac01b1dea 0x3c2c193801b0f8a)) (q (w 0xdc436a8ed081bf 0xc9c1238f0b01be 0x3d7206fc01b065a 0x3c9465781cf1e1e) (w 0xc9e00d832d13ba 0x1d23e2c6cf01bd 0x1b2c7a149dda2ee 0x32be78781e5039e))) (q (q (w 0xcb43e28f2513ba 0x1f1633680df0036 0x3b541c18691039d 0x19b43e28c8f1e82) (w 0x37e00d832d01be 0xe0c0e786910fc9 0xcb476a8f41191e 0x1a4603a843d0036)) (q (w 0x3c9400d832d195d 0x1d48bb8691064e 0x37c7b243278d9e 0x3c3401287ae8d23) (w 0x3fbc6f18a1317da 0x19b400d832d03ca 0x274441546918d22 0xae407c81b31f0a))))) (q (q (q (q (w 0x40e418986ef054a 0x2204053801b065a 0x6c50986ef0322 0x29843688f128367) (w 0x6c509832d22be 0x200405188dd0366 0x46220d9c0df064e 0x6cc5308c8f0da2)) (q (w 0x37c19688010146 0x212a051c01b1426 0x14e440786290586 0x2c6c93f80410876) (w 0x167c2f885fd0402 0x479c0c88b3f0b7a 0x273c6318d01091e 0x52c1498a29053e))) (q (q (w 0xc4c07c80a31d86 0xcb403a843d2072 0x1c00180df0036 0x19b450c866d0d22) (w 0x9ec53940a380ea 0x28c7e889ec81bf 0x52e00d832d048e 0x43dc42d41b393ba)) (q (w 0x104c2408dd0854b 0x87c63586550c0a 0x3fdc0e785d10c26 0x1b5c2ca8075087a) (w 0x3b0c368859d1ac6 0x3c0c40080a30542 0x39ea161c01b065a 0xc9e00488a9059e)))) (q (q (q (w 0x2b3c1298f6b0ca9 0xa841d689ed21ba 0x6c1968f031002 0x390c41344138146) (w 0x1e440048fed1186 0x16545ea817f1206 0x200415083ad0322 0x1ac40780a31e06)) (q (w 0xcb418780f91e1a 0x3b9c374443b8036 0x1b5c531881b146e 0x146c1dc86210da2) (w 0x1954303843b09ba 0x13f40de8081015e 0xc3c2e88bf701f2 0xe3c2118f9705e6))) (q (q (w 0xd6c761859500ea 0x200415083ad13da 0x6c19681b31e06 0x73a040c4130146) (w 0x204644837d1992 0x27b403a843d1e1a 0xcb40518f031002 0x2f2040c4130036)) (q (w 0x47dc0228c9f0902 0x1ca48118a48817b 0x1b5c531857d0f36 0xbc0de80bd045e) (w 0xc3c5fb80f909fa 0x108c1be8f9705e6 0x9d452b81e3039e 0x10f4209808104ee)))))) (q (q (q (q (q (w 0x6444f6859500ea 0x3c0c40082a1075a 0x6c19680a30366 0x188432a402f901e) (w 0x146c1dc84911b46 0xc3c2e88bf7022e 0x73c2118f9705e6 0x1d421e8275159e)) (q (w 0x6a455781ad13da 0x200415083ad005e 0xcb42ca81b31e06 0xc9a040c0a30036) (w 0x317c6e8848b0f9a 0x73c16182530caa 0x614048830f0846 0x2abc0408f0d030e))) (q (q (w 0xeb401781ad0352 0x3c0c40082a113da 0xcb403a843d0366 0xbe00d80a30b2a) (w 0x161c595869317ed 0xb540e782530caa 0x52c4f6802f0846 0xcb405182a1075a)) (q (w 0x11f43ba40818036 0x134408e925517be 0x2840038081061e 0xeb476181b11992) (w 0x10f4150928b1a3e 0x3c3401780a300ea 0x6a040c01b065a 0x45da05ec0a3041a)))) (q (q (q (w 0x1d605180750542 0x91405180811b19 0x52e00d8075191e 0x28c2ca8fc10171) (w 0x52c4ee40b98036 0xb940db80b9071e 0x2f403a8c8f0b2a 0x2e600d80a3005e)) (q (w 0x28c77f85870cad 0x6c03a802f017a 0x1c6d1822e8367 0x9d45fb927b0b0e) (w 0x3d40e7808105e6 0x28c0d985d319da 0x323c01780bd0362 0xc3c186802300ea))) (q (q (w 0xbe00d832d0172 0xbc0e4814b176d 0x1d464780b9054a 0x6c19680a30b2a) (w 0x15fa017c8070037 0x127c27a40759c7a 0x45a44074081822e 0x14a43c3817c8147)) (q (w 0x2f602f81748173 0x58c0ae804302ed 0x16f401184f681eb 0x81c6db414b87a6) (w 0x4424400415d9b42 0x2144261883c8367 0x21ea106c8431076 0xb0e41f88a5026a))))) (q (q (q (q (w 0x203c0c88eb51179 0xb9610f91ce85ab 0x282193c1fd0f75 0x213a196c005000e) (w 0x496443143d3958e 0x10ee31488f28827 0x1f8a247c31f1961 0x134641e884b051e)) (q (w 0x14fc459420d841a 0x3d607a817089ef 0x239227bc4f71149 0x248a2cec8b10c66) (w 0x389c835466d86c6 0x1a467598479186e 0x1622377c47717fd 0x13a23c3cb030a1e))) (q (q (w 0x16223d7c3011366 0x48746cf80171a9a 0x1eee2e384770fd6 0x225a3e2c2b91385) (w 0x354a42dc89b0c4e 0x43a245ec4cf11fa 0x18448d14923853a 0xfe611383f893bb)) (q (w 0x15f42c0845f0a91 0xd0401d8c8a88bf 0x45c3ff4a138686 0x28a618b830f1433) (w 0x2bfa076c3df01d9 0x28861e28ab11442 0x2da251bd1a91a31 0x19e2524c6510de2)))) (q (q (q (w 0x3424167832b0d72 0x12b4181859b0e8a 0x32aa195cd09059e 0x4612256c5c7117a) (w 0x181c5454679857a 0x1d1632b86550b7e 0x295e2888971175d 0x18b44d08c691025)) (q (w 0x2a2e15f8811102a 0x3e8423b86cb14ed 0x2cec54585530ac6 0x2abe00d88029517) (w 0x1b3c15b90d90715 0x1adc37c839d05d6 0x352c0e7438b840e 0x81c4d0838b158f))) (q (q (w 0x3c5a1c5c5cd0b8e 0x11dc74c4b1b8d96 0x16243658b1b052e 0x2ede3648816975f) (w 0x20225eac63310dd 0x20544d08629002e 0x2ebc1278a8b21ae 0x2f7e18f8870975f)) (q (w 0x21fc09488b71041 0x64c41748b7a006 0xac0604bf78fea 0x47440bd402b8556) (w 0x30de14b8e988183 0x223a631c78b115d 0x441a634c82506c2 0x2f9c56a4c6b855a)))))))) (q (q (q (q (q (q (q (w 0x1c2c39187572002 0x28bc4004be78e4a 0x36fc31e881e9913 0x32be27e8dd2991f) (w 0x267c22b804d1ff9 0x10ec458404d8786 0x332608f80e88877 0xe5c2bf80ed0af9)) (q (w 0x1c6c3b087910732 0x3b61b087231206 0x126469f8a071ad5 0x33b632d8cac940f) (w 0x2532680c3311d49 0x82268cc1910b1a 0x253268fced90862 0x48926a5c19118fa))) (q (q (w 0xf7c6174d4d8772 0x203c0d188069aa7 0x2e2c42241a38ffa 0x9c42c4da390da) (w 0x216604e8279128e 0xd126dbc26b1001 0x2e0c1284bf397e6 0x3b640fe90149c4f)) (q (w 0x2e244a64e439c3a 0x344273dc1910c8a 0x15442a785530dae 0x1fdc0cc884a8a9f) (w 0x436c40341999136 0x12643da8fce9d4b 0x3ace2088d928f6b 0x37f2768cffd079a)))) (q (q (q (w 0x1c3c1a04ed58cfa 0x25c75c4ee78f36 0x3bd67b382769d73 0x2e260a090351711) (w 0x6c0c88f5b2035 0x126409a852c9dff 0x3c0e0898e8a8a5b 0x4812785c4fd1a81)) (q (w 0x349c1b94f0d8136 0x3c3636a8f0d0b3e 0x1b5469386d90b3d 0x176c1f989709e1f) (w 0x415c40045d78bae 0x200478786f69e27 0x42c46ac858a9e1f 0x1ffa7a0d0b31e4b))) (q (q (w 0x3c347874f439d4a 0xc541058ccc9e1b 0x39a40e74f0f8626 0x26c0f180031e1a) (w 0xa746958b3a9e8b 0x78c13b8f45040e 0x37ec1864f458136 0x37ee0f18f450652)) (q (w 0x2ce05b80b302d9 0x18048f38d2724e1 0x6c15b80b308a6 0x72c04d827721f6) (w 0xc341738fdd21a2 0x2bb27a7c1e30652 0x6c7a791192206 0xb9c17490d11cd2))))) (q (q (q (q (w 0x3f7455d9133061a 0x3e5404d81e3154e 0xc0028f450652 0x27443ff4aed9e1a) (w 0x2bb440d87fd100a 0x147ca8eff1bf6 0xc3415c831301f2 0x78c7868f450652)) (q (w 0x26c55386cb0006 0x2bb600181e31e1a 0x23626fdc5c71a55 0xf4455d8dfb0136) (w 0x1b4e69386d30b3e 0x2d2463b899312c1 0x44d24c9c1e90006 0x37ec7868d2720aa))) (q (q (w 0xf440f48e5f0006 0x9843658a0a98ef 0x18ac44388cb1096 0x479c0e74a0b9002) (w 0x173c0f490fb043e 0x349c63b859f1a56 0x282c31581989e8b 0x356423c8f451002)) (q (w 0xbc69585a10036 0x7a49148d270b3e 0x37ec3698f0d18ee 0x282e57688d88333) (w 0x37ec36989930332 0x1b4c4c98a0a8333 0x28d45f446d39bf6 0x343c53583bb161a)))) (q (q (q (w 0x167c91481990da6 0x349c2e68f0d18ee 0x6c0f483d11a56 0x7a62e889008333) (w 0x1b4e28b8bd3200d 0x46d2334c0050cd1 0x7c188499382be 0x1a4c3348993003a)) (q (w 0x2248e38a348cd3 0x3c848de49938b1e 0x264c1e48a0b8006 0x19a435c86b70b12) (w 0x66400d869302be 0x2a9c68589008cd3 0x16240138fdd0d76 0x1b2450584571746))) (q (q (w 0x57c00181990792 0x20040cc86d28793 0x35ea35cc3c90136 0x163c2c481bb03d2) (w 0x22404d86b90d7a 0x66400d815f0792 0x1b4420b40898cd2 0xee428a8b171756)) (q (w 0x6640018089076e 0x241448340898cd2 0xfec5d541e99962 0x205c3139217102a) (w 0x202c3918a051022 0x1438943c98332 0x5ec07c80b10a2b 0x66409a83c91022)))))) (q (q (q (q (q (w 0x2a9c3018ba68793 0x26c0f190fb0a2a 0xf2446346698006 0x18d40448199108e) (w 0x201404486691002 0x6447a0916c8113 0x22600d80890793 0x3c0a334c5111add)) (q (w 0xc0448f5b119a 0x2e8a044c669000a 0x2247ad858711f2 0x6644a446b99e1a) (w 0x1b4e78680890dae 0x1ae4369854f15c5 0x41c22a7cf0d0112 0x46a4571813912c6))) (q (q (w 0x2242a786d320c6 0x6c21e86691e1a 0x7455040898332 0x19a613088c68a9f) (w 0x2bb440081990ded 0x211a369c0890d73 0x1c4e40d86698cd2 0x298c12183090ffd)) (q (w 0x3dc188816f0572 0x1b5465d86bb2266 0x34b42cd86510d92 0x10ac2168eff1002) (w 0x6fc1fd84051a1e 0x1ac04c809b003e 0x327c28984951626 0x37ac4bc8dc71746)))) (q (q (q (w 0x35bc08c83cf1616 0x66400d80050da6 0x327c6b7401f8112 0x22435c801f08da) (w 0xa405a8456803f 0x35bc08c83cf14ba 0x26c0f1827715da 0x7c480801f0112)) (q (w 0xc496401f8332 0xc04a8e668053 0x132c20488aa8113 0x15205ac4f30eea) (w 0x2e0c204805b17fe 0x43fc40e40558106 0x6660e58b0080b7 0x3e0a121c62f1049))) (q (q (w 0x2092184c5b70416 0x1f7455146b9811e 0x1b26936876109be 0x190632086471921) (w 0x1cc2323c2a11f1d 0x25dc65846d3811a 0x3c74930892e919b 0x4546738df71bce)) (q (w 0xf946da8c5491f3 0xeec66f8adb0776 0x327c5fe8bcf1422 0x49221f2c5c71a3e) (w 0xf346738df10c9e 0x258e0db8c7e925b 0x37dc67f802312f1 0x17641dd49779be2))))) (q (q (q (q (w 0x33dc48b8d029327 0x3f641e68451009a 0x2ac447e8b4e922f 0x163a505cfd9122e) (w 0x34543624a118a22 0x4f412845d38ba6 0x2bb64f280089543 0x2c0647a828f0ff5)) (q (w 0x3e2a4c9c3cd1325 0x127c4c94b0b8352 0x3aa464c4b1397e2 0x483472e8021004a) (w 0xc9c5e2402183ca 0x3db2193cf95062a 0x6bc8264b4f8356 0xc9e1348326974f))) (q (q (w 0x6340c781a91825 0x6a47424bc5822a 0x9dc6c381ee97a7 0x6c14f808b035a) (w 0x6c0904c77800a 0x1c72599cb3312ce 0x122a648c24521ee 0x167c65b8d57089a)) (q (w 0x86c8e78d8d0daa 0x3634057833b0392 0x10c410d8c3919b6 0x6c329865714e6) (w 0x213454a856e99b7 0x1b5436f8849142a 0x50c1ab8b428adf 0x18bc8758808909b)))) (q (q (q (w 0x295250ac8130012 0x1e544868ee91c1a 0x34ba52ac6df22f6 0x337472c880b09fa) (w 0x337e29f88170cfa 0x37c41e6826f0f8d 0x295466f881899ff 0xd64111880f142a)) (q (w 0x29e421186d5109a 0xc5c105833b0672 0x6c0de837513da 0x1b7c0c88cdb0b7e) (w 0xc5c36a8a54837b 0x1b7c8e48db913da 0x452c407885f0322 0x336c2df81bd1e52))) (q (q (w 0x27b20dec6df0a4a 0x171c6dc91cf1d4e 0x336c00d81bd1e46 0x30e481941bd8dbe) (w 0x4072426c3ad164e 0x2064409800919be 0x29e404386d5101e 0x6f45258191171e)) (q (w 0x336c105884d062e 0x171c38e40878dbe 0x6c043821b0676 0x217a043c6df19b6) (w 0x36e48e48f1d011e 0x21340de808713da 0x13ea043c6df19b6 0x23e412841bd830e))))))) (q (q (q (q (w 0x452c6c58f7f1b12 0x946511809d13a6 0x217a50ac5c710bd 0x18944764a23813a) (w 0x5ec037906094ab 0x1b2c870406f82fe 0x16e62f985b89873 0x148c66dce850011)) (q (w 0x42949284cdf810a 0x34ae04c8bc49a2b 0x423c2a890ad15e9 0x103457f8af48aa3) (w 0x356609e89da9a5f 0x361e13b91191ba9 0x172c0ee829d2485 0x21e15080869b13))) (q (q (w 0x24f26c5c26914e5 0x1eaa6dac023003a 0x86610c860d0e82 0x100a20ac41508ad) (w 0x14ac11b803500ae 0x1d5c5028167068a 0x44e42c740358e36 0x8de0e4908c80af)) (q (w 0x100e8fc85c711ed 0x1f1a306c2e31385 0x1e9a3a0c45900a6 0x79465c47a78b8e) (w 0x9dc79f84568f57 0x375625d80089973 0x10341e7809b08b1 0x93c3268a649bcf)))) (q (q (q (w 0x2bf45a686cb0c0a 0x32e432b464d963e 0x171c22685b494cb 0xf1c6e44b4d8412) (w 0x139c54385809973 0x1c9448189b50f22 0x37ae03991e4950f 0x81e10381fd0b75)) (q (w 0x11ae583846b1a1d 0x115c5d7875f0715 0x339c743921f0a22 0x3baa1c5c59f079a) (w 0x3aac19c45bb8a22 0xeac59383ad1ce6 0x1b5c8694baf8036 0x16bc23e84770c0a))) (q (q (w 0x86223ec6530caa 0x14ac11c803f083a 0x32cc3b0898b0cda 0x82486288f6807f) (w 0x192c38e42198b8e 0x26661da89988b5f 0x3b1a6fdc4990ef1 0xb1e7f78ec3058e)) (q (w 0x461a706d0f70719 0x2042733c15f1656 0x18bc31688090bce 0x19443f5842b1026) (w 0xbcf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,1035928528602734689),(11,1121523315909451977),(12,13423141001),(13,1581239),(15,136903090692231),(16,599232802819099002784970039455),(20,8634008573885799587975),(21,4300385880692834866341770484220049),(22,104580053358461655569883162),(23,1499200),(25,4612122900030191558685),(26,4649849668905177246855952763819621033412083729),(30,19109802627395240610011181250073182240),(31,1393949039022681677936019624959045249339228186),(38,8523368657784785199302),(42,936862535705043083),(43,8302030243050049241230),(44,6494033124651959435403),(45,711654507393851420),(46,66497856833785376934101131),(52,40047192331988312521137636160897663115),(55,117578587760862821385158673),(58,12987642854850899345440),(61,708167596529302768272017711126),(62,23575750664013640577925126),(64,8966090515554149785759),(66,968361891486376071),(67,596757829361011390874142089307),(68,8486434621845811880075),(81,123155906789409),(82,76473487377727441545355410),(84,537329149327595157081480634511),(85,8523413676186657964167),(88,1425511),(89,63173310847859545213141137),(90,5050926654774266365506549070626955),(92,27808651527870649867649038),(94,66497856833785376934101137),(96,27808651527870649867649046),(97,1013430875927601309),(99,309514329630138465305336471574),(100,8486484144393913065499),(101,874013476387037888069861900317),(104,1085468127255675049),(105,28110587807869520008265734),(107,8117414157133615882380),(111,9298244509318241419313),(117,16108011707),(118,710606902395427608525661249562),(122,4462669911486872350414054800654482),(125,1751930493697449994),(132,123154966519841),(133,9150670557278186627245),(143,117659959279767),(145,9187568539678377894089),(155,1824007880823758854),(156,626472924402976964624937893966),(165,8523413694331284504711),(174,1040455770481967273),(175,123709286916303),(178,123158187483167),(180,623989789920938291659305222299),(204,1080969475833340048),(208,85771571437601),(209,123158188490785),(217,842268247806033966),(222,7933045816479311978639),(227,14905261979072161218600),(235,252565158260658866960564805638),(236,100616656707630),(237,1085463728806281351),(239,12987052816778924843040),(244,309512515282083774287235506198),(253,33853797224871843798065196),(256,1058442130840871051),(259,127006882013353),(260,1121528813870252208),(262,343044507118220237439298888728319677956126),(263,12987016787981636984849),(266,126458871267424),(267,309521584070576447957808676896),(268,75264524642109967967109296),(272,1085468127255666827),(283,8634125667475641458857),(285,4612122915974116999197),(286,126456319918127),(287,1414190210337841178),(289,113260167520284),(291,1121499123901980838),(296,337600155725604773482646499677927244161183),(298,71636972226331059042861204),(299,66499000698579723998519450),(304,37782289463144991374442527),(312,1121499123834839191),(318,517249968773450285720801619279105248075823),(319,1058459725644292241),(321,96722588789153246367678496),(322,1080969473349263407),(324,1842034374364004401),(325,117277610963797497126060049),(326,37783396492999085485940824),(328,33851841631294956146851856),(330,97318390079534),(338,76171514199764861837574320),(343,9334980341787861852207),(346,8892344067806324850833),(351,1884273),(352,86867928686625),(353,8043708259925788049435),(355,8966203114338980913327),(357,282266651374322594358569009170),(358,62263258792884897795268634),(360,7121280982050149761170),(362,9187487451792253632545),(364,7121253956603356496011),(365,71333560143779537324466315),(367,4612122915974116933661),(368,114859759342597481028821024),(370,71032878224385271357874344),(375,9187523502581048852648),(385,8966158069548157690003),(388,9150666051479267647654),(389,131956831895610),(397,1842038771873669164),(403,453139555803097756709925568650),(405,8966171580347039801491),(406,927828394523099279),(411,136352328261814),(413,136351858475181),(420,1414224295265525810),(426,128658296782878),(434,8633724803119682150415),(441,1917158),(453,42041744304103997725664671455841231023),(463,70729023460508926341406892),(471,8892199941622528737425),(472,1121515068766822581),(473,216059672625224),(479,2535600816706162261670368614023197),(481,972895730972352647),(484,9187491972435854737441),(489,9150449851754554531870),(491,67706930164301650977751182),(498,9187573055923462791344),(501,1544788004408262688),(504,133606837706953),(507,86867257516055),(508,594282250333222840224126910603),(512,12765628834200420605963),(513,75264524642109967228846253),(521,9150449853955188408377),(522,72846303964405995347959950),(529,1085473625216540847),(538,1117025214175879373),(541,136355549659256),(547,29319845736435318991872026),(559,123323420671523352985853984),(560,708177871660773688811612012558),(564,15436726319),(565,8670983143871089336518),(567,116562259992721),(574,4888645093211510583189242364878991),(575,123709286916241),(579,1085494517279613073),(583,96718677800160054364004384),(584,1008923428546789520),(592,37783211921949166131413024),(598,76171514204273961841959112),(605,8523382168583599734931),(606,57491484122092335728539755907505143818),(607,11585046203638290464813),(609,309514329630138468605683433504),(610,9335137998015349260457),(616,8855301933380122583070),(619,56826155070416369027793036),(629,977399330801049742),(635,9298140911124588765262),(650,8929061901823173116039),(652,1117015867454570701),(654,136354476007638),(656,1013430876330262673),(657,87421711687819),(662,104576326557677776622018591),(676,1837537373954220104),(679,114363102060679),(680,1121528813467689120),(684,121510733349021),(695,69291039897282906986735162331421663262),(696,1135030266232520860),(697,12987016787981636993041),(714,139104932995265),(718,136354878570616),(721,126456722620463),(723,37222846517228019213326998165016182928),(727,72846525437937515333279914),(732,71637525826843542858285222),(733,8855486617803384610984),(736,36573880323514957748928556),(738,14462751814677760114728),(745,1121528812863619241),(746,2535585955985303265378411156332566),(747,74961998034796980729086112),(748,113813212414094),(753,940939006552453628518105317402),(755,8892375602351042068685),(756,63145348290970494991996903881989120026),(765,1058442681200550027),(774,8523229028602338467990),(780,6752319075129433923726),(796,14462751815227515977774),(798,10551929453568162258958),(800,37783101264017565484982304),(801,36574175444400737622622240),(802,1008911880117420065),(803,72846414644862741695029414),(806,4908925018471532818220628571381919),(817,13651113095329869389874),(820,4665493998454194643506903682244640),(822,37782916774043986778521632),(823,1121523862846480534),(826,1085495066498539680),(828,37783396492986988307603485),(831,13872496542212319518776),(835,9150666047630171045977),(836,7896138809287613046923),(837,15705161775),(838,37481017459623294560436276),(839,61479310120983581885907971940762877992),(840,623989789920897730672067838097),(848,986376289995858059),(851,1085481322938507406),(860,6457063067064403083292),(865,1121530461661241528),(868,3579439765654531617179110517549393493321203744),(873,8523364149783822516369),(883,8523224525001301680266),(887,1085491219147350155),(890,117659959279639),(891,1884207),(893,213856219643910),(894,8486466158039661658246),(895,1089990971020664967),(896,213308745809960),(897,162183602864200),(898,222652312666118),(899,37782510950181810334679046),(900,224853617901608),(901,3449143),(902,3514655),(903,3547451),(904,37782916774058281973399612),(905,5111736738430579021288643240517664),(906,9335137988668561154249),(907,1117019163707097185),(908,9335174030110903435433),(909,3416349),(910,8597218666330316988586),(911,869290946491195534),(912,76171219020334487509377243),(915,74961665804228828026634297),(916,3547423),(917,33853944816841031007174696),(918,76473745650164372164190415),(919,3187043),(920,1040449725315334286),(921,162181455118376),(922,14020088505352482938909),(923,3219811),(925,36574286156395326617550880),(926,32038452888361113923944458),(928,8634058125027579355278),(929,1058459725174284427),(930,596749969571990183645884940344),(931,12987052816778589241376),(932,869298093920878737),(933,2892087),(935,1292586425543950368),(937,3547447),(938,3383611),(939,3416379),(942,1711498158918041660),(943,130307833077937),(948,3547457),(949,222656742391880),(950,195168951697480),(951,64685206127272410331078795),(952,1022601344229814078840305811543),(953,224306009833544),(954,9187564034978970435768),(955,1884334),(956,19109802617489906538005272892369387551),(957,3383639),(959,284755528881373903497283764246),(960,3514711),(962,1085497268139204777),(963,614091105974079552172769075408),(965,3514715),(967,103915929821352),(971,3514721),(972,623996742093032377856596467912),(974,623996742093032377856596476104),(975,11585118278274758623261),(978,72846304045474638944657577),(979,76171514199766513923522731),(980,14905473674646081077292),(981,8523238035801190350995),(982,102266997989527),(983,26297162157928486757777430),(984,13688047119174080364604),(985,3416435),(986,299616249518986732075724759071),(989,9187564045425673248975),(990,1085497268072161446),(991,11806208973589243494429),(994,1040432130981806131),(995,8634058125027579117706),(998,132505983885488),(999,126457663143994),(1001,3416445),(1002,9150593984536695742522),(1006,3383667),(1008,864778000343892001),(1010,16108011726),(1013,1085496718383653069),(1014,1085494518890602715),(1049,981871590654828571),(1062,8892380088356604084384),(1065,113262583988288),(1066,76473745654659724246352064),(1067,128657894260832),(1068,579425459663898571157869510815),(1069,131956831944768),(1070,37783211917454912755327005),(1071,15705358542),(1072,138553901826172),(1076,139104396050625),(1086,9335174030109896605774),(1092,1085496716705276043),(1096,846816881224440323224990384150),(1102,1085487920612253835),(1105,7018337710537631101633530939990094),(1108,116010826260627),(1109,1085484072322023622),(1110,1008893188419747873),(1111,1059731987518848873676346228762),(1114,7674777888649368551563),(1115,8043618172539943247899),(1116,67706930236360894685855894),(1117,120408805597319),(1118,1085495068377948360),(1119,1687665),(1126,13023964301730452537376),(1132,1966254),(1135,131957033328807),(1136,824246153520504977),(1137,1884347),(1140,16108044494),(1141,1013397337870090382),(1144,1139547611097399374),(1147,8560329705974331482318),(1148,41210753665564720753453910325527167115),(1150,14832836817),(1151,113813011112078),(1152,16108011694),(1153,3383583),(1154,2629919),(1155,10551947470165694996502),(1156,932357836364963985),(1157,1292568830941724704),(1158,3449209),(1159,3088705),(1160,596758433233301089616807788576),(1161,8264979067335235330075),(1162,85766269542459),(1163,8966158072847431033040),(1164,29319698112917294823981078),(1165,36574286124865180886564896),(1166,83022926962826),(1167,10588994101595125514272),(1168,3088695),(1169,1121528812326477993),(1170,2892091),(1171,8855473062466563088465),(1172,8855148803293056737310),(1173,1139543211977072800),(1174,72846304045475188767637681),(1175,1117024664621293736),(1176,9150666051479267770566),(1177,113809252556943),(1178,111610229284998),(1179,1044962122311065775),(1180,977397681265098894),(1181,954876934080757899),(1182,1058448728514674830),(1183,86441553801713007995387935),(1184,708131022280062442320593084447),(1185,8855301932278463569979),(1186,1966183),(1187,8486322025257252274310),(1188,16108044518),(1189,10551947470165694996494),(1190,1008911880251637793),(1191,8043712770668483002454),(1192,1013423728900579470),(1193,1013406134097330321),(1194,968374535870169230),(1195,11437526296992653131814),(1196,136355079839911),(1197,11806479192865622130736),(1198,132506722082992),(1199,76171182131349388753494155),(1200,8929206034605582499975),(1201,8892344074404871282845),(1202,2629947),(1203,1013416029701980302),(1204,19647258394216945615552526),(1205,842269349062525062),(1206,4868355254758180790965210977534094),(1207,86446239585456102966550550),(1208,1085491219751624864),(1209,932341340871843994),(1210,9298010295746184970396),(1211,69823804979453883109982376),(1212,968387729405624455),(1213,517286689366230118061172669833153459150879),(1214,1085491219751575712),(1215,8929174493463661822102),(1216,11806461178465904492561),(1217,309520072249192106574746091552),(1218,309521584070549411513952895005),(1219,707150362641645626),(1220,102814874558598),(1221,3383643),(1222,1589821252104241226),(1223,11621863147636018077725),(1224,2580767),(1225,8523364152535823220878),(1226,29319845686888028321480733),(1227,87421711769734),(1228,9335169526511208890573),(1229,1013430327178813600),(1230,2535585955985303143781221217329166),(1231,1040449725382910154),(1232,139103322218696),(1233,1094495120471548102),(1234,67705712620638843091812430),(1235,1085463729074856075),(1236,120407194820742),(1237,3383607),(1238,36574286156372784414244886),(1239,309521584070535900715876286496),(1240,2629943),(1241,2810167),(1242,3449175),(1243,1292581477406097430),(1244,26599578080260235488083990),(1245,2547999),(1246,1292563332980850710),(1247,869290946961080477),(1248,1139516820342284448),(1249,1040432131183337622),(1250,139103053766856),(1251,9150593984536427307062),(1252,2892119),(1253,1013431426891743432),(1254,932333094467510411),(1255,106114953126063),(1256,37781108803955435071840278),(1257,932341891634380959),(1258,213310893555784),(1259,131955221053470),(1260,932341341542989963),(1261,788217906391629963),(1262,9187564045424129581225),(1263,29319845722916825407553568),(1264,102815008776326),(1265,1687655),(1266,788217356300238987),(1267,842269348257251467),(1268,7084265876919165763648),(1269,932341340804694166),(1270,1085473625686343855),(1271,1794162),(1272,1425515),(1273,1917102),(1274,2580791),(1275,34758831188952051053969430),(1276,8301967184405774606478),(1277,842273747645841542),(1278,10671480945),(1279,986406526632845459),(1280,8080624277619236593798),(1281,1139543211977187537),(1282,3416411),(1283,284754017687192385712879280150),(1284,1544785255830536218),(1285,8966203114341464228055),(1286,1008911880251736097),(1287,9298028305192797995054),(1288,1121520016703488160),(1289,6368939076971017257972522568499240),(1290,1121528814071783630),(1291,1085494517078237230),(1292,118209782145054),(1293,8301967191003851128991),(1294,1085473624679514269),(1295,1139543209829310624),(1296,8892299034010014261387),(1297,1053968768387244175),(1298,62871780463815627174445190),(1299,68009899709672679297040544),(1300,968374537144442910),(1301,128657894522976),(1302,131957100101662),(1303,1044962120432017583),(1304,1040432130981970062),(1305,70730683825120790760251596),(1306,557138307347426673832609693840),(1307,616566985831266862540575596744),(1308,128656686170142),(1309,1135009371148263485),(1310,1058451471387484224),(1311,864793938631483456),(1312,9298212941231439749181),(1313,113262583087151),(1314,8892344067255361183910),(1315,19647110820264355939139598),(1316,1085496168627806416),(1317,842269899086766219),(1318,932347939015483531),(1319,1917031),(1320,972895731307430035),(1321,9150670557827942449320),(1322,136355146301553),(1323,616566985831266863640556929184),(1324,8966135550450710536373),(1325,132505715417264),(1326,72543814295617704243101838),(1327,16108044462),(1328,128657893621807),(1329,1135030266030686301),(1330,72845455409661261185933454),(1331,1080987070167130256),(1332,7121258451406152687760),(1333,1040445877024596103),(1334,96768432914478),(1335,11806208971939372072977),(1336,1445719259778662482),(1337,9298244509318241452204),(1338,76171219020309195453202601),(1339,8634058125577939419334),(1340,623996742093032377854448730280),(1341,7084382987553988771984),(1342,37783211921949166198521888),(1343,2332704912893443004169322554933270),(1344,3039543),(1345,968361341193633926),(1346,118208171532426),(1347,710640149700285549333606301718),(1348,37783396497499936803749944),(1349,139103657795805),(1350,98967926169768),(1351,4685689757393953241241532473016346),(1352,101716906614956),(1353,9150512907648506642489),(1354,9298275992726473170974),(1355,113810124955694),(1356,113811198697502),(1357,9150639008432972570679),(1358,824246153117778054),(1359,100615985488010),(1360,932332544577421451),(1361,13651153631026661179442),(1362,571996609764109550677930729494),(1363,8633913992245169733770),(1364,136343804387383),(1365,1121528813870317752),(1366,93468018196519),(1367,1581110),(1368,132505379938511),(1369,130872714015405558066536474),(1370,14020088512500852293692),(1371,309521584070553912365539541018),(1372,932333094467453063),(1373,1058466322848465038),(1374,770066411365351035276938838048),(1375,11806461178466844147744),(1376,96216797241383),(1377,1058448728581857422),(1378,18136064262251954405949466),(1379,9335174016363853611176),(1380,1035925232752582790),(1381,8892118868581690892434),(1382,1117027414004408500),(1383,103915594293390),(1384,96218677321870),(1385,8486322022507198136366),(1386,11585073225236054728730),(1387,7932924206644854997131),(1388,1103514961828012178),(1389,9298244509318241714380),(1390,1085497268072218825),(1391,1292566082363932698),(1392,9298276038911934242894),(1393,1085491220020134095),(1394,1040455769877454919),(1395,123708011454494),(1396,75264524651106718908276895),(1397,8302003220902328230038),(1398,6457076582811557838982),(1399,623997044361407779714067169424),(1400,599232499111764944048062873734),(1401,1040449725315760270),(1402,123709890977992),(1403,7084252354570109820987),(1404,995413729243398294),(1405,995413729243439254),(1406,936862535503962271),(1407,1085485721589465289),(1408,9298239956233342165041),(1409,9150670557827942711496),(1410,134704738697416),(1411,123709622509772),(1412,1013428127752880278),(1413,869282149794168971),(1414,136904298930380),(1415,136352328261805),(1416,138554572914812),(1417,73450766910246507081433230),(1418,9298280542513307254996),(1419,9187577558973267247304),(1420,5050914267817201515230301978230923),(1421,2072816),(1422,8670938102376451793047),(1423,932356186829086879),(1424,1085491219147604166),(1425,1058460275534192779),(1426,8486326530506415587462),(1427,106115020226720),(1428,614088989948012807706455433376),(1429,132506252378321),(1430,777488611213829415970521333810),(1431,123709555318944),(1432,1117016417008984224),(1433,8301998709603099066502),(1434,1121520013012082833),(1435,8670902060383414247575),(1436,1058448728514699406),(1437,1966310),(1438,963886330949066886),(1439,119310837670039),(1440,101716906573991),(1441,792729753094414482),(1442,869291496649851040),(1443,136905573990569),(1444,118209782145162),(1445,1292586425544015904),(1446,75264524642109966758838415),(1447,1013410532143898771),(1448,128658297061440),(1449,27808651491856696322809878),(1450,309504657042854804172140847118),(1451,136355549855864),(1452,127007620407462),(1453,1121520016703504534),(1454,16926990841650492131688462),(1455,11806479192865420607517),(1456,1135037413930541228),(1457,29319698144468883111936022),(1458,132505110650929),(1459,15436726446),(1460,9298244509318241820880),(1461,10552217703737335218207),(1462,8523206506205483950226),(1463,8892375597952793968813),(1464,9298280542513239957673),(1465,26599578080272879938953242),(1466,29319698112917294823981070),(1467,10551803340134145040406),(1468,86871888756769),(1469,8929264587446643253417),(1470,1040449725517127830),(1471,716158662817693830),(1472,62871780463815627778539664),(1473,114363102093451),(1474,29319845736440270149648410),(1475,32039412254177976394006534),(1476,986376289995956359),(1477,26296202859679909463449626),(1478,1121528813870080169),(1479,136902151184556),(1480,1085494518957400233),(1481,12987052816778052313120),(1482,869295894494970001),(1483,1139516820946149533),(1484,1058442131310518414),(1485,1058459725509836934),(1486,103916399558813),(1487,118761685926023),(1488,129205167022126),(1489,114363102478471),(1490,37782510950181813489213480),(1491,1013406134097363089),(1492,8892393599154747941024),(1493,1085491219147604103),(1494,1544764912113598486),(1495,76171477090073694795202716),(1496,8486466158589753508040),(1497,7932924208295196278922),(1498,1121520017039089872),(1499,2072690),(1500,10551929453568162258970),(1501,130307229155533),(1502,134702590951592),(1503,136901614297260),(1504,11585253399457786454071),(1505,27506087995559712257204238),(1506,65894390138245978464043143),(1507,100063678832697),(1508,1121523315976364201),(1509,8560329705974331457736),(1510,1040455772629491847),(1511,1121530463808970968),(1512,8671005660219488985293),(1513,968380033428332691),(1514,126456051654710),(1515,114857140314784724117061689),(1516,12765561280205473407007),(1517,74961665925842512922607814),(1518,74961665925842512922607766),(1519,8633895948155819139129),(1520,12765664863547799822362),(1521,11437373169657520209951),(1522,8486466158589753491595),(1523,710635919714376543991970873366),(1524,123709354016928),(1525,132506990280809),(1526,98416425255046),(1527,1585381974309797920),(1528,1040450275608510671),(1529,37783211921946417352228890),(1530,1121528814205984976),(1531,8633778867209890963487),(1532,842260551895761030),(1533,4612172457219889520669),(1534,9187573055923462799573),(1535,114363102224523),(1536,106114483200145),(1537,5050916748228279694518374927663136),(1538,119861331779735),(1539,66498742218955219549765772),(1540,3911169165215450349574),(1541,1013430326641533073),(1542,616567892931486949886678958248),(1543,1085463728873414795),(1544,596758433233301074223644999712),(1545,981886983818403975),(1546,1094475876803010707),(1547,76171514199766513923891408),(1548,11585406521845049909274),(1549,1040449725516931207),(1550,9187573055923462873261),(1551,8670983143871089336523),(1552,74962293205220159091564751),(1553,4888640139939974774716667598012592),(1554,626472924402985975673557475504),(1555,940939013525403965817992208413),(1556,1292568831210225696),(1557,846816880043695580120248672326),(1558,986388934446801043),(1559,33853944816845430664527916),(1560,7707625169460437423097580949741640),(1561,13651113095330674655303),(1562,869298643475431581),(1563,1085496166882615469),(1564,9150643526327190954077),(1565,30830486416546749686562822),(1566,75264524642109967228846280),(1567,34760011924706101771714630),(1568,103916131229846),(1569,12765709898993713274909),(1570,128658296979510),(1571,126458870366255),(1572,66498742345067554189582476),(1573,37783211921949165929889821),(1574,139103053611165),(1575,136354476007629),(1576,8929206035155875692742),(1577,1085494518957547718),(1578,1085494518957662409),(1579,1085473625686147217),(1580,111838699131638170830815282),(1581,1121523315976626377),(1582,132506990485703),(1583,132506990485680),(1584,1085495067505336465),(1585,859185701154617269142688104474),(1586,116008611299462),(1587,9150593985088197378198),(1588,7600923335263932358715),(1589,1085494517749522601),(1590,1040449725517127703),(1591,14905428604010761609222),(1592,127008761258150),(1593,30829305680793252013359110),(1594,132506989699153),(1595,8486371564852415193233),(1596,29319845686869884500394006),(1597,7637780809464249835658),(1598,1085491220020101280),(1599,1085491220020125856),(1600,1089990971021205705),(1601,8929264586899236511901),(1602,9298244509318174605513),(1603,126458401448087),(1604,1044962120432017454),(1605,32038452901873012317683722),(1606,1040450275608092807),(1607,708156714351824009264122552334),(1608,616566985941785177053134708909),(1609,8855450582408893153424),(1610,8560329705972183711912),(1611,8929061901822569136274),(1612,8929264565456209174663),(1613,1121523315238314134),(1614,9187564032779745624237),(1615,136903762043084),(1616,837765199746654363),(1617,1121523315976560841),(1618,1040450275608289415),(1619,75264524642109967430238414),(1620,9298280542513307295960),(1621,76171514204273961841959128),(1622,9298280542513911234761),(1623,12987485177736650776608),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1139547610493149365),(1627,1135044011537080521),(1628,1085494517682487497),(1629,9187573047676252905653),(1630,623997044361322215168565248160),(1631,10403111055),(1632,1121528812863414441),(1633,986402681496264843),(1634,7084346957107501006992),(1635,1121520016703463627),(1636,529901812135089096124200550547),(1637,309514329630174497402702397472),(1638,842273747646120104),(1639,106390084357094681826557981),(1640,132502963167313),(1641,5050916748228279694518374927654944),(1642,932341891298746414),(1643,123159866687693),(1644,544757697290793402271590924428),(1645,7932820615057198104710),(1646,36574286124867380379582496),(1647,968361891486474385),(1648,819742003734659211),(1649,932332544577454225),(1650,11843354684208932642848),(1651,1044962122311327951),(1652,932333094467485841),(1653,8486479672687237652682),(1654,9298280541962477576307),(1655,1085497266528428177),(1656,7674777891399758135430),(1657,8929206035155875651785),(1658,614091105900292572028834799814),(1659,70730683838633239379574991),(1660,131957100298294),(1661,120409073868934),(1662,113808983597131),(1663,4746655843864993281921077015306378),(1664,1121502422638174368),(1665,121510599155912),(1666,96218407903247),(1667,85771571175457),(1668,1094493471136735379),(1669,9298244509318241714379),(1670,9187564043225576104141),(1671,1058460275534569670),(1672,76171514199766512648708300),(1673,1094493471136538771),(1674,1121502422705201312),(1675,932353985255563403),(1676,8117504246718416420897),(1677,616564870211051010642616639692),(1678,1085497268072095913),(1679,1121528813870227632),(1680,27808651491856696255627278),(1681,9187564043226314367183),(1682,1040445326933483655),(1683,1040455772629557383),(1684,1044962121035858055),(1685,65894390201300223350005895),(1686,1089990971155439762),(1687,72846451614927478157140175),(1688,1040449725315375251),(1689,9150666051479267909830),(1690,34760233285634986286137366),(1691,66498779238543056822231180),(1692,100067437764751),(1693,1067469673812541582),(1694,1121530463137489065),(1695,12618090910408166268950),(1696,12618090910408166268998),(1697,8966090515553747280019),(1698,309521584070553915114117136413),(1699,27808651550416138681237526),(1700,131956832206944),(1701,72845898154042524701949985),(1702,9187564045424532250829),(1703,1139547610023592096),(1704,132504104632497),(1705,277331515939620290400600293420),(1706,79167991570447),(1707,1121528813870399686),(1708,788217906391654539),(1709,1121523865061171369),(1710,9187582063123053093072),(1711,8043483056850581823504),(1712,8523391176882903441610),(1713,1121529364297031849),(1714,515044717463179285298995609736),(1715,932333094467453073),(1716,111611974123661),(1717,12765561280206010277917),(1718,116009685147786),(1719,972895730905047175),(1720,113261912350774),(1721,128656686366774),(1722,1842004685268148230),(1723,11806479223652350337056),(1724,1747432393037717551),(1725,123709890822301),(1726,1013428677374443677),(1727,29319808829438023770046493),(1728,936862535235395630),(1729,2398346971400487747601),(1730,138553901154351),(1731,72846045561347634715918478),(1732,8892371099300633370793),(1733,623994626214584597785366323367),(1734,1085463729074946190),(1735,616564265231213465769741877280),(1736,113811198722191),(1737,932356186829086859),(1738,981904030141407378),(1739,12987070831177367224400),(1740,41875225666765077449196669880588877850),(1741,968390482009923719),(1742,896312544523829383),(1743,9187564045425740357849),(1744,1044962122311000233),(1745,4543710409148386094868209466605594),(1746,1013397337870123150),(1747,1013412731167154318),(1748,936862535235526815),(1749,27506309415048039130251290),(1750,8117409665079062012051),(1751,869295895300276381),(1752,932341891634348177),(1753,1049465169229701254),(1754,1058448728514551943),(1755,97318255845422),(1756,106115557187752),(1757,544755278406032920444406988938),(1758,94905289007702009469853725),(1759,10551947455322220896270),(1760,1040448076048335047),(1761,623997044324487282064853745838),(1762,9298167937122211668057),(1763,968388282986668167),(1764,1085481323207401670),(1765,5050894460773731803735194545209366),(1766,118761685573767),(1767,9150670557827942441133),(1768,8265082710607321956496),(1769,12987070831177367224352),(1770,69823546725036849028481158),(1771,70730204160225930347012234),(1772,130304208887976),(1773,8633913992245169840270),(1774,968387731083485319),(1775,594281042588184021138830131342),(1776,1013430876934512797),(1777,1040432681274695830),(1778,532376785629993634439898587275),(1779,8670956121173276352647),(1780,8523413684433464967302),(1781,2535526529422292022065112981692433),(1782,67707557569739948162424879),(1783,968376734960574611),(1784,1040455773166624934),(1785,616566985868164852638690050230),(1786,1040449725651321031),(1787,69823804979453883109982342),(1788,968382784086392978),(1789,19109802617489906722472713629464903711),(1790,111829918476942290041921591),(1791,72543814313632103021019278),(1792,11437499272096421175334),(1793,74962256293718160435437736),(1794,1044962121573064870),(1795,1094498969097773234),(1796,284754017687187866718277197846),(1797,127008760782983),(1798,623997044324473749823011897524),(1799,8634058129426230091926),(1800,96718677547955175890878481),(1801,117659959222411),(1802,1917041),(1803,828762947891486858),(1804,1089999768187879590),(1805,9298244509316563935374),(1806,1121528813870399654),(1807,1884239),(1808,8302030247448095752349),(1809,1022436975872401546),(1810,1040445877024710791),(1811,936862532618076299),(1812,5132029055486026288220689879654604),(1813,9187491979584358441120),(1814,1053963823470960778),(1815,8855446081008154804368),(1816,1085463728873529489),(1817,1035947225669755014),(1818,1121528814205788361),(1819,12617969311018801094687),(1820,8892389088408227872910),(1821,138544975421531),(1822,138553095626845),(1823,1013430876934512799),(1824,11584825526706189361181),(1825,75264524664630714949877934),(1826,26296202859679909463449614),(1827,8633927509092037157030),(1828,788217906391597191),(1829,1589834447854518322),(1830,284755528844466903999347687453),(1831,56826413423925238221193362),(1832,851283145722814630),(1833,96217938935951),(1834,37783396492986989851140125),(1835,37783396492986990186684445),(1836,36574286124867380446691360),(1837,9335065929424584671392),(1838,8523413693231168536710),(1839,1094503917571063974),(1840,1085462629361762350),(1841,101716571013289),(1842,995415378779332754),(1843,15101231313),(1844,6862977020473640075402),(1845,9335169526511208620205),(1846,1135026963334570077),(1847,70730204160229230425260170),(1848,9297996733813703000093),(1849,623996740321928747607938826396),(1850,1117015867454546120),(1851,1121502421899903136),(1852,1085495068646342832),(1853,8265127738903054368801),(1854,116562393989269),(1855,1085497266461343889),(1856,1139543212648366256),(1857,69520060742900351029821599),(1858,968361891486474387),(1859,74962330121229603585056975),(1860,968370137823658119),(1861,932332544376094855),(1862,869290946961080462),(1863,37782510941183411468107802),(1864,9187577554024525258919),(1865,4543804502870635784723267415310476),(1866,1121530463204679852),(1867,510083890325488161882828259462),(1868,15705161902),(1869,1085481872359006368),(1870,1139543210835968173),(1871,1013423729102020743),(1872,101716906614955),(1873,56826413423925238221193367),(1874,105562780213279),(1876,6899870504772298784910),(1878,995390085313699978),(1879,986394431937814670),(1880,1135028616763613340),(1881,1058459725174530187),(1882,1121502421899878560),(1883,7969961829223346978962),(1884,1040428282691182727),(1885,1040455770549117063),(1886,131957100593242),(1887,127558852501670),(1888,96768768532615),(1889,1040432681274704047),(1890,72844680538322124993282214),(1892,1062978720112394410),(1893,1053942929327112222),(1894,104576326562183576145059869),(1895,8043483027159472398353),(1896,71032915271017248731816070),(1897,1053944579802652841),(1898,916113412467674390415538610231),(1899,9298244509318174744777),(1900,1121528814205984944),(1901,1085491220020134100),(1902,9335174027362191507637),(1903,8892272009660383608988),(1904,7637780809464317075622),(1905,72846488427326089379168412),(1906,856711332602670283501880361034),(1907,1589803657770450986),(1908,136355147006072),(1909,1117024664621359272),(1910,131957033476281),(1911,9298167939323516395550),(1912,1121523315976298665),(1913,1013423729169260689),(1914,74962293209700666021634190),(1915,4746653366473757432139193024839814),(1916,9335151509361906786461),(1917,34760011924705551143452694),(1918,1040432130646196270),(1919,1008920128266493985),(1920,136354474958935),(1922,139101912785034),(1923,136354475982937),(1924,9187564043223428407462),(1925,12618550290764498919494),(1926,113812004331655),(1927,8597025012095827361942),(1928,96768768655499),(1929,932345739991900206),(1930,8486484127351483146333),(1931,1966314),(1932,113262583439424),(1933,128656686448704),(1934,128104850071694),(1935,576949579437753854169768378502),(1937,9298280541963685331113),(1938,9187491973536373014685),(1939,3579078221848289452046),(1940,842269899086880907),(1941,584378731421040985658298343599),(1942,111611974221965),(1943,9187446934790850674869),(1944,8302025744398761451680),(1945,1013428127618662560),(1946,1080994218401956011),(1947,963870387023831186),(1948,752189109372567687),(1949,1049437680969285774),(1950,9150454358654328373421),(1951,128106460790951),(1952,1121520016166224029),(1953,105563720646689),(1955,74962256293718160435380270),(1956,128655343345722),(1957,130305752514731),(1958,8744810635517526139046),(1960,128656686399546),(1962,7121253956603356643485),(1964,1058457524674879630),(1965,932345738918355079),(1967,1040432681274703918),(1968,136352328237113),(1969,8523413690482456576143),(1972,16108044335),(1974,824246703410618515),(1976,138554573111420),(1977,1094475325906346131),(1978,4746653365566915461945481910894726),(1979,70730646913613845308473515),(1980,9335174025159879524520),(1982,4219253764885110406635521900691482),(1983,96768768565387),(1984,16242204843),(1988,9298140883638609731611),(1989,720663362090942603),(1990,9150598488137800417440),(1991,72846414644858892733243558),(1992,114852565094406981922807837),(1993,869295895300268189),(1995,136904768463029),(1997,936862533691826311),(1998,76170370253893076089987159),(1999,131951864963100),(2000,1884366),(2001,118761685377159),(2002,824246153319178382),(2003,16309338339),(2004,1099002567986659442),(2005,9298122849998177460310),(2007,4908939881913323602978183843274911),(2008,9298244509318241714317),(2009,138554170261628),(2010,128653330079772),(2011,67706930173310499835478155),(2012,9150688575523980214422),(2013,1058442681200779430),(2014,9298244509318174343337),(2015,62871780364736984255660168),(2018,963879732268687506),(2019,128656686153756),(2020,4543646026293627706599692049244219),(2021,1135041812513841332),(2025,9150404784419448447030),(2027,27808651527885493341773846),(2028,1990862),(2029,123155906691105),(2030,109413756493959),(2033,8117540284311528013854),(2035,8892344067255226908718),(2037,8117553800061904306330),(2039,1040432681274720431),(2040,8301994203254759858316),(2042,1040437628540108969),(2043,9298280542513306992820),(2045,8671010152272834715817),(2046,8523368657784717525126),(2047,8523364137141049614495),(2048,11437499272096421175318),(2050,828762948898177171),(2051,15705358383),(2052,15705358510),(2053,1139543211977146528),(2055,128658297012282),(2057,1916975),(2058,75264524642109965081100456),(2059,544755279439118145865691332752),(2060,96768767647783),(2061,123158188507169),(2062,1687659),(2063,119860592730202),(2064,70729023428980979902242951),(2065,86446239720617418101612566),(2066,1917134),(2067,139104395731121),(2068,136355146301487),(2069,128655343173679),(2070,1085495067438088337),(2071,11437373169657520111647),(2072,1139516820207952017),(2075,777516413555760094553181634604),(2077,623994625882480176606483972252),(2078,710595718614070529746301829142),(2080,93469830922286),(2081,1121502422235340957),(2082,1013416029702013070),(2083,6863017558368784269427),(2084,10847144907794660253719),(2085,74962256293718159898493070),(2086,788217906391629969),(2087,132503030833198),(2088,932341891634380939),(2089,8523413693231168536719),(2090,70729798237268071574225031),(2091,932345739992227975),(2092,1085466478122434606),(2094,128658297323616),(2095,1135030266232520905),(2098,1121530463808970936),(2099,75264598474125007253766312),(2100,41875732783973988844894913459260096719),(2102,1085466478122492076),(2103,1013428674152865937),(2107,15089914059146635075594),(2108,1418650926796947470),(2109,18136064199188363872485390),(2110,1121529912375124149),(2111,1085491219147391136),(2112,1441249191900184608),(2113,1121528811319795872),(2114,1013430876934668495),(2115,128657491869786),(2116,708154901664426648692720926751),(2117,224307486441571),(2119,1121528813467697312),(2120,138554170458236),(2121,65894353213230434428870807),(2122,11843327642267988451354),(2123,126458468614234),(2124,15385102504420222361626),(2125,1085491219214500000),(2126,1085495067438227601),(2127,17833574498879822037737478),(2128,72846045642424522569400353),(2129,8892199935024385228957),(2131,9187347838004714799261),(2132,14020088509750865256508),(2133,1085473625686343726),(2135,1121520016233693344),(2137,1121520016233332893),(2138,213862125977699),(2139,9335174032310597722319),(2141,1085491220019675281),(2142,1085491220019667089),(2144,132505983983792),(2145,123709823778905),(2146,1085495068646301872),(2147,72845455256526777952116878),(2149,8633913992795529773222),(2150,1085497268072161425),(2151,128658296766492),(2154,8929061902373466005673),(2157,79169199546399),(2159,9297861641219789971484),(2160,9298276025712023183453),(2161,136355147202680),(2162,932341891634348167),(2163,96768164479022),(2166,128658297274458),(2167,1013428676904624273),(2168,932341341543014539),(2169,1425521),(2170,9298086840439994327101),(2171,1121528813870096557),(2172,537320986753730234229943689230),(2173,932341341542989959),(2174,1121520016233603229),(2176,1121523314097250473),(2178,309519770017737215563647942678),(2181,136351656190009),(2182,136352327213111),(2184,1917007),(2185,1966159),(2186,1121502421832769696),(2187,70126220951324129169359015),(2188,1085463728604979342),(2189,12618469225971206258775),(2190,16107814959),(2191,9298140877039728304144),(2192,8265136755452319170704),(2193,15975290212992829071374),(2194,86742825904327641916506138),(2195,8043708243427744768027),(2196,1040455771018895529),(2197,131956429406304),(2198,8043744286519219970071),(2199,11843201539279130247199),(2202,133606770761902),(2203,1139547610023633080),(2204,995414828620832910),(2205,8634098644228005576842),(2206,113643491624268673533354039),(2207,1121529913448865973),(2208,9150512902143969075257),(2209,111829881506892948957519927),(2210,9298244509318241558704),(2211,9298212975316300472413),(2212,1945623766286172220),(2213,5030617008071972528417749534498954),(2214,131956026753114),(2215,129204093018158),(2216,76473745654669071705972919),(2217,123158188392481),(2218,8265010643115799986209),(2221,1139534415615697111),(2222,11807033199941621514272),(2224,131955221282874),(2225,10551974491763392094230),(2226,86871888109601),(2227,9335169526508725649581),(2228,86871888371745),(2229,1966127),(2230,105563720744993),(2231,12987435648586110173216),(2232,1139547609419407541),(2233,1687599),(2234,131957100331066),(2235,1425487),(2236,1040455773166362759),(2238,1121502421430018193),(2240,86871083065377),(2241,16108011567),(2242,37783396492986988307562525),(2243,1966286),(2244,8929075414271926919334),(2245,1139534415279677585),(2246,75264672184532411711291573),(2247,869295894763380881),(2248,517287686287229437162144277877113368412192),(2249,1085473625686122641),(2250,284753715345052498618726211606),(2251,20771520173717849972199756823442079776),(2252,1121528812863496361),(2254,8523364149783822516363),(2255,9298140900131283918875),(2256,106394770266998495117058080),(2260,75264524637605818181296335),(2261,596757829619378413292138127536),(2264,132504104607790),(2265,708167595791243854139286085654),(2267,9187564032779745763501),(2268,8117553796212875042955),(2271,136355549888632),(2272,1292580927314640918),(2273,74055635715979087561023695),(2274,1040450275608486038),(2276,9298244509318174482601),(2277,71637488870292356540752070),(2278,596757829139718026981033951408),(2281,12618554794363857715222),(2282,10551893412126692392977),(2283,1966187),(2285,10551830369978246414353),(2286,136355548954671),(2288,76171514204273961841918163),(2289,76473487328188397346496713),(2290,309512515282083774287235506190),(2292,936862535235281035),(2293,968375087236817043),(2294,972895731307700371),(2295,9187582042779671691432),(2296,12986944727088460570656),(2297,10551803340134145040398),(2298,8929061901823307538601),(2299,117658348609675),(2300,1121528813870252205),(2301,9187564045425672847533),(2304,1950076232918024206),(2305,10588822942266880737311),(2308,932341341542989970),(2309,9298212941231439978587),(2310,1040455772025577647),(2311,9187564043226247192749),(2312,72543814259587258091184289),(2313,26297162157915291007500302),(2314,1400667868462891030),(2315,12765664862997775466522),(2316,132503030800430),(2317,1292583126337929242),(2320,9335151512112028033195),(2321,515045625707232644543013945488),(2323,96768433111086),(2325,8855274888140710928435),(2326,792727003308638254),(2327,93469629595694),(2328,34758831188952601950732314),(2329,1044962122311065646),(2330,1139534415279677597),(2331,132503232192558),(2332,1121502422705283248),(2333,1089987120515678387),(2334,792349332072929274772731658272),(2335,12765583798203610259485),(2336,1040445325121503367),(2338,8892393620046609809580),(2339,7637794315864481456267),(2341,936862535235395729),(2342,995409880751382726),(2343,1837521980254511180),(2345,57123921881760154756759566),(2350,8855419042361449373723),(2351,1008911873942495263),(2352,4888632711090444258377875238084747),(2353,74960522106096258303525032),(2354,9335169526511208628397),(2355,1085494515534741673),(2356,12654984380961251581974),(2357,284752808613717738307371589654),(2358,309519768837001462063827255318),(2362,73753367367590581383118937),(2363,29319735037954830299922472),(2364,26297162157928485549760526),(2366,16107815099),(2368,123159127523375),(2369,73148535450834849361936523),(2371,9187573055923462529205),(2372,869295894897623185),(2374,9187564043225508806832),(2375,571990867514315087996953673862),(2376,75262753556493017099337870),(2377,932341340871843987),(2378,1035945575932190859),(2379,7637740264971633303691),(2381,127005875298350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481268 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c4753c26d1001 0x343c2cf88131be2 0x2012755c3cd1326 0x201c1b18ec78db2) (w 0x18bc40088130542 0x2c0c75588090c6e 0x1f4c37186070caa 0x179c2df86ad0f86)) (q (w 0x2c1c28784fd0d52 0x343a2f3c50b1cce 0x204c4048811079a 0x205431286290c4e) (w 0x142c5838e670bce 0x399e365881a8bcf 0x3c0e40080290011 0x167c7438eab2355))) (q (q (w 0x1014288850f0cb6 0x142c0af8373133e 0x201a755cb071012 0xa44f84f21a362) (w 0x204c36a83030012 0x3d846084f459012 0x31fc1508191100e 0x189440088152356)) (q (w 0x3aac40b8f450c62 0x102420284290856 0x13f44098373133e 0x57c2888819160e) (w 0x3082755c50b1012 0x267c4088945086a 0x20240af8eab080e 0x30862858b070a22)))) (q (q (q (w 0x1e1a755d0db0ffd 0x205459584350c22 0x142c5838511057e 0x1e1e31b8f20857f) (w 0x1da436c88051966 0x206c33e86ad0f96 0x64436888170d96 0x144440c84fd18fe)) (q (w 0x9ec3f585bf1842 0x2cac58386110caa 0x179c55a4f218a16 0x19f435687c30fa6) (w 0x2bd440d8a0b102e 0x16fc79085391342 0x2c1c28784fd0fd6 0x444c15f85111032))) (q (q (w 0xafe61091111842 0x179e1ad867b0df1 0x1e3432a87692101 0x2fec095852b0c0e) (w 0x20023f5c3630a8e 0x3cf45394bfb954e 0x3c8600d82a1228a 0x128279ec76922b9)) (q (w 0x1ff40db88071ec2 0x14e40c8880d0cf2 0xafc57189711a5e 0x20444f188031032) (w 0x3d1636888168943 0x238c402881b0942 0x1e72250c811149e 0x11dc5818bbb0da2))))) (q (q (q (q (w 0x128433e88171fb2 0x1b4615f88191036 0x293e6a18a210011 0x11dc1e186d1076e) (w 0x128433e88171fb2 0x128640c881b057e 0x6ea368c3b71441 0x15d43ce80811112)) (q (w 0x2c0c6bd8af51776 0x6c68480090da2 0x128415f8d6f12e2 0x9ec862408188ee) (w 0x43541cc8cf30bb6 0x204c40087691a5e 0x18b431a87db062e 0x205c33e8ab514fa))) (q (q (w 0xafc4b881910102 0x201c1b188191022 0x201440d84a10036 0x20444f1853911c6) (w 0x128657189e28103 0x20640882bf0102 0x2d7c8ea8ae7100d 0x1e760c887690e52)) (q (w 0x238e1db8a4f1959 0x27a510c0950161 0x2468981bb0542 0x331c22a80ad1442) (w 0x25c440883bb2076 0x238c51b8ae31af6 0x3e8423b82bf0786 0x3e9c7034a218102)))) (q (q (q (w 0x293c36a87ac949f 0x132426a8b5b0d82 0xafc7d08ae31442 0x309c40247ad8102) (w 0x1d544c587d30db2 0x18b43b087631026 0x18d47f34a2196be 0x6c1d881ef039e)) (q (w 0x1b0418b8a21100e 0x2b8c1e1881109aa 0x11dc2e989710322 0xa849114a21857e) (w 0x115405680b1149f 0x28841dd903b198e 0x20343fe87ad102e 0xf0c4718a371af6))) (q (q (w 0x3e84571897108ee 0x206c15f88110102 0x1361e6804c8103 0x268c50540b188ee) (w 0x1eb43f68c508f5b 0x13ce2c484f30992 0x1e1e13d89850f0d 0x6443c347ad8cae)) (q (w 0x27b472888048f0f 0x3b0c4018f610cf2 0x200448686af062e 0x181c37186370fae) (w 0x16fc2d887870caa 0x32ac40c867d0f5a 0x1ff44068917102e 0x13cc1e58d7b15ea)))))) (q (q (q (q (q (w 0x16242c785390322 0x20405888091036 0x1b6440944f3857e 0x19e4402862f0f5b) (w 0x2c4404801b1006 0x238e40d82bf0102 0x312c18b8ec31ec1 0x64433e88e3100e)) (q (w 0x206440b87870a8e 0xafc04080b11012 0x2c440491771036 0x3fba3c3c2bf0102) (w 0x3d845aa88e38572 0x201409a8deb062e 0x204c31b88010db2 0x201c3ff80730c5e))) (q (q (w 0x1e1c3fe8de10356 0x2c440481910b0a 0x12243ef82bf0102 0x2dda2c2c81b09e6) (w 0x1ca40178a19033e 0x3e4433c87db1006 0xda4763478781f2 0x204c3c38ec6922f)) (q (w 0x13243fe84f50c5e 0x20642c28c7f0ac2 0xafc04080b11012 0x13cc24487df1656) (w 0x45222c2c81b102e 0x1e1e2a3879d122e 0x201c3ff8deb1d8d 0x1e1c3fe8de10356)))) (q (q (q (w 0x1f7c04080b11012 0x64440d84f30912 0x3e488882bf0b16 0x478418b867b16b6) (w 0x16145558bcf1956 0xafc04080b11012 0x204058902489e7 0x13cc40686d7057e)) (q (w 0xafc04080b11fb2 0x2045458eda8103 0x157c25044f3857e 0xafc040881109e6) (w 0x13ce36588128943 0x202404085858c5e 0x20615f84a10162 0x20440a86d91c29))) (q (q (w 0x200476888088943 0x18ac31488131022 0xc3c3c6250c4e 0x1e760408815057e) (w 0x63c04089fd1029 0x2cea48bc79d150a 0x13d40728009191a 0x245c15f879d150a)) (q (w 0xaf43bc479d8102 0x12544018593101a 0x2e7c65291791bce 0x204c40888011012) (w 0x189c31586290f0e 0x20440a82bf0c4a 0x201440b879d0ffe 0x20042cc9178922f))))) (q (q (q (q (w 0x18ac3c388131022 0x205448b86250c4e 0x32c248bc2bf0102 0x3ada4d1c36317ae) (w 0x36d44bc4a19896a 0x204c40088091f46 0x189431586290f0e 0xafc0408815122e)) (q (w 0x2bbc8f1848c8103 0x40641a0448d885e 0xaf43a9870f1c02 0x24ac3659024922f) (w 0x2886151902c92f3 0x29ac004813b19c5 0x2024409847b1112 0x18dc31888151022))) (q (q (w 0x29ae400862b0c6a 0x2024545c60308b1 0x9e455388150c52 0x3b0401180250546) (w 0x63406e813f0012 0x29ac6ac904d0116 0x13f41778f0094d7 0x2bbe72f881695cf)) (q (w 0x2d5629d853d13a9 0xb041c88a6b0345 0x4260c88109101e 0x11bc1dd83c52495) (w 0x380412d83408583 0x3b4c0e7425b857a 0xa7c535c3ad164e 0x300440986311002)))) (q (q (q (w 0x201c0c886db0dae 0x1b5c70c4b5f8212 0x2eee8bb8808973f 0x504004809313b6) (w 0x3f6c5c489ff1d5e 0x644084880716be 0x2144ff800896bf 0x2d7c8b481a10d42)) (q (w 0x2362350c80f0322 0x20524ffcc570e92 0x18ac40488131112 0x2d0a5afc6370c62) (w 0x13c5af8801053e 0x214004807f0316 0x22c0468bba80ff 0x1fc087818d010b))) (q (q (w 0x424403819122d2 0x3004853407f901e 0x1cc4334b43a2fa 0x1cc4584b5f8fce) (w 0x6b46b340738ff2 0x30062a98e2897af 0x15ce2b98d5f0af9 0x15862b08b2b2165)) (q (w 0x2cae805915b18fd 0x205a646c4fd12e1 0x20440546d58daa 0x32b623b8454994b) (w 0x331e2ca801b22cd 0x33d2679cbe702f5 0xfa62ed83e908e6 0x3292239d1170b6d))))))) (q (q (q (q (q (q (w 0x41465245db9716 0x6441d78fda994b 0x33d61588e7e875f 0x4512684c6cd1019) (w 0x24ba426c3ab109a 0x24be2da84570c9e 0x3bc0b68ead1b59 0x2de40e6814306f2)) (q (w 0x158c6004d2f8322 0x350e8fc90669803 0x178e50287d30bc5 0x22cc452826110f5) (w 0x248c4004d678c6e 0x497c4df80a29b5b 0x201a6f3c1790322 0x381e2bb8deb8212))) (q (q (w 0x6448b48b431fb5 0x256c41d4b438aee 0x3da70cc83d10a2 0x10cc80b8065000e) (w 0x92c6244e299892 0x10cc80b4e51849a 0x397e17682eb02ee 0x2172756d20d1001)) (q (w 0xd8c1a1485d8932 0xc645094eb7826a 0x3eea0fcc1f9057a 0x1d3c8ea4a13852e) (w 0x15648dc446388c6 0x27d41a3474f881e 0x12a6254881693eb 0x205a34ac695102d)))) (q (q (q (w 0x166440b46978d2e 0x1a7e32d869e8b33 0x1a92351c65b0d45 0x196c2cf46a58cb6) (w 0x19de33b88168b3f 0x205a338c671102d 0x199c40b46738ce6 0x19ae33588168ccf)) (q (w 0x12d2169c65b05a5 0x127c40b44b58cb6 0x128e2518816893f 0x12ba253c4a7102d) (w 0x196c25944af8cb6 0x12de32d84b68967 0x205a36ec65b0db9 0xb3c40b46938d26))) (q (q (w 0x2b3632d8acc859f 0x314258ac65b1629 0x2ff440b4c518cb6 0x305660a881697fb) (w 0x3262655c65b1955 0x196c65b4c998cb6 0x320632d8c80996f 0x205a091c65b0245)) (q (w 0x196c65e43f187e2 0x2bc632d8af0997b 0x32a264bc65b192d 0x196c7c04ca98cb6) (w 0x3b4632d8fae9d8f 0x205a5b8c65b16e1 0x196c7434f4fa26a 0x3d4e32d8fb89d0f))))) (q (q (q (q (w 0x470a7abc65b2311 0x196c86a4f5d8cb6 0x1bfe32d86fe9ecb 0x25824bfc65b12fd) (w 0x196c05249618cb6 0x2dee32d8b7a814b 0x205a52cca59102d 0x344c40b4f679fb2)) (q (w 0x2b8632d8ae09a27 0x47826b1c65b1ac5 0x196c8fa4f6b8cb6 0x3dee83e88169edf) (w 0x3f2a56cc65b15b1 0x44fc40b4f818cb6 0x3e1694388169f07 0x205a7c3c65b1fed))) (q (q (w 0x196c6964c1d983a 0x3e4632d92829a5b 0x205a65dccbb102d 0xcac40b43038606) (w 0x282e50588168657 0x1452256c65b0959 0x196c01045158cb6 0x2c4e58988168043)) (q (w 0x205a7cac65b2475 0x3dcc40b43e587ca 0x193632d864c9ee7 0x320a1c5c65b0715) (w 0xb1c40b4c838cb6 0x286632d8a18858f 0x2e7a246c65b0919 0x350c40b465b8cb6)))) (q (q (q (w 0x2e7e04e8730902f 0x165415082a513d9 0x350e04b8bc4854b 0x37e27ccc1a91ab1) (w 0x4540028ea9004e 0x12d664984b4804f 0x9a649cf97039d 0xa844264027812e)) (q (w 0x47245118f1c909b 0x1b641508db9228a 0x29d60e48a749447 0x4a4465b809d0915) (w 0x195c3298f210862 0x29d442681ad0362 0x1b641508a2313da 0x2e3c10d871c9d53))) (q (q (w 0x3e8e150801b0b8e 0x3e9e84380871f65 0x3aa47d186db2296 0x6c451189ed0daa) (w 0xa8479486d9109a 0x2245414a238d9e 0x3aa754c02713d6 0x3a1c47440eb9446)) (q (w 0x1b6436a859f01d6 0x288c47440eb9446 0xec416c4fa38db2 0xf34004899314ba) (w 0x167c0d68c5b16e2 0x25cc7549045021e 0x3e8c04e89eb0daa 0x9c51186cf01d6)))))) (q (q (q (q (q (w 0x2fe2075c6d90036 0x3ac16cc14d004e 0x288e013800881d7 0x351252ec7970b01) (w 0x39c5844bf9863e 0x257432b83590916 0x27ac75f8d3904de 0xb64087818f0116)) (q (w 0x1b5436c859f18aa 0x257650a88e881cf 0x2b843574a158bbe 0x28aa570c88f2282) (w 0xe5c87a81ab2342 0x1f2c3e487690f2e 0x206418f862f15c2 0x6444f585bf142a))) (q (q (w 0x177c0c7808b1bde 0x201c36786d50db6 0x3ac16c82f9021e 0x39c69c9144942b) (w 0x63c474885f0b6e 0x1b3c16c810f13d6 0xbe42ef86d50b3e 0x39e51187ad142a)) (q (w 0x200c3d586d910bd 0x39c004810f13d6 0x2062073c2d9004e 0x202440a867d1a46) (w 0x206c31786251306 0x167c409880f101a 0x251c4ed8191100e 0x1b3c36a86d9004e)))) (q (q (q (w 0x1b6c16c8ad701d6 0x2441118f2904f6 0x35c2250c4a101ce 0x207c291819924c2) (w 0x2194438887706de 0x3ca436789e701d6 0x167c0138091128e 0xd6c72786d50db2)) (q (w 0x1c16c8ad70942 0x475a3d6c0e70446 0x201c8ae881320ca 0x1eb418089ab0ec2) (w 0x393c15c8ad905c6 0x744250835b06b2 0x3ca44a3827904f6 0x3e40c886d50db2))) (q (q (w 0x2444f38ad713b6 0xb6407380070446 0x17a2013c02701d6 0x39e095854706d2) (w 0x251a075c98f0f3d 0xb660018091044e 0x68a250c13d13c9 0x356454241a38f3a)) (q (w 0x394a0d1c1910346 0x19122f4c1911d0a 0x63404585e90f3a 0x1e6a0d1c1910346) (w 0x277c2be827b1566 0x1eb601388048bd3 0x2b141b08fb518d1 0x3a24576498f857a))))) (q (q (q (q (w 0x2402989d2942b 0x2442511c09d15e6 0x192c936888b0cfa 0x23a47d9895d0c9e) (w 0x25761008f110b6e 0x89c7d98cb11009 0x1d841cd827b04ea 0x25740e882ff1356)) (q (w 0x1e74249495d8122 0x49842078c81016e 0x2bcc6d485d91446 0x279407c895d079a) (w 0x1c001802713b6 0x1eb24aec1a30122 0x7443b089ab1c02 0x13c51d8279072e))) (q (q (w 0x9c0d1895d027a 0x1b2c7a441a38122 0x26ac700887b0f5b 0x40924aec39b0ec2) (w 0x257413d8275044e 0x7440d18091004e 0x2014365898e92bb 0x6440c58d59024a)) (q (w 0x68c048802712ba 0xe2c249495d83a2 0x10442078c81016e 0x176451192611a2e) (w 0xf34579919d1b52 0xe2e04880070006 0x263e3b089ab2001 0x64407c839b1ea2)))) (q (q (q (w 0x9ec02789db13ca 0x25741008f1104f2 0x24401381a30716 0x2aac3c388148347) (w 0xc5c17c84ef1ec2 0x461c60781c089df 0x634250879d009e 0x16d467384ef031e)) (q (w 0xe4404880030346 0x241c588be89df 0x322a3c3c10f22f2 0x1d841a083990c4a) (w 0x1e763a689ab0eae 0xc040e88df1230d 0x1e1c40d83630f3a 0x37ac15e85c7102a))) (q (q (w 0x204402803109de 0xc6418e8f610012 0x43c07c917904b2 0xc601381170722) (w 0x45e401881a30011 0x2f3a018c391021e 0x140c46741a3993e 0x36cc53944ef918a)) (q (w 0xc00d82a11e22 0x1e76492857e8f0f 0x204a492c0ef02e9 0x9a43d3495d8bf2) (w 0x362c2db4ab39c3a 0x3d3432585b6958b 0x3ce079817495af 0x39724aed01d12b9)))))))) (q (q (q (q (q (q (q (w 0x90c9054aed84de 0x166c65d42438a8e 0x1f4c3744b099f0a 0x36fc5a8872306de) (w 0x42448678355010e 0x37644928d2f14c6 0x2d843038923176a 0x24047806b0872)) (q (w 0x43b404e834f06ae 0x11541da8ba307b2 0x2ffc11786db045a 0xee421588ab08da) (w 0x17e44ae82490c42 0x1c8c2f18870976b 0x4a46df8bf906de 0x433c1aa8b510a8e))) (q (q (w 0x30846334bf9a122 0x5d406d80d509ea 0x82c1d38d4b17f2 0x43b45da83e91032) (w 0x2d8421e83d91766 0xee44558439076a 0x24137808f00d6 0x1b5436d83571746)) (q (w 0x2741178353069e 0x10ac22a826b14e6 0x18842368bff045a 0x36e12485f912ba) (w 0x209c07c89c3191d 0x21b25dacdbf02fe 0x13f428189c30b12 0x13a46a0927901f2)))) (q (q (q (w 0x151c3714bf98932 0x2fe441388c31f56 0x1c8c39287d3136a 0x13f47f14827976a) (w 0x1f0c3c986ad199e 0x207442085470ade 0x1b544138851152a 0x3e44e1912c8adf)) (q (w 0x1c944da91d28f87 0x253c42187c302fe 0x37644928d2f0ade 0x33fc5598fbd1032) (w 0x167c2df80db0b42 0xd3c1a9809d14e6 0x241ab86db0daa 0xef4035808f04d6))) (q (q (w 0x11545d1822f045a 0x10ac21c8bff1156 0x2d8431083b908da 0x257412485f90c0e) (w 0x35fc065857e81b7 0x236c44f88350a82 0x27246a0422d9116 0x150428181df04d7)) (q (w 0x4ac1b0923086a7 0x2204393889510da 0x26cc6a0456f86a6 0x208c15e850312ae) (w 0x15bc410881f1056 0x3802116c499045a 0x200c3c188050ea6 0x419427e83171a82))))) (q (q (q (q (w 0x1914406822d11e2 0x7945b6880b01e6 0x1b345db843d15e6 0x1c37586f10de6) (w 0x34ec3778045009e 0x11641de847b08b6 0x19244348f4b0096 0x2ffc3af8f1103a2)) (q (w 0x1b3c115822f12ba 0xdcc2fc824901b6 0x2ffc117404b8bf2 0x3cd430e84310d9e) (w 0x17e4124895d0096 0x1e046a0880c8097 0x34642c6915481b7 0x378a115c94b0322))) (q (q (w 0x1bd40e78f070652 0x26d46a084fd0b12 0x8ac909872501f2 0x28b475e8499026a) (w 0x45d404e890902ba 0xdcc4cf880b14be 0x1bcc36686cf0096 0x186c5db859f0de2)) (q (w 0xef41dc8d3b00d6 0x8ae218842b08a2 0x5ca116c6cd1d79 0x6020b1c0d702c6) (w 0x16ec2494431937a 0x267c8e28ce71c1e 0x10c407c81051016 0x28b409a8cf9057a)))) (q (q (q (w 0x7940e8806b011e 0x45d4139827513a6 0x93c1168a5f1292 0x8ac30f8f050392) (w 0x167c36686cf0096 0x1b3c865422b976e 0x23f437c422d8d96 0x3b843b7875f049f)) (q (w 0x3f7459f8bed14be 0x31c4189830d1eae 0x2edc365859f0b7a 0x2bf4419430d8d9e) (w 0x313447e8d030a52 0x27451644318a72 0x2b54108813504f2 0x23a452f8d090682))) (q (q (w 0x1b2c8ba8bb7057a 0x276411545298d9e 0x14a41ad86f90096 0x45d447488030862) (w 0x1b3436586cf14be 0x1c3c502830d1a12 0xef46a087830efa 0x16dc2de8c710d6a)) (q (w 0x126427e86cb0b3e 0x25245db8d091016 0x16dc4a4422b8d96 0x2edc2cf822b1dda) (w 0x1b2c4a4422b8d96 0x21cc3148866861b 0x14a636588e88863 0x42640981091e31)))))) (q (q (q (q (q (w 0x8ac1868df10a51 0x8ae3658bb70b3e 0x301a186c5630a31 0x36ea28cc3bb0866) (w 0x142c2698e130152 0x36940c485190772 0x5042aa80c30b1a 0x357437c40a98356)) (q (w 0xa6c04582768187 0x1364351414183ba 0x92e125838c8a33 0x37821c6c1b520dd) (w 0x3cca294c1b71e62 0x14a46bd856508e2 0xcb408d4529836e 0x15be710858a8acb))) (q (q (w 0x16ee3b187d30dc9 0x17e60db8f2521f9 0x114a30dc0631891 0x39fc79f86210856) (w 0x23c13b847b205a 0x421c2a08fc68857 0x18764f8889888a7 0x29ba30fc45b0af5)) (q (w 0x15f44074621862e 0x1bae33d86ae8c93 0x6448058a1f1bd5 0x19142408cee8de7) (w 0x73435183bb1df2 0x1c9e0c88a1f0c2e 0x39fc9108e311d31 0x1be23afc6170552)))) (q (q (q (w 0xe241f983ed1492 0x73456686171df2 0xeec1f98a4887db 0xc3647e84cf061a) (w 0x287c322875f1419 0xfb418689790322 0x6440e686f3159a 0x37aa186cbb70d96)) (q (w 0xe0e0c88b2b0706 0x1bce18681911655 0x15a46268c5d18a1 0x1be428c81768ebf) (w 0x191436583ed0ebe 0x6440e682a9049a 0x16228cc617176e 0x734087800905b6))) (q (q (w 0x35c07a40598392 0x124402c8a0d00be 0x132c7a98f5d0296 0x73437c8acd09b2) (w 0x16427a405f8322 0x13243228a0d0296 0x1c9c02f85692182 0x1b2c62f92650b3e)) (q (w 0x2edc28c86cf1d3a 0x1bcc50f81910c2e 0x644366830d0706 0x423c5018d4e80b3) (w 0x16546f5405f8322 0x16602c805f00b2 0x30c5b78ab1186d 0x185c37c86990d6a))))) (q (q (q (q (w 0x3b6414b901480bf 0x10f442f80c38392 0x1b2c2cf805f11e2 0xe2430b8bb705f2) (w 0x10f4365885e80bf 0x1bb45e740d791e2 0x217a06bc05f01ae 0x47e462686cb1c6a)) (q (w 0x185c02f80d711fa 0x17c36583ec80bf 0x3d662e8c5281af 0x185c365859f189a) (w 0x20040188a388297 0x1d44386868b120e 0x167c78d831f2002 0x2fc47a880f917e2))) (q (q (w 0xb6e27a8bf1210e 0x140c2c08c750d59 0x1f743e087b70f2e 0x2b8c91a8a38861b) (w 0x1ca449f830d101e 0x1644028dfd0f72 0x19ec36580d70d9e 0x185c1c4814b0df2)) (q (w 0xe0e571901e861b 0xe0c46285031235 0x232418f891108b6 0x1b3402c830d1126) (w 0x19ec06b8cc70d96 0x185c1c4814b0df2 0xc3416d880a861b 0x1b2c36780590d9a)))) (q (q (q (w 0x1a8c26580d7198e 0x52c37c805f039a 0x3ba216dc6170712 0x269c8a5430d97e2) (w 0xa5c49f8653109e 0x1ee477489f10e52 0x23b4186880b1bfa 0x132c16d88cf1116)) (q (w 0x52c37c867b0d46 0x1b3c3668059039a 0x17c1c486cb0c2e 0x39ac80440d781ae) (w 0x2edc02f86cb01ae 0xbe42ca916680bf 0x1f2c3598ee881af 0x40bc700883a8297))) (q (q (w 0x9461288ede85b7 0x31a489390950f7d 0x9447a88f1b104a 0xa5c6e786550ca6) (w 0x1b3430b862f13e2 0x2edc367805f00b2 0x35c17c8f610d96 0x1efc1b0909484a3)) (q (w 0x20bc44c88850256 0x3d84128830d9192 0x17c02c86cd05f2 0x1b2c5db86cf01ae) (w 0x20cc4b9912684a3 0x2b5431789f1024a 0x1b3c365830d122a 0x1b3402c805f01ae))))))) (q (q (q (q (q (q (w 0x1efc3fe430d976e 0x94418687550ec2 0x17c06b82f91ec2 0x201406b880700b2) (w 0xa5c4f840598d9e 0x35e10e905080bf 0x18bc47886b5049d 0x13cc17c80591922)) (q (w 0x27c430b86530caa 0x166279805f09e6 0xe5a02fc12b119d 0x93e18f86af121e) (w 0x15fa02fc05f1069 0x412417d42518f2e 0x11b432a430d85fa 0x45a442243838c2a))) (q (q (w 0x28c1c290a08713 0x20d21f6d01b0322 0x13ce41488210f6a 0x13cc4028a071019) (w 0x12148778d4f09fa 0x200c6528b790322 0x1b3c40580a30036 0x14e44d0817922da)) (q (w 0x2040bc80a30aa6 0x45aa051c1790146 0xe148aa880107da 0x5e405185672036) (w 0xeac8138b1a8147 0x159c0c88deb070a 0x2ec021818a890b 0x11fc0c880851aca)))) (q (q (q (w 0x37ac8b6918b07ea 0x158c40389a11a0e 0x2162428deb0abe 0x2ee0c889791635) (w 0x1e344ff870f1831 0xfd624c8d6b0256 0xac3cb8f070c3d 0x73c3ad82ab1d6a)) (q (w 0x6441ad837f15aa 0x200223fc01b1006 0xac8268475055e 0xdfc23f81cf024a) (w 0x155c4e2855b13fe 0x1b3c40283f5101a 0x203c3fe807f1016 0x200c29c81912062))) (q (q (w 0x121405d83890036 0x203a015c0850146 0x121405d802b0342 0x12645048d3e8057) (w 0x28e4db817e810b 0x200205dc4c7095d 0x11042bd42af9382 0x262c4da87911a82)) (q (w 0x9ac6cb43898f12 0xe24293843f088a 0x2a048a1426b8932 0x1ec476a43899c02) (w 0x110626484ae87eb 0x1d2112c2250b3d 0x14fc135447f88b6 0x121649e859e84d7))))) (q (q (q (q (w 0x2eb2128c2510f6d 0x13f44018d3f057a 0x28ac2818ee889e7 0x25c0f382788a33) (w 0x2aac5de8bce8aa7 0x19222abc29d052e 0x14e43bf455b8f2e 0x158e87088da8abf)) (q (w 0x23a22b3c5530011 0x1e944744569a0da 0xc7c1cb457b839e 0x27841e88dd68c3f) (w 0x3cf43c1415582aa 0x233c1de849909d2 0x5540c780f91bae 0x1da430f880682ab))) (q (q (w 0x375c1de91d30f06 0x227c36d815487a3 0x4a4c0c88f170b8e 0x9dc2db800904f6) (w 0x167c5e6809d248e 0x9a43d38f1682ab 0x192464983588c93 0x1c0a6818f17da)) (q (w 0x7742cf8bcd013a 0x384c4f346498b62 0x1924351c0090d33 0x5542cf8bcd1032) (w 0x193c05b819882ab 0x19266d48f291a2e 0x3cec32486db0f8d 0x2742cf81550b6a)))) (q (q (q (w 0x1eac4b541558db2 0x3c345189247153e 0x1a7a324c09d03ca 0xd3c20b82f70772) (w 0x193c79d8afd0db6 0x27413b904b0b6e 0xbfc67c46b58b3e 0xef48e987830ea6)) (q (w 0x12c6eb914b0ca6 0x74413486ed8db6 0x1aa47b083370d6a 0x145f686d901f2) (w 0x5340c780d5000e 0xf4440146b5813a 0x1ad41ac86db06b6 0x64407c86d917da))) (q (q (w 0x1c0a69293031e 0x202c0aa809d000a 0x8945e641558c92 0x5543518225a482) (w 0x2e3c37641558c92 0x9dc1d381d1062e 0xf4634c880b013a 0xd3c1e882a11e2d)) (q (w 0x5340c786d901f2 0x192434c82250012 0xd621e8c09d02aa 0x2fb41e882750742) (w 0x240a69293031e 0x19240aa8699044a 0x27840c74155813a 0x554150927c844b)))))) (q (q (q (q (q (w 0x2b0c47443a18d9e 0x1b6c7d343d182aa 0x2b0c1e8884d0362 0xe8636781550742) (w 0x73c2118aed06b1 0x61436c859f1f7a 0xa8404b81550756 0x36e47fd91c8830b)) (q (w 0x5541d09187030a 0x1b642cf41858d9e 0x1b3c0aa8e5d0743 0x16fc35743d1812e) (w 0xb2472946498cfa 0x9bc04b89e106b2 0xbcc83288e88d47 0x90c7d946b585d6))) (q (q (w 0x1abc1fe8bde8487 0x262c486852715c2 0x90c55a87d10fae 0x451433e84990b7e) (w 0x3c6c4748fb3210e 0x1b6435a881906b6 0x73c3518b9d0db6 0x7740f2826d1016)) (q (w 0x614367815507a2 0xf461a7827484db 0x159a1fec6d91e35 0xd360a68151069a) (w 0x90c2b3c6db210d 0xe643b187d3156a 0xff436c8ee91f66 0xd6c1bc83d104f6)))) (q (q (q (w 0x5541a6818b0322 0x7742b48276869b 0xd340e783d19672 0x5541e8434d82aa) (w 0x12642b343d1839e 0x7ea2b3c65f07fb 0xe5457086b107c6 0x1ee43ee87690f82)) (q (w 0x3c6c30485e10ace 0x3ecc33e88e90c76 0xf8e3178a931dd2 0x16fc3b480df0729) (w 0xf8c3728a890fb6 0x3c6c474862f1526 0x204c7748fb30cfa 0x5541e882d70b42))) (q (q (w 0x21d206fc6d91016 0x243438586af05fe 0xdbc6d3881e872b 0x3ecc78d8a2b135a) (w 0xe543ca80751dd2 0x16fc2ee865508b6 0x19ec34f83b71796 0xd6417b82690096)) (q (w 0xb2436d80d5066e 0x3e40c581910012 0x167c1128f6113c2 0x79c0e881cb0db2) (w 0x2b9435742258d32 0x1d943bd890d09d2 0x6441fe839b0ec2 0x18bc87a43378b3e))))) (q (q (q (q (w 0x3e419b43959482 0x4fc0c7818b1ec2 0x3ecc78d867d072a 0x89413b827b1dd2) (w 0x37c2bd86d91016 0x5541a686d90b3e 0x37e367818504da 0x61661e8ca719d9)) (q (w 0x37c36c859f11d2 0x8206fc6cf02aa 0x9b406f81e5090a 0x37e40086cf02aa) (w 0x55651d8af71141 0x268a112c54717c1 0xa84104426d8fa2 0xd36672861e866f))) (q (q (w 0x4a1e8c9ab1c01 0x140c32143e38052 0x46428a43fd863e 0x46608c8960890b) (w 0x24722b3c3750755 0x1b6c25b457b8126 0xc1c7c845dd8daa 0x15fa32fcb170d82)) (q (w 0x24ec455467b931a 0x24cc22c46998da2 0x2545a4469f81c2 0x1a8c45588d88d47) (w 0x1b2c36c8a3a8d47 0x20bc79388568d6b 0x25a2368c9f11192 0x298c2bf88950d6a)))) (q (q (q (w 0x6fc0b786d10d96 0x5fc48187910036 0x3e4228808108b6 0x225479388228d6b) (w 0x1a7c35a46ed9126 0x133424e806b0ffe 0x1246c986a30992 0x5bc3f046b58082)) (q (w 0x357c2bf46f38322 0x5bc3768ded0502 0x2c8422881bf08b6 0x1ad448182850f22) (w 0x10440086f302fe 0x6c07c8d930092 0x127403587ff0d3e 0x2435184c9099a))) (q (q (w 0x11642768d6f01c2 0xa1609a921a82df 0x187234fcb9b200d 0x1a7c7fe841104b2) (w 0x13b46b780e10036 0x2d64589461d82de 0x3b9436846a39f22 0x11dc4f888c9037e)) (q (w 0x1c8c1ad8a0514be 0x116c8ed80711b06 0x11c30e87df04b2 0x1a7c7fe840f0822) (w 0x115c00d83fb092a 0x1ffc2768d6f02de 0x241a30ec0f901c2 0x1c5c82e4285850a))))))))) (q (q (q (q (q (q (q (q (w 0x252423b87750d6b 0x14c13c8a31060e 0x187440080090822 0x35bc0b784570bb2) (w 0x38449a80e109da 0xc1e0b784ed1ade 0x13b44a4865f1d0d 0x11d424f859f0996)) (q (w 0x20c22b846f08f6 0x240b78411060e 0x20e07084ed1ade 0x7455d80292011) (w 0x20c070811d1e1a 0x220c3348e6682df 0xc1e4008635200e 0x3c341838f450051))) (q (q (w 0x38425b802f023a 0x39ba08ec08302de 0x12c425b83b915de 0x2d6425183ba82df) (w 0x2aec2a785d90b3e 0x5bc183c01d0b7a 0x38408e8009003a 0x365208ecd6d0106)) (q (w 0x3aac1c684791816 0x474070901b22da 0x476041801b005e 0x5be46282851101) (w 0x221441783612249 0x4721c6c9f11132 0xd92041c08323ee 0x3f1208ec80113e2)))) (q (q (q (w 0x20e070808309e2 0x21e21b2cdc511f5 0x231a0aac1551476 0xa1423ac8cb0c4e) (w 0x116c1fd867a8c3b 0x74012854f08b2 0x19ee041811e8cbf 0x20c0708d9b0235)) (q (w 0x197a368c67b093e 0x2bbc480465f8a7e 0x127c2788ab10046 0x384041811b0786) (w 0xc2a376c67b09da 0x1bb46da87ff0c3a 0x2bbc22c8ab107f6 0x3f6c011801d0786))) (q (q (w 0x3e424f86d10236 0x13b404180e1092a 0x203a1e1c67b09e2 0x1b2c406881b0cbe) (w 0x20c24a811b1fb6 0x197c406461d81c2 0x1b460358d208cbf 0x180c87d8df11201)) (q (w 0x11ec00e84591c46 0x38430e811b1b8e 0x31441dc8d6d0106 0x19ec1e184ed09e2) (w 0x19ec278861d0e86 0x37c44a443c38dae 0x12a42cf861d9ada 0x13c424e88ab0786))))) (q (q (q (q (w 0x364c52f46ed8cf6 0x127427888ab0dda 0x1872376c3c30cf6 0xf0c2cf86ed081e) (w 0x22254c67b0952 0x3842548ab10a9e 0x19ec376840f093a 0x2344142888c8953)) (q (w 0x20c0708ce08c3b 0x1bb6558854e8107 0x384004801d0f8d 0x20c1e184a909e2) (w 0x20433d40838cf6 0xe2c36e40838106 0x3acc029859f128e 0x13c424e8009163e))) (q (q (w 0x57c0708115004e 0x2a9a1c5c083013a 0x384c36b80230db6 0x12dc041809d0242) (w 0x1f1a1c5c0e10716 0x9413c8b1f0c06 0x128c0908e130046 0x38404e838b093e)) (q (w 0x297a1c5c15f0106 0xe2c23b83c39e8a 0x13c45cd84588947 0x38436b84b7022a) (w 0x297c04181870946 0x345a1c5c38b08ee 0xe2c2c544a389e2 0xe2e0af84c70992)))) (q (q (q (w 0x13c42c7818708ad 0x12a61c5808309da 0xe2c254854f1679 0x12a625989ee8717) (w 0x3842c484c91cca 0x12ce041838b022e 0x12cc6ca84c70951 0x20c1c5811701c2)) (q (w 0x20c08b880a8967 0x3d1436b84b68cf7 0x1c9e23b8a5e8de7 0x9dc06b81e51eed) (w 0x1d7e37989488e87 0xadc8258f6f0ce1 0x79410e82771632 0x242ee875f1462))) (q (q (w 0x162c0c386f30e4e 0x57c23b84c70992 0x44c08b84b308f2 0x20c070838b0036) (w 0x2743a189d28717 0x1c9e25484b08967 0xedc1dc92110edd 0x1a240c584b30e4e)) (q (w 0x2740048b370bba 0x45c089838b01c2 0x1d446246898106 0x1a263448a5e8e87) (w 0x1a223afc4b71e89 0x20c07081170de6 0x1bce54f80828d13 0x1e262c089c909c5)))))) (q (q (q (q (q (w 0x1ec67968ce31ad1 0x132c7838bcf0ded 0x116c5588581098e 0x15e466947e1834a) (w 0x206c5f28f07100a 0x2edc1db84e300ea 0x115c25b84b1077a 0x1dec3cb87e11986)) (q (w 0x24c24a87610ece 0x3a4a03ac1a50bba 0x39940c58047099a 0x330c5c184550962) (w 0x3c0427248278126 0x210618b84950eea 0x21a631886d71025 0x131c3c8877b1081))) (q (q (w 0x209c558846d0fc2 0x1d41cd839906b6 0x6c05381a50502 0xa0623d87de80eb) (w 0x15f45318ce3223d 0x3c04271877b0f22 0x132c0c88be5179e 0x62c1de8bb7076e)) (q (w 0x115c60284b70962 0x3e41408cc31706 0x45c1c580e1092a 0x1bcc04986890cf6) (w 0x12dc65d42818106 0x28bc207859b0e2e 0x49d43c444e388b2 0x193c27183bd07b2)))) (q (q (q (w 0x131c265876f08b6 0x12cc0e78727076e 0x200459b8221134e 0x125407c81a500ea) (w 0x1a2433d81130716 0x45c37985dd0126 0x201c14080e10106 0x1d61c5880f0036)) (q (w 0x203a0d2c52f1cc9 0xc46fb42818716 0x12ce03a8083022a 0x153c272845b07d5) (w 0x3e440581211e0e 0x1d41c580e1092a 0x15040ba87fc87d7 0xe5c2bf835b101a))) (q (q (w 0x2ab2271c7610f22 0x138c4d582ff0d3e 0x105c028804700a6 0x112c26684c9093a) (w 0x33c422d8ab108da 0x38407c859f0966 0x20c1f584f1022a 0x127c34c80088967)) (q (w 0xfac08a84f10966 0x2002259c08301c2 0xcd457484e38d3e 0x1dd45e786bd168e) (w 0x33c4558846d0996 0x38408a84ed09e2 0xa0425980750106 0x361c1bc81748a5f))))) (q (q (q (q (w 0x25cc0ed81cf0f62 0x401c40090551596 0x132c20b8bcf0a66 0x1bb42ec84c7099a) (w 0x6940118099004a 0x12cc29781211c26 0x1d41c5808301c2 0x69603a88030502)) (q (w 0x1b1c32790e50eed 0x153c26384cb1556 0x38409080230dda 0x2d400441db80ea) (w 0x45427684f10d82 0x69418b8f6103b6 0x201c03a808301c2 0x1034070875e816b))) (q (q (w 0x104454280b5034b 0x319205ac083016a 0x276a0edc083022a 0x37dc1f78a232422) (w 0x1d2c2bf43ef99ce 0x5d4886853905fe 0xcd473e8acf0d86 0x66415b81c11006)) (q (w 0x24c5118ad113b6 0xb047a7849f08b6 0x167c335849f1626 0x13435181d107de) (w 0xe2c07080f91292 0x24c276811500ea 0x11c029808303b6 0x76c20880510812)))) (q (q (q (w 0x105a160c0b50502 0x26401185d9060e 0x48470980250106 0x252416080e100ea) (w 0x101425840b5816a 0x197c40d43078772 0x2d420684b7176e 0x125414082c10242)) (q (w 0x203a05ac07501c2 0x401a140c38b07d6 0x361c4008281179e 0x2640c580230716) (w 0x20c07080750242 0xa0453384568503 0x2641c584c70996 0x1d409080250106))) (q (q (w 0x62c0d684a901c2 0x69420b85331d5e 0x48470983070132 0x20c05a807501c2) (w 0x20c08a8a00816b 0x2ac41f78948834b 0x60c2ec8457082e 0x1d41c580e1030e)) (q (w 0x345c2788083022a 0x13c4628867103b6 0x20c05a81a509da 0x23e42e383ee8307) (w 0xe2c070804d19ce 0x24c276811500ea 0x251c271404d8106 0x24c0288053009a))))))) (q (q (q (q (q (q (w 0xee424f84170b3e 0x1d407081a50306 0x2c7405a8083022a 0x1162026c083016a) (w 0x13c459e40b58af6 0x2d20c1c075004a 0x20c026818301c2 0x20c08a875e809b)) (q (w 0x62a05ac41701c2 0x11642ec80b50a66 0x20c6328099004a 0x384a05ac04d0322) (w 0x1340c880750946 0x2c2a026c083016a 0x166c7d440758126 0x6c67040839e8a))) (q (q (w 0x1acc33e8364816b 0x10e432a40e18d5e 0x5c40ba83a30866 0x294c3088a7882e3) (w 0x29d430887848307 0x20320d2c20b055a 0x29a400441db9296 0xb060db8b2e8503)) (q (w 0x35441988cbd1ef5 0xc1e2b587cd086a 0x186a1c5c37d1a29 0xee41c581cf0702) (w 0xdf482181628717 0x102c21391b7039e 0xe2c36b8ec9085a 0xc1c30883b92332)))) (q (q (q (w 0x5cc1508ca08717 0x7341be86cb0306 0x109c76484330396 0x5ce30883b51606) (w 0x5cc6a88ba914a5 0x1b6430883070716 0x60e308924482e7 0xe0403187cd1891)) (q (w 0x5cc1dc8183054e 0xe942408e5e80c7 0xdf40e687cd0caa 0x10bc72f83a88307) (w 0x72e158837d039a 0x16b4183cd0f1775 0x10c6b482290c0a 0x36bc176817102ee))) (q (q (w 0x72c32882b106fa 0x18c0c181cd0542 0x10e30886d902e6 0xc1c2d68ca10c09) (w 0xdf40e682ed02da 0x10c21b84290752 0x60c15081cb0ca2 0x5cc36c806306fa)) (q (w 0x287453540438c22 0x379409040638352 0x40840038f7f13ca 0x2744e98277045e) (w 0x3c8c3d381ee82db 0x21320b8c01b0b2a 0x5ce15083ab06ee 0x5de41e84d10731))))) (q (q (q (q (w 0x60e4258627108d 0x39c41983690069 0x26fc53541cb8a8e 0x2fc402691c48453) (w 0x2e7c0878a22860f 0xe2e64f830686ef 0x47ec5c743eb9a1a 0x31e21f7c2a1054a)) (q (w 0x1baa205cafb01f2 0x1444183440d8b7e 0x14e422d840a884f 0xa7614e82768817) (w 0x268a217cc010b11 0xd847204435995e 0x10e66b08306886f 0x1ca41cd8d0502fd))) (q (q (w 0x1ac52344818ed2 0xc1c28589388947 0x307c4cf44a9879a 0x12ce07c87c48963) (w 0x5f2265c2cf0011 0x1b5203cc0790266 0x77414e43a18742 0x13360d38cde853b)) (q (w 0x13462e7832f1f0d 0x5f2271cc2902f5 0x1a040fd44ed9216 0x294a297c6b30d62) (w 0x27a299ce811e3a 0x2bcc4cf86ff08f6 0x132457c456b8dae 0x26ec31e457b8ada)))) (q (q (q (w 0x177609a880c8b5b 0x724172461b99e6 0x197e56f817a85cb 0x2002106c9290419) (w 0xa6c400466ba196 0x197e09a865e8537 0x19c629e853b0d19 0x3a5a088c1110975)) (q (w 0x4ec003800511c2 0x3a3c449467b821a 0x3e43984681912a 0x25fc29b46899016) (w 0x1a6601388008d1b 0xefa34fc2971939 0x3ec5aa43bf8a9a 0x1af680290468d47))) (q (q (w 0x1b0e17e89bb02f5 0x1ea2363c3cd1a65 0x107401c82410e0a 0x59c37480cf0016) (w 0x1f4c0bd8c430a56 0x1d8c481898b0e36 0x2002005c5470ec2 0x248435840cf9386)) (q (w 0x107c0eb416797c6 0x7942278aa683af 0x3b48f94241a41a 0x458c4c884368dd7) (w 0x1bb64c787be886f 0x15fa379c49901d5 0x1e2c3cb923f087e 0x3dca21fcad50eb6)))))) (q (q (q (q (q (w 0x3d14195471b83ca 0x187c482863c8e4f 0x1d7e7a288e88e97 0x36ea3bac7b31bf9) (w 0xaf436140f181e2 0x23a436389488f13 0x1ec6481817c8f53 0x2d23dfc179116d)) (q (w 0x6c16840b5800e 0x1f1600d887c85a3 0x350a0cdc19b08c5 0x165442a4027804e) (w 0x1f360e68e5e88c7 0x423a3efc1cd1ca1 0x408486545618ac2 0x1cb623b872c8fc3))) (q (q (w 0x39ca413c0071a5d 0x34b45be48418036 0x193c22a4847860e 0x79404a89371e22) (w 0x167c409840f13e2 0x254804484d93de 0xc26e86fd10ab 0x213442a44dd881e)) (q (w 0x3b2c093840a90ab 0x3dfc78889550a6e 0x41742a6899504f6 0x401c84890cf1002) (w 0x1d3c322900f16a2 0x115422d8ab1093a 0x2bfc44e801b195a 0x103c42684dd1016)))) (q (q (q (w 0x102e36b86db10aa 0x137600d8f6f056d 0x102c426c6d71e2d 0x13c4a3440b8d9a) (w 0x2542078af30006 0x265482e48558816 0x14e48078b51219e 0x1e1c24e874f0a6e)) (q (w 0x115422d88ff1562 0x87436680890dae 0x2bcc2058855128e 0x9ec04a8003081e) (w 0x103c57986d71292 0x127429b4089812a 0x115447f8af502be 0x25223c3c40f012a))) (q (q (w 0x2247888f3f14e6 0x1b344a3821d0f0e 0x364c00188550dae 0x102c04a840f15e6) (w 0x1e1e78089b88113 0x215608291c11771 0x21123c3c6f50f0d 0x153453e487d9372)) (q (w 0x214440e8a95108a 0x1e1e3c383d3107a 0x27da43ecb6310f9 0x22de8ba8cf9020a) (w 0x103c6c983bd0f0d 0x22440586cd02aa 0x54c8b689ef024a 0x1e1e20581590292))))) (q (q (q (q (w 0x21f245bc8b71459 0x1e1c2ab84fd0dea 0x1bf422d8d93077a 0x45b47bf88b70006) (w 0x744366814902aa 0x1b5c4f7804f04f2 0x202c092815902a6 0x25422a840b0112)) (q (w 0x55445b8cad081e 0x5640a48125081e 0x27bc36686d702a6 0x74420580891016) (w 0x1e1e027809504f2 0x33e415e89bd02f5 0x33e243ed175145a 0x21f245bca2d020a))) (q (q (w 0xa8414f8b790dea 0x3dfc13c81d10f0e 0x5640a986d713de 0x102c092804f0292) (w 0xe3a0a4c089012a 0xa7c3a48b270452 0x21f6312882e8f0f 0x35c461cf3f14e5)) (q (w 0x102c42682a11e22 0x103c36686d71b26 0x230e4618f1091c3 0xe6c70c902f10c9) (w 0x213a47cc7690ea6 0xd9408282bd1546 0x138427489c70faa 0x241640587830f72)))) (q (q (q (w 0x3dac4828f6111f1 0x125402684c713d6 0x16dc03481d10e9e 0x230c13d864f158a) (w 0x102c4058d93077a 0x27bc2cf86db0d9a 0x1bf422a8ab10dae 0x39ec00188ff0112)) (q (w 0x52444e88e1195a 0x35a034c095081e 0x3faa034c069052e 0x1a4426408991fa) (w 0x21ca034c6d713e6 0x401a0a4c86f0c4e 0x125493c42978dae 0x166c33b8c1a8817))) (q (q (w 0x19de24a8bc2881f 0xbf23a7c1e51e11 0x197618f86b10cba 0x4462437c62911e9) (w 0x203244ec1e5011e 0x1452470c81b1d6e 0x767a2801d0db2 0xc4e13b8a910625)) (q (w 0x24f40028c971e89 0x203247cc1e3003a 0x8441b1865f0dae 0x20143ff881b01f2) (w 0x24f447c811304f2 0x197e01781e3003a 0x3d0c88c8951230d 0x94089801b0cbe)))))))) (q (q (q (q (q (q (w 0x1b2c0f1801d11f2 0xd0401d8342803b 0xd0e4d8839a8077 0xd1a32fd0950731) (w 0x1c8c14287570bde 0x23e603680fa8bdf 0x8fe1b3823f0dd1 0x165453387df1c51)) (q (w 0xe1400d87cd0672 0xac5db47df840a 0xe145cb83ab0fbe 0x454c8c081a10322) (w 0x17d46d0402b8aee 0xce41058ff51a3a 0x204415083ad164e 0x18bc31988011026))) (q (q (w 0x82c19c47df8c6e 0xa841d68b270cae 0x37ac0c88b2691fb 0x241679c800891ff) (w 0x20341ad83f51009 0x159c40c8e3d1036 0x3ad426286d70756 0x202c0e78f45055a)) (q (w 0x20445e98a69143a 0x6c4018009102a 0x18d43158191139a 0x13164f888131002) (w 0xc5c27e8aab1e01 0x38f44028a7f010a 0x202c5778125027e 0x203407c80230056)))) (q (q (q (w 0x204c40a88110316 0x2ae42a78115004a 0x18d426280991712 0x64440089f10c56) (w 0xae00d88030aee 0x9482a8603163d 0x2409f802321f6 0x2749498973031a)) (q (w 0xae0c889cd0056 0x205414e82a12145 0x18cc31488011022 0x1f7a08ac8090c6e) (w 0x2004409881107de 0x205431b862f0c66 0xac08a89fd1012 0x15dc7ed801b0322))) (q (q (w 0x15dc6f5802b8342 0x4fe05d80e8822b 0xc02262d079068d 0x48ac439456781f2) (w 0x16962d286609213 0x3c520d1cd1f0345 0x242e27b88610c66 0x453429f886f09ed)) (q (w 0x24567cf882490df 0x378a48dc90302f5 0x2b041a3460d8c1a 0x2d7c15e891d92ae) (w 0x1d540be806b00e6 0xe6a039c9031356 0x223c54980730ec2 0x28c403584ec80e7))))) (q (q (q (q (w 0x9ec8238a8d062e 0x111a494c1e51ede 0x18cc46386cb1216 0x2b544b2861e9267) (w 0x1e45c986a2926b 0xd1a03cc70d0f2e 0x1d443ad89572032 0x8444fa8e008d47)) (q (w 0x1ac13b827503a2 0x223c351870d02fa 0x219c15e88b11526 0xc5c0e882fa9277) (w 0xd6c10883a704e6 0x1d443ad8ad5068e 0x3ec0bf493d857a 0x47c42bf89d50886))) (q (q (w 0x1aba07dc70d0f2e 0x1d9c3e4839b03f6 0x2e6440040fb81f6 0x224c09a88788887) (w 0x1f7e3ef9112929f 0x257617f81d11c09 0x73a4b2d2891001 0xb545a24979a086)) (q (w 0xb567ed8191053e 0x463a4c6cf451025 0x263219dc01b0676 0xa7c879498f93e2) (w 0xdf41d78815074a 0xcec0c88b95039e 0x15dc8b48fdb1686 0x15dc8aa898e875f)))) (q (q (q (w 0x263c6d88808932b 0xe740e781ff0fbe 0x6441d7899506fa 0x45a45a1833b0036) (w 0x2ada1cec5771fb6 0x206c09a82bd0a7e 0xd6c1ba8385100a 0xdd40c883aa86eb)) (q (w 0x20343ff8819073a 0xaac00d88030d42 0x45a45a1833b039e 0x23fa155c5771fb6) (w 0x3f6c3158801053e 0x2052155c5770556 0xdd47ed82ab2326 0x6c40191690ffe))) (q (q (w 0x20345a18819073a 0x682155c5770d42 0xaa03fc57700fe 0x644155807f19be) (w 0x1fe040880e8057 0x340c156899f0bad 0x426c2878511117a 0x68623b897118fe)) (q (w 0x37aa015c02b00fd 0x9e2015c02b0102 0x14da155c2771d42 0xc1a19dc4ab028a) (w 0xc5c17d439d89fa 0x3d9c6408d7a85f7 0xebe583856f0b16 0x20a255ce311001)))))) (q (q (q (q (q (w 0x143e24f80838d26 0x1ab22ebc08f1001 0x303c40046a18cfa 0x23fe15188008fbf) (w 0x13ea1d7c3af1e65 0x2002275c4f909d6 0x1340c64995a526 0x21c40049a3813a)) (q (w 0x115c1de926a810f 0x16022bcc45b0af2 0x152492784e707b6 0x3418045498a96) (w 0x41448189ab0c7a 0x2acc5a68274934f 0xe144f649ad8542 0x5c40f78f2103fe))) (q (q (w 0x1d041e783cd1e7e 0x6c150827704ea 0x36cc6ad81ee82e3 0x20020f7c01b1b9a) (w 0xaf418043859e9a 0x234416f88c4879f 0x200216fc8291126 0x111442a421b8436)) (q (w 0x22c424c8135050a 0x440440049b7919e 0x21542d587789373 0x26ee69f88ce8b57) (w 0x26ba4dec45b1821 0x49a469f49c186c6 0x23364668dd2938b 0x1aca4e4c27b0735)))) (q (q (q (w 0x23f440049d5921a 0xf46198d4091fb 0x1dec29f84990cfa 0x27666e987910fba) (w 0x1c2c4da865d09c9 0x441444644e5921a 0x359c429465d90fe 0x74417f48539002)) (q (w 0x41948c68aaa85ff 0x20e48ca886293c3 0x6c14982e493cb 0x244e48988c485cb) (w 0x40040fcc39303f1 0x1d844d38d748727 0xaf41448cb30cbe 0x4a4060428986c6))) (q (q (w 0x26d427289ba93cf 0x2952448c9b51122 0x380a4ddc6870a06 0x2d5406049f596f6) (w 0x14040828499026a 0x27de40589c709de 0x1d4c38783931965 0x248470043938ed2)) (q (w 0x2882490c5bf0d66 0x4141e749fd8b8e 0x1f54135888c879f 0x9ae405887f10f6) (w 0x212a4ffc50313b1 0x20f442783d30c86 0x280e08291949403 0x222a2c8cd7b0b21))))) (q (q (q (w 0x200a4dbc105136e 0x246a503c363126a 0xa0c547876101f2 0xa0e41588d706c2) (w 0x378a43ec87d1061 0x1894477491b8556 0x1ccc1864a0991ea 0x287e901863c8e67)) (q (w 0x246a510ca8f1001 0x24d248dc1e50c1a 0xd8c56a4a2386c2 0x28be44f887511f6) (w 0x1aba520c0f9151d 0x2e440e745e78bce 0x9cc5d98ec705c6 0x284c15185fb1d86))) (w 0xa5383ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,436943330585811472800078855681969345478671),(9,1035928528602734689),(11,1121523315909451977),(12,13423141001),(13,1581239),(14,1058469619772547207),(15,136903090692231),(16,571996610354788219239751999603),(19,8043748796171866595463),(20,8634008573885799587975),(21,1761313),(22,104580053358461655569883162),(23,1499200),(24,4685796232327512740683547532599351),(25,4612122900030191558685),(26,4649849668905177246855952763819621033412083729),(29,1414163272303001611),(30,19109802627395240610011181250073182240),(31,1393949039022681677936019624959045249339228186),(33,72846451574386283672502429),(37,1941675),(38,14161666199),(42,936862535705043083),(43,8302030243050049241230),(44,139104395567159),(45,711654507393851420),(46,66497856833785376934101131),(47,9150566931048664883227),(49,596757828217281727059444621469),(52,14698537099),(55,117578587760862821385158673),(57,22655572616751545168303781991916515148917261983770),(58,932351236409368715),(60,71282305685716634040921000708099268631),(61,708167596529302768272017711126),(62,23575750664013640577925126),(63,1761376),(64,1843415),(65,9187514493733734596722),(66,34760011924706101771321366),(67,596757829361011390870786367534),(68,8080651302515938771098),(81,26599578134303431016497166),(82,76473265944722270825103475),(84,8302021240796919095453),(85,8523413676186657964167),(88,8892371098751481864399),(89,63173310847859545213141137),(90,106113476518027),(92,27808651527870649867649038),(93,981904030141407347),(94,66497856833785376934101137),(96,27808651527870649867649046),(97,75264524664630714949877933),(99,309514329630138465305336471574),(100,8486484144393913065499),(101,874013476387037888069861900317),(103,1040432131183132718),(104,1085468127255675049),(105,28110587807869520008265734),(107,932341891634405515),(109,15828288263189386944582),(111,69823362131476081516896302),(112,7626810007714493832351594782195768),(115,940939013525403961419945697309),(117,37782326473739374294351901),(118,710606902395427608525661249562),(120,4462657536921223530864991035064458),(121,66498779238556251163148428),(122,1085497268072366281),(125,407816918597724227549122309963413363347768543753393391266080886087690),(132,1053965471933005857),(133,9150670557278186627245),(136,8523382168583600005267),(138,9664471073),(140,8043748803868984664179),(142,1053937979980242959),(143,117659959279767),(145,9187460451637516640371),(155,1824007880823758854),(156,626472924402976964624937893966),(159,4422102624257213091369524367876211),(160,1040427732532715665),(164,131956831862838),(165,130573139157396080288268344),(170,1135012671697158205),(174,1040455770481967273),(175,123709286916303),(177,4462669911486872350414054800588938),(178,123158187483167),(179,299616551602849651702133833759),(180,623989789920938291659305222299),(182,4746596410652631753776895146426527),(183,4543799549293695357042302686322710),(184,4888640136312828331440162961858702),(185,8892384591956231446688),(187,792354167776081625900378226718),(193,131956831666206),(194,623997044324473768516387455091),(204,1080969475833340048),(205,3579082724898160951313),(208,8892344071655555342496),(209,9187577559523090161840),(210,9298244493372705677481),(217,842268247806033966),(222,7933045816479311978639),(227,14905261979072161218600),(229,2556486943531336137242912836536177527533580327273533513745),(235,2069036061810208372705369107259398),(236,100616656707630),(237,10552519427318371049486),(239,12987052816778924843040),(244,309512515282083774287235506198),(247,9187514495383337705639),(252,6368961373794592712843636861444142),(253,33853797224871843798065196),(256,1058442130840871051),(259,127006882013353),(260,1121528813870252208),(262,41875550185329618828039415127968317470),(263,12987016787981636984849),(266,126458871267424),(267,309521584070576447957808676896),(268,75264524642109967967109296),(269,102815948431406),(272,1085468127255666827),(274,104576695600647841765367834),(276,70729281728434558066753693),(277,1139547611030298790),(278,1139507474493440166),(283,8634125667475641458857),(285,4612122915974116999197),(286,126456319918127),(287,114859537981668596111482906),(288,4746655843864587399496715541536906),(289,9298212968722586116187),(291,1121499123901980838),(293,9298023808194401697969),(295,36574286156377732552253472),(296,1670888794243072032),(298,71636972226331059042861204),(299,66499000698579723998519450),(301,6369444173129812637842476311650351),(304,37782289463144991374442527),(309,41875712459469587563888729095205036090),(310,8357145113593232685493246939848736),(312,1121499123834839191),(318,517249968773450285720801619279105248075823),(319,1058459725644292241),(320,58337349233919202616754310),(321,2676403881952805720385804446764945687640793114),(322,27506087995559712257204246),(324,556722723802846370701950493530135640408095),(325,117277610963797497126060049),(326,37783396492999085485940824),(328,33851841631294956146851856),(330,97318390079534),(331,15436832815),(333,97318121644078),(334,1085494515534733454),(338,9187564043224099520687),(341,833264898855452814),(343,1139516820207960110),(346,8892344067806324850833),(351,15101272279),(352,1013428677173059741),(353,8043708259925788049435),(355,8892371076209278574706),(357,282266651374322594358569009170),(358,62263258792884897795268634),(359,100617327632498),(360,869296994677686418),(361,819754100241612915),(362,75263897281646634898538529),(364,8671005642625087955083),(365,767579045237236939775961128998),(367,623989487689375270816709279792),(368,114859759342597481028821024),(370,1058472369222705325),(375,9187523502581048852648),(381,1396217593001820198),(383,1396207697464320022),(385,8523364149785433104498),(387,127008090284239),(388,9150666051479267647654),(389,131956831895610),(390,767611684168065468537604784168),(393,55314997863460324112515214),(397,1842038771873669164),(403,453139555803097756709925568650),(405,8634044614227690414194),(406,927828394523099279),(411,9187564043225106227375),(413,8117553798961654112403),(417,1400655221998616608),(420,1414224295265525810),(422,299610809352780439751368302624),(425,299616249703454172813558284317),(426,128658296782878),(434,9298276029016866521177),(441,1917158),(442,3914973042294425315473053754777631),(443,69823399115038421580767366),(449,1139543210769096880),(450,8744810635517526065198),(452,284755831075917288663650066470),(453,1121523315238363340),(454,5821630970221717283651234472132634),(457,71947000857817276047921273643926290454),(458,9298212968722585886781),(462,127008023109721),(463,70729023460508926341406892),(464,1859771),(471,8302016736099256500381),(472,1121515068766822581),(473,216059672625224),(479,309521584070576445756839034909),(481,16107552882),(484,9187491972435854737441),(487,93695994163116321102151711),(488,15237528551280588808230),(489,9150449851754554531870),(491,67706930164301650977751182),(497,579425459257975626493840007265),(498,9187564043225575850098),(500,614091105900306089425457766568),(501,1121528813870309583),(502,1139543211909562401),(503,9187564045425672986799),(504,132505044328562),(506,2535600816705977789725482202652727),(507,86867257516055),(508,594282250333222840224126910603),(510,36574175444400187866800160),(512,12765628834200420605963),(513,75264524642109967228846253),(517,63774047033422727061168142),(518,1693488165703065656),(519,70730536237639808068935794),(521,9150449853955188408377),(522,72846303964405995347959950),(529,1085473625216540847),(531,1121523315909517519),(533,5111763977948954719381432126767249),(535,76473192207307014848250063),(536,131955221250102),(538,517287690242628605853346771535619414253600),(539,29318849468124207614500886),(540,1040453024387555530),(541,136355549659256),(543,156546007539287597799713708712786114355226),(544,995415378779332723),(545,1058441029919817774),(547,29319845736435318991872026),(553,8634058124475004362845),(559,123323420671523352985853984),(560,708177871660773688811612012558),(561,9335174030109829619916),(564,15436726319),(565,8670983143871089336518),(567,116562259992721),(569,8560329705972183736494),(570,131956832157786),(574,4888645093211510583189242364878991),(575,12987642854858415677472),(576,1072108970650359255324858507286),(578,7932937721842857205875),(579,1085494517279613073),(582,5050914270538354700687120524247155),(583,96718677800160054364004384),(584,1008923428546789520),(591,118211795902578),(592,788217356501565579),(593,43221496380180544797007894),(595,117112149532786),(596,1040455223410811022),(597,1085460979356147758),(598,76171514199764863985188979),(599,981902380739747955),(600,71032915311550745426919631),(601,1040432130980995095),(602,594279228978066643760893263987),(603,981902380672106611),(605,8523382168583599734931),(606,57491484122092335728539755907505143818),(607,11585046203638290464813),(609,309514329630138468605683433504),(610,17833500702891379806879758),(613,824257147361607794),(614,118208171581585),(616,76171514154702476680700019),(619,56826155070416369027793036),(622,594267440659900176538755268723),(625,19647258430245742634549270),(626,1042382087327481035551121268758),(629,968387732626915470),(630,19647110820264355939172366),(631,9150593986729276547159),(633,537320987417808517285672173590),(635,9298140911124588765262),(647,9187514494833447551090),(650,6863013050369096867955),(652,9150639026031869763671),(654,136354476007638),(656,1013430876330262673),(657,87421711687819),(660,1013428127551463581),(662,104576326557677776622018591),(663,62476170258213150600719049684406378540),(665,5132063720829846719331571307241614),(676,8276094731445308140653526317793302),(679,114363102060679),(680,1121528813467689120),(681,1040427732599824519),(683,9187564043225642967215),(684,121510733349021),(685,1932167391618990112),(687,547204257560530228344279793686),(688,1121528813467205789),(689,9298276029017134923869),(690,62266395036647996691439750),(691,1396198901304148006),(692,8634004066987234681004),(693,40047760311270734364288657925132599411),(695,1013428677307007133),(696,1135030266232520860),(697,871575679870109442291643645984),(700,281777395940179522902717084389051325669398),(701,76170591772482038731997334),(706,2072655),(712,8302007725051442626717),(714,139104932995265),(716,129208120270962),(718,136354878570616),(719,15705333875),(721,126456722620463),(722,111829918476949987696984103),(723,37222846517228019213326998165016182928),(725,86062900003003136018570180637081017500199809949360154),(726,11474266657253639839758),(727,72846525437937515333279914),(732,71637525826843542858285222),(733,1445724207648178236),(736,36573880323514957748928556),(738,14462751814677760114728),(745,1121528812863619241),(746,2535585955985303265378411156332566),(747,113809185431598),(748,113813212414094),(749,68004143636384615990812698),(750,119850727104539),(753,126035128862779262621941786),(755,931007382808550653255804756024),(756,29079742750146929419105613692732178458),(759,47688224791941319975341748846529298454),(764,1121520016166494365),(765,1058442681200550027),(774,1040432131384664214),(780,6752319075129433923726),(781,4422043191648207389129865458606102),(782,5111707018196975146580953457221654),(783,11806461178467179749408),(784,11806749408842458857489),(796,14462751815227515977774),(798,10551929453568162258958),(800,37783101264017565484982304),(801,36574175444400737622622240),(802,1008911880117420065),(803,72846414644862741695029414),(804,13873000950870357991480),(806,4766878825091691523225683280257139),(813,1040451923734741107),(814,41875103893066900871162440650368221206),(815,284745856294081232413839851546),(817,13651113095329869389874),(819,16443531378),(820,4665493998454194643506903682244640),(821,8633913992795328397358),(822,37782916774043986778521632),(823,1121523862846480534),(824,307044495029292585181373857844),(825,15235178610),(826,1085495066498539680),(827,63774194625391914270318606),(828,37783396492986988307603485),(829,7600882812768327278739),(831,13872496542212319518776),(832,4543799551108154024646519560601626),(835,9150666047630171045977),(836,1040445322906222615),(837,15705161775),(838,4462672391598191393412995985096819),(839,61479310120983581885907971940762877992),(840,623989789920897730672067838097),(841,136905641074802),(842,136905640812658),(843,134704470073458),(844,118210050646062),(847,9187564032779745616045),(848,13872514559911175979096),(849,8681307118151712408278467210526746),(850,1135041810500321395),(851,1085481322938507406),(858,9150639029331613376646),(860,6457063067064403083292),(862,6863017558367844589683),(865,16926990841650492131721238),(867,74962256293718162717466831),(868,3579439765654531617179110517549393493321203744),(872,43222492662000807533862934),(873,8523364149783822516369),(874,1532018),(878,1135035763589070963),(883,8523224525001301680266),(885,1967621532168661969764119082123278),(886,284745856257174233466464870422),(887,1085491219147350155),(889,309519769833269774274917711901),(890,117659959279639),(891,1884207),(893,213856219643910),(894,8486466158039661658246),(895,981902925864427635),(896,213308745809960),(897,162183602864200),(898,222652312666118),(899,37782510950181810334679046),(900,224853617901608),(901,3449143),(902,3514655),(903,3547451),(904,37782916774058281973399612),(905,5111736738430579021288643240517664),(906,9335137988668561154249),(907,1117019163707097185),(908,9335174030110903435433),(909,8523220017003560591474),(910,8597218666330316988586),(911,869290946491195534),(912,76171219020334487509377243),(915,968387731620257906),(916,3547423),(917,33853944816841031007174696),(918,9335174024063186772175),(919,3187043),(920,1040449725315334286),(921,6287799533827022899667315317899304),(922,14020088505352482938909),(923,3219811),(925,36574286156395326617550880),(926,32038452888361113923944458),(928,8634058125027579355278),(929,106394770294026686327029792),(930,596749969571990183645884940344),(931,12987052816778589241376),(932,869298093920878737),(933,299607786041985620508739362830),(935,9187564043223428407471),(937,3547447),(938,3383611),(939,3416379),(942,1711498158918041660),(943,16107815026),(948,3547457),(949,222656742391880),(950,195168951697480),(951,64685206127272410331078795),(952,1022601344229814078840305811543),(953,224306009833544),(954,126034796857414182844719159),(955,1884334),(956,19109802617489906538005272892369387551),(957,3383639),(959,284755528881373903497283764246),(960,3514711),(962,1085497268139204777),(963,623992509081560092557268222097),(964,284744042757759830836367278102),(965,3514715),(967,103915929821352),(971,3514721),(972,623996742093032377856596467912),(974,1418687215110324256),(975,11585118278274758623261),(978,72846304045474638944657577),(979,76171514199766513923522731),(980,9150666053128535351511),(981,8523238035801190350995),(982,139100703809594),(983,26297162157928486757777430),(984,1860004240370647054),(985,3416435),(986,299616249518986732075724759071),(989,9187564045425673248975),(990,1085497268072161446),(991,981886983817388059),(993,571994192503022884788084400151),(994,9335174030109896532046),(995,8634058125027579117706),(998,66498631651092862805975184),(999,126457663143994),(1001,3416445),(1002,9150593984536695742522),(1006,3383667),(1007,1085460978416574510),(1008,8633913992795529773191),(1010,16108011726),(1013,4888575735318684794046332956573725),(1014,1085494518890602715),(1035,75264524642104469267742834),(1043,6899897521971211141153),(1049,981871590654828571),(1056,76171477090079192420450460),(1059,69823509831548701609443443),(1062,1966299),(1065,623987673857924007602229084191),(1066,26297162157928485549760538),(1067,128657894260832),(1068,579425459663898571157869510815),(1069,131956831944768),(1070,309520072913274905323253260317),(1071,15705358542),(1072,138553901826172),(1076,1794095),(1079,9298239996920775581789),(1086,131957100085276),(1092,1085496716705276043),(1096,69955653855569445169670854628402978838),(1102,8892371088853662294161),(1105,7018337710537631101633530939990094),(1108,116010826260627),(1109,1085484072322023622),(1110,1008893188419747873),(1111,1059731987518848873676346228762),(1114,7674777888649368551563),(1115,8855491097759551512599),(1116,67706930236360894685855894),(1117,120408805597319),(1118,1085495068377948360),(1119,1687665),(1121,5111763977948659571476252773941387),(1126,309514329630174497402702463008),(1132,1966254),(1135,131957033328807),(1136,94909974980581996682952735),(1137,1040432681274695731),(1140,16108044494),(1141,1013397337870090382),(1144,1139547611097399374),(1147,8560329705974331482318),(1148,14351814604369510408207),(1150,74962293083605374415929390),(1151,132503030603822),(1152,16108011694),(1153,3383583),(1154,6161933183980342984842),(1155,10551947470165694996502),(1156,8855274924974552252467),(1157,9298194960924501876829),(1158,3449209),(1159,3088705),(1160,596758433233301089616807788576),(1161,8265123232001669980187),(1162,131955221037084),(1163,1072109273214080734491128037431),(1164,29319698112917294823981078),(1165,1040432130981806222),(1166,52178486814857015110190098567072727066),(1167,10588994101595125514272),(1168,576916632556178036795283791910),(1169,1121528812326477993),(1170,66497856869814173953056908),(1171,8855473062466563088465),(1172,314451815297975808918025971585248762519578),(1173,1139543211977072800),(1174,72846304045475188767637681),(1175,614088083290492036487918715022),(1176,9150666051479267770566),(1177,4766935775170271489002312718082074),(1178,299616248522722925113529073690),(1179,1044962122311065775),(1180,977397681265098894),(1181,2765572829193303856037957016357895402967785498),(1182,1059735010793124028277760385050),(1183,86441553801713007995387935),(1184,708131022280062442320593084447),(1185,8855301932278463569979),(1186,1966183),(1187,8486322025257252274310),(1188,16108044518),(1189,10551947470165694996494),(1190,1008911880251637793),(1191,8043645209524696244251),(1192,1013423728900579470),(1193,1013406134097330321),(1194,968374535870169230),(1195,11437526296992653131814),(1196,136355079839911),(1197,11806479192865622130736),(1198,767592950577837568706499502102),(1199,76171182131349388753494155),(1200,8043748803866770071667),(1201,8892344074404871282845),(1202,869295893890867246),(1203,1013416029701980302),(1204,19647258394216945615552526),(1205,842269349062525062),(1206,4868355254758180790965210977534094),(1207,86446239585456102966550550),(1208,1085491219751624864),(1209,932341340871843994),(1210,9298010295746184970396),(1211,69823804979453883109982376),(1212,9187347838004714791069),(1213,517286689366230118061172669833153459150879),(1214,1085491219751575712),(1215,7785363769252576936051),(1216,11806461178465904492561),(1217,309520072249192106574746091552),(1218,309521584070549411513952895005),(1219,707150362641645626),(1220,102814874558598),(1221,3383643),(1222,933994),(1223,1425522),(1224,2580767),(1225,8523364152535823220878),(1226,932333094467428398),(1227,87421711769734),(1228,9335169526511208890573),(1229,1013430327178813600),(1230,2535585955985303143781221217329166),(1231,1040449725382910154),(1232,139103322218696),(1233,950373332574011551),(1234,67705712620638843091812430),(1235,124824800856404757194203143),(1236,120407194820742),(1237,3383607),(1238,5111783787106199814675283563782319),(1239,309521584070535900715876286496),(1240,2629943),(1241,2810167),(1242,3449175),(1243,41210489944713503788095732364421103647),(1244,1121523314097201198),(1245,614090803668810644567303594071),(1246,596758430023418982762189094944),(1247,869290946961080477),(1248,309521584070535900715809177632),(1249,1040432131183337622),(1250,284753715345052498620337020950),(1251,9150593984536427307062),(1252,1441249191900151840),(1253,1013431426891743432),(1254,932333094467510411),(1255,106114953126063),(1256,37781108803955435071840278),(1257,932341891634380959),(1258,1896081970556502072),(1259,131955221053470),(1260,20771641890459601515178760084308738080),(1261,788217906391629963),(1262,9187564045424129581225),(1263,29319845722916825407553568),(1264,616566985868155844339051200693),(1265,1687655),(1266,30908242691770971038228546022875070486),(1267,27808651527870649867673622),(1268,7084265876919165763648),(1269,932341340804694166),(1270,1085473625686343855),(1271,1794162),(1272,1425515),(1273,1917102),(1274,614090803558139171936910303347),(1275,4326682165845732437578272700086630968409194527),(1276,8301967184405774606478),(1277,842273747645841542),(1278,9187564043225038971025),(1279,2535600816706494325583344669671456),(1280,5030631850959625915637973905571870),(1281,284753715345052498620269723679),(1282,3416411),(1283,450647957696371392757937471514),(1284,138554573144188),(1285,8892371096552592826482),(1286,1008911880251736097),(1287,9298028305192797995054),(1288,1121520016703488160),(1289,1085496714558021798),(1290,7932888169051407433874),(1291,1085494517078237230),(1292,539807147055739804713724559475),(1293,8301967191003851128991),(1294,1085473624679514269),(1295,26296202859673312393682958),(1296,4685689749835030899639020742246426),(1297,299616248522718419313334919194),(1298,62871780463815627174445190),(1299,68009899709672679297040544),(1300,968374537144442910),(1301,128657894522976),(1302,131957100101662),(1303,6369300612286909530330409959120922),(1304,1040432130981970062),(1305,70730683825120790760251596),(1306,557138307347426673832609693840),(1307,616566985831266862540575596744),(1308,128656686170142),(1309,1135009371148263485),(1310,1058451471387484224),(1311,864793938631483456),(1312,4685689757390817272230452144586775),(1313,113262583087151),(1314,8892344067255361183910),(1315,19647110820264355939139598),(1316,1085496168627806416),(1317,842269899086766219),(1318,932347939015483531),(1319,4888575760105759737261836163317904),(1320,972895731307430035),(1321,596758131850819788556148547699),(1323,616566985831266863640556929184),(1324,8338887703498350567538),(1325,132505715417264),(1326,1932097572362125344),(1327,16108044462),(1328,128657893621807),(1329,1135030266030686301),(1330,72845455409661261185933454),(1331,1080987070167130256),(1333,70729281728434558066852000),(1334,96768432914478),(1336,1445719259778662482),(1337,9298244509318241452204),(1339,8634058125577939419334),(1341,7084382987553988771984),(1342,37783211921949166198521888),(1345,968361341193633926),(1346,118208171532426),(1347,710640149700285549333606301718),(1348,37783396497499936803749944),(1349,1058459725174497422),(1350,98967926169768),(1351,4685689757393953241241532473016346),(1354,9298275992726473170974),(1355,113810124955694),(1356,113811198697502),(1357,9150639008432972570679),(1358,824246153117778054),(1359,100615985488010),(1360,932332544577421451),(1361,13651153631026661179442),(1362,571996609764109550677930729494),(1363,8633913992245169733770),(1364,136343804387383),(1365,1121528813870317752),(1366,93468018196519),(1367,1581110),(1368,132505379938511),(1369,623997044324487282064853688491),(1370,14020088512500852293692),(1371,309521584070553912365539541018),(1372,932333094467453063),(1374,770066411365351035276938838048),(1375,11806461178466844147744),(1379,9335174016363853611176),(1380,1035925232752582790),(1383,103915594293390),(1385,8486322022507198136366),(1386,11585073225236054728730),(1387,596758736424482141547269578918),(1388,1103481976277581939),(1389,9298244509318241714380),(1390,1085497268072218825),(1393,1085491220020134095),(1394,1040455769877454919),(1395,70125962543784709300363351),(1397,8302003220902328230038),(1400,569508639874179046496250413171),(1401,1040449725315760270),(1402,123709890977992),(1406,936862535503962271),(1408,9298239956233342165041),(1410,134704738697416),(1412,75264524655616365983866994),(1414,136904298930380),(1415,136352328261805),(1416,138554572914812),(1418,9298280537014675341427),(1423,932356186829086879),(1424,1085491219147604166),(1425,1058460275534192779),(1426,8486326530506415587462),(1427,106115020226720),(1428,614088989948012807706455433376),(1429,1139543211977138336),(1430,777488611213829415970521333810),(1432,1117016417008984224),(1433,8301998709603099066502),(1434,1121520013012082833),(1435,8670902060383414247575),(1437,1966310),(1440,101716906573991),(1442,869291496649851040),(1444,118209782145162),(1445,1292586425544015904),(1446,75264524642109966758838415),(1447,1013410532143898771),(1448,128658297061440),(1449,27808651491856696322809878),(1450,1747449987975569480),(1451,136355549855864),(1452,127007620407462),(1453,1121520016703504534),(1454,16926990841650492131688462),(1458,132505110650929),(1459,15436726446),(1460,9298244509318241820880),(1461,10552217703737335218207),(1464,9298280536463375671411),(1465,26599578080272879938953242),(1466,29319698112917294823981070),(1467,10551803340134145040406),(1468,86871888756769),(1470,1040449725517127830),(1471,716158662817693830),(1472,62871780463815627778539664),(1473,114363102093451),(1474,29319845736440270149648410),(1475,32039412254177976394006534),(1477,26296202859679909463449626),(1478,1121528813870080169),(1479,136902151184556),(1480,1085494518957400233),(1481,12987052816778052313120),(1484,1058442131310518414),(1486,103916399558813),(1487,8523364149784896331926),(1488,129205167022126),(1490,37782510950181813489213480),(1491,1013406134097363089),(1493,1085491219147604103),(1495,76171477090073694795202716),(1496,8486466158589753508040),(1497,7932924208295196278922),(1499,2072690),(1500,10551929453568162258970),(1501,1687726),(1503,136901614297260),(1504,11585253399457786454071),(1505,27506087995559712257204238),(1506,65894390138245978464043143),(1507,100063678832697),(1508,1121523315976364201),(1510,1040455772629491847),(1511,1121530463808970968),(1512,8671005660219488985293),(1513,968380033428332691),(1514,126456051654710),(1515,932351236409311377),(1516,12765561280205473407007),(1517,74961665925842512922607814),(1518,74961665925842512922607766),(1520,12765664863547799822362),(1521,11437373169657520209951),(1522,8486466158589753491595),(1523,710635919714376543991970873366),(1524,123709354016928),(1525,132506990280809),(1526,98416425255046),(1527,1585381974309797920),(1529,37783211921946417352228890),(1530,1121528814205984976),(1531,8633778867209890963487),(1533,8633913987295756763182),(1534,9187564043225643262066),(1535,114363102224523),(1536,76473192207307015183794383),(1537,5050916748228279694518374927663136),(1539,66498742218955219549765772),(1540,3911169165215450349574),(1541,1013430326641533073),(1542,616567892931486949886678958248),(1544,596758433233301074223644999712),(1545,981886983818403975),(1546,828762947421626482),(1547,76171514199766513923891408),(1550,9187564043226246914162),(1552,123709622509646),(1553,4888640139939974774716667598012592),(1554,626472924402985975673557475504),(1555,940939013525403965817992208413),(1557,846816880043695580120248672326),(1558,986388934446801043),(1559,33853944816845430664527916),(1560,7707625169460437423097580949741640),(1562,869298643475431581),(1564,9150643526327190954077),(1565,30830486416546749686562822),(1566,75264524642109967228846280),(1567,34760011924706101771714630),(1568,103916131229846),(1570,128658296979510),(1571,126458870366255),(1573,37783211921949165929889821),(1574,139103053611165),(1575,136354476007629),(1578,1085494518957662409),(1579,1085473625686147217),(1580,111838699131638170830815282),(1584,1085495067505336465),(1585,859185701154617269142688104474),(1587,9150593985088197378198),(1588,7600923335263932358715),(1589,1085494517749522601),(1590,1040449725517127703),(1591,14905428604010761609222),(1592,127008761258150),(1593,30829305680793252013359110),(1595,8486371564852415193233),(1596,29319845686869884500394006),(1597,7637780809464249835658),(1598,1085491220020101280),(1599,1085491220020125856),(1601,8523409193480435769459),(1602,9298244509318174605513),(1603,126458401448087),(1604,1044962120432017454),(1606,1085491219147259993),(1610,8560329705972183711912),(1611,6863013045421294633075),(1612,8523233532200489115763),(1613,1121523315238314134),(1614,9187564032779745624237),(1615,136903762043084),(1617,1121523315976560841),(1618,123698749366295),(1619,75264524642109967430238414),(1620,9298280537015010918515),(1621,76171514199764863985320051),(1622,1085491219147604110),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1139547610493149365),(1627,1135044009322422387),(1628,1085494517682487497),(1631,10403111055),(1632,1121528812863414441),(1634,7084346957107501006992),(1636,529901812135089096124200550547),(1637,309514329630174497402702397472),(1638,842273747646120104),(1640,132502963167313),(1641,5050916748228279694518374927654944),(1642,932341891298746414),(1643,123159866687693),(1644,544757697290793402271590924428),(1645,7932820615057198104710),(1646,36574286124867380379582496),(1651,1044962122311327951),(1652,932333094467485841),(1653,8486479672687237652682),(1654,9298280541962477576307),(1657,3914940843157395123115444261830678),(1658,1085497266461483153),(1659,70730683838633239379574991),(1660,131957100298294),(1661,120409073868934),(1662,113808983597131),(1664,1121502422638174368),(1665,121510599155912),(1667,85771571175457),(1668,2072666),(1669,9298244509318241714379),(1671,1058460275534569670),(1672,76171514199766512648708300),(1673,972895727683526770),(1675,932353985255563403),(1677,616564870211051010642616639692),(1679,1121528813870227632),(1680,27808651491856696255627278),(1682,1040445326933483655),(1683,1040455772629557383),(1684,1044962121035858055),(1685,65894390201300223350005895),(1688,1040449725315375251),(1690,34760233285634986286137366),(1691,66498779238543056822231180),(1692,100067437764751),(1693,1067469673812541582),(1694,1121530463137489065),(1695,12618090910408166268950),(1696,12618090910408166268998),(1699,27808651550416138681237526),(1700,131956832206944),(1702,9187564045424532250829),(1705,277331515939620290400600293420),(1706,79167991570447),(1707,1121528813870399686),(1708,788217906391654539),(1713,1121528811319795827),(1721,128656686366774),(1722,1842004685268148230),(1723,11806479223652350337056),(1724,1747432393037717551),(1725,123709890822301),(1726,1013428677374443677),(1728,936862535235395630),(1730,138553901154351),(1731,72846045561347634715918478),(1732,8892371099300633370793),(1734,1085463729074946190),(1735,616564265231213465769741877280),(1736,113811198722191),(1737,932356186829086859),(1740,41875225666765077449196669880588877850),(1742,896312544523829383),(1743,9187564045425740357849),(1744,1044962122311000233),(1745,4543710409148386094868209466605594),(1749,27506309415048039130251290),(1750,1121528812326428718),(1753,1049465169229701254),(1755,97318255845422),(1756,106115557187752),(1757,544755278406032920444406988938),(1758,94905289007702009469853725),(1760,1040448076048335047),(1761,623997044324487282064853745838),(1762,9298167937122211668057),(1764,1085481323207401670),(1765,5050894460773731803735194545209366),(1768,8265082710607321956496),(1769,12987070831177367224352),(1770,69823546725036849028481158),(1771,70730204160225930347012234),(1773,8633913992245169840270),(1774,968387731083485319),(1775,594281042588184021138830131342),(1776,1013430876934512797),(1777,1040432681274695830),(1779,8264929570068720001055),(1780,8523413684433464967302),(1781,15033958433),(1784,1040455773166624934),(1785,616566985868164852638690050230),(1786,1040449725651321031),(1787,69823804979453883109982342),(1788,968382784086392978),(1789,19109802617489906722472713629464903711),(1790,111829918476942290041921591),(1791,72543814313632103021019278),(1792,11437499272096421175334),(1794,1044962121573064870),(1795,12885696545),(1796,284754017687187866718277197846),(1797,127008760782983),(1798,623997044324473749823011897524),(1800,96718677547955175890878481),(1801,117659959222411),(1802,1917041),(1803,828762947891486858),(1804,792357794553666578273781809182),(1805,9298244509316563935374),(1806,1121528813870399654),(1807,1884239),(1810,1040445877024710791),(1811,936862532618076299),(1813,9187491979584358441120),(1814,1053963823470960778),(1815,8855446081008154804368),(1817,1035947225669755014),(1818,1121528814205788361),(1819,12617969311018801094687),(1820,8892389088408227872910),(1821,138544975421531),(1823,1013430876934512799),(1825,75264524664630714949877934),(1826,26296202859679909463449614),(1827,8633927509092037157030),(1828,788217906391597191),(1829,1589834447854518322),(1830,284755528844466903999347687453),(1831,56826413423925238221193362),(1833,96217938935951),(1834,37783396492986989851140125),(1835,37783396492986990186684445),(1836,36574286124867380446691360),(1837,9335065929424584671392),(1838,8523413693231168536710),(1840,1085462629361762350),(1841,101716571013289),(1843,1925244),(1844,6862977020473640075402),(1846,1135026963334570077),(1848,9297996733813703000093),(1850,1117015867454546120),(1851,1121502421899903136),(1852,1085495068646342832),(1855,1085497266461343889),(1857,69520060742900351029821599),(1859,74962256293718162583183475),(1861,932332544376094855),(1862,869290946961080462),(1864,9187577554024525258919),(1866,1121530463204679852),(1869,1085481872359006368),(1871,1013423729102020743),(1873,56826413423925238221193367),(1874,105562780213279),(1875,97317987409966),(1877,86871082803233),(1878,1040455772025577518),(1880,1135028616763613340),(1881,1058459725174530187),(1883,94905288935630121780789279),(1884,1040428282691182727),(1885,1040455770549117063),(1886,131957100593242),(1887,127558852501670),(1888,96768768532615),(1889,1040432681274704047),(1890,72844680538322124993282214),(1891,15235113075),(1892,1062978720112394410),(1894,104576326562183576145059869),(1895,8043483027159472398353),(1896,4888640140241800257118470627647603),(1897,1053944579802652841),(1898,916113412467674390415538610231),(1899,9298244509318174744777),(1900,1121528814205984944),(1901,1085491220020134100),(1902,9335174027362191507637),(1905,72846488427326089379168412),(1907,1589803657770450986),(1908,136355147006072),(1909,1117024664621359272),(1911,9298167939323516395550),(1912,1121523315976298665),(1913,1013423729169260689),(1914,74962293209700666021634190),(1915,4746653366473757432139193024839814),(1916,9335151509361906786461),(1917,34760011924705551143452694),(1918,1040432130646196270),(1919,1008920128266493985),(1920,136354474958935),(1921,70729798237272468278558766),(1923,136354475982937),(1925,12618550290764498919494),(1927,8597025012095827361942),(1928,96768768655499),(1929,932345739991900206),(1931,1966314),(1933,128656686448704),(1935,576949579437753854169768378502),(1936,76171477306278366571667631),(1937,9298280541963685331113),(1941,584378731421040985658298343599),(1943,9187446934790850674869),(1947,963870387023831186),(1951,128106460790951),(1952,1121520016166224029),(1953,105563720646689),(1954,1925234),(1955,74962256293718160435380270),(1958,8744810635517526139046),(1960,128656686399546),(1961,9150688560678224183411),(1962,7121253956603356643485),(1964,1058457524674879630),(1965,932345738918355079),(1967,1040432681274703918),(1968,136352328237113),(1969,8523413690482456576143),(1970,6863017558368448749683),(1971,1687666),(1972,16108044335),(1974,824246703410618515),(1976,138554573111420),(1977,824250001945419890),(1978,4746653365566915461945481910894726),(1980,9335174025159879524520),(1982,4219253764885110406635521900691482),(1983,96768768565387),(1984,1135041810433212531),(1985,1121523863517569138),(1986,9187564043223428407410),(1987,9298280537012527595635),(1988,9298140883638609731611),(1989,720663362090942603),(1990,9150598488137800417440),(1991,72846414644858892733243558),(1993,869295895300268189),(1994,950359589014364275),(1995,136904768463029),(1996,869290946021531787),(1997,936862533691826311),(1998,76170370253893076089987159),(2000,1884366),(2002,824246153319178382),(2004,1099002567986659442),(2008,9298244509318241714317),(2009,138554170261628),(2011,67706930173310499835478155),(2015,62871780364736984255660168),(2020,4543646026293627706599692049244219),(2025,9150404784419448447030),(2027,27808651527885493341773846),(2029,123155906691105),(2039,1040432681274720431),(2040,8301994203254759858316),(2042,1040437628540108969),(2047,8523364137141049614495),(2048,11437499272096421175318),(2050,828762948898177171),(2051,15705358383),(2053,1139543211977146528),(2055,128658297012282),(2057,1916975),(2058,75264524642109965081100456),(2059,544755279439118145865691332752),(2061,123158188507169),(2062,1687659),(2065,86446239720617418101612566),(2066,1917134),(2068,136355146301487),(2069,128655343173679),(2070,1085495067438088337),(2071,11437373169657520111647),(2075,777516413555760094553181634604),(2078,710595718614070529746301829142),(2080,93469830922286),(2081,1121502422235340957),(2082,1013416029702013070),(2083,6863017558368784269427),(2086,788217906391629969),(2087,132503030833198),(2088,932341891634380939),(2089,8523413693231168536719),(2091,932345739992227975),(2092,1085466478122434606),(2094,128658297323616),(2095,1135030266232520905),(2098,1121530463808970936),(2100,41875732783973988844894913459260096719),(2107,15089914059146635075594),(2109,18136064199188363872485390),(2111,1085491219147391136),(2113,1121528811319795872),(2114,1013430876934668495),(2115,128657491869786),(2116,708154901664426648692720926751),(2117,224307486441571),(2119,1121528813467697312),(2120,138554170458236),(2121,65894353213230434428870807),(2123,126458468614234),(2124,15385102504420222361626),(2125,1085491219214500000),(2126,1085495067438227601),(2127,17833574498879822037737478),(2132,14020088509750865256508),(2133,1085473625686343726),(2135,1121520016233693344),(2138,213862125977699),(2139,9335174032310597722319),(2141,1085491220019675281),(2142,1085491220019667089),(2144,132505983983792),(2145,123709823778905),(2146,1085495068646301872),(2147,72845455256526777952116878),(2149,8633913992795529773222),(2150,1085497268072161425),(2151,128658296766492),(2159,9297861641219789971484),(2160,9298276025712023183453),(2161,136355147202680),(2163,96768164479022),(2166,128658297274458),(2167,1013428676904624273),(2168,932341341543014539),(2170,9298086840439994327101),(2171,1121528813870096557),(2172,537320986753730234229943689230),(2173,932341341542989959),(2181,136351656190009),(2186,1121502421832769696),(2188,1085463728604979342),(2189,12618469225971206258775),(2190,16107814959),(2192,8265136755452319170704),(2193,15975290212992829071374),(2194,86742825904327641916506138),(2196,1040455771018895529),(2197,131956429406304),(2198,8043744286519219970071),(2199,11843201539279130247199),(2203,1139547610023633080),(2204,995414828620832910),(2205,8634098644228005576842),(2206,113643491624268673533354039),(2209,111829881506892948957519927),(2210,9298244509318241558704),(2211,9298212975316300472413),(2214,131956026753114),(2215,129204093018158),(2216,76473745654669071705972919),(2217,123158188392481),(2222,11807033199941621514272),(2224,131955221282874),(2226,86871888109601),(2229,1966127),(2230,105563720744993),(2231,12987435648586110173216),(2232,1139547609419407541),(2233,1687599),(2234,131957100331066),(2236,1040455773166362759),(2241,16108011567),(2242,37783396492986988307562525),(2243,1966286),(2248,517287686287229437162144277877113368412192),(2250,284753715345052498618726211606),(2251,20771520173717849972199756823442079776),(2254,8523364149783822516363),(2255,9298140900131283918875),(2256,106394770266998495117058080),(2260,75264524637605818181296335),(2261,596757829619378413292138127536),(2264,132504104607790),(2265,708167595791243854139286085654),(2271,136355549888632),(2276,9298244509318174482601),(2277,71637488870292356540752070),(2278,596757829139718026981033951408),(2281,12618554794363857715222),(2286,136355548954671),(2290,309512515282083774287235506190),(2292,936862535235281035),(2293,968375087236817043),(2294,972895731307700371),(2295,9187582042779671691432),(2297,10551803340134145040398),(2299,117658348609675),(2300,1121528813870252205),(2301,9187564045425672847533),(2304,1950076232918024206),(2308,932341341542989970),(2309,9298212941231439978587),(2310,1040455772025577647),(2311,9187564043226247192749),(2313,26297162157915291007500302),(2314,1400667868462891030),(2315,12765664862997775466522),(2316,132503030800430),(2323,96768433111086),(2326,792727003308638254),(2327,93469629595694),(2329,1044962122311065646),(2330,1139534415279677597),(2331,132503232192558),(2332,1121502422705283248),(2334,792349332072929274772731658272),(2336,1040445325121503367),(2342,995409880751382726),(2345,57123921881760154756759566),(2350,8855419042361449373723),(2353,74960522106096258303525032),(2355,1085494515534741673),(2358,309519768837001462063827255318),(2363,29319735037954830299922472),(2364,26297162157928485549760526),(2368,123159127523375),(2374,9187564043225508806832),(2375,571990867514315087996953673862),(2377,932341340871843987),(2378,1035945575932190859),(2379,7637740264971633303691),(2381,127005875298350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481268 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e448d832d192d 0x10f40bc87e90336 0x223429f8a5303ca 0x220444286cb04d6) (w 0x158c223419b887a 0x468446e4a5391b6 0xc5c4714a55887a 0x1c8c3ab81e91d6e)) (q (w 0x2ecc6e248e3920e 0xd1c1af82b90a5e 0xc5c10883970736 0xa8c2fd8ec304e6) (w 0x238c46e8a551726 0x1d5c48687610f22 0x241c39187251206 0x794017863b0b42))) (q (q (w 0x66c09a858514a6 0x14be31786371002 0x7c427680a70521 0x73c0358317065a) (w 0x378c64b835f06ba 0x3e4547860d1236 0x18ec0bc8a130a5e 0x4d40f2802f087a)) (q (w 0x18bc31b88010336 0x28ac8a38446814f 0x4d42c280a703e3 0x2004317843d0336) (w 0x141c07d40a78c6e 0xdac1b681330a12 0x14fc53e84471cb2 0x104c3d6888d0cfa)))) (q (q (q (w 0x220443c888b10c6 0x1cca07dc63b0b42 0x1d441cd8e0103e6 0xd7c1ae80790ece) (w 0xaf418f89350d86 0x18dc223853f10ee 0xd8c49a4079826a 0x1e446e886d0337)) (q (w 0x14fc2234079826a 0x1e444a88a103e7 0x3ec09a858514a6 0x5e480d85a1014e) (w 0x29e2f384e280f3 0x3fbc82390050149 0x1f2c05340a583ca 0x3d4c37c40a78902))) (q (q (w 0x2a3c3068e5d06b6 0xc5c05380f90a2a 0x2b5c2df89a1014a 0x167c774893718e2) (w 0x238a053c1e50d96 0x3ee09a83631482 0x201409a80a71036 0x18dc400843d005e)) (q (w 0x281c43b40a780f2 0x176a223c135063e 0x111c271c803057a 0x16144038819026a) (w 0x29e03c80a7100a 0x1224223c2a32135 0x1e405381911d4a 0x7c203cc6371002))))) (q (q (q (q (w 0x2632053c62f087a 0x1e640680790c5e 0x47a403080ad02c5 0x28cc8d58cf7125e) (w 0x2e02030c47b079a 0x37c41e691ab015a 0x2c20b1c4770952 0x202a0f8c4770962)) (q (w 0x33dc63e439d873a 0x11dc058850b02c6 0x219c24788b28163 0x58e447887b1162) (w 0xe62258c0791011 0x1aca285c7b90ed2 0x31343e080a5062e 0xd4c6a088210ef6))) (q (q (w 0x2b5c2df880b0faa 0x24dc6f88c71077a 0x22044f881e5241a 0xd4e2cf888b110a) (w 0x116c1ad80611449 0x5e44a58b75224a 0xc1c27e83cd026a 0x1a9c08e40619002)) (q (w 0x1841c6451580d6 0x27c444c85151296 0xf34906880110ae 0x18609a8d271722) (w 0x3bd4553864f17fd 0x24a21c6c1e51462 0x484c32a80f90c1a 0x2b5c1c6806b089a)))) (q (q (q (w 0x483449b802f077a 0x11421c6c59f03ca 0xfec22d89b52236 0x252c5e18b750e4a) (w 0x36aa297c499026a 0x1dc28a8b87077a 0x3f4081853d0a5e 0x23b42819195170a)) (q (w 0xe34400885713e2 0x4d4030880b0932 0x1e4365859f06a6 0x304440c40618962) (w 0xbc56b80a5062e 0x13f4600859f03ca 0x1b2c4f98477085e 0x1ca030c4b100c2))) (q (q (w 0x200449d827b0546 0x21ec16186cb0d16 0x1a8a039c07902f2 0x13f4407880714ba) (w 0x116c23b89771032 0x200c8d585cb057a 0x167c183892d19ce 0xaf408285ee80ef)) (q (w 0x227c43a88ed1282 0x29624c813511b6 0x140c15e831f1b45 0x3df422b4353938e) (w 0x26041af81c6871b 0x1da437d87050516 0x1d1c3f3879b00da 0x1ac1c6845b08f6)))))) (q (q (q (q (q (w 0x21b407e81030a5e 0x5e41a98a03232a 0x280a036c499026a 0x219444a81c78a06) (w 0x200a036c0a500da 0x11dc21784fd1406 0x4d403b880b00da 0x18403986cb100a)) (q (w 0x3ec49a886680c3 0x22c4459885306c6 0x5e4447887b0586 0x22043ea919680db) (w 0x3ec40040739016 0x206c052c26100ef 0x294477428b900e 0xa2c402442f9132))) (q (q (w 0x1ac344428b80c2 0x252c483893f0a5f 0x21d4517875b0e1a 0x66c4034585826a) (w 0x4d42c288031036 0x184036828b100a 0x493453b406180f2 0xa2e0308bb680db)) (q (w 0x2404a87411461 0x3c4426545858052 0xe6c07c827b1386 0x132e0f287690902) (w 0x1dbc13d84a3154d 0x19dc5ed44a39f1e 0xed41dc83fb00d6 0xf34519899f08ae)))) (q (q (q (w 0x3e448c8a608bcf 0x116c558849f16fa 0xc1c27e81350bce 0x2c3c20783108bcf) (w 0x2b4159809f1692 0x46ac45a913b040e 0x11dc25480b118fe 0x282c18183cd1e8a)) (q (w 0xc0c2c288010bce 0x12c47a28179079a 0x1712058c80500c2 0x119c33883b3038a) (w 0x15f43a3853b0a7a 0xd9446e86b10d66 0x3e430641c591f6 0x291425181cf040f))) (q (q (w 0x1f2c0e284771dae 0x3ec26587fb0f36 0xb1c01783171da6 0x168444e81e50052) (w 0x10ba07dc80b0c76 0x201405880fb13e2 0x18414584b11e8a 0xc1c6278a328163)) (q (w 0x24640f488dc81f7 0x127c7b08b7d01f2 0x13f407d845b1562 0x71609a83071e8a) (w 0x1ac7b0827b09d9 0x71423b84a92356 0x31e20e2c1351e8a 0x14fc24a845b18da))))) (q (q (q (q (w 0x13f444a868101f6 0x2044508135060e 0x1847a28805038a 0x18605884b10516) (w 0x200c082910b03d1 0x202c14588071036 0x203403088050162 0x32cc48786ac80c3)) (q (w 0x1954328827b0b7e 0x243435640b18cfa 0x1b942da87d70b7e 0x3ee33e86070be6) (w 0x24346598b650d59 0x1b943ed87d70ed2 0x19f41b180b10c0e 0xf3418185848163))) (q (q (w 0x13f40e88920838b 0xa2e1838df119ce 0x20240c8892b07d9 0xc0e030817900f2) (w 0xf1c86680fb1b91 0x2ca47c684fd06c6 0x406c4b888191036 0xac0c88303100a)) (q (w 0x20240bc8ea508f6 0x3ee403806100f2 0x23c15190c70855 0x11ec7a28b288607) (w 0xc0e23d83028623 0x202407d83112035 0x1840c8802b1d4a 0x461c030c17900f2)))) (q (q (q (w 0x3ee030881480f3 0xc4627e83070fa9 0x23c2cf86011461 0x2dd21d9cef313ea) (w 0x2dac48d43ed80d6 0x13b43b0806b1206 0x202a207c1350736 0x12c627e8503060e)) (q (w 0x167a265c1b50a41 0x18ac40089f51cce 0x1844028815014a 0x190c440453b901a) (w 0x14f6188888b0826 0x1ca44a588f9120d 0xaf4380868f0f72 0x1b0c29784ec8b0b))) (q (q (w 0xd742c2831d1716 0x1684147865f06be 0x27da297c2bd026a 0x12645018779216a) (w 0x21d415e88db1016 0xe761ce86428b0b 0x17163f387f107fa 0xd4c082820f10d9)) (q (w 0x241c07c87311016 0x1d9c03589030f2e 0xa3c1cd84ed0ec2 0x4d40bc8bc70b8a) (w 0x3e43c445c58a7a 0x21b22f3c7311006 0x202c1a98a030c86 0x1714047910b0bce))))))) (q (q (q (q (q (q (w 0x200429e81351032 0x1e40bc80fb0c56 0xc7c1ce43538a76 0x232c462886b07fa) (w 0x1e40308353119e 0x3d842ed43538a76 0x222c43a8135057a 0xc1c1e6846a873b)) (q (w 0x542828c3a87fb 0x38dc099812f09d2 0x12645dc8105205e 0x26ac3bd83fd1016) (w 0xe6c8ba87611206 0x4be21e85a1051e 0x351c3df85390995 0x202c24c810510aa))) (q (q (w 0x115c25483fb077a 0x1fa423c808f1de6 0x104c3158801025e 0x3ec1ce806110c6) (w 0x3ee03c853b06a6 0x4d42718bc70739 0x20341a9853b01f6 0x1642097c16501f7)) (q (w 0xe3422b84fd078e 0x20047a18479011e 0x16c40281350c56 0x1840bc8499102a) (w 0xac0ca880b0322 0x2034097807901f6 0x1c8c355877480b7 0x1e6501893f1716)))) (q (q (q (w 0x16c40340fb9016 0x4be363830680b7 0x4ce48d91f7154d 0x3d120cac53d110d) (w 0x271c321405b80b6 0x794099435390da 0x16c78b4133811e 0x152c2bf405b80c2)) (q (w 0x1b5c02d406188ba 0x5fc2598340871b 0xe5c3b089030eaa 0x4042848706873b) (w 0x26bc53e8131025a 0x2002080c19b24da 0x116c1f6445d93ea 0x2374082926c87db))) (q (q (w 0x12ce08284e488d7 0x3a92265d26d1035 0x25fa271c1912176 0x14c55344e589e2) (w 0x3e45bb44f19462 0x49c2a68a8f01da 0xe3481240ed86c6 0x1dcc283845e8a77)) (q (w 0x22030c0611726 0x44669380690222 0x117e401831f0515 0x119c3b489811749) (w 0x1cec4d78cdd0f96 0x1af433e83170d5a 0x1b343f485bf111a 0x27c444e893703ca))))) (q (q (q (q (w 0x220444283110012 0x167c69380691116 0x14dc026868c8a7b 0x3b441a81450ab2) (w 0x1b3412083c711f6 0x244f8920d03ca 0x349c03488db11da 0x167c088880b0a7a)) (q (w 0x164635e800881db 0xc5c4f985c583ca 0x176e2cf8d2700d2 0x3e40a285590d19) (w 0x1ac394848108c2 0x240708aa70f96 0x1b3412083c70b7e 0x1a4906893703ca))) (q (q (w 0x167c0bc81111a4e 0x27c436688ee8483 0x14f42ed89c10482 0x167c088880b0a06) (w 0x17941ce424181da 0xd8c33e806b1512 0x16fc46e8aa7062e 0x24dc0f286cd0b8a)) (q (w 0x3b412088d510ae 0x1a4088880b0a7a 0x297a076c59f1a4e 0x167c076824193ea) (w 0x3d8493688fa81db 0x2425d80f90d9a 0xe7643a806922f2 0x269c3828c6f079d)))) (q (q (q (w 0x197c3b081311356 0x49da230c2bd0732 0x15fc37484210c12 0x1fe2240c7db0f36) (w 0x9ec11882870856 0x1524240857c8463 0x240c39489b50f22 0x1c04148806f0e4a)) (q (w 0x23b431d82310e12 0xc7447d8363020a 0x1182037c8750632 0xc74037865f025a) (w 0x49b447d836310ea 0x202c08286cd11f6 0x21d431889f1073a 0x168444588db11da))) (q (q (w 0xe3429d80ed0b3e 0x15e43a3406f80b6 0x39143ca806b03be 0x8c615e81050966) (w 0x442a143c6cd00b5 0xe3429d805b01da 0x27041188876873b 0x11ac43642318a06)) (q (w 0x202c143839d0462 0x167c037880508be 0x16c1c6853b01da 0x5e480d838d1e2e) (w 0x227c7b0828a80df 0x1ac20540ed90ca 0x22ac22a8537077a 0xee4202846d0aba)))))) (q (q (q (q (q (w 0x19f47b081668463 0x202c28186cd1142 0xbc43282bd01da 0x21e402d853b0b3e) (w 0x1bc44a838d113e 0x1bc4f7805a80df 0x22ec0408e5c80df 0x16c345880103ca)) (q (w 0x27bc1c6859f00de 0x1c84271408180b6 0x59e605882e81db 0xc5c19e82070945) (w 0x349c03481e50b8a 0x3b5c2cf81111722 0x11dc02d8287071a 0x2002040c08100de))) (q (q (w 0x16c040811190d2 0x167c1204081805e 0x902040c081071a 0x167c04086cd01da) (w 0x27bc02d806f071a 0x3294265408180b6 0x1bc40188051ec2 0x16c4f78081050e)) (q (w 0x14847a14081900e 0x45b42aa853b0322 0x16c037808102f2 0x1be365837300b7) (w 0x2472040c4850025 0x9e2076c9ab0eaa 0x58a103c8010e82 0x1da4405808117aa)))) (q (q (q (w 0x85c3ed831f0a06 0x11a44008ab514fa 0x21841b1859d0cfa 0x16c7d042178f9e) (w 0x9ec82b87168483 0x25ec75b42879966 0x1d8c3aa898b0fa6 0x12f2145c3630ec2)) (q (w 0x42a401c83df0832 0x1f445ec8dd30afe 0x1d6c3aa878b0f2e 0x26741458287145e) (w 0x16c46790e1026a 0x222c47d8363087a 0x239431a88010dae 0x2762143c5df00b6))) (q (q (w 0x1aba1cec80b0faa 0x15fc3ca890d17d6 0x18ec3718c310c0e 0x14fc72c85090a0e) (w 0x170423282908817 0x24342bf86af0b86 0x102c3ec87d70f2e 0x141c31a863b04f6)) (q (w 0x4642148c53f1cb2 0x1d8c3b387d30f2e 0x141c28482910736 0x29f472c836b06da) (w 0x14fc1ce80810826 0x18d4400867d0c76 0x1b5c43f40819106 0x16c44680810523))))) (q (q (q (q (w 0x904143843d0bbe 0x1bc40d408180de 0xdb64ff880c86d7 0x177c00981191016) (w 0xc9439e440b887a 0x29f401b82331aee 0x26744c18bf30516 0xd8c33e81350a7e)) (q (w 0x1d842d483d0806f 0x21ac18f848f049e 0x8ce1b1867d118e 0x8cc01bc261006d) (w 0x177c02d836b0816 0x2040378241050e 0x9ec84440818dae 0x1f6c108803f0e52))) (q (q (w 0xd8c33e8ab517e6 0x204407403f9002 0x2d5c01b84748103 0xc2c7b886d700b6) (w 0x2042ef806f00b6 0x16c8718037901e 0x2061f1880080df 0x402119c85f200e)) (q (w 0x19f41198c45063e 0x403c1b5836300de 0xdc82e805b006e 0x3294800403780b6) (w 0x4062dd839680df 0x2b8c09a8539007d 0x2c436b84fd101a 0x18cc31a880908ee)))) (q (q (q (w 0xfe2ef863b1022 0x2012058d0c30161 0xdc02d8819007e 0x47cc867403f86d6) (w 0xfa422b855500d6 0x9ec7c7823712b2 0x1f6c3b487291966 0x2c429c8b69156a)) (q (w 0x217c80384771002 0xfc40c880506c6 0xdac36f803700b6 0xde403805b1676) (w 0x15fc2be83df1861 0x8de18b8396807f 0x2002120cb990c31 0x1e6465640298052))) (q (q (w 0xa1e1fd8ef2849f 0x93e23b8e1b049d 0xe5c3b0800b0f61 0x2e44681551042) (w 0x2eda151c2a31cfd 0x20921b5c81b006e 0x3d1442f43d18c66 0x19a21efc03700b6)) (q (w 0xdc7a243e38c6a 0x3e427e802c8817 0x1d840f488cd1316 0x8cc622848f063e) (w 0x43b482e81350a7e 0xdac02d840b21c6 0xd34622402d900a 0x43b482e853f0466)))))))) (q (q (q (q (q (q (q (w 0xb4405840b21c6 0x20141b5836300b6 0xd141658cb2805b 0x3143ab87611d6e) (w 0x240c192831f0646 0x252c8f280090e46 0x4d403580950136 0x102c87190ed049e)) (q (w 0x1b7c01b83df005a 0xdac1f1880106c6 0xb60bc805b100a 0x16c0168f451291) (w 0x201c01b89ef006e 0x31c67e8b52805b 0x59401640378a7e 0x205423c84468137))) (q (q (w 0x18d440081911e86 0x26c7d088110c4e 0xb6016805b02f2 0x824555855714f5) (w 0x171c47b8403194e 0x26e2e9881680b7 0x3168b881e50555 0x3be20b2c59f126d)) (q (w 0x24a48238f4d0d6e 0x173436581e50506 0x7962e781cf1102 0x1dca0b2c6cb02c9) (w 0xca48f541e99aea 0x248c34f81ce8467 0x3e43cb88ae8507 0x3e0427a42cb8afe)))) (q (q (q (w 0x68e68f81a3193e 0x3d92191c51319d9 0xb041d74325865e 0xb066529023036e) (w 0x2bd21a6c1f518e5 0xdae0dc858b21de 0x427a160c5110581 0x12746fa43af86ce)) (q (w 0xc021efc4f509f2 0xaf4800812d069a 0x49c2a68c78869b 0x102e21681748807) (w 0xdae27e836b1aa9 0x1066183850d1325 0x10ae3cd806b2401 0x5e400d86f502fd))) (q (q (w 0x1b347e98876888f 0x116c32b85bf0d5a 0x240c48687910b02 0x27c415084470e4a) (w 0x271c43a887119f2 0x111e36b85770036 0x16fc18b89d50f29 0x116c32989ed0e8e)) (q (w 0x29941178249048a 0x33e44f882a104ea 0x1ac36b801b10e2 0x6c43a89c7088e) (w 0x9162bb880b00d2 0x125c1ed801503ad 0x28c27385810afa 0xa8472389ec802b))))) (q (q (q (q (w 0x18c44f880151376 0x7442bb880b1026 0x1e441e781f50dae 0x240c18b870b136a) (w 0x168431e8e450e4a 0x91415e880b020a 0x1e5c780858083af 0xa84532875108b6)) (q (w 0x2a9c0e88815079e 0x6c40989f10c4a 0x1ac36b857700d2 0x75e405824503ae) (w 0x189440a84770c8d 0xf3c0e8881313e2 0x18f4122c7250e16 0x75c407880b155e))) (q (q (w 0x47423b81668493 0x24c208eca5f13e2 0xef422b847108ee 0xf3c3a8878109ce) (w 0x2ddc08e8aa703a2 0x167c557810500d2 0x2abc122806b101e 0x9240eb880f1016)) (q (w 0x1c345bb87fc823b 0x2a9c0e883cf0ea2 0xdac4cd8801036e 0x924035811d09fa) (w 0x2abc0828069101e 0x27bc36b880b03ae 0x1a46ea411d900a 0x10545f7880e82cf)))) (q (q (q (w 0x1e5c0bf806b0952 0x75e18384fd0e1a 0xaf444586a11119 0x75c3e487510602) (w 0x45e4366816701f2 0x7442df820312ee 0x1ea46f88ce7125a 0xc1c40184fd0b3e)) (q (w 0x27bc36b801b023a 0x7a41a3411da04a 0x98c0ea83db083e 0xf3c273858103be) (w 0x1d5c38589b50f22 0x1c8c3928903092e 0xaf4082863d0146 0x7d400a41678a06))) (q (q (w 0x1c2c4da8791079e 0x18f45ae87251206 0x83a00ac2bd020a 0x1f43a881d78f2e) (w 0x1f60968131069a 0x3400792150601 0x3e36b811c801b 0x1e8c03085971c95)) (q (w 0xd9c25f86e480c3 0x1c8c18d87570fa6 0x316208ec17f16ba 0x47439187a30f66) (w 0x258a08ec2bd02fe 0x1bd48ca412d9906 0x5e400d89c710d6 0x71c47941318aee)))))) (q (q (q (q (q (w 0x1f45dc41c79196 0x54035800d150e 0x3615e8105087a 0x3427785030b09) (w 0x4c40e386250c56 0x10f42bb801b1016 0x1fbc0eb87b6801b 0x23c24a87790cca)) (q (w 0x13f421e873116fa 0x563158801060e 0x2bcc4cf808f1c5d 0x19f4467407d860e) (w 0x241c098c66111a2 0x1d443a6870d0f66 0x3bac70281d10602 0x313c03e86011fea))) (q (q (w 0x2004365801501f2 0xaf42ef88150c56 0x3a1c40185930b3e 0x168400d800d060e) (w 0x2232006c577001e 0xc4444386cb051a 0x34445887f22ea 0x33e2006c577001e)) (q (w 0x1f600d80159e8a 0x28244dd891f127d 0x2d2a0e3c5771d7a 0x75e2bb902314c6) (w 0x1f45db8f45038d 0x1f6006800f1016 0x1f409785991e2d 0x2792006c805001a)))) (q (q (q (w 0x6c4e3886b0dea 0x1f6405857702f2 0x71e08282a10c35 0x1e0422b83bd1855) (w 0xc043f7875108f6 0x59c035826700e2 0x4140bc8a03119e 0x30e47eb4167857a)) (q (w 0x59c27785030932 0x71c40089f11026 0x1f408285770036 0x59e405800f001a) (w 0x22144f882a114c9 0x1e442c0845b0d96 0x34fc051877b00d6 0x21fc188865d0932))) (q (q (w 0x202c03e810502ce 0x342bb800f0036 0x1d4c17d83a680fb 0x16040e7879b06fe) (w 0x74422d86dd00b2 0x24b46f882032356 0x200c27e859f19ce 0x33d2051c01b060e)) (q (w 0x37dc04f88ab0be6 0x211c4b084c7000e 0xc1c00d873116fa 0x38ec5a9409f879a) (w 0x2d42b583fb101a 0x1b2c0bc809f01f2 0x6c40182bd0146 0x27e03e800d001e))))) (q (q (q (q (w 0xc1c52d8e7516f9 0x28c07c861a8147 0x15dc007809f0542 0x6c03e8803001a) (w 0x382c6f4407d900a 0x2ee45b98a87077a 0x1664082800f0bba 0x6c03e89f11026)) (q (w 0x114204fc5771e02 0x24641de845b239a 0x3c2ee810516e6 0x1f404f8f450542) (w 0x15dc5578f01001a 0x5c204fc8051016 0x75c22d85810856 0x3d1405180f92356))) (q (q (w 0x13f44c782a1176e 0x3403e809f060e 0xc02006c577001e 0x1c2c03ec34704c6) (w 0x1ec39187250eae 0x5e431b82c310f6 0x27e132834680f7 0x7ca05ac86f0599)) (q (w 0x2024406881b026a 0x3c00690250d96 0x15c290400d900a 0x1ac03881b70fde) (w 0x274423b811d1052 0x233c46888c50cfa 0x1b8446e4071857a 0x1ecc5718ad51bfa)))) (q (q (q (w 0x13f439185390eae 0x1264501893f1fae 0x1b2c0828071026a 0x27cc4f888010b42) (w 0x3c00688d9155e 0x202c1fe880e80e3 0x344f9807102cf 0x3d144384071900a)) (q (w 0x11dc0db8b2882e3 0x1074190872a838f 0x2d4c11f82bb207a 0x482c4e883690e6a) (w 0x1f4c3ab813511de 0x41449f882f0e46 0x23b4442880b038e 0xfec69041d79192))) (q (q (w 0x267c28a920b194a 0x2edc0eb83cd0a52 0x215c44288c908ee 0x5c41e188010c56) (w 0x3c00689f100e2 0x1c60388f450036 0x4d474382bd01f5 0x3af42cf9175237e)) (q (w 0x106c260876c81f7 0x3f5c0b8c3dd0b2e 0x280c42a8779050a 0x20340ebc1350932) (w 0x59c15e843d020a 0x177c03882590b42 0x3c0068aaf01f6 0x41430d40fb900a))))))) (q (q (q (q (q (q (w 0x59c03f880a82cf 0xa84007800d155e 0x3ee402807101f6 0x405a0b3c00d101d) (w 0x57c2c184d3186a 0x26fc3c38b290532 0x6dc2b78b310452 0x1c40078f45176e)) (q (w 0xa1c3fa41df81f6 0x72c2a380e716a6 0x96421e817910fa 0x1f4c50287571d7a) (w 0x282449f81df0e46 0x59c0828f451d7a 0x540388bb71016 0x5607d801b001e))) (q (q (w 0x541838c21101d 0x45d200ac00d087a 0x5607d80151e8a 0x19542d891cb1641) (w 0x203c23b90c51f1e 0x3ec00a82a11e8a 0x56006800f00e2 0x4d415e8079136d)) (q (w 0x320c15f8de080e3 0x32944e88b1080f3 0x202c36580790ffa 0x453447482bd00e2) (w 0x44ac00d8431001e 0x548b08015001a 0x2c9c14e8e3880f3 0x1efc08e81b700d6)))) (q (q (q (w 0xa844688cf30cfa 0x421c400862f0d96 0x26dc038807b114a 0x5400785a1020a) (w 0x2abc15e816700f2 0x202c006807e801f 0x547b38805001e 0x3e36588f4801b)) (q (w 0x343a00ac1050baa 0x48c20c84fd07da 0x202c18383cd0716 0x49744658887002a) (w 0x297c31588d710e6 0x175440d40159002 0x165a038c105101a 0x1de203cc3dd0eda))) (q (q (w 0x5bc7eb885502e2 0x231448984991406 0x964405810500e2 0x2dd2038c2bd0bbe) (w 0x116c407807b8bba 0x106427e8d0f00d6 0xc1c1e6838b0246 0x10f42d08aaf00e2)) (q (w 0x213400a8f170d96 0x56402800d0036 0x23d429c91372109 0x27447eb84fd062e) (w 0x41424c8a031716 0xff42fc880b1062 0x497446588871212 0x200452f862b10e6))))) (q (q (q (q (w 0x54426800d0036 0xc5c1498ac680e3 0x280c5c58cf309fa 0xaf47788135020a) (w 0x3af42cf8cf90dba 0x202c038884d0036 0x1fe0068015084e 0x23442fc89d11051)) (q (w 0x2abc15e810503ae 0x168403f85df0d96 0x1c412c843d109a 0x3400a84271016) (w 0x208473880c080e3 0x126408286cb0f7e 0x21fc43191750bf2 0x54213880b00e2))) (q (q (w 0x56426800d0036 0x23a436580b52255 0x2cb2038d14d026a 0x14e43ab88b31bc2) (w 0x3f5c27e8723088a 0x280c49f8855050a 0x4d40bc8499020a 0xcb450c407f857a)) (q (w 0x8440e883b104f2 0xa4c1a38301039e 0x2f9c3ab870b053e 0xb0465287230e4a) (w 0x1c403f880b0a22 0x45340bc8135057a 0x2dc400d8431109a 0x23a488e88010d96)))) (q (q (q (w 0x548b0800d002a 0x167c4d68dc2802b 0x21da038c5950036 0x1fe436886b0baa) (w 0x1a141a383af0681 0x98c0ea81d311a2 0xaf41e791430cc2 0x1d5c3d9870b00fe)) (q (w 0x1bd48d987230e4a 0x16540bc801b1016 0x164c1f58805213a 0x1eec36b8801192a) (w 0x171c00d807107de 0x1fe00680151ac6 0x2bc2b240b59776 0x6148bc8c9f07be))) (q (q (w 0x347c3d386751b1a 0xa8419b8b8f0b3e 0x6c05a82a50dae 0x542e3859502f2) (w 0x1b7205ac07f001a 0x2d48b9880107de 0x3400a859500fe 0x1fe7a28f16802b)) (q (w 0x74450f40b5802a 0x36347a6880300d6 0xc5c5c78ed90f4e 0x263c15282a107de) (w 0x5400d83eb1016 0x39e00680b50b2a 0x200407dcf450d15 0x3074063880e823b)))))) (q (q (q (q (q (w 0x3d447d990870dea 0x27bc5c783e508b6 0xa94150833707de 0x2d42ca80e7023a) (w 0x5e400d800d002a 0x235c29f800e801b 0x266c57a8e2a801f 0x2d62a380ea802b)) (q (w 0x20c447a80e78932 0xa7c7ed411d9196 0xb520b3c191075a 0x26cc69f416f9bce) (w 0x59c18b8f0717c6 0x202c0828179101a 0x6c40182bd0056 0x213446c800d100a))) (q (q (w 0xcc46f381ce82e3 0x5bc0b841cb8666 0x236400681790722 0x5c604789f882df) (w 0xb7411a85ed0e79 0xd1c296803903ea 0x28140c0900115aa 0x1df439487530e1e)) (q (w 0x13cc69f8d350f06 0xac405810509fa 0xe609a8803057a 0x20620e9c1910add) (w 0xe42c585390f6a 0x200c015880b0322 0x213440682590036 0x340b788d9100a)))) (q (q (q (w 0x1fbc2fc8ece83ab 0xe40e98b7883af 0x5c440281d503ae 0x236412c884d02de) (w 0x3400d819102f2 0x27c0c0416fa30e 0x1d443a6870d0eae 0x99c92983a4813f)) (q (w 0x40041e7831704c6 0x202c0828191013e 0x6c40182bd0056 0x5bc40082b10bba) (w 0x3f6a088c111001a 0x446088800d02f2 0xe042df80e11069 0x73c02c867521ee))) (q (q (w 0xd0409382111fea 0x1d343e5875715aa 0xc5c1ad9001122e 0xa840b383ab164e) (w 0x6440bc82bd0222 0x202c00d8803020a 0x20140b7800d0056 0x321457a858c8223)) (q (w 0x64436686d708ee 0x94c23e882e8303 0x9cc13a81cf0702 0xd0409382111fea) (w 0x40043a6875715aa 0x2c9c1d6835b062e 0x18dc40082a10756 0x20220e9c2bd0c5e))))) (q (q (q (q (w 0x4d404241818302 0x163427e8539101a 0x4140c8847712e2 0x6c401802b1016) (w 0x98c13384c483ab 0xaf4082809f079e 0x35ec3c588a2813f 0x25f42c5900b127a)) (q (w 0x27c40080390542 0x6040ea88a50586 0x4140c8817903a6 0xac405801b1006) (w 0x2014088816f001a 0x263a03fc07f0073 0x1ae4567409f8072 0x25d445681970c5e))) (q (q (w 0xeac114880f1026 0xa840b38bb71e8a 0x6440bc807f013e 0x1fda04fc039001a) (w 0x27c45fb41118c4a 0x163464282b11af6 0x64423b892b20fe 0x1fc00688010d16)) (q (w 0x171c5d7409f813e 0xa8411483ab228a 0x340c8809f176e 0xe47a2807f0072) (w 0x11646ce8946801b 0x59c1c881ca8073 0x3459d407f82f2 0x59e0068372813f)))) (q (q (q (w 0x5be23d808f14c9 0x6060b386d70bb9 0x20320e5c9331011 0x74e53190e106ea) (w 0x7bc0e9860f0a65 0x116c2c0857f09fa 0x27b436b81cb14ca 0x1d643858e01062e)) (q (w 0x9dc10881d1068e 0x202c0be806b04ea 0x24f4082870d0f2e 0x59c00d82bd19e6) (w 0x604006809f0542 0x1ddc55781671e8a 0x278a0c0c80f001a 0xa844088fdb02de))) (q (q (w 0x343bb801b02f2 0x6064028181013e 0x72e00d8803194a 0xd6c18b82632155) (w 0x2b5403783470602 0x1d5c3858803057a 0x72c0bd87230e4a 0x20142ee801b0302)) (q (w 0x1be7a2809f0dae 0x20320bdc4890569 0x14e402b83fb0da2 0x25c4402858d19d6) (w 0x3436b809f08ee 0x202c08281910302 0x6c03788030056 0x60600687e5013f))))))))) (q (q (q (q (q (q (q (q (w 0x84409a806b20f5 0x7fc731880d04ee 0x2c9c1d581cf06b6 0xa841728805075a) (w 0xac4058105001a 0x60436b801b1006 0x27c5b3806f0322 0xfcc5b4400d801a)) (q (w 0x1544366858d1f1a 0x1be23b81a11336 0x71a04fc2a11081 0x6060db85610a52) (w 0x1b402b844f19d5 0x11dc0d089710b1a 0x36006816680db 0x59e0838c092285))) (q (q (w 0x2d020dbc00d0ffd 0x9dc5cc8965164e 0x23e12c808f053e 0x27494989051bb5) (w 0x216402781c792e6 0xa040e7404f92e6 0x4a4c16c80088397 0x7560e389f283a7)) (q (w 0x75e03481b70dae 0x6320efc5030079 0x244028804f251e 0x27c4001800713b6) (w 0x6c365881303aa 0x3e4a048c1b703ae 0x17644e7856d0f9a 0x3e6c0128ec114ce)))) (q (q (q (w 0xb640e9818d02c2 0x25cc04e9293011e 0x2bca0f4c01b1202 0x2f32097c12f0bfa) (w 0x4bc09085531d8e 0x2740c692930036 0x1044113864c8243 0x2c9c82181610402)) (q (w 0x3a340908b71039e 0x4864b9809d2526 0x3d140f4812f91b2 0xa84760818c83d3) (w 0x7be00d809d03a6 0x2d120f9c1e90eee 0x2741508e8d053a 0x43c698818883eb))) (q (q (w 0x80e1e68d170012 0x10c6dd855f1019 0x147478380f901aa 0x2409d8ce90312) (w 0x20a2021c80b139a 0x21fc46784ef077e 0x3ac4ff883481ab 0x35424c8073057a)) (q (w 0x177c21e804314c6 0x1ef48f740439016 0x7ac33a8e950be2 0x2dc42e390151a9a) (w 0x206a039cf450036 0x80c2d081d70086 0x80c039880f036e 0x7a40f981f51e8a))))) (q (q (q (q (w 0x10e0db81d70122 0x1ce3a9870f00f9 0x1e343cd92170e85 0xfec40282bd00e6) (w 0x62c22c845b024a 0x942a7880b01f2 0x10c6958ab90132 0x7cc7a281f51002)) (q (w 0x2440db81d703d2 0x1e4c1b485e28087 0x15fc75e917510fa 0x298c09282a108b6) (w 0x276c40d8f7f1706 0x204c0ea89f100ea 0x75c0488043101e 0x1f94021caaf036e))) (q (q (w 0xb941508e7680e7 0x1f6045871e80eb 0xeb41d58cdb12e9 0xb6417282a1004e) (w 0x6c0db84691002 0xd6c1fa40278d96 0xa8403a83ab0b3a 0x218484b890b1002)) (q (w 0x202c36587cf08d2 0x1b5c0398215004e 0x1bfc5e240278086 0x246021918680e7) (w 0x35615e91430261 0x298c4148369156d 0x240c48bd3024a 0x3ae46788d1150a)))) (q (q (q (w 0x20dc1d5835b087d 0x6245e98a0f024a 0x22cc54280090c6e 0x18431b90768263) (w 0x20d486f882507fe 0x1e7c1a3852b047e 0x1e4c387898b0fa6 0x4c42be879b0f22)) (q (w 0x13d427e8a63057a 0x43c0c4812501ca 0x18ec075800917a6 0x3e6404f4061857a) (w 0x18440486371002 0x16842ef8073100a 0x24401386cb036e 0x3ae2030c0430dae))) (q (q (w 0x13dc0ef40eb8542 0xce2098c8a51162 0x1ee406a85930f4a 0xeac18b835b122e) (w 0x200415083ad164e 0x202c13581310c6e 0x177c021801b00c2 0x24436586d70b42)) (q (w 0x3e5c1d44061804e 0x171c33a81cf0662 0x1844074131a106 0x9e01380910262) (w 0x186013804311d1 0x6c1508e830759 0x2c9c3c783aa8123 0x29aa0eac2a10122)))))) (q (q (q (q (q (w 0x16404f41d78542 0x27c415081d700c6 0x10c42f8131036e 0x3d1403080271026) (w 0x6c4018043204a 0x13f41838810804f 0x11d461388e68087 0x1e444c5879b0e1e)) (q (w 0xc1a030c7930fa6 0x10c2b980611bbe 0x3b320efc6270ffa 0x15cc3c8880d1316) (w 0x2740ef880b1e0e 0x2014736862b1002 0x19e446541df8ffa 0x20140ef88f311ea))) (q (q (w 0x48c20c41df8ffa 0x20b4030857e83d3 0x2032030ce6d124e 0x39b43fe881b0de6) (w 0x80e01e882883e7 0x1840f481f31015 0x200404e8805057a 0x77c40a862b0c4e)) (q (w 0x6a40d686d70d96 0x1864078027036e 0x3c5a0efcafd1001 0x3c5c7a2918700c2) (w 0xd0422d879c80c3 0x274c04e821114ca 0x15341b488010542 0x206c3fe82bd0c6a)))) (q (q (q (w 0x18400d88051022 0x6dc36580270352 0x83e1e8882c83e7 0x7ce7a281f31f41) (w 0x8563fe8c271019 0x361a113c239185d 0xa841bb4229813a 0x2bcc24a81bc846b)) (q (w 0x37dc2c985fd0cca 0x15f43c887dd046a 0x10c36b80731cda 0x16840d4801b079a) (w 0x393440640739e8a 0x1cc4058f070406 0x16842ef8805057a 0x1b5c736843d1e8a))) (q (q (w 0x9c0d481f30d96 0x73a039c061036e 0x3b641d182a713c2 0x32542fe85f11972) (w 0x171c1f78b7107d6 0x9c00d86cb00e6 0x1ce03081f31e8a 0xa8449e82151f11)) (q (w 0x1c3c4c587d31002 0x1e443c987970c6e 0x1b5c8d088090f36 0x9c0d481ad100a) (w 0x1847a286cb00e6 0xa844e94073836e 0xa8404e8a64835b 0x1cc1b941bd8036))))) (q (q (q (q (w 0x10e0218f0683e7 0xdfc4f6816d1011 0xa8486581dd039e 0x6c0db862f13e2) (w 0x1640f980731026 0xaf42b3416d80c2 0x14d44f7880513d6 0x1e6c58f87410ea6)) (q (w 0x3c1c79085810b62 0xddc3d3845b03a2 0x2740d681bd0452 0xa8401381a902da) (w 0x1cc40989f101d6 0x20240f98061036e 0x9e03988130c5e 0x19f470085a50d5d))) (q (q (w 0x9c4074061857a 0x74c6098972804f 0xeec1be8ff080e7 0x2ae476089cf00ca) (w 0xb6450d80731d3e 0x6c04781d305ca 0xa7c400408f8362 0x28442468e3e813b)) (q (w 0x520b6c1b10a22 0x3d5200ac99b0a2e 0x2cca0d4d1152086 0x20020d6d0451826) (w 0x2640e541a98352 0x2f4489c82ad0aea 0x3a6c5918be90b1a 0x11dc0d0897120fe)))) (q (q (q (w 0x2660d8817b0dae 0xeb4105804b0f09 0x6c4150809103aa 0x1b6037806c8123) (w 0x5ee23b8d4d215d 0x20047588a5708d2 0x2442b0908f0aa2 0x6f62ca81b70362)) (q (w 0x28dc2c485d116d1 0x217a0e5c4772352 0x6dc0d8806d80da 0x1b2c09741bd837a) (w 0x4be7a281b10dae 0x9640f541f3a30e 0x80e10f880083d7 0x20020f1c1e31001))) (q (q (w 0x25c40041e783ce 0x82e12c82b2812f 0x200210ac2231001 0x9bc400408b8116) (w 0x25604a8800843f 0x20020eec1dd1001 0x874400422384d2 0x8a65268800843b)) (q (w 0x20020f6c25903d9 0x96453d42358ede 0x8fe58f88008473 0x2002122cacf1001) (w 0x9fc40042018402 0x99612c8af08493 0x2002133cddd1001 0x39a440042699bae))))))) (q (q (q (q (q (q (w 0x9be729880084d7 0x2002139ced31001 0x3c4440042759de6 0x9e66c8880084ef) (w 0x200213fc9eb1001 0x3efc400428198f6 0xa1e4a98800850b 0x2002146cf1f1001)) (q (w 0x3ffc40042939da2 0xa7e3f088008533 0x2002150c2592029 0x43c440042a58846) (w 0xab687d8800854f 0x2c92159cf2b1001 0x364c40042b584b2 0x34606888008577))) (q (q (w 0x200215fc95f1001 0x3d6440042c193b6 0x88611088008587 0x2b22085c10b1001) (w 0x22e440042cd84b2 0xb763a4880085ab 0x200217dcef11001 0x121c400431ba2f2)) (q (w 0xcce12c8cc48643 0x200219bcbb31001 0x1c7440043479c72 0xd9e8268800869b) (w 0x20021b4c9731001 0x499c40040ab8156 0xdd6920880086d7 0x20021becda11001)))) (q (q (q (w 0x4144400437fa52e 0xe461cf88008703 0x20021cfce8d1001 0x3b1440043a39fde) (w 0xea659b8800874b 0x20021d7ca4b1001 0xfe440043b1a412 0x5760ae8800877f)) (q (w 0x20021e8c2591c85 0x3aec40043dd9b12 0xfb663b880087bf 0x2002193c3271001) (w 0x446440040218042 0xfd66ac880087e7 0x20021fccba71001 0x1eac40043ff8b5e))) (q (q (w 0x106e12c8472882b 0x200220ec64d1001 0x293c40042c7858e 0x10ae53288008847) (w 0x2002218ca131001 0x2854400443f92d6 0x111e3e18800888b 0x2002227ca991001)) (q (w 0x155c40044518bd2 0x8b6116880088d7 0x2002238cb9f1001 0xc44004473979a) (w 0x5060a088008063 0x200223cc5691001 0x2b5c40040d781ae 0x1206759880088fb))))) (q (q (q (q (w 0x2002242cab31001 0x154c40042d985b2 0x12362508800890f 0x2002031c0631001) (w 0x5cc40044979bb6 0xdde1bb880082e7 0x20021f7c3ef1001 0x96433d429d853a)) (q (w 0x128638d8800893b 0x200212cc2590785 0x230c40043c389ba 0x12ce44e88008947) (w 0x200225dc74f1001 0xc4c40044bd93fa 0xaae15588008627 0x200225fc9291001))) (q (q (w 0x183440044c19c92 0x132e50d8800898b 0x200200ec01d1001 0x268c40042e585ca) (w 0x27e04f880089bb 0x20020b2c1651001 0x7d440041d783ae 0x5be0b7880083eb)) (q (w 0x2002120c2411001 0x3144004325864a 0x138e2788800818b 0x200203ec07d1001) (w 0x171440044f19236 0x71e0e3880089e7 0x20020e9c1d31001 0xe440044f79a4a)))) (q (q (q (w 0x1fe03f88008073 0x200203ac0751001 0xecc400404f809e 0x7160e288008767) (w 0x20020b8c1711001 0x48440041ef83de 0xc0e18188008243 0x2002075c0eb1001)) (q (w 0xa8c40041d583aa 0x4ce09988008547 0x2002141c2831001 0x79440040ed81da) (w 0x103e207880083cb 0x2002039c0731001 0x4454400408f811e 0x246048880089f3))) (q (q (w 0x48ba289c02b1015 0x8e01180251516 0x6c54b81d3031a 0x460c0db80270322) (w 0x5840ff8c348a2b 0xfb403e82dd12ca 0x6c16c82e506ce 0xb7628a87e480fb)) (q (w 0x1954129816b071d 0xac462b8b27017e 0x2fe0468ce908f6 0x64416e863503dd) (w 0x5ae4088027036e 0x9c0c8846900f9 0x1f636b816b036e 0x12444cb905f180d)))))) (q (q (q (q (q (w 0x23f403280970916 0x25d40ff81a50556 0x7541d683ab164e 0x6c8d8810b05b2) (w 0x64436b807d08d2 0x1b2c16e81b7004e 0x25e4039407d82d6 0x1b5c00d82e509f2)) (q (w 0x9c0c880750fca 0x11a203ac07d036e 0x71a03ac07502d6 0x6c42f804f00d2) (w 0x9c0c881b700ea 0x73a027c0752026 0x2740458b27073e 0x45440740758282))) (q (q (w 0x6dc0c8804f00ea 0x3c042407d804e 0x33a45eb812501f2 0x232c46b8687022a) (w 0x144c0158191223a 0x6dc7a286d7004e 0x2022007c07d0c56 0x203c0c88115017e)) (q (w 0x18dc00780270d96 0x45aa007c1b700fa 0x9c0c8800f0262 0x1f4809807d009e) (w 0x164c8a18598801f 0x6c0078802804f 0x13e7c581ac801f 0x1f60eb8a1d013d)))) (q (q (q (w 0x171c60e8f83039d 0x45d40979160810b 0x25e00781b70616 0x2a5c0e38e5b009d) (w 0x3da447486cd0996 0x3c0db81b10d96 0x460c36b808e809f 0x23e00787e51292)) (q (w 0x6dc04781f3001d 0xef424c87ae817f 0x202c07c81d11d7a 0x259c24b81531a2e) (w 0x2a5c1b481c71d0e 0x2fc7b488e90b3e 0x25c00781b1057a 0x3ea205fc1b7011e))) (q (q (w 0x73c2d9815f0d2e 0xb4468b8b8303ba 0x13740e38497073e 0x1d7c54b8369132a) (w 0x3c0d88f4504b2 0x2d448a410b811e 0x5b440581a90932 0x48403a8b11229a)) (q (w 0x1d600786d70362 0x17e440580e71061 0x447447a88cb084e 0x42c36b80750c56) (w 0x1b7203ac00f011e 0x2fc03a88e9002a 0x25c027810b057a 0x5600781b70362))))) (q (q (q (q (w 0x1b2c048809908d1 0x13e0db8015001e 0x32e456e83c70b71 0x31ac0f58f8d0b92) (w 0xff423b81f51c4a 0x1d600781b10036 0xce409683d5142d 0x2c9c84d8483013e)) (q (w 0x6c8d880eb075a 0x45cc03a800f0362 0x5402786cb00ea 0x19e4417404f836e) (w 0x232444288ed11de 0x24ac03786310302 0x6c4027806d03ea 0x1b60078015036e))) (q (q (w 0x75c03182af013d 0x13c036868b2362 0x3c0db81b1002a 0x2ca2031cf45009f) (w 0x1b60d884770342 0x27bc036868b00f9 0x6c40278063176e 0x13e00a800f036e)) (q (w 0x3ec6558e3f107d 0xfbc3dd8d9f0c6e 0x423a031c5c70b2a 0x1c42568a390362) (w 0x18c76b91c9010a 0x5402781bd0b2a 0x36557800f001a 0x3e006802d0ffd)))) (q (q (q (w 0x9fa00ac00d100d 0x400407680f9024a 0x18e0068dea809f 0x1b628189bd0e8d) (w 0x9fc11d813b0ff9 0x24689810f09fa 0x42a4463406f84ce 0x1c633e80610dae)) (q (w 0x140c36b88cd1019 0x2434038806f1016 0x1d944d587dd0fa6 0x123c1b187610ec6) (w 0xbe416c8e67100a 0x1bdc00a831f001e 0x142400880d280df 0x380401d8aa30a96))) (q (q (w 0x85c0cd89c124da 0x26ac18f800d057a 0x123c3b087dd0eaa 0x1f3c7338f4506c6) (w 0x203c365801500de 0x74a037c81900c6 0xbe40d588eb0046 0x8e8c187e5152e)) (q (w 0x20b406485470069 0x6bc4a288e70fe6 0x1d8c36b847500e6 0x10f40118a3b0c3e) (w 0x460c185885b0fca 0xd62ef82f9001a 0x2a5c02bc0570b19 0x6ac7d0807188ee)))))))) (q (q (q (q (q (q (w 0x66c03080c880eb 0x26ac18f86d71e8a 0x1d9448687610fba 0x1d451d881b0c3e) (w 0x1b2c01a8015100a 0x3042030c06f001e 0x163427e85390eba 0x1d623b81ab0ade)) (q (w 0x220c0cd82970191 0x3d140068635112e 0x123c3b187d300ea 0x225c473831f06c6) (w 0x18431a84691106 0x1bc00686cb006a 0x8c0394035801e 0xd40c8806f05f2))) (q (q (w 0x8e36b87e5001e 0x20440c8807113c5 0x1bc00780350046 0x8e40c88110c6a) (w 0x9fa01ac63f0985 0x1d8407c87551782 0x1861b18cb124da 0x3d02037c1b51669)) (q (w 0x3480d40738356 0x1f62f9845480eb 0x104404a914f0071 0x101c15986548073) (w 0x1162042c61108da 0x149c03583bd07f6 0x1dec4c5817f09d2 0x23e3cd87910e52)))) (q (q (q (w 0x1d5429f876104d9 0x201c40788e1101a 0x1b2c36b87ff057a 0x1b2c006881b193e) (w 0x8c59d8085100a 0x467c24c85aa8123 0xaf442888e711a2 0x22542ea8892812f)) (q (w 0x24fc4c88eb68133 0x26205fc80d013f 0x2fa04cc83d020a 0x1f4421a40c9857a) (w 0x1d6c3aa87970ec2 0x119c232822681d7 0x9ec3f184c30cda 0x18ec1ff834d0546))) (q (q (w 0x1bd43bf40ed8422 0x3b2085c80b09fa 0x33b46c783bb0972 0x210c07583410216) (w 0xd8c06488451dde 0x202c36b80970132 0xbe400680850122 0x2cec365843d0bbe)) (q (w 0x24640282bd0046 0x18d414b8713112d 0x1b2c00688050122 0xeec0878a508123) (w 0x99c1918c9f0012 0x844569827e812f 0xd8c56a8341024a 0xbe429f880701d6))))) (q (q (q (q (w 0x203440782bd152e 0x3436b881b100a 0x24604880230d96 0x19b421086831aa5) (w 0x84c261898313be 0x14fc075834104ba 0x239c46382bd06c6 0xa5c441889711a6)) (q (w 0x3436580910c6a 0x8c59d863b0bbe 0x23fc0b740919e8a 0x346f5809081d7) (w 0x224c0828e088123 0x1c3481140ed907a 0x2b543ff875b020a 0x2c43f410b9066))) (q (q (w 0x2e3df800d10f2 0x1b0c40580f916b5 0xc5c00582bd0216 0x1efc26a84c90d82) (w 0x1ffc6be83bb02aa 0x1b2c31d85df19da 0x42bc0c88b0d15c6 0x24436b8477010a)) (q (w 0x2e00680231676 0x42e2a78c131d15 0x3ac4085809707b1 0x1b5c00580731b02) (w 0x1b2c23b82f90072 0x8c0428b0d15c6 0x2e7a28b3b0122 0x8e31a83e3112d)))) (q (q (q (w 0xe60c8802b02f5 0x387c40486f70015 0xe5c4d88be28017 0x25e08289d08123) (w 0x21e2085c0f90311 0x2802087c00d032a 0x45642788450a06 0x11c2090ca011089)) (q (w 0x120409082671506 0x48618383cd09fa 0x206a096ce130919 0x201c3658f6100c2) (w 0xe34087880b022a 0x48400682f90016 0x34005838d05f2 0x2c1c687fe821f))) (q (q (w 0x4ac49a4115801a 0x43e08791868243 0x13dc0f386030559 0x461c097c9950012) (w 0x288a098c1ab07ea 0x3e413f87fd024a 0x54c37687fc82a7 0x48441841539032)) (q (w 0x453440486291286 0x2aa409881530876 0x45440288070dae 0x43e087800d0016) (w 0x453c100841d0701 0xda4097805180a2 0x4be2608b7e8243 0x4860c88121230d)))))) (q (w 0x341c143909307f1 0x48408a41318056 0x40da087c10f0016 0x1ce439f830d0386) (w 0x1218e0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,129208052826167),(6,1581242),(7,16644522142),(9,1035928528602734689),(10,1523776),(11,1121523315909451977),(12,13423141001),(13,1581239),(14,1058469619772219438),(15,136903090692231),(16,571996610354788219238677897262),(17,569518311612705285512647532576),(19,916146661986501892092209881143),(20,8634008573885799260206),(21,1761313),(22,136352328269855),(23,1499200),(24,4685796232326922408824597243158574),(25,4612122900030191558685),(26,2535581007852144961647782455017504),(27,4198810400709563766922617561538582),(28,9187564045425270448161),(29,1414163272303001611),(30,19109802627395240610011181250073182240),(31,63145469517484062153582065170546065440),(33,1117015866782564441),(37,1941675),(38,14161666199),(39,37728467910889924920074605698529372680103653687342),(40,71032029570563542000492590),(42,936862535705043083),(43,1013424279260496014),(44,139104395567159),(45,616566985868164851538708660368),(46,66497856833785376934101131),(47,9150566931048664883227),(48,34396999603581447663984877361535762464),(49,15033909281),(52,14698537099),(54,7140004938915411448747889822990368),(55,136904298438801),(56,8892344067254354436142),(57,1121520016166215837),(58,123157785853985),(59,4685689742280203780257419433869343),(60,32040297801484006893125703),(61,539771176826538731994316267534),(62,8744815161659289624718),(63,9187487461129847054367),(64,579425459257975626490215931950),(65,9187514493733734596722),(66,8892389115898166353966),(67,596757829361011390870786367534),(68,8080651302515938771098),(69,87420906364974),(71,7160203125073955357503323803738134),(72,215421214094086426220741001247),(74,113809051181102),(75,309511306134885213076501815325),(76,304929226118659872957430184508468146659360),(77,9187564043225643221106),(78,106114751537198),(79,2535526531840143661293822783258655),(81,614091105789585084339478462614),(82,571983611118188938019704406047),(83,5111746643766495593509730210013210),(84,8302021240796919095453),(85,8523413676186322133038),(88,40047557459937898337490874703765004320),(89,63173310847859545213141137),(90,4612095891077415190557),(92,27808651527870649867649038),(93,981904030141407347),(94,66497856833785376934101137),(95,4421874804902420416579610293305375),(96,27808651527870649867649046),(97,75264524664630714949877933),(98,626472924034042071055514845230),(99,309514329630138465305336471574),(100,4421874813365712837645054859542559),(101,874013476387037888069861900317),(103,1040432131183132718),(104,1085468126920122414),(105,28110587807869520008265734),(106,7505115550092362003010017387044919),(107,932341891499909166),(109,15828288263189386944582),(111,69823362131476081516896302),(112,7626810007714493832351594782195768),(115,37783175023969513712795677),(117,1085481321864765486),(118,36225357499006671083436985640253055008),(120,4462657536921223530864991035064458),(121,66498779238556251163148428),(122,1085497268072366281),(125,13825359919),(128,37783211994006760236449824),(132,1053965471933005857),(133,87971601793047),(135,74962256311710564147978286),(136,131951059886096),(138,1117021912687689783),(140,8043748803868984664179),(142,5111761497231291000490481943011378),(143,117659959279767),(144,28685426392421414464849089134966413815330413559814),(145,9187460451637516640371),(150,7896026206101581160494),(151,48362899556350970341441582),(152,4564081958900520214269181479469089),(153,4746655840237809864089983406710830),(155,1824007880823758854),(156,626472924402976964624937893966),(159,4422102624257213091369524367876211),(160,1040424433326628910),(164,131956831862838),(165,130573139157396080288268344),(170,1135012671697158205),(174,1040455770146414638),(177,6490995069909336106780441988153376),(178,9335097463416457945134),(179,503637012845616319352831089184251855388682),(180,623989789920938291659305222299),(184,8301967184405774606382),(185,8892384591956231323694),(187,792354167776081625900378226718),(189,75264524660123815982522528),(193,131956831666206),(194,623997044324473768516387455091),(204,1080969475833340048),(205,309521584070432314625576140826),(209,5111783787106089062127956420378739),(217,842268247806033966),(226,4746655841447030926187035053932590),(227,70729798237259824767254574),(229,623997044324487281515031126223),(236,100616656707630),(237,10552519427318371049486),(238,127004935774254),(239,936862535503831086),(241,100616522227758),(242,12706380457591951180162538908137654299266586969237719267663898),(243,127004801294382),(244,75264155648675650097758323),(246,1035920284480225327),(248,8892389116449130209487),(252,6368961373794592712843636861444142),(253,33853797224871843798065196),(256,1058437182568620078),(257,129204227498030),(259,70730204160225929742893102),(260,1121528813870252208),(261,7084346956007787855919),(262,41875550185329618828039415127968317470),(263,126457662898204),(266,102815813951534),(268,75264524642109967967109296),(269,102815948431406),(270,95119232557102),(271,94019452526638),(272,1085468126852767790),(273,97318256042030),(274,104576695600647841765367834),(276,932347939015188526),(277,1139547611030298790),(278,1139507474292064302),(280,40047435733292929892423957012279459871),(281,1121514516997644435),(282,64685206127272410330783790),(283,1441253589946695712),(284,7084382987553854324783),(286,126456319918127),(287,932356186828955694),(288,8670793972341076508718),(289,9298212968722586116187),(290,103915459821614),(291,1121499123901980838),(292,1058459725644046382),(293,9298023808194401697969),(295,623996742093032377857737351310),(296,1670888794243072032),(298,71636972226331059042861204),(299,66499000698579723998519450),(301,6369444173129812637842476311650351),(304,37782289463144991374442527),(306,569508639874070957905364803631),(307,968387730009546798),(308,70730204160225929273098286),(309,6862968009424483991598),(311,87420973473838),(312,1121499123834839191),(313,1053944579802603566),(314,1013423729169014830),(315,96768164454446),(316,113809252540462),(318,517249968773450285720801619279105248075823),(319,932332544376094766),(320,7637780809463175921710),(321,9187564032779745656878),(322,62871780364720491245666350),(324,556722723802846370701950493530135640408095),(325,6510963002542203947807878729392159),(326,576949579437753851419110195246),(328,129205099249722),(329,4888640140241800257118469553545262),(330,97318390079534),(332,8523364137141049483310),(333,97318121644078),(334,1085494515131858990),(335,8633913992795328143406),(336,75264524642109965081051183),(338,1085473625216540718),(339,932338592696590382),(341,833264898251276334),(342,932338592495231022),(346,8486326530504804843567),(349,932356186828791854),(351,76171182131349388753199150),(352,720663361889591342),(353,1058457524674609198),(355,8892371076209278074926),(357,30408058025116652947954950549845262359),(358,1035925232282550319),(359,100617327632498),(361,819754100241612915),(362,67706930164301651246235694),(365,767579045237236939775961128998),(367,623989487689375270816709279792),(368,114859759342597481028821024),(375,9187523502581048852648),(381,1121523315976249390),(383,1396207697464320022),(385,5111763977948954719372634825564206),(387,127008090284239),(388,9150666051479267647654),(389,131956831895610),(390,767611684168065468537604784168),(392,74961924220789191112073274),(393,55314997849946225621712942),(397,1040455773166034990),(400,1085494517279367214),(401,9298280541962410467443),(402,9187316318854703898670),(403,453139555655469755976649883694),(405,8634044614227690414194),(406,927828394523099279),(409,7084346955458032042031),(411,7932924208294592069678),(413,8117553798961654112403),(417,1400655221998616608),(419,8892389088407757897774),(420,1414224295265525810),(425,41210611658976957437749214670743846944),(426,128658296782878),(434,9298276029016866521177),(436,932333094467485742),(437,1085494515199189038),(438,4421874815180134769403603947470880),(441,1917158),(442,1040445324785672238),(443,69823399115038420506820654),(446,1044962122310950958),(447,7637677211277644095534),(449,1139543210769096880),(450,8744810635517526065198),(452,284755831075917288663650066470),(453,1121523315238363340),(456,70729023460508926341382190),(457,71947000857817276047921273643926290454),(458,9298212968722585886781),(462,22655773353403843832775107632736926480244796768288),(464,1859771),(465,1040432681274720302),(466,72844680538322124657705006),(468,8670902060382340440110),(471,842269897073451054),(472,932338592495321134),(473,41210936219633576325908592764962889774),(479,594282250333209327226087104558),(481,594267440659900174887608541230),(484,9187491972435854737441),(487,93695994163116321102151711),(488,75264524664630714949877807),(489,9150449851754554531870),(491,67706930164301650977751182),(494,8892371099300633321518),(495,1040455770548789294),(498,9187564043225575850098),(500,614091105900306089425457766568),(501,1121528813870309583),(504,132505044328562),(505,1085458779393343534),(506,720663362090917934),(507,86867257516055),(510,1058472921126330575),(512,12765628834200420605963),(513,309514329224215505248077455382),(517,66498484158208914511577236),(518,1693488165703065656),(519,38385170284571648457260987636536049695),(521,9150449853955188408377),(522,8523238035799512604718),(524,9187518998432672448654),(525,8560329705972183736367),(529,4888575760105759737254139246280750),(531,1121523315909517519),(533,72845455409661261185663022),(535,41875428523058437828522077829348982815),(536,1085496714423746606),(539,29318849468124207614500886),(540,1040453024387555530),(543,842267148361449518),(544,995415378779332723),(545,1058441029919817774),(546,7932816108708321968174),(547,571994192503022838055887429655),(551,113809050419230),(552,23595764546721376950962168625197482010),(553,8634058124475004362845),(558,614090803558139171936909811758),(559,4685796232328693435870563699007547),(560,10505680474750054669412210551738910717909617860626),(561,9335174030109829619916),(564,15436726319),(565,9187564043225642967086),(567,116562259992721),(568,8523364149783822516270),(569,1040455772629164078),(570,131956832157786),(572,8634004066987234656302),(574,596758736424482141547269505070),(575,12987642854858415677472),(576,1058459725174235182),(578,623997044324487282064853655598),(579,1040424983082360878),(582,716158662482157614),(583,96718677800160054364004384),(584,1008923428546789520),(587,8633913987296629211182),(590,7600882804521855770671),(591,118211795902578),(592,8523220008206661992494),(593,5111763977948659571476252572344366),(595,117112149532786),(596,1040455223410811022),(597,1085460979356147758),(598,76171514199764863985188979),(599,981902380739747955),(600,1040445321497026649),(601,8892371088853662048302),(602,594279228978066643760893263987),(603,981902380672106611),(605,9187564043223428407342),(606,9187564043225038725166),(607,314451815297975808915812137105976887336986),(608,720663361621123118),(610,1040432131384459310),(613,8301967191002844487726),(614,118208171581585),(616,76171514154702476680700019),(619,56826155070416369027793036),(625,579425761341856577560853463086),(626,64987548226604016281632883),(629,968387732626915470),(630,19647110820264355939172366),(631,9150593986729276547159),(632,1040432129304018990),(633,571984519989683820992238870574),(635,1040445326933155886),(636,1121502421430042670),(645,1670871199909281824),(647,9187514494833447551090),(649,704545),(652,9150639026031869763671),(657,87421711687819),(663,172873631210643075453255772109392545917534736700661777),(676,8276094731445308140653526317793302),(680,1121528813467689120),(684,121510733349021),(685,1932167391618990112),(688,1121528813467205789),(689,9298276029017134923869),(691,1396198901304148006),(696,1135030266232520860),(701,76170591772482038731997334),(712,56221839838149382274859123),(714,139104932995265),(716,129208120270962),(718,136354878570616),(719,15705333875),(721,126456722620463),(723,37222846517228019213326998165016182928),(726,11474266657253639839758),(747,113809185431598),(764,1121520016166494365),(782,5111707018196975146580953457221654),(783,11806461178467179749408),(784,11806749408842458857489),(796,14462751815227515977774),(798,10551929453568162258958),(800,37783101264017565484982304),(802,1008911880117420065),(804,13873000950870357991480),(813,1040451923734741107),(814,41875103893066900871162440650368221206),(815,284745856294081232413839851546),(817,13651113095329869389874),(819,16443531378),(821,8633913992795328397358),(822,37782916774043986778521632),(823,1121523862846480534),(825,15235178610),(831,13872496542212319518776),(837,15705161775),(840,623989789920897730672067838097),(841,136905641074802),(842,136905640812658),(844,118210050646062),(850,1135041810500321395),(858,9150639029331613376646),(868,3579439765654531617179110517549393493321203744),(873,8523364149783822516369),(874,1532018),(878,1135035763589070963),(883,8523224525001301680266),(885,1967621532168661969764119082123278),(887,1085491219147350155),(890,117659959279639),(891,1884207),(894,8486466158039661658246),(897,162183602864200),(900,224853617901608),(902,3514655),(903,3547451),(904,37782916774058281973399612),(906,9335137988668561154249),(908,9335174030110903435433),(915,968387731620257906),(918,9335174024063186772175),(919,3187043),(923,3219811),(928,8634058125027579355278),(930,596749969571990183645884940344),(931,12987052816778589241376),(933,299607786041985620508739362830),(937,3547447),(938,3383611),(939,3416379),(948,3547457),(949,222656742391880),(952,1022601344229814078840305811543),(956,19109802617489906538005272892369387551),(957,3383639),(960,3514711),(971,3514721),(975,11585118278274758623261),(979,76171514199766513923522731),(983,26297162157928486757777430),(985,3416435),(989,9187564045425673248975),(994,9335174030109896532046),(995,8634058125027579117706),(998,66498631651092862805975184),(999,126457663143994),(1001,3416445),(1006,3383667),(1007,1085460978416574510),(1013,4888575735318684794046332956573725),(1014,1085494518890602715),(1043,6899897521971211141153),(1059,69823509831548701609443443),(1066,26297162157928485549760538),(1069,131956831944768),(1070,309520072913274905323253260317),(1071,15705358542),(1072,138553901826172),(1086,131957100085276),(1092,1085496716705276043),(1096,69955653855569445169670854628402978838),(1108,116010826260627),(1115,8855491097759551512599),(1118,1085495068377948360),(1119,1687665),(1126,309514329630174497402702463008),(1135,131957033328807),(1140,16108044494),(1141,1013397337870090382),(1144,1139547611097399374),(1147,8560329705974331482318),(1151,132503030603822),(1153,3383583),(1158,3449209),(1160,596758433233301089616807788576),(1170,66497856869814173953056908),(1173,1139543211977072800),(1174,72846304045475188767637681),(1178,299616248522722925113529073690),(1180,977397681265098894),(1188,16108044518),(1190,1008911880251637793),(1191,8043645209524696244251),(1192,1013423728900579470),(1194,968374535870169230),(1195,11437526296992653131814),(1196,136355079839911),(1197,11806479192865622130736),(1198,767592950577837568706499502102),(1204,19647258394216945615552526),(1206,4868355254758180790965210977534094),(1207,86446239585456102966550550),(1208,1085491219751624864),(1215,7785363769252576936051),(1218,309521584070549411513952895005),(1219,707150362641645626),(1220,102814874558598),(1221,3383643),(1226,932333094467428398),(1228,9335169526511208890573),(1230,2535585955985303143781221217329166),(1231,1040449725382910154),(1232,139103322218696),(1234,67705712620638843091812430),(1236,120407194820742),(1237,3383607),(1244,1121523314097201198),(1248,309521584070535900715809177632),(1250,284753715345052498620337020950),(1251,9150593984536427307062),(1252,1441249191900151840),(1253,1013431426891743432),(1254,932333094467510411),(1259,131955221053470),(1262,9187564045424129581225),(1263,29319845722916825407553568),(1267,27808651527870649867673622),(1268,7084265876919165763648),(1271,1794162),(1277,842273747645841542),(1281,284753715345052498620269723679),(1282,3416411),(1284,138554573144188),(1286,1008911880251736097),(1291,1085494517078237230),(1295,26296202859673312393682958),(1296,4685689749835030899639020742246426),(1299,68009899709672679297040544),(1300,968374537144442910),(1301,128657894522976),(1302,131957100101662),(1303,6369300612286909530330409959120922),(1306,557138307347426673832609693840),(1307,616566985831266862540575596744),(1308,128656686170142),(1310,1058451471387484224),(1311,864793938631483456),(1313,113262583087151),(1315,19647110820264355939139598),(1316,1085496168627806416),(1324,8338887703498350567538),(1328,128657893621807),(1329,1135030266030686301),(1331,1080987070167130256),(1334,96768432914478),(1336,1445719259778662482),(1337,9298244509318241452204),(1339,8634058125577939419334),(1342,37783211921949166198521888),(1350,98967926169768),(1354,9298275992726473170974),(1355,113810124955694),(1357,9150639008432972570679),(1358,824246153117778054),(1359,100615985488010),(1360,932332544577421451),(1361,13651153631026661179442),(1362,571996609764109550677930729494),(1364,136343804387383),(1365,1121528813870317752),(1366,93468018196519),(1368,132505379938511),(1370,14020088512500852293692),(1374,770066411365351035276938838048),(1375,11806461178466844147744),(1386,11585073225236054728730),(1388,1103481976277581939),(1389,9298244509318241714380),(1393,1085491220020134095),(1394,1040455769877454919),(1395,70125962543784709300363351),(1397,8302003220902328230038),(1402,123709890977992),(1408,9298239956233342165041),(1410,134704738697416),(1412,75264524655616365983866994),(1414,136904298930380),(1415,136352328261805),(1418,9298280537014675341427),(1424,1085491219147604166),(1425,1058460275534192779),(1429,1139543211977138336),(1432,1117016417008984224),(1437,1966310),(1446,75264524642109966758838415),(1447,1013410532143898771),(1448,128658297061440),(1450,1747449987975569480),(1452,127007620407462),(1454,16926990841650492131688462),(1460,9298244509318241820880),(1465,26599578080272879938953242),(1468,86871888756769),(1470,1040449725517127830),(1478,1121528813870080169),(1479,136902151184556),(1480,1085494518957400233),(1486,103916399558813),(1488,129205167022126),(1493,1085491219147604103),(1496,8486466158589753508040),(1499,2072690),(1500,10551929453568162258970),(1503,136901614297260),(1507,100063678832697),(1508,1121523315976364201),(1511,1121530463808970968),(1518,74961665925842512922607766),(1520,12765664863547799822362),(1522,8486466158589753491595),(1524,123709354016928),(1526,98416425255046),(1530,1121528814205984976),(1531,8633778867209890963487),(1533,8633913987295756763182),(1534,9187564043225643262066),(1535,114363102224523),(1537,5050916748228279694518374927663136),(1542,616567892931486949886678958248),(1546,828762947421626482),(1547,76171514199766513923891408),(1553,4888640139939974774716667598012592),(1554,626472924402985975673557475504),(1555,940939013525403965817992208413),(1557,846816880043695580120248672326),(1558,986388934446801043),(1566,75264524642109967228846280),(1567,34760011924706101771714630),(1568,103916131229846),(1571,126458870366255),(1573,37783211921949165929889821),(1574,139103053611165),(1578,1085494518957662409),(1584,1085495067505336465),(1585,859185701154617269142688104474),(1587,9150593985088197378198),(1588,7600923335263932358715),(1592,127008761258150),(1599,1085491220020125856),(1603,126458401448087),(1604,1044962120432017454),(1606,1085491219147259993),(1611,6863013045421294633075),(1612,8523233532200489115763),(1613,1121523315238314134),(1614,9187564032779745624237),(1615,136903762043084),(1617,1121523315976560841),(1618,123698749366295),(1620,9298280537015010918515),(1621,76171514199764863985320051),(1622,1085491219147604110),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1139547610493149365),(1627,1135044009322422387),(1631,10403111055),(1632,1121528812863414441),(1636,529901812135089096124200550547),(1637,309514329630174497402702397472),(1638,842273747646120104),(1640,132502963167313),(1641,5050916748228279694518374927654944),(1642,932341891298746414),(1643,123159866687693),(1644,544757697290793402271590924428),(1646,36574286124867380379582496),(1654,9298280541962477576307),(1660,131957100298294),(1661,120409073868934),(1664,1121502422638174368),(1665,121510599155912),(1667,85771571175457),(1668,2072666),(1669,9298244509318241714379),(1671,1058460275534569670),(1672,76171514199766512648708300),(1677,616564870211051010642616639692),(1684,1044962121035858055),(1688,1040449725315375251),(1691,66498779238543056822231180),(1692,100067437764751),(1693,1067469673812541582),(1694,1121530463137489065),(1700,131956832206944),(1702,9187564045424532250829),(1707,1121528813870399686),(1721,128656686366774),(1724,1747432393037717551),(1725,123709890822301),(1726,1013428677374443677),(1728,936862535235395630),(1730,138553901154351),(1735,616564265231213465769741877280),(1740,41875225666765077449196669880588877850),(1743,9187564045425740357849),(1750,1121528812326428718),(1753,1049465169229701254),(1755,97318255845422),(1756,106115557187752),(1758,94905289007702009469853725),(1760,1040448076048335047),(1765,5050894460773731803735194545209366),(1768,8265082710607321956496),(1769,12987070831177367224352),(1781,15033958433),(1784,1040455773166624934),(1785,616566985868164852638690050230),(1788,968382784086392978),(1789,19109802617489906722472713629464903711),(1791,72543814313632103021019278),(1792,11437499272096421175334),(1795,12885696545),(1797,127008760782983),(1798,623997044324473749823011897524),(1800,96718677547955175890878481),(1801,117659959222411),(1802,1917041),(1803,828762947891486858),(1804,792357794553666578273781809182),(1805,9298244509316563935374),(1806,1121528813870399654),(1810,1040445877024710791),(1811,936862532618076299),(1814,1053963823470960778),(1817,1035947225669755014),(1818,1121528814205788361),(1821,138544975421531),(1831,56826413423925238221193362),(1834,37783396492986989851140125),(1835,37783396492986990186684445),(1836,36574286124867380446691360),(1838,8523413693231168536710),(1840,1085462629361762350),(1843,1925244),(1852,1085495068646342832),(1859,74962256293718162583183475),(1864,9187577554024525258919),(1873,56826413423925238221193367),(1875,97317987409966),(1877,86871082803233),(1878,1040455772025577518),(1880,1135028616763613340),(1886,131957100593242),(1887,127558852501670),(1892,1062978720112394410),(1898,916113412467674390415538610231),(1899,9298244509318174744777),(1900,1121528814205984944),(1901,1085491220020134100),(1902,9335174027362191507637),(1905,72846488427326089379168412),(1907,1589803657770450986),(1908,136355147006072),(1911,9298167939323516395550),(1915,4746653366473757432139193024839814),(1916,9335151509361906786461),(1917,34760011924705551143452694),(1918,1040432130646196270),(1919,1008920128266493985),(1921,70729798237272468278558766),(1923,136354475982937),(1925,12618550290764498919494),(1927,8597025012095827361942),(1929,932345739991900206),(1931,1966314),(1933,128656686448704),(1937,9298280541963685331113),(1943,9187446934790850674869),(1947,963870387023831186),(1951,128106460790951),(1953,105563720646689),(1954,1925234),(1955,74962256293718160435380270),(1960,128656686399546),(1965,932345738918355079),(1967,1040432681274703918),(1968,136352328237113),(1969,8523413690482456576143),(1971,1687666),(1972,16108044335),(1974,824246703410618515),(1976,138554573111420),(1977,824250001945419890),(1978,4746653365566915461945481910894726),(1980,9335174025159879524520),(1986,9187564043223428407410),(1987,9298280537012527595635),(1988,9298140883638609731611),(1989,720663362090942603),(1990,9150598488137800417440),(1994,950359589014364275),(1995,136904768463029),(1998,76170370253893076089987159),(2000,1884366),(2002,824246153319178382),(2004,1099002567986659442),(2008,9298244509318241714317),(2009,138554170261628),(2011,67706930173310499835478155),(2020,4543646026293627706599692049244219),(2025,9150404784419448447030),(2029,123155906691105),(2048,11437499272096421175318),(2051,15705358383),(2055,128658297012282),(2057,1916975),(2061,123158188507169),(2062,1687659),(2066,1917134),(2068,136355146301487),(2069,128655343173679),(2070,1085495067438088337),(2080,93469830922286),(2083,6863017558368784269427),(2087,132503030833198),(2089,8523413693231168536719),(2092,1085466478122434606),(2094,128658297323616),(2098,1121530463808970936),(2100,41875732783973988844894913459260096719),(2111,1085491219147391136),(2115,128657491869786),(2117,224307486441571),(2119,1121528813467697312),(2120,138554170458236),(2123,126458468614234),(2124,15385102504420222361626),(2125,1085491219214500000),(2133,1085473625686343726),(2135,1121520016233693344),(2139,9335174032310597722319),(2142,1085491220019667089),(2144,132505983983792),(2146,1085495068646301872),(2151,128658296766492),(2160,9298276025712023183453),(2161,136355147202680),(2163,96768164479022),(2170,9298086840439994327101),(2171,1121528813870096557),(2172,537320986753730234229943689230),(2181,136351656190009),(2192,8265136755452319170704),(2193,15975290212992829071374),(2196,1040455771018895529),(2198,8043744286519219970071),(2199,11843201539279130247199),(2206,113643491624268673533354039),(2209,111829881506892948957519927),(2210,9298244509318241558704),(2215,129204093018158),(2216,76473745654669071705972919),(2217,123158188392481),(2222,11807033199941621514272),(2226,86871888109601),(2229,1966127),(2230,105563720744993),(2231,12987435648586110173216),(2232,1139547609419407541),(2233,1687599),(2234,131957100331066),(2241,16108011567),(2242,37783396492986988307562525),(2243,1966286),(2254,8523364149783822516363),(2256,106394770266998495117058080),(2260,75264524637605818181296335),(2261,596757829619378413292138127536),(2264,132504104607790),(2276,9298244509318174482601),(2281,12618554794363857715222),(2286,136355548954671),(2294,972895731307700371),(2299,117658348609675),(2300,1121528813870252205),(2301,9187564045425672847533),(2311,9187564043226247192749),(2316,132503030800430),(2323,96768433111086),(2326,792727003308638254),(2327,93469629595694),(2329,1044962122311065646),(2330,1139534415279677597),(2331,132503232192558),(2332,1121502422705283248),(2334,792349332072929274772731658272),(2353,74960522106096258303525032),(2358,309519768837001462063827255318),(2364,26297162157928485549760526),(2368,123159127523375),(2374,9187564043225508806832),(2378,1035945575932190859),(2381,127005875298350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481268 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aac24483211f19 0x46820a9c02b0322 0x123c03087670f2e 0x203c18f86d71036) (w 0x270440d415f899a 0x5b618f850302d7 0x237424786c91381 0x1b2c0af880b02da)) (q (w 0x4820afc31f057a 0x400401d8011019a 0x1d844d587551c02 0x554008c61f126a) (w 0x177c18f815f0d96 0xaf4006800b0b42 0x206400a8115100a 0x42a066c00d1bd6))) (q (q (w 0x206c0cd926d024a 0x3d8440388190356 0x42085c2f90d96 0x1b2c0aa8807063e) (w 0xaf400585a10bbe 0x45406688050216 0x622008c819001a 0x42e1fa80f9025e)) (q (w 0x48640d8ed51019 0x233c3d083c1026d 0x48451785971162 0x1d5c3d991d301aa) (w 0x40043a8874d0f02 0xbe47b086d70216 0xc844e541218bbe 0x341c0988b31217a)))) (q (q (q (w 0x484097c02b0322 0x1c440286cb100e 0x33400881910a26 0x2c2d082f9022a) (w 0x221a008c10f001a 0x45ac00840cd8c56 0x44f40e88ae4821f 0x24344ab84e1004e)) (q (w 0x1d944d5877b0fba 0x97c1c441158ec2 0xd746bc872f0b2e 0x126408a861f0736) (w 0xc7c15e85a10bbe 0x1c3c12d895a822b 0x4861b187690ea6 0x19f472c853f0521))) (q (q (w 0x21ec18886cb111a 0x3444584131102 0xd0413189568263 0x1d841b189ab0eaa) (w 0xbe400681631166 0x13f40b541378c6e 0x23420afc31f060e 0x23741b281150dae)) (q (w 0x1ee455141159016 0x2704936812109be 0x4dc0af880b022a 0x4415e800b063e) (w 0x374c12e8ee6822b 0x1b5c27e88cf1996 0xd8c31b88b1060e 0x1d5401d816682bf))))) (q (q (q (q (w 0x4843b080ff0f72 0xd8c15e8cb124da 0x35e4305866c81ff 0x1e8c397876b0e12) (w 0x9f42bf41638f42 0x1da43cb87d11966 0x3543dc87b70fba 0xc7418c81630b2e)) (q (w 0xf427f850101fe 0x202c36b88cf0ac6 0x45446d88fb02be 0xbe409882bd0d96) (w 0x5400585a10bbe 0x29f206ac0110c6e 0x19f41b180b10a72 0x1b2c09b84771036))) (q (q (w 0x4418f8805057a 0x206406a8015021e 0x34703888081ab 0x456703889481ff) (w 0x1ee476a86d71189 0xc7c70388dd0242 0x3fc36581150a26 0x3fe00680d50022)) (q (w 0x3407f8e0711b5 0x323445240ff81aa 0x1ee43e586630d62 0x1b5c40d867d0242) (w 0xaf42898807063e 0x4560c886cb0c6e 0x1dc43b08f6112b5 0x233c13d84fd0a72)))) (q (q (q (w 0x1b5c83f89710b1a 0x227c47d88b108ee 0x201431b86cb022a 0x3540c8851301fe) (w 0x4400682f9021e 0x9c44940119e8a 0x356005800d10f2 0x9fa07fc9a10b11)) (q (w 0x2654004410f829e 0x48604c88a0822b 0x4c64288dfb11a1 0x152424d864108c1) (w 0x1e6c3dc82890cca 0xe4c18c831d0f06 0x232c421912d0122 0xd8c15e82f91016))) (q (q (w 0x212c320850a826f 0x4dc04f853f004e 0xaf440585a10bbe 0x2312013c3630b26) (w 0x4c40138845013e 0xaf440585df0242 0x16cc30240278b26 0xa9c2088481077e)) (q (w 0x126430e414fa29e 0x57e42888d1020a 0x3bbc38886410069 0x126404f88451096) (w 0x4840af8363101a 0xaf436586d7001a 0x2b9c61f82de806b 0x115c53183bd11be)))))) (q (q (q (q (q (w 0x9ec15b80b7034e 0x249178cd5132a 0x406c01a4163952e 0x180c17d847302c6) (w 0x202c36b83fb0bfa 0x53c17c80110716 0x3400586cb0c46 0x27c3ff4035900a)) (q (w 0x202c090880d1036 0x1d6a0b1c2bd0716 0x237c1a08ae70ab6 0x298c53690e70422) (w 0x5040d380b702aa 0x241e38493132a 0x58c11f8a9703be 0x441c5880b0dae))) (q (q (w 0x1b2c311814f05f2 0x13dc40282bd001a 0x406a0a0c00b006a 0x13dc0a08191022a) (w 0x2c006814f006a 0xd68c386cb0c46 0x456006820d1089 0x1ea0a0c49924f1)) (q (w 0x203c27e806b08b6 0x2c18381e9133e 0xa24845407b8022 0x232c46888c5026e) (w 0x14bc3fd41379016 0xb5c09b809f11ea 0x9c09082fb039e 0x3408a807b1016)))) (q (q (q (w 0x1aa400585a10bbe 0xaf4203843d0022 0x1b5c01a8249100a 0x1e0478540278d96) (w 0xd0479f875b162a 0x181415b821121ce 0x48ba0a7c3bd05f6 0xd8c0a785ff0b66)) (q (w 0x202c40d880d100e 0x2a5c11f81e91a76 0x3440282bd004e 0x1b5c365801105f2) (w 0xd420382490772 0x3412491530016 0x212a013d187006a 0x226c47a88cb04c2))) (q (q (w 0x45ac01340358c56 0x21147778cd2804f 0x1cdc2cb81310192 0x177c00681210c72) (w 0x18ec36b86cb0b42 0x441f5880b087a 0x201415e800b004e 0x1840fc8cb28193)) (q (w 0x1ee43b4870f100e 0x18e439b85972286 0x2014064881b101a 0x1b2c2d085df001a) (w 0x202c21e863b0dae 0x2c013801107d6 0x2c00684bd22a6 0x334a030c011004e))))) (q (q (q (q (w 0x203440780c98a7e 0x32440641219cce 0x20140908806829f 0x9c36b800b001a) (w 0x12ac8a941218022 0xac0c2901b0bfe 0x1b2c00680610242 0x186008800b004e)) (q (w 0x23420d807d17e9 0x406c8a9902d08f6 0x381c940407d8b8e 0x9c030812100fa) (w 0x4400582f9001a 0x112c03d8114804f 0xe2c6878a970bae 0x4400583cd03d2))) (q (q (w 0x18640286d70d96 0x1cbc060850116a9 0x165c09a8a03020a 0x234409888510932) (w 0xc6409b407b857a 0x202c15e809f0122 0x175c221407d86c6 0x168403d807d041a)) (q (w 0x177c00a880b004e 0x1b5c030843d100a 0x1ee006800b0d96 0x1ec46e807d1089) (w 0x1b2c00585a10bbe 0x18440280150dae 0x26ac2b3827e80c3 0x32cc32f8761024a)))) (q (q (q (w 0x48bc1b1827b03a2 0x18454b881b19aa 0x80c00a8805057a 0x1868b580270d96) (w 0x224c06a853f04a1 0x1ee00688951142 0x1f740a791431189 0x1ec40d8cb30ec2)) (q (w 0x9ec4058593100a 0x47ec1f5845b0186 0x18436b91f90c26 0x1b2c005801105f2) (w 0x1ee8c38061804e 0xaa424886a51819 0x18403d91f923f6 0x2c00882f9001a))) (q (q (w 0x9c0e481cd0d96 0x2152013c00d1bd6 0x1de42a1854500f2 0x3b424c8a03129e) (w 0x344508893107a 0x10f436585a10bbe 0x9c36b84271016 0x18615e800b0022)) (q (w 0xfec03cc2750ff5 0x2344428815f0a5e 0x1b2c35485df11ea 0x9c36b84271016) (w 0x2014030800b0022 0x1ec05f87fe80f7 0x1b5c213880b00c2 0xaf40058011004e))))))) (q (q (q (q (q (q (w 0x2d44114061900a 0x1ee4508893147a 0x9ec14782c300f1 0x1e647a8f890cbe) (w 0x1e440680e70ff9 0x2a5c039815500f6 0x3440282bd00c2 0x1b5c213880b0d96)) (q (w 0x1860058011004e 0x1b5c365800d0069 0x47201ac80500c2 0xaf401a80730c56) (w 0x202c3658061100a 0x4401386d7084e 0x341e440358016 0x80479f8ca880c3))) (q (q (w 0x2c340b0858b0902 0x132c4ca836900e6 0x20c40cf87f680f3 0x1e4039862b0d22) (w 0xd40c88061100e 0x9c36b86cb001a 0x2c3dd82f90022 0xd68c380270022)) (q (w 0x37cc10285f11db1 0x367c5558b1505de 0xbe400680350b8e 0x4401386cb0016) (w 0xb454a400b9e8a 0xd8c0bb4011801a 0x22c8a9402790a2 0x1ce0058f16806b)))) (q (q (q (w 0x125a03cc9a904fd 0x6340c580f905fe 0x644005800d006a 0x2a5c24b827e80f7) (w 0x246018847080fb 0x1acc1ed835f03f5 0x30ac2c083410736 0x1e5c3ab87610f82)) (q (w 0x1d344d585ed0f02 0xb6c1c482d70ea2 0x8b41ee81d1039e 0xaf403980590c76) (w 0x12c4424862d07a6 0x542cf845f1016 0x210c17c8805109e 0x2c51c83550d9a))) (q (q (w 0x29da04fc00d005a 0x1b41de845b0c2a 0x1dec3cb8c2b0b02 0x9ec1cd87610ece) (w 0x3ac4a686cd013e 0xd5422f84b11016 0x21141e9884f1472 0x54006802d05f2)) (q (w 0x2014005859f00e6 0x36cc025865280db 0xbe466a866b053e 0x27e03980590016) (w 0xc7c15e89ab009d 0x9ec04f404f952e 0xc7c02787610736 0x2c00a90e310be))))) (q (q (q (q (w 0x48f204fc06d100a 0x8bc22d812d0e8e 0xe6c13d8cd50856 0x13c40587610f22) (w 0xbe4006845f152e 0x2c2cf807300b2 0x33443a340b5863e 0x1d443a987970296)) (q (w 0x16433581d11c02 0xc7c402800b00e6 0x1c0c18640bf802a 0x1d1c0fb83e1083e) (w 0x52c4ab867f0afa 0x1da44d5890d0f2e 0xe6c3b087650ece 0xaf428c80bf04f6))) (q (q (w 0x2d4515831f0b42 0x54402806d013e 0x10cc32a40bf8016 0x4ec49280650c2a) (w 0x12342668c4d0012 0x204c3178c688187 0x1d841cb835b0186 0x77470081cf1356)) (q (w 0x164006866b03a2 0xc40398c550636 0x1be2061c00b0b3e 0x11f42db8387081a) (w 0x45bc0e8853908a6 0x26ac486879712ae 0x45743b087650ece 0x30c13d88ff08f2)))) (q (q (q (w 0x28ac05f880b0d9a 0x16417c831f016a 0x2c2cf801500e6 0x27c0368805057a) (w 0x3cdc24b409f9032 0xd40c6818b01ba 0x1b404f81910056 0x1b600582f9001a)) (q (w 0x10ac04fc7611391 0xbe423b8a97009e 0x42c4e2404f863e 0x2cac27e90871016) (w 0xbe40d592350152 0x1cc02790248153 0x2014036800f0016 0x4ba027c819002a))) (q (q (w 0x3ba442f831f0152 0x3c027819100e2 0x2c17c880500da 0x13e5db8073002a) (w 0x13e027800b2025 0x1c640ff8c9f2519 0xf44150841b0c2a 0x4192036c5c70b6e)) (q (w 0x74434d8e01062e 0x167c17d85b7039e 0xdca038c5c700b2 0x36c3a840a98016) (w 0x327c405880500e2 0x1b3445e8edd0c2a 0x1a6c5e784fd07ce 0x16d41be83bd039e)))))) (q (q (q (q (q (w 0x2c17c859f00da 0x1cc02785c700b2 0x1582027c0a9176e 0x413c64e40598356) (w 0x1c6027881a80db 0x1ea05acab120d1 0x23fc84d407b9552 0x101422a40bf8912)) (q (w 0x39e42888df28187 0x16da06ac5c70432 0x38040e888190c92 0x1d843b289ab121a) (w 0x2c2cf80a91962 0xc7c0488ee881b7 0x2a417c80db07a6 0x2c2cf800d005a))) (q (q (w 0x109428280d28123 0x2ad44e08aa30202 0x2b5401d88190cfa 0x41c3aa87dd0fa6) (w 0x32c493687610ec6 0x202c5548363057a 0x54027881b0122 0x12c44e0403b900a)) (q (w 0x298447788ed1536 0x201401d86310d16 0x13c005800d002a 0xc0c51c403b8152) (w 0x404c0c8894d141a 0x1d3409290988123 0x24403d80350316 0x2014403807106c6)))) (q (q (q (w 0xbe401d81912026 0xb402780730016 0x384c5fd403b801a 0x27bc42140d380fa) (w 0x211451c84b1119a 0x2c17c83d3109e 0xec006802d0152 0x36e00a880500e2)) (q (w 0x116c3278abd12b9 0x360427e827b1ec2 0xc1c133837701f2 0x409417c8471079a) (w 0x3e403c880c81cf 0x360471283bd09ce 0x1dec3cb858108b6 0x32c446687610ece))) (q (q (w 0x39c4058f611e0e 0x2a400a880500e2 0xbe4006800b00e6 0x421a03cc80f01b6) (w 0x146418f88cd13de 0x202c03c8a2b1dd2 0x201403880db01ce 0x2c039800d002a)) (q (w 0x232203cc0a90076 0x2a6c25888cd13de 0x226444288ef11da 0x1e4318868b14c2) (w 0xec006804f0016 0x1f7c322403b8152 0x79c00482111f16 0x49424b80dd068a))))) (q (q (q (q (w 0x1d340c5818d0eae 0x201c1b1807b006a 0x404c0388091100a 0x13c17c803b0322) (w 0xb403980a90016 0x2564069403b801a 0x12a465684571a16 0x2c17c8a9708ee)) (q (w 0x1cc01d80a9009e 0x404c005800f204a 0x95c56d403b8016 0x5143d78231092a) (w 0x241de84ad1046 0x328c019806903a2 0x26470e84730b6a 0x22842e3859f057a))) (q (q (w 0x202c41e8105112a 0x79c694403387d6 0x116c87c809a80e3 0x14fc01b80c700d6) (w 0x224a03cc3eb1016 0x414019807913de 0x21e4450883d112a 0x202c005804f001a)) (q (w 0x1cc01d82f907d6 0x129412b40338152 0x8c46888adb00f3 0x149403489870012) (w 0x171c2da83eb1016 0x2c2cf8ca3095a 0x2a4039803b009e 0x3bec2f58dca80f7)))) (q (q (q (w 0x21fc27e853f0932 0x20ec082807b0cba 0x13c442888d1102 0x38740e883eb1016) (w 0x2c2cf85b5077a 0x1cc054803b0b8e 0x29cc8a2825480f7 0x11ac58a84d91db2)) (q (w 0x139c09284fd179e 0x1d4438687811772 0x38740e88105079e 0x171c2cf85b5077a) (w 0x1e603c8ab08123 0x8246858d3908a9 0x51403c40998b8e 0x32442180690012))) (q (q (w 0x1ec048884510a2 0xcc03883eb1016 0x328c25685c70b6a 0xec2cf8e1d0132) (w 0x2c039804f0152 0x1534601407b85f2 0x1cc44688811042 0x13c0aa803b0152)) (q (w 0x41421b4091801a 0x31e46e8851106e 0x334a04bc0970ff9 0x25c422881d0a9a) (w 0x1ec04882bd018e 0xec1f5880b009e 0x1ee01980a900e6 0x171c04d8cd715b5)))))))) (q (q (q (q (q (q (q (w 0xcd40e485a6812f 0x1cc17c87cd1c1a 0x6fc01d80a9009e 0x25bc42240c7801a) (w 0x240c3cb89ef08fe 0x2441cb87610ece 0xfdc18b80c702aa 0x1a4c26784d320ca)) (q (w 0x25c2368ab117fa 0x3ac405803300f6 0x13c17c800d07d6 0x2a4039803b0016) (w 0xcc00590248067 0x146c22480888067 0x16d44d4809905de 0x342cf86dd1c3a))) (q (q (w 0x171c03883eb05f2 0x2a5c70d80a9053a 0x13c039803b0016 0x9a42d98bfa80e3) (w 0x1ee54b80a90016 0x1ec0968e1307ad 0x419419a82e31f52 0x2ac45fe8693098e)) (q (w 0xa7403889ef012e 0x341f58a9701d6 0x1cc027800b05f2 0x342a038c0a90076) (w 0xb54222833b1ba2 0x26a41e580310956 0x16d40c2848503ce 0x14e44f7859f1c3a)))) (q (q (q (w 0x3d440648cd3210e 0x1c47d98f1b1456 0x13c005800d0066 0x1cc054803b0b8e) (w 0x3ac038894c8063 0xc403982f9001a 0x2c00680310212 0x3862018c00b2026)) (q (w 0x49418b876916e6 0x139c49290650f06 0xfdc00486951f2e 0x108c0ef8095039e) (w 0x202c907800d1b5a 0x64413d8fb107d6 0x2b42c484fd1756 0x431460b858d195a))) (q (q (w 0x171c6858b21077a 0x11dc04c8e1d0b3e 0x1cc17c804f0062 0x404c005803b0152) (w 0x11ac06a40318016 0xce2cf81850a22 0x2e00580312049 0x66418940318292)) (q (w 0x240f18f1304d6 0x63400681a70276 0x211201dc27f152e 0x2c41c884f0102) (w 0xab2027c00d005a 0x140f18f13064e 0x123401d40038006 0xee0058802800b))))) (q (q (q (q (w 0xec038c3a909e1 0x2cec039c00f152e 0x21d4885835280f7 0x1174743886510e6) (w 0x34005807b0b3e 0x3d14516407b9676 0x206006802d00f6 0x1e5c1a085811101)) (q (w 0xe643b087670eaa 0xe8c0ba82b906b6 0x66453382ab01ee 0x116c05b81c11bfe) (w 0x2ffc1b4827b1e0e 0x439c08b8211008a 0x3bf45fd849709c6 0x4a6c01784a109e2))) (q (q (w 0x3d140408a970076 0x1ee0068b3b00f6 0xc3c10182c5039d 0x9ec18b80f914da) (w 0x1ac6598cb1006e 0xd8c29f899d0516 0x216c7b884750012 0x7c00681830616)) (q (w 0x1b2c15f86d7064a 0xc66a4803100f6 0xa0419482410381 0x1b2c0c68005057e) (w 0xc454b803b0752 0x164a4807b001a 0x1a454f810f0011 0x160028f448063)))) (q (q (q (w 0x252201bc0d70721 0x3be443e4005800a 0x12fc2a081cf070a 0xbc09a80b903ca) (w 0x411c35b86cb064a 0x45d451681652536 0x45c482380c500d6 0x3424115880b0932)) (q (w 0x1b2c2cf8ca31be2 0x1401d929b00f6 0x2a3419484f28103 0xc9477e90e7229e) (w 0x103c4064089a536 0x73c101922704f6 0x1b5c08a802f2536 0x13cc18b8329100a))) (q (q (w 0x7c04485d7012a 0x1ec002803b064a 0x47dc5fd40818102 0x167c6f8809189e2) (w 0x20478b4097a536 0x2ffc05b83c28103 0x439c5fd821d06d2 0x4a6c77e8089092e)) (q (w 0x20454b803b003e 0x106203dc07b000a 0x242040c38b076a 0x4a6c7a289ef038a) (w 0x2a603d80050076 0x240c3b08cb11411 0x33c18b80f902fe 0x45413c82cf0746)))))) (q (q (q (q (q (w 0x45d4054806b0bae 0x2edc7a289ef005e 0x2a6002803b00f6 0x70407b824b02e9) (w 0x2dc53381991bfe 0x138c1b48bff008a 0x125c91790e717f6 0x3d140548a970942)) (q (w 0x1ec01d929b176e 0x632002c00d000a 0x406c01a80458752 0x200c0c8800d00f7) (w 0xb02054c00b000a 0xac0c881c7252a 0x34054901b016f 0x64403d40a9800a))) (q (q (w 0xac099894c818b 0x340058803018a 0x34e24b8368818f 0x4a6c06280c7006a) (w 0x140c888030152 0x112002c00b001a 0x1a41034035952e 0x1cb407f404597f6)) (q (w 0x1f1a054c5110246 0x126453840d59eea 0xecc2c98843004e 0x117436b80111076) (w 0xbc006802d1e8a 0x141fe880b0d96 0xe6a008cb3b0076 0x1ffa013ccb11602)))) (q (q (q (w 0x9c3b0890303b6 0x2542798317100a 0x3d14044806b0bae 0x7401780110dae) (w 0x2cec01d80050d96 0x4454b80708023 0x28b2008c03b1676 0x9e008800d005a)) (q (w 0x1aec6be81bb0b1d 0x175c04a844d09e6 0x167c04b8ead2466 0xec0088029001a) (w 0x2cec0028027002e 0x22694d809080e3 0xb3c20783170745 0x23443fd8009051e))) (q (q (w 0x25a2048c02f11ea 0x1fbc167828f088e 0x1dc1b188cb0012 0x2543ff802f0122) (w 0x45d4044806b0bae 0x109c03889ef176e 0xa459d8005004e 0xe8a013c03b0022)) (q (w 0xadc89482730ce6 0x138c10e82750786 0x2a5c9178bfb21ce 0xec94d8011004e) (w 0x4659d8005001a 0xf247a283b31d55 0x644002800d006a 0x2c0088803005e))))) (q (q (q (q (w 0x34a002cf171676 0xc8c7974011952e 0x327c8f683ba804f 0x2c1436240718646) (w 0x17dc1468e350d7e 0xca401386fd0c06 0x214365801f068e 0x140388278804f)) (q (w 0x38ec05c40778076 0x1ffc40681350932 0x21436580771016 0xc94013806b0dae) (w 0x2014002803b001e 0x33b451a4077901e 0x1dc23b8b0d215e 0x21419280270bae))) (q (q (w 0x14006800f0d96 0xb41aa40778076 0x403a042c077001a 0xa347bc408980ee) (w 0x1bf406a80531cc2 0x14e00286cd0052 0x73c20482330011 0x1434236806d08aa)) (q (w 0xa4002805308c6 0x1e442c0905c80a7 0x76c1aa40919206 0x1b3468d845b0122) (w 0x14c035808909fa 0x10f4002800d0272 0xec03b8085064a 0x3a9c35d85908113)))) (q (q (q (w 0xe0c23680918ca2 0x14c04a80890c2a 0xec19280770052 0x214002800d0272) (w 0x18540484089887a 0x346c0298c2517ca 0x1c5404484770152 0x10f400681390d9a)) (q (w 0xc9400280770052 0x100a044c03b010a 0x433c093854d0596 0xd5482e909116a2) (w 0x6fc40280f102aa 0x14d422b845b08f6 0x1c437e83d90a62 0x2470d800d1a22))) (q (q (w 0x21404486dd00d2 0xec03b8029000a 0x24423680c28123 0x1403b80890dba) (w 0x5142ac80f08123 0x1a47814097876e 0xec03b80890dba 0x49c2a686ea8153)) (q (w 0x42445a8905d219e 0x25c40287ff001a 0x1a40068d11037e 0x1b411981ce812f) (w 0x25c1dc846d016a 0x24403585d70152 0x1dc04486dd064a 0x72c01d8005010a))))))) (q (q (q (q (q (q (w 0x1dc04280890dba 0xdfc7db406d800a 0x2a5c08b818d12aa 0x21601486b480ef) (w 0x321c32886f115c5 0x105c1108e2707d2 0x11dc6568d811332 0x1b2c0148031010a)) (q (w 0x1b454b803b000a 0x23fc23d82848113 0x6458781c100ce 0x24071813b062a) (w 0xf1413f80350502 0x46454b83a909d6 0x661d4827f00a2 0x220443f839d1119))) (q (q (w 0x32c41a40679116 0x4c228857f119e 0x23747e488c48123 0x116c3f5409791b6) (w 0x24447d88cf106a 0x298c00a80970026 0x1bf409d83fb02aa 0x2a5c002800d0012)) (q (w 0xea413f8051024a 0x1b436b80671016 0x10f401d80890bbe 0xec03683a90006) (w 0x3941dc8bdc8007 0x13ac0048019078a 0x1400680030232 0x9fc02886d7152e)))) (q (q (q (w 0xe01d806d0752 0x38cc1ec83b702d1 0x32b46c0840715d6 0x1b5c0018477003a) (w 0xec00283a904fe 0xe044806d152e 0x224001824f0109 0x1b454b803b000a)) (q (w 0x1b7402988f08007 0x7c1928031004e 0x10f40368a970006 0xd52001c03b000a) (w 0xc006802d1e8a 0x73c82780368033 0x22013c0050442 0x20a01bc0d50656))) (q (q (w 0x2ac41414051894e 0x27bc58482cf00a2 0xdc13c80519e8a 0x3d144f78b09004e) (w 0xc00c8053803e 0xeea00cc03b000a 0x10241f8804d14b2 0x1dc94a86fd04fe)) (q (w 0x93c0188037004e 0x347a280290b36 0x14c54b8005176e 0xec00280030032) (w 0x113a00cc0730007 0x645fd800d005a 0xa6001803b2536 0xc613b864f0469))))) (q (q (q (q (w 0x48cc6f88c710052 0x4a6c00280190b3e 0x47ea00cc03b0006 0x38740e7859f209e) (w 0x6425d83250053 0xec001929b000a 0x1d843bd84e68033 0x9ec1de8f070736)) (q (w 0x1145fd86ef01f2 0x2a5c917807d21ce 0x27bc0e2880b001e 0xc5c94d802f1e8a) (w 0x140018019058e 0x11348fc40378076 0x12ec5df8c890556 0x6416380370b8e))) (q (q (w 0x1401d80032536 0x6623b80568007 0x4e77f80131089 0x4c01bc0bf1d55) (w 0x64401a884f107a 0x13c01b883c8027 0x6440028013016e 0xb400580031006)) (q (w 0xd40a94013801a 0xd60178191018a 0x31c401881c70ffd 0x4a6c01a859f2466) (w 0x14006802d0026 0xc401802b0322 0xe403d402d8016 0xf2480d40318322)))) (q (q (q (w 0x3401880b7006b 0xc401802d000a 0x12ec01440318016 0xb419280312536) (w 0xa60058803000a 0x3d1494d8011001d 0xc40181910026 0x22008c0290016)) (q (w 0x71c1e480c700a2 0x3d144f78b09004e 0x200c0148011003e 0x3400280030322) (w 0x38c13240038016 0x1608b8955056a 0xa008d1830005 0x45ac00140138dee))) (q (q (w 0x1946208924804f 0x15ec0e08b0f067a 0x2ac40f081891a1e 0x211c4bf88a901ca) (w 0x2df4263919d0da6 0x341e68307022e 0x1b5c00780130d96 0x202c1b68e668053)) (q (w 0x10f436b85df0052 0xb640780270076 0x236c87080430079 0xa4405802d119e) (w 0x177c2d0843d0dae 0x4c01d80270d96 0x3da400140299e8a 0xc68098002805b)))))) (q (q (q (q (q (w 0x273400440298052 0x395c3fe40379eda 0x3e7201ec81b101a 0x2c8c4058009169e) (w 0x9c36b847703e2 0xa400786cb1932 0xc47a280130076 0x17c63182248063)) (q (w 0x240868b4f106a 0x11dc64c88cf1646 0xd8c4798f450dae 0xff447d880b0c56) (w 0x222c01480030d96 0x21d4009800d113e 0x40a4007800b0062 0x22014c0030062))) (q (q (w 0x6447ad8069185a 0x2c0148803001e 0xde7ad80368063 0x144c001803d0199) (w 0x64401b80311e8a 0xa4401800f0d96 0xc600191dd0016 0x2343738b0f0471)) (q (w 0x11dc00c907f1646 0x37ac0c880030062 0x3c014800b1006 0xb4018c00d0026) (w 0x256436e8f72805b 0x289c45e8af50012 0x3b5c2c68be90126 0x11dc4b8892b0032)))) (q (q (q (w 0x3d6c6f58031005a 0x3c01481911006 0x66005800d0026 0x11bc22b80551b81) (w 0xb611e80028053 0x8c3658d850005 0xc00686d7005a 0x1be2011c003200e)) (q (w 0x185c8fc90f7216e 0x167c5e4802d839e 0x1b3438a88bd0d96 0x171c21e8139196a) (w 0xde81580028063 0x3ec40e78f971249 0x20bc0a2807923f2 0x22644778cd30a9a))) (q (q (w 0x12b401b863114c2 0x2f2465185b50012 0x7c36b80690b3e 0xc01180310b8e) (w 0x3400c803b004e 0x206c052880c807b 0x8c0188805100e 0x3400c803b004e)) (q (w 0x10bc464403d807a 0xf47a240438c62 0x127c18284f4808b 0xa026c6c10a1e) (w 0x1a4c026404fa00e 0x13a026cd11193e 0x10c01b4045808a 0xec4f7800d176e))))) (q (q (q (q (w 0x114001803d1e8a 0xf66858454806f 0x33b201bc0370ffd 0x10f48d48a370f8a) (w 0x2b4105404388ee 0x167c8948cad211e 0x8240188d0b16d2 0x8c2e3920f0f76)) (q (w 0x64001803b001a 0xc6013803708ee 0x73c5c886671a79 0xc4011920f1f0a) (w 0x9c01b80190076 0x8c03080750047 0xccc76440238032 0x184423689dd0caa))) (q (q (w 0x9940468071080e 0x341f58117000a 0x3d14365801f0006 0x206a002c0190046) (w 0x540098805029e 0x6401386cb0dae 0x3e4550882a8027 0x262c3e984e9184e)) (q (w 0x1d843b187550ef6 0x11643f883bd1c22 0x269400484111112 0x34da018c499087a) (w 0x1f4c613882b0276 0x1d8c25687551316 0x32dc558824d0ec2 0xc5c8fc91fb1962)))) (q (q (q (w 0x38342688f87039e 0x171c018810d0cde 0x225446e88c5188e 0x1440580131102) (w 0x3436b86cb1e8a 0x7c01180270006 0x13c009c0190076 0x32d445e802c8063)) (q (w 0x167c01885c71792 0x23c45db86cd0e2a 0x6401d8027087a 0x47e4105402d8026) (w 0x3e9403c808d169a 0x328c4d48009095a 0x1a40188bc91aae 0xc006859f0dba))) (q (q (w 0x8c013803b003e 0xde01680130032 0x24026846d1c4d 0x11600f81170e4e) (w 0x36f4411813d00b9 0x34f4267870f039e 0x1a4c5fe84d30f36 0x224c4508ab108fe)) (q (w 0x244f4803d13de 0xc21e88791132 0x3470685c7003e 0x8c4f78b09005a) (w 0xc401d8013006e 0x1882026c019004e 0x1a4c3cd90650ed2 0x11ec558847f0ff6))))))))) (q (q (q (q (q (q (q (q (w 0x41943b48236809f 0x13c349879b06c6 0x24c01e8ab108fe 0xc02688050012) (w 0x27bc0168013003e 0x171c01d8023006e 0x13600c80270062 0x22844498dbd1045)) (q (w 0x5541cb88791132 0x3a43b4870f0276 0x129c5fe84d30f36 0x73c8fc8ab108fe) (w 0x30541678317065e 0x2c24018804d021a 0x34016803713de 0xec01180270006))) (q (q (w 0x4c53080130032 0x342d140138006 0x1e7c463402d8006 0xae43aa88e7105a) (w 0xe5c15a87610c6a 0x115c18b8187047a 0x33b40f683d91c2e 0x35340bd8b0d1982)) (q (w 0x1b2c591800502aa 0x16423b8003001a 0x8c021802d003e 0x4c00880190076) (w 0x385a002c003200e 0x342c57182cd0d76 0x2ec45f28ef71846 0x3d144f783f1008a)))) (q (q (q (w 0x1401d801f176e 0x8c001801108ee 0x42f2002c0190026 0x200c5e4820b1492) (w 0xc005800d0b3e 0x1eec90785c70046 0x1400984770412 0x3872008c0270032)) (q (w 0x82c83281fd0cce 0x26c45e90bd0472 0x171c90782090022 0x1400b802708ee) (w 0x64001800d0026 0x305c77b40038046 0x15444b8908f0a2e 0x9c01c84771256))) (q (q (w 0xac4018f5b1bd6 0x6401180030322 0x22fc001c00b001a 0xc4044005902a) (w 0x2408988ea8023 0x6ac5a783f504de 0x2408984c08027 0x4c401401787ea)) (q (w 0x2fc7a140138016 0x7e0018fa08033 0x73a011c00308d1 0x4a6c192859f0862) (w 0x2c40192330976 0x42013c0050b8e 0x3c01380118c6e 0x12ec0e7402b803e))))) (q (q (q (q (w 0x2c82792191006 0x4a6c913402d800a 0x23dc2cc8d730f4e 0x2edc016820907ca) (w 0x142e380030016 0x3c001802b01f6 0x171c8a8400f803e 0xfcc94d88028057)) (q (w 0x14005800f0116 0xa64262833c805b 0x2e440108031822e 0x319c1ea40218b3e) (w 0x17d432c849116b2 0x34450b85cb1722 0x13144bf81cf246e 0x10c41008009021a))) (q (q (w 0x3c64c80050006 0xb401d80212536 0x7c0078003001a 0x13d2010c011000a) (w 0x31fc27281170b0e 0xa4c7d98f510162 0x1b5c36687ed0cb6 0x84001801f2536)) (q (w 0x54007803b000a 0x7c36b8ee8803f 0x1b5c345401f8006 0x7e001801f005b) (w 0x3a00bcf6d002d 0x202a009c0210026 0x312c15c84991452 0x19f42a391851caa)))) (q (q (q (w 0x425c10786cb10c2 0xde001885f0f9e 0x19f42a383171895 0x1b2c100888d09e6) (w 0xc7a8887f1042 0x4a6c0078c99002a 0x1d541a480d08073 0x33c3b081cf0572)) (q (w 0xc5c0868397098a 0x8040aa84f30012 0x326400686cb0862 0x5401b80392536) (w 0x4c007803b02f2 0xc201cc005003e 0xe42cf82931722 0x5e4006803b006e))) (q (q (w 0x54007801f000a 0x80454e40318026 0x4ac00e929b1442 0x3ba42ce88cf06c2) (w 0xc441a888b10ea 0xc00580150026 0x45cc00f8021001e 0x5c40140138006)) (q (w 0x5e0c8800f0016 0x5403180bf1a0d 0x4c0c88005002e 0x9c7d040118022) (w 0x3362009c0110006 0x47e487b84912242 0x63c3378041039e 0x4f42e38c9b03c2)))))) (q (q (q (q (q (w 0x45c0048265192e 0xc24e8005099a 0x124428d8b14802b 0x17c43658bf5196e) (w 0x24291805b0b3e 0x3400a80230b8e 0x1274008800500b2 0x4c00780030076)) (q (w 0x5464c8468802b 0x3c00180130076 0x560118012801f 0x5e00980030059) (w 0x151c4538d9f1b1d 0x31a445988a50192 0x18dc365887b104a 0x3400b868b1486))) (q (q (w 0x4c00a85c70006 0x360028011001e 0x15446558eb11179 0x200c031908f0056) (w 0x542e3800d0322 0x140058011001e 0x140018f66800b 0xa002c33f0007)) (q (w 0x1b64001400b8d9e 0x3e0cb87fe801b 0xa008c2c90005 0xde4001401386e2) (w 0x5e5d08002802b 0xa00ec1590005 0x544001401f82ae 0x8e1a880028043)))) (q (q (q (w 0xa013c1470005 0x534001402b86ae 0xc60a18002805b 0xa01bc3590005) (w 0x1b5400140398db6 0x1061a780028077 0xa021c21b0005 0xd2c0014045842a)) (q (w 0x13e1bd8002809b 0xa028c2290005 0x36e40014053947e 0x15e6fc800280ab) (w 0xa02ccea30005 0x3afc001405b9c9e 0x17e666800280bb 0xa030c3a10005))) (q (q (w 0x6cc001406399f6 0x1a64c4800280cf 0xa036cb9d0005 0x91c0014071971a) (w 0x1d6138800280e7 0xa03bc3a50005 0x21c0014079875e 0x1f6787800280f7)) (q (w 0xa000c0050001 0x34040014005882a 0x21641380028107 0xa043c43f0005) (w 0x37c00140898d32 0x2360b980028117 0x73a001c9fb0005 0x1fc3ff4091a082))))) (q (q (q (q (w 0xcbc0ec807280ff 0x25e18f84ec8127 0x28aa03fc07f1299 0x341b9409b802e) (w 0x2e3c02a90aa814b 0x19a054d1b11e46 0xca403940678bae 0x24c021821f039e)) (q (w 0x42f58664815b 0x40c17084010a4e 0x262c3ee87d301fa 0x1e443c9808f0ed2) (w 0x73a000c4990f36 0x12d427a408f89f2 0x660c880188163 0x23e0218083011d))) (q (q (w 0x17a054c5950151 0xa05ac29b052a 0x2d403c922703c6 0x20540068e148007) (w 0x3af40a08cf880f3 0x10e42208cc8816b 0x2ac420b806501e6 0x2940758ee308da)) (q (w 0xe40228043002e 0xf7c04390250096 0xa94176804b0caa 0x46c40e78055074e) (w 0x29400591c9011a 0x5c2cf804300f2 0x2de897839680cb 0xf346f8821f0e81)))) (q (q (q (w 0x16c43a040b9802e 0x3d8a05fc01721ce 0x29cc32a80bf043e 0xb7a061c043002e) (w 0x1bd477d40c589de 0x3164058a63018a 0x2494062851f1db5 0x105c21683b90852)) (q (w 0xef4327845507f6 0x36dc111874100ba 0x3d405c80c304f6 0x2c01c804b0082) (w 0xf740e78065008a 0x167c23980870086 0x1960528079002e 0x421c7d982431569))) (q (q (w 0x3c6c30f87630fa6 0x19400b9024818b 0x31e1ca80c480cb 0x3d8455240c99e36) (w 0x15423b80a301f2 0x24b48d584fd1006 0xdac40c83cd060e 0x35ca065c0a50b3e)) (q (w 0x20641ad806d018a 0x2941b580550196 0x14c2a389e6818b 0xe445088231126) (w 0x2dc0358aac8197 0x414065831f0e96 0x207c7e9885c816f 0x2dc432887710d6))))))) (q (q (q (q (q (q (w 0x151c53e40b78072 0x210c4288a95103a 0x2062066c83d07a6 0x202c03680cd016e) (w 0xe41ad8055018a 0x1e41b5800b006e 0x2de0068065014a 0x46c402a82a524c5)) (q (w 0x194052807906d6 0x11dc5f680a2818b 0xc6c49691ab00a2 0x430405e40a3814a) (w 0x36473084f50142 0x73c91b8059000e 0x2941b582d31f2a 0x15c07c8b5c8143))) (q (q (w 0x15e53684a300d6 0x1b8c28385e1007d 0x1f4c3cb8e590cc2 0x1d9c29f867d0fba) (w 0x421c7d987610ec6 0x15c13d839b1456 0x3c6c6b9863b063e 0x9ec1a18f1a807f)) (q (w 0x3d84652805705fa 0xfc77440579006 0x440048a3900ae 0xae400580a1039a) (w 0xe4051831b009a 0x2dc0528065018a 0xfe03c800d0b3e 0x3c6c6b980c71dd1)))) (q (q (q (w 0x2c051803f00af 0x2dc06280390b3e 0x287a01fc079001a 0x14fc00040a1863e) (w 0x64e3886d1ba6 0x7444018f61143d 0x48dc730922700d6 0x202c052836b039e)) (q (w 0x22840298aa28147 0x26ac3d98761157e 0x14e08283010e9a 0x200a000c0011015) (w 0x1440e8827b00a6 0x28c00880090762 0x2941ba880b0572 0x32a029c7ff1032))) (q (q (w 0x29b2051c865020a 0xbf403589ab013e 0x27e082831f16ba 0x214440e836f0199) (w 0x27c6b940bd907a 0x14c7748f1b1472 0xae4062803f1016 0x19403c800b016e)) (q (w 0xc0c80e403f801a 0x644098a0d129a 0x3401f8191011a 0xfe01d80790016) (w 0x3af424c85470181 0x14e40586f51412 0x3af4032ca050449 0x1e65dc87231412))))) (q (q (q (q (w 0x14e3fe80531459 0x1ff4516807919f1 0xac01f409f8016 0x28145f084ee816f) (w 0x41439187251122 0x443240c19772 0x304438887710d6 0x13ea000c80b14c6)) (q (w 0x22060c0dd01ca 0x7447480c586ea 0x2dc01f80a5003e 0x9c062401d801a) (w 0x3a1c405809f0062 0x2dc01f8125014a 0x23a400e800d0b3e 0xdd4031401d801a))) (q (q (w 0x19440f401f814a 0x287c391887710d6 0x11dc3a2406582fa 0x2a5440e807b0a8e) (w 0xc5c032884310a2 0x2f1c051407ba156 0x2f4405881900ca 0x34c4405802300f6)) (q (w 0x48b403481d100d6 0x34092922714da 0x2c00f80a506ea 0xfc05b801d1032) (w 0x2a541e98cdc8047 0x202c0008a63108a 0x115c2d8803c8003 0x3d84276403da45e)))) (q (q (q (w 0x20f2032c80b0146 0x210c428881d130a 0x11dc01e806b00ca 0x46c449680690002) (w 0x7c005802304f6 0xfc09283751032 0x167c05280b7003a 0x2bc6304001801a)) (q (w 0x16c4064801f811a 0xc453692270182 0x2a92011c0a5245a 0xc5c2d886f51e0e) (w 0x154855801f0372 0x2064913836b011a 0x28451c401f94da 0x8c405801f1e36))) (q (q (w 0x1ac40c832d1ae6 0x489c536922d03a2 0x7405b803f014a 0xe4000800d0b3e) (w 0x25c6b9401f8016 0x48bc78d806b1032 0xc4013800903ce 0x9ec8d88a3900ae)) (q (w 0x401c800b003e 0x494052801d001a 0x2fda000c0b7007e 0x203c0c981710222) (w 0x1a43fe800f145a 0x2941ba800d0322 0x3e01f8001016e 0xdd4007806922d9)))))) (q (q (q (q (q (w 0x405b803f014a 0x2532007c00d11d2 0x34046401d8032 0x23fc018922c803f) (w 0x7c00c801d141a 0xfc0008191001e 0x3d7a000c03b016e 0x4a6c7a383092252)) (q (w 0x3e052800100c2 0x147c76d80e11181 0x24341dc842923a6 0x1d843b284170ef6) (w 0x36dc327839b08aa 0x12c00e80c304f6 0x397418b84b30072 0x941d1833701f2))) (q (q (w 0x17c2df807d077a 0x2e442db8ead18e2 0x5c02180450b3e 0x2c94d802f0036) (w 0x660528001001e 0x2a54327864b1221 0xc5c0308a470b6e 0x33c1d1801d01f2)) (q (w 0x1ac40c827b11fe 0x6477e922700ee 0x2c94d802f0036 0xec0528001001e) (w 0x3e05d8cc88003 0x4435f86c505ea 0x47c09f82ee8033 0x4405f801905da)))) (q (q (q (w 0xbec0e780412472 0x401c80b90086 0x6600b859f014a 0xbdc074869d095d) (w 0x2d4516401d8022 0x1ac10f85bd077a 0xe405c880b0032 0x23a405280170b3e)) (q (w 0x5c4744019802e 0x6600c8086803f 0x76077811f0039 0x1154220840b082d) (w 0x66408f80b301d2 0x44077801d0662 0x1e200ec0410072 0x3af4011c87d0252))) (q (q (w 0xe4012c80b19f2 0x11400e80170ffe 0xbec0e780870016 0x20400b859f0086) (w 0x29400c8db70002 0x11cc4744019803e 0x7600b859f014a 0x459200fc0350001)) (q (w 0x3c6c0ce809b00de 0x23c00f80850ffe 0x7404380190322 0x5c2cf82fb039e) (w 0xac02180a50002 0x6608d8846802f 0x73c12280950011 0x5c030815d00b6))))) (q (q (q (q (w 0x340c079401d814a 0x16c415d8939008e 0x2b6417186bf0d82 0x328c0ae806d006e) (w 0x7e04a922f00c2 0x2b6435f896d0d81 0x4c198809d006e 0x277a009d22f0106)) (q (w 0xbc440784db09fa 0x8c16f402786b6 0xb9c26d84fd1006 0x1ffc0518027006e) (w 0x202c006857114c6 0x2c3474840238d3a 0xee434e802312a2 0x7c00982b70052))) (q (q (w 0x14404a827b245e 0x12dc00e81cd0012 0x2c030815d0032 0xe400b80a50002) (w 0x1647ca8b7c8027 0x26e40e7804f006e 0x16b4180401d879a 0x7440358cf9116e)) (q (w 0x2d200fd22714da 0x1ac75385bd077a 0x9340ba8e2d1bfe 0xae40338a2d003e) (w 0x167c0ae806d006e 0x28b200fc80b001a 0xc043a8870d0c7a 0x489c53681d100d6)))) (q (q (q (w 0x35ec37a8175049a 0xae406c801f1006 0x328c0e7806d006e 0x202c006859f02ba) (w 0x5c0528001003a 0x1e00980070072 0x3af443e91230f35 0x1ac516880f0afa)) (q (w 0x20453184fd003b 0x40058427060e 0x94516401f814a 0x2c003800d003e) (w 0x298c00e40078072 0x400584270102 0x1b0427e800f014a 0x5417882eb05e6))) (q (q (w 0x1c008800d006e 0xe400b80010026 0x3e0348007a30e 0x3c0298d310031) (w 0x294005800d00c6 0x1e8c38007024a 0x79c91780611c15 0x19c2eb8090801f)) (q (w 0xf242fc8b788023 0x23a4000801100fe 0x5c0078007001a 0x20c01a4011814a) (w 0x4447480010322 0x29400b800f000e 0x48b2003c03b001a 0x30f40d1805901ba)))))))) (q (q (q (w 0x413c7308cb7169a 0x1c40e791f921ee 0x2c01d859f090a 0x4192007c0a5001a) (w 0xb7a008c2e905c6 0x26423b880b1b32 0x29c87a401387d6 0x298c51589df1472)) (q (w 0xcc78d82df1fb6 0xdc09280690026 0x11ac47f84fd0022 0x3e5c53980a904f6) (w 0xef40f3800f039a 0xe46ab805d090a 0xec2e3800d0b3e 0x294000800b000e))) (w 0xf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16644292654),(1,824257149509181486),(2,1040432129304059950),(3,12215107630),(6,235),(13,1581239),(16,10671579275),(22,10671579283),(23,1499200),(24,10537361555),(27,103366039781530),(28,219),(29,114),(33,11611234350),(38,1548467),(44,6936795525814429106327),(54,12684951709),(55,136904298438801),(57,136901547188390),(58,136901480046743),(62,1049439330035351702),(68,14429708334),(69,8523359626942741372974),(73,136901479964718),(82,230),(85,8523413676186322133038),(86,1121496924005982254),(88,39881403955515444868672365462918660211),(290,103915459821614),(316,113809252540462),(319,932332544376094766),(341,833264898251276334),(472,932338592495321134),(579,1040424983082360878),(619,56826155070416369027793036),(630,19647110820264355939172366),(719,15705333875),(1140,16108044494),(1259,131955221053470),(1302,131957100101662),(1315,19647110820264355939139598),(1355,113810124955694),(1592,127008761258150),(1631,10403111055),(1877,86871082803233),(1878,1040455772025577518),(1918,1040432130646196270),(2057,1916975),(2061,123158188507169),(2066,1917134),(2089,8523413693231168536719),(2092,1085466478122434606),(2230,105563720744993),(2323,96768433111086),(2329,1044962122311065646),(2381,127005875298350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2481268 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x135c1ea80b1037d 0xc02683b1049a 0x6c002831500fa 0x1aec6388ead0156) (w 0x342cf92330072 0xaac056803b244e 0x494d80730652 0xda001c007014a)) (q (w 0x24c001807500da 0x1cc19482ab015a 0x1c05280012536 0x141d888e88007) (w 0x45b45168a4701f2 0xbc00d800d0006 0x489c13d806b062e 0x1cc19482ab015a))) (q (q (w 0x1c052929b0002 0x13b413c89d68007 0x1bc755400b80d6 0x6c018800b2036) (w 0x489c13d8317005e 0xaac0018125015a 0x4a6c00080730652 0x56a005c0a5000e)) (q (w 0x2c65f80050072 0xca415580030092 0x1c94d800100e6 0x2b49139059014a) (w 0x24c03983290556 0x29400080072536 0x9fc12280588003 0x121c0044003952e)))) (q (q (w 0xb401080a50086 0x3481240058002 0x22c02181cd0006 0x29404580050112) (w 0xe01d80010112 0x3454b859f20a5 0x22404580431dfa 0x294001929b0002)) (w 0x3480940018076 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h12 h55 h59 h61 h76 h95 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2481268 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3922 u12 12) u76 76),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z999 82),Z1872,Z2745⟩,⟨⟨Z329,Z4056,Z329,Z329⟩,Z1190,Z2053,Z2969⟩,⟨Z529,(R (R Z1367 u31 31) u59 59),Z2228,Z3323⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,(R (R Z2460 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,(R u34 Z1917 34),(R Z2804 u114 114)⟩,⟨⟨Z348,Z4078,Z348,Z348⟩,Z1217,Z2094,(R Z3013 u114 114)⟩,⟨(R Z562 u76 76),Z1403,(R Z2274 u76 76),Z3460⟩,⟨Z792,Z1646,Z2594,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3970,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),(R u55 Z1964 55),(R u55 Z2863 55)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R Z1259 u17 17),(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),Z2333,Z3525⟩,⟨(R Z829 u76 76),Z1764,Z2655,Z3858⟩⟩,⟨⟨⟨Z288,Z4033,Z288,Z288⟩,(R u55 Z1139 55),Z2019,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3196⟩,⟨Z669,Z1503,Z2368,Z3614⟩,⟨Z952,(R u34 Z1811 34),(R u55 Z2701 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3928 u12 12) u76 76),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1010 82),Z1882,Z2762⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,Z1197,Z2057,Z2978⟩,⟨(R Z533 u12 12),Z1381,Z2240,Z3328⟩,⟨(R (R Z773 u95 95) u111 111),Z1546,(R (R Z2482 u111 111) u128 128),Z3737⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R Z1070 u81 81),(R u98 Z1936 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z383,Z4108,Z383,Z383⟩,Z1224,Z2102,Z3071⟩,⟨Z622,Z1424,(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨Z806,(R (R Z1655 u95 95) u128 128),(R u55 Z2601 55),Z3816⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3976,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z1985,Z2897⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1267,(R u98 Z2148 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z653,Z1478,Z2341,Z3561⟩,⟨(R u82 Z906 82),Z1779,Z2679,Z3863⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4039,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1156,Z2031,(R u125 Z2945 125)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨Z701,Z1510,Z2374,Z3619⟩,⟨Z963,(R u98 Z1828 98),Z2710,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3934 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1894,Z2782⟩,⟨⟨Z340,Z4068,Z340,Z340⟩,Z1205,Z2062,Z2992⟩,⟨Z554,(R Z1391 u123 123),Z2255,Z3341⟩,⟨Z777,Z1606,(R Z2487 u128 128),Z3758⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z1076,(R u98 Z1943 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z389,Z4112,Z389,Z389⟩,Z1228,(R Z2112 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨Z632,Z1433,(R u125 Z2310 125),Z3493⟩,⟨Z813,(R u34 Z1719 34),Z2630,Z3833⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1282 u81 81),(R u98 Z2157 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z658,(R u125 Z1483 125),Z2357,Z3578⟩,⟨Z917,Z1791,Z2690,Z3873⟩⟩,⟨⟨⟨Z308,Z4045,Z308,Z308⟩,(R Z1176 u95 95),Z2042,(R u125 Z2955 125)⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,(R u82 Z1331 82),Z2211,(R u125 Z3211 125)⟩,⟨Z720,Z1527,Z2378,Z3639⟩,⟨Z970,(R u98 Z1838 98),(R u125 Z2731 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3938 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1046 u17 17),(R u34 Z1906 34),Z2795⟩,⟨⟨Z344,Z4074,Z344,Z344⟩,Z1213,Z2076,Z3003⟩,⟨Z558,Z1395,Z2270,Z3427⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),Z2525,Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3964,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R u55 Z2829 55)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,Z1235,Z2117,Z3113⟩,⟨Z638,(R Z1444 u76 76),Z2329,Z3505⟩,⟨Z823,(R u98 Z1739 98),(R Z2643 u119 119),Z3841⟩⟩,⟨⟨⟨Z276,Z4028,Z276,Z276⟩,Z1129,(R (R Z2010 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R u98 Z2163 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z664,(R Z1494 u95 95),Z2362,Z3593⟩,⟨Z948,(R Z1796 u97 97),(R Z2696 u114 114),Z3878⟩⟩,⟨⟨⟨Z315,Z4050,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R Z2962 u123 123)⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,Z1341,(R (R Z2221 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨Z724,Z1532,Z2446,Z3670⟩,⟨(R u18 Z981 18),Z1850,(R u125 Z2735 125),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3923 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R Z1875 u33 33),(R u125 Z2746 125)⟩,⟨⟨Z330,Z4059,Z330,Z330⟩,Z1191,Z2054,Z2971⟩,⟨Z530,Z1369,Z2229,Z3324⟩,⟨Z751,Z1541,Z2472,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R u34 Z1918 34),(R Z2805 u114 114)⟩,⟨⟨Z349,Z4103,Z349,Z349⟩,Z1218,Z2096,(R Z3015 u114 114)⟩,⟨(R Z563 u76 76),Z1407,(R Z2275 u76 76),Z3462⟩,⟨Z793,Z1649,(R u55 Z2595 55),Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3971,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R u55 Z1968 55),(R u55 Z2865 55)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,Z1262,(R u34 Z2132 34),(R Z3121 u123 123)⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),Z2335,Z3546⟩,⟨(R u18 Z890 18),(R Z1769 u33 33),Z2656,Z3859⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,(R u55 Z1142 55),Z2020,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R Z2192 u47 47),(R (R Z3198 u61 61) u64 64)⟩,⟨Z670,Z1504,Z2369,Z3615⟩,⟨Z960,(R u34 Z1813 34),(R u55 Z2703 55),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3929 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z1888,Z2773⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1199,Z2059,(R Z2989 u50 50)⟩,⟨(R Z536 u12 12),(R Z1388 u95 95),Z2250,Z3333⟩,⟨(R (R Z774 u95 95) u111 111),Z1547,(R (R Z2484 u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,(R Z1071 u81 81),(R u98 Z1937 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z384,Z4109,Z384,Z384⟩,Z1225,Z2103,Z3087⟩,⟨Z628,Z1425,(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨Z807,(R (R Z1656 u95 95) u128 128),(R u55 Z2606 55),Z3817⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3977,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z1988,Z2898⟩,⟨⟨(R u1 Z415 1),Z4129,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1273,(R u98 Z2151 98),(R u127 (R u125 Z3152 125) 127)⟩,⟨Z654,(R u125 Z1480 125),Z2343,Z3572⟩,⟨(R u82 Z907 82),Z1780,Z2680,Z3864⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,Z1158,Z2039,Z2946⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u82 Z1325 82),Z2198,(R u125 Z3208 125)⟩,⟨Z705,Z1513,Z2375,Z3620⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),(R u55 Z2712 55),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3935 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R Z1900 u97 97),Z2783⟩,⟨⟨Z341,Z4069,Z341,Z341⟩,Z1210,Z2063,Z2994⟩,⟨Z555,(R (R Z1392 u95 95) u123 123),Z2257,Z3385⟩,⟨Z779,Z1617,Z2488,Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3958,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),(R u98 Z1944 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z395,Z4113,Z395,Z395⟩,Z1229,(R Z2114 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨Z633,Z1438,Z2320,Z3495⟩,⟨Z817,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3835⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R Z2007 u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4135,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1285 u81 81),(R u98 Z2158 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z659,(R u125 Z1491 125),Z2358,Z3579⟩,⟨Z922,Z1792,Z2691,Z3874⟩⟩,⟨⟨⟨Z309,Z4046,Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),Z2043,(R u125 Z2956 125)⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),(R u125 Z3212 125)⟩,⟨Z721,Z1528,Z2379,Z3641⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2732,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3939 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z1910 34),Z2799⟩,⟨⟨Z345,Z4075,Z345,Z345⟩,Z1214,Z2080,Z3004⟩,⟨(R Z559 u76 76),Z1398,(R Z2271 u76 76),Z3452⟩,⟨Z786,(R (R Z1631 u31 31) u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3965,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z1955,Z2859⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,Z1236,(R u34 Z2122 34),Z3117⟩,⟨Z645,(R Z1445 u76 76),Z2330,Z3506⟩,⟨(R Z824 u76 76),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨Z277,Z4029,Z277,Z277⟩,Z1130,Z2011,Z2912⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1297 18),Z2166,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z666,Z1500,Z2363,Z3595⟩,⟨Z949,(R u34 Z1800 34),(R Z2697 u114 114),Z3879⟩⟩,⟨⟨⟨Z320,Z4053,Z320,Z320⟩,Z1182,Z2047,Z2965⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨(R (R Z747 u31 31) u47 47),Z1534,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨(R u18 Z983 18),Z1852,Z2736,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3924 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),Z1880,(R Z2749 u119 119)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,Z1192,Z2055,Z2972⟩,⟨Z531,Z1370,Z2231,Z3325⟩,⟨Z752,Z1542,Z2476,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R u34 Z1922 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z352,Z4104,Z352,Z352⟩,Z1222,Z2097,(R Z3016 u114 114)⟩,⟨Z618,Z1412,Z2276,Z3463⟩,⟨Z797,(R Z1653 u95 95),Z2598,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3972,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),(R u55 Z1970 55),(R u55 Z2866 55)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1264,(R u34 Z2137 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),Z2337,Z3553⟩,⟨(R u18 Z891 18),Z1777,(R Z2670 u50 50),Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4035,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1145 55),Z2026,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨Z694,Z1507,Z2370,Z3616⟩,⟨Z961,(R u98 Z1826 98),(R u55 Z2704 55),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3930 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z1892,(R Z2776 u50 50)⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,Z1200,Z2060,(R Z2990 u50 50)⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),Z2252,Z3337⟩,⟨(R (R Z775 u95 95) u111 111),Z1548,(R (R Z2485 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3955,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1072 u81 81),(R u98 Z1938 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z387,Z4110,Z387,Z387⟩,Z1226,Z2106,(R (R Z3092 u59 59) u64 64)⟩,⟨Z630,Z1427,(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨Z811,(R (R Z1657 u95 95) u128 128),Z2623,Z3820⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3978,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),Z1991,Z2901⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R u98 Z2152 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z656,Z1481,Z2345,Z3574⟩,⟨(R u82 Z910 82),Z1789,Z2681,Z3866⟩⟩,⟨⟨⟨Z302,Z4041,Z302,Z302⟩,Z1161,Z2040,Z2947⟩,⟨⟨(R (R Z483 u2 2) u12 12),Z4160,(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,(R u82 Z1328 82),Z2200,(R u125 Z3209 125)⟩,⟨Z718,Z1515,Z2376,Z3632⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R u55 Z2713 55),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3936 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R Z1901 u97 97),Z2793⟩,⟨⟨Z342,Z4070,Z342,Z342⟩,Z1211,Z2064,Z2995⟩,⟨Z556,(R (R Z1393 u95 95) u123 123),Z2261,Z3417⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),Z2499,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3959,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z398,Z4114,Z398,Z398⟩,Z1231,(R Z2115 u97 97),Z3111⟩,⟨Z634,(R Z1441 u76 76),(R u125 Z2322 125),Z3496⟩,⟨Z818,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨Z244,Z4022,Z244,Z244⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1286 u81 81),(R u98 Z2160 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z660,(R u125 Z1492 125),Z2359,Z3589⟩,⟨Z934,(R Z1794 u97 97),Z2692,Z3875⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),Z2044,(R u125 Z2957 125)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4164,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3220⟩,⟨Z722,Z1529,Z2380,Z3651⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),Z2733,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u34 Z1911 34),(R Z2801 u114 114)⟩,⟨⟨Z346,Z4076,Z346,Z346⟩,Z1215,Z2091,Z3007⟩,⟨(R Z560 u76 76),Z1399,(R Z2272 u76 76),Z3456⟩,⟨Z787,Z1643,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3966,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z1958,(R u55 Z2860 55)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,Z1248,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z646,(R Z1446 u76 76),Z2331,Z3521⟩,⟨(R Z825 u76 76),Z1746,(R (R Z2646 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨Z281,Z4030,Z281,Z281⟩,(R u55 Z1133 55),Z2013,Z2922⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),Z2170,(R u125 Z3175 125)⟩,⟨Z667,Z1501,Z2364,Z3596⟩,⟨Z950,(R u34 Z1801 34),(R Z2699 u114 114),Z3881⟩⟩,⟨⟨⟨Z323,Z4054,Z323,Z323⟩,Z1184,Z2051,Z2966⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),Z2223,Z3318⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R (R Z2458 u47 47) u64 64),Z3718⟩,⟨(R u82 Z997 82),Z1866,(R u125 Z2743 125),(R (R Z3918 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3925 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1881,Z2753⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,Z1196,Z2056,Z2977⟩,⟨Z532,Z1375,Z2235,Z3327⟩,⟨Z755,Z1545,Z2479,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,(R u98 Z1932 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z353,Z4105,Z353,Z353⟩,Z1223,Z2100,(R Z3017 u114 114)⟩,⟨Z621,Z1421,(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨Z805,(R (R Z1654 u95 95) u128 128),(R u55 Z2600 55),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3975,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),(R u55 Z1974 55),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),Z2339,Z3559⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1778,Z2678,Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4038,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1148 55),Z2029,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨Z695,Z1509,Z2371,Z3618⟩,⟨Z962,(R u98 Z1827 98),Z2706,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3931 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,Z1893,Z2781⟩,⟨⟨Z336,Z4067,Z336,Z336⟩,Z1202,Z2061,(R Z2991 u50 50)⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),Z2254,Z3339⟩,⟨(R (R Z776 u95 95) u111 111),Z1551,(R (R Z2486 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3956,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1074 u81 81),(R u98 Z1942 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z388,Z4111,Z388,Z388⟩,Z1227,(R Z2111 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨Z631,Z1429,Z2307,Z3491⟩,⟨Z812,(R Z1658 u128 128),Z2624,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3979,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z1997,Z2904⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,(R u98 Z2154 98),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z657,(R u125 Z1482 125),Z2356,Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1790,Z2682,Z3868⟩⟩,⟨⟨⟨Z305,Z4044,Z305,Z305⟩,Z1167,Z2041,Z2948⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,(R u82 Z1329 82),Z2205,(R u125 Z3210 125)⟩,⟨Z719,Z1516,Z2377,Z3633⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),(R u55 Z2716 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3937 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,(R Z1903 u97 97),Z2794⟩,⟨⟨Z343,Z4073,Z343,Z343⟩,Z1212,Z2067,Z3001⟩,⟨Z557,Z1394,Z2266,Z3422⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3960,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1082 18),(R u98 Z1949 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z399,Z4115,Z399,Z399⟩,Z1234,(R Z2116 u97 97),Z3112⟩,⟨Z637,(R Z1443 u76 76),(R Z2324 u111 111),Z3498⟩,⟨Z819,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨Z262,Z4025,Z262,Z262⟩,Z1126,(R (R Z2009 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u98 Z2161 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z663,(R u125 Z1493 125),Z2361,Z3591⟩,⟨(R Z940 u17 17),(R Z1795 u97 97),(R Z2695 u114 114),Z3876⟩⟩,⟨⟨⟨Z314,Z4049,Z314,Z314⟩,(R (R Z1180 u95 95) u119 119),Z2045,Z2958⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4165,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1337,(R Z2220 u123 123),Z3221⟩,⟨Z723,Z1530,Z2435,Z3661⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R u125 Z2734 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R u34 Z1916 34),(R Z2802 u114 114)⟩,⟨⟨Z347,Z4077,Z347,Z347⟩,Z1216,Z2093,(R Z3012 u114 114)⟩,⟨(R Z561 u76 76),Z1401,(R Z2273 u76 76),Z3458⟩,⟨Z791,Z1644,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3767⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3969,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R u55 Z1961 55),(R u55 Z2862 55)⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R Z1256 u17 17),(R u34 Z2126 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z647,Z1447,Z2332,Z3524⟩,⟨(R Z828 u76 76),Z1763,Z2647,Z3854⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,(R u55 Z1136 55),Z2016,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1302 18),Z2174,Z3177⟩,⟨Z668,Z1502,Z2367,Z3613⟩,⟨Z951,(R u34 Z1810 34),Z2700,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z328,Z4055,Z328,Z328⟩,Z1187,Z2052,Z2968⟩,⟨Z528,(R (R Z1366 u31 31) u59 59),Z2224,Z3321⟩,⟨(R (R Z749 u31 31) u47 47),Z1539,(R (R Z2459 u47 47) u64 64),Z3719⟩,⟨(R u82 Z998 82),Z1867,(R u125 Z2744 125),(R (R Z3919 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
