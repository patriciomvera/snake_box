import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899417102) (lf 53332287332377) (lf 3506553)) (node (lf 113810124972175) (lf 31339772698647) (lf 7315742819) (lf 105563719991326)) (node (lf 10671579283) (lf 1499311) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 88859811084653856798556166) (lf 128656686538890) (lf 3506487) (lf 16241279077))) (node (node (lf 4764852231) (lf 62125695688721) (lf 193520556703776) (lf 9664225296)) (node (lf 7674638256168252850312) (lf 35737953558553) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 10671579279) (lf 811075) (lf 3162371) (lf 117660629778496)) (node (lf 3288670217) (lf 113813011087502) (lf 3342667) (lf 3288670217))) (node (node (lf 1812062219) (lf 32439284441139) (lf 1892455) (lf 12885426200)) (node (lf 17044108140563) (lf 4094124083) (lf 132506990739632) (lf 15704809578)) (node (lf 53328528777233) (lf 118210990497927) (lf 3490073) (lf 16241279043)) (node (lf 129204361732267) (lf 1728595) (lf 3440993) (lf 129204361732267))) (node (node (lf 25840603766799) (lf 1482805) (lf 66528037642281) (lf 12885426204)) (node (lf 118209782210711) (lf 35738221977629) (lf 134156727763122) (lf 126455514972206)) (node (lf 1384611) (lf 15638012103) (lf 3162407) (lf 131955757547606)) (node (lf 7315267629) (lf 1540279456911474710) (lf 3359083) (lf 7315267629)))) (node (node (node (lf 9518817198302440800262) (lf 11879702695) (lf 66526963769369) (lf 3219847)) (node (lf 113810124955783) (lf 1396146124410372118) (lf 13355929156955920744490) (lf 10603986974)) (node (lf 12550627467) (lf 1581121) (lf 136905573990584) (lf 113262180548666)) (node (lf 127004935774343) (lf 12249124497688531386380) (lf 3350935) (lf 128658296356966))) (node (node (lf 10134560903) (lf 62126769446953) (lf 133606435250403) (lf 126453501706256)) (node (lf 3422724115) (lf 66524816023605) (lf 16175177901) (lf 548899)) (node (lf 18144022470681) (lf 1867976) (lf 3285391) (lf 126456722931776)) (node (lf 12416524455) (lf 53331750412361) (lf 3457359) (lf 12416524455))) (node (node (lf 11476770955) (lf 63225610002451) (lf 1612345848116068390) (lf 786456)) (node (lf 47830836387863) (lf 3959840795) (lf 7852679267) (lf 16241680498)) (node (lf 53330676293657) (lf 127007486173319) (lf 3359007) (lf 13825253454)) (node (lf 129205167055019) (lf 16309215443) (lf 3539297) (lf 129205167055019))) (node (node (lf 43432789794827) (lf 4094107701) (lf 132506789404873) (lf 786460)) (node (lf 963870386419851410) (lf 12685107381) (lf 66528306159669) (lf 136351119769646)) (node (lf 1482921) (lf 15638143177) (lf 3359023) (lf 1876064)) (node (lf 11611234445) (lf 118761685926086) (lf 3375473) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 16644776136) (lf 3383707)) (node (lf 7600842263877932630150) (lf 12282388631) (lf 129207851638955) (lf 128653464518686)) (node (lf 10478020867438799962132) (lf 1441187618913386528) (lf 942139) (lf 15369453626)) (node (lf 6715398561535624495238) (lf 1504246261309063182) (lf 3506497) (lf 131957099724906))) (node (node (lf 13355835527) (lf 132504104607917) (lf 827491) (lf 136349106503696)) (node (lf 5570453523) (lf 94300641405253634983526424) (lf 62129454063665) (lf 14362001443)) (node (lf 35736342749209) (lf 56630151012359) (lf 3449251) (lf 136352327729216)) (node (lf 15637815465) (lf 62128917192781) (lf 3359063) (lf 15637815465))) (node (node (lf 13624270987) (lf 133603213615283) (lf 127558852821190) (lf 15704342552)) (node (lf 47832446984211) (lf 12550824107) (lf 7718330419) (lf 102266258800686)) (node (lf 352291) (lf 1035945575462789254) (lf 3490079) (lf 131955220676686)) (node (lf 8633913991695816810658) (lf 133055269986450) (lf 3342691) (lf 8633913991695816810658))) (node (node (lf 43433863536647) (lf 7852236853) (lf 136905372803273) (lf 16107044892)) (node (lf 84628054252200188107210760) (lf 864795044787683500) (lf 16443662517) (lf 113261912113206)) (node (lf 1876149) (lf 1663051) (lf 3522863) (lf 16241279072)) (node (lf 15906250925) (lf 118211594469526) (lf 3539313) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 14161633435) (lf 95667175669776)) (node (lf 6493974569610265067656) (lf 1515577) (lf 1062978719843958954) (lf 11677319203)) (node (lf 1288047087694594070) (lf 106115557171377) (lf 16443613373) (lf 133053390143546)) (node (lf 1384489) (lf 114363102478534) (lf 3293509) (lf 136355548954736))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 1876195) (lf 1335320)) (node (lf 12013756563) (lf 136902151184565) (lf 1657386792259289136) (lf 1876131)) (node (lf 53330676293663) (lf 118211393167559) (lf 3326217) (lf 827459)) (node (lf 32438747504683) (lf 132505178595473) (lf 3539287) (lf 32438747504683))) (node (node (lf 42333143932939) (lf 133602945163411) (lf 127008761233574) (lf 10603446300)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 134706483716275) (lf 117659421818926)) (node (lf 1400995) (lf 7047094345) (lf 3227941) (lf 14362124374)) (node (lf 3288703019) (lf 7852433429) (lf 3506535) (lf 3288703019))) (node (node (lf 87420906365063) (lf 12685090997) (lf 8855486620552901755048) (lf 10940039198)) (node (lf 32437673631771) (lf 1581215) (lf 66527500640313) (lf 15369420854)) (node (lf 56628003282983) (lf 15772278987) (lf 3326259) (lf 15704342629)) (node (lf 1433647) (lf 53332287348761) (lf 3252619) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 1360113478899384334) (lf 66526426865689) (lf 3539321)) (node (lf 113811198713999) (lf 1396146674501828646) (lf 7315742795) (lf 10603749406)) (node (lf 10671579275) (lf 1499295) (lf 136905641238713) (lf 136351656640566)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 3522871) (lf 16242221170))) (node (node (lf 2617434119) (lf 35737416605713) (lf 1585320401054597152) (lf 113259361976336)) (node (lf 7674638256168252833928) (lf 66524816023607) (lf 16175177963) (lf 12483584058)) (node (lf 10671546511) (lf 696397) (lf 3187075) (lf 12885688384)) (node (lf 7046832169) (lf 1712209) (lf 3391821) (lf 7046832169))) (node (node (lf 2885804043) (lf 63225610018867) (lf 57731273252903) (lf 548888)) (node (lf 47830433718291) (lf 4094124075) (lf 132506990543024) (lf 16107044899)) (node (lf 53330676293661) (lf 127007083520135) (lf 3522841) (lf 16643981379)) (node (lf 102815948431499) (lf 47834460741651) (lf 3473761) (lf 102815948431499))) (node (node (lf 43432789811215) (lf 3825639475) (lf 108807456308923179341512744) (lf 548892)) (node (lf 118209782145159) (lf 35738221912093) (lf 133605831098546) (lf 128654538260526)) (node (lf 1417379) (lf 13490512009) (lf 3211559) (lf 133055269191766)) (node (lf 7315365933) (lf 1540279456911376406) (lf 3244397) (lf 7315365933)))) (node (node (node (lf 1138823) (lf 11745452199) (lf 136903762043081) (lf 3244411)) (node (lf 113811198697607) (lf 12416639155) (lf 130307900334283) (lf 10604027934)) (node (lf 837756402512576650) (lf 35738222010417) (lf 136904768684216) (lf 117660227125306)) (node (lf 127005875364007) (lf 1695823) (lf 3375425) (lf 131956831289446))) (node (node (lf 11208302727) (lf 62126769446929) (lf 1053968771944571042) (lf 128652524994576)) (node (lf 1812127763) (lf 66524816023593) (lf 1080994218402152620) (lf 1335363)) (node (lf 18144022470673) (lf 1630279) (lf 3293443) (lf 128655746220096)) (node (lf 15637749927) (lf 62128917192783) (lf 3490127) (lf 15637749927))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 1612345298024710182) (lf 827416)) (node (lf 47832447000599) (lf 3959775259) (lf 7852679251) (lf 16643981347)) (node (lf 53330676293649) (lf 127008023044231) (lf 3408159) (lf 15369617486)) (node (lf 129204361715851) (lf 14430134419) (lf 3162467) (lf 129204361715851))) (node (node (lf 43433863536651) (lf 3825639445) (lf 132506789404841) (lf 1875996)) (node (lf 963870385950048390) (lf 12685107373) (lf 13724904574675183108148) (lf 102266795671606)) (node (lf 1876137) (lf 14564270217) (lf 3440943) (lf 15435874400)) (node (lf 15906218155) (lf 972895731106496662) (lf 3457393) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 1450033) (lf 1728715) (lf 9663873040)) (node (lf 7600842271574514024582) (lf 100617327796375) (lf 129758144512202) (lf 131951999451166)) (node (lf 10478020867438799962124) (lf 1441187618644951072) (lf 876603) (lf 126456320278586)) (node (lf 8486322024707362447522) (lf 1504246261309030414) (lf 3522881) (lf 133056611369066))) (node (node (lf 11208417415) (lf 132503030833297) (lf 860261) (lf 229400)) (node (lf 10403111059) (lf 136901614297269) (lf 1657386792527921232) (lf 14362632278)) (node (lf 53328528793625) (lf 56630687883271) (lf 3482023) (lf 13825065027)) (node (lf 12416524425) (lf 62128917192721) (lf 3424599) (lf 12416524425))) (node (node (lf 11476885643) (lf 133602810945683) (lf 127558852821158) (lf 16107044888)) (node (lf 30238650327047) (lf 12550824091) (lf 7718199347) (lf 105564793733166)) (node (lf 417827) (lf 1646665) (lf 3522847) (lf 133054732320846)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3359079) (lf 8633859947400709554314))) (node (node (lf 43433863667727) (lf 12416622771) (lf 136905372803241) (lf 16241279004)) (node (lf 1269787) (lf 1581243) (lf 16712114357) (lf 117659958689846)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 3162419) (lf 16643981408)) (node (lf 12684992653) (lf 1777753) (lf 3277173) (lf 12684992653)))) (node (node (node (lf 1006706695) (lf 62125695688745) (lf 14094516378) (lf 100065222246416)) (node (lf 7674566190327676371080) (lf 35737953558581) (lf 129207784521898) (lf 11678277678)) (node (lf 1288047087694594062) (lf 581699) (lf 2007229) (lf 136351925076026)) (node (lf 3288670247) (lf 936862535504150670) (lf 3342661) (lf 136355683172466))) (node (node (lf 9740205152083657170950) (lf 7084346957107568115856) (lf 1908965) (lf 11677319192)) (node (lf 14161240211) (lf 136902151184553) (lf 132507057856721) (lf 15435874339)) (node (lf 35736342732825) (lf 127007486189767) (lf 3522833) (lf 15435874371)) (node (lf 32438747488267) (lf 132505178546321) (lf 3318163) (lf 32438747488267))) (node (node (lf 11543879818) (lf 133603213598867) (lf 1908841) (lf 11677319196)) (node (lf 118208171532435) (lf 35738222026805) (lf 133605898215603) (lf 11677728814)) (node (lf 1466531) (lf 7047159881) (lf 3260709) (lf 15369683030)) (node (lf 4094009387) (lf 1761367) (lf 3539303) (lf 4094009387))) (node (node (lf 96216999387271) (lf 16443187381) (lf 9150634525732254580904) (lf 95668115193886)) (node (lf 32437673615379) (lf 1532087) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 56628540203047) (lf 13893197963) (lf 3359031) (lf 15705350250)) (node (lf 26941189316623) (lf 66526426882121) (lf 3375481) (lf 26941189316623))))) (node (node (node (node (lf 155659) (lf 1360112928808026126) (lf 66526963769417) (lf 3162491)) (node (lf 113810124955787) (lf 1396146674501828630) (lf 7315742763) (lf 113260301500446)) (node (lf 12550660251) (lf 1433759) (lf 136905574121688) (lf 105565599039546)) (node (lf 127005338443943) (lf 7315529805) (lf 3211577) (lf 16643981413))) (node (node (lf 4764917767) (lf 62126769446957) (lf 1859683) (lf 117657408552976)) (node (lf 1204243) (lf 66524279136297) (lf 132507057873069) (lf 12885426211)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 3227907) (lf 12885729344)) (node (lf 7046897705) (lf 53331750412365) (lf 3359055) (lf 7046897705))) (node (node (lf 5033287691) (lf 32439284424723) (lf 1612345848116297798) (lf 13825064984)) (node (lf 17044108140551) (lf 4094124059) (lf 132506722107568) (lf 16107462768)) (node (lf 35736342700049) (lf 127008023109831) (lf 3244315) (lf 117661569302606)) (node (lf 129205167038635) (lf 63227757748243) (lf 3490145) (lf 129205167038635))) (node (node (lf 43433863553039) (lf 4094074931) (lf 108807751456828358694338600) (lf 13825064988)) (node (lf 819742003734659206) (lf 11658617006051033448476) (lf 2007157) (lf 131953073193006)) (node (lf 1482915) (lf 14564335817) (lf 3309863) (lf 136353804124246)) (node (lf 11879686315) (lf 1540278906820018198) (lf 3342701) (lf 11879686315)))) (node (node (node (lf 1204359) (lf 96218744414351) (lf 14564376776) (lf 3342715)) (node (lf 113811198828687) (lf 101717107957911) (lf 130307900334251) (lf 15369224222)) (node (lf 33537051025429) (lf 1441187618913452080) (lf 1121530463204868280) (lf 12483035194)) (node (lf 127005338427527) (lf 44535523106831) (lf 3440961) (lf 133056342933606))) (node (node (lf 10134610055) (lf 132503030849709) (lf 1089997568963535010) (lf 131951059927056)) (node (lf 5570224147) (lf 66524816023577) (lf 1974385) (lf 13825064995)) (node (lf 35736342749213) (lf 56630687948871) (lf 3326211) (lf 131954281152576)) (node (lf 12416589993) (lf 53331750412305) (lf 3539279) (lf 12416589993))) (node (node (lf 10403045515) (lf 133602945179827) (lf 128108608643271) (lf 1875992)) (node (lf 30238650327059) (lf 12685107379) (lf 7852679219) (lf 16644333688)) (node (lf 12886220958) (lf 963883583378350214) (lf 3440927) (lf 126457662455886)) (node (lf 129205167022219) (lf 133605092909203) (lf 3228003) (lf 129205167022219))) (node (node (lf 25840603750407) (lf 7852204085) (lf 136904835915977) (lf 15435874332)) (node (lf 963870386419851398) (lf 12953559221) (lf 16712114419) (lf 105565330604086)) (node (lf 1482925) (lf 15638012041) (lf 3457327) (lf 15704342624)) (node (lf 12685025453) (lf 118761685926038) (lf 3482023) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 1728667) (lf 9663905808)) (node (lf 82209907429036952849072140) (lf 12282290327) (lf 129758144512170) (lf 133051511095326)) (node (lf 1302559) (lf 12953559217) (lf 207815348928570) (lf 128655343566906)) (node (lf 8486285992611741450374) (lf 1504245711217672206) (lf 3547567) (lf 136355146301546))) (node (node (lf 13355901063) (lf 132504104607913) (lf 893029) (lf 10603446296)) (node (lf 12013723795) (lf 136902151184567) (lf 1657386792527921200) (lf 786467)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 3514795) (lf 14362001475)) (node (lf 15637881001) (lf 132505178595529) (lf 3473751) (lf 15637881001))) (node (node (lf 13624369291) (lf 102816619585683) (lf 1044962122311188646) (lf 16241279000)) (node (lf 47830836371463) (lf 12550758555) (lf 63228563054643) (lf 11677491246)) (node (lf 811043) (lf 7047028807) (lf 3178789) (lf 136353267253326)) (node (lf 8633913990596238000266) (lf 7852466261) (lf 3424615) (lf 8633913990596238000266))) (node (node (lf 87420906365067) (lf 12685058227) (lf 132506789159081) (lf 16643981340)) (node (lf 17044376608787) (lf 1581239) (lf 1117027414004498612) (lf 12214599734)) (node (lf 1368103) (lf 43435877294091) (lf 3277107) (lf 15435874405)) (node (lf 15906349229) (lf 53332287348821) (lf 3309941) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 193520556769360) (lf 102264245534736)) (node (lf 7674638247921714299016) (lf 66524279136309) (lf 1941613) (lf 12214255651)) (node (lf 1288047087694561294) (lf 614467) (lf 1941693) (lf 12885450816)) (node (lf 3825541159) (lf 114363102478478) (lf 3293511) (lf 3825541159))) (node (node (lf 110510650499207) (lf 8855301943827497320616) (lf 1941733) (lf 12214255640)) (node (lf 14161436819) (lf 864792845495992488) (lf 132507057856689) (lf 15436374118)) (node (lf 53328528777241) (lf 113812943986823) (lf 3162391) (lf 15704342595)) (node (lf 58827831894059) (lf 131955422773448) (lf 3375457) (lf 58827831894059))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 66528037642343) (lf 12214255644)) (node (lf 118209782145171) (lf 35738222026797) (lf 134156727894226) (lf 11677769774)) (node (lf 1859747) (lf 14027399367) (lf 3309861) (lf 126458199326806)) (node (lf 4094042157) (lf 47834326425623) (lf 3211625) (lf 4094042157))) (node (node (lf 113809185431687) (lf 1499191) (lf 9150666052578913616040) (lf 100066161770526)) (node (lf 32437673615371) (lf 1532079) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 56628003266567) (lf 129206509461643) (lf 3424567) (lf 16107044965)) (node (lf 25841409253391) (lf 66526426882073) (lf 3424633) (lf 25841409253391))))) (node (node (node (node (lf 548875) (lf 11879702699) (lf 53332287234073) (lf 3187075)) (node (lf 113811198697611) (lf 1396146674501730326) (lf 7181262891) (lf 117658348077086)) (node (lf 12550627475) (lf 864793395251757214) (lf 136905574121656) (lf 12482797626)) (node (lf 127005875314855) (lf 5436448781) (lf 3277117) (lf 16644874360))) (node (node (lf 9597689991) (lf 35737416572945) (lf 106994141370980030466244642) (lf 9664462864)) (node (lf 1812111379) (lf 66524279136281) (lf 15906726061) (lf 12886237248)) (node (lf 1318945) (lf 1876169) (lf 3260675) (lf 15369502784)) (node (lf 11879653543) (lf 62127843434573) (lf 3440975) (lf 11879653543))) (node (node (lf 2885902347) (lf 63225878470707) (lf 1612345848116297766) (lf 14362001432)) (node (lf 30238650343447) (lf 3959840811) (lf 1990771) (lf 16241279011)) (node (lf 53328528744465) (lf 118211393151111) (lf 3391773) (lf 13825212494)) (node (lf 129204227498123) (lf 12470512450370236071954) (lf 3514795) (lf 129204227498123))) (node (node (lf 25840603750411) (lf 7852171315) (lf 136905372803303) (lf 14362001436)) (node (lf 963857191810515078) (lf 12953559227) (lf 66528306159701) (lf 133052584837166)) (node (lf 1417385) (lf 15638077641) (lf 3162411) (lf 827488)) (node (lf 12684992683) (lf 118211661586583) (lf 3285391) (lf 12684992683)))) (node (node (node (lf 1335431) (lf 11745452175) (lf 16644776150) (lf 3416479)) (node (lf 6420178585566483398790) (lf 12416639143) (lf 130307900137643) (lf 126454441230366)) (node (lf 33537051025421) (lf 1441187618913452064) (lf 942187) (lf 12483076154)) (node (lf 127005875298439) (lf 1504246261309063238) (lf 3473729) (lf 136354877866086))) (node (node (lf 11208351879) (lf 132503030849681) (lf 1089999767986790562) (lf 133050571571216)) (node (lf 3422773267) (lf 94298575369917379513745432) (lf 62129722695729) (lf 13825761358)) (node (lf 53328528793629) (lf 47834057990151) (lf 3350935) (lf 133053792796736)) (node (lf 11879653513) (lf 62127843434513) (lf 3342675) (lf 11879653513))) (node (node (lf 11476787339) (lf 102816485367955) (lf 128108608413863) (lf 15435874328)) (node (lf 47830836371475) (lf 12685107371) (lf 64329148424243) (lf 100067235512366)) (node (lf 319523) (lf 1035941177416278150) (lf 3473695) (lf 128656685744206)) (node (lf 6862972516324592599178) (lf 16309182611) (lf 3260771) (lf 6862972516324592599178))) (node (node (lf 43432789794823) (lf 4094074901) (lf 136904835915945) (lf 15704342556)) (node (lf 84628054252200188107210772) (lf 12953559213) (lf 136905641320629) (lf 12214362166)) (node (lf 1876141) (lf 8560262142083443769480) (lf 3506479) (lf 16107044960)) (node (lf 11879686285) (lf 118761685827734) (lf 3506545) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 62125695688749) (lf 1663131) (lf 86871082516496)) (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 129758144315562) (lf 136350046027806)) (node (lf 17044242358287) (lf 12953526449) (lf 2007277) (lf 131953878499386)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 3178821) (lf 133057014022256))) (node (node (lf 13356032135) (lf 132503030800529) (lf 958565) (lf 286744)) (node (lf 14161207443) (lf 136901614297257) (lf 1657386792527724592) (lf 1335392)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 3547567) (lf 786499)) (node (lf 1400875) (lf 114912858284177) (lf 3490135) (lf 1400875))) (node (node (lf 13624500363) (lf 133603213631667) (lf 127558852591782) (lf 16643981336)) (node (lf 47832447049751) (lf 846779546229620890) (lf 134706483716307) (lf 113261375242286)) (node (lf 1368227) (lf 5973352521) (lf 3195173) (lf 14362083414)) (node (lf 1417261) (lf 5973385237) (lf 3457383) (lf 1417261))) (node (node (lf 113809185431691) (lf 16443154611) (lf 136904835670185) (lf 10603487262)) (node (lf 17044376608779) (lf 1581231) (lf 2039929) (lf 12214640694)) (node (lf 30239724216359) (lf 12175328511995280900106) (lf 3309875) (lf 15436914790)) (node (lf 8707709976289488486540) (lf 66526963769431) (lf 3342709) (lf 8707709976289488486540)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 193520556769312) (lf 105562780467216)) (node (lf 7674638256168252850316) (lf 35737953558569) (lf 62129722712109) (lf 12215148598)) (node (lf 1288046537603203086) (lf 680003) (lf 16376496316) (lf 113262583201856)) (node (lf 3825606697) (lf 114363102445710) (lf 3342663) (lf 3825606697))) (node (node (lf 1138699) (lf 1466419) (lf 2007269) (lf 12482723864)) (node (lf 1237015) (lf 1531963) (lf 132506990739664) (lf 15704342563)) (node (lf 35736342732817) (lf 127008023060679) (lf 3424537) (lf 16107044931)) (node (lf 90068884532266470469812234) (lf 114912791167120) (lf 3408225) (lf 90068884532266470469812234))) (node (node (lf 17043571204107) (lf 8929043885775664726162) (lf 66528037642313) (lf 12482723868)) (node (lf 118208171532423) (lf 35738222026781) (lf 134156727894194) (lf 15369355310)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 3326245) (lf 128657222615126)) (node (lf 3288702989) (lf 1540279456911474758) (lf 3342697) (lf 3288702989))) (node (node (lf 96217938927759) (lf 31339772796951) (lf 1925227) (lf 102265185058846)) (node (lf 10404224881745549475850) (lf 1532063) (lf 1693419988130136120) (lf 131953610063926)) (node (lf 88858040197222780681601030) (lf 15772246155) (lf 3473719) (lf 16108003440)) (node (lf 1360113478899417126) (lf 66526963769429) (lf 3449251) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a3cec3c907d1 0x12823cfc6270442 0x8ac3694435886a 0x87c30f47a18442) (w 0xe3a3d1c7a10c32 0xab432947a58756 0x1ea61b283288f4f 0x1eae1d0835d0739)) (q (w 0x8023d6c7a30971 0x18442e947af80c2 0x152630885488ba7 0x1ece08c87b18b16) (w 0x1dca3dac5ff0ad5 0x162a3dbc76b08ba 0x102432947b98c22 0x23a3ddc7990ede))) (q (q (w 0x14dc2c947bd809e 0x16423dfc3130b27 0x1f062a883130a6a 0x16343e1c5ff0bf9) (w 0xc4c3e3c4fd0f8b 0x1f2e1b284108f93 0x15a23e6c42908a1 0x17fc2e047cf8c22)) (q (w 0x1f4621185fd8bfa 0x4e421147d389fe 0x1f5e22e84fa8fab 0x4743ecc5490b79) (w 0x1f7630885fa8fb7 0x17ea3efc6110b79 0x1f5c22287e18ba6 0xecc30b47e388ba)))) (q (q (q (w 0x14cc2eb47e58d26 0x15a63dc85688fcf 0x191a3dcc7dd0af5 0x6ac23e47dd8812) (w 0x1fae016839e8fd3 0xca23f6c7a9073d 0x14dc2a947ef876e 0x15642fc85e28aa7)) (q (w 0x7fa250c15f0942 0x1f3c2f4455982f6 0x1fce1fe86488fe3 0x153a3fac21f0625) (w 0x19c23fbc56d0bda 0xcac1cf47f985be 0x1ff60a386408ff7 0x8023d6c45d0f59))) (q (q (w 0x1ffe33d867f037a 0x200609c81350c4d 0xc4c21184f90971 0x200e2c585bd0bd2) (w 0x20160ad825b002d 0xa0a2b9c6070ae5 0x118425a48078546 0xd941f748098436)) (q (w 0xd74194480b86ba 0x203e3fb811a901b 0x204609980c70239 0x147a409c27304b9) (w 0x12fa40ac1e703d6 0xde433748178946 0x128c24b48198cca 0x207627684e09037))))) (q (q (q (q (w 0x47240fc4a30925 0x19ea410c3110f62 0x1712411c2f905ee 0x209e2c888258b8e) (w 0x20ae18888298842 0x16aa2d4c5ed0b51 0x17b62b785ab8b8e 0x1082416c5310af9)) (q (w 0x1a9c00b482f8fb2 0x1ade35b80168d4f 0xe62351c6a3002d 0x209c1884831868a) (w 0x15b6299856c9067 0x147a41ac58f0406 0x5c421e843f05e2 0xa64143483782de))) (q (q (w 0xca435c80169073 0x20ee308857a8d73 0x162a41ec7c509fd 0x2106143883f9076) (w 0xa1c421c5350b01 0x17fc2d948458aa2 0xf8c423c54d0b67 0x16c630885b09093)) (q (w 0x20b42a6484b8bf6 0x15444218288909b 0x1a7e34f8016909f 0x80c29bc5370ae1) (w 0x1bcc15187648ae3 0xfdc38148518e42 0x16f2429c6f50de6 0x14d42a848558b62)))) (q (q (q (w 0x1c8c15187728a6b 0x18242ab45518dea 0x15d242bc15f0b0a 0x14a62ad824b0a52) (w 0x1ace3ad86b302e5 0x147a2cbc5970649 0x157a42cc43d087e 0x166c297c15f0a5e)) (q (w 0x1422135c32504d6 0x10fc26f455f89da 0xf2c1f6485b8872 0x1c7c04286a690bb) (w 0x218627684de90bf 0xc42431c4290929 0x40400b4865906a 0x169630885a490cf))) (q (q (w 0x175422448698b7a 0x21b6276850490d7 0x21aa437c5a90a9d 0x1ed42be45318a62) (w 0x1ed6424811c8afb 0x115a424c5ff0b4d 0xb7c336418b8316 0xb7c38c486b8e26)) (q (w 0x1f0408e48718ce6 0xac642b82b090e7 0x5a34dc69b002d 0x10fc26e46af8d5e) (w 0x1fdc08e48578872 0x203426248758406 0x6560ab819490ef 0x21e60d381ab0989)))))) (q (q (q (q (q (w 0x130c260836708f5 0x1a3c07c866c90f7 0x10fc283487d8e26 0xda4262487f8876) (w 0x14cc2f5488186ca 0x1b641fb86e89107 0x79c0fa8496910b 0x178630885e083eb)) (q (w 0xc4a308c349073d 0xe0420d4887843a 0x222e0d6823a9113 0xe820c9c1a90325) (w 0xe8c1cf488d868e 0x22460a48646911f 0x14822bec57d0409 0x57c00485550c0e))) (q (q (w 0x225622d84fc9127 0x1872273c4e709fd 0x225e384867f0102 0x191a44cc40909fd) (w 0x15a4188489b8542 0x1484004489d8402 0xd741a845218a46 0x227e01a839e8a47)) (q (w 0x228614387b90a01 0x148e1d085230739 0x228e15082a30cad 0x1b3c452c2a30da5) (w 0x22a61538634914f 0x13fa455c3b50651 0xa9c44c48ad854e 0x22be20487d11133)))) (q (q (q (w 0x10b2458c17b0895 0x15fa216c15d0872 0xde41d048b38a66 0x13c028849a916b) (w 0x22e61518312916f 0x125245dc45d0a01 0x14cc2c748bd8946 0xa9c32245338bd6)) (q (w 0x22fe1d984b88bd7 0x1a02460c2a70c8d 0xf2c20d48c38546 0x20fc14248c5820e) (w 0xca2464c30f118f 0x22cc2eb48cb8672 0x22ce1da839e8baf 0x802466c469097d))) (q (q (w 0x23434d48cf8fe2 0xde420d408d8112 0x1b9410e862c91a3 0x23560fc821f11a7) (w 0x1cc2469c7a311a5 0xcec1cf48d7854e 0x236e1af834e91b3 0x106a46ec3f107da)) (q (w 0x17fc2ea48df8792 0x238e1a283a091c3 0xfc2472c04d0739 0xca2473c033006e) (w 0x22442f48e99016 0xd7c1f6485f8e3e 0x130c0d8847a91d7 0xd7c194447b897e))))) (q (q (q (q (w 0x23be18186ec91db 0x23c622485d7050d 0x11e2479c2730579 0x23d62828509036a) (w 0x5a467c8cf096d 0x20b414246398c72 0x904122889291ef 0x5860b0801691f3)) (q (w 0x141a47dc42509bd 0x5ec32748fd88b6 0x10ae21c842a91ff 0x107a075c0b701d5) (w 0xecc21148339066 0x240e2e385ee9203 0xe62482c3c907d9 0xfe420f490786f2))) (q (q (w 0x14140da85089213 0x23ae47583f09217 0x1334294c52902bd 0xf243cb490d84ce) (w 0x211c1f0490f8a22 0x1f6420f49118232 0x237c07981191227 0x245e12b84e2922b)) (q (w 0x24661b3835d08ad 0x47248dc42909b9 0xc3a48ec285109a 0x21a420e491f907a) (w 0x1312490c3ab0722 0x2154211492388ce 0x116c262492587c6 0xab418985010426)))) (q (q (q (w 0x24a63ec8422924f 0x3e408c492b8236 0x10243e88500925b 0xd141f847d188ba) (w 0x239602a88e4925f 0x137a2e2c9030b89 0x8fc270490384ae 0x24ce434838e9263)) (q (w 0x210c2db49358846 0xa1427289309087 0x2134142493189fe 0x47249cc119126f) (w 0x46249dc3e1108e 0xeac259493d9252 0x6560d38194927f 0x196a4a0c1470c75))) (q (q (w 0x27430c4943825e 0x251e204863a928b 0x15ea2cdc59b0649 0xa1420f857b8fbe) (w 0x252641186d28fbf 0x1b4c45381390fbd 0x524492494b8d9e 0xfe431d494d8196)) (q (w 0x16de2e385b6929f 0x160a4a8c2ff0cf5 0xd41f645838b2a 0xe8c1cc495387d2) (w 0xe74018839892ab 0x25664a786d892af 0x10724adc0d70cf5 0xfa24aec4b30b8a))))))) (q (q (q (q (q (q (w 0xd421a7c953069e 0x142a4afc39912ae 0xeac25b4961856e 0x259636f832892c7) (w 0x18ea4b3c0d70231 0x11742224969855a 0x17042d983e092d7 0x114c0d4850a92db)) (q (w 0xa2c26f496f88de 0x11bc0c3845292e3 0x114c01b834c830f 0x25d61a4845892e7) (w 0x1fa622887e908b1 0x125a4bbc4670a09 0x1b424bcc1b706e2 0x215420e497b85fe))) (q (q (w 0x1664192497d87c6 0x16662fe84fa864b 0x25fe28f84e5083a 0x252609981491291) (w 0x26061c888690841 0xbec367498380c6 0x261e084841a930b 0xa124c4c2ef0da5)) (q (w 0x252431d498b81ae 0x263e4b486d2931b 0x2646370896b0dc9 0x1e942eac8490ba9) (w 0x1b3a424c6e51322 0xcb43d2499381ae 0x265e1a283e8932b 0x46a4ccc467097d)))) (q (q (q (w 0xa84189499b80c6 0x10ae0ae842a933b 0x13d20c8c1570321 0x57421744f5887e) (w 0x97e0ad825e885f 0x7420e7c159039d 0x5640ea41d182b2 0x74e0ac81d283ab)) (q (w 0x9720cbc157032d 0x10f4255425d82b6 0x11e621d84788957 0x204a23ec43b08f9) (w 0xc24469481382b6 0x236042808c91a7 0x118a0c9c1570325 0x10dc27544638866))) (q (q (w 0xcde18d833689d7 0x6fa1bbc31d06ed 0x10cc23241bf82a2 0x92e0a9824a88cb) (w 0xf1a0bfc14f02fd 0x53c0c143c7863e 0x6060a781808307 0x109a19ac31b0669)) (q (w 0x23043b2442782aa 0x219e3668866933f 0x2532486c4371219 0x14ac004494d87f2) (w 0x14b629680088a57 0x22292c5250011 0x15540af40098a4e 0x15562ab815e8a4f))))) (q (q (q (q (w 0x57a2abc55b02bd 0x168c1c4415f8aba 0x156e30585148713 0x14522aec60d0a29) (w 0x183c2a345158c0a 0xe2630783888a8f 0x150229fc5ff0a7d 0x165429d45418b8e)) (q (w 0x150e2ca85428a77 0x14f22cac6070b95 0x181c2b0453d8c0e 0x159e30385668ac3) (w 0x155228ac6070a29 0x17e42e645558c12 0x14962fc85248b47 0x222e3c5e70b9d))) (q (q (w 0x179c2ab40098bce 0x16762dd859c8aaf 0xc92295c5bb0a55 0x162429c43258b76) (w 0x15e62c485788a73 0x5a296c5890a59 0x59400b415782ae 0x5760ae801682cb)) (q (w 0x5a0acc159002d 0x58c00b415b82b6 0x1626355801682c7 0x5a2ddc679002d) (w 0x1b2400b45cb8d7a 0x173e36280168b9b 0x5a2f3c6cd002d 0x3c0b940178d82)))) (q (q (q (w 0x4e0098172801f 0x109a00ac01502e5 0x10ba0b9c4310642 0x54c48644278872) (w 0x10c60c7825c885f 0x56a146c28d1025 0xc3a2fcc013001e 0xc0c36745ff85be)) (q (w 0x181606480cb0cf6 0xf822bbc52b0aed 0x1b42303c4ff1096 0x21bc08d46098a26) (w 0x183608d867a8c17 0x74a307c883096d 0x1f142804679809e 0x116c35ec3130d57))) (q (q (w 0x1b0626184bf0426 0x4c00a800f0d35 0x1b260ba84568d8b 0x182c1c846cd88b6) (w 0x1f1611f88fa8c17 0x212e41182f51325 0x23ee06e80e30d35 0x2442486c2fb0da1)) (q (w 0xcac1c749938192 0x181e06586069343 0x1b7c15c82bb0d89 0x26864d083e89347) (w 0xf824d2c0bf07dd 0xbc0ab49a78196 0x181e15386069353 0x26ae2aa85dd08c5)))))) (q (q (q (q (q (w 0x1fea4d6c0510d35 0x1b8a3fdc3e300ba 0xcac45a49af8a1e 0xa1426784fe9363) (w 0x40c080869a899f 0xc4c29984b89367 0x26de01883f0936b 0x20ca362c6df0d89)) (q (w 0x21541ef49b98286 0x26f601083369377 0x107a4dfc1a508c5 0x67c27e49c19292) (w 0x1142230c4610972 0x271619f89c388d2 0xd7425f49c78852 0xd9c26049c986c2))) (q (q (w 0x26f41c749cb8986 0x8e426249bd8722 0xf8c00e8394939b 0x263c18949cf865e) (w 0x10a424949d18da6 0x140413684ea93a7 0x13c426f49d589f6 0x14b24ecc24d13af)) (q (w 0xe4c1c78045003a 0xf8c05683c693b7 0x276c2d749dd87be 0xf7c1f180ad078e) (w 0x259423487cc815b 0x13ec4df84fe93bf 0xe3c0228376937f 0xd7c20840458726)))) (q (q (q (w 0x278606e841187e2 0x18624f1c52f0bbd 0x49c024804f0136 0x107420f869b075a) (w 0x17041b1835d0686 0xf7c24d85b312ca 0x10a41e083cf0826 0x209c20f49e58656)) (q (w 0x115a4f4c30f13cf 0xcfc23488eb052a 0x1f341b483e893d7 0xca24f6c965067e) (w 0x27c61f489ef867e 0x16c414284d307c1 0x108c2e485bd0b06 0x35c09c86c10746))) (q (q (w 0x1b4c45386cf0cf6 0x128c17982fb05fe 0x143c37185110da2 0x116c364880693e7) (w 0x229c27f8501099a 0xe22364c6d30d9e 0xb94290837500b2 0x161c192832f0186)) (q (w 0x155c0af83df07c2 0x12bc265845f0a4e 0x139c13881dd0452 0xc3c18984ff0a02) (w 0x17042c985b10f86 0x108c2e485bd0b7e 0x1b4c31d8149055a 0x27cc37283ab05e6))))) (q (q (q (q (w 0x1ba434c86d50dba 0x144436888850db2 0x276c2d040598dce 0x63c1a1845885cb) (w 0xc9621482590d36 0xcbe22c836108a5 0x73c00681670321 0xdfc19282d104ba)) (q (w 0x9dc28b89d310c6 0xca419784e309ba 0x2572192c4290dbe 0x127422d86e50756) (w 0x27944e987cd13be 0x221436c83250826 0x244c4b3438980b2 0x3cc082867b025e))) (q (q (w 0x604125828888bf 0x26fc27f8461053a 0x15d42b283c707a6 0x2429585af0bbe) (w 0xf8c07a838d0a5a 0x46408e83e1139e 0x16942d888830f86 0x170c2e085530b06)) (q (w 0x35c20f85c90b7a 0xfc17f867b025e 0x117c20d83710702 0x1a6436a82fb0d9e) (w 0x221436c86e90716 0x1b4402c8441098e 0x1b7c19483530a26 0x261c486e30cb6)))) (q (q (q (w 0x35c1c0c96d083d 0xbfc369867b0286 0xf0417d86cf05e6 0x144c368865b0012) (w 0x221436c83890dc6 0x4bc16f88328013 0xbd4109867b0da6 0xe2625189cb0606)) (q (w 0x2b41ef83d30fad 0x17042d285b10f86 0xcb41d5841d0b7a 0x144c1c486e2871b) (w 0x1b7c194865b121a 0x1b041d189348713 0x1b4c453867b0272 0x252a1e3c2f305fe))) (q (q (w 0x26e2230c0d7047e 0xbb428f44af85be 0x8c411a86c509e2 0x272c10984af0da6) (w 0x159628986e30946 0x1b9419684a3078d 0x1b4436a8699071a 0x138c230867a878f)) (q (w 0x10ac36782f305fe 0x117c20d8371078e 0xca432d85650da2 0x1b9436f83890d9e) (w 0x131c00486e1071a 0x1ba436c888500b2 0x107a02cc6d50d32 0x16cc2e08389931a)))))))) (q (q (q (q (q (q (q (w 0xcb402c83c107be 0x221436c80090dc2 0x160c3e186c88013 0x19ec3ea85c90b82) (w 0x144436882fb05fe 0x5fa02cc2f30da6 0xd2c1f7438d8ac2 0x117e4e483e8878f)) (q (w 0x1b8c2b284a307e6 0x118628886e70a26 0x17dc21a832313a9 0x67c136852f0bca) (w 0x12e43eb850103c2 0x170c2e088830f86 0x159622e841d12ba 0x15922bac82f0231))) (q (q (w 0x118437283ab128e 0xc9419486e10cb6 0x144c37386e30792 0x1a6436e86df0a22) (w 0x263c4c686c0864b 0xeb430c82390da6 0x118625189cb0746 0x205a2c3c2f313a1)) (q (w 0xa122dfc36506d2 0x26342c345df899a 0x118420e85c90b26 0x1b8c25189cb0426) (w 0xc9436886e70a1e 0x2436f83290dd2 0x1186374863b0812 0x158417388a502fd)))) (q (q (q (w 0x67c198852712fe 0x264422381e1093a 0x13a425c84b30a02 0x1b843eb845d0992) (w 0xeac34c86dd00b2 0x13243eb40598dca 0xcac19f89910dc2 0x174c44187c300b2)) (q (w 0x10742de85c30b82 0x1664a386e50756 0x1620bfc23f0509 0x1b7c373832908c2) (w 0x1ba400483250da2 0x128c2df845e80b3 0x1b3c153828483c3 0x12fa198c23f04ae))) (q (q (w 0xcc4270845f8a2e 0x252420f85c90b06 0xd941b480bf0c76 0x2722230c3e907e2) (w 0xcfc21584dd0a2e 0x1182274c3c903c2 0xca427483e907e6 0x11861e486e90dbe)) (q (w 0x138427288af1309 0x172409e85830662 0xfcc05f841d0c76 0xcc61d583e907e2) (w 0x257424184811091 0xeac34c86dd0aca 0x251c37286e108ba 0x196c198832b067e))))) (q (q (q (q (w 0xf2423086e50652 0xc943688059098e 0x2600486e90dbe 0x166278825109bd) (w 0x10b2192c2f30da5 0x14bc2fb433188d2 0x2600486da88c3 0x205a1e3c0df078d)) (q (w 0xe8c1d586e508e2 0x114401b81908907 0x14444bd44e988a6 0x13a22c3c6e70cf6) (w 0x114c4b7850b051e 0xf1406783e48bcb 0x1b262388328878b 0x1142424c40b0651))) (q (q (w 0x104c4d048a588da 0x8c4369490d86e2 0x84c0d683130d8a 0x17924a5c2991396) (w 0xacc283496d88ce 0x158c0c0497b89e6 0x474143855500de 0x35c114822505c2)) (q (w 0x1b4c3678313061e 0x1a6436e82f305f6 0x160c2a982990882 0x17242c9894b0dca) (w 0x196c09784830842 0x60600486df0652 0xf2c17d803301c9 0xcfc4f883ef08ae)))) (q (q (q (w 0x9ec28b81810db2 0xca4236850b0a0a 0x60600481150dbe 0x1b4c31d894d0d9d) (w 0x12522b1c9a3056e 0x26430c494b859e 0x1b924a6c05d00c6 0x25fe22d84710966)) (q (w 0x12640e285630d89 0x141428584f30a2e 0x1684022838312fe 0xdc4034806f0a5a) (w 0xcb41c78393078a 0x60437086990daa 0x220c2de85b10b4a 0x196c09784210b86))) (q (q (w 0x1b8c36f83290906 0x16c4a243838012 0x7140e6805d00c6 0x2fc24c8213023a) (w 0x1b941f7849d0972 0xd841b6836712fe 0xf16004845b08e2 0x534367894d1021)) (q (w 0xadc0d681b30c76 0x73436289a300b6 0x13cc28b8499038a 0x24341e285050a16) (w 0x169444183830db2 0x17242de85c30aa6 0x120c32d812f0842 0x1b7c0c0842d0652)))))) (q (q (q (q (q (w 0x1b442c381150db6 0x1b9c28786e30a22 0x32449241818012 0xa244c243838266) (w 0x134c370845702ea 0x160c2d883e1065a 0x17242de80c90706 0x102c20e863b0db2)) (q (w 0xca4241835f06d2 0x1b44371818107e6 0x1b6c2c385110a1e 0x60637380090dbe) (w 0x25821e2c98d0841 0x6b4285456388de 0x161e25184730982 0x24363e6835f12c9))) (q (q (w 0xf244b2836107d1 0x25361e784e2928b 0x196c17781430da5 0x10aa4b0c2790d8a) (w 0xda4194497f88ce 0x19ea4c7c6df130b 0x181431d49a1825e 0x13bc12884e08c0b)) (q (w 0x26fe20589649347 0xc8c02249cf8012 0x16c44ed80ad0b42 0x25f42de80c30b4a) (w 0x2434370832d083a 0x25941b484830c76 0x1b5423f89cf0db2 0xfcc36d84c70d32)))) (q (q (q (w 0x2542061c1810012 0x95c367828501ae 0xf82241c299047e 0x120c27083c10c0a) (w 0x17242de85830b62 0x212436c84ed07e6 0x144c36883890dbe 0xfcc36d898f0a0e)) (q (w 0x1b8c004818109da 0x4e44a840c38186 0xc3c4c486c48c0b 0x147c16c896104f2) (w 0x25742e4849d0b26 0x1b644a78299083a 0x242c36d83ab128a 0x13b4282845b0a12))) (q (q (w 0x243600481810186 0x25924a7c4a90a3d 0x2546276850508e2 0x1b7c48686c90dc9) (w 0x60406184ed0a0a 0x2c07240098012 0x6060d884788187 0x106c07981210c19)) (q (w 0x154c2d883df0782 0x17420f85c90b7a 0xe74195898d121b 0x258600486d70732) (w 0x11424c4c6d907e6 0x234306498f868a 0xde44c449cf80ba 0x1b9c4d780090dae))))) (q (q (q (q (w 0x1b6c36f89bf0f52 0x3cc4d9860c9313 0x1741ef83c10836 0xe641ce89570656) (w 0x26ce0f581ce8c1b 0x1fae1a387eb07dd 0x274603e80770d35 0x18ec4e0c3f91381)) (q (w 0x4dc3ed842093ab 0x274409186190cf6 0xe641d083a300ba 0x2fc00486d706f2) (w 0xf2c1f789af13b7 0x1b9c36c8997068a 0x25924efc0090dae 0x27961bc83990676))) (q (q (w 0x5d428580d71071 0x246423686cf0cf6 0x1b444b282fb05fe 0x269a41cc6e70a22) (w 0x160c41c49a787f2 0x1b5c4ef89e50b92 0x20e64c486db0012 0x2752147c28f0321)) (q (w 0x1b6c4c489df1072 0x106a41cc6e7135e 0x1a6c0e783cb05aa 0x27563f5839d009e) (w 0x145c4efc3670a09 0x7ac4ea89e58652 0x1b7c1bc84930936 0x2436b86d9135e)))) (q (q (q (w 0x145c28249d58dce 0x124c4af839906c2 0x124c4f2842d06f2 0x26bc21686df06f2) (w 0x1b5c21689d507b6 0x262441c86e70012 0x1fac4d6839e9073 0x19ea4c4c3451062)) (q (w 0x171425b49ad823a 0xf7c012833493ab 0x2dc1f749e587c2 0x26264cb83451312) (w 0x17405f81231359 0x27c6027839c935b 0x276a4fac37d0936 0xd144cb83ef0796))) (q (q (w 0xe624fbc0090dae 0x276a4fcc3791196 0xce440583e9016e 0x1b7c4fc87a90652) (w 0x1b624edc0090dae 0x48433d496192c2 0xf041ee841b023a 0xaac01d412180ba)) (q (w 0xc4c04b8539055a 0xcd436987a10b3e 0x4841f080251096 0x186402e8941121a) (w 0xd4c19d83b70742 0x154c29d85b112ca 0x10742e485bd0b26 0x1b9422089610746))))))) (q (q (q (q (q (q (w 0x1b5c1bc88850db2 0x1b6c41c86e90012 0x2044d0890c8077 0xe641ce86190656) (w 0x257432d83a30766 0x10b422e8493093a 0x1b64442803b0dc2 0x1ba436d86e513b6)) (q (w 0x2436b83791072 0x20c43e589f68077 0x2436b83790db6 0x25c216881e812f) (w 0x2436b83791072 0x22144f940978076 0x1b6c01d80970db2 0xee37388390dd2))) (q (q (w 0x25e4fa87eb0d35 0xee373803b135d 0x14ba090c5fd083d 0x472112c2250452) (w 0x181419243dd81ae 0x14e60178190864b 0x1b7c42489450a09 0x1ea44ef45fd89da)) (q (w 0x26341bc86df0c1a 0x16c42fe86d912ca 0x13b42e485bd0aa6 0x17f61c480090dae) (w 0x265c49789ad0fd9 0x26341e483450dbe 0x1e862e485530db6 0x10ac3f5c3c909b9)))) (q (q (q (w 0x13b400486d70f42 0x1b6c01d86e90bfa 0x142241cc6db0712 0x17427084830fda) (w 0xf8c08e83c10656 0x1b3c33d80d707c2 0x144c36882fb05fe 0x17f437184ed0dbe)) (q (w 0x16c42e485830aa6 0x120e00486d70b7a 0x120c28983250da1 0x1b641c485fd0dc6) (w 0xec36d86e91072 0x19ec4a489148907 0x23ec070863b06f6 0x17f605f80090dae))) (q (q (w 0xf341b38369012d 0x10a44f687cd0fd2 0x24c204bc3450dbe 0x144c36882f3114e) (w 0x17242e085830f86 0x17f41c488398d9e 0x1b8c1e4892f017e 0x120c27b86db012e)) (q (w 0x25e00486d70076 0xcec3e683670731 0x20e22fec37912ca 0x95c04486cf12b6) (w 0x20e600486d7100a 0xbec27288a709fd 0x17043e1883909c2 0x23ee28986d105e6))))) (q (q (q (q (w 0x1e8c22b845b117d 0x1a6c4e8802f0c32 0xe7c1bd88fb079e 0x16c42e485530c1a) (w 0x1b4c30285c31106 0x16f428986d105e6 0x2436b85fd0dc6 0x201c36685008c1b)) (q (w 0x8fc12b86cf114e 0x25a427f46cd8da6 0x22fe36984e109ca 0x254419810f0cb5) (w 0x27444e786190f46 0x1b4c30283a100ba 0x1e8c4538312812b 0x1a6c48c83b7031e))) (q (q (w 0xf3c04a837b0652 0x18341d186cd117e 0x14ec2a985930dbe 0x17043e185c90b06) (w 0x1b4417986d30c0a 0x1b5c2fe86e30a26 0xcec19440958012 0x1b5c36f8095021f)) (q (w 0x250c33d40958012 0x43c1cf453b8102 0xecc30c853b0c0b 0x25420f841d0746) (w 0x1b5c36f80970db2 0x120c37286db0012 0x25542b240958076 0x264423f83790656)))) (q (q (q (w 0x139426e84250856 0x17042e987c30fae 0x131c34c86dd0b7a 0xe2404bc6e10dca) (w 0xe2600486d70792 0x111c29382810719 0x12e4240849f033e 0x1a6436e85650966)) (q (w 0x274430c438d88ba 0xe341d183b3073e 0xf7c136832b0666 0xf3c3eb850107c2) (w 0x174c44187c30782 0x170c2e080970b62 0x131c00486d70b7a 0x25e37286e108ba))) (q (q (w 0x1b441bc85130dc5 0x186429d8325073a 0x107c20e83a30766 0x1b9400486d7012e) (w 0x120c04a83890db2 0xf1204ac03b0db6 0xe7204bc9890746 0x3741f6432586fa)) (q (w 0x41c20d4333879a 0xd9c4834389879e 0x1b7c2fe88f506c2 0x13b428280090dae) (w 0x1ba404a83f30076 0x1b5c3d08096871b 0x2541f986db0012 0x25436d89590076)))))) (q (q (q (q (q (w 0x13742098398812f 0x23d4215836106ce 0x13b4282838d012e 0x2436b86df0dd2) (w 0x25e04a83f30076 0x25a1c6c8cb0f39 0x25636d8095128e 0x172204bc5bf0651)) (q (w 0x270436983c58f7e 0x18ec14c83171292 0x11c444085070426 0x12060d684c4862f) (w 0x26fc36c831712c9 0x1b6c374895109da 0x97218bc0950076 0x1fec08e427584ea))) (q (q (w 0x23aa241c8231096 0x17242a989ad0792 0xce41cf8947083e 0x2436b8965076a) (w 0x2448386d6893f 0x13c412984e08a77 0x21e401786c50d36 0x11a425f84570952)) (q (w 0x138c41c86088acb 0xe6402885650856 0x2436b83b5073e 0xbec30445658dc6) (w 0x19ec06b86cf0b7f 0xf041e783e1011a 0xe7c29d86e30aca 0xed420f85bd0b62)))) (q (q (q (w 0x1b6427b888512ca 0x23600486d7093e 0x84c18985bf114d 0xd8440b88770dc6) (w 0x16c424186d3011a 0x17242de85930aa6 0x127c36c8885083e 0x25941da84f70dbe)) (q (w 0xc5c4c680090dae 0x2601d86db012a 0x12cc01dc5c50845 0x256195888e811b) (w 0xd2422b431780ba 0x2dc4cb4483831e 0x1fa224fc34507de 0x108a29dc45106d2))) (q (q (w 0xcec45245658b32 0x16fe2e284b88b33 0xe7a2fec3b31202 0x117425c4609867a) (w 0x186620983e88c1b 0x18ee1e4833907d1 0x141232dc4f30a11 0x31c48e46998f52)) (q (w 0x1b36278851e8d37 0x1b4601980b702ad 0x6fa36dc34707dd 0x9aa36ec5270ace) (w 0x67c0ef838707ae 0x106a088c1130222 0x18f2089c379079e 0xe5c20d419f828e))))) (q (q (q (q (w 0x1c0a0efc3cb07e2 0x10a424d426b855a 0xe5e3f683ee870f 0xab44f443d7868e) (w 0x15a410046df8812 0x85410c85268dc3 0x54009869e8dc7 0x82422b46e58df2)) (q (w 0x1b9600786e48f43 0xe823dfc0c90c79 0xbe437647e9810e 0xbe433e48398cfa) (w 0x1ed606487b49097 0xe42230c46109d5 0x1be4372487790d2 0x87c22e86bc8dcb))) (q (q (w 0x14043f084488d7b 0x65e0d581968fc3 0x221603e80770d3d 0x223e34f88051299) (w 0x229612884ef09bd 0x229e05988e50d3d 0x17d613385f509d5 0xe7a45fc1410cb1)) (q (w 0xb5a1a3c34700fa 0xed41cc48fb8a3a 0x245613b825e921b 0x1b461f486d107dd) (w 0x116422d81751141 0x2104189493188a2 0x250605a815a9083 0x138c26e827704b9)))) (q (q (q (w 0x25161e484e29287 0xf2426e827709c5 0x25260ed8892928f 0xf244a3825d09c5) (w 0x2106150884092a3 0x114422c81ab0321 0xb7c09f831092ab 0x25660448610827f)) (q (w 0x124a475c8eb0651 0x115a4adc49b1366 0xd1422c495d86d2 0xe84406839c92c3) (w 0x25960ba8918901b 0x126a4b4c34512a9 0x5e4449498986f2 0x88430e417982fa))) (q (q (w 0x263624e849682fb 0xa0a4c8c87f0f0d 0x263c3bb49a1848e 0x26724d6c4390876) (w 0xd141cb499d843e 0x15a62b481fe872f 0xfba4d7c34508ad 0xa0a4d9c36906c2)) (q (w 0x236a4dfc58b1076 0x236e1f883ed0062 0x2706017803108b1 0x26324e7c9ef07e1) (w 0xf444c3498d836e 0x276e18186f493a3 0x22ca4efc17b0ed5 0x119c22948b3867a))))))))) (q (q (q (q (q (q (q (q (w 0x27ce19d895c93db 0xd424fac36106a1 0x11c425f435186be 0x125425385f893ef) (w 0x204c139843b05a2 0x27e6284890b0a0a 0x137c16884130935 0x141a4fdc4ed09ba)) (q (w 0x9744098171130a 0x137405e89f913f6 0x185a4fcc4ed09be 0x188a4fdc06500e6) (w 0x27f64fd868500c2 0x1bd2046c3ab0119 0x21dc21149df93be 0x35c1f048778756))) (q (q (w 0x1a0409b861e93ff 0x3e43324a018e46 0x19c2501c7090d0a 0x281638b869301f2) (w 0x1252503c0c710e5 0x35c48e44a5894a 0x282e1d583909413 0xeac506c21f0e3d)) (q (w 0x169a259c4b3096a 0x1cc34045318a62 0xfe431a45a78e3e 0x4c00785cc941f) (w 0x3c3514a118f06 0x284e00a87110026 0x1a3400780130b75 0x147a50ac68d002a)))) (q (q (q (w 0x543534a1789ea 0x2866393800f0026 0x13fa50dc3ad0841 0xcbc1a641218242) (w 0x287e2148458943b 0x2886394832d0e41 0x285a511c42908a5 0x111a512c2eb094e)) (q (w 0x129c24a4a278ba6 0x1d42515c1c11453 0x1f42516c3ad0766 0xe42517c1470766) (w 0x128c2604a318b4a 0x28d61e688dc9467 0x28de15c82bb001d 0x147a51cc5a50729))) (q (q (w 0x16c04c4a3b89da 0x25f61fc897c947b 0x39251fc4ab0a3d 0xc32520c3ed12a6) (w 0x125c3484a43937e 0x291e2048634948b 0x1082524c1ad0981 0x117425a4a4b8756)) (q (w 0x2852527c21f149b 0x1302528c233046e 0x121c5224a5388ce 0x1694100839106e2) (w 0x10842e485bd0a6e 0x8b40f2867b13fa 0x19640a089cb0426 0x1a1434483a30952))))) (q (q (q (q (w 0x29161dd8617076a 0xca252ac5110d29 0x18d2522c68d148a 0xba428f4a578542) (w 0x1b242624a5989e6 0x1a6252ec68d14b7 0x107a25dc68d0976 0x18d43408149078a)) (q (w 0x141c1f982990572 0x1a2434cc4f30a0a 0x12ec52e8213097a 0x292225dc4f314b2) (w 0x11cc485850b0a2e 0x120623984809493 0x141a52ec68d0f52 0x29243d48a5d08be))) (q (q (w 0x18d222fc4730d1a 0x143c34a4a498292 0x117e22f8a1494bb 0x13b452a44bb8976) (w 0x12ee48584bb0cfe 0xca252fc4f30a09 0x298e2388a618d1a 0x297a532c4a30a3d)) (q (w 0x12ee25d8a1514c6 0x1a2426282130d31 0x12ec22f868d0f52 0xeec194445f94c6) (w 0x10a44b889f88977 0x196409e86348d33 0xda41af87cc92e3 0x298e19d8a6094bf)))) (q (q (q (w 0xd32454c8a909f9 0x614197834d939e 0x10a43468a15039e 0xd32533c05714c6) (w 0x59c0e084e906c2 0x94c12c80b514ce 0x10a4346800d017a 0xd0c194434d94c6)) (q (w 0x15c346834d0b76 0xf3c2dd42d185a2 0xb4427183290686 0xb46214868d00ae) (w 0xd361e7837f0b75 0x1372533c5ed0405 0xd0c1a68a698a2e 0xca421482d1092a))) (q (q (w 0x84c04e42d18d1a 0x1a3610281ff13fa 0xe4c1d784c50d25 0x29ae04e861713f6) (w 0x69c50a89d909d1 0x1a342b785ab14d6 0x22dc0e580490cf6 0x274c0f586850656)) (q (w 0xd74168849b036e 0x5d4531836306c2 0x1262148a61065e 0x181a346c3cf14d1) (w 0x1a342dd460787fa 0x274c53083430092 0x218a024c42905a2 0x61c50a84a7102a)))))) (q (q (q (q (q (w 0x13b44fc84df049a 0xdfc24d41878852 0x25544ec8a1485a3 0x6ac00581cb038e) (w 0x1243e6842908b2 0x16ec0c681ce8d1b 0x137426f80bd04a2 0x7ac50a8a6189e2)) (q (w 0x1f3421484590356 0x2982531c68d0092 0x124214845902da 0x10c42dd4a618d1a) (w 0x3412c89548863 0x2534218c4590862 0x28540e2868d0382 0x10a422c81ab14c2))) (q (q (w 0x130a534c0490f9a 0x1f0c4544a45948a 0x185c11081ff0ad6 0x27040c7809d0cfa) (w 0x29a41b3836d0b76 0x1a5c522869308fa 0x10c426f84e509da 0x7a40e081c50cf6)) (q (w 0x298c5308a1503ca 0x5d422d81b70d1a 0x1f3421484590356 0x17dc275418f8092) (w 0x13f410b852f0806 0x17ec25a88090a02 0xa0c2bf883b1106 0x1a2c33b8635054e)))) (q (q (q (w 0x100e33e845902ea 0x100c33d818d0699 0x137426f823f049a 0x1a4c50a826109e2) (w 0x61c25184a70d2e 0x11640d5845b098e 0x127424d80490f9a 0x126214818f092a)) (q (w 0xfba0c3c46d0651 0xde41ce418f852a 0xd361fe863e852b 0xfdc3f944038e36) (w 0x195c1fc87728863 0x1f743ab44318862 0x1d1223ec4310eca 0xd3a346c64507f2))) (q (q (w 0x19423eec3e906c2 0x1cc23f9c76d07f2 0x25e4348480987ee 0xeb43ff82010722) (w 0x19ec30b868513fa 0x1ffe02486948cf7 0x5a454c0cb0c69 0x1dec51b8013002a)) (q (w 0x142a4bcc2bb0572 0x141250ac3e906c2 0xc9c21f843b081a 0xbec181867e946f) (w 0x185c0a58688948b 0xeac37848019002 0x1cc3784a618dfe 0x1efe3df86f294c7))))) (q (q (q (q (w 0x20ae16f81431055 0x17e2500c8011401 0x13342fa45f9802a 0x28960b68a248beb) (w 0xe0a50ac40b1429 0x53c0bc438387f2 0x3a400680ec82f3 0x3b60a486de81d3)) (q (w 0xe4a255c1eb0955 0x1b7e19683ad00ca 0x26da509c7111425 0x31c31f49b7805a) (w 0x10a44b94a698dd6 0xde440647cd8f9a 0xdc227819692e7 0x65e1968448806f))) (q (q (w 0x112621d843d0981 0x73a227c13d0cc1 0x1254535c49300ae 0x15c0f281ce94db) (w 0x147a4e9c86313a6 0x278c2324a6f8632 0x189c1d7874688cb 0x1a3c22e8696875f)) (q (w 0x1e3422e879a93c7 0x4c00a85e694e3 0x1162539c787001e 0xdf42914a1d943a) (w 0x136c20d4a758016 0x2cc0724a77884e 0x29ee27a894e94f3 0x3c009801502b9)))) (q (q (q (w 0x540ab4a7d8872 0x2a0622e84fc94ff 0x14b24a9c3c912a5 0x261a541c0f701ea) (w 0x13d451f498786fe 0x10ac1a5845689eb 0xd9c1b2850a950b 0x2a261568634950f)) (q (w 0x1a12545c2210c2d 0xcb40564a8d865a 0xff406588a0815b 0x91c14248a1854e) (w 0xacc15b8a7c848f 0x4c0078016951f 0x562548c77b002a 0x1aba549c015001e))) (q (q (w 0x1d2c00a8013001e 0x1d340bd86f0952b 0x141c28c84c0952f 0x142c3d484c49533) (w 0x5ac11a84731537 0x13dc4c88a9a953b 0x2a6e27b89910d92 0x2a7e28f84bd0a0d)) (q (w 0x2a86287841f0ee1 0x13a254fca9f1535 0x143c5484aa388ce 0x3c5088159117a) (w 0x13cc53e80150026 0x2a7454f843f09da 0x1b1254dca9b0462 0x144450946c585ee))))))) (q (q (q (q (q (q (w 0x218450882e7153b 0x264400a8a7d0bf2 0x2a6c17682ef09ee 0x2a7e27685069323) (w 0x264411a84731531 0xbcc50949919536 0x128c2548a910a26 0x2a664c882bb0572)) (q (w 0x284428788bd12f1 0x56c0ac8a9b90c2 0x264415c82bb14fa 0x204c0e78a9a954b) (w 0xaec53e82b5057e 0x2a6e0fc89910572 0x1c44553c2e70a3d 0x2a94007843f1536))) (q (q (w 0x2a644c882bb0572 0x25e45378a329537 0x204c4308a110a1e 0x4c21f843b154e) (w 0x29f415a8a991536 0xad64c882b90576 0x5421d83190981 0xae415d8a99056a)) (q (w 0x5421f851f1322 0xaec15c8a99056a 0xaec15c86c51322 0x140c4a742b59322) (w 0xbbc11889910982 0x1d4a15aca99056a 0x143c38a431980ca 0x31c32345038a22)))) (q (q (q (w 0x5ec47846c581ae 0x5400786b68e2b 0x4f430946b78026 0x32438548f18282) (w 0x1efa4bcc63f0cfe 0x1da435b47bf8d8a 0x5400785ca8d6f 0x28424c8c7770026)) (q (w 0x5ec43a4a11802a 0x8042f6839094df 0x1c0c0bd878e8bdb 0x2a6e1dc84c49533) (w 0x1e72552c3c911d5 0x1e72554c36106d2 0xca2555c35d06ca 0x1cc3ed4aad9552))) (q (q (w 0x1cc1ca4aaf9496 0xa1a559c32d1563 0x10c4a44ab581ae 0x111a021c20303fe) (w 0x1f12264c4fd0992 0x13f4403844709ca 0x1f163e1882d11c2 0x111a55bc1c51451)) (q (w 0x87c18845d78bae 0xa84098830e9573 0x2af612282889577 0x21d255fc0730e8d) (w 0x1844394ac180e6 0x15e42fb4ac3843a 0x10fc21d85048af3 0x23543d1872c958b))))) (q (q (q (q (w 0x2b1e0d6823c91ab 0x27c04d81af0479 0xa84463899c835f 0x2b261968392847b) (w 0x1d12565c0610d0d 0x11f42804acd86f2 0x6360c68974959f 0x191a4bac7bf0d0d)) (q (w 0x17414a4ad18262 0x2b56412842095a7 0x191a56bc05d073d 0x2b6e2fd8ad99132) (w 0x255a56ec0ed0c8d 0xdec1ce4adf86f2 0x119c2834ae180ee 0x2b960ba828895c7))) (q (q (w 0x2b9e27782b90a11 0x1efc15088c71575 0x1482463c6f30c8e 0x11ac5194ae981a6) (w 0x2256272889495d7 0x462576c9cb0651 0x23da577c5490592 0x23de08c854d0582)) (q (w 0x144c3af4af1858a 0x2bd6577828495e7 0x2aec2c58aef118d 0x191c15087bf15e2) (w 0x1c8438586870de6 0x2bbe2888762918f 0x231a578c1750505 0x231e390868715a2)))) (q (q (q (w 0xbbc3594af7860a 0x1d8c2538a3a95f3 0x2bee28985110ebe 0x5ca57bc2f715ed) (w 0x94102844b037a 0x165429e80d9003a 0x268412082450dc6 0x16560bd8283050e)) (q (w 0x2a6a4d0c8810651 0x22dc4064afd8472 0x10a4580c95b15ff 0x111a581caf70eb6) (w 0x174429381730346 0x19c036852d0a42 0x2c160bd81ff040a 0x7fa574c0cd15d1))) (q (q (w 0x9141638b05042a 0x20ec2e988070482 0x144c288858b0f9e 0x2c160bd8139061e) (w 0x174c0ff80ed0b29 0x5ec2c587cf1076 0x1ac43ab8735160a 0x128c57645958eb2)) (q (w 0x87c583c761160b 0x2c263ad830d0426 0x165441d82c7100d 0x144c3af8b090b16) (w 0x5ec390876510a2 0x11c451945958de6 0x84c10f87610652 0xa6454f4b0b8eb6)))))) (q (q (q (q (q (w 0x162c2238b0908b6 0x7fc2b587cf11c2 0x1bcc0bd82c71616 0x144c3af89f9084a) (w 0x1c842ca85110ec6 0x2c363858af70db2 0x2c34585889b1485 0x5ec2ca85130ebe)) (q (w 0x2bdc36c86f30e16 0x14f406c45958e42 0xa1c44c86e3003a 0x20ec3e181ff040a) (w 0x2c242c5858d0f9e 0x137c46384e5022a 0x8fc1208245058e 0x1b6437986b10eb2))) (q (q (w 0x1d7c214875715ee 0x14443b1875d0a26 0x1c842ca876510a2 0x20ec37988070e16) (w 0x144c3af8b090b16 0x1b6439088510eca 0xca206cc70b15ee 0x36429ec175065e)) (q (w 0x14443af87630852 0x1d74385875b0a26 0x10a44fc40d98b2a 0x14443af87631137) (w 0x16543ae80d90a26 0xb7c33340d98e16 0x1c8438580d90b2b 0x231e17c868681b3)))) (q (q (q (w 0x2332521c2ed15f1 0x85c5834af99232 0x231a583c2130eb6 0x128c43d48c780ce) (w 0x23e40cc821b0ec2 0x741098b07118e 0x1d6439a820503fe 0x5ec22086b10eb6)) (q (w 0x1d8411a8a329613 0x1b32585c45b08ba 0x1d8452186b30946 0x13aa585c45d1616) (w 0x5cc1ff85c70be6 0x171e22384fd0a02 0x2c2c3b082311465 0x171a585c45b08ba))) (q (q (w 0xa1a586c7c311c2 0x171a584c17b1612 0x15fc41d87e70bf6 0x1d94586856b1612) (w 0x2304120817b0ebe 0x1d7c3b18b0b058e 0x1d5c06c85130a22 0x1d943858af70db2)) (q (w 0x17ec56742418de6 0x1bcc0bd82831076 0x1d8c5858af70db2 0x1c2c289875f0a22) (w 0x267c12080d90eca 0x11a43b042418de6 0x1b640cc821b09d2 0x231c00e88f88b8f))))) (q (q (q (q (w 0x1ac43ac8735050e 0x7441d8ada803b 0x8140ff8b070b8e 0x1bcc3ae84290db2) (w 0x15ac3e18ad8803b 0x1d6c19486f3003a 0x255419d8744803b 0x171e36c801900e2)) (q (w 0xfc0358acd12b5 0x7fc58385c711f2 0x1ac43ac8735040a 0x2bdc36c86f30e16) (w 0x171e3ad84290652 0x1cc3a283791605 0x171c2b78535023e 0x139400e82a504fe))) (q (q (w 0x8fc16482c709be 0x1d5c57b86d90de6 0x1d7417c86870852 0x14443b185130ebe) (w 0x1d1200ec0d90e16 0x1d6c02e807312e6 0xa74293427f8db2 0x160c08f828315d2)) (q (w 0x86c50585ad0aa6 0xdc41bc87610e8a 0x6ec1658387117a 0x80c1028b07036e) (w 0x1d5c35887590e6a 0x1d8c289875f0852 0x1efc14441bb8a22 0x740dd856b105a)))) (q (q (q (w 0x9fc3b286d90de6 0x1d7406c82f90d0e 0x1c2c289875f0482 0x1d74214853d15ee) (w 0x14443af87630482 0x76385875b0a26 0x6ee03680670a55 0xaec5218afb0d65)) (q (w 0x261454f42418572 0x14443b182410abe 0x364385875b003a 0x3660dc81fe803b) (w 0x130a0dcc0bd04b9 0x2ba429342418946 0x14f63fb820084ff 0x2c022e3c4291439))) (q (q (w 0xadc35948c186f2 0x7c424b48c78566 0x12ec52d499f83ca 0x8dc11986b29487) (w 0x7418086d894b7 0x9ec13c851e959f 0x2a7c1b4818095b3 0xb6456e41818abe)) (q (w 0x22f256dc4f10a3e 0x5b456d842d14d6 0x1c843b281f90eae 0x199a535cacf0946) (w 0x6c440b83a31056 0x1c843ab870b0d66 0xeb44154adb8426 0x18941bc86670e8a)))))))) (q (q (q (q (q (q (q (w 0x84c56d899f0466 0x2bb439087570e16 0x29ae53584a30eb6 0x2bb256dc3bb1199) (w 0x2bbc251875b13a6 0x2b3c0fc870b14d6 0x17be56a85ee93a7 0x1d5c333847d095d)) (q (w 0x1c843b0870b043e 0x13aa333c9d3159e 0xf5627e850107aa 0x274e3af85130e15) (w 0x29ae23483bb0989 0x902333c66713a5 0x108446383a303da 0x16441f988250abe))) (q (q (w 0x28ec16c83111066 0x1c2c57784a3003a 0x2b741098aec95bb 0x1c2c579875b0946) (w 0xfcc4194add8eae 0x292c5664af78abe 0x1d8c57b88c703ea 0x20943b0801d0a22)) (q (w 0x1c2c16c83110b22 0x2b743b0821f0eae 0x2b3656787210cce 0x16542888af70ec5) (w 0x743ab870b118e 0x1d8410f870b15f6 0x1c843338acd15ba 0x13cc51f4595959e)))) (q (q (q (w 0x1c2c2ca8af28ccf 0x165639087571122 0x1652448c2591299 0x1972463c01d05ea) (w 0x15dc125494d8546 0x2b3610e88b88aef 0x115a3edc7db0845 0x151407f4acf8656)) (q (w 0x1fdc10240ff8a4a 0xf923fbc11d0a8b 0x15da56ec31b063e 0xc4a057c153015e) (w 0x24dc4b34577844e 0x184410493781ae 0x2bde19688b095e7 0x142a57dc5b113fd))) (q (q (w 0x2bca580c32908ee 0xeac3164af3843a 0xa12516ca2d0c46 0xfe43204b038af6) (w 0xa8406588c8960f 0x141c1b4840c9613 0x8dc2624b0b8a12 0x19f2586c3b908e6)) (q (w 0x9ac31e4a6394c6 0x235c320426b9146 0x5d456748d79146 0xf6c3df88a8959f) (w 0x12960e284a49153 0x324587c0730239 0x2a4e0098a929623 0x57a589ca270b79))))) (q (q (q (q (w 0xc4415582a905c6 0x17e258ac21f0fea 0x2ba58bc233046e 0x215c3c14b1984ce) (w 0x2c7610f876e9637 0x2c7e3a7850f0ea5 0x186a508c7831421 0x153a590c6310546)) (q (w 0x87c4b1460f8c1e 0x2c8e11b8aea92c7 0x292a3bdc50f0ef5 0x24fa592c9630b8a) (w 0x169a2e2ca4b0b8a 0x16fc525493f843e 0x209c3fa45bf8756 0xffc2cb4b279496))) (q (q (w 0x5ec5338ac89653 0xb8c0ce82b094cf 0xc44189820305c2 0x13ea158c56f0b22) (w 0x142a595c4370866 0x20fc55a4b2d88ce 0x2cbe1718526907f 0x2cc609c883f0625)) (q (w 0x1d4a0fbc2d903ed 0x11ac2624b338a22 0x8dc23a8a9a966b 0x2ce613280ae966f) (w 0x1bfa2bec57d0511 0x52c30a4b3b9496 0x16c40564b3d8286 0x5ec0cb40ad8b4a)))) (q (q (q (w 0xa8c1fb8500832f 0x2d064138a4a967f 0x1d524a6c94d0ce9 0x29ca5a1c6f10546) (w 0x19925a2c6e50546 0x13bc2834b478286 0x141e097866089df 0x2a4a5a4c5110e09)) (q (w 0x2b243474b4b83ca 0x144c5484b4d8d0a 0x144c3c94b4f9426 0x1d7a5a8c5030e32) (w 0x29ea5a9c7630a1e 0x1b7c3154b5585de 0x1b7c30e4b578f12 0x1b7e5ab85130e26))) (q (q (w 0x2d5e38485130e9d 0x1c4c38b8a810e35 0xbbc1768a7c9503 0x1c6c289879485db) (w 0x1a44289867e96b3 0x4bc09b861496b7 0x46c5a6868696bb 0x17242de85530b4a)) (q (w 0x2a2e5458692969b 0x2d7e37585130df9 0x2d8638b81bd0f21 0x22fe5ae88bf0c2d) (w 0x2d7638480730cfd 0x233a0bec17d0e2d 0x19a2467c1b7093a 0xdfc0b0412b8256)))))) (q (q (q (q (q (w 0x194c0a4872c96c7 0x141e09c850696cb 0x18ca524c1391491 0x25c64b88133025e) (w 0x1e2a5b3c3ab1251 0x10243aa4b69865a 0x29743484b6b8c8a 0x2db6204871a94bb)) (q (w 0x23c431981470c29 0x23c622e8728828f 0x1eea5b6cb6d0c7d 0x107c2108b6b0756) (w 0x2dc61bc895a96df 0x21825b9c05d1019 0x144c38b4b758bf2 0xcb43da4b778f22))) (q (q (w 0x2d560b68b5496f3 0x2de2536c4a314d9 0x144c3c44b7980e6 0x1f645b74b7b8e26) (w 0x2df620d80f30232 0x47408c80731405 0x136c29d83ee96ff 0x11044978345135a)) (q (w 0x374071815c935b 0x2e0e1d188309703 0x11423edc3ab0fb5 0xeb451844518876) (w 0xfba5c2c5bd1463 0x73424d4b87868a 0x4c0078a7e9713 0x2e2e487871694ff)))) (q (q (q (w 0x1fb2208c41107d9 0x88425c4b8d868a 0x17f25c7c45d0766 0x2bbc38545fd8442) (w 0x203e40782009723 0x2e4e32983f90ec1 0x1c2a3f9c7f30ebd 0x2a925cac63f07f2)) (q (w 0x1d525cbc3c910ae 0x18ba5ccc63100ca 0x7e446a43198632 0x2ab621d8aac91ab) (w 0x2d52454c27d1151 0x112443d4b55856a 0x1196219846490f7 0x2bca53dc16d14f5))) (q (q (w 0x4d45614af3826a 0x23e60a988f89587 0x2682521c16f1485 0x8cc5214b9b8892) (w 0x2e761d683909487 0xca25cfc3d11111 0x7940e94ba182e2 0x2e9620a88ea9747)) (q (w 0x1a3a5d3c32b120d 0x144430e4a8d951a 0x18fa5d5c62f1753 0x2ebe32a8bad8a22) (w 0x2ec632885130c7d 0x18aa5d9c0c91259 0x6f60de8b610442 0x19c2201c4030e15))))) (q (q (q (q (w 0x1cd25b0c6930252 0xff43284add95ba 0xd343854bb58ebe 0x1d741fe864e869b) (w 0x189c09586888e17 0x2d84329412b917e 0x2d860948668917f 0x2ede20483b30c25)) (q (w 0x1acc53983f70d6d 0x295652a867e8d6f 0x284e50985111421 0x29ce3c685110e25) (w 0x2ee638685110ee1 0x1c5a5ddc05d1169 0x2efe3cb8bbd8a22 0x1e643b083f70edd))) (q (q (w 0x2f0e288871a9783 0x2bbc1a64bc58f36 0x2bbe5dc8bc507ee 0x100c5ac85131769) (w 0x1c34289876c978f 0xf241bf8b7c9793 0x2f2e1bf88de96fb 0x27861e689e10665)) (q (w 0x2b2242ec0dd10b9 0xab435e4bcd8756 0x1a9c1568638979f 0x141c524868097a3) (w 0x7fc49f82049493 0x1fd44788500927f 0x17242e085930f86 0x52431f48f18846)))) (q (q (q (w 0xc0c5244bd38e0a 0x2f5e03b8a7497ab 0xe6a5ecc4090c81 0x106c1f38329076e) (w 0x184a5edc07706f6 0x117435e85fd055a 0x1a3c1568ac297bb 0x2f765ee864f0c52)) (q (w 0x200c5efc5490239 0x2f8610f83ab00e6 0x184c401806117bd 0x184e204821f176e) (w 0x1e0a5dbc5bd083d 0x15a4188477b8ef6 0x1c7c2d387da8ad3 0x10242fe861f17b6))) (q (q (w 0x1ca4320868108ba 0x19123edc0bf0e4e 0x193431a8bdb17c2 0x2fc5ee86bd055a) (w 0x2f845ed8b6a97bf 0x102432686350c26 0x2f843a64613817e 0x2f7c3bb868f17b6)) (q (w 0x39c3ed861317ba 0x4400482f50606 0x12bc30a40e7817e 0xf041c046138c3a) (w 0xec25c43818836 0x185603b83248077 0x19841d580f91699 0x2f5c2d3871f083e))))))) (q (q (q (q (q (q (w 0x1444395872f154a 0x1c9c2fe861f0a26 0x144439747778d02 0xfdc2ca8aa50fb7) (w 0x1ca4382845d0eee 0x26ec2ca47778e4e 0xf0419588df083e 0x185420d839b16a2)) (q (w 0x19921cdc37b00ee 0xe6c257c709095e 0xec1d183ab0c26 0xe6e22e821f0bfa) (w 0x2034309cb330e11 0x22dc249843d0b7e 0xf242168b5106fe 0xfcc1fb859507da))) (q (q (w 0x2410f845d0736 0x16fe43588328737 0x14443c6486b843e 0xfdc2ca83ed0792) (w 0xe6c389886b07e6 0xbd407383030eee 0xbd45ea82fb0012 0x1cac089872e81cf)) (q (w 0x1cba1cdc5130a22 0xdc4288841b079e 0xe6c2d3871f10ee 0x1c14004830317b2) (w 0xbd45ea82f50d4e 0x2ec21cdc0e705f6 0x2f443228baf0226 0x10b45b88b508227)))) (q (q (q (w 0xab41d581128eef 0x117410f86bd0076 0x217431c41138012 0xfcc1fb84090b2a) (w 0x1652089c2f50226 0x16fc1f983f70666 0x1c4c2e585110f1a 0x39c17d82f50226)) (q (w 0x2f54004839b043e 0x185438f40e785ea 0xaba089c3a30756 0x46c0dd85850182) (w 0x85c2a9815f0aaa 0x24f42e4826d0436 0x108c2b288f10076 0x1c742fe861f0226))) (q (q (w 0x1ca422e86a50e4a 0x1cac081868117b2 0x3cc004827d0a26 0xfb42ca41138e0a) (w 0x1c7a136c3f307ee 0xe8c1d5832b120e 0x109427285650fc6 0x1cac39784e309c2)) (q (w 0x2ec13685130a22 0x44c35380b90166 0x2f54394845d0e0a 0xeac1ce84ae8227) (w 0x87c22e803b0746 0xbec089804d00aa 0x16fc07382f50012 0x2417d8113043e))))) (q (q (q (q (w 0x2df2157c0e705ea 0x18d45d78bb1071a 0x2d42199c0bf0c9a 0xfb41e4842d0936) (w 0xfdc20485950666 0x14c08182af07e6 0xbd417d80e700aa 0xcce0598638855f)) (q (w 0x1f8a1c6c1010c71 0x109421584e5174e 0x12bc3bb84e309c2 0xe3408580b90176) (w 0xec15683a30756 0x16fc10f845d0d7a 0x17321c6c009043e 0x2ec1e486a30a22))) (q (q (w 0x10242ca833304da 0x44c157838d07ee 0x9b617a82fb01ce 0x50c09c83030cb1) (w 0xbd4073811304da 0x244c08d40e785f6 0x3b4329411380e6 0xbd4396867105be)) (q (w 0x39e07382fb0e2e 0x1cba136c1cb05a1 0x2d42157c72b0a1e 0x1c22168c42b1122) (w 0xc0407343338a22 0x1c7c09c868481cf 0xe6e17a8bd4871b 0x18c43d183b31055)))) (q (q (q (w 0x1cc453a8bd7010e 0x161618086e8895f 0x1d541d5882b043e 0x1c6c5ac8675095e) (w 0x148a257c73105f6 0x21a44ca45bf86f2 0xdc41bc87551496 0x2d645e283cf0836)) (q (w 0x1d9425785e705f6 0xbd4073878f0f32 0x2d645e58bc4895f 0x2a945e245cb85f6) (w 0x172c2f380dd05f6 0x12be0738787095e 0x1cc56485ab0561 0xcb41c18585043e))) (q (q (w 0x1d9453a87550756 0x1e3c3c286cb04fa 0xa5405f8b7c8563 0xf241948aab11d6) (w 0x40c34b86750562 0x1cc43cc8787009a 0x16fc3aa42b185ea 0x152408d805d00e6)) (q (w 0x161410f83110b16 0xb7c4f082f50e62 0x179c43386970cea 0x1c6c5ac8bc50562) (w 0x1e6425780f305f6 0xac617a80e70e62 0xac409c83030d2d 0x39e17a80e70e62)))))) (q (q (q (q (q (w 0x15da158c05713e1 0x79c53d43838556 0x22f20f3ca6d117a 0x28ca257c15d02b2) (w 0xa6422d8297032a 0x17043e184ff09f6 0x128c28f84e5083e 0x6ac0da82968aef)) (q (w 0x16162518a3310f6 0x2bb20cac297032a 0x84c22482978a3a 0x18e22dfc2d91066) (w 0x2174204841b06fe 0x172e1f983f70b2a 0x19522e6ca210e3d 0x28e231cc6510a1e))) (q (q (w 0x16f438f85a70b9a 0x1e222dfc41f0b7e 0x2d42374c78d0a1e 0x10b407382fb03ce) (w 0xeec25f47778602 0x1f0c27d845b0dbe 0x107c2de85c10b4a 0x244a1ddc00907ee)) (q (w 0x2d6c5d88b7f0812 0x16545528303017e 0x145c1bd8b570776 0x1374194815b09ca) (w 0x10ac42b841b09c6 0xeee17d82d10012 0x5ac0b7823b0891 0x24341cc83290772)))) (q (q (q (w 0xf7c195832d16ae 0x112620f85bd0b62 0x16a4559830316b5 0x2d5c19683df0b6a) (w 0x11241b8800906f6 0x2dec1e083c90b2a 0x112607382f505f6 0x11240b18161169d)) (q (w 0xeec1e4859507ee 0x39c17a82fb05a2 0xc04215877713b2 0xeee455839885a3) (w 0x2fc5bf8a510cf5 0x169428f857709e2 0x84c12c85370aa6 0x12bc2e485bd0b7e))) (q (q (w 0xdfc20f81e11396 0x172c468832906e2 0x128c17a88570836 0xc04004830305f6) (w 0x112607382d10eee 0x65428f8ad905e1 0x2fc26b84db038e 0xfdc1c08493092e)) (q (w 0xf24257859506fe 0xbec1808449079e 0xbd43bb82d10946 0x13429142d181ce) (w 0xbec5a8444980aa 0x128c20b84928a47 0x39c21685230aef 0x2ec27145bf85a2))))) (q (q (q (w 0x44c5ad45cb8172 0x1a8a089c0f30206 0x2d5a33dc0170a26 0xfdc33d84490226) (w 0xbd417d80090b2a 0x4645ad411385a2 0x112620f85c90aa6 0x2fc22484091761)) (q (w 0xc0c48b885711d6 0x172c07981130792 0xc0416885bf0856 0x154029881a8227) (w 0x44c07382d1095e 0x29f420b899e80a7 0x13c40ca8585035a 0x2cc05d85cb09c2))) (q (q (w 0xb4407380530172 0xe6c18085bf0226 0x1561dc8ae080a7 0x18d2089c0dd1549) (w 0x27420cac693179e 0x10f425f42d18022 0x87c41a439b8876 0x114429d44498fea)) (w 0x8a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1425454),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(14,117660227911766),(27,128106460790951),(29,34155991763778153507848224),(33,3367548648892260790728930442054176270729756678),(34,100957481266335730660638790),(36,1094503917570736158),(41,9150620989088540336225),(42,132505043869835),(44,133605830910133),(70,34156139369260888915304480),(74,113808983597127),(75,132506923598041),(86,68623707732133345900019043124610875426),(87,282270278373146871828672757766),(97,819742003734659211),(108,11142099159290017587238),(115,9150666050926625734753),(116,117659959279767),(117,963886330949066886),(118,544988885588344857),(127,163425615864559321056148537350),(135,127008895525063),(136,25942769221037435847080815516898551768567796441114),(137,1094500068206502035),(144,4464634536726706454560),(149,10604380193),(159,11806208973588706598929),(163,9664471073),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(185,194621209395299),(188,2089335797133173826439968242941962),(190,8855274904080005603375),(191,1396214294534086678),(192,9187573055373639614641),(193,10847144912192706764806),(195,136904835916004),(197,1044962120432017583),(198,1040455772629491847),(199,972895730301067431),(200,819750800968704134),(201,1035929631336022183),(202,4868169530502621550888429625278494),(203,108202698242195238399959087),(207,819708462119526417),(215,4868293345967603203088656224075916),(220,950361788171845811),(221,122406174417886809864421391),(222,594281947880267333963476230187),(223,10994736881380184383498),(231,837765199746654346),(232,1053944579064430763),(233,1053937981860438154),(234,1053944578930204810),(239,7933032281490435760271),(240,1085496717242679497),(243,74962330125735402235445422),(250,129206173802669),(251,8707655931444491026493),(274,123616834470152191827386402),(286,279794095952431733781381193750),(288,132506923434160),(291,11437499272096421175318),(293,11289920815357093109778),(302,837769598330101906),(303,1089971177462849682),(309,136351656190009),(310,129207784300683),(314,851282596369686674),(319,16616688722534411402086030355577626634),(326,837771247530205330),(327,833261599850815622),(330,129206576603278),(331,132506453516464),(343,133056612008000),(344,114363102224523),(346,16712081601),(360,1089988771125354635),(370,6775144348107096136484854834585618),(374,124807523311784),(395,113804889874447),(396,8929151952371149299727),(402,1058460275534053515),(407,127008761258150),(408,1090003616613032137),(409,113262180851790),(410,12027736546106405347334),(411,12027736550504451858438),(419,968388282986668167),(422,963872582959571002),(423,8486475169637500305608),(424,1035947225669755014),(443,1486246156249423882),(448,61056435924611024069853206),(449,11806461178465904492561),(451,1094503917571096746),(452,133604220297363),(454,7600923336364719194145),(459,8523422700980246069390),(461,16175112400),(471,927820695659610193),(477,1085492868415045830),(482,1589806406348177440),(483,1040450275608092807),(490,113652751966364216383176756),(491,8412683685340961161351),(494,10551929453568162258958),(513,1117010367815032890),(520,136353871970454),(531,16242262243),(533,15705358563),(534,16242229475),(535,4316799350066922192914),(536,16643727447),(538,1639370194860736556),(548,34154552733070276633559054),(551,864744459064320025),(552,9150666051479267909830),(559,1121528809910419486),(560,289712427268365146958739079202),(561,13282160193960348811304),(562,297137347494716228791800496162),(572,1080992019110232232),(573,74962293209726508034818248),(574,16644751449),(576,1121528812326559913),(577,1044962121035997319),(591,1040450275608486035),(592,269902968788123804504984715298),(594,1085496717980688557),(597,131957302050987),(601,911186135677808726171221499951),(605,132506453680273),(612,931039112868091513011654033446),(615,7626953570371634206016490371997718),(627,13872496542212319518776),(628,8560329705972183711912),(629,1675403390463148084),(631,1121529913448792245),(634,74962330121231250302075052),(641,15704998003),(643,105559626096671),(650,213862662881338),(656,14351864145614343323654),(657,16242262199),(658,14647012050793696149510),(659,14315123789751604543522),(660,2312442300355490579888528234397714),(661,14942159955973048975366),(662,15089733908562725388294),(663,15089887040847405711394),(664,1508763056686546982),(665,3023169),(666,3514655),(667,3547439),(668,819750800968704143),(670,1292559484488859662),(671,3449113),(672,3514649),(673,3547417),(674,1292558934397468686),(675,3416349),(676,3383583),(680,1116998272918749241),(681,3547423),(682,14499591230488700059682),(683,14794739135668052885538),(684,11142297321521979711530),(685,217710953578554),(686,224308023345210),(687,136905506881720),(688,3186983),(689,1121523315305275561),(690,36574286156395326617550880),(691,3186987),(692,19647258394225192691089440),(694,3481903),(696,1950085030084919310),(697,3186995),(698,3579028655864109285398),(699,132506923581595),(700,3055923),(701,2892087),(702,16624574905800796888285198),(705,3547447),(707,1121528814138753193),(708,80273610948675),(713,3547457),(714,117660630597718),(715,14315123807345938333762),(716,1121523315976560841),(717,15052993570294320398402),(718,3318087),(721,3252579),(722,3383631),(723,7600923336362504347663),(724,3481935),(725,3514703),(728,3383639),(729,3449175),(731,3514711),(733,711649014735487006),(738,4169450606599229530144),(739,73450914551752541345202310),(741,133605830647955),(742,8486466157489234174016),(743,1080944184179867760),(745,3383655),(746,2941263),(747,1400676665629884454),(751,11437508310082001494038),(752,3383659),(754,9187523510829668040878),(755,1116972981198831736),(757,927808048926761015),(758,24181431311148993462222862),(759,202866405539872),(762,222109201236019),(764,1026919683100868776),(766,34155991763778151293124625),(767,11806208973589243494429),(770,1040456872208490638),(771,4464634531228745654297),(772,936862535436583047),(773,24181431311140196295327758),(774,13577348635934461657136),(775,1292595222710714416),(776,1040445877024571527),(777,133054732910670),(778,1058460275534078091),(780,118761685868742),(796,16242262040),(797,1094493471136932041),(813,136903694680245),(819,9187559541273404022956),(828,1053937981860438159),(838,963883576465236046),(844,9187577560622870356153),(845,16926990841650492131713038),(847,819735405792378934),(849,837749804301860922),(851,864771402066083904),(853,1445722007819452472),(855,927821796849270862),(857,963869287847886934),(859,9150548929847785488473),(860,109960961802374),(862,299615645461891771489036132384),(864,596758433233301074223644999712),(866,117651435413527),(868,136905372803300),(870,133606502006965),(872,972895730300936330),(877,972895730904776839),(878,2150183023526277184971203076702218),(880,1445681871819456526),(881,117269494144196338226946082),(882,819754099772031030),(884,133056612319334),(901,1035945570160394329),(906,31435871654542306642878486),(957,16242262245),(974,133605160050886),(975,783705507583754289),(976,1044962120431968431),(978,12322934001327489499206),(979,1080930438539124793),(980,15302598865),(981,113813011112078),(982,911181903773496907051444265040),(983,11142049619144025038865),(984,2629919),(985,1445673074652561430),(986,26599578080260235488075790),(987,1117019159009239136),(988,3088695),(989,136355548889177),(990,6420237140058287759494),(991,117659958239255),(992,1292568830941724704),(993,3449209),(994,8539496118570289373311757392994342),(995,1445722008624889912),(996,36574286156377732283760672),(997,16644776145),(998,73450914556265487358607560),(999,3383599),(1000,299615645461932312132019552281),(1001,36574286124865180886564896),(1002,12986944725439260139551),(1003,13872496542763753201752),(1004,2892063),(1005,133053792387131),(1006,8597218685024632193230),(1007,29319698004843549425926166),(1008,36573843430029008950460454),(1010,8855148803293056737310),(1011,3481959),(1012,932356186829086859),(1013,134156727894231),(1014,1026940025945243790),(1015,125358353014929),(1016,3023151),(1017,128657222615129),(1018,11806425149669892284448),(1019,14206428078128464511811598),(1020,1080925487582650427),(1021,103370832354878964826816527),(1022,864744459064320017),(1023,1058472916629209118),(1024,86871082803233),(1025,1020099166546597742856454406176),(1026,1094477525801844870),(1027,11437526296992653131814),(1028,9150449805020680085568),(1029,118211527385238),(1030,125358218756238),(1031,14508844018487257410519054),(1032,10551974489564368805902),(1033,837771247731761298),(1034,16375980203),(1035,132506923630800),(1036,111607544397852),(1037,132506923385002),(1038,136905506832562),(1039,132506923581642),(1040,19647258394216945615552526),(1041,12952387614),(1042,3514721),(1043,2892097),(1044,176478126473248),(1045,3579028674007930372125),(1046,3449143),(1047,157786428801056),(1048,1040449725382910154),(1049,3579064702805016444960),(1050,1445681871819423758),(1051,15369502906),(1052,100059853537310),(1053,3383607),(1054,1445722008624758840),(1055,11843201539279130247199),(1056,19647073926779507122053142),(1057,2810167),(1058,1292563883072208918),(1059,2810143),(1060,136904500256983),(1061,106115086336030),(1062,2547999),(1063,1292563332980850710),(1064,9150548936445525671993),(1065,1117010367546597430),(1066,2892119),(1068,1876156),(1069,16309330098),(1071,7084265876919165763648),(1072,136905506963634),(1073,1094504467595583658),(1074,19647258394225192422604814),(1076,2892111),(1078,136905507012824),(1079,2744607),(1080,1089973372055986237),(1081,19647110820264355939139598),(1082,14508844000472858901004302),(1084,132505111175335),(1085,9150670557827942449320),(1086,1035930179480633371),(1087,16711983288),(1088,132505715417264),(1089,3481969),(1090,7637771781922016583734),(1091,11806208971939372072977),(1092,1053957775351300234),(1093,7084382987553988771984),(1094,968387732895285383),(1095,73450582312183234219262006),(1096,133605830877331),(1097,2028404384168011861222355525255174),(1098,1693488165703065656),(1099,6862832853051513225232),(1100,13872496542762679066649),(1101,1121529913650503862),(1102,19647258394225192691040270),(1103,936862532081139847),(1104,4464580488031405129753),(1105,136343804387383),(1106,1121529913046163637),(1107,62871780391747587306209334),(1108,86867257516055),(1109,132506453680335),(1110,13872496542762075086873),(1111,36574286124860781162135577),(1112,13208332681418425950255),(1113,1085481323139809415),(1114,129206509420686),(1115,129207784038539),(1116,11806461178466844147744),(1117,13872496541113814548536),(1118,132506923581610),(1119,131951999451169),(1120,8670996659617236730030),(1121,7084261359569871495198),(1122,118211057508499),(1123,14362820694),(1124,19647258430258388293386262),(1125,125358755668167),(1126,1085497268072218825),(1127,71635164107590728847581198),(1128,129206710821018),(1129,1080959577744744497),(1130,1080969473349263407),(1131,136352327213111),(1132,1040445877025054862),(1133,8486470663288824971407),(1134,8486470663288824971398),(1135,133605092835482),(1136,3449191),(1137,1040449725315760270),(1138,114363102093451),(1139,118211594215559),(1140,125358755684502),(1141,125358755692694),(1142,15302598855),(1143,105563787100214),(1145,864792845495984296),(1146,75264635363109006095352008),(1147,151046518514938761147261861910),(1148,2028404386284037923462673126735878),(1149,1067455927970775194),(1150,136905573728361),(1151,1035858154019414040),(1152,12987016787981636993041),(1153,1099011914909311159),(1154,133605160050838),(1155,129206576603334),(1156,1585320400987095065),(1157,136905573990569),(1158,1085481323207401670),(1159,1080982122229792827),(1160,26599578134303431016529942),(1162,1103514961828012178),(1164,127007620407462),(1165,1099011915513651410),(1166,16926990841650492131688462),(1167,36574286084320138514333728),(1168,4169401058206027431950),(1169,1121528813870252208),(1170,29319698144468883111936022),(1171,7626978365443625745080110658355225),(1172,1292586425275514912),(1173,29319698112917294823981070),(1174,10551803340134145040406),(1175,1040449725517127830),(1176,571996609764109550677930729494),(1177,1589814654229102662),(1178,29319698112943136233275424),(1179,26296202859679909463449626),(1180,16926990841650492131721238),(1181,26599578134303431016497166),(1182,29319698112917294823981078),(1183,747778050492341194612722188326),(1184,98416425255046),(1185,8966135548799832473746),(1186,133605831139506),(1187,133605831139509),(1188,16616688737389691836617105506075492358),(1189,1062978719843852475),(1190,1116992767508553756),(1191,134156593365165),(1192,8966135551548611543186),(1193,133605160050823),(1194,8523413684433464967302),(1195,114363102478471),(1196,1040445877024710791),(1197,8670987639222433071242),(1198,1040450824424702118),(1199,8486466158589753508040),(1200,1040455773166624934),(1201,111225344855148633803726895),(1202,127007620407335),(1203,10551929453568162258970),(1204,69823804979453883109982342),(1205,13208413754460270772294),(1206,9187564043226314375342),(1207,1121523315976634537),(1208,10603995169),(1209,129207918780558),(1210,963870386419318807),(1211,1121530463808970968),(1212,963872585442344983),(1213,136904768413877),(1214,3579060207452397182998),(1215,1121528814071783651),(1216,3579028681705518268430),(1217,29319402960531605655117841),(1218,15638233305),(1219,129206710657163),(1220,129207784562858),(1221,11437373169657520209951),(1222,129206173147179),(1223,1044962122311327951),(1224,1035926881885814886),(1225,26599578134303431016529945),(1226,100949475365906288218857546),(1227,1040450275608510671),(1228,1121528814205984976),(1229,10551893412126692425745),(1230,96718234826095207838384153),(1231,129206173704365),(1232,132506453745840),(1233,1121529911972421813),(1234,118761685827607),(1235,12618009843415447429145),(1236,91819019985034),(1237,2271889873848535090615370251567138),(1238,614091710584567810178229362838),(1239,1044962121573064870),(1240,129206508961863),(1241,128107534688406),(1242,34155991687204313848217632),(1243,118211594018951),(1244,3579064702805016444957),(1245,1589819052812550214),(1246,827042477460455760500823244872),(1247,1445686270402904102),(1248,127008760782983),(1249,1085494518957547718),(1250,1085494518957662409),(1251,8966203116541158547657),(1252,132506990485703),(1253,132506990485680),(1254,1085495067505336465),(1255,1040456872678277270),(1257,128657223270486),(1258,1589832798117167152),(1259,133605830860978),(1261,10671095862),(1262,103375628089503363965288518),(1263,1035927976296177703),(1265,9150620975343235571742),(1266,846849518089030855946956030024),(1267,176478126538784),(1268,3579064702805016510496),(1269,8892371093253520957623),(1270,1121528813870399654),(1271,127008895590599),(1273,1040450824827379878),(1274,1049465171377447046),(1275,1121528814205796553),(1276,1121529913650462902),(1277,711647911263723535),(1278,927828394320977935),(1279,12617969311018801094687),(1280,105563720646689),(1281,927843788423544859),(1282,1080966175754420251),(1283,160949132097932079029763121166),(1284,26296202859679909463449614),(1285,12322934001327489499150),(1286,7600923311624432263215),(1287,711622073411887134),(1288,1089970077414260850),(1289,1089973376486047912),(1290,1121514518809747640),(1291,1117025764334076084),(1292,864790096045736000),(1293,1585320400450224145),(1294,8523413693231168536710),(1295,1094503917571063974),(1297,1094503917638443174),(1298,1117025764266959021),(1299,1860043827621675046),(1300,129207784284330),(1301,129207784300717),(1302,1080977169931051089),(1303,36574175471427282584936465),(1304,15237447497483620065294),(1305,132506923630768),(1306,73450730012249808406995078),(1307,16711983318),(1309,136905507045564),(1310,53199082463660704275710088),(1311,1099010266178748588),(1312,7969961829223346978962),(1313,136905372311697),(1314,12281397278),(1315,711635268088307742),(1316,105563720261665),(1317,1585329197751590944),(1318,13577348635934797389872),(1319,111225640025577860217970735),(1321,1121528814205984944),(1322,133053390503966),(1323,711604479078096926),(1324,136905036882101),(1325,8892294512816187121750),(1326,133056611729438),(1327,1094503917571219657),(1328,8855364996965891448886),(1329,7600878300365559554063),(1330,134156593750204),(1331,255041945181199821217651351566),(1332,837769590141607959),(1333,1085494517279621265),(1334,8892389113697733558444),(1335,255032272593907155633241767950),(1336,9150675058121249792105),(1337,133056343523430),(1339,1053967120931905690),(1340,819742004003135622),(1341,1117025764669620397),(1342,124806650757288),(1343,1026919682631073959),(1344,931005871798895159290219675704),(1345,123615100178952994481725446),(1346,8634121186418619629703),(1347,136903225057464),(1348,711635265940561950),(1349,8855148803289835233310),(1350,8486430102296889712670),(1351,1121521114201645228),(1352,1053941280395296874),(1353,1026919682631098536),(1354,927840490828922958),(1355,8486430115490425069607),(1356,9150620988537844391975),(1357,1085495067438088337),(1358,837768498281513075),(1359,136905507012792),(1360,1585400116922744864),(1361,75264524642109965081100456),(1362,133605965357206),(1363,134156257861819),(1364,133606300901577),(1365,133605092892873),(1366,16309362903),(1367,34155733428273785071722518),(1368,12322780866295170981919),(1369,100949106358957323512569887),(1370,11437373169657520111647),(1371,129207784399021),(1372,11806425149670160719904),(1373,11806208974138932191257),(1374,11437247068317056942099),(1375,927794302950825999),(1376,23878056036510077672480790),(1377,2398328957001978265617),(1378,16711983320),(1379,8855301948225745174700),(1380,12322888959833724805134),(1381,7895918079570966880271),(1382,96718529974000387191210001),(1383,127558851551271),(1384,963817603619627039),(1385,129206576603151),(1386,235851754373152),(1387,114363102445583),(1388,15839207605),(1389,1085497268072161425),(1390,188030850195478),(1391,129206576603271),(1393,1121530463808970936),(1394,1396207697397170198),(1395,1121529912375124149),(1396,117570471175457090184601610),(1397,1085496718316142761),(1399,1117025762857664601),(1400,1396207697464320050),(1401,2398346971400487747601),(1402,1022632166377712273343293677590),(1403,108202661326189092844003375),(1404,1085497268072161446),(1405,15237406969485557424159),(1406,1085495067438227601),(1407,8670996659617236861067),(1408,1121521666037842089),(1409,1589801458478759958),(1410,132506923598000),(1411,864744460742484032),(1412,26296534923593984359268377),(1413,136905573974200),(1414,1121528812259319953),(1415,10551893420373096783894),(1416,86441406191725022686732313),(1417,1589827849979445286),(1418,67132504457827065467285634022837059613),(1419,8892357563211104788625),(1420,289712426013869455805281026054),(1421,15369650290),(1422,1080916691489529903),(1423,133056612122702),(1424,9150404794861318774800),(1425,1085496718316085393),(1426,34156139337725794375295008),(1427,34155733428283682287116320),(1428,960678044181284148693388820546),(1429,206716307021912),(1430,1121528813870317752),(1431,960671696029296936800586317853),(1432,240186664156269352916145717279),(1434,1085494517749383337),(1435,1085481323140030609),(1436,282270278483854357868694290438),(1437,106394327382951211756339232),(1438,79171347292193),(1439,113643491624268673533354039),(1440,1445717609303105568),(1441,9150512902143969075257),(1442,74960116241692341310070841),(1443,927794854787293217),(1444,105565599457344),(1445,1026919682966642856),(1447,1053944579467083944),(1448,16242262202),(1449,133056612188246),(1450,133057081778349),(1451,128656686399566),(1452,136355146842232),(1453,128655343992862),(1454,7600896314764337471503),(1455,128655344189494),(1456,52778772979737),(1457,1058457524204880006),(1458,1080969471202172961),(1459,10588940058399395668000),(1460,8855473044873370263623),(1461,1117005963795832910),(1462,1116994968679555130),(1463,12987624852554332774432),(1464,8670987641971212140682),(1465,125358218756111),(1466,75264598415575460902961320),(1467,131957100331120),(1468,255042247670909137507758366745),(1469,128658297012326),(1472,1022435325195247754),(1473,1040449725315760209),(1474,13023838208638473871374),(1475,1040450275608486038),(1476,1058470170803527819),(1477,1080982122230399088),(1478,8523422702080295035022),(1479,111225640025575111036100625),(1480,133055269781590),(1481,1080981565830078553),(1482,963872581348958266),(1483,16309215382),(1484,9150512881256066572303),(1485,16175014064),(1486,12322861933837510909966),(1487,73148646126795141430788234),(1488,1638581),(1489,1053939631262097546),(1490,125358755242134),(1492,102264246001680),(1493,133053390389264),(1494,12483190808),(1495,16241868824),(1496,15704997912),(1497,86441406101644783734988825),(1498,1053959968669909081),(1499,226505905602592),(1500,16241868896),(1501,129206509420559),(1502,131953878524016),(1503,133057014612080),(1504,1117024663345430617),(1505,136351925076083),(1506,136355683713144),(1507,1117021364811153497),(1508,15704997984),(1510,100949475365906288218857486),(1511,299615645461891771488432029721),(1513,864793389546553377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2582192c0850649 0xd1424f86d102ba 0xd9c0c78456893f 0x12be05f8284831f) (w 0xb42278c0c70ca1 0x22a44ba453b86f6 0x82401581908b0b 0x131422b836f10f2)) (q (w 0x1614142402b88d2 0x19ee1fe86448b7f 0x16a36fc2ff0039 0x26e04d80a103de) (w 0x137a050c9ef0f39 0x1dde284890b11e6 0x22d21aec35d07d1 0x10f424947a38692))) (q (q (w 0x4ec32f47e38872 0x235c37648578c7e 0xc401683ee90bb 0xe361c6874690cf) (w 0x21ae3b681390e55 0x1d1c38f814b0c45 0x21ae435869090ef 0x23c639581490ca1)) (q (w 0x24c2479c0df1281 0x31c3d94913854e 0x2e1421049179576 0x25d61d680651263) (w 0x2cf432481450c4d 0xeb4417899a828b 0x274617b80089337 0x23d2146c0b50519)))) (q (q (q (w 0x31c55748f5958a 0x10ec27449d98266 0x1a224f0c43902d6 0x29243918669025a) (w 0x2886422811893e3 0x1a4a51cc4a31395 0x149a528c6850756 0x13b434c4a758552)) (q (w 0x1fd429984b28d33 0x14ce5a3871e8967 0xc4a3fcc7f90e59 0xeac5b24ae184d6) (w 0x18d409d865895db 0x2d1e153863e9667 0x18a6314817b0c35 0x1c324c1c3ad1305))) (q (q (w 0x6dc16b4b4d97a6 0x279c4ce4b6585b2 0x1d4437886450292 0x260a5bec7470e3e) (w 0x10944ad4983826e 0x1f1615187c496ff 0x1bfa5c2c9d90c81 0x18fa5d3c78b02f6)) (q (w 0x116c2e24bcb8266 0x21164228b0e97a3 0x21125eac2fd0d9d 0x5ec3e24bd7818e) (w 0x14ce299874697b3 0x2f6e33881430edd 0x5cc21a85a30bc5 0x5ec2788844886b))))) (q (q (q (q (w 0x242d1c6910f12 0x109458945e385fa 0x2f7642c83289627 0x2dd20c0c1ad0301) (w 0x11cc25f4b7594fa 0x2f863d88ab897bf 0x1cc5f1c3010011 0x2f9e2a9811897cb)) (q (w 0x19f25f4c1ad1421 0x204a2c2c7bf0b0a 0x5ec2be48138516 0x2fb6182800897d7) (w 0xdba423c84707c9 0x1a12013c031004e 0x2fbe3a286f11412 0x1d743478a090df5))) (q (q (w 0x2b2e565862497e3 0x4725f9c0630239 0x5d443a4bf580c2 0x1004203859a97ef) (w 0x2fee13d82bc97f3 0x1cba5fec32b0725 0x209c2114bff85f2 0x80c56783929803)) (q (w 0x46a567c7cf0b4a 0x3e409f8c038f62 0x1b6e07186da827f 0x142a602c2fb0e01) (w 0x1cc1c94c078d92 0x302e4378a0a9813 0xc4a23cc9b308f1 0x3e408d4c0d9052)))) (q (q (q (w 0x2fa60f28be8981f 0x18429ec53d0239 0x304e0a486549823 0x25225b3cb67161d) (w 0x2ac0238023033a 0x47408d82030402 0x252613485530a6e 0x195260ac3cb125d)) (q (w 0x11c29640c5818a 0x80c10080ab0046 0x15243e78b0f0236 0x7c4491402380e6) (w 0x69423241f19332 0xc4c4a48310834b 0x29c08c44658b26 0x2ffa053c0c101de))) (q (q (w 0x4cc32a40c19826 0x3063b880c10d2a 0x30025ffc2ff0d29 0x154c08e4c018756) (w 0x305e179872e9827 0xab460cc9e70fe9 0x108c43483929837 0x15e41254c1d8756)) (q (w 0x14942ad44eb89d6 0x2ac07b80f9004a 0x154c2d2811b1812 0x2abc012c5c90b7a) (w 0x1dc43398a4b0756 0x1d04483875300e6 0x11fc34a80c10d8e 0x292c1d580248af3)))))) (q (q (q (q (q (w 0x2a0c2ae402580e6 0x1a54363874101f2 0x14542cb4c1f88fe 0x2dc41fa82bf0a2b) (w 0xcec30a8763085a 0xec42bc862f0672 0x107c21083a30766 0x1d043c085490b7a)) (q (w 0x11fc1a981f90182 0x46c0628c1e87eb 0xde43d5805d07ea 0x1b1c3a080250ea6) (w 0x1e0c19486950182 0x17408e402588fe 0x1d4c1bc83f50f56 0x1a540608025155e))) (q (q (w 0x107a012c7830652 0x20b455a40c58812 0xd7c48343f58a9a 0x8843d7457986ca) (w 0x185606386548b2f 0x22223d7c0c90c81 0x24c260fc107016e 0x36c3534931875a)) (q (w 0x211c08f4c2181be 0x7cc05147af8f5e 0x117c34b4c2383da 0x309e240850a984b) (w 0xb460e9805705a1 0x30a632080cb0dd9 0x1bfa42ec26b10b9 0x4c45884c2b8606)))) (q (q (q (w 0x30b63ee85049623 0x27241944c2f92ee 0x109c182896c9863 0xb440e84c338946) (w 0x25bc2c3842683a3 0x221a168c47310da 0x21dc11686d71052 0x294c1d186230e8e)) (q (w 0x2a5425481f11486 0x25dc27982d10e3e 0x1ae24b7cb2d0532 0x54009800f0b32) (w 0x25bc45581f114fa 0x25dc168843f09e6 0x2a442878a108027 0x1414254848109e6))) (q (q (w 0x21b440b84bf0a16 0xca200ac39b0d92 0x5600a83b5158a 0x1c8c38685ff0cd1) (w 0x51c0a287228bff 0x1ae63648504828f 0xbec38446c98e96 0x1b2427687530a22)) (q (w 0x25be3a583288d93 0x1dda364c0150d91 0x15ba3bbc6c909da 0x1b5c54b81ff15aa) (w 0x1c243a388770392 0x144410983a30976 0x1d4c0db8a3913ee 0x1d2c4fc88bd12de))))) (q (q (q (q (w 0x13b435c48778946 0x1b243a58877085a 0x2c7a35cc013002a 0x5435c842b0eee) (w 0x12cc36b40138026 0xe343a382fd093a 0x2a5417582ff0a3e 0x229414c845b036a)) (q (w 0x2d5c2af886d09da 0x1d4438f842b163e 0x104c24c46c98026 0x6d454a84a7102a) (w 0x13b426e89f90566 0x210224cc55f10da 0x19143bbc0c70262 0x1b5c54b8841843e))) (q (q (w 0x1a1417d82fd0de2 0x1444384875105fe 0x1c7c00984990ea6 0x2a5c51348778d92) (w 0x129c25a8a8f0bd2 0x25be212874d093a 0x2aa43a3868d083d 0xc342c88533104a)) (q (w 0x87c4b78a3b05b2 0x116c14c842d0e3e 0x1a1411f898a92df 0xc1427087450de2) (w 0x104c41d8aa90602 0x29f418681f50b16 0x13b451d8ad905b2 0xc4a513c1b50532)))) (q (q (q (w 0x12d42f885930a66 0xa6438f8a27093a 0xfe41c04a2788b6 0x4c43a287471523) (w 0x1a1455484150d8a 0x1bc4182864509c2 0x122c53e8a8f04e6 0x6d421684ed094e)) (q (w 0x138411f8bee8d8b 0x2aa402e807f0602 0x7d4299809d0826 0x28ec56c8a7d03e6) (w 0x84c11586230d8a 0xd9c4b786d7144e 0xa640da88f506da 0x10b42af886d09da))) (q (q (w 0x1d4438f86c910ee 0x10a424c41b58026 0x144417e870883e7 0x2d5a0fac1f30ea6) (w 0x21b20fac1f505fa 0x12663a58b1f030e 0x1b1627981870a09 0x162c3a2883b1315)) (q (w 0xa6405a87f5139e 0x142c378823f122a 0x11b41c682fb05ae 0xca420b84130d0a) (w 0x71424b851f05fe 0x1d2c38f84a705d6 0x7d436b80130ea2 0x7cc3a985110e12))))))) (q (q (q (q (q (q (w 0x1d1a0f9c1b50932 0x1d143228b7d07f2 0x142c0d4845713de 0x7cc54a846f0ac6) (w 0x6d40fa86d70d8a 0x245a0dac74b0026 0x87c4da41f38262 0xe3628e849683eb)) (q (w 0x130a237cb430e3d 0xbf400444998772 0x2b4417f86868ac7 0x1b2617988c68d8b) (w 0x231c36486c50e41 0xc4c25884228d8b 0x1f0c2c585bd0a02 0x1892364c54d0a92))) (q (q (w 0x84c10e89230976 0xae427746d78eb6 0x14145fd850a89df 0x12dc242859690ef) (w 0x153c441856d0b2f 0x1cc37048f58442 0x1dda370c21f0fea 0xbcc00e4917843e)) (q (w 0x1a1c48b864692df 0x74179872105fe 0x289e36c86f302f6 0x2094547c3b30841) (w 0x2b4611082030ade 0x1d14302c7ef0c09 0x1b643ad805d00e6 0x1b7c3438a270eba)))) (q (q (q (w 0x16141508872944f 0x1a1c37986c50c8e 0x87c36f8a270c8f 0x289e36c896f0e42) (w 0x191a56ac0bd04bd 0x87c5138acb9596 0x1b6436f896f0e42 0x289e1d584228dbf)) (q (w 0x1b7a333c16d0ccd 0x26aa36fc01d05fa 0xbf400e49ab8346 0x2fee48c832897df) (w 0x11ac57581a7102e 0x147c17482eb0d66 0x2b2a61ac4a30eb6 0x2bac52dc21314b6))) (q (q (w 0x2b2e36f876102d2 0x2b6c3ab89830c49 0x1d6c51283290d72 0x289621384a3085a) (w 0xca425d823b1471 0x1d6c04b8a25186f 0x1f22512c371084e 0x21443e4c21308b6)) (q (w 0x266426184bf0eca 0x30d42728acb144a 0xbfc17986870e42 0x2fbc36c86c5092e) (w 0x109c251801d085a 0x12fa512c6df0ec2 0x30dc3e4c4c30f92 0x1acc279876510a2))))) (q (q (q (q (w 0x1394390875b0d8a 0x1b7c3b084a30a3e 0x69c61884569597 0xb3c565846b15d6) (w 0x1d84251875b05e6 0x69e00e81c50dbe 0x128c50b87a905a1 0x10b4235881702d2)) (q (w 0xba45654c31884e 0x2892565c01d0d66 0x10b42138bef034e 0x1d5c4ba8624834f) (w 0xdc41bc87450976 0x1b145a984a30926 0x1b6436f87610eb6 0x2b2a512c1a717de))) (q (q (w 0x205c0e281b105e6 0x1b7c3b088bd0482 0x289400e81a717de 0x34c54141a796a6) (w 0x2b32512c11b023a 0x12ec31287571052 0x1d6c36287c90746 0x84c25d84c49597)) (q (w 0x1b1456683130c4a 0x11cc54f46258eb6 0x1b7c3b0829910a2 0x2b2a5f7c96f034e) (w 0x28ec272876510a2 0x1bcc17584a9129e 0x1c840d386df0ec2 0x7417e86d912de)))) (q (q (q (w 0x214428b8aca986b 0x1bcc27284ed0eca 0x1c840d386df0ec2 0x7417e86d912de) (w 0x2ba41b98b289597 0x20945878489083e 0x162c2c885490bc2 0x1cd435887590c4a)) (q (w 0x1b5c32343738d8a 0x25bc39086df0ec2 0x7417e86d905fe 0x1d9442883728913) (w 0x1d143ab80730912 0x74c01f8057101a 0x105416b81b70cf2 0x10ac194835308d2))) (q (q (w 0x1bcc26f84e1084a 0x1a1c4b787210eb6 0x30d417e86d905fe 0x128c3af849d034e) (w 0x1d8400e8acb0a3e 0x20ec2df40578dbe 0x1c8437986250b16 0x1b7c3b082ff12de)) (q (w 0x2fbc11f82fd0db2 0x7402b82510d66 0xca21b9cc35034e 0x11d41b944898eb6) (w 0x1acc36f87610912 0x69c00e805704a2 0x6b45cd4373986a 0x12262398a9f10da)))))) (q (q (q (q (q (w 0x94435983730eca 0x69c36f876100ae 0x268202bcc35003a 0x11cc54f886d035a) (w 0x296c28e84c086e7 0x1b6417f86df0ec2 0x15c00e82e905fa 0x1d722dfc96f0e42)) (q (w 0x16fc22d846b17b2 0xc3c2c683730eca 0xb6417486b317de 0xbf436c8c3500ae) (w 0x1bcc362896f0e42 0x69c36f87610eb6 0x1fbc30d401d803a 0x15e37c86f5033e))) (q (q (w 0x80a0cfc11d0cf9 0x10842e4853712ca 0x15c37f86f50442 0x1b3c30d8329076a) (w 0xe8c37c808700ee 0x15e1d0805d0732 0x106c48c83cf1351 0x1fbc04741a78652)) (q (w 0x25540ae810106e7 0xe641d089e1034e 0x69c0178bfa834f 0x69e4f083990742) (w 0x22a443288750d01 0xb641798a0111aa 0xf745ad45bf85ae 0x5f22f0c56f0a6a)))) (q (q (q (w 0x5f61018205037a 0x16fc0be812b0bc1 0x741da891902ea 0x237c1948a770012) (w 0x13402b8955070e 0x2c027808500ee 0x1741cc89e1034e 0x25ac39440578742)) (q (w 0x1c0c45d86fa82fb 0x162c2fd8926834f 0xf4c26589dc837b 0x97a265c5af07be) (w 0x1122d7c3cb0792 0xf7c19183c305ca 0x144c2d285b1015a 0x11619684230b7a))) (q (q (w 0x6c0ee826f1125 0xc4c05380ef0342 0x29d2056c11d01e2 0xc441878223044e) (w 0x88e476839e8343 0xc3a056c0ad061d 0xa8c38242278f66 0x3041ee426f8e36)) (q (w 0x1fd2172c7010d2a 0x1c04397879b0546 0xf0e28387228647 0x21ea283c98b0d11) (w 0x7fa2dfc1670952 0x25c35c45e1843e 0x191e14a8b508c4b 0xac40f5848f03a9))))) (q (q (q (q (w 0xa8432a41d58422 0x21c407686548563 0x1dc417f82f90e5e 0x25c17f8b508d63) (w 0x79458246b98f06 0x10b45a888bd14da 0x1b1618282ff0f06 0xc642c583711461)) (q (w 0x12ec18984970c5e 0x9ec213821317d2 0x30cc26084bf0532 0x119c596896d12ee) (w 0x1ae4009838b0d8a 0x2406087830ee2 0x1e6c17c872f060a 0x292c3b8427b8d62))) (q (q (w 0x21c455c8591104a 0x30413d87970633 0x1cbc182800905fe 0xe8c41546b185f2) (w 0x1dc419d8673120e 0x1ae638c87830652 0x1e5c10f86b10ea6 0xc1400482ff04f6)) (q (w 0xbfc5a882f90e5e 0xc4416185588d63 0x191a362c5930a6e 0x21943a983a300ba) (w 0x17244388a4b0842 0x1e5c10f86c50ee2 0xbfc38c80c104f6 0x1e340bd82f90e5e)))) (q (q (q (w 0x1c0418280090d62 0xb6c0af427b8606 0xe7c01b81d48d63 0x20c54d8499073a) (w 0xde1dc8301045e 0x241c216844d102d 0x15401b83b916e2 0x11363c1832883ab)) (q (w 0x272451c84690f41 0x28e422646d78946 0x255c10787bc889b 0x125c0ea88ab0c8e) (w 0x128c13d878306f2 0xb1444e41d596a2 0x300c1884647901e 0x191c16182cb0db3))) (q (q (w 0x4fc33946df80e6 0x1b9c117862f00c6 0x9ec34a80c10dbe 0x84c0ea87530e32) (w 0x2e8209fcb510482 0x2d540f38a110662 0x4fc39782f7056a 0x2d4412088170362)) (q (w 0x13944578654827f 0xe8c28f879b0ee2 0x30409f84a3056a 0xc5417a870116a2) (w 0x960128672827f 0x9ec09f87970ee2 0x4fe5a882f70dce 0x1841d9860f0235)))))))) (q (q (q (q (q (q (q (w 0x1b9c01287968363 0x1dc413d8b5105ee 0x2d443c1813f160a 0x1b9c36b8328804b) (w 0x3043c182130dbe 0x2d4413d8a550e32 0x7543a980250e5e 0x4fe5a88783160a)) (q (w 0x29b20eac44d16a1 0x22f40ea81e5040e 0x4fe5a8813f085a 0x756034827f0231) (w 0xb1416e82db053e 0x169418883130722 0x17c42f485930aa6 0xeac3b84207896e))) (q (q (w 0x102c4d242418ea6 0xca41958763050e 0x29c41c7832d0886 0x114c41d85a50f1a) (w 0x26d4189845b0b16 0x82c15880c10f06 0x1b1c103849d092a 0x4fc3cb87810e82)) (q (w 0x1b9c180870116a2 0x2954012872f0dbe 0x81e38c80c104f6 0xb6c14f81d50235) (w 0xc4418982c505ba 0x12dc2f885930aa6 0x81c1b88493093a 0x1b9c18087010482)))) (q (q (q (w 0x1e043a086c70dbe 0x1cbc13d8a550182 0x2d4409f8797004a 0x27a0eac7530e32) (w 0x195204fc05b029a 0x19cc43880f903e6 0x2954103c3010e02 0x87c373871904f6)) (q (w 0x1cbc09f879703aa 0x87c36f41d5804a 0x9061bc8afe8417 0x9044ad820f1019) (w 0x1e0c0ea83790936 0x1e0c40641d596a2 0x18bc11586b884ff 0x94397827f0106))) (q (q (w 0x754216813f0f2e 0x2f8213fcb5106f2 0x87c323811b0586 0x1b9c10f86b88563) (w 0x943978b5104fe 0x754216813f0f2e 0x82c10386e683ab 0x4fc3cb81d50ea6)) (q (w 0x9ec52a80250e5e 0x46209fc7190182 0x920eac553017e 0x241c3a9402585e6) (w 0x9fe1bc87aa840f 0x87c52584650b91 0xa84503431580e6 0xe461508c048663))))) (q (q (q (q (w 0x6ba226c9170ca9 0x4c434d4453829a 0xe9c1bb460f8542 0x1a6e1d6882886ef) (w 0x181e26684d30c0d 0x269a35cc3ab0fa1 0x8f42c584d30b62 0x1fbc46c46d7933a)) (q (w 0x1c6603088748de7 0x31c3a2c2a1050d 0x1d5e09a8bf48ea7 0x8740308835110d) (w 0xfdc26684fe8eb3 0x180c264475b9316 0x211c1ee44c98bb6 0x4c41e1475f81ae))) (q (q (w 0x1a4c10f86808787 0x1d965c9876e8ec7 0x2ac23c1ca0d0ea1 0x1a3a3d0cb0f10de) (w 0xebc3b747b380e6 0x72424a43af945a 0x20ae03985628f7b 0xf8a1acc3590349)) (q (w 0x211e1fc88358196 0x1dbc3cf88750d11 0x20b43a98c168f3f 0x1fd2428c11d0a9a) (w 0xbf45a847c78f8e 0x167c0bd833690df 0x28941c9820501a6 0x16942438b0f05ca)))) (q (q (q (w 0x16f44ba85370aa6 0x12ec210862f0b92 0x1c043a086c70746 0xb9603981150182) (w 0x1ba40bd86151089 0x131415784690546 0x1e4c5a882e505e6 0x148c380886f0012)) (q (w 0xd4c3b8879b0182 0xcde3bd86730652 0x18bc127807d02b5 0xdec33c875905ae) (w 0xeec1cf817b082e 0xd8415186e91422 0x1314157846908ea 0xcdc58f83b505e6))) (q (q (w 0x1c04437800916a2 0xca43cd80c10a46 0x2ffc3bd829714f6 0xb94262433796a2) (w 0x11c43b886730026 0xad41948b9b06a6 0x1dec19b82ff14ba 0x21bc004879316a2)) (q (w 0xcc415740138a46 0x2d4417d80250e02 0x2403982e58182 0xcde43780130426) (w 0xb96009821305c9 0x5ec374833b1741 0x284417d87010eee 0x8cc11b839f055e)))))) (q (q (q (q (q (w 0x18431783b90472 0xcdc58f82e500ba 0x4c109800916a2 0xfdc3b8401390de) (w 0x4c32a42399542 0x28a009cb5117fe 0x214432a40a3829a 0x11b4179832285cb)) (q (w 0x1e5c5a8842708aa 0xd0c13e80c10026 0x5d40bd858b0dd2 0x30408e82e50a92) (w 0xe7a172cb510c2a 0x2c7c317833d0fde 0xb9402e807300c2 0x30145a885630ef6))) (q (q (w 0xca45a88bff16a2 0x26fc3fa42e58ef6 0x11b41af85e4866f 0x70c16b434392aa) (w 0x113452e41c385d6 0x1ba40bd879705fe 0x1dec00983290686 0x109c17281f916a2)) (q (w 0x15621dcc5230e02 0x113610f8a4f090a 0x1dec4f7823916a5 0x109c4aa80c10f26) (w 0x164441281f905ca 0x163c441844d0dd2 0x304191858b0f9e 0x1c041dc879b0612)))) (q (q (q (w 0x1e4c00987970a46 0x2d442b18b51182e 0x8e62e48a4a8027 0x143c3b689090ca1) (w 0x107a172c5c90026 0xfdc211432387ee 0x113603984648773 0x17437486050e9d)) (q (w 0x4740bd8b0f0c56 0x29743a980c71586 0x2441d877b05fe 0xc3c2c5854910de) (w 0xb6429186fd0542 0x19bc17382af0276 0xabe009850f16a2 0x121e4c584d313fd))) (q (q (w 0x4c28782af0ca1 0x1d3c03e87aa855f 0x1de417e8009062a 0x42400b873d0d7e) (w 0x2974337812d020e 0x1dec1948b51020a 0x4c287876d082e 0x185603e88b28bcb)) (q (w 0x741f9834106dd 0x11342e482e5083e 0x84c25e822f0012 0x143c39e86bf0ef2) (w 0x2d4a172c03d0026 0xdbc1f5845b032e 0x23842de841f07e6 0x46c004854d0a92))))) (q (q (q (q (w 0x1ec018802d0dd2 0xb9404f8a6b00ba 0x253c25d8615163e 0xabc01e85e50f22) (w 0x3cc18485230dfa 0x4b40838109002e 0x2d440828a5d0cde 0x1db420a877b0652)) (q (w 0x1ee28b80130a1e 0x8ac17e81b10011 0x1d3c19e83bb0f22 0x127403d862b1336) (w 0x41c084801701e6 0x41452e866f025a 0x105c3bd832916a2 0x1ee009850f0eda))) (q (q (w 0x1fca0cbc4f10df9 0x13f20d8c3f307d6 0x1e4423887950546 0xe7c22d8b1f0756) (w 0x6c4014802d06de 0x1ec28f84e50dfa 0x1f0c2ba83a3055e 0x16f420f83f30a9a)) (q (w 0x10540cb81190a92 0x41c08480170652 0x4b4079877b0a46 0x2d440828a5d0cde) (w 0x1ee009850f0eda 0x107c03d83410fe5 0x65c08c85490b7a 0x5c09683290eda)))) (q (q (q (w 0x4140848a5d0cde 0x2d443bd80f3020e 0x1ee29180130a1e 0x2c1a0833d173d) (w 0x4b619483ef001a 0xbf400482ff0b45 0x2714096884910ba 0x2d4421383ab0f22)) (q (w 0xca418485230dfa 0x19bc3b681430ef6 0x2e7c58f80130a1e 0x4b6005807b001a) (w 0x21bc00484f1161d 0x4b421085c90aa6 0x19bc3b681430dfa 0x297458f80130a1e))) (q (q (w 0x4b65a8852305fe 0x2d4421389c50bc5 0x4c28785230dfa 0x1e445578562832f) (w 0x2fc31c82a1032e 0x2e7c17f8a5d025a 0x148c37e8b51163e 0x50c3bd832900f6)) (q (w 0x4c287866f0eda 0x1942096c00d0016 0x2974315821d0662 0x22c044807d0012) (w 0x19bc3b6814300ba 0x25220cbc0130a1e 0x303418885c900c2 0x235421088290c56))))))) (q (q (q (q (q (q (w 0x2452e83a30fde 0x22cc17e82ff0c12 0x1de45a8812d032e 0x148c37e873d0d7e) (w 0x50c3bd83290612 0x4c287866f0eda 0x1bf41508650825b 0x65e009850f0a46)) (q (w 0x1ba43ad83430f29 0x16340bd883b0f86 0x109c1898b310b16 0x1dec19485230dfa) (w 0x143c337876d0286 0x6c6004812d0026 0x27c3c884a90931 0x1fbc0d88213043e))) (q (q (w 0x297406b8ac30c56 0xc2429186fd0ef6 0x143c5a8853b16a6 0xbf40cb80090026) (w 0x186204fcb5105fe 0x27c19c87ab0fda 0x1fda04fc77b0652 0x36c16b8a5d036e)) (q (w 0x2fc1578b51016a 0x234c43a8a5c832f 0xdec03b80850776 0x1ba40bd8197002e) (w 0x2fc17e800912d2 0x148c37e8b51084e 0x19bc3b6814300f6 0xce404f805d025a)))) (q (q (q (w 0x4c287877b0652 0x18ac5688790832f 0x1dec1bd80770776 0x174337876d0286) (w 0x148c37e817b013e 0x5a0d8c0130a1e 0x25a437481b103be 0x1ec29184270012)) (q (w 0xca419c809f025a 0x65c009850f0ef6 0x19420cbcb5105fa 0x87c53741b18c1e) (w 0x542cc87910dd2 0x107c1f983f70f2a 0x35c1ee85490b7a 0x21bc00482ff14ba))) (q (q (w 0x27c02e819716a6 0x148c37e8b51084e 0x1db40a1877b0652 0x27e009850f0cde) (w 0x2e8c0e981eb1395 0x2f418a82d70f22 0x4417f888914ba 0xca439e86bf0ef2)) (q (w 0x19bc3b681430ef6 0x27c17e8009163e 0x4c28782af00f6 0x13c43fb419796a2) (w 0x1e444e286e902f6 0x74452e831500e6 0xb5c0e182ff036e 0x1cf435f8779084e))))) (q (q (q (q (w 0x50c3bd83290dfa 0x2458f866f0eda 0x148c03d809f05fa 0x65c00b8b51055e) (w 0x1ee009850f025a 0x1ec11f81b10df9 0x2c7c17f8a5d00e6 0x148c04f82fd0012)) (q (w 0x1ee009850f16a2 0x2d4403d82f30e55 0x1caa009c0130a1e 0x17fa03dc7050a26) (w 0x1c1c07f409f9212 0x4b600d810d0d42 0x3c407782c50082 0x150c187811d014e))) (q (q (w 0xf842dc85930aa6 0x65e06481311222 0x6c08686a101fd 0x3c407782c50082) (w 0x150c08c811d014e 0x13fc48f86030aa6 0x138427284ed16b2 0x3240cb83c1063e)) (q (w 0xc0c5ad81310026 0xb14096401b85f6 0x47407880ef007e 0x104405f8b810232) (w 0x180c2a98543014e 0x13b45ac84ff123e 0x25141e484e109ca 0x1ec098801b0b2a)))) (q (q (q (w 0x2ec41818b5b0026 0x10aa01fc29905f6 0x1e7421c80f193de 0x4b600980ff928a) (w 0x21b456281870855 0xfcc0968bc710c2 0xbec00982f5007e 0x2a7c43f8984807f)) (q (w 0x6c601f80130abe 0x2f1c00dc2ad0035 0x1ec5ac8bb113a6 0x70e17d81b105ea) (w 0xc0400487f516ed 0x139427f86030b26 0xf2409684e107e6 0x1ec09882ad0386))) (q (q (w 0x4c0d88b5905ea 0xbec5d8830316b6 0x10ac4f583288363 0x16544a283c90872) (w 0xc240d880130036 0x2f1a00dc2fb1762 0x4b617d83f3025a 0x4b400d82f500f5)) (q (w 0x218200dc2fb16b2 0x6c400d8a9f12fe 0x18aa00dc013007e 0x181401fc61d0a26) (w 0x174030807316ae 0x2bea096c42b0872 0x144c33741b18782 0x4f45d841c38cbe)))))) (q (q (q (q (q (w 0x77e5e481c303a3 0x77c17f82f313e1 0xb9627684dc855f 0x307a094c1291765) (w 0x4c419843438022 0x4d609a87588663 0x26aa1cdc39b08f5 0xad431243eb8866)) (q (w 0x11ee18484b28867 0xc5224cc4391861 0x102460d43158272 0x14e27b80528967) (w 0x1a6a25ec3270de5 0x87436c41418282 0x7c58c44dd80c2 0x10455a898b09fe))) (q (q (w 0x148e10e8c1089e3 0x14ee4108b650a79 0x99c1ec80a909d5 0xa9c45680ef050a) (w 0x160c2a183fd0196 0xf662d885fb0b72 0x1cc439183f70701 0x16562d88bb689d7)) (q (w 0x16663bc85130e1d 0x1cf42d1c5130e0d 0x17960658bb08bc7 0x269a302c4e50241) (w 0xbfc5af82af0b2a 0x1812312c3f90036 0x4c5ac84e1054e 0xfe400d8b5f055e)))) (q (q (q (w 0xf0440e862f8782 0x2ec417f80130c4a 0x189617f8bc905fe 0x18e60bd845d1141) (w 0xf6416485831315 0x18bc4ff89930b72 0x2d7c1578013098e 0x13dc3128b5b0036)) (q (w 0x2f241fb8bb10c5f 0x104c54846738532 0x13b42708bb1082a 0x35c009867316b2) (w 0x2d7c3128b5b1792 0x2c2a339c2af0036 0x1b66009869b89da 0xfdc5d882a70c5d))) (q (q (w 0x2f2433986d916b2 0x18be1ed801b16be 0xfdc090467385e6 0x65e1fe81968db3) (w 0x1ba617582e914f9 0x28ec20a84ab05ad 0x242c21584670dd2 0x4c43084ed10da)) (q (w 0x84c29d46f38c5e 0x18c43aa8a6b00e6 0x2433c85230f56 0xbf40db88150956) (w 0x1054209832905ae 0x19e63c382af0a3e 0x87c29d8b730ea9 0x2f023a7c787155e))))) (q (q (q (q (w 0x2bcc318874f15b6 0xca43b982fd0012 0xb6428e84150826 0x4c26f842b0cf2) (w 0x1e1c31783db055e 0x1a5c06b86730e62 0xfcc37987030c4a 0x13c16b46798036)) (q (w 0x4241bd880d0a36 0x18c447a87568e9f 0xe8c45587ef0f32 0x104c4ab47578f0e) (w 0x1e1c3a785e70eae 0x241e780d70f2a 0x19cc398867905fa 0x189434b801b0e06))) (q (q (w 0x4c31783f30de6 0x5d445188448e9f 0xcac196878f08b2 0x1cc41e080730ebe) (w 0x1d66004870301ae 0xbf43ac874f0ea9 0x1bcc34b867909ae 0xabc00d801307e6)) (q (w 0x19e631786730c4a 0xca41bd833d0bcd 0x1d543ab880d073e 0x1742b18787161e) (w 0xf3c2dc855307ba 0x1cc43ca80d713fe 0x6c00986970e06 0x18bc3398625055e)))) (q (q (q (w 0x6422f3c6790782 0x74c24484570016 0xbf440a84ab06be 0x28ec20a82d70652) (w 0x1bcc0c384ed0036 0x18bc430885b0856 0x23b422b41d38026 0x2a7c0e986e90352)) (q (w 0x1bcc42d842b030e 0x18bc00985e710c2 0x1d5402e8222830f 0x172410f831508ca) (w 0x1e6417e841f0012 0xd9428b88cd0ee6 0x1b2c3a18787055e 0x138c215881d0f0a))) (q (q (w 0x74e19483f30026 0x61c40e87870651 0x302c08e44898026 0x1dcc18a80088957) (w 0x1a5c317879905fa 0x1d0c33987310c4a 0x61c40e87850d96 0x84c5fb45e78026)) (q (w 0x244e58af900e6 0xabc2f382fd0a2e 0x6c38180d70c5e 0x207427086250d2e) (w 0x4c0c384e30856 0x87c29d45e78912 0x23341cf879900ba 0x2402b8757082e))))))))) (q (q (q (q (q (q (q (q (w 0x1d5419d851705fa 0x138c21584890bce 0x19cc398862f055e 0x6c38180d70f2a) (w 0x207427086250d2e 0x1a220c3c013030e 0x230c33e44898db2 0x179e00d885c8a77)) (q (w 0xc3c1ad826507d5 0x1f0c2c584fd09fe 0x15240a78215043e 0x21144398a090a9a) (w 0x19e606b8073161e 0xaa4379c21507d5 0x1a74376844d062a 0xf7459584fb0dde))) (q (q (w 0x17242e085530f86 0x14ec1fb832300e6 0x1c8a3a7c4f70aa2 0x122436c86f50cf2) (w 0xd4c17e80090e9e 0x138c21584410652 0x4c27084e5087e 0x19cc31282af0036)) (q (w 0x1bd23a7c1870c5e 0x186a33cc6d90cf2 0x1134443821314d6 0xc8c37f85c90b26) (w 0x1bbc34e86f5062a 0x1d5e2208679086e 0x155c1f585f307a9 0x5dc10a821f0f86)))) (q (q (q (w 0x21cc2a6815304ce 0x35c1ee8a09108a 0xd4c33c84370eae 0x13aa0bbc0730882) (w 0x13dc0bb86ed01ae 0xb8417183ea82ef 0x1f0c18783130a02 0x2c9c2e485c10b26)) (q (w 0x1a2432c83f70646 0xd4c0bb86810cee 0x5de26385630882 0x1bd43b5832d0ebd) (w 0x139424486d900e6 0x10ac17e84df0012 0xabc00d801302ee 0x61c31786730c4a))) (q (q (w 0x1d3c20984150782 0x13dc339801b10ba 0x216c1944177830e 0xf720bbc01302ee) (w 0x289c344426789e2 0xf740308562886f 0x1c8c19185c90aa6 0x61c31782af0c3e)) (q (w 0x1226339801b0dda 0x154c2d887fb07b9 0x1fbc1fb85c90b7a 0x61c15787230646) (w 0x6c37680d70e4e 0x122433981770e3e 0xcd622183348913 0x2c619a80b107c9))))) (q (q (q (q (w 0x13040ba85e10dfd 0x6dc5d1800908ae 0xb5c17e833b08b6 0x146c28b842b09f6) (w 0x105c27084e309ca 0x18bc009841306f6 0x14dc37c83290912 0xc8c2e087c30b92)) (q (w 0x13dc42982af0dea 0x6c0bb86f107b6 0xb845974335830e 0x3dc1c185210342) (w 0x46c30d80d5019e 0xe2402e8885023a 0x1bdc34e86ef0f56 0x17242c98553066a))) (q (q (w 0x1bd432e83290646 0x6c00986f90de2 0x5dc0c3862f055e 0x160c13343358912) (w 0xe042dc87370aa6 0x105420989ff1222 0x13fc27284e10782 0xafc1578013098e)) (q (w 0xcd415180d70c5e 0x2ce2133c1870912 0x2b741f180410042 0xc3c1ee89671316) (w 0x164c2a985830b62 0x131c13386030bf6 0xafc1ed82af0026 0xcd415180d70c5e)))) (q (q (q (w 0x2ba010c1870912 0x262c1708041003e 0xc3c1ee8967156a 0x7e2c985530b06) (w 0x6dc00485230c4d 0x10ac16b82fd097a 0x104c27084e30a36 0x259c02e80f30f56)) (q (w 0x18bc157801307ba 0xca419a80d70912 0x61c01083f70ed2 0x92c00180b084cf) (w 0x16742fb857307aa 0xb8c0af852f0a4e 0xc3c189819b04ca 0x20b42c58ab51316))) (q (q (w 0xa8c06b854d0a92 0x7c2dc860304ce 0x1d9c39b86b50cd2 0x131c01083f707f6) (w 0x18bc15f82af0026 0x122419a82a302ee 0x7c2e44003830e 0x1ccc3a386650646)) (q (w 0x122419a82a30006 0xafc1578013098e 0xe0bb81870c5e 0x61c15785c90645) (w 0x110c2178806803f 0xd541f089e501a2 0x13842cf84cb0782 0x13fc0d184e50a5e)))))) (q (q (q (q (q (w 0x17042d887c30a02 0x4c17083230b7a 0x19dc33e862f057e 0x160c1fb81770d16) (w 0x164c187831303ba 0xc29d8681003e 0x6c3128673030e 0xc32c8689055e)) (q (w 0xf2427040038c4a 0x17ec27f801f89ca 0x4c00d8003003a 0x4c21589448043) (w 0x2c600d8003003a 0x2fc05883c9139d 0xabc01085490232 0x6c001801d10b6))) (q (q (w 0x2fc55240218026 0x247a0bbc1190163 0x7415782df003e 0x7e009801b0006) (w 0x6c00180ff0039 0x841f980ff8026 0xc2427b85e68043 0x2a40778634830f)) (q (w 0xa1c142819b0a52 0x19dc2c1854307e6 0xbfc33e80b10d16 0x2a429440b1898e) (w 0xa145d8819b01de 0x1a8455280bf050e 0xc4c0588b5f0b32 0xb8c2c985430b06)))) (q (q (q (w 0x13fc48f860305c2 0x13841f984e5003e 0xabc26383c901fe 0x6c001801d10b6) (w 0x7e0c380210026 0x861e3834b08a1 0x1962054c2ff0385 0x13fc301855302ee)) (q (w 0x3fc27083f309ca 0x7442d82af0792 0x61c009801b0006 0xd1a00fc01f0152) (w 0x217409040a98fde 0x13dc15782f30e46 0x139407f83f3003e 0xc00e83c909c2))) (q (q (w 0x2ec2058c0130036 0x46c2a687c3115a 0xfcc17c8b5b025a 0x2d7c03d82f70012) (w 0x3fc27084e50162 0xabc00f83c9128a 0x4c00d8003003a 0xbfc0e98696803f)) (q (w 0x1cc427080ff10b6 0xf2440e8b5905e6 0x4c00d8003003a 0x115a00fc01f0163) (w 0x434187412d90f2 0x150c17980ef0e46 0x2f2433486490b26 0xabc27f81210c06))))) (q (q (q (q (w 0x2a9405f83f30162 0x139407f801f10b6 0xc00e83c909c2 0x2ec200fc0130036) (w 0x21741798b5f054e 0xf24058881d003e 0x4c00d8003003a 0xcb42988ac88037)) (q (w 0x38c06e8162803f 0x25c45b086488163 0x3fe063864481df 0x292a086c0730c89) (w 0x138a0bbca0b10d2 0x2ba0c3c3cd04b6 0x14ec34b419b84c6 0x74e13786ea8347))) (q (q (w 0x1bfc39682a30f31 0x99615687d083bb 0x1cc432086b90e59 0x99e391871f0e52) (w 0x1a4c30b82a7145d 0x1a3c33e86970c6a 0x1b843b7426f8d12 0x1a5a157c6890e8e)) (q (w 0x28f20cac68f032a 0x8ac6064335829a 0xd5655f8688868f 0x19143aa8b6b179d) (w 0x19021c4c74d0ea2 0xf3637683c7818e 0xf5634980730ea1 0x13821fdc2a70d71)))) (q (q (q (w 0xf7a20bc3cf04b6 0xf4420d442f865a 0x40c08086a687a3 0x1146065864e8887) (w 0x2eba244cb690ea1 0x144438044c18196 0x5bc50944cb8dd6 0x22275c17102d6)) (q (w 0x1c141808a451622 0x154c09f851105ea 0x2d3451344f18b92 0x21245c883f309e2) (w 0x4fc28882f5175e 0x2ee404b871709d6 0x4fc28884eb0026 0x121c1828a5489e3))) (q (q (w 0x1b5c2c185b10012 0x32c15085c90b7a 0x1c5c5d78b4d144e 0x212404b8b911772) (w 0xfcc27580130e0a 0x13c4265813f0a22 0x148e17c8a54890f 0x4f415a871716ce)) (q (w 0x21245c88baf0196 0x13c426583f309d6 0x197c24382f70012 0x4f65dc813f0a22) (w 0x184c243c5790651 0x4f62758013027a 0x1714060851117a5 0xd844838613177e))))))) (q (q (q (q (q (q (w 0x299424e8bb906ce 0x2b6415c845b0652 0x4c32d850504f2 0x9e6279813d09d6) (w 0x284a15cc4eb0651 0x13c621680131452 0x132c4ec80df14a9 0xf2c0588baf02c6)) (q (w 0x184c5df87dd08f2 0x71c2168a2b0012 0x2745d540b18026 0x27c223cc05d00ca) (w 0x1084294c2f50606 0x16940bd85bd0996 0x2e4423c8ac9003e 0x13c45a581e90162))) (q (q (w 0x184c51583ab0012 0x10b453989071426 0xd9c1b0836d08ee 0x116c5dc82b908da) (w 0x9e409e84eb0026 0x50c593401f977e 0xbd42c28b668163 0xbe45ca8a5512e2)) (q (w 0x144432f80b10e0a 0x4f4285813f0532 0x25f20f4c01f177e 0x2c438242b98196) (w 0xc6439740b18cbe 0x144405840c18182 0x148a058cbb90182 0xbd42658baf13b2)))) (q (q (q (w 0x4f428582990162 0x184c5dc801f177e 0x9e450981c10012 0xbc14740c18026) (w 0x10b419d850b08ae 0x3041bc87ab16e2 0x7c09e81c70382 0x4c13c8a130652)) (q (w 0x7a45dc40c189d6 0x13ac194833f0383 0x30424b83790c26 0x4c13c8a13094e) (w 0x115c36881c0838f 0x7c09e8009038e 0x125c1bc861306fe 0x9e450984a70182))) (q (q (w 0xbdc43b41c18026 0x70600f813d0382 0x2ebc5dc83ab0571 0xde43098bbf1722) (w 0x284c25380c1092e 0xcac265801304f2 0x15fc2d48ab0838f 0x2fc06d828714aa)) (q (w 0xd040b183cb07da 0xca409e832b038e 0x184c1bf837109d6 0x129c060849706f2) (w 0x10b4515800902f6 0x132c13c8a130026 0x2ee20b1c1c114e6 0xde43098371132a))))) (q (q (q (q (w 0x130414341c78026 0x2e440e385ad0b06 0x240bd81630c32 0x7042168a731456) (w 0x125c5df813d0996 0x9e450984a70182 0x1c120b1c2990026 0x2c400441c18fb6)) (q (w 0x2efc0b182f50602 0x30424b83790c26 0x4c13c8a13094e 0x7c09e850b0532) (w 0x84402e8a0a8183 0x292c00485bd0b4a 0xdc41bc86130162 0x2c65dc8013092e))) (q (q (w 0x2e520b1c3b3068d 0xdbc309841f0672 0x16441d183ab104a 0x2ee40a48313181a) (w 0x72c19a41c7975e 0x87c0048305041e 0x4c09f8511038e 0x2ebc0a481631756)) (q (w 0x52405881c11772 0x145c0e08baf1772 0x7c5df813d0a0a 0x6b415d81a90532) (w 0x3040b383290366 0x4f400f850b09d6 0xc4c14c850a803f 0x2cf421085c90b26)))) (q (q (q (w 0xe8c25d82131772 0xca423889f71396 0x7c15a84a30382 0x7e00984eb027a) (w 0x164c18982131735 0x274c0a489090b92 0x102c03d8bc91762 0xad44368299012e)) (q (w 0x11c4193801f153e 0xca421c87ea8163 0xad441b83288183 0x30451b40b18162) (w 0x30600f84ed0652 0xb9440e827314f9 0xc1410f8008827b 0x1d946148585096a))) (q (q (w 0x16dc2f483df07ca 0xcb422285d90ba6 0x19b40a185c482c7 0x58c3c587290ed6) (w 0xacc0da89f9084a 0x241c1e08b7515ce 0xd9c1b0813d118e 0x242c22d8aa908da)) (q (w 0x7c276886d0abe 0x32c1c04163864e 0x14cc3a386f10c8a 0x107c576841c838f) (w 0x192409d85fe8397 0x16f40e586690e46 0x7a62dc85b10b26 0x10bc1f084510df5)))))) (q (q (q (q (q (w 0x71e20a81c703d2 0x25ec09e83c10826 0x2c400f816909de 0x2e4409413d8532) (w 0x71a0f4c81d0836 0x27e424581e90782 0x4f45ba82b70576 0x15e44638b0b0532)) (q (w 0xfcc52f840b06d2 0x13b405884a702c6 0x12740608327003e 0x269c1458b5e827b) (w 0x6c48485bd0b62 0x58c55288c682c7 0x30400d8327051a 0x4f45e481c303a2))) (q (q (w 0x2c2a0b1c01f1476 0x71e2768a9f1552 0xa2c22b8af116bd 0x21b42e4835f0b06) (w 0x10ac463846d1212 0x58c1e082e511d6 0x2ec40e38299051a 0x6c11f80c1064e)) (q (w 0x4f45e481c303a2 0xbc209ec01f1476 0x2b6400f8b750576 0xc0c34441638a3a) (w 0x107c38686690252 0x162c2c88549104a 0x4a620588c707e6 0x7461d5804507c5)))) (q (q (q (w 0x16c4394871f0b9a 0x1a942de86990af2 0x1cb438e807b0e0a 0x4a418785ff013e) (w 0xfcc14c801f098e 0x51a04fc40b118e 0x1922094c1271846 0x4a404f864113d2)) (q (w 0x58c0b382ef057a 0x2c41f9836506d6 0xa6416c80c1064e 0x27e09e851d15b2) (w 0xc040da8b270011 0x19043248bb1120e 0xe9c21a41638ca6 0x87c0fa8445096a))) (q (q (w 0xc040da8009065a 0x1dbc3b58513120e 0x2094484870d1792 0x163c2c885d31106) (w 0x116c263830f0b16 0x7420f4c01f10da 0x16f40da85cd0b62 0x1ca448483f9120e)) (q (w 0x1c8c03d87050d4a 0x58c0f4872d0e3a 0x2c426382bd0252 0xd9c236829905b2) (w 0xbbc0eb836d06c2 0x2b64276890b16ea 0x231c09e83270a3a 0x27c43680c11552))))) (q (q (q (q (w 0x35c463409f803e 0x30404f81c68163 0xeac38f401f803e 0xeac38b409f8e5a) (w 0x4a60998b788183 0x2ee05d80b91039 0x4f65138855085d 0x4420b1c08b04fd)) (q (w 0x1244f1411186ae 0x1265ad8a55003e 0xfcc1fb8953118d 0x1a0454487c6838f) (w 0x2400f869705ea 0x19fa024c6930092 0x214c0d341d18a22 0x1bf445c879483d3))) (q (q (w 0x1834398420f8e56 0x242a108c72d0e52 0x8fc00d427989da 0x199416f871e8517) (w 0xa3e1fe81bc851b 0xace22b832b1811 0x12da15ac27916e9 0x44420f42b7843e)) (q (w 0x16f4188830f0842 0x152c2a485470b16 0x3451a411185be 0x1b8c06c85268573) (w 0x2af206cc29b053e 0x94400d40d181a2 0x10a42e542bb8026 0x239c4f5819085df)))) (q (q (q (w 0x115c43c82090792 0xca419f84691102 0x1902104c8590f52 0xc6631986490286) (w 0x1c1209dc13b0cd1 0x31c2c1824705fa 0x91c2e4841e848f 0x217437687310812)) (q (w 0x312123c6410786 0x6ec2fa40c58786 0x29c142889909ce 0x150c2c187c31022) (w 0x3142e485c10aa6 0xf0c06382470012 0x190420486a50e3a 0x31642e86ed0e62))) (q (q (w 0x91e23f82ff00f5 0xc8c1f9855f0e61 0x152414c85bd083e 0x1a044f883dd1412) (w 0x1bb43908723048e 0x1ec11f825711be 0x14402e872b0036 0x4044684247809a)) (q (w 0xce638f885f079e 0x1cb42e684a315b5 0xd061c58a0b072a 0x7c4d18a430569) (w 0xc8c1f9809f0e62 0x16942de841f0842 0x1c9c498861f0682 0x110a1a3c38b07b6)))))))) (q (q (q (q (q (w 0xd5e46f83c9136e 0x11644e0820d0121 0x17341c38429009e 0x2461c5832b06ae) (w 0x16942de81470841 0xeb402e80910726 0x24c2048c7230c3e 0x187c04883710ffa)) (q (w 0x28e2048c72300ba 0xfdc490872d162e 0x94c05a8aa50e42 0x175457b42538e4e) (w 0x2a921a0c7210682 0x10a439483411842 0xc0c37684e3084a 0x7c398832904a6))) (q (q (w 0xf3c20d837105fe 0x1fc35384430012 0x1c9c048807900ea 0x1d619c872300ba) (w 0x1bb403cc2fb003d 0x154c44183dd0422 0x108446a85c90b86 0xe8c1bc8329121a)) (q (w 0x121c3ce8721120e 0x2403fc7270e46 0x1a0402e808b00fa 0xbc0188a1f00ea) (w 0x2461e489b68117 0x17458387b50c81 0x173439080750d02 0xbc0188a1f0122)))) (q (q (q (w 0x1d44f887230116 0x7c40487228063 0x303c2a685b307be 0x1d7c37682fb0e0a) (w 0x2804004807f0656 0x1a0402e8077010e 0xf04330844100ea 0x1eba03fc0510836)) (q (w 0x22e330868101f2 0xbec37689f10ebd 0x1fc2e6808b0e0a 0x174028841b0782) (w 0x11041ed80750d02 0xca4524834680ff 0x106c38f83710e46 0x1fc35383cf11a2))) (q (q (w 0x1d4018872700ba 0x1c8c191873080ff 0x303c2a485bd003e 0x1a0402e89f10e0a) (w 0x13435381070cc2 0x1fe03a803100fe 0x61443184a71431 0x28740498277041a)) (q (w 0xbbc468891b09c6 0x10a445b86a7079e 0xc41ed807f0e52 0x2d4552407f80ea) (w 0x10a445b89450d4e 0x1fc39080310e4e 0x241424388da8117 0x1c9c02686a70166))))) (q (q (q (q (w 0x1fc39083c90062 0x2924090408b8116 0x1cc442e87230812 0x1904270801f09ca) (w 0x1a9c4a082fd0226 0x237c46880510126 0x1c841e4808b154a 0xc4393807500fe)) (q (w 0x1dc40d88d480eb 0x126a03fc051009e 0x17ba045c493119e 0xdf43f44145828a) (w 0x83652f8328830b 0x1ea108caab077d 0x702129c2f505f6 0x94a13bc2f505f6))) (q (q (w 0x94c018880d06f2 0x1a9c17a872704ee 0x184232403185ea 0x53404d4253843a) (w 0xce61fb83de84ef 0x1d743c783b90ed5 0xd1e03380ac8683 0x7da1abc02d113d)) (q (w 0x7de189830f0426 0x544387870708c9 0x14dc4198201058a 0x107c2e485530236) (w 0xb2c16184dc86d3 0xac21b7c64706db 0x1c34323837d8596 0x2f021d3c76f0d12)))) (q (q (w 0xdf61b4840306fa 0x1f9434981450f59 0xe9c1be86970d1e 0x516004805d11a6) (w 0xc8c38d86470d2d 0xdf6100856f104a 0x18c438d836d0d2d 0xda4161867e86db)) (w 0xdf41b683f71066 0x189c1b7870c86d3 0x36d8d12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(4,1425454),(7,1026919682631073927),(9,1982698),(10,136905372664015),(11,1053922586415644778),(13,1917106),(14,14362787926),(15,2039994),(16,74962256293718162582790279),(17,8377647825138995449960361045000223),(18,16241926258),(19,8560262142083443318919),(21,72846304000435343800713398),(24,932345737978658880),(27,1085481322133446801),(29,34155991763778153507848224),(31,128655343878160),(33,3367548648892260790728930442054176270729756678),(34,1271282688770091462077457424766480533688680471),(36,594267440659886656390265307166),(41,1035928528602734689),(42,132505043869835),(43,73450766869706963005391022),(44,133605830910133),(58,1094503914953367616),(60,2039991),(61,128655746875456),(63,71032029719175732633411631),(69,581900130225930512271197724686),(70,34156139369260888915304480),(72,133605092352135),(74,113808983597127),(75,132506923598041),(77,7674566190327676354696),(79,8855365002463449587776),(80,1094501718346629335),(81,62871226962405427120275592),(83,708186330525489717430808944659),(84,1026938926433181831),(86,239478555724302879372056982676053456799775627191435274),(87,282270278373146871828672757766),(88,963872578529910807),(93,136905506381971),(96,8855274878243026100282),(97,819742003734659211),(98,74960485185549673909714975),(104,11437373171306787553299),(108,64473683330876377718920003313610309666),(115,9150666050926625734753),(116,117659959279767),(117,963886330949066886),(118,544988885588344857),(119,10603470879),(120,1053967672365736135),(127,927784407883046935),(134,927767363842146319),(135,127008895525063),(136,47688082829924539403196348378600677402),(137,1094500068206502035),(144,4464634536726706454560),(148,255044967790932804961032200217),(149,10604380193),(150,8892375605649107108009),(154,2398328957002448101393),(157,52780920479769),(158,279805582297415733729571758112),(159,16241868914),(160,1445708812001714193),(162,22655951781148157217767942269037776104898750144544),(163,12886081569),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,1058459725375856775),(178,99515601338502),(185,194621209395299),(187,4169401053257889218574),(188,2089335797133173826439968242941962),(190,886434588447054839993682411584),(191,1396214294534086678),(192,9187573055373639557289),(193,10847144912192706764806),(194,1058459725174530187),(195,1094498968694907027),(197,1044962120432017583),(198,1040455772629491847),(199,69823436044573509705842871),(200,819750800968704134),(201,1035929631336022183),(202,5030631862443535442991844153360414),(203,460550267830307604527801688089),(205,282270278373169389826809610246),(207,86444911428887246354432014),(208,7870367244415686452791706793541649),(209,9150449851754554531870),(210,297137347494716231541116469282),(211,931005871429744064899861381174),(215,4868293345967603203088656224075916),(216,15237960912789815353375),(218,1121515068297052238),(220,950361788171845811),(221,122406174417886809864421391),(222,1020135437826175646525613670425),(223,10994736881380184383498),(224,133053793386560),(225,15704997916),(227,8965955363578688839769),(229,12987588797361719803983),(231,837765199746654346),(232,102265185525790),(233,9150449853955188408377),(234,1950141653927059482),(238,9150666030035837517881),(239,15704997921),(240,1085496717242679497),(243,74962330125735402235445422),(244,931005871429888218022766116918),(248,1121528813870252205),(249,2398346975798534291481),(250,34155991687204313848209440),(251,792352958149339777467081490464),(259,8929282591950352826446),(260,8966203114341195767996),(261,34155069282443334821085215),(262,1094503917571309785),(263,792356587177400500631468638240),(264,1094492920978456720),(273,1026940026012426382),(274,123616834470152191827386402),(275,19647258430245742634549270),(284,1945617167941230624),(286,279794095952431733781381193750),(288,1058471271925932171),(291,8966171567698360754240),(293,11289920815357093109778),(297,8782530966338704681682979587874833),(302,837769598330101906),(303,1089971177462849682),(306,299615645461932312132623532057),(307,614090803521155615087491743776),(309,136351656190009),(310,129207784300683),(311,74962256289190369874280478),(314,851282596369686674),(315,62871226881333486800683144),(316,136905506881705),(317,16241647730),(319,129206509445262),(325,1916979),(326,927847081589579835),(327,1020135437826175645975857856537),(330,129206576603278),(331,132506453516464),(343,4868288383928698420825368641749024),(344,279794096099992167325771186190),(345,827014072463315075702471385119),(346,9187573048775630291116),(347,13577312604387119996975),(348,8966153565948462940307),(349,15705006261),(360,1121528813870317737),(370,136905506963666),(374,124807523311784),(375,1094503917570711699),(394,2292159902539861842452735504695327),(395,113804889874447),(396,12885172248),(401,1585333595798167584),(402,1058460275534192779),(407,127008761258150),(408,2398324453952106733582),(409,113262180851790),(410,475422174168040679066284671112),(411,279794095989347741577211330592),(412,12618117935304398225478),(416,106394622747093496196890656),(417,1053955575052951699),(419,1961808328493489187815890802082233847186467168690257444879),(422,963872582959571002),(423,8486475169637500305608),(424,1035947225669755014),(426,927828391099752463),(427,114363102060679),(428,297137347494756763937762803746),(430,972895731106586825),(436,337591015741450228477651892473252395876366),(438,3772919418856496452770226598313998),(441,564563831925944029450312171654),(443,99740549559793661296336906),(446,337591015741333859090832784389851964506126),(448,61056435924611024069853206),(449,11806461178465904492561),(451,1094503917571096746),(452,5030631862445306370962464950312992),(454,129206173802666),(456,8929066367482266591257),(459,8523422700980246069390),(461,9150670557827942711496),(467,4868238866327127005609974630187022),(471,131955220938833),(476,12987052816778589241376),(477,1085492868415045830),(482,1589806406348177440),(483,864726316518465559),(486,864791188308484119),(488,1089988771125084306),(490,8855364983772758269967),(491,8412683685340961161351),(492,849263441162063704976221536281),(494,10551929453568162258958),(501,277330306866150144393750085666),(506,10588822942266880737311),(509,299615645461932311582196629529),(513,1117010367815032890),(520,136353871970454),(523,134156727574675),(531,16242262243),(533,15705358563),(534,16242229475),(535,12618036865563303231567),(536,16643727447),(537,1121528814138851406),(539,106391301806169801298804766),(548,34154552733070276633559054),(550,71946493708433412669367604883407241247),(551,864744459064320025),(553,4868293345967603203087556712448140),(559,1121528809910419486),(560,289712427268365146958739079202),(561,13282160193960348811304),(562,71946493676246668789299004826024402958),(567,9150512907648506642489),(573,4178456185445957092522482012119072),(574,16644751449),(576,1121528812326559913),(577,1044962121035997319),(579,129207918862543),(580,8855473096552094556231),(588,1090003616210059433),(591,8523368657784717525126),(592,269902968788123804504984715298),(594,1085496717980688557),(597,279803768244540444497489870862),(599,1396198901371297842),(601,36574175444388092030746649),(605,132506453680273),(606,1040445326866129038),(612,130568453148416927244681254),(613,133053390700598),(615,7626953570371634206016490371997718),(628,8560329705972183711912),(629,16242221242),(634,74962330121231250302075052),(641,15704998003),(643,93697580623654449999962162),(650,282282369181013649247013716026),(656,14351864145614343323654),(658,14647012050793696149510),(659,14315123789751604543522),(660,1499169),(661,14942159955973048975366),(662,15089733908562725388294),(666,3514655),(667,3547439),(668,819750800968704143),(669,7084369466306188484638),(670,14508844018487257410486286),(671,3449113),(672,3514649),(673,3547417),(674,1292558934397468686),(676,3383583),(680,1116998272918749241),(681,3547423),(682,14499591230488700059682),(684,11142297321521979711530),(685,217710953578554),(686,224308023345210),(687,136905506881720),(688,3186983),(689,1531950),(690,36574286156395326617550880),(691,3186987),(692,19647258394225192691089440),(694,3481903),(696,1950085030084919310),(697,3186995),(698,3579028655864109285398),(699,132506923581595),(700,129207180583113),(701,2892087),(702,16624574905800796888285198),(705,3547447),(706,117659959279639),(707,1121528814138753193),(708,80273610948675),(713,3547457),(714,188572754444320),(715,7464674484083645453358037196857361),(716,15704997989),(717,15052993570294320398402),(718,3318087),(721,12483125315),(722,3383631),(723,7600923336362504347663),(724,3481935),(725,3514703),(727,968389930576674995),(728,3383639),(729,3449175),(731,3514711),(733,711649014735487006),(735,1117025214175510701),(739,73450914551752541345202310),(742,8486466157489234174016),(743,1080944184179867760),(745,3383655),(747,1400676665629884454),(751,11437508310082001494038),(752,11142342363015744405542),(753,15704997955),(754,1053944573225000983),(757,927808048926761015),(758,24181431311148993462222862),(762,222109201236019),(764,1026919683100868776),(766,34155991763778151293124625),(770,9039449585004812107808),(771,4464630027627306311705),(772,936862535436583047),(773,24181431311140196295327758),(775,2398324455051618361358),(776,1040445877024571527),(778,1085481323139833991),(788,8486322008206566809616),(796,36574175471421784959868953),(797,1094493471136932041),(803,160950038534037874867708354574),(813,136903694680245),(819,1121528264315601077),(829,927808049665204302),(838,963883576465236046),(845,136905506865336),(847,819735405792378934),(849,837749804301860922),(851,864771402066083904),(853,1445722007819452472),(855,927821796849270862),(856,1000285777286429109445917474850),(857,963869287847886934),(859,9150548929847785488473),(862,299615645461891771489036132384),(864,596758433233301074223644999712),(866,1072087206259336866963938205728),(868,710614156725252678529719926816),(870,133606502006965),(876,4464634536726639345696),(877,972895730905047175),(878,2150183023526277184971203076702218),(879,23878683279857277890461727),(880,279798327561762288056119066655),(882,819754099772031030),(884,124807254859944),(889,2271889873847502041422045460684834),(901,1035945570160394329),(906,31435871654542306642878486),(908,14508844000472858901004305),(930,11437274089914821189654),(937,11437274089914821238809),(943,26297162157928485549760526),(945,8855301933373747224606),(946,131955757547609),(955,2398324453952576544793),(961,8855365002462174257199),(974,133605160050886),(975,39880369404051088863440824376135696398),(976,23879015370789649801011222),(977,1058472919917772935),(978,12322934001327489499206),(979,1080930438539124793),(980,15302598865),(981,113813011112078),(984,2629919),(985,8486213898727913283599),(987,1117019159009239136),(988,3088695),(989,136355548889177),(990,1062978719843836079),(991,117659958239255),(992,1292568830941724704),(993,3449209),(994,1042418959786412277015595376678),(996,596758433233301089616807788576),(997,16644776145),(998,73450914556265487358607560),(999,3383599),(1001,36574286124865180886564896),(1002,12986944725439260139551),(1003,13872496542763753201752),(1004,2892063),(1006,8597218685024632193230),(1007,29319698004843549425926166),(1008,36573843430029008950460454),(1009,15772459210),(1010,8855148803293056737310),(1011,3481959),(1012,932356186829086859),(1013,134156727894231),(1014,1026940025945243790),(1015,125358353014929),(1016,3023151),(1018,11806425149669892284448),(1019,14206428078128464511811598),(1020,1080969471201878075),(1023,1058472916629209118),(1024,86871082803233),(1025,1020099166546597742856454406176),(1026,1094477525801844870),(1027,11437526296992653131814),(1029,118211527385238),(1030,125358218756238),(1031,14508844018487257410519054),(1032,10551974489564368805902),(1035,132506923630800),(1036,111607544397852),(1038,136905506832562),(1039,132506923581642),(1040,19647258394216945615552526),(1041,12952387614),(1042,3514721),(1043,2892097),(1045,102809639051279),(1046,3449143),(1047,157786428801056),(1048,1040449725382910154),(1049,3579064702805016444960),(1050,12617969311017995788313),(1052,100059853537310),(1053,3383607),(1054,1445722008624758840),(1055,11843201539279130247199),(1056,510065451217965626246817955871),(1057,2810167),(1058,195611453197918226425913270294),(1059,12618009843414642122777),(1060,136904500256983),(1061,106115086336030),(1062,2547999),(1063,1292563332980850710),(1065,1117010367546597430),(1066,2892119),(1067,102258943934497),(1068,1876156),(1069,16309330098),(1070,136352328237113),(1072,136905506963634),(1074,19647258394225192422604814),(1075,118761685377159),(1077,1053947876525031457),(1078,136905507012824),(1081,19647110820264355939139598),(1082,14508844000472858901004302),(1083,9187523502581048852648),(1086,1035930179480633371),(1087,16711983288),(1089,3481969),(1092,1053957775351300234),(1093,7084382987553988771984),(1094,968387732895285383),(1095,73450582312183234219262006),(1096,133605830877331),(1098,1693488165703065656),(1099,6862832853051513225232),(1101,1121529913650503862),(1102,19647258394225192691040270),(1104,4464580488031405129753),(1105,136343804387383),(1106,1121529913046163637),(1107,62871780391747587306209334),(1109,132506453680335),(1112,13208332681418425950255),(1113,1085481323139809415),(1114,129206509420686),(1115,129207784038539),(1118,132506923581610),(1119,131951999451169),(1120,8670996659617236730030),(1122,118211057508499),(1123,14362820694),(1124,19647258430258388293386262),(1125,125358755668167),(1126,1085497268072218825),(1128,129206710821018),(1129,1080959577744744497),(1130,1080969473349263407),(1131,136352327213111),(1134,8486470663288824971398),(1135,133605092835482),(1136,3449191),(1137,1040449725315760270),(1138,114363102093451),(1139,118211594215559),(1140,125358755684502),(1141,125358755692694),(1143,105563787100214),(1144,1053947873035296801),(1145,968372336846889098),(1147,151046518514938761147261861910),(1148,2028404386284037923462673126735878),(1149,1067455927970775194),(1150,136905573728361),(1151,1035858154019414040),(1152,12987016787981636993041),(1153,1099011914909311159),(1154,133605160050838),(1155,129206576603334),(1156,1585320400987095065),(1157,136905573990569),(1158,1085481323207401670),(1159,1080982122229792827),(1161,571996609764109550677863374870),(1162,1103514961828012178),(1163,34154552728566677006180377),(1164,127007620407462),(1165,1099011915513651410),(1166,16926990841650492131688462),(1167,36574286084320138514333728),(1169,1121528813870252208),(1170,29319698144468883111936022),(1172,1292586425275514912),(1173,29319698112917294823981070),(1174,10551803340134145040406),(1175,1040449725517127830),(1177,1589814654229102662),(1178,29319698112943136233275424),(1179,26296202859679909463449626),(1180,16926990841650492131721238),(1181,26599578134303431016497166),(1182,29319698112917294823981078),(1183,747778050492341194612722188326),(1184,98416425255046),(1185,8966135548799832473746),(1186,133605831139506),(1187,133605831139509),(1189,1062978719843852475),(1190,1116992767508553756),(1192,8966135551548611543186),(1193,133605160050823),(1194,8523413684433464967302),(1195,114363102478471),(1196,1040445877024710791),(1198,1040450824424702118),(1199,8486466158589753508040),(1200,1040455773166624934),(1201,111225344855148633803726895),(1203,10551929453568162258970),(1204,69823804979453883109982342),(1205,13208413754460270772294),(1208,10603995169),(1209,129207918780558),(1212,963872585442344983),(1213,136904768413877),(1216,3579028681705518268430),(1217,436892599530545169),(1219,129206710657163),(1220,129207784562858),(1221,11437373169657520209951),(1222,129206173147179),(1223,1044962122311327951),(1224,1035926881885814886),(1227,1040450275608510671),(1228,1121528814205984976),(1230,96718234826095207838384153),(1231,129206173704365),(1233,1121529911972421813),(1238,614091710584567810178229362838),(1239,1044962121573064870),(1240,129206508961863),(1241,128107534688406),(1242,34155991687204313848217632),(1243,118211594018951),(1244,3579064702805016444957),(1245,1589819052812550214),(1246,827042477460455760500823244872),(1248,127008760782983),(1249,1085494518957547718),(1250,1085494518957662409),(1251,8966203116541158547657),(1252,132506990485703),(1253,132506990485680),(1254,1085495067505336465),(1256,1581102),(1258,1589832798117167152),(1259,133605830860978),(1260,34155733428278184124866585),(1261,10671095862),(1263,1035927976296177703),(1267,176478126538784),(1269,8892371093253520957623),(1270,1121528813870399654),(1271,127008895590599),(1272,12886196257),(1273,1040450824827379878),(1274,1049465171377447046),(1276,1121529913650462902),(1277,711647911263723535),(1278,927828394320977935),(1279,12617969311018801094687),(1281,927843788423544859),(1282,1080966175754420251),(1284,26296202859679909463449614),(1285,12322934001327489499150),(1287,711622073411887134),(1290,1121514518809747640),(1291,1117025764334076084),(1292,864790096045736000),(1293,1585320400450224145),(1295,1094503917571063974),(1296,16926990787607296603275286),(1297,1094503917638443174),(1299,12987016787981637378080),(1305,132506923630768),(1308,132506923376816),(1309,136905507045564),(1311,1099010266178748588),(1312,7969961829223346978962),(1315,711635268088307742),(1317,1585329197751590944),(1318,13577348635934797389872),(1320,8855364983771751915550),(1321,1121528814205984944),(1323,711604479078096926),(1324,136905036882101),(1328,8855364996965891448886),(1329,7600878300365559554063),(1330,134156593750204),(1331,255041945181199821217651351566),(1332,837769590141607959),(1333,1085494517279621265),(1334,8892389113697733558444),(1340,819742004003135622),(1341,1117025764669620397),(1342,124806650757288),(1343,1026919682631073959),(1344,931005871798895159290219675704),(1345,123615100178952994481725446),(1346,8634121186418619629703),(1347,136903225057464),(1349,8855148803289835233310),(1350,8486430102296889712670),(1351,1585329197751205905),(1353,1026919682631098536),(1354,927840490828922958),(1355,8486430115490425069607),(1356,9150620988537844391975),(1358,837768498281513075),(1359,136905507012792),(1361,75264524642109965081100456),(1362,133605965357206),(1363,134156257861819),(1364,133606300901577),(1365,133605092892873),(1366,16309362903),(1367,34155733428273785071722518),(1368,12322780866295170981919),(1369,100949106358957323512569887),(1370,11437373169657520111647),(1371,129207784399021),(1372,11806425149670160719904),(1373,11806208974138932191257),(1376,23878056036510077672480790),(1377,2398328957001978265617),(1379,8855301948225745174700),(1382,96718529974000387191210001),(1383,1022608598670017849016742961166),(1384,34155733284153649193426958),(1385,129206576603151),(1386,1089987120515678387),(1387,114363102445583),(1389,1085497268072161425),(1390,188030850195478),(1391,129206576603271),(1392,11807033199941621514272),(1393,1121530463808970936),(1394,1396207697397170198),(1396,117570471175457090184601610),(1397,1085496718316142761),(1399,1117025762857664601),(1400,1396207697464320050),(1402,1022632166377712273343293677590),(1403,108202661326189092844003375),(1404,1085497268072161446),(1405,15237406969485557424159),(1406,1085495067438227601),(1408,1121521666037842089),(1409,1589801458478759958),(1410,132506923598000),(1412,26296534923593984359268377),(1413,136905573974200),(1414,1121528812259319953),(1415,10551893420373096783894),(1417,1589895470011703334),(1418,67132504457827065467285634022837059613),(1419,8892357563211104788625),(1421,15369650290),(1422,1080916691489529903),(1424,9150404794861318774800),(1425,1085496718316085393),(1426,34156139337725794375295008),(1433,86865780940830),(1434,1085494517749383337),(1435,1085481323140030609),(1437,106394327382951211756339232),(1438,79171347292193),(1439,113643491624268673533354039),(1440,1445717609303105568),(1441,9150512902143969075257),(1442,74960116241692341310070841),(1443,837736055037173815),(1444,105565599457344),(1445,1026919682966642856),(1446,105565598990369),(1447,1053944579467083944),(1450,133057081778349),(1451,128656686399566),(1452,136355146842232),(1453,128655343992862),(1454,7600896314764337471503),(1455,128655344189494),(1457,1058457524204880006),(1459,279803768576604364068803043350),(1462,1116994968679555130),(1463,12987624852554332774432),(1467,131957100331120),(1468,255042247670909137507758366745),(1469,128658297012326),(1470,72543150100227308737118255),(1471,8670879544034477555811),(1473,1040449725315760209),(1474,475403130819014308693727895583),(1475,1040450275608486038),(1476,1058470170803527819),(1477,1080982122230399088),(1478,8523422702080295035022),(1479,111225640025575111036100625),(1483,16309215382),(1484,9150512881256066572303),(1485,16175014064),(1486,12322861933837510909966),(1490,125358755242134),(1491,8855473083357954695207),(1492,102264246001680),(1493,133053390389264),(1494,12483190808),(1496,15704997912),(1498,1053959968669909081),(1500,16241868896),(1501,129206509420559),(1502,131953878524016),(1503,133057014612080),(1504,1117024663345430617),(1505,136351925076083),(1506,136355683713144),(1507,1117021364811153497),(1508,15704997984),(1509,837722860897443871),(1510,100949475365906288218857486),(1512,8596691704486682026016),(1514,102816551452718),(1515,195611453197918226425913270297),(1517,131948912058401),(1518,1638588),(1519,1121528814205796521),(1521,1499182),(1522,100610615795727),(1523,1950076232918056982),(1525,31131869222130632009891854),(1526,1302574),(1528,4665484102188652763256395961466894),(1529,10551893412126692392977),(1532,123314123386405014953541657),(1534,1504311682318065678),(1536,11843318655411645177888),(1539,1121528813668991160),(1543,10551803340134145040398),(1545,1950076232918024206),(1546,1040449725315334291),(1548,34155733468816078933450784),(1550,34155733468823776454246414),(1554,1085462078800461854),(1555,9187564043775399035049),(1556,864791189852258327),(1557,131952066560054),(1558,75264635318065312367788238),(1559,75264635367604908268863694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca21b7c09107ad 0x324561803f0c2a 0xab4009836f118e 0x5bc5a740c996b6) (w 0xa44064836f82d6 0x2ec418080090606 0xbec126807b16b2 0x1e417a80130036)) (q (w 0x255c3f188aa8193 0x2f1a064c0c906f2 0x1404126c3f30db6 0x4c43fa858d0f86) (w 0xc0c5ad8bb1055a 0x2d6417a807b08b6 0x95c0648b7700f2 0x9321dfc0130036))) (q (q (w 0x4c00d825700f2 0x93429486bc849b 0xbd403d8bb1055a 0x95c5bb807916b2) (w 0x2dec06480130036 0xc0400483bf0906 0x936009801b04ae 0x1f2a12bc21f0075)) (q (w 0x234c1b643bf80f2 0xedc02e80890012 0x58e194827f02c6 0x17404488d306d1) (w 0x24194827f076e 0x1e429481630602 0x34018824d0192 0xefc36d88c70016)))) (q (q (q (w 0xff435587f48063 0xc456f40c9855a 0x1f8a018c2fb049a 0x934018816386f2) (w 0x8ac2b880088063 0x2eac0c581750b92 0x1fbc1b38919083a 0xeec4838bbf0746)) (q (w 0x17424f833b15de 0x2ee413f857900a6 0x2f140e083790652 0xc417a801309d6) (w 0x203a0c5c2fb003e 0x16fc02480e7163a 0x73c02e8075133e 0xc0413f89f10012))) (q (q (w 0x7c01882f50652 0x10a442d81b705f6 0x40407983791122 0x1384272801b11a2) (w 0x5640c58259079e 0x262400b40498062 0x5e0ae86a30a26 0xde42708517092d)) (q (w 0x5c12c801b079e 0x62e01882fb0092 0xc041818373120d 0x10b4194833b101a) (w 0x4c27583790936 0xbec01880490316 0x1345c383d08093 0xdec008827f0af2))))) (q (q (q (q (w 0x13ac120842d0652 0x62e02482fb0026 0x244698369118d 0x17403b8085135a) (w 0xcec3d583bb0fd2 0x70c5e4814300a6 0x6c03d8b590652 0xbec00f803105ea)) (q (w 0x706024818b06f6 0x20041d3814506f9 0x17400f807f0946 0x21c004808500ee) (w 0x231c1bd804f092e 0x10a403a8aa500ff 0xbd40e089730482 0x5160c5804905f6))) (q (q (w 0x5bc21e8493169d 0x5140b8843902d6 0x12602482fb06f6 0x51605b80b311a1) (w 0xbec0188159002d 0x1fa00bc049028a 0x9fc2bc80750c76 0x1f8c12084290652)) (q (w 0x5c17d82f506f2 0xca41b2818e8063 0x1fe1bc83451062 0x1fc1e8804d12e5) (w 0x5c1208031085a 0x1241bc87e3028a 0x6c1488048802f 0x1743af4017802e)))) (q (q (q (w 0x30043fa40318656 0x9d428d84e08093 0x25541f3894280ff 0x29fc53e89ec8317) (w 0x14e401983d6831f 0x195a0e0c96112d2 0x11cc61341cf818e 0xa461ae834e849b)) (q (w 0x1bd432488a10ee5 0x4fe17e813e869f 0x1b9a1b4c8d10025 0x1cbc15681491832) (w 0x29921b6c409004a 0x48407684e505b2 0x10241b687970026 0x1cbc32a8149055a))) (q (q (w 0x31c58740ed804a 0x31c1a3881086db 0x1e438082ff0d2a 0x1b9c3c087410d8e) (w 0x94397801f0292 0x7c012872f0722 0x17242c985530a86 0x943978149083e)) (q (w 0x1d4c0fd8312868f 0x1c0434a82a11022 0x154c2c182fb04f6 0x1cbc0a486e70b26) (w 0x81a0fdc01f004a 0x5ec38a88450656 0x116c23380c70f1a 0x1c0443b86950542)))))) (q (q (q (q (q (w 0x1b9c17d824d04f6 0x81e32a80250e5e 0x81c3cb83b10a29 0x7ec2e484210746) (w 0xd1c1f98401080e 0x4c00f847f057e 0x19540a487810e82 0x3b43cd80250e5e)) (q (w 0xfdc1f140258ee2 0xdc44c040ed865a 0x20bc08d41fb8836 0x1282103c1fb01e6) (w 0x4fc012424d870a 0x4fe1538286804b 0x234213dc3fd1069 0xd1e009801715aa))) (q (q (w 0x16f41f180950845 0x2562a685490b66 0xdce17a83010da5 0x921bec2f310b9) (w 0x27e40124385943e 0xe9e18483188723 0x1d521d8c9450049 0xd3a1dfc63100c6)) (q (w 0x277c3b5876f08ba 0x1843cf434f8ee6 0x1bd44ef862701ae 0xfdc2e489008787) (w 0x1841ee85531792 0x2ddc00f8b59007e 0xfb617c869087af 0x1d545cc8a670f1d)))) (q (q (q (w 0x138c01244018e06 0x10764e58bdc880f 0xf0421284d5080d 0x110e40e8024886b) (w 0x114643f88491601 0x4a22cc8490cb5 0x44006801b100a 0xae615c802488d3)) (q (w 0x5440a9814f0af9 0x5f60be872c82a7 0x92239ca470d2d 0x94401243c98792) (w 0x11e626f802484a3 0x92241c4e10049 0x201401244298852 0x109e2638426893f))) (q (q (w 0x92250c4d90049 0x135c01244c189b6 0x97e263825e89ab 0x9226bc4ed0049) (w 0x96c01243cf879e 0x96612c802484b7 0x10b226cc8df0049 0x271c012442d898e)) (q (w 0x13763ce802489b7 0x9226fc63b0049 0x251c01244e192a2 0x139e452802489c7) (w 0x92276c88f0049 0x1f3401244ef90c2 0x14564a9802489e3 0x29ea291c7eb0049))))) (q (q (q (q (w 0x240c0124529898e 0x14c651d80248a5f 0x285a299c9d70049 0x131c27a4539898e) (w 0x151e54f802489eb 0x922a5c9a30049 0x2ab401245579286 0x15f655580248ae3)) (q (w 0x922bfcaa50049 0x2aa4012405980b2 0x157e2af80248b3f 0x922dfc89b0049) (w 0x26b40124387870e 0x172e48d80248b8b 0x922eac4c716a9 0x131c5dc45e7972e))) (q (q (w 0x17ce44880248bdf 0x920f3c4c703cd 0x131c57741138226 0x28605080248bef) (w 0x922ffc7c50049 0xb9401241818302 0x1836436802485cb 0x92309c4c71229)) (q (w 0x15c01246159446 0x1266263849880af 0x92009c4c70025 0x131c1e8461990b6) (w 0x2ee05d802487a3 0x132a15ac2b50049 0x9e401244cb898e 0x71e0e3802484f3)))) (q (q (q (w 0x920c3c1870049 0x131c2754417882e 0x826104802489d7 0x92312c69b0049) (w 0x83401242ef85de 0x1d603a8024841b 0x9203fc07f0049 0x62c0124247848e)) (q (w 0x18be48280248317 0x2b52108c2110049 0x131c1b44633898e 0x246048802486d3) (w 0x921a3c4c7068d 0x1b3401244c78b8e 0x171e590861e804b 0x222231dc7f90e2d))) (q (q (w 0x1f9425b46558792 0x47a32dc6930d12 0xd6425a4665909e 0xbcc3764359896e) (w 0x19e617984ca8ce7 0x1132345c4870025 0xbfc004867d043e 0x121c37f86f105fa)) (q (w 0x1bbc34e86f7012e 0x172426580130df2 0x19e43768143083e 0x19e637a83f30cba) (w 0x4bc07c85850ae9 0x132c194865d0afa 0x19f41d186f90dd6 0x94e12986728d23))))))) (q (q (q (q (q (q (w 0x1a7437b84bb0c36 0x94a34ac6f90dde 0x94e377869d0dee 0x1fbc37883150ce5) (w 0x1a5437f82530c36 0x197409784210b92 0xe8c377869d0dee 0x1bd434886f90cfa)) (q (w 0x4cc0a4883884a7 0x2b2339c6f50c7a 0xa5a348c6ed10ba 0x5bc34ac53103da) (w 0x15f425f46998952 0xeb42e3469b8b3e 0xfdc36c856508de 0x1c8c2a887c88acb))) (q (q (w 0x12fe25f845b0aca 0x18c43aa83ad0801 0x10ac48384bf0ee6 0x272c10989c9119a) (w 0x15962148002897f 0x235c36c44018802 0x15941a046ab828e 0x1942c88a67104a)) (q (w 0x1544313874703ee 0x22ac20086ab0e46 0x1a6c00e84bf0746 0x2428f84e50942) (w 0x2d2c0f681ef028e 0x84c1198231045a 0x59c0b6827d1396 0x1960b783290952)))) (q (q (q (w 0x20ec11f82ff0a0d 0x7dc2c580031792 0x7de13e87230aa2 0xbfc10180610d01) (w 0x1774231807b02f6 0x1c94352855509f6 0x171c14e85370f86 0x17242e082a3054a)) (q (w 0x7dc1fb83230db2 0x75e13e800903ae 0x1c640ba8af91531 0x1c6c17f869701ae) (w 0x75c31887950a26 0x2445e851f09ca 0x2d2c0f681ef028e 0x84c1198231045a))) (q (q (w 0x59c0b6827d095a 0x272c1a984a902de 0xca4254827d003a 0xca434d806502de) (w 0x5bc34a84a902de 0x129400f40658952 0x51e032842d0026 0x51c4cc87a910ed)) (q (w 0xca4238816704fa 0x1942ea84a902de 0x7b40b78296828f 0x19603281470a52) (w 0x51e0b682eb0a71 0x1a220ebc9c91385 0x7be07781ed92e2 0x7de00589ef12a9))))) (q (q (q (q (w 0x3ba116c35f12b9 0x52409d40ef822a 0x4ec22787228277 0xbe40f6413b8632) (w 0x1c8a077c13b01de 0x1394291417782ee 0x1bec4b587d7084a 0x1be426e80a10656)) (q (w 0x147c05a807e83db 0x139424e8483154e 0x217422e87d7011a 0x121c37d81a70de2) (w 0x78437f81ed041a 0x1be419483c911d6 0x17043e185bd0ba6 0x1fe3818673083e))) (q (q (w 0x13841d880b50afd 0x1bd41be8120811b 0x19cc1f988490e06 0x1be4046852309ca) (w 0x2c5c04e41a78856 0xeac1d686ff0c36 0x24cc210409d8df2 0x12c37a8673013a)) (q (w 0xcac1b186f100a2 0x145426e84df0d3e 0xca41b8857d034e 0xec412d84e309b2) (w 0x12e37c842b011a 0x1454050869f130e 0xec412d83c91092 0x23aa028c6f9011a)))) (q (q (q (w 0x1bd420f85c903aa 0x13b433e851507e6 0xf243398109020a 0x12a04ec6f9011a) (w 0xd41f9845500fe 0x15fc2b8851511ce 0xf2402886f50df2 0x261c0fb804a80a3)) (q (w 0xf24028869f05fa 0x1be404683b104b6 0x12c079809c8097 0x1465318bd48097) (w 0x2a1204ec6f90651 0x416084815d11ce 0xc143768b150d9d 0x26f407282f30b3a))) (q (q (w 0x136432a83710016 0x10ac1a18441020a 0xf6c34e86f700fe 0x17242c983ab0096) (w 0x1bd451385bd0b4a 0xd4c33983f30de2 0x23ac20587030b3e 0x197437c83c9013a)) (q (w 0x1bd403f8b5e820b 0x41404e840b07e6 0x24b432e407f8dfe 0x2b82082c673013b) (w 0xbe45cd86ed0426 0x2fc42481050cfa 0x154c2c986eb0afe 0x1be437a841f0b92)))))) (q (q (q (q (q (w 0x41603f83f30ce6 0x10430d89cd0d21 0x18f408c8983023a 0x15c42bf8849017e) (w 0x1bbc34e86f706e2 0x150c2a985930f52 0x1be437a841f0b92 0x19f437883f30ce6)) (q (w 0x1fe03f810505fe 0x136407980510235 0x41417f867d00fe 0x1bd420f85c90aa6) (w 0x67a028c3f30ce6 0x15fc0ae80bf01b6 0x17242a9804b06f6 0x19cc37c86f5083e))) (q (q (w 0x24402e805107e6 0x574080867c80ff 0x136407988e50236 0x88c02e809100fe) (w 0x17242a987a90096 0x19cc37c86f5083e 0x19f2028c05107e6 0x229c08183a30aea)) (q (w 0x23440a280f30d3e 0x19cc4cb842b0dea 0x2fc28a804b0792 0x1bd203fc0510c5e) (w 0x15242de88171676 0x1bac33e865d125a 0x2cc34f89870206 0x18bc05f85150ce6)))) (q (q (q (w 0x10a414887dd0de2 0xf24028807f0096 0x1a42968bf88123 0xe5420f83a500de) (w 0x15242d485bd071e 0x27437541058a9e 0x41458786cf05fa 0x19cc377869d0dee)) (q (w 0x137437880bf0656 0x18f4052837100fe 0x12c0ae80db0cfa 0x18bc04884d906fe) (w 0x1fe37a80510a2a 0x14426e80f10095 0xca2025c07f0df2 0x14621484a303ae))) (q (q (w 0x1d1a03fc04b0f7d 0x5dc39640918d1a 0xa8c187409d8e3e 0x3c62c9830c814b) (w 0x294082c8270645 0x50c5a08310828b 0x286442c82d90cd6 0x1da40b7817102d6)) (q (w 0x156429b84c882ef 0x5dc3a5419f88ba 0x1ef4004821f02c6 0x5ac50c843d0872) (w 0x58e3bf816f02e2 0x264409e81430cd5 0x97400b874b09e2 0xf3c35986b70782))))) (q (q (q (q (w 0x13ac29186191636 0xc9c21c8163003e 0x5ac50c843b087e 0x1dfc3b4816f02e2) (w 0x58e15e8546827b 0x19ac004821f1371 0x183416c83f305fa 0x286421e843b0a62)) (q (w 0x1dfc3b4816f02d6 0x4f40b8836f0026 0x19ac0a1814482ef 0x1be4359876905b2) (w 0xdbc2978a190f0e 0x4c291817102ee 0x5bc21c813d087e 0x299209ec85902d6))) (q (q (w 0x5c454e80131296 0x5bc21f816b0872 0x2c243264177887a 0x19ac0a185230d66) (w 0x1da450c852f0df2 0x8fc0b8816b02de 0x10e442c82d90c32 0xbc421f813d02ee)) (q (w 0x4f60b7817110b2 0x5c430c81b91635 0xecc11584b68287 0xbd4288814282d7) (w 0x4f609e82f30e22 0x1e240bd82210e31 0x50e3c886fd0c56 0x1a020b7c01701d1)))) (q (q (q (w 0x2f2c33f40c5818a 0x474545865a82e3 0x17242e185531106 0x5d4095879f0842) (w 0x2424b8919093a 0x6140278329085a 0x22d402e83790482 0x5de09e89070746)) (q (w 0x6160ac815d0935 0xb41dd87ef02ee 0xf2445a8379120e 0x5bc1f380b7017e) (w 0xbf438340b7827a 0x5bc00983c882ef 0x5be18180b7816e 0x5bc01a83e701d5))) (q (q (w 0x3ac09183a081d7 0x290205bc0b70826 0xca2075c13d1092 0x4f43d44123827a) (w 0x69e09e88e882df 0x3a0dcc13d0fd9 0x4f4424400f827a 0x25e09e809683ab)) (q (w 0xe5a0f6c13d11d5 0x4f440641f7827a 0x8ce09e85f88447 0x22aa087c13d021d) (w 0x4f4549425d827a 0xbc609e8b8c852f 0x44a18cc13d0775 0x4f44654113827a)))))))) (q (q (q (q (q (q (q (w 0xca609e8b16864f 0x12ea050c13d0141 0x4f46034353827a 0xd8e09e8b4a86bf) (w 0x9021b7c13d0fdd 0x4f42194241827a 0x2a609e80a886fb 0x2e921cbc13d14fd)) (q (w 0x4f415a43a1827a 0xe9609e8972856b 0x702106c13d0419 0x4f458241c1827a) (w 0x63e09e818e8777 0x121a200c13d1181 0x4f422c440b827a 0x23609e808c8867))) (q (q (w 0x1a2a028c13d00a1 0x32c09f413d827a 0x10e62a8898a827f 0x170c29b88830b2d) (w 0x10ee11084210b92 0x2b7221ec2fb0ddd 0x2e1a21fc73501ae 0x168a227c997016e)) (q (w 0xbf42f1445585e6 0x1a0a231c47f08b3 0x121e558847185fe 0x27c43d082810625) (w 0x164c039871d0406 0x1a0c55885ad0a6e 0x1882140c31d0636 0x84c10e84c506a6)))) (q (q (q (w 0x11ac38e82ff0502 0x6c15d80650466 0x1ccc23180090bc6 0x4b210ec45508fe) (w 0x8cc235825d021e 0x178c00d82bb00ca 0x1cd2096c21d08fe 0x754227421d8672)) (q (w 0x115628d84828503 0x190a065c0cb0c85 0xbdc38e82df03e6 0x198c17e870701f2) (w 0x118e10983ba83e7 0x29b2235c2a30626 0x4b439e842900ca 0x128628882bf03e6))) (q (q (w 0x1d7c331812f0e6d 0x17412e88310e6a 0xc7c18d8379074a 0x48a097c12d0e7a) (w 0xd1418c44ad89b6 0x271409144bb86f2 0x107456d823a897f 0x8ee0b482e90246)) (q (w 0xb6410982a30619 0xb4424c8aeb0e86 0x25c25f823b14fa 0x164c25680650946) (w 0x12ec3998ab10b5a 0xc7418d82f30e3a 0x128438381f30daa 0x1cca11dc12d0e7a))))) (q (q (q (q (w 0x16d42d48ab1025e 0x8ec39a80d715ba 0xc7418d81f30daa 0x5d41978122825f) (w 0x10a40eb812283e7 0x1cf4251812d0e7a 0x1c1a096c511025a 0x4bc341812d05fe)) (q (w 0x1d7c02e83a4825b 0xa52097c31f0636 0x4dc39b41d784ba 0x4bc0eb80830c42) (w 0x4be39a83050d06 0x11141d1845b102d 0x16d42d487e7071e 0xc8418e831b15ba))) (q (q (w 0x1ccc065812d0e76 0x842065c735025e 0x28cc40b822f04ba 0x4de22d812f8196) (w 0x75e0d380bf0ae9 0x234439b880101e6 0xde1d18683006e 0xfcc39b81391269)) (q (w 0xf2401b87330522 0x1c74341831d0636 0x7b201bc3a305ee 0x2344472810b0166) (w 0x7c3a1410b8792 0x174c1f985fb0a02 0x42c09784450fba 0xbf409b80370792)))) (q (q (q (w 0xc8418d80cb060a 0x5dc288812d0e76 0x32e2888706806f 0x1c1c163846303fd) (w 0xe3c1d28732825f 0x17418e831b0746 0xa542438732826f 0xc7418d805d026e)) (q (w 0x1cd406b8470826f 0x126c205842d0c5e 0x81439981b706f2 0x16ac18e8137072a) (w 0x4bc14380bf0bb2 0x176c29b85830506 0x5ec18d83210896 0x4b439d80370daa))) (q (q (w 0x1c741508642806f 0x4de1538642825f 0x190c15082f90e39 0x16ac18e8ab10d06) (w 0x1b540bd844b0bb2 0x4b439d831b0642 0x4de09b874282ef 0x4be01b82f3025d)) (q (w 0xdc097801f026d 0x1c72097c459006f 0x151c11a87430546 0x9740918475098a) (w 0x8cc14c81770e66 0xaec11f80650506 0x112c2ed85830036 0x1b542d1817b0a1e)))))) (q (q (q (q (q (w 0x1cec01b873d025e 0xde190831b025a 0x1c743fa82ff13e1 0x171410e412d8e7e) (w 0xc7418d87a50e66 0x1cdc3a1873f063e 0x16942d88285017e 0x4be11f80371076)) (q (w 0xa8c097858b0259 0x4b601b871d09ee 0x48c0b3846d02c5 0x4b43a184d7147e) (w 0x4c16682bb04fa 0x23f2096c0370036 0x1d0c14c84b509ae 0x15644038283090a))) (q (q (w 0x174c29b85830bd2 0x1cec0bd844b0bb6 0x87c190831b025a 0x4c01b873f0e3a) (w 0x4b623f801b047e 0x4be190831b1161 0x1cca09bc1310c85 0x4f42274163889e)) (q (w 0x4bc399873b02cf 0xc6c2d487e71562 0x16c421f858f063a 0x87c09b83130b16) (w 0xa8c23880370e7e 0x58c21f41778e86 0x169418e831b1562 0x174c097873b0b62)))) (q (q (q (w 0x58c0ea843e82c7 0x267432141638b62 0x162c01b873f026e 0x1c7434186d502c6) (w 0x1b5438e817705fe 0x2fc2f38734826f 0x1ccc03987a10ebe 0xc7c18e831b074a)) (q (w 0x24c1a2873482c7 0x22dc4e0875f12aa 0xc6c4f8816300ba 0x10a4341827d063e) (w 0x4dc36a812d0e7a 0x76c36e413785fe 0xc4c188829b053e 0x164c29b855913e2))) (q (q (w 0x4dc39d812f0bb6 0x1c354873905fe 0x1cfc38e821f057e 0x1e36a812d006e) (w 0x190a096c1890709 0xbcc003413784f6 0x58e3d28736800f 0x4bc0bbc5d90b56)) (q (w 0xc6c04684290e76 0x1cfc36a827d063a 0x1c2d1873d006e 0x7fe00387070a22) (w 0x4da10ec0070195 0x58a09bc7350636 0x1d0c09b85b50b52 0xc7418d81ff003e))))) (q (q (q (q (w 0x7fe00380370e7e 0x1cec11dc4290801 0x168c10e812f0e7a 0x7fc39980070daa) (w 0x7a148c5b50fce 0xc6c19c42cd800e 0x844b4430d863e 0x2041d240218852)) (q (w 0x174c2f48b8f0c42 0x1cd4010873b025e 0x1cf41668743061a 0x9f42d1821d0522) (w 0x1c01b873f0daa 0x8639b81ff0e66 0x206091857909bd 0x874148873d087e))) (q (q (w 0x1ccc01086830b46 0x48a003c00703fe 0xbf4003402189be 0x8420585e3025f) (w 0x7fe18280068043 0x25ac3a182fd003d 0x1a0c21f85b50fce 0xc8418d802103fe)) (q (w 0xdc39f873b000e 0x32e09780ca8043 0x5dc4b540218042 0xc7418d801f0e86) (w 0xdc39f873b0642 0x1c17e80210e66 0xc7418d81628043 0xbbc1e788d0825f)))) (q (q (q (w 0x1ccc0c6858902c7 0x4dc2da85a9025e 0x7c3a1808d04da 0x1cfc13e842905fa) (w 0x32c22c8007006e 0x232003c0070042 0x1c1a010c42905fa 0x1c21e403785f6)) (q (w 0x5c10587328197 0xc0c36a86830272 0x1bbc17a871d0602 0x32c3838737000e) (w 0xe8c0eb40cb8e7e 0xc0c4728683025f 0xdec26c8b3d01e6 0x1bbc17a871d00aa))) (q (q (w 0x1560658737000e 0x2fc3d083010da9 0xc6c34181390bce 0x1bbc17a871d063a) (w 0x1543998737000e 0x15407085e680ab 0x1bba02ac0070dde 0x179a065c0070226)) (q (w 0x1c377858901c6 0xc8a02ac0cb00aa 0x44e18680cb90aa 0x4de00383030ddd) (w 0x4e402a81130e69 0xbd438e81370d06 0x15639b80070dde 0x1d0c00380790ddd))))))) (q (q (q (q (q (q (w 0x144401b405580aa 0x20c2003c0070dde 0x15201bc44f02de 0xd4c2614007800e) (w 0x1e63e0811a80ab 0x5d416c8af917b9 0x44e23182030622 0x1f0c41685df09f9)) (q (w 0x4c41508844826f 0xdb43d88aba82ef 0x133458141d78262 0x4cc0ffc121083e) (w 0x17ba10ec2a7018e 0x205c5de87f51682 0x202c4d980091692 0xc1417c812703a6))) (q (q (w 0x49418181230666 0x144400f8013074a 0x4961d0805d05fe 0x7b2093c3fb1759) (w 0x238c216426d8826 0x245ae83790802 0xa4602e85110026 0x17bc5d68b6d0439)) (q (w 0x132c00f8bc30a22 0x144433f82910602 0x532166c1250523 0x1744fe809b05e6) (w 0xc363d98a96860b 0x6561c480730329 0xc1218dc7cb04ed 0x27f4091880b007a)))) (q (q (q (w 0xbf40048125111a 0x614166805d04da 0x4c166826d118a 0x6164628184859b) (w 0xc762dd882b0d5d 0xe240ca807308e5 0x6bc0b7835c832b 0x16c17981e1029a)) (q (w 0xbf41e5805d156e 0x26a0d7c9fd0246 0x5341f4816f06d6 0x6bc21682f3067e) (w 0xbf4091800913fa 0x6141bc831d0796 0x26e17f805d0026 0x17bc0d7c4090439))) (q (q (w 0x876265867f175a 0x2f0c35180dd01b6 0xb3404d8511003e 0x2b1c28581948137) (w 0xef404c836706ca 0x1741aa8305029a 0x27c42d3805b13fa 0xbcc18d40999232)) (q (w 0x3420a80eb1482 0x244fe802901c6 0xd445a80df05fa 0x17400982cd0136) (w 0x9dc1a9809881bb 0x244fe80330052 0xd445a80df05fa 0x4c091805d059a))))) (q (q (q (q (w 0x53617582f30136 0x26618282f30131 0xa406f84a70946 0x17401a88b50066) (w 0x48c16682fd0012 0xb5a0cac09b0026 0xd4c3098099038a 0xbcc0a682770a3e)) (q (w 0xcc01480e3001a 0x37c17e800913fa 0x1741668035116a 0x26c00980dd0246) (w 0x8745e14029832a 0x38c06f8029003e 0xa628882cd0136 0xa9c2f78b6d03fd))) (q (q (w 0x2fc5d680ef0996 0x2f0c14881250606 0x11ea01ac511003e 0x116c1ea8b2508de) (w 0x644216833f08ae 0xd540b484331712 0x2412f82730b4e 0xbf417d82d701de)) (q (w 0x1274251851d05fe 0x125c17983a50246 0xdfc01a81cd0212 0x174014800b0022) (w 0xbec5a140298026 0xc2420f83f3036a 0xa410f84650b92 0xd600386ad0e92)))) (q (q (q (w 0xd601a82f30e3d 0xdf417d82f308dd 0x26401a87508133 0x77201ac0130d0a) (w 0xa640fd8a150756 0x1a9c0b28b448133 0x61204dc37f16c6 0x146416b40dd9712)) (q (w 0x56c0ea8509092a 0x3741bf809b02b2 0x115a06ec299156e 0x10cc0c881dd17a2) (w 0x147416b825f02d2 0xdfc0e68497093a 0x374216815d067e 0x48c04c83cb0532))) (q (q (w 0x2ada04cc0290026 0x11dc236800f085a 0x21740ea850b0866 0x73424b41258532) (w 0x3740a3809b02ba 0x25c0f083cb06be 0xbcc09280990946 0xbf4004803505f6)) (q (w 0xa6400983a50246 0xbcc17d885c806b 0x285420c81848133 0x4c04c8123024a) (w 0xbcc17d81090532 0xf419a4035806a 0x7ec1d184528133 0x16c04c81590796)))))) (q (q (q (q (q (w 0x7140e481cd0052 0xe943a880130246 0xbcc39640998026 0x1eec090409b82ee) (w 0x4861bc84d881bb 0xa2455a80410335 0x154c2c1896707ba 0xf145474125800e)) (q (w 0x225423c41478296 0x5d400d84290c2a 0x1f0c1428287047e 0x834317414b905a) (w 0xd2c1e483f0829b 0x1c4035852082cb 0xbfc349406b800e 0x5a617d86fe80e3))) (q (q (w 0x616329813100e1 0x108a0c8c3010995 0xc8c3b7419587f2 0x18ec50282268337) (w 0x4c400f8799055a 0x2fc17d872d0d26 0x38632982f501c2 0x38417d8b8b03d9)) (q (w 0x4c647d849681c3 0x84c16c809905ad 0x27443981d70c5a 0xbcc3298983006a) (w 0x36c34980ef0126 0x243b78751017e 0xbf41b4837104da 0x261c2e78107118a)))) (q (q (q (w 0xd601480e10dfe 0x734084837f0261 0xd601a83cb0b9e 0x482049c3c9130d) (w 0xd404985cf020e 0x245d3809a8133 0x36c34982fd0ca6 0x2643a882b9017e)) (q (w 0x101c21480930b9e 0x38437f80350792 0x1cb40eb8652806b 0x2661a583848127) (w 0x26e32980c702ed 0x1a4c1ea860f0ca5 0xbfc072409d85fe 0x59401980988263))) (q (q (w 0x596177801a8133 0x3400f80e70edd 0x41c5de4177820e 0xae4205842a8393) (w 0x2e405983b10c5e 0x16f40cd87988167 0x1d844b38549003e 0x1a4c08380f30166)) (q (w 0x7240bb86ff0202 0x2e40b28101117e 0x1dba059c107177a 0x1e64153879901ba) (w 0x139445f801f0ca6 0x179c06d80b50906 0x1f6419140b9879e 0x19c445f892d01bb))))) (q (q (q (q (w 0x35c3cc87170ede 0x40605c87610d26 0x1bfc396863b0289 0x4043b082f90f32) (w 0x7c37f80b90ede 0xbe413e872d17b6 0x2e637f801f0202 0x1dbc07384290035)) (q (w 0x9642f9800d0886 0x24a05cc3cf0172 0x1a4c16b82f305b2 0xbfc24880090ea2) (w 0xbec37f82fd11a2 0x2e4006849f080e 0x4405983cf0836 0x13fa049c0b908d2))) (q (q (w 0x1d940e540b98f72 0x2ef404941018ede 0x93c1a3809282cb 0x220bbc0b302ca) (w 0xbcc39682fd013a 0x59412a86ff02ee 0x16f4080409d847e 0xf5437f83dd0a92)) (q (w 0x1d4417f82fb0d26 0xda417e80090ec2 0x1dba080c0930166 0x5920bbc3a30842) (w 0xe9400d416585fa 0x2f4008800d011e 0x241a0b2c2ff02ca 0x6c018c3a50062)))) (q (q (q (w 0x1a4c0c280bd0782 0xdbc179872d05fe 0xbec37f83cb0ec2 0xda40498bbd02ca) (w 0x4020b2c0930166 0x40617982ff117e 0x2f020c2c2ff117d 0xcac22b812308da)) (q (w 0x24ec3af8175174e 0x4041e081850fee 0xbec37f876101ae 0x1a4c03982d7036e) (w 0x27417e800905fe 0x4060b287510166 0x4041e580351111 0x2cc008800d013a))) (q (q (w 0x75c0b4403582ca 0x1a4c17e80090ca6 0x1d44173872d05fe 0x2ef401a82d902ca) (w 0x36c0a640358126 0x2760bd813e8127 0x14aa059c0070a49 0x1c29640db800e)) (q (w 0x596003859a8203 0x5e20b4c0070a41 0x1c5414179800e 0x10e0038042830b) (w 0x2ba20ddc0070375 0x1c47c41c9800e 0x2be00380ae8397 0x8a0ebc00708c9))))))))) (q (q (q (q (q (q (q (q (w 0x1c0564023800e 0x7ee0038314815b 0x1132022c0070089 0x1c08841ff800e) (w 0x120c2c1817e800f 0x462088c4e50b92 0x150c05688110082 0x228c2e485930aa6)) (q (w 0x3ac37f8653083e 0x1df42f380bf01c6 0xfcc01a83c90d86 0x1cb409c81150a2a) (w 0x1c6038876f05e6 0x1c42f382fb0261 0xfe40944071806a 0x4a61bd822281d7))) (q (q (w 0x2a3c30d4087810e 0x1a22098c6ff0dea 0x1a5a0bfc0090786 0x141442983f701ae) (w 0xcac4fa83df07ca 0x1dc095421d803a 0x4a095c129010a 0xdec26c842d0482)) (q (w 0x10ea127c37b006e 0x186c37f86fd0766 0x1d7c195890c84ab 0x2d7c5ad812307ae) (w 0x1dc02e80870012 0x740958129010a 0x106c1e08017049e 0x24ec344425986f6)))) (q (q (q (w 0x18342c284310702 0x17408789f506a2 0x5c005801d0256 0x441e88129010a) (w 0xdec20d83c1049e 0x1a3c0bd8ad0821f 0x9b633e86930c2e 0x18a45d3888302d5)) (q (w 0x21d42a78485048e 0x35c1ee81430a7a 0x9b412a88d500ba 0x43c18c805702fe) (w 0x174043800905e6 0x4ac094808500ee 0x441e88017003a 0x15e12c837b049e))) (q (q (w 0x112c2ec85b70439 0x9b40bd83190656 0x2433e86890d1e 0x214c4dd8322821f) (w 0xcac4fa85050e06 0x7412e83190062 0x109426a840b021e 0x15c02783870482)) (q (w 0x441e8841b0782 0x1dc042812b049e 0x5c043812900ba 0x20ba0a1c00b06f6) (w 0x5ae01883dd0746 0x4c41d9822113a9 0x50c0b5861b0dfe 0x43c24e801d0012))))) (q (q (q (q (w 0x90421284d50816 0x15c0278497070e 0x441e8841b0782 0x1dc042812b049e) (w 0x5c043812900ba 0xc2098c00b06f6 0x4c437a817f04ba 0x109426a840b021e)) (q (w 0xf0402b8241070e 0x93c00e841b07a2 0x1dc02780850256 0x44005812900ba) (w 0x46043801706f6 0x46008804d0251 0x247a018c2490511 0xa8c267404d89ca))) (q (q (w 0x15e486895e809f 0x149a03bc5eb0ea9 0x10a42ab408582d2 0x1c1409c867e810f) (w 0x4a61d58206821f 0x9ea095c3f71251 0x692098c6530912 0xc4c513826906b6)) (q (w 0x4e62c585bd0622 0x7a0a1c2371669 0xcfc09141a585e6 0x43e087870c843b) (w 0xfb2110c25f05ad 0x4ce47886510266 0x1b6211bc0bf0bcd 0xfb2088c41f0222)))) (q (q (q (w 0x194417a86fd018e 0x6c11f87de848f 0x91c124c409054e 0x1bf432881a50f2a) (w 0x10d20d2c13305ea 0x5ec57b8289047e 0x3160628722848f 0xc42127c3a30d81)) (q (w 0x114492425585ba 0xf0430285ca84b3 0x17020cbc2ad032e 0x160c57a425f8296) (w 0x9ce2ca884684db 0x16f20dec3a30379 0xf82136c5c904da 0x1f0c41685b3009e))) (q (q (w 0x14d42c580ac809f 0x162c23540ad8a82 0x5440a7820484ef 0x4440d885bc84f7) (w 0x15611780548223 0x2fca0d8c0d700fd 0xf72095c3ad0256 0x4042e8429187ea)) (q (w 0xffc0b2410182e6 0x35c0a688c682cb 0x11ac3784173817e 0x1ac215cc71f0eaa) (w 0x36c0d0838305ba 0xa8c49b41a182d2 0x55e0ab8960859b 0xb761f9844f0805)))))) (q (q (q (q (q (w 0x4e61d581390971 0x292173c20b17c5 0x52c08c858d058a 0x286c5d442ef8d92) (w 0x48a17ec3330bde 0x172417e830595b6 0x241dd821303fe 0x64438786a10946)) (q (w 0xc2613e85110666 0x11ac2c8882505f9 0x1444184871b0dd6 0xc5625183048613) (w 0x7ec5f143098612 0x1c3438786a10e2e 0x1bc60941fb8e12 0x292c0e481690b92))) (q (q (w 0x5920b4c0f701ea 0x182c4958375080a 0x5a42ba81c900d2 0xb8411482250a4e) (w 0x2d04052831305c6 0x7ec37581d30cbe 0xeac38d86a10e1e 0xc2438b87090e1a)) (q (w 0x5962f4813880d3 0x144034c51100d1 0xdc42d68a0a82d3 0x72610f808b03ae) (w 0x1a84387811516ba 0x97c1dc41fb8756 0x74c463817304bf 0x2418080210dd6)))) (q (q (q (w 0x5a438b83ab03f6 0x1a4214871b0e1a 0x29416289668043 0x52c0fdc58d0a9a) (w 0xeac0e442e18546 0x1cc3c286cb0f32 0xc3c16d83ea8393 0xea43e1858b0a02)) (q (w 0x46c495854d0a92 0x1b0c10a87a7140a 0x231c1fb820b0dbe 0x110408a820d0142) (w 0x724180800900e6 0x1a421483010012 0x19d2050c1690042 0x9540b241c981f2))) (q (q (w 0x7242ba420d8b16 0x66a12ac7990756 0x231c37f81dd04da 0x1972136c429011a) (w 0x3e41628593014a 0xeac513893d0b92 0x231c12a83f704da 0x231c0d88429011a)) (q (w 0x10a40b480a1011a 0x1dba050c02100d2 0x7ec463425585ce 0x154404681730296) (w 0x1dcc0b482550dea 0x1a421480210142 0x28641283228043 0xec414985710c29))))) (q (q (q (q (w 0x19120b4c429029a 0x5a446383f7032e 0x1a401087470eaa 0x231c1fb82ee832f) (w 0x1bc4237808d02e6 0x1d1c0288751032e 0x10a401087090eaa 0xe8c569402180d2)) (q (w 0x65e00b802080d3 0x170426580d7009d 0xdc46383f70646 0x65c5e185ef06f2) (w 0x58c0ac41978042 0x10a41c38401031a 0x841bc8011032e 0x1440b1cb490043))) (q (q (w 0xe140ba893e831b 0x172419582cb0a6e 0xfdc1dc8c1d1256 0xdcc0b485a7118e) (w 0x27c3988705022a 0x1c7c0c6872d0e46 0xe120b4c1630042 0xcac164858315ca)) (q (w 0xee4492893d0b92 0x2340b988c707ee 0x58c21481690dda 0x1cc4382818d013e) (w 0x88a0b4c0210e46 0x5a41bc816300ea 0xedc1cc40218042 0x27c401041638676)))) (q (q (q (w 0xc8c3864021822a 0x8400941698e36 0xf244f5812282e7 0x65e0108b58831b) (w 0x7ee2a485bd02d1 0x231c0398979023a 0x454180818d0012 0x2f8a0c6c70902e6)) (q (w 0x4541e4820716ba 0x87c0eb42078e12 0x1724180800900e6 0xeac10388c70772) (w 0x1c24386818d0e2e 0x65c0b9870f0d42 0x3e435f8006831b 0x16640e18513181e))) (q (q (w 0x84180800900e6 0x2f240c6802116ae 0x63608a89f10042 0xcfc2be82090055) (w 0x179c05a82750246 0x29ac09140b58036 0x4ac30e822f040f 0x1bac05a88c701ae)) (q (w 0x6340cb80210e12 0x3e449c40b582e6 0x179c0e1823f017e 0x4ae02582a30036) (w 0xb82069c0d30239 0x231c5af820981ae 0x65c05a812b8256 0x2d60c6802102e6))))))) (q (q (q (q (q (q (w 0xc1a12ac5e7118d 0x2f240c68115016a 0x2fc0a540b58042 0x2db451385e70b82) (w 0x97a136c1d30dd6 0xeac13688c701ae 0x1c2437581d30e2e 0x2d40c6819702e6)) (q (w 0x6340cb81730256 0x2d60108bc90042 0x43e087851310d5 0x2d60108115016a) (w 0x4ae0a785e10d85 0x48a0a7c0170169 0x179c4a0802d1166 0x6e4015402d8022))) (q (q (w 0x174091833b076a 0x8fc01688c71412 0x8437581d30036 0x6360b980b5029e) (w 0x6c104802d118d 0x65c010818d16be 0x6360b9814f016a 0xae19d83b50055)) (q (w 0x35c1fb81110645 0x107c2bd82868223 0x2fc2b889af02ea 0xf241f982a3125e) (w 0x2d7a12fc44f0096 0x2cfa136c14f0042 0xee441d84b10bf6 0x16342e0898b0626)))) (q (q (q (w 0x1c5c00d814b047e 0x9b406b82a30412 0x2d4010825f118e 0x6340b98197029e) (w 0x8408780211792 0x8403d40b5822a 0x17430840b5816a 0xf3c49d86a704ba)) (q (w 0x79a087c0110782 0x4c05a842d0322 0x18740318b9c829f 0x162c2d283bb045e) (w 0x1c2438d870d08d6 0x124c1b881e7029e 0x144405a842d0946 0xde440f40638026))) (q (q (w 0x4c03180b5085a 0xeac132863e80c7 0x2f0c38b87130e12 0x51a0a7c0b500c6) (w 0x88c041861d0456 0x10041bc801703a6 0x18c2168717029e 0x4c2f78511016a)) (q (w 0x12e40f1824c80c7 0xaa4155830b149a 0x18dc327814788ba 0x53e15686530c96) (w 0x10aa031c0631691 0x5ce025808d08d6 0x12aa071c0e300a5 0x1c2438b80b300de))))) (q (q (q (q (w 0x11fc09081e10ab6 0x3d4071808d0856 0xdc4386865f01ee 0x179c26c8123017e) (w 0x2ce35080f30792 0x22241e080cb085d 0x197c0c2855d08fe 0x1c2438986a101e6)) (q (w 0x2cc46383f7002e 0x1c3402980190016 0x6605a80630e36 0xeac60e81171249) (w 0x44438640cb87ee 0x74c37588c70e36 0x2d438d80b30032 0x38c2f3401980c6))) (q (q (w 0x84c1dd866e8167 0x144c02981c71066 0x19d433482c501f2 0xb9c3cc411181f2) (w 0x32a08bc0170eaa 0x21f45018671065a 0x3e405988c7022a 0x2406486448167)) (q (w 0x1d443a6830108ba 0x45c05986688197 0x2d4088801701f2 0x952059c01900c6) (w 0x2324088c0bf01ae 0xb14059894d0cba 0x18c00c80f90592 0x2ce5a080a48033)))) (q (q (q (w 0x68208bc3610735 0x45c40b405f80be 0x8bc1dd41178946 0x63647b8226830b) (w 0xe6a0c8c6090245 0x48a0cbc4a303c2 0x6440ad41a183c2 0x38c386415b880e)) (q (w 0x38e1e4871b03da 0x1c2438980eb0c7d 0xc04004870d002e 0x2d62071c0e3118e) (w 0xf240d041918342 0x14c0e3841e8343 0x16f40c881a11792 0x6461e4811b0a92))) (q (q (w 0x2d5c0cb812f06a9 0x5c1e4819100e6 0x6461808009022a 0x78e32382c30621) (w 0x2d5c5da8b791761 0x84c1dd8b5916f6 0x46c2a4858b03c6 0x242898017016a)) (q (w 0x14a0f1c8c70602 0xd541468833038e 0x1d545ab83bb0426 0x240c881e300e6) (w 0x38c08a80170602 0x64605a80630032 0x82c158838906a9 0x45407083010012)))))) (q (q (q (q (q (w 0xac45f140e1802e 0x66a104c79903c7 0x82418080090416 0x15242de80e1118e) (w 0x78c3a8419b8236 0x1d520cdc0170336 0x231c0cd8be50196 0x644071801701c2)) (q (w 0x32e0318019016a 0x1544003c0070ce9 0x68446380d7031a 0x1e1403180190236) (w 0x1c0c5ac871b0d96 0x15400440e18196 0x128c0708073077e 0x1bd2070c38b16b2))) (q (q (w 0x11ac0d886fb01da 0x5cc463854d0b66 0x2d403185490b16 0x2f2406b80ec81c7) (w 0x231c0718b7b16be 0x15242d9858b02e6 0x38e03180b50a9a 0x6461e48211032d)) (q (w 0x2d40d888c7030a 0x2c20cdc38b00c6 0x66c2158b5f011a 0x46408d80730012) (w 0x18c05a80e101c6 0x241a058c0cb0032 0x1d54070c25d022e 0x38415c40e396b2)))) (q (q (q (w 0x2d7c11f82cc81c3 0x5cc46380e10036 0x38605a806301c6 0x2fc2f381b1118d) (w 0x162c2a4811901c7 0x6403180b101c2 0x4a43b940b18196 0x73c08c40e18f32)) (q (w 0x1dcc52585c90aa6 0x292c38b41178f32 0x179c05f818d0e1a 0x5ce02582a30b7a) (w 0x152408c80bf03d9 0xf24025811702e6 0x1c0c46b818c822f 0x5ce00c80cb0e36))) (q (q (w 0xfdc0768a270f15 0x1bd42a8818c8337 0x16f40b9819b0e1a 0x4642a685490b66) (w 0x2d408b88c70362 0x2c403180cb0032 0x1b2c3c28006822f 0x5ce02e89b0800f)) (q (w 0x231c4b380070ee5 0x1c6c38187550102 0x1c2407f818c800f 0x3fe02580810546) (w 0x1c2423781b10319 0x8920e7c0630de2 0x2a04052831304e2 0x1bac0e987170aba))))) (q (q (q (q (w 0x15343e1870f0d42 0x1bd20f1c5490b16 0x4642a485bd0646 0x824151818c8413) (w 0x18c05a811903c6 0xdbc30d418d88fe 0x46c02e805f052a 0xc8c2e485930aa6)) (q (w 0x1bac37b869d0dea 0x63406a80d7019e 0x1c07f88c7039e 0x18c0658019022e) (w 0x24dc46340078162 0x2d7c046823f0546 0x1c2158b590036 0x18c05a80190196))) (q (q (w 0x9744e48056800f 0xde404084a30246 0x46407983808033 0x1c1407c866080af) (w 0x46c06e88c680bf 0xc0400480730342 0x1c38f805f0e62 0x15418340b180c6)) (q (w 0x16cc07688c70322 0x2c407181190a9a 0x1cc408a84a300be 0x1c8c03180b50e52) (w 0x5f202ac0070e3e 0x2341f884250656 0x2408c8301017e 0x16f42d385530ba6)))) (q (q (q (w 0xf2452581290b92 0x1cb4031805f022a 0x1c39880b50e3e 0xfdc022893c8163) (w 0x11405888c6808b 0x1c7c02a809f00be 0x1cc438286a500c6 0x1c39180b50e52)) (q (w 0x11403a83a4808b 0x1c03d800700c6 0x25ac0418b7e800f 0x1161cc839d0656) (w 0x1e003811513e1 0x2a8a02ac353102d 0x50c0c7822f12f6 0xd4c23381f11246))) (q (q (w 0x14dc13d81d680bf 0x20e114831280c7 0x20a058c0c10e11 0x1bc0694083853e) (w 0x2d600f800680df 0x22f453681e50775 0x135c0ea8c2e8183 0x75461640cb8792)) (q (w 0x17a067c3c909ae 0x1562338055084e 0x48a02fc4a90dc9 0x2d1c0a540d388da) (w 0x38e10e83ee81bb 0x2ea207fc0c71759 0x4c05883ad062a 0x2c3c2a485bd0842)))))))) (q (q (q (q (q (q (w 0x3fc28882f70012 0x179c058c3330bde 0x3fe05f80d7118e 0xa2208bc1a51791) (w 0x10a40f98205058e 0x4a60048513022e 0x15b409480dd0e35 0x1cc2a6854f105a)) (q (w 0x2c417b8009161e 0x6241cb40dd81fe 0x280c03b8a208253 0x10a4091832f02ea) (w 0x2c407f80dd16ae 0x132c03bc01f022a 0x1dc03f80b185ea 0x2d9c37f407f85ea))) (q (q (w 0x2d7c17b80510012 0x1bc437a885300fe 0xbd403b80b10096 0x5740ab4077803e) (w 0x109c1bc803680ff 0x4460a807f1382 0x2fc06b88c703ee 0x59c03b403780ee)) (q (w 0x15e3ec805680ff 0x4c2fb83790646 0x1fc46385ef1786 0x132c00f8077006e) (w 0xbdc11d403785ea 0xdc03b82f516be 0x2c628981a480ff 0x1dc289823b022d)))) (q (q (q (w 0x12f409140dd806e 0x174030861d01ff 0x2406e81fb07ba 0x1fc463807705ee) (w 0x2c60588bc880ff 0xdc17a808d0852 0x17460940dd80fe 0xfcc20f82f10b92)) (q (w 0xf2449780bf089e 0x45c06e870c822f 0x7c01b807700fe 0xc8c1fb8056806f) (w 0x19ec3aa405786f2 0x1fe099876c80ef 0x199408f82c70a89 0xde077803681bb))) (q (q (w 0x47e10d82170395 0x484099ca4b0e99 0x47e08f85588287 0x50a080c1550201) (w 0x2fac2a4878b0b7a 0x1cc40c4143823a 0x50e23f84d90286 0x1d342d985bd0335)) (q (w 0x2fac2a685490f1e 0x11742eb415587ba 0x2a5c3aa81010512 0x1cc03683d50e9a) (w 0x7220aac11502aa 0x50c463815500ae 0xb2407c80f3003e 0x3f407d82cb0222))))) (q (q (q (q (w 0xd5207cc47f0a22 0x1dac5f5805d074a 0xb24165811101f2 0x44207cc511022a) (w 0x292c54b40fb8a22 0x1d2408f40fd974e 0x19c1ea82c70e9a 0x374144807300da)) (q (w 0x20b408a80fd0223 0x16f42a7856d0a9a 0x144404081190a92 0x2a640cd8a9681fb) (w 0x16cc41681150222 0x16f42a7856d0a9a 0x372088c1190a92 0x1e3c54c844b02e6))) (q (q (w 0x4442008057084a 0x7c00480fd118e 0x3f608c854d11c2 0x1b403382450201) (w 0x1edc06e8289088e 0x14443b5876f13be 0x153441688e101fa 0xbd407c80fb0232)) (q (w 0xbdc00480b108fe 0x11206ec01f006e 0xc8c2de85d306de 0x2d9a022c01106f2) (w 0x186c02286f10362 0x117446388530bfa 0x1bd437f87030096 0x144400f80dd0df6)))) (q (q (q (w 0xdc17a82f70012 0x191206ec0ef0162 0x3e602e8073074a 0x234402e83c102d5) (w 0x4bc08540fb874a 0x3cc09040fd822a 0xbb40128a7c8203 0x3041dd82350462)) (q (w 0xbdc28880258946 0x29a2058c0dd0162 0x2ba06ec0b105ea 0x1b4144828704c6) (w 0x1002020c04102f6 0x3cc5f340af885a 0x231c22381210bb6 0x42e2008057084a))) (q (q (w 0x160c08c80410239 0x2bc08540418aa6 0x5ec00f871b0e1a 0x1c22085c7130012) (w 0x1c3406e810b155e 0x7c38d871708ba 0xbd437582f70012 0x44601b80b10e26)) (q (w 0x35c02085c902d1 0x10ac009808d118e 0x1c4c17b80090222 0xbd405886eb006e) (w 0x4543868171003e 0x40407e41118162 0xbd437580d7118e 0xbdc05780b10e1a)))))) (q (q (q (q (w 0x13e421140fd806e 0x131441683a3050e 0x1c6408e82130a9a 0x172457e861d00c2) (w 0x3f4085804108b6 0xbdc00480af02f6 0xbd437580370e26 0x2c400f871b0e1a)) (q (w 0xbdc0f340618222 0x92a057c01f085a 0x15cc14481bf000a 0x1534293882d0ace) (w 0x1fdc0ec829d054a 0x2d745608845161e 0x2bc17b800902f6 0x454030870901ba))) (q (q (w 0xdc38986a10e1e 0x7c38d82f50dd6 0x5c423f81110162 0x16058870d022a) (w 0xf8c1dc83170239 0x1042dc85c903f6 0x1c3438982f70012 0x35c00f84030e36)) (q (w 0x10ac009808d118e 0x2c43758037000a 0x1044e8406185ea 0x18438480ed0b72) (w 0x7c38d870d0e26 0x4c04688c701ae 0x1bac01b80050856 0x4540f782f50162)))) (q (q (w 0x1a4c022826e800b 0x2043478019118e 0x2d6c34b81d10ffe 0x1a2400f800505ea) (w 0x241a01bc00505f2 0x97409184a31392 0x1417c81d080c3 0x292c589808c815f)) (q (w 0x2a341fb82588163 0x19dc22e80b1118e 0x1a3c17a86850cfe 0x1452886930ffe) (w 0x1bb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,12953534495),(3,136352328269855),(4,1425454),(7,98967590600839),(8,1695883),(9,1917043),(10,136905372664015),(11,1695927),(12,1085496718249287794),(13,1917106),(14,14362787926),(15,2039994),(16,9150643533478849101855),(17,1022662088029581465168818470943),(18,8892389095555791700082),(19,8560262142083443318919),(20,14429347855),(21,8892371093803075444918),(22,1085485721589276786),(24,11437499269896189689875),(26,16107331696),(27,113812407009312),(29,34155991763778153507848224),(31,128655343878160),(32,8782565639842110285384908540207126),(33,411077715827796721407849408258558233034758),(34,39050271295527382302070611273772097568),(36,279803768576604373966018437152),(37,118209714733110),(38,74051170959814380025741344),(39,1042382087327481035551121268758),(40,132506923622514),(41,1035928528602734689),(42,1121528813869736051),(43,581894384839842749094849404950),(44,124257364779122),(47,8892398096707329785910),(48,16175161551),(49,1072086299564922611997035716622),(50,16174653495),(52,129206508462095),(53,14351922699557398528015),(55,10551893424771143294983),(56,1080982120619196528),(58,1058451475145834560),(59,1117005963258945614),(60,19647110820264355939172366),(61,128655746875456),(63,15704342561),(64,129207046365298),(65,11806425149669825126432),(66,247603725516224686323537100806),(67,71032915243979706371031154),(69,581900130225930512271197724686),(70,1017931725769457778),(72,117661569327182),(73,8671010164365583343730),(74,710640149700285549333606301718),(75,16175161561),(76,1058472920454586482),(77,594245071694810069430083829791),(78,93696215596118192817561625),(79,8855365002463449587776),(80,1932110767105695776),(81,62871226962405427120275592),(82,11806461178467179749408),(83,708186330525489717430808944659),(84,118211392708743),(86,4784070647042639330752900292227786498428289034),(87,12953534579),(88,292673743794589910222100050571247921446944),(89,299615645240490310208143679520),(90,12886425631),(91,14161666199),(92,1400686012351053880),(93,136899600736370),(96,1085496717980680366),(97,819742003734659211),(98,9150449851754555007040),(100,299615645498780756036223762457),(101,1121528812796493938),(103,1121522765482541170),(104,11437373171306787553299),(105,16712016103),(108,64473683330876377718920003313610309666),(109,1823976541990764550),(110,326710122495131386256894764791920471621664),(112,614090802782898480446601158670),(113,127008090284182),(115,9150666050926625734753),(116,117659959279767),(117,31133418915283602346598425),(119,33),(120,1950094376806318128),(124,1058371753035890703),(125,581894386057327857961223323679),(127,127007485730958),(130,1445722007349682208),(134,927767363842146319),(135,2687554252392562358713838972070910630933291030),(137,53175245715855371950540951998481825806),(139,69823399115004331484774431),(145,200),(146,71946777681972486200700469567958466566),(147,3772827802529504502886054693888032),(148,1040430481513177223),(149,11142914320168420458531),(150,8671010155020405497970),(152,846823530906807067739085791287),(153,106393958556164926259077152),(154,2398328957002448101393),(155,127243907144476693860114454),(156,4594454426482128090202614164124268826668056608),(157,1572897),(158,14564319347),(159,11437526309087280939033),(160,1445708812001714193),(162,36573585103541737923993632),(163,61146942257474661218891827075759939618),(165,127247965455200005283831830),(166,1058472920454709362),(167,911196412949264027816022220857),(169,247723820377620494),(172,94018043199622),(173,559612374037299512345994805362),(174,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,1040445326933696657),(178,560805281397808215825753889614347641307168),(180,12987624822859532550176),(183,1777873),(187,1585399024256417824),(188,255045873156951779398740230154),(191,4868347812307017147724984683782176),(192,9187559539073642471538),(193,10847144912192706764806),(194,132506923163793),(195,1017931725836279922),(197,38386042735230309766337391595998986354),(200,614091105937186058526851727474),(201,1035929631336022183),(202,12986944724889504055321),(203,74962293205222907535048912),(207,20106906193156853304402915175497547814),(209,9150449851754554531870),(211,14430118038),(215,4464630033124864286745),(218,1121515068297052238),(220,119310904770702),(221,14942074387581001416719),(222,1020135434616293555064157765657),(223,10994736881380184383498),(224,69823804979453883109982376),(225,15704997916),(227,6862796847897752903769),(232,102265185525790),(233,9150449853955188408377),(234,16711885015),(235,8782530966035846037480816169443342),(238,9150666030035837517881),(239,15704997921),(240,1085496717242679497),(243,74962293205220706565341299),(244,931005871429888218022766116918),(246,14430126230),(247,1294369),(248,1121528813870252205),(249,15503999015),(250,34155991687204313848209440),(255,8782530970267713599941270992846879),(259,132506654736529),(262,560805281397808215825753889620395223695392),(263,792356587177400500631468638240),(270,15503909063),(272,465521978768795551508016021619),(278,127008157278374),(281,98968060395688),(283,14429339671),(284,1945617167941230624),(285,8671010159969348993138),(286,279794095952431733781381193750),(288,129207784562827),(291,7261870192064704909931283600498710),(292,70726624996401047004192790),(295,596758430023418982762189094944),(296,102816485367922),(297,941352388282204207),(299,279805884528870633537433624608),(300,155185875094005305429377127048888541528096),(301,102816350888050),(302,16174948559),(307,614090803521155615087491743776),(309,136351656190009),(313,29319698144463384547164185),(315,124528251809362770246688800),(316,136903694557298),(317,166029410197518),(319,129206509445262),(320,136904701567183),(325,1916979),(327,1020135437826175645975857856537),(328,26296202859673312393682958),(331,98967590625448),(343,4868288383928698420825368641749024),(345,827014072463315075702471385119),(346,1121515066552057970),(347,13577312604387119996975),(348,6490985164274471613622610211487776),(349,15705006261),(360,1121528813870317737),(366,9150625505885796638778),(370,136904365981810),(382,12987435671679008661536),(386,132506990731409),(390,569514684466311547505743290383),(394,132506923622545),(401,1585333595798167584),(402,1058460275534192779),(403,14430101703),(404,1085466478256726161),(407,127008761258150),(408,2398324453952106733582),(411,279794095989347741577211330592),(416,106394622747093496196890656),(417,1053955575052951699),(422,963872582959571002),(423,74962256289190365713063983),(425,16174948497),(426,927828391099752463),(427,114363102060679),(428,61146921975065661993044060364001869858),(433,98967926169768),(436,115462613713011),(438,86441110935733452277014553),(439,14027448465),(443,99740549559793661296336906),(446,136905372819534),(448,61056435924611024069853206),(450,1058472919313989746),(452,5030631862445306370962464950312992),(454,129206173802666),(456,1121525514999611506),(466,15772278926),(467,4362346520),(471,131955220938833),(472,124259243802738),(476,12987052816778589241376),(477,16175161520),(483,864726316518465559),(484,14430134386),(486,864791188308484119),(487,14161174642),(488,963881381267652723),(490,8855364983772758269967),(492,849263441162063704976221536281),(494,10551929453568162258958),(512,1058470171139063982),(513,1117010367815032890),(517,15772360911),(520,136353871970454),(523,134152969150578),(532,129208120270962),(533,15705358563),(534,15436898419),(537,136903627571381),(539,106391301806169801298804766),(540,6288161053426657768778425201737759),(545,136903291977842),(548,34154552733070276633559054),(551,127008090284239),(552,136903627571369),(554,115461405950066),(559,1121528809910419486),(560,289712427268365146958739079202),(561,16175161393),(564,15705006227),(565,96722957958226299228446752),(567,9150512907648506642489),(572,134155586650226),(574,16644751449),(576,1121528812326559913),(580,8855473096552094556231),(591,842271545871089778),(594,1085496717980688557),(599,1396198901371297842),(601,36574175444388092030746649),(605,1085496718316462287),(608,124808731189362),(611,71032915262005098922950770),(612,130568453148416927244681254),(613,102266796138550),(619,16712114290),(620,118211057238130),(627,1121520564580032626),(628,8560329705972183711912),(631,136904365719666),(634,74962256307208068395270259),(641,15704998003),(650,118761685311602),(657,134155586953330),(659,14315123789751604543522),(664,136905036890226),(665,124256962101362),(666,3514655),(668,1117022462577901683),(669,7084369466306188484638),(670,14508844018487257410486286),(671,3449113),(675,136904768422002),(676,3383583),(677,1121511768487010418),(681,3547423),(684,11142297321521979711530),(686,224308023345210),(687,136903694680178),(688,3186983),(689,1531950),(691,3186987),(692,19647258394225192691089440),(694,3481903),(699,132506923581595),(705,3547447),(706,117659959279639),(707,1121528814138753193),(713,3547457),(722,3383631),(723,7600923336362504347663),(724,3481935),(725,3514703),(727,968389930576674995),(728,3383639),(729,3449175),(731,3514711),(733,711649014735487006),(735,1121525515335155826),(741,1099007517198532722),(742,8486466157489234174016),(743,1080944184179867760),(745,3383655),(752,11142342363015744405542),(754,1053944573225000983),(755,14429634674),(758,24181431311148993462222862),(762,222109201236019),(766,34155991763778151293124625),(767,1042382087290659613793833115686),(771,4464630027627306311705),(774,136904768684146),(775,2398324455051618361358),(778,1058473471284396146),(786,136903560462450),(793,950359589014364275),(796,36574175471421784959868953),(810,8634044613675988369522),(818,16624574865262352122691598),(819,1121528264315601077),(825,12214255649),(828,119309226369078),(844,136905372311666),(864,596758433233301074223644999712),(866,1072087206259336866963938205728),(880,279798327561762288056119066655),(882,819754099772031030),(884,124807254859944),(889,2271889873847502041422045460684834),(901,1035945570160394329),(930,11437274089914821189654),(943,26297162157928485549760526),(945,8855301933373747224606),(946,131955757547609),(955,2398324453952576544793),(961,8855365002462174257199),(977,1058472919917772935),(987,1117019159009239136),(991,117659958239255),(993,3449209),(999,3383599),(1001,36574286124865180886564896),(1002,12986944725439260139551),(1006,8597218685024632193230),(1008,36573843430029008950460454),(1016,3023151),(1018,11806425149669892284448),(1019,14206428078128464511811598),(1020,1080969471201878075),(1023,1058472916629209118),(1025,1020099166546597742856454406176),(1027,11437526296992653131814),(1031,14508844018487257410519054),(1035,132506923630800),(1039,132506923581642),(1040,19647258394216945615552526),(1041,12952387614),(1042,3514721),(1043,2892097),(1046,3449143),(1053,3383607),(1054,1445722008624758840),(1055,11843201539279130247199),(1056,510065451217965626246817955871),(1057,2810167),(1058,195611453197918226425913270294),(1059,12618009843414642122777),(1061,106115086336030),(1062,2547999),(1065,1117010367546597430),(1067,102258943934497),(1070,136352328237113),(1074,19647258394225192422604814),(1075,118761685377159),(1081,19647110820264355939139598),(1082,14508844000472858901004302),(1089,3481969),(1093,7084382987553988771984),(1099,6862832853051513225232),(1102,19647258394225192691040270),(1105,136343804387383),(1112,13208332681418425950255),(1113,1085481323139809415),(1118,132506923581610),(1122,118211057508499),(1123,14362820694),(1130,1080969473349263407),(1131,136352327213111),(1134,8486470663288824971398),(1136,3449191),(1143,105563787100214),(1145,968372336846889098),(1151,1035858154019414040),(1155,129206576603334),(1156,1585320400987095065),(1157,136905573990569),(1159,1080982122229792827),(1161,571996609764109550677863374870),(1163,34154552728566677006180377),(1164,127007620407462),(1166,16926990841650492131688462),(1170,29319698144468883111936022),(1184,98416425255046),(1194,8523413684433464967302),(1196,1040445877024710791),(1200,1040455773166624934),(1201,111225344855148633803726895),(1203,10551929453568162258970),(1217,436892599530545169),(1219,129206710657163),(1220,129207784562858),(1221,11437373169657520209951),(1222,129206173147179),(1223,1044962122311327951),(1228,1121528814205984976),(1230,96718234826095207838384153),(1242,34155991687204313848217632),(1243,118211594018951),(1244,3579064702805016444957),(1260,34155733428278184124866585),(1261,10671095862),(1263,1035927976296177703),(1267,176478126538784),(1272,12886196257),(1273,1040450824827379878),(1277,711647911263723535),(1278,927828394320977935),(1279,12617969311018801094687),(1284,26296202859679909463449614),(1287,711622073411887134),(1292,864790096045736000),(1296,16926990787607296603275286),(1299,12987016787981637378080),(1308,132506923376816),(1312,7969961829223346978962),(1320,8855364983771751915550),(1321,1121528814205984944),(1323,711604479078096926),(1324,136905036882101),(1328,8855364996965891448886),(1329,7600878300365559554063),(1330,134156593750204),(1340,819742004003135622),(1347,136903225057464),(1350,8486430102296889712670),(1354,927840490828922958),(1355,8486430115490425069607),(1356,9150620988537844391975),(1368,12322780866295170981919),(1369,100949106358957323512569887),(1370,11437373169657520111647),(1371,129207784399021),(1372,11806425149670160719904),(1376,23878056036510077672480790),(1377,2398328957001978265617),(1382,96718529974000387191210001),(1383,1022608598670017849016742961166),(1387,114363102445583),(1389,1085497268072161425),(1391,129206576603271),(1393,1121530463808970936),(1400,1396207697464320050),(1403,108202661326189092844003375),(1405,15237406969485557424159),(1413,136905573974200),(1414,1121528812259319953),(1415,10551893420373096783894),(1425,1085496718316085393),(1426,34156139337725794375295008),(1433,86865780940830),(1434,1085494517749383337),(1435,1085481323140030609),(1439,113643491624268673533354039),(1440,1445717609303105568),(1444,105565599457344),(1446,105565598990369),(1452,136355146842232),(1453,128655343992862),(1455,128655344189494),(1462,1116994968679555130),(1463,12987624852554332774432),(1467,131957100331120),(1469,128658297012326),(1470,72543150100227308737118255),(1473,1040449725315760209),(1474,475403130819014308693727895583),(1491,8855473083357954695207),(1496,15704997912),(1501,129206509420559),(1504,1117024663345430617),(1505,136351925076083),(1508,15704997984),(1510,100949475365906288218857486),(1515,195611453197918226425913270297),(1518,1638588),(1519,1121528814205796521),(1521,1499182),(1526,1302574),(1528,4665484102188652763256395961466894),(1534,1504311682318065678),(1554,1085462078800461854),(1556,864791189852258327),(1557,131952066560054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec06e801f0d2d 0x1a2400287ff0d1e 0xbdc01240dd800a 0x1417c882301ba) (w 0x1405782f916b6 0x1417a884b006e 0x961968258800b 0xde04e845d0ca5)) (q (w 0xc1a047c1f9011d 0x7e40c940af83f2 0x3b60fc888a81bb 0x255207ec1f909d1) (w 0x7e40f3410183f2 0x4460fc84008217 0x702060c1f90181 0x7e40c5411583f2))) (q (q (w 0x47e0fc817e8233 0x22090c1f90475 0x7bc0024009830a 0x27c4191400585f2) (w 0x7459f8601104a 0x1a04344827d0102 0x744347845d000a 0x1400386970d26)) (q (w 0x2cc16f8658825f 0x1a4c097868501de 0x1a0434b86890cfe 0x742059c005000e) (w 0x1a02097c005000e 0xc8c00e41439666 0x1a24004819102ab 0x50c2358591104a)))) (q (q (q (w 0x9f4059812f00c2 0x1400386970d02 0x26002827d015e 0x24216811117d9) (w 0x4be0028b488167 0x1c5c3848b4d024d 0x1444002870d0e26 0x2fb2059cbc30166)) (q (w 0x2421680b30216 0x204022801c8167 0x42e5f68008808b 0x1c143fa85ff0b19) (w 0x1174002827d03a6 0x3bc093c17b0e36 0x2cc38987170216 0x187c1fb85fc8287))) (q (q (w 0x1404080450e42 0x1cb45f680ef08ba 0x1439487310e46 0x11600480b304fa) (w 0x1644412808102a9 0x556151827d0fea 0x442e780890749 0x240598155006a)) (q (w 0x26d2044c10b008a 0x1edc10f844900d2 0x9f4044876f13be 0x1a608580450546) (w 0x176a044c149074d 0x19a422382df01e2 0x1edc10f8111084a 0x2243b5876f13be))))) (q (q (q (q (w 0x9f4151810b00d2 0x2192034c0450286 0x112c16f832b1776 0x4442ed84250cea) (w 0x2243cc821f0d8a 0x1dcc3c7810b1532 0x9f40a1804500d2 0x1a61fb8024808b)) (q (w 0x11740bd80b10e42 0x1c8c396809f0e3e 0x1438286a50e52 0xb1c19b40b184fa) (w 0x87c0bd81270ab2 0x3c63fa858b0f9e 0x1fd42c888250266 0x44608580450166))) (q (q (w 0x1c5c48780df03d9 0x4c206fc0350b9e 0x1f843c580371086 0x71c06f801d065a) (w 0x1e2c01a82a30b9e 0xde3a8827d174e 0x13643fc81450039 0x1c5c01b810306fe)) (q (w 0xa8c00480050222 0x42c02280b30162 0x3c43b7400984fa 0x2c415180090ed6) (w 0x3bc08580450166 0x1c6c36282388013 0x1e6410f878f0eaa 0x1dcc04480050e62)))) (q (q (q (w 0x11408580090e62 0x93c1dc4009800a 0xd4c0cb403787ee 0x1762022c1910792) (w 0x11400e8af70142 0x1cc439180190e3e 0x2cc13e80050e52 0x2408580c1084a)) (q (w 0x2405980188113 0x2405980448163 0x1dac57b874681bf 0x2c406f801d006e) (w 0x162c2c885d3104a 0x128c13e846b0546 0x2408580c1084a 0x176c57b40b18112))) (q (q (w 0x114109801d0d8a 0x1e3c00c87550776 0x9f404480b10e36 0x42c06084250166) (w 0x1322004c0ef0012 0x22622e87f50b26 0x2862058c51110ad 0x1405740b388a2)) (q (w 0x37e5f6867e815f 0x40e4b380f301f5 0x37a004c01f0011 0x2428880050042) (w 0x7441380368217 0x108c5c1801c8223 0x1c2416e832306f2 0x209438d870d1682)))))) (q (q (q (q (q (w 0x74c38b87f50b22 0x24085827d0e0a 0x4bc0588511000a 0x209418a82fc8217) (w 0x2423584bb0b22 0x128c23581110e36 0x9f438d81d30e1a 0x4bc0858511000a)) (q (w 0x1405887048217 0x244a058c5110216 0x21c5b6863f07ce 0x9f40a68093017e) (w 0x10a400280210ffe 0x21e38d80090162 0x140108bed0ffd 0x582085c0b10012))) (q (q (w 0x11e44ac8325017a 0x13941d180fd0b96 0x13fc211870908b6 0x1f0c4128049167e) (w 0x16342c8801d0806 0x1c5c38687f5010e 0x843ff870503a6 0x42c060827d000a)) (q (w 0x21e00480b10852 0x2640a680930231 0x8fc57840938852 0x160c0918479065e) (w 0x289c3e985c909ca 0x1cb4090871f013e 0x1c8c1fb84290182 0x1ffc0858093003a)))) (q (q (q (w 0x2405880050042 0x9f4002885d04fa 0xb041638568817b 0x160207ec21f066e) (w 0x13423c40a18142 0x284403823f0582 0x5d407e876f1782 0x10a40608123065e)) (q (w 0x1ffc0858093003a 0x2405880050042 0x2f4151808704fa 0x1c6c0f980fc809b) (w 0x2c421480c10f32 0x14398810b0012 0x3440358202810f 0x1f3c41d817501b2))) (q (q (w 0x11bc091820d065e 0x1dcc10f80870242 0x1cc436587850f32 0x74220804d0e36) (w 0x1401087ff0126 0x2c408584290182 0x4ea004c27d0012 0x2600f8009000a)) (q (w 0x8600280b50cfd 0xd62006c00d07a1 0x87c107404d893a 0x24281406b8f22) (w 0x7c00380de810f 0x17045b74093800a 0x2fc479814b0022 0x2d6400d80870bce))))) (q (q (q (q (w 0x72058c01f0012 0x1634058814b0bca 0x49c33f87f50e26 0x9f4003871b03a6) (w 0x1c1438b80930012 0x24e043870d000a 0x2c9205ecb411571 0x2f416c8531093a)) (q (w 0x2d3400f8092817b 0x3c45f64093800a 0x2dec5ad82a300fe 0x1ec5ac8b770a26) (w 0x1c04380930012 0x17940a540c1800a 0x745f6806b0b1a 0x2d6c151807f0162))) (q (q (w 0x1ec5ac8bc90a26 0x9f400280070182 0x1ae04380930012 0x1a2434980bd0d09) (w 0x7c035407f8d02 0x14004807a80d7 0x1c0048b5a80f7 0x201a043cbed000a)) (q (w 0x2340bd801d0142 0x1ec13e842b16f6 0x8fc2818bc9010e 0x1ea046c0090036) (w 0x225c07f4093828a 0x2861c58009007e 0x7405081051599 0x14003806b005a)))) (q (q (q (w 0x6c5e4808700f6 0x9f40048503011a 0x2fc1248bb0805b 0x28600485030bce) (w 0x5a2035c20700d5 0x84c1898591104a 0x2b32035c07b00d6 0x1c24035803f0282)) (q (w 0x1ec1518087005a 0x28413e801d0386 0xb7c0048bc9011a 0x70c050801d0126) (w 0x1ec004827d1792 0x77a016c00916b2 0x32a004c02d0012 0x8b4091402d8502))) (q (q (w 0xa643068ab502ea 0xb400e84670a8e 0x7c004402d84fa 0x245f1867c8013) (w 0x7c5f68005000e 0x1ae00280b4807f 0x132a03dc00916bd 0x32431e40878012)) (q (w 0x1174043804b118e 0x19cc37f87030df6 0xfc00280090dda 0x5c33e408d802e) (w 0x5e00280070012 0x245af84cb0031 0x23600b8303011a 0x23401f80870241))))))) (q (q (q (q (q (q (w 0xc0c03d80170606 0x2bc01f4017802e 0x5e00f8016807f 0x48c13f8163011d) (w 0x23ba03dc01106f2 0xfa046c009000a 0x1444010409397c6 0x1405a86808043)) (q (w 0x11740e3803a8143 0x1a141d5869701ce 0x1fc3478693002e 0x1a4c34487ff043e) (w 0x8401f80a1016a 0x8600b80050126 0x86010806b16b5 0xc0c043403b97da))) (q (q (w 0x12a035c021007f 0x1ac01083030012 0x1ca40348730810f 0x1c14352871f013e) (w 0x95a034c017000a 0x1c6c1a6871308ba 0x95c22e86ca8127 0x961d5847d004a)) (q (w 0x164c441814f1571 0x144c2e485c30092 0x943c7834107ee 0x1a41c483ab0126) (w 0x231c00b803b00d6 0x1bc2012c01f010e 0x1a600b8009017a 0x82046c08d0041)))) (q (q (q (w 0xb0c2f040938606 0x164c30a8ab902ea 0x172422d8b5f0f9e 0x1c0c51382571006) (w 0x1bac3788a6110a6 0x9400b806b0012 0xec046821f010e 0x1ac03440178126)) (q (w 0xc0c00b803b011a 0x840048c2b0042 0x5e004802113b6 0x860e887ff16b5) (w 0xc0c00289f1002d 0x5e00480170ce6 0x1a2402981c71371 0x7445ad83bb0426))) (q (q (w 0x2433e8697002e 0x19fc340865905be 0x1c0108005000e 0x7c2003c01f000a) (w 0x119c22f860d02de 0x9601f80068043 0x2d7c1dd82131371 0x1bd400b804b10a6)) (q (w 0x14376865d05be 0xc0c01280090dd6 0xafc002c01f000e 0x261798004800f) (w 0x1200bc2510009 0x714002401f85d2 0xee0e68004804b 0x1201fc49f0009))))) (q (q (q (q (w 0x41c00240538212 0x1ae16b800480d3 0x12043c007037d 0x158c002408d85f6) (w 0x28617f80048127 0x12057c2d30009 0xb3c00240b185aa 0x30612d8004816b)) (q (w 0x1572064c2eb0009 0x139c00240d1800e 0x37e52c800481b3 0x12073c9870009) (w 0x16400240f18a96 0x3f61a1800480b3 0x1207fc6e90009 0x12940024105956e))) (q (q (w 0x42600383d8820f 0x12085c2bb0009 0x105c0024111830e 0x48623480048233) (w 0x492093c8c50009 0x1c40024125800e 0x16110800480e3 0x11ba003c0070081)) (q (w 0x160c55a812500de 0x1054172404181ae 0x4be0f486fe824b 0x1e62037c06f0109) (w 0x21637f872d014a 0xc3a052c4390de9 0x2fc48e4131907e 0x4ee1e784548267)))) (q (q (q (w 0x11f42c28381069d 0xe220a0c127003a 0x217406282af164a 0x24c09381590152) (w 0x1bb2054c03b036e 0x169c2e686810ebe 0x5041e84127803a 0x127424780ef0152)) (q (w 0x2405a80930a72 0x1dbc0d786528153 0x2a434986ff0f32 0x14e40f584f48153) (w 0x32054c0a9016a 0xe9409e808f10ce 0x27f4045400d8126 0x14e4247800d075e))) (q (q (w 0x24c05488d5085a 0x3600480b50076 0x18b439681dd0269 0x24c0068693174e) (w 0x3600980a90012 0x178410085590619 0xf1c3fb408b843e 0x1bb42d3817b011f)) (q (w 0x2a604986810e52 0x1ac039863301c1 0x1fd416c846f0546 0x22c3e7858b1572) (w 0x51a070c42d1312 0x7fc370889d0be2 0x1bec38186f114c6 0x11fc070869d0dee)))))) (q (q (q (q (q (w 0x38610f842d1312 0x1a5c29d817b033d 0x87c070868f0cfa 0x24c00489890152) (w 0x212054c42d001a 0x143e782d90b16 0x2e9c01a83d5040a 0x24c00489890152)) (q (w 0x1902002c42d001a 0x24c376817b17ae 0x1ca438f885d010b 0x3400489890d02) (w 0x23fc22440a9885a 0x24c10f83310546 0x1ac31981ec81c3 0x2fc06b82d9003a))) (q (q (w 0x1d54560813590ca 0x10b44c480e11532 0x210209ec093043e 0x262409e81fd00e6) (w 0x2a4002842d001a 0x298437a413d8126 0x11742f881418972 0x1bec3818a6303ae)) (q (w 0x344c4813d0dee 0x87c0028151085a 0x222002c0930152 0x19f434b853b02f6) (w 0x2405480050d1e 0x26c3a840058126 0x1bfc5d3872d0113 0x10b44c480050d26)))) (q (q (q (w 0x4c00680090126 0x23a002c00913e2 0x4c04983a500ba 0x342d3808e801b) (w 0x1ca40bd8681036e 0x3604980090dda 0x1ac09380c90165 0x20b4144823f09a6)) (q (w 0x2c3c422854d0532 0x344c4871f079a 0x1a0439486ed02f6 0x14004842d0126) (w 0x3e41ee400d8026 0x1fd414c8451003a 0x15bc3e785350b16 0x87c0bd8559122e))) (q (q (w 0xcc4327408f8126 0x4c1d2805d0153 0x3d407b806e8167 0x2274407829b05c6) (w 0x1cc370866d0a6a 0x2cc045874d0ade 0x66404786bb0eea 0x140db8025052e)) (q (w 0x24c006821f0026 0x24c09a887480df 0x24c10f8917021a 0x5ec03980a8811f) (w 0x1bc4c4808f152e 0x3410f8013085a 0x145c485406f8126 0x23e00983790926))))) (q (q (q (q (w 0x57c00e80d501b5 0x3dc05582e308a2 0x14f432e829904d2 0x298c370889d101e) (w 0x1b940cc808f0de2 0x1421681b7004a 0x24c006821f0026 0x1bc33c86f70d3a)) (q (w 0x23e08286e4804b 0xa64091850b08ee 0x262437880930dc2 0xe4c1bb8ab08167) (w 0x8c1f785a10656 0x1e42c580bf008e 0xa6410f87f510e6 0x1a74049801d08a2))) (q (q (w 0x11c5e686f4808f 0x7fc2d680b3011e 0x944c486f114c6 0x1a7437b86fb0cf2) (w 0x143c002842d00de 0x24c006821f0026 0x964ce8634800b 0x6dc2ac87cf0b16)) (q (w 0x19f4347800d043e 0x1122037c093000a 0x19f4049808f94ae 0x13442e988b08167) (w 0x5ec3fa83370b16 0x745468a5701ab 0x262405980db8052 0x1a3c33e817b00de)))) (q (q (q (w 0x10b4009800d000a 0x69c1e840058126 0xda41bc8adf016e 0x1a4c01d81590112) (w 0x243968ba70dfe 0x360028093006a 0x10b400689890111 0x24c5d386ff0d26)) (q (w 0x4c00480050e5a 0x90c14d8282800b 0x244f88004801b 0x128c05a8538800b) (w 0x2ce216806f917a 0x4a05ac0090dd9 0x84c2f640b38166 0x2f7c1b88a390746))) (q (q (w 0x207c09181b7052e 0x24c45e84a306fa 0xdf205bc013020e 0x24c05980b700e6) (w 0x1ba059c42d0026 0x4c08380b308be 0x12d2002c42d000a 0x13cc24e850d08b6)) (q (w 0x1a740a3870301be 0xc2037c2990dee 0x243944031819a 0x2405487288167) (w 0x1cc1d2874c8153 0x1a3c054809300ba 0x1e2c10f80b28153 0x24c05482130776)))))))) (q (q (q (q (q (q (q (w 0xae4559801c8153 0x1f3c2d5858b03c2 0x104c2ac80090ade 0x6dc06f812306e2) (w 0x22f4251881f00c2 0x1a02059c0130126 0x156400487cf04ee 0x2cc61288bd036e)) (q (w 0x2ce009816d0126 0xa6415184330cad 0x162c00e86410626 0x243e780c701ae) (w 0x24c0bd820310ea 0x1d44420871e816f 0x17403983a50012 0x24c0bd8013016e))) (q (q (w 0x240128680816f 0x5ec10187cf0b16 0x1a22066c6930126 0x68c06f849d164a) (w 0x1a14546868101aa 0xa41d2801d0012 0x2dc34980cd00ba 0x4c05480930166)) (q (w 0x4a059c42d000a 0xc9c00e40b78776 0x33607d836f120e 0x1c8c0668b850e3d) (w 0x235c04240d58126 0x235406a872c810b 0x22206ac0930012 0x24c0bd876f019a)))) (q (q (q (w 0x235405480d5043e 0x4c05b80930012 0x1d8a044c0b30426 0x84c04480090776) (w 0x22600980930166 0x1f743e1885309f5 0x1c0c40b856b08b6 0x94c2098a630402)) (q (w 0x6dc06f821309ca 0xeec532881f00c2 0x7c04988bd0946 0x3dc171817880c3) (w 0x227429e865d0156 0x1bdc4c481b7101e 0x12744b186f48153 0x11740a040ab81be))) (q (q (w 0x1bfc37880ab0e06 0x219403784488157 0x18c2f880ab0152 0x18e37f86f704c2) (w 0x1be02e83a514c5 0x18c37640a98126 0x143c00980930012 0x87c05a40ab8cf2)) (q (w 0x18437f80a90156 0x22437d867d0cf2 0x24c002842d0026 0x91c1f2400581de) (w 0x226216857680c3 0x2a621680b11311 0xa6c171804d0929 0x2ae410f81b701c2))))) (q (q (q (q (w 0x1ca4336808b0fea 0x15b444180930f16 0x1362a4858b0a9e 0x49c1f2821f0911) (w 0x5ec332820309a6 0x2a40498153009a 0x35c21685770012 0x153c2b6854d0b66)) (q (w 0x14079801d12ce 0x3401880428117 0x1ab455c821f0106 0xf542d38a970e92) (w 0x162c045807300da 0x153c2a4882d0ada 0x24c00e89670a9a 0x15dc00480a901e6))) (q (q (w 0x2ac2006c42d000a 0x7540da83e90656 0x26c39640318126 0x87c04240438126) (w 0x106401887830086 0x8140db849b06e2 0x9ec026817b0406 0x46c2a7856d0b52)) (q (w 0x3cc049800d0052 0x142bb80090152 0x1fc425b400d885a 0x6dc1d1849d0ab2) (w 0xde44c48adf0926 0x1a040bd808e8063 0x87c01880db0126 0x14c2bb85bb0d26)))) (q (q (q (w 0x1a3c004868100d2 0x142168093001a 0xdc45598046801b 0x41424d87030dca) (w 0x262455c86f1028e 0x16b42f881b70b16 0x203c03180790a92 0x11fc216811b03ae)) (q (w 0x1bec33c86f70d3a 0x1bc04986ff043e 0x19f404480090dda 0x140798093001a) (w 0x54409586a4800b 0x160028012801b 0xc606380090c81 0x205c22b83a317f9))) (q (q (w 0x4dc143845b02ea 0x1a22021c0e3017e 0x10c01bc687006e 0x16342518685012e) (w 0x20942c585a51076 0x194612846b0b22 0xda021c0090d02 0x128c00486810976)) (q (w 0x10c18289fa806f 0x164441280370d0a 0x117c61281a308d6 0x1a0404980650946) (w 0xde00280130012 0x115a021c3f3086d 0x11e09b845b043a 0x7d42c5845b159d)))))) (q (q (q (q (q (w 0x295c026c21f0fea 0x1a4c342868914a2 0x140048681006e 0x263415b40638126) (w 0x163c3e788830402 0xe8c012821f0b16 0x18c1bc807b15be 0x4c00486810126)) (q (w 0x9601b8693000a 0x243408a0f0091 0xa4343835514ae 0x1a4c00486810d0a) (w 0xde0128093006e 0xdc031c7a300f5 0x4c049802500ba 0x25c0714025800a))) (q (q (w 0x15b42c58112806f 0x474034c54f0a92 0x128c0498037017e 0x1be231887280db) (w 0x1b400e806907b9 0x312034c4a30126 0x9400280690012 0x2c8c54a40698026)) (q (w 0x27f456d8bdd003e 0x14049806900e6 0x4c2518065004a 0x3b4543812280d3) (w 0x1a4529899900aa 0x2404980650946 0x1922034c0050026 0x31c329804d0756)))) (q (q (q (w 0xd6c379404d8126 0x90c3e1813709fe 0x24742a6821f099a 0x13408e815310e6) (w 0x195a026c0930882 0x1343cc821f0662 0x1912026c8a30126 0x24c02687830662)) (q (w 0x1401280690012 0x116c25882b2809b 0x235c422813702ea 0x24398872d0126) (w 0x4742a785a90a9a 0x474023854c80db 0x94049887502ea 0xc403688d7000a))) (q (q (w 0x1cc4034871f004a 0xc60028009009a 0x235c50486070c81 0x1343988031003a) (w 0x13a018c0250012 0x742c680d700ee 0x1d5423780290626 0xc403985a70f06)) (q (w 0x24c03480250012 0xcc06984568063 0x38c01a80e50696 0x594324403383aa) (w 0x2ae44ce853d03b6 0x15242c58033043e 0x38c05f811d02a6 0x2422081d5036a))))) (q (q (q (q (w 0x13dc0498069004a 0x27fa019c031000a 0x194c30784d30eca 0xd600e8093043e) (w 0x191432981390c91 0xcc4188853d03b6 0x16cc441858b006a 0x54c2a6854f0a92)) (q (w 0xcc00e80d707ba 0x24c03480250882 0xce002803109ee 0x19044ec80090e45) (w 0x1c7c39680090126 0x1a401280090066 0x162c2698afa8067 0x35c322899d047a))) (q (q (w 0xa40da801d07e6 0xcc03985a707aa 0x2404980690062 0x24640914025804a) (w 0x1ec0318adf005e 0x1400980298126 0x34c2854025804a 0x2fc017c8730532)) (q (w 0x1bb410f867901c6 0xba018c0930012 0x19e410f80310f7e 0xbe04980090dda) (w 0x1bd424b83711305 0x161c06f83630c36 0x1bfc2518a5300aa 0x24c3788a63005e)))) (q (q (q (w 0x9433e86790026 0x140098029000a 0x2fc13588728053 0xbe049821f01c6) (w 0x159c0c18001010d 0xaa40ed85270ac2 0x21cc410853d033a 0xbc3df80019582)) (q (w 0x11fc22086ff043e 0x1bb437b869d0cf2 0x24c37887030012 0x24c2318000805f) (w 0x2fc01b400188fe 0x2018c4410002 0xbc01887bf0882 0x19f404986f114c6))) (q (q (w 0x2437686f70d3a 0xa438180050026 0x94c56f4001804a 0x4009809300f6) (w 0x2e2000c025000a 0x1609f83fd054e 0x25844c781ab0229 0x604680008027)) (q (w 0xc4a012c01f0ccd 0x27c40004029907a 0x124403540018012 0x27c1fc8924805f) (w 0x1c8c2e686411852 0x284000403187b6 0x2a5c3a286448003 0xd619680608067))))))) (q (q (q (q (q (q (w 0xdfc260838d00d5 0x4640ae803b01ce 0xde00084d70722 0x235443982991615) (w 0x27c403f84d713fa 0x57201dc0010126 0xe4401b80bb00a6 0x130403540378002)) (q (w 0x147c245848d0836 0xd94051404789ae 0x3fc15a805b0302 0xf4023801f0192) (w 0x2e00580010246 0x2fc437a80eb0c79 0x2df4039801f923a 0xa6415e827907e6))) (q (q (w 0x24c03f84d71616 0x3c44f8801d0b0a 0x33c0008443047e 0x2a01ec0010b7e) (w 0xec01b803d082a 0x33c00e85850062 0x44f885bf0722 0x123420a806a8017)) (q (w 0xaf428f801701e2 0x135c2af827901fe 0x25c00540178722 0x2e000808d002e) (w 0x2504088813b005d 0x13642f380e701ca 0x392017c0010792 0xc6214814d0222)))) (q (q (q (w 0x2fc01980230085 0x179c025851501a2 0x20ec049821f0002 0x16443e78825001a) (w 0x26413387f50b16 0x11fc049802f0047 0x1c44f8800b10ba 0xf2446e402f8002)) (q (w 0xbc000803114f2 0x11fc00080710046 0x24c4f8800b10ba 0x104531811c8047) (w 0xcac1f185b90aa6 0x1ffc263810102ea 0x7400080930852 0x1bfc5d38290805f))) (q (q (w 0xe24024869307aa 0x27c442e8267069e 0x2c3c2808754806f 0x16e42d885530bf6) (w 0xe1422d832b07c6 0x41400781890c2a 0x10a43ff802f00b2 0x742c2847d006e)) (q (w 0x217400080930046 0x112007c9f10016 0x26401840238002 0x1ca2011c0010046) (w 0x1c8c38f864101d6 0x1cc037402f8d02 0xde00080508063 0x2a3434b8109108d))))) (q (q (q (q (w 0xee31a86890cfa 0x188c3aa83530d81 0xbc01d8ac30062 0x742c2847d006e) (w 0x27c400784a30046 0x2c42e80010126 0xa84378400b811a 0x52c37f400f8c8a)) (q (w 0x21cc2a6821f0f32 0x40498073161e 0xa8401a864e8047 0x23842d9882d0126) (w 0x18f407586fa805f 0x2c3c2a6802f0dea 0x75442e402f8126 0x8fc2d782851482))) (q (q (w 0xc600d810b0242 0x153441680c70016 0x1c7c376868106da 0x7201ac0930c82) (w 0x16f439180351212 0x1bb4340836d0a92 0x27c404986410e3e 0x192419886f4806b)) (q (w 0x32c038821f017a 0xde04980730002 0x179c11f81330095 0x1cc01b885d0036) (w 0x8f201dc0010126 0x9243aa403d8516 0x31c01e87510196 0xec3a386450de2)))) (q (q (q (w 0x1bfa01dc0930002 0x2cd2020c98b0fea 0x10416881ad02de 0x24c3128299057a) (w 0x1c0a020c01d0002 0x262c3ea863d037a 0x217423e80a50046 0x20b42c585bd0082)) (q (w 0x42c2a68549047e 0x740498b0f0006 0x1d4419482068047 0xf4001810b0c46) (w 0x1914378800f1586 0xec00e85850046 0xd44f880930016 0x195407e80c28047))) (q (q (w 0x2134018403b8bce 0x1042018c093161e 0x2c01880bf0792 0x27c401a80370002) (w 0xea018c0010096 0x3c0638a2101e6 0xc432286f1152e 0x27c4049800b0002)) (q (w 0x7a018c023006a 0x1cc0178003047e 0x7e2c2801d0126 0x160441d80670159) (w 0x3c04880330522 0x1ab432286f1152e 0x742c2801f0e92 0x2c04980230062)))))) (q (q (q (q (q (w 0xea007c03513e2 0x2c000801b015e 0x1941248c24803f 0x7c2c2803d0d26) (w 0x3c31a86890cfa 0x24c00589f1006a 0x1892005c0a1011a 0x160c11f82850532)) (q (w 0x1c8c0ca85c90006 0x8dc01e400f8c82 0x3bc00086490dea 0x4040401f8126) (w 0x3940b783568047 0x23426084111482 0x2a017c0010182 0x25408140238046))) (q (q (w 0x1bb439183f900ea 0x161400e86810c82 0xc6000800b011a 0x4046840b002d) (w 0x4a408040178016 0x414091833b065e 0x23404984290a66 0x15c3cc40338002)) (q (w 0xd3c4f387f50d26 0xd623e8585003a 0xfc11983490259 0xcc02c8241020a) (w 0xd2019c0010852 0x24c018801710ba 0x8c0058033011a 0x1ca431c8730802f)))) (q (q (q (w 0x8e32086ed0e5a 0x21cc05381bb0be9 0x1a3c32783e107a6 0x2a640bd870b0052) (w 0x340978285050e 0x20ec2d887c30a7e 0x162c2c685490f9e 0x8c2c2821f0fea)) (q (w 0x5a006c01d10ba 0x400580330032 0x1a0408b8722802f 0x1fd44f3801e8033) (w 0xfcc04980710032 0x2c046885d089e 0x5c00582810002 0x10ac26b85228033))) (q (q (w 0x7e00080170032 0x117420486030a01 0x1ca439880c7000e 0x1a0432086ed0e46) (w 0x4046885d0126 0x20ec2578410800f 0x162c11f804b0792 0x24c00387f50036)) (q (w 0x7c000808d10ba 0x400b80710032 0x4c017801a800f 0x5c04682810126) (w 0x26dc01f40138016 0x441e483b102b6 0x4c215811104ba 0x5c0058001000e))))) (q (q (q (q (w 0x9e44f9840c800f 0x23431282bd0352 0x1c00080250016 0x9243984013802e) (w 0x23432086ed0e46 0xe7c3fa81768033 0x20ec02e88250b16 0xa1448e83490b02)) (q (w 0x4001823f007e 0x1c0a00dc0110126 0x18f437f86f50966 0xf4349401f8126) (w 0x6400f801b0c6a 0x5c0498585003a 0x234003801310ba 0xe0408f40138016))) (q (q (w 0x9e401c83f300fa 0x104c06e82bd0366 0xfc091833d0c4a 0x13bc1728011024a) (w 0x161400e8093004a 0x4c00b842b01d2 0x1c000800b011a 0xf4c13884608033)) (q (w 0x1410a821913fe 0x1ddc09883fd0212 0x1df43618799174e 0x3434986ff0ca6) (w 0x4c00c885d0046 0x234003801d0126 0xe8c24040058002 0x110c078800f0466)))) (q (q (q (w 0x23400e86ed021e 0x2c34c84d715c6 0xcac0dc400d8002 0x16dc08e83e300ba) (w 0x3e1f985810a6a 0x186c586810b0579 0x2b8c046800f005a 0x740068ac309ae)) (q (w 0xfcc005808d0126 0x426b8ae30532 0x161400b80150042 0x14000808d000e) (w 0xac091400d8016 0x1c0068005081e 0x1202006c00b011a 0x36431282bd04ba))) (q (q (w 0x1c000800b011a 0x5c006842b000a 0xcac56b8290801f 0x1c8c394827302f6) (w 0x217434086410dda 0x11d401388b28027 0xc0858233007e 0x17a000c00100ca)) (q (w 0x186c3608b370216 0x24c56180010e06 0x272000c011011a 0x1a3c34b828f1076) (w 0x4c00086350cfa 0x161400e825d0246 0x3400b8093000a 0x11f4005808d10ba))))))))) (q (w 0x27c40078007081e 0x90142 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h76 h95 h97 h109 h110 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1153 u31 31) u55 55),Z2236,Z3863⟩,⟨Z335,Z1349,(R u61 Z2705 61),Z3966⟩,⟨(R u109 Z657 109),(R u127 (R u95 Z1597 95) 127),(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨Z940,(R (R Z1901 u97 97) u102 102),Z3578,Z4147⟩⟩,⟨⟨(R u1 Z101 1),Z1192,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3904⟩,⟨Z404,Z1400,(R Z2778 u62 62),Z3985⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1669 1) 34),Z3317,Z4068⟩,⟨(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),Z3670,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1236,Z2594,(R Z3925 u76 76)⟩,⟨Z513,(R u61 Z1454 61),(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨Z792,Z1781,Z3437,Z4097⟩,⟨Z1053,Z2064,Z3760,Z1053⟩⟩,⟨⟨Z308,Z1288,Z2665,(R Z3946 u78 78)⟩,⟨Z557,Z1512,(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3498,Z4120⟩,⟨(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),Z3801,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1160 95),Z2242,Z3868⟩,⟨Z344,(R (R Z1367 u31 31) u59 59),(R Z2723 u55 55),(R Z3972 u112 112)⟩,⟨(R u109 Z664 109),Z1606,(R (R Z3120 u123 123) u128 128),Z4053⟩,⟨Z953,(R Z1929 u46 46),Z3613,Z4153⟩⟩,⟨⟨(R u65 Z116 65),Z1200,Z2525,Z3912⟩,⟨(R u1 Z414 1),Z1407,(R u126 Z2794 126),Z3989⟩,⟨Z778,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3324,Z4073⟩,⟨(R u82 Z998 82),Z2016,Z3684,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1251,(R (R Z2619 u55 55) u59 59),(R (R Z3931 u76 76) u112 112)⟩,⟨Z519,(R u61 Z1466 61),(R u61 Z2917 61),Z4012⟩,⟨Z796,Z1791,Z3460,Z4106⟩,⟨Z1064,(R u109 Z2102 109),Z3764,Z1064⟩⟩,⟨⟨Z315,(R u18 Z1299 18),Z2679,(R (R Z3952 u78 78) u112 112)⟩,⟨(R Z561 u76 76),(R u126 Z1533 126),Z2969,Z4032⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z3536,(R Z4134 u112 112)⟩,⟨(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3826,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),(R (R (R Z2275 u76 76) u106 106) u112 112),Z3881⟩,⟨Z349,(R u95 Z1379 95),Z2745,Z3976⟩,⟨(R Z694 u46 46),(R (R Z1630 u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),Z4058⟩,⟨Z964,(R (R Z1982 u47 47) u55 55),Z3618,Z4158⟩⟩,⟨⟨(R u65 Z127 65),Z1223,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u1 Z426 1),Z1418,Z2878,Z3995⟩,⟨Z783,Z1765,Z3333,Z4077⟩,⟨(R u82 Z1009 82),Z2025,Z3716,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1268,(R (R Z2641 u119 119) u123 123),(R Z3935 u76 76)⟩,⟨Z528,(R u95 Z1484 95),(R u61 Z2930 61),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1796 u97 97),Z3465,Z4110⟩,⟨Z1071,(R (R Z2114 u97 97) u106 106),Z3774,Z1071⟩⟩,⟨⟨Z319,(R u18 Z1306 18),Z2690,(R Z3957 u78 78)⟩,⟨Z590,(R Z1547 u78 78),(R u126 Z2998 126),Z4038⟩,⟨(R u82 Z914 82),Z1852,Z3543,(R Z4138 u112 112)⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3832,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1187,(R u109 Z2320 109),Z3900⟩,⟨Z400,Z1394,(R Z2751 u125 125),Z3981⟩,⟨(R (R Z747 u31 31) u47 47),Z1643,(R u126 Z3221 126),Z4062⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3639,Z4163⟩⟩,⟨⟨Z139,Z1228,(R u98 (R u82 Z2577 82) 98),(R Z3921 u76 76)⟩,⟨(R u65 Z449 65),Z1433,(R (R Z2884 u55 55) u64 64),Z4004⟩,⟨Z787,Z1777,Z3359,Z4087⟩,⟨Z1025,Z2047,Z3724,Z1025⟩⟩,⟨⟨Z256,Z1277,(R (R Z2646 u119 119) u123 123),(R Z3940 u78 78)⟩,⟨Z534,Z1500,Z2947,Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z3491,Z4116⟩,⟨(R u18 Z1077 18),(R u34 Z2137 34),Z3791,(R u18 Z1077 18)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),Z2696,Z3962⟩,⟨Z621,(R u127 (R u95 Z1589 95) 127),Z3091,Z4043⟩,⟨Z924,(R u109 Z1892 109),Z3561,Z4143⟩,⟨Z1129,Z2230,Z3854,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1154 u31 31) u55 55),Z2239,Z3864⟩,⟨Z336,(R (R Z1363 u31 31) u59 59),(R u61 Z2708 61),Z3967⟩,⟨(R u109 Z659 109),(R u127 (R u95 Z1598 95) 127),Z3112,Z4048⟩,⟨Z941,(R u34 Z1911 34),Z3579,Z4148⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R (R Z2460 u47 47) u64 64),Z3906⟩,⟨Z405,Z1401,(R u126 Z2781 126),Z3986⟩,⟨(R u95 Z767 95),(R u34 Z1723 34),Z3318,(R Z4070 u112 112)⟩,⟨(R u18 Z983 18),Z2011,Z3672,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1239,Z2604,(R Z3926 u76 76)⟩,⟨Z516,(R u61 Z1456 61),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨Z793,Z1782,Z3439,Z4099⟩,⟨Z1057,Z2068,Z3761,Z1057⟩⟩,⟨⟨Z309,(R u18 Z1290 18),Z2670,(R Z3947 u78 78)⟩,⟨Z558,Z1514,(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z3500,Z4121⟩,⟨(R u18 Z1094 18),(R (R Z2195 u47 47) u59 59),Z3813,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u95 Z1166 95),Z2257,Z3869⟩,⟨Z345,(R u95 Z1368 95),Z2732,Z3973⟩,⟨(R Z665 u78 78),Z1617,(R (R Z3122 u123 123) u128 128),Z4054⟩,⟨Z961,Z1958,Z3614,Z4154⟩⟩,⟨⟨(R u65 Z117 65),Z1202,(R Z2537 u97 97),Z3913⟩,⟨(R u1 Z417 1),Z1412,(R Z2802 u102 102),Z3991⟩,⟨Z779,Z1746,Z3325,Z4074⟩,⟨(R u82 Z1000 82),Z2019,Z3686,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1260,(R (R Z2620 u55 55) u59 59),(R Z3932 u76 76)⟩,⟨Z522,(R u61 Z1467 61),(R u61 Z2918 61),Z4013⟩,⟨Z797,Z1792,Z3462,Z4107⟩,⟨Z1065,(R u109 Z2103 109),Z3765,Z1065⟩⟩,⟨⟨Z316,(R u18 Z1302 18),Z2680,(R Z3954 u78 78)⟩,⟨(R Z562 u76 76),(R u126 Z1535 126),(R Z2990 u62 62),Z4034⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),Z3539,(R Z4135 u112 112)⟩,⟨(R u82 Z1109 82),(R Z2218 u111 111),Z3829,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R u110 (R u109 Z2307 109) 110),(R Z3895 u76 76)⟩,⟨Z352,Z1381,(R (R Z2747 u119 119) u125 125),Z3977⟩,⟨(R Z695 u46 46),(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),Z4059⟩,⟨Z965,(R (R Z1983 u47 47) u55 55),Z3619,Z4159⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R u34 (R u18 Z2557 18) 34),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u65 Z443 65),Z1424,(R (R Z2880 u55 55) u64 64),Z3996⟩,⟨Z784,Z1766,Z3335,Z4079⟩,⟨(R u82 Z1010 82),Z2031,Z3719,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1271,(R (R Z2642 u119 119) u123 123),(R Z3936 u76 76)⟩,⟨Z529,(R u95 Z1485 95),(R u61 Z2931 61),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z3467,Z4111⟩,⟨Z1072,(R u34 Z2125 34),Z3784,Z1072⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2691,(R Z3958 u78 78)⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),(R u126 Z3004 126),Z4039⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,Z3553,(R Z4139 u112 112)⟩,⟨(R u82 Z1119 82),Z2223,Z3847,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1189,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3901⟩,⟨Z401,Z1395,(R (R Z2752 u119 119) u125 125),Z3982⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u126 (R u110 Z3222 110) 126),Z4063⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3641,Z4165⟩⟩,⟨⟨(R Z165 u2 2),Z1229,(R u98 (R u82 Z2583 82) 98),(R Z3922 u76 76)⟩,⟨(R u65 Z450 65),Z1438,Z2897,Z4005⟩,⟨Z789,Z1778,Z3399,Z4091⟩,⟨Z1037,Z2056,Z3756,Z1037⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1280,Z2647,(R Z3943 u78 78)⟩,⟨Z551,Z1501,Z2958,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z3493,Z4117⟩,⟨(R u18 Z1081 18),Z2170,Z3792,(R u18 Z1081 18)⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2697,Z3963⟩,⟨Z630,(R u127 (R u95 Z1592 95) 127),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨Z935,(R u109 Z1893 109),Z3572,Z4144⟩,⟨Z1135,Z2231,Z3858,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1155 u31 31) u55 55),Z2240,Z3865⟩,⟨Z341,(R (R Z1364 u31 31) u59 59),(R u61 Z2709 61),Z3969⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1599 95) 127),(R (R Z3118 u123 123) u128 128),Z4050⟩,⟨Z950,(R u34 Z1917 34),Z3582,Z4149⟩⟩,⟨⟨(R u1 Z103 1),Z1197,Z2488,Z3907⟩,⟨Z406,Z1403,Z2783,Z3987⟩,⟨(R Z772 u111 111),(R u34 (R Z1729 u2 2) 34),Z3321,Z4071⟩,⟨(R u18 Z985 18),Z2013,Z3680,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R (R Z2615 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨Z517,(R u61 Z1457 61),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨Z794,Z1789,Z3445,Z4103⟩,⟨Z1058,Z2080,Z3762,Z1058⟩⟩,⟨⟨Z310,(R u18 Z1293 18),Z2671,(R Z3949 u78 78)⟩,⟨(R Z559 u76 76),(R Z1525 u62 62),Z2965,Z4030⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z3505,Z4122⟩,⟨(R u82 Z1103 82),(R (R Z2196 u47 47) u59 59),Z3817,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1167,(R (R (R Z2271 u76 76) u106 106) u112 112),Z3872⟩,⟨Z346,Z1370,Z2733,Z3974⟩,⟨Z677,(R (R Z1628 u31 31) u64 64),(R Z3123 u128 128),(R Z4056 u112 112)⟩,⟨Z962,Z1965,Z3616,Z4155⟩⟩,⟨⟨(R u65 Z125 65),Z1212,(R Z2538 u97 97),Z3914⟩,⟨(R u1 Z421 1),Z1413,Z2859,Z3993⟩,⟨Z780,Z1763,Z3327,Z4075⟩,⟨(R u82 Z1007 82),Z2020,Z3688,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1265,Z2623,(R Z3933 u76 76)⟩,⟨Z524,(R u95 Z1474 95),(R u61 Z2919 61),Z4014⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z1794 u97 97),Z3463,Z4108⟩,⟨Z1069,Z2106,Z3769,Z1069⟩⟩,⟨⟨Z317,(R u18 Z1303 18),Z2681,(R Z3955 u78 78)⟩,⟨(R Z563 u76 76),(R u126 Z1539 126),(R u126 Z2992 126),Z4035⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z3540,(R Z4136 u112 112)⟩,⟨(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3830,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R u110 (R u109 Z2309 109) 110),(R Z3896 u78 78)⟩,⟨Z377,(R u95 Z1384 95),(R (R Z2748 u119 119) u125 125),Z3978⟩,⟨Z724,(R u95 Z1634 95),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4060⟩,⟨Z966,(R (R Z1984 u47 47) u55 55),Z3620,Z4160⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R u34 (R u18 Z2560 18) 34),(R Z3919 u76 76)⟩,⟨(R u65 Z446 65),Z1427,(R (R Z2881 u55 55) u64 64),(R Z3999 u112 112)⟩,⟨Z785,Z1769,Z3337,Z4081⟩,⟨(R u82 Z1011 82),Z2043,Z3721,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R Z2644 u123 123),(R Z3937 u76 76)⟩,⟨Z530,(R u95 Z1487 95),Z2932,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z3488,Z4112⟩,⟨Z1074,(R u34 Z2131 34),Z3787,Z1074⟩⟩,⟨⟨Z328,(R u82 Z1319 82),Z2692,(R Z3959 u78 78)⟩,⟨Z619,(R u127 (R u95 Z1586 95) 127),(R Z3015 u106 106),(R Z4041 u112 112)⟩,⟨Z917,Z1856,Z3559,Z4141⟩,⟨(R u82 Z1120 82),Z2224,Z3848,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3902⟩,⟨Z402,Z1398,Z2753,Z3983⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u126 (R u110 Z3223 110) 126),Z4065⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3649,(R u18 Z972 18)⟩⟩,⟨⟨Z174,Z1230,(R u98 (R u82 Z2586 82) 98),(R Z3923 u76 76)⟩,⟨(R u65 Z452 65),(R Z1441 u76 76),Z2898,Z4006⟩,⟨Z790,Z1779,Z3422,Z4093⟩,⟨Z1038,(R (R Z2058 u102 102) u112 112),Z3758,Z1038⟩⟩,⟨⟨Z300,Z1282,Z2652,(R Z3944 u78 78)⟩,⟨Z554,Z1502,(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z3495,Z4118⟩,⟨(R u18 Z1087 18),Z2185,Z3794,(R u18 Z1087 18)⟩⟩,⟨⟨Z333,Z1341,Z2699,Z3964⟩,⟨Z632,(R u127 (R u95 Z1594 95) 127),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨Z936,Z1894,Z3575,Z4145⟩,⟨Z1141,Z2233,Z3860,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u95 Z1157 95),Z2241,Z3866⟩,⟨Z342,(R (R Z1366 u31 31) u59 59),(R u61 Z2720 61),Z3970⟩,⟨(R u109 Z663 109),(R u95 Z1600 95),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨Z952,(R u34 Z1918 34),Z3602,Z4150⟩⟩,⟨⟨(R u65 Z115 65),Z1199,Z2513,(R Z3909 u112 112)⟩,⟨(R u1 Z411 1),Z1404,(R u126 Z2788 126),Z3988⟩,⟨Z777,(R u98 Z1737 98),Z3323,Z4072⟩,⟨(R u82 Z997 82),Z2014,Z3683,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R (R Z2616 u55 55) u59 59),(R Z3929 u76 76)⟩,⟨Z518,(R u61 Z1465 61),Z2912,Z4011⟩,⟨Z795,Z1790,Z3452,(R Z4105 u112 112)⟩,⟨Z1059,(R Z2089 u45 45),Z3763,Z1059⟩⟩,⟨⟨Z314,(R u18 Z1297 18),Z2678,(R Z3950 u78 78)⟩,⟨(R Z560 u76 76),(R u126 Z1530 126),Z2968,Z4031⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z3517,(R Z4133 u112 112)⟩,⟨(R u82 Z1107 82),Z2211,Z3823,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 Z1169 95),(R (R (R Z2272 u76 76) u106 106) u112 112),Z3875⟩,⟨Z347,(R u95 Z1372 95),Z2736,Z3975⟩,⟨Z679,(R (R Z1629 u31 31) u64 64),(R u63 (R u61 Z3135 61) 63),Z4057⟩,⟨Z963,(R (R Z1979 u47 47) u55 55),Z3617,Z4156⟩⟩,⟨⟨(R u65 Z126 65),Z1218,(R Z2539 u97 97),Z3915⟩,⟨(R u1 Z423 1),Z1415,Z2872,Z3994⟩,⟨Z781,Z1764,Z3328,Z4076⟩,⟨(R u82 Z1008 82),Z2021,Z3706,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1267,Z2630,(R Z3934 u76 76)⟩,⟨Z525,(R u95 Z1475 95),Z2922,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),Z3464,Z4109⟩,⟨Z1070,(R u109 Z2109 109),Z3771,Z1070⟩⟩,⟨⟨Z318,(R u18 Z1305 18),Z2682,(R Z3956 u78 78)⟩,⟨Z588,(R u126 Z1541 126),Z2995,Z4036⟩,⟨(R u82 Z912 82),Z1850,Z3542,(R Z4137 u112 112)⟩,⟨(R u82 Z1114 82),(R (R Z2221 u111 111) u123 123),Z3831,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1186,(R u110 (R u109 Z2311 109) 110),Z3897⟩,⟨Z378,(R Z1391 u123 123),(R (R Z2750 u119 119) u125 125),Z3979⟩,⟨Z735,(R u95 Z1637 95),(R u126 (R u110 Z3220 110) 126),Z4061⟩,⟨Z967,Z1997,Z3632,Z4162⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R u34 (R u18 Z2561 18) 34),(R Z3920 u76 76)⟩,⟨(R u65 Z447 65),Z1429,(R (R Z2883 u55 55) u64 64),(R Z4000 u112 112)⟩,⟨Z786,Z1770,Z3339,(R Z4085 u112 112)⟩,⟨Z1023,Z2044,Z3722,Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R (R Z2645 u119 119) u123 123),(R Z3938 u76 76)⟩,⟨Z531,(R Z1498 u125 125),Z2946,Z4022⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z3489,(R Z4115 u112 112)⟩,⟨Z1076,(R u34 Z2132 34),Z3789,Z1076⟩⟩,⟨⟨Z330,(R u82 Z1323 82),Z2693,Z3961⟩,⟨Z620,(R u127 (R u95 Z1588 95) 127),Z3071,Z4042⟩,⟨Z922,(R Z1877 u45 45),Z3560,Z4142⟩,⟨Z1126,Z2229,Z3849,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3903⟩,⟨Z403,Z1399,Z2757,Z3984⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4067⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3651,(R u18 Z981 18)⟩⟩,⟨⟨Z194,Z1235,(R u98 (R u82 Z2587 82) 98),(R Z3924 u76 76)⟩,⟨Z512,Z1447,(R (R Z2906 u119 119) u128 128),Z4007⟩,⟨Z791,Z1780,Z3434,Z4095⟩,⟨Z1048,(R (R Z2059 u102 102) u112 112),Z3759,Z1048⟩⟩,⟨⟨Z302,Z1285,Z2664,(R Z3945 u78 78)⟩,⟨Z556,Z1503,(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z3496,Z4119⟩,⟨(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3800,(R u18 Z1088 18)⟩⟩,⟨⟨Z334,Z1344,Z2700,Z3965⟩,⟨(R Z643 u45 45),(R u127 (R u95 Z1595 95) 127),(R (R Z3094 u59 59) u64 64),Z4046⟩,⟨Z938,(R u109 Z1898 109),Z3577,Z4146⟩,⟨(R (R Z1151 u31 31) u55 55),Z2235,Z3861,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
