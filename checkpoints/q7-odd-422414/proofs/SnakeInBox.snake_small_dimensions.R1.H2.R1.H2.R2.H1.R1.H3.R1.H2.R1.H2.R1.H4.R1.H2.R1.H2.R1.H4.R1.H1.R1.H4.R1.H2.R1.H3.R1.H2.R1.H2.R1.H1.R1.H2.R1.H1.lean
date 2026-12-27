import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 466985) (lf 120960977617098) (lf 3211535)) (node (lf 113259362508934) (lf 5973352521) (lf 123709555343520) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 114363102478478) (lf 68727060930637) (lf 3383707)) (node (lf 12684992683) (lf 16443416787) (lf 139104664576213) (lf 12684992683))) (node (node (lf 11208417415) (lf 8389107757) (lf 68725987057693) (lf 3457325)) (node (lf 1812127763) (lf 58829174317131) (lf 1612345848116068390) (lf 3342691)) (node (lf 15100813457) (lf 114912858316945) (lf 1080994218401956012) (lf 123155772080156)) (node (lf 7583703085) (lf 12617996333166656897046) (lf 13872528070710125068344) (lf 7583703085))) (node (node (lf 9597722763) (lf 12416589985) (lf 123709890863261) (lf 3359035)) (node (lf 116560313360530) (lf 981897982156300426) (lf 136905372803303) (lf 3309933)) (node (lf 1384489) (lf 8855378520966094717072) (lf 132506990739632) (lf 119860592590926)) (node (lf 7717953587) (lf 66526963769431) (lf 14020102025498824900668) (lf 7717953587))) (node (node (lf 112710479126669) (lf 127007486189767) (lf 1843297) (lf 3211591)) (node (lf 10330573028833030750216) (lf 14027432077) (lf 1630362445917470762) (lf 3342709)) (node (lf 15637749897) (lf 133604958691475) (lf 134156727894194) (lf 131956428636256)) (node (lf 12416622771) (lf 136904298930389) (lf 8658034801) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 16711622825) (lf 990912328639266970) (lf 3522835)) (node (lf 44533509398543) (lf 14564270279) (lf 194621209362531) (lf 3539291)) (node (lf 8117414157133615939732) (lf 53331750412365) (lf 13429788193594314162220) (lf 3506559)) (node (lf 15906349229) (lf 14564368533) (lf 139104933028021) (lf 15906349229))) (node (node (lf 1140924423) (lf 16980091061) (lf 123709890978005) (lf 3457327)) (node (lf 10403094675) (lf 12175328513094859710474) (lf 127558852821158) (lf 3457383)) (node (lf 1482921) (lf 132506252353743) (lf 70926084186217) (lf 136349911810076)) (node (lf 62125695672337) (lf 119311441748119) (lf 136904835801273) (lf 62125695672337))) (node (node (lf 10403045515) (lf 1745097) (lf 9298167940976811344076) (lf 3506491)) (node (lf 5838659603) (lf 5436448843) (lf 136904835915945) (lf 3408241)) (node (lf 7046832169) (lf 63227757764691) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 133602810945683) (lf 66526963769429) (lf 139104664527037) (lf 133602810945683))) (node (node (lf 918828892453707914) (lf 127008023109831) (lf 106389051217826615441096736) (lf 3359055)) (node (lf 6107144219) (lf 8707854109071898132620) (lf 130307900137643) (lf 3424633)) (node (lf 7181017131) (lf 133605361344659) (lf 2007157) (lf 131956831289446)) (node (lf 16443187381) (lf 1117015867454554312) (lf 3187075) (lf 16443187381)))) (node (node (node (lf 4765048839) (lf 172627352502314) (lf 53332555817037) (lf 3490077)) (node (lf 97317584773263) (lf 15638077641) (lf 16242229475) (lf 3408225)) (node (lf 1318945) (lf 62127843434513) (lf 139104127639757) (lf 123154966773776)) (node (lf 3288653839) (lf 9003002018649834406036) (lf 1117027414004367540) (lf 3288653839))) (node (node (lf 92368641532038) (lf 139100905971869) (lf 139103053766869) (lf 3309873)) (node (lf 12013723795) (lf 113813212455051) (lf 127008761233574) (lf 3359083)) (node (lf 335911) (lf 123709085556881) (lf 13577380161132188991536) (lf 1785946)) (node (lf 16174686381) (lf 118761685926038) (lf 1121530463204868280) (lf 16174686381))) (node (node (lf 13624369291) (lf 47834058006599) (lf 9298154428528259072156) (lf 3547567)) (node (lf 14362534022) (lf 7315529805) (lf 136904835670185) (lf 3506545)) (node (lf 11879653543) (lf 63227757748243) (lf 1666395641519816786) (lf 123159932829786)) (node (lf 1482805) (lf 6510288969) (lf 139104597278908) (lf 1482805))) (node (node (lf 5301739535) (lf 1035945575865450695) (lf 106390194929469984315408416) (lf 3539279)) (node (lf 120407060603019) (lf 12322848423588720623686) (lf 129758144315562) (lf 3187075)) (node (lf 129204227498123) (lf 5973385299) (lf 68727597867093) (lf 136355146301546)) (node (lf 3422871575) (lf 12765570287955625001034) (lf 3326211) (lf 3422871575)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 68725987057749) (lf 3227941)) (node (lf 7674638256168252850316) (lf 15638012041) (lf 57731273252903) (lf 3514795)) (node (lf 6509830161) (lf 53331750363153) (lf 139104396091565) (lf 138548129792016)) (node (lf 166029477330958) (lf 52232775720983) (lf 66528306077785) (lf 166029477330958))) (node (node (lf 1812062219) (lf 1548449) (lf 139103053766813) (lf 3424567)) (node (lf 14161436819) (lf 129207314800843) (lf 66527500754985) (lf 3506539)) (node (lf 6912532487) (lf 132505178546321) (lf 132507057856689) (lf 1966192)) (node (lf 16174686353) (lf 1777753) (lf 68727329366077) (lf 16174686353))) (node (node (lf 24740957921293) (lf 56630687883271) (lf 6510338127) (lf 3260741)) (node (lf 5973155863) (lf 15906480331) (lf 1117024664621220008) (lf 3424627)) (node (lf 12416589993) (lf 120410953392339) (lf 134706483716307) (lf 136354072559706)) (node (lf 4094107701) (lf 136903762043093) (lf 25636634718) (lf 4094107701))) (node (node (lf 113809185431691) (lf 1646665) (lf 123709622460577) (lf 3424599)) (node (lf 51129237069845) (lf 114912858300615) (lf 68727060930667) (lf 3416479)) (node (lf 7315267629) (lf 7852466261) (lf 13724936103172250435636) (lf 7315267629)) (node (lf 170427658059798) (lf 121510733439179) (lf 3482023) (lf 170427658059798))))) (node (node (node (node (lf 1138823) (lf 8120639529) (lf 990912328639266970) (lf 3244303)) (node (lf 113259295359110) (lf 5436416009) (lf 1859683) (lf 3391835)) (node (lf 103914654638235) (lf 114363102445710) (lf 68727060930605) (lf 3408255)) (node (lf 11611234445) (lf 14295916693) (lf 139104664576181) (lf 11611234445))) (node (node (lf 13355901063) (lf 8389107741) (lf 68725718556701) (lf 3359023)) (node (lf 5570224147) (lf 58829979639883) (lf 1612345298024710182) (lf 3359079)) (node (lf 123156108116112) (lf 123709085573321) (lf 1135037413930401964) (lf 126454307012636)) (node (lf 3288670225) (lf 12617996333166656798742) (lf 13872528070709319761976) (lf 3288670225))) (node (node (lf 10403029131) (lf 103366442483872) (lf 139103322218653) (lf 3391803)) (node (lf 1237015) (lf 1053955576194228362) (lf 132506789404873) (lf 3342701)) (node (lf 3288670247) (lf 8855446076609772716176) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 63225475784723) (lf 6510288983) (lf 14020102025498824769596) (lf 63225475784723))) (node (node (lf 112711552966797) (lf 113812943986823) (lf 53332690018385) (lf 3162443)) (node (lf 1269787) (lf 15906611405) (lf 1630362445917274154) (lf 3252619)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 134156727763122) (lf 136354475212896)) (node (lf 12685058227) (lf 136904298930377) (lf 8658034785) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 4094058523) (lf 120410617757850) (lf 3277077)) (node (lf 82209907429036952849072140) (lf 15638012103) (lf 194621209395299) (lf 3244381)) (node (lf 8117414157133615939724) (lf 53331750412361) (lf 139104396091627) (lf 3539327)) (node (lf 15906218125) (lf 16443482325) (lf 136905641074869) (lf 15906218125))) (node (node (lf 2751602697) (lf 12684992669) (lf 123709890977997) (lf 3506479)) (node (lf 12013707411) (lf 12175328519691929477130) (lf 1044962122311188646) (lf 3506535)) (node (lf 1482925) (lf 123709085573265) (lf 62129722695729) (lf 138548935098396)) (node (lf 62125695639569) (lf 119311441649815) (lf 136905574121688) (lf 62125695639569))) (node (node (lf 11476787339) (lf 1745101) (lf 8265136760400524181660) (lf 3522875)) (node (lf 5838659591) (lf 6241755211) (lf 136905372803273) (lf 3441009)) (node (lf 7046897705) (lf 63228026200147) (lf 1990771) (lf 136353267253326)) (node (lf 12081062034) (lf 6510288981) (lf 139104127525053) (lf 12081062034))) (node (node (lf 1171471) (lf 118211393151111) (lf 106390194929471084095537184) (lf 3440975)) (node (lf 6107127827) (lf 1695823) (lf 129758144512202) (lf 3449251)) (node (lf 352267) (lf 981902380739747986) (lf 68727597867123) (lf 136354877866086)) (node (lf 16443220149) (lf 1794139) (lf 3195139) (lf 16443220149)))) (node (node (node (lf 9597689991) (lf 172627352502298) (lf 68725987057755) (lf 3522845)) (node (lf 6493974569610265067656) (lf 14027399305) (lf 16242262243) (lf 3440993)) (node (lf 2214830097) (lf 62128917192781) (lf 139104127639725) (lf 128652524994576)) (node (lf 2886000655) (lf 1761367) (lf 1135041812513849524) (lf 2886000655))) (node (node (lf 109962438189190) (lf 139100905906333) (lf 121510733455517) (lf 3391797)) (node (lf 14161207443) (lf 129207314784459) (lf 1908841) (lf 3391851)) (node (lf 6912548903) (lf 132505178579089) (lf 13577380161132188794928) (lf 1835104)) (node (lf 11879653521) (lf 972895731106496662) (lf 136904768684216) (lf 11879653521))) (node (node (lf 13624500363) (lf 56630687899719) (lf 9298167940976408625308) (lf 3178821)) (node (lf 3825475607) (lf 7315628109) (lf 1117024664621465768) (lf 3539313)) (node (lf 12416524455) (lf 63228026183699) (lf 1666395641519816754) (lf 126458467762266)) (node (lf 3825639475) (lf 8120967257) (lf 139104060407996) (lf 3825639475))) (node (node (lf 5301723147) (lf 963883583378350214) (lf 123709890961617) (lf 3162451)) (node (lf 85772310036618) (lf 12322848423588720623630) (lf 1062978719843958954) (lf 3219847)) (node (lf 11544125578) (lf 6241820755) (lf 68727597867061) (lf 138554169589866)) (node (lf 170428060811302) (lf 12765570287955625000986) (lf 3350935) (lf 170428060811302)))) (node (node (node (lf 10134610055) (lf 4094074909) (lf 53332555767837) (lf 3309861)) (node (lf 7674638256168252850312) (lf 8560262142083443769480) (lf 56631493189671) (lf 3539297)) (node (lf 10805813393) (lf 62128917192721) (lf 132507057627309) (lf 1277980)) (node (lf 166029074677774) (lf 48934106488855) (lf 66528305946681) (lf 166029074677774))) (node (node (lf 5033287691) (lf 1515697) (lf 139103322218709) (lf 3473719)) (node (lf 1946329107) (lf 120410416439435) (lf 66528037642313) (lf 3539307)) (node (lf 127004935774343) (lf 132506252353681) (lf 132507057660081) (lf 1982578)) (node (lf 1080961228892078224) (lf 53332287348821) (lf 68727329235005) (lf 1080961228892078224))) (node (node (lf 95117487743115) (lf 12027664488512367419398) (lf 6376087639) (lf 3293509)) (node (lf 5973155873) (lf 13758980237) (lf 1925227) (lf 3539315)) (node (lf 11879653513) (lf 133605092925651) (lf 134706483585203) (lf 138553095848026)) (node (lf 7852204085) (lf 123709622509769) (lf 8658067577) (lf 7852204085))) (node (node (lf 113809185431687) (lf 5436416071) (lf 123709823844560) (lf 3473751)) (node (lf 51131384569883) (lf 113813078204559) (lf 62129722712141) (lf 3441021)) (node (lf 7315365933) (lf 7852499029) (lf 139104933028083) (lf 7315365933)) (node (lf 1515577) (lf 121510733439131) (lf 3514795) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 991289) (lf 120960977617050) (lf 3490065)) (node (lf 1187857) (lf 7047159881) (lf 63229100089443) (lf 3473755)) (node (lf 6936696433977169445004) (lf 113813011087502) (lf 13429734148749316948012) (lf 3441023)) (node (lf 15906218155) (lf 14832836821) (lf 134706483601589) (lf 15906218155))) (node (node (lf 13356032135) (lf 11658900734476825231388) (lf 68725718491165) (lf 3408175)) (node (lf 3422773267) (lf 50033081278475) (lf 128108608643271) (lf 3408231)) (node (lf 160532187676712) (lf 132505178595529) (lf 1135039063399170220) (lf 128653330300956)) (node (lf 7583703081) (lf 12617996332616565440534) (lf 136905641238745) (lf 7583703081))) (node (node (lf 11476770955) (lf 178126521466952) (lf 139103053717661) (lf 3440955)) (node (lf 188435) (lf 1053962173263995018) (lf 132506789404841) (lf 3285391)) (node (lf 3825541159) (lf 1728595) (lf 132506990543024) (lf 126457662455886)) (node (lf 417811) (lf 66526426882121) (lf 14020102025498287898684) (lf 417811))) (node (node (lf 918820095555379338) (lf 127008023060679) (lf 53332555800657) (lf 3195211)) (node (lf 1946378259) (lf 14832738445) (lf 1630361895557480490) (lf 3375481)) (node (lf 1400875) (lf 120410953375891) (lf 1099011914909499570) (lf 138553498501216)) (node (lf 16443154611) (lf 1008925627905638600) (lf 8657969249) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 4093992987) (lf 1810525) (lf 3375385)) (node (lf 82209907429036952849072136) (lf 13490512009) (lf 133606435250403) (lf 3318163)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 132507057873101) (lf 1179664)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 139104664330421) (lf 8707709976289488486540))) (node (node (lf 4899086345) (lf 16980091053) (lf 139103322218715) (lf 3522863)) (node (lf 14161191059) (lf 120410416455883) (lf 1044962122311188646) (lf 3539303)) (node (lf 12081004712) (lf 132505178595473) (lf 62129722499121) (lf 1687630)) (node (lf 11216124826914660876304) (lf 118211661586583) (lf 136905574121656) (lf 11216124826914660876304))) (node (node (lf 13624270987) (lf 14228750536) (lf 9298167940976811344028) (lf 3244349)) (node (lf 10134634630) (lf 7315497035) (lf 136905372803241) (lf 3457393)) (node (lf 7046766601) (lf 63227623530515) (lf 64329148424243) (lf 138552290541646)) (node (lf 16241819827) (lf 8120901717) (lf 139104597410012) (lf 16241819827))) (node (node (lf 1140973579) (lf 127007486173319) (lf 106390194929471084095471648) (lf 3457359)) (node (lf 6107127819) (lf 44535523139655) (lf 129758144512170) (lf 3473785)) (node (lf 876587) (lf 1089988771796639890) (lf 66528306159701) (lf 138553901154406)) (node (lf 9002857885867424759956) (lf 51133398278171) (lf 3227907) (lf 9002857885867424759956)))) (node (node (node (lf 10134560903) (lf 172627352436762) (lf 53332555816989) (lf 3178789)) (node (lf 7674566190327676371080) (lf 15638143177) (lf 1892455) (lf 3473761)) (node (lf 6509830173) (lf 53331750395921) (lf 130307900154029) (lf 131951059927056)) (node (lf 166029477363750) (lf 52232775721043) (lf 1135043461982617780) (lf 166029477363750))) (node (node (lf 109962438246537) (lf 1548473) (lf 139103053766861) (lf 3359031)) (node (lf 12013756563) (lf 120410282221707) (lf 66528037642343) (lf 3441003)) (node (lf 319495) (lf 132506252353737) (lf 13577380161131920359472) (lf 1884262)) (node (lf 16174686377) (lf 118761685827734) (lf 2072701) (lf 16174686377))) (node (node (lf 7453250302387237781643) (lf 56630687948871) (lf 6510338139) (lf 3195205)) (node (lf 5972959255) (lf 14027432139) (lf 1080992019110232232) (lf 3359091)) (node (lf 11342766217) (lf 12470512451469814947858) (lf 1666395641519685682) (lf 128657491050586)) (node (lf 4094074931) (lf 8120901705) (lf 1139544861982818492) (lf 4094074931))) (node (node (lf 5301723143) (lf 1035941177416278150) (lf 123709890961569) (lf 3359063)) (node (lf 119857170497674) (lf 12322848423588720590862) (lf 129207784521898) (lf 3375485)) (node (lf 15704875146) (lf 7852433491) (lf 13724918087124272185396) (lf 136355548954736)) (node (lf 170428060811286) (lf 12765570287955624935450) (lf 3416479) (lf 170428060811286)))) (node (node (node (lf 11208351879) (lf 8389107765) (lf 68725987057741) (lf 3326245)) (node (lf 7674638256168252833928) (lf 1663051) (lf 1612345848116297798) (lf 3162467)) (node (lf 123705863938193) (lf 123709085573325) (lf 139104127393965) (lf 113260167282716)) (node (lf 1450033) (lf 52232641470487) (lf 13872528070710125199448) (lf 1450033))) (node (node (lf 5033385995) (lf 1515681) (lf 123709890928797) (lf 3506487)) (node (lf 3557007381) (lf 129206509461643) (lf 66528037642281) (lf 3178861)) (node (lf 11275657350) (lf 8855446076609906966728) (lf 132506789224625) (lf 2031736)) (node (lf 1466419) (lf 66526426882133) (lf 68726792364093) (lf 1466419))) (node (node (lf 112709673787531) (lf 12027736550504451858438) (lf 6376087631) (lf 3342661)) (node (lf 5973155849) (lf 14832771277) (lf 59930564976683) (lf 3277173)) (node (lf 15637815465) (lf 133605361361107) (lf 133605898215603) (lf 126458870415456)) (node (lf 7852236853) (lf 136904298930391) (lf 8658067569) (lf 7852236853))) (node (node (lf 79174434898054) (lf 5973286983) (lf 123709823844512) (lf 3490135)) (node (lf 51131384569877) (lf 114363102478534) (lf 62129722712109) (lf 3539325)) (node (lf 90673421238059478307651596) (lf 14564368595) (lf 136905641320661) (lf 90673421238059478307651596)) (node (lf 466997) (lf 121510733373595) (lf 3547567) (lf 466997))))) (node (node (node (node (lf 1204363) (lf 16711622837) (lf 120960977551514) (lf 3522833)) (node (lf 26940249612303) (lf 14027399367) (lf 194620672491619) (lf 3490139)) (node (lf 8117288054694580748428) (lf 1712209) (lf 13429788191944845393964) (lf 3473791)) (node (lf 15906250925) (lf 16443449557) (lf 139104933028053) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 12685058205) (lf 105181121517887267174711324) (lf 3440943)) (node (lf 82814444134824463330082835) (lf 58829174300683) (lf 127558852821190) (lf 3424615)) (node (lf 1417385) (lf 114912858284177) (lf 1974385) (lf 131951865233436)) (node (lf 7583703057) (lf 119311441748167) (lf 136905641238713) (lf 7583703057))) (node (node (lf 13624254603) (lf 1679561) (lf 139103053652125) (lf 3473723)) (node (lf 712727) (lf 1679437) (lf 136904835915977) (lf 3375473)) (node (lf 3825606697) (lf 50033618231379) (lf 132506722107568) (lf 128656685744206)) (node (lf 942131) (lf 8120901719) (lf 139104664527069) (lf 942131))) (node (node (lf 918828891648401546) (lf 127007083520135) (lf 106390194929471084095537232) (lf 3293515)) (node (lf 1946378251) (lf 15906480269) (lf 130307900334283) (lf 3408249)) (node (lf 368683) (lf 133605092909203) (lf 133605831098546) (lf 128658296356966)) (node (lf 12685090997) (lf 1117012018962530504) (lf 3162371) (lf 12685090997)))) (node (node (node (lf 4764852231) (lf 3422904347) (lf 53332555817045) (lf 3490073)) (node (lf 88520417992841) (lf 14564335817) (lf 15705358563) (lf 3375457)) (node (lf 8117414157133615890572) (lf 53331750412305) (lf 132507057873069) (lf 119856431841296)) (node (lf 3288686631) (lf 16443416725) (lf 1135043461982863540) (lf 3288686631))) (node (node (lf 110512261177481) (lf 16980091037) (lf 123709890977949) (lf 3211569)) (node (lf 10403111059) (lf 129206509478091) (lf 127558852591782) (lf 3309929)) (node (lf 1368103) (lf 132506252353741) (lf 13577380161132188991568) (lf 1753174)) (node (lf 11879686289) (lf 118761685926086) (lf 136905573990584) (lf 11879686289))) (node (node (lf 11476885643) (lf 1630279) (lf 9298167940976811278492) (lf 3350935)) (node (lf 14362534034) (lf 6241787981) (lf 132506789159081) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 63228026216531) (lf 63228563054643) (lf 119861129461846)) (node (lf 16241811602) (lf 66526963769417) (lf 139104597409980) (lf 16241811602))) (node (node (lf 43431850270727) (lf 127008023044231) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 120407060603027) (lf 52232104534087) (lf 1062978719843958954) (lf 3539321)) (node (lf 7181000715) (lf 1089990970819895442) (lf 66528306159669) (lf 131957099724906)) (node (lf 3825623079) (lf 51133398212635) (lf 3293443) (lf 3825623079)))) (node (node (node (lf 11208302727) (lf 172626681348122) (lf 68725718605853) (lf 3195173)) (node (lf 7674638247921714299016) (lf 14564270217) (lf 57731273482279) (lf 3490145)) (node (lf 53328528777233) (lf 62128917192777) (lf 139104396091597) (lf 136349106503696)) (node (lf 166029477363726) (lf 48934106587159) (lf 2039929) (lf 166029477363726))) (node (node (lf 1138699) (lf 1548465) (lf 121510733389981) (lf 3408183)) (node (lf 14161240211) (lf 129206375243915) (lf 62129454243913) (lf 3457387)) (node (lf 843815) (lf 123709085524113) (lf 132507057856721) (lf 1917034)) (node (lf 132503030800529) (lf 118211594469526) (lf 68727329366109) (lf 132503030800529))) (node (node (lf 15944059559947) (lf 56630151012359) (lf 6510338135) (lf 3227973)) (node (lf 5972877321) (lf 14832738507) (lf 1117020816129196200) (lf 3391859)) (node (lf 15637749927) (lf 12470512453668838203410) (lf 1666395090623021106) (lf 131956025983066)) (node (lf 7852171315) (lf 123709622509781) (lf 1056863) (lf 7852171315))) (node (node (lf 9961593089371192508422) (lf 1035945575462789254) (lf 123709890896033) (lf 3408215)) (node (lf 1286173) (lf 12322848423038629232654) (lf 1941613) (lf 3391869)) (node (lf 4094042157) (lf 6241853525) (lf 13724936101522781667380) (lf 138554572243056)) (node (lf 170428060712982) (lf 12765570287405265141786) (lf 3449251) (lf 170428060712982)))) (node (node (node (lf 13355835527) (lf 4094009373) (lf 53332555702301) (lf 3375401)) (node (lf 1204243) (lf 50033081294923) (lf 1612345848116297766) (lf 3309923)) (node (lf 15100813469) (lf 132505178595533) (lf 1135039063399416012) (lf 119857237147676)) (node (lf 3288702993) (lf 12617996333166656897094) (lf 13872528070710125199416) (lf 3288702993))) (node (node (lf 5033517067) (lf 1450145) (lf 139103322218701) (lf 3522871)) (node (lf 10182981059645553156114) (lf 129207314768011) (lf 13282196226605859799080) (lf 3244397)) (node (lf 15436415143) (lf 8265082710607389065360) (lf 132506990739664) (lf 2064508)) (node (lf 434227) (lf 53332287348809) (lf 14020102025498824900700) (lf 434227))) (node (node (lf 95118293082253) (lf 118211393167559) (lf 6376054863) (lf 3162439)) (node (lf 10330573028833030750228) (lf 15906513101) (lf 1630362445917470794) (lf 3309941)) (node (lf 15637881001) (lf 120410819158163) (lf 134156727894226) (lf 128657893703776)) (node (lf 93091568025198314593337364) (lf 136903762043081) (lf 8658067553) (lf 93091568025198314593337364))) (node (node (lf 113259362508938) (lf 7047028807) (lf 123709823778976) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 936862535504150670) (lf 68726792478765) (lf 3359103)) (node (lf 11879686315) (lf 14832804051) (lf 136905641320629) (lf 11879686315)) (node (lf 8120639541) (lf 120410684874907) (lf 3383707) (lf 8120639541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c423bcc363075d 0x1164178477b834e 0xa3c126477d861a 0xc1414383008eff) (w 0x1e0e12783ae8f03 0x189a3c2c7010d45 0x1e2635387878dd6 0xc023c5c04b00f9)) (q (w 0x1bac374478d8642 0x1ba437586ca8f1f 0x1e4e14783e88f23 0x188a3cac48d094d) (w 0x1bac34946238e02 0x1672374c46f0dd2 0x1bfc2ec4797896a 0x1c0437247998bfe))) (q (q (w 0x1bfe38086fe8f37 0x11bc3cec5d90d1e 0x1e863c286e48f3f 0x1e8e25a8797093a) (w 0x1c32320c7010c81 0x1aa23d2c7390636 0x1ea625187a78bf2 0x176437fc6ff0dc9)) (q (w 0x18d23d6c7970f57 0xae4200479b8f36 0x1ec60ab84d88f5f 0x1dfa3d9c01b0605) (w 0x1ede18187b585aa 0x9323dcc7010d8d 0x1afa3ddc321064e 0x91428386570dc6)))) (q (q (q (w 0x181634c86048f7b 0x1b1a3dfc1370329 0x1c242ec47c18c46 0x1ede3db83048f87) (w 0x1f1639984550e61 0x17023e3c16d032d 0x1f262ed8573043a 0x1f2e0d284bd0a61)) (q (w 0x1f36143828f0769 0x1a8e29787b90d45 0x12d42d187910a61 0x1f3e2ed87b989f2) (w 0xa1c13a831f0499 0x1f4e0f081ca8fa3 0x1ed23eac50b0a7d 0x101423e847f06fa))) (q (q (w 0x15ec2b147d7880e 0x1bdc37c86908fb3 0x1f6e19484808d23 0x1cfa3eec5ff0de9) (w 0x1a6434b47df845e 0x19b6367866c8fc3 0x19ba3f1c3350901 0x1f96315866f8d32)) (q (w 0x1cc22fbc5f70c71 0x1c0434047e788b6 0x19223f4c68f0d03 0x1be432147eb8bf6) (w 0x1fae3f586868fdb 0x19723f7c6810de9 0x1fc630e82450be6 0x10ec3f9c3230499))))) (q (q (q (q (w 0x1fd623e8481087e 0x1fca3fbc26905f9 0x1c142ec47f38856 0x10fc21d824c8e0b) (w 0x10d415684068ff3 0x1ff621687d68ff7 0x9323ffc5f90c51 0x117c3974801863a)) (q (w 0x1c0431a48038e5a 0x201e0de8212900b 0x19e22fdc5fb0c79 0x1c0433a46798dd6) (w 0x18a436787068ceb 0x20260cc86298bb2 0x664316c5fd0c59 0x203621a824c9017))) (q (q (w 0x1bda407c6750d1d 0x194c12248118df2 0x4942f9861c9027 0x187615d84068be7) (w 0x16ba40ac0b30809 0x115c39948178af6 0x664311868e9033 0x84c3f686369037)) (q (w 0x1a44238481d83f2 0x20862bd8560903f 0x19a2411c48d09d9 0x1be434146698e02) (w 0x1cfa33bc677104b 0x97c18148278bb6 0x20ae19a87f89053 0x1cf2416c57b0b55)))) (q (q (q (w 0x1d8a417c7330bc6 0x1512418c5e10bca 0x1e1c31c48338a2e 0x1f23c3c1990c73) (w 0x20d618182fd009a 0x11fc17e82d70499 0x1bac3354837863a 0x1f9e3f3872e8cd7)) (q (w 0x128241cc2bb0801 0x2064397483b896a 0x20f624287369033 0x12143af483f8e76) (w 0x210e3e885469083 0x151a422c51b0a7d 0x1c22423c15102ae 0x178c3ba47098d32))) (q (q (w 0x151a418c8310ec2 0xd0a424c28f052a 0xc0c182828f05aa 0x21362fc86cc9097) (w 0x213e0c0818909e1 0xd0a428c2df0a49 0x1ac21a1c2490496 0x214e37286b18e02)) (q (w 0x1e4629787910b45 0x85242ac26d0605 0x1b6242bc22302da 0x216e32288598dd6) (w 0xc0c18282d50589 0x1c0638086d490bb 0x101420582d70585 0x137c35886f490bf)))))) (q (q (q (q (q (w 0x218e38086c690c3 0x18da432c3590499 0x21a636b88678df2 0x168a3eec7dd0da9) (w 0x1904372486b8dca 0x21be183830290db 0x175c27c84b50f21 0x66c31c81f28f23)) (q (w 0x21ce31c819a90e3 0x21c60e3816d10e1 0x185443ac6f10bcd 0x168243bc1250002) (w 0x15ac39e487987a6 0x21f637c86d690f7 0x7d243fc7010dc9 0x7d2440c55310d2))) (q (q (w 0x1b9431b85a10732 0x1b5436b85ff0bea 0x1e6c2d043998bae 0x15541ce839503ea) (w 0x15121cac5d70732 0x5b40cd4399833a 0x17d643d873e873b 0x179e2f485e70001)) (q (w 0x7d22f4c28704ed 0x1b940de85ff0c6a 0x18d640886c88bff 0x155236ac0230605) (w 0x1e6c2d1487b8ad6 0x17a4180488383ee 0x1be431245e9860a 0x932321c643110b)))) (q (q (q (w 0x71c10b4887864a 0x17f62fe864a9113 0x175c21082230b85 0x222e15c84ea8c97) (w 0x128a43cc20510f1 0x190437a488d826e 0x18ea448c213111f 0x14427a45f98bf2)) (q (w 0xae41824893809e 0x225e4348554912b 0x2266025804d09e9 0x21aa44dc56b0729) (w 0x69c29a486b896a 0x227e2eb889d8636 0x13b2450c4b50b45 0x116439648a38a16))) (q (q (w 0x1f1415c88a58e66 0x22a62b485cc914f 0x15a4455c2190ba1 0x22be28585cc915b) (w 0x1004406c4311019 0x22ce1c385909163 0x1b5a438c13710e1 0x13dc45446d7910a)) (q (w 0x15a42e848b58aa2 0x1ada45cc40d116f 0x22f632388bb8d9e 0x7cc2fcc5f90d51) (w 0x71c10946a98946 0x23060b684e2917f 0x18dc461c6f90d65 0x85445e84e0918b))))) (q (q (q (q (w 0x231e1c0836c917b 0x1482464c3250605 0x13dc2e9453b8a76 0x1ad2466c2191197) (w 0x139436cc6d90dd6 0x17f410848cf8aa2 0x234e261853e91a3 0x65a46ac84d113d)) (q (w 0x69c44f87c18f82 0x236609784aa91af 0x7ca359c8850d65 0xe2c2e94885826e) (w 0x19ce378867291b7 0x1bc433148dd8ca6 0x1fce21487f28cc7 0x102a46fc32908f5))) (q (q (w 0x175c45048e18572 0x238e27c85c49143 0xec412f83d70499 0xa2413a48e5876e) (w 0xed2473c3b70762 0x102a474c3db04be 0x13e429948eb86c6 0x1bae37586a691db)) (q (w 0x101a477c2690609 0x12418048f18856 0x23d6215824c91e7 0xeda47bc42b0801) (w 0x93247cc021004a 0x1f341d888fb870a 0x97c17e48fd85ba 0x240614483b091ff)))) (q (q (q (w 0x135a481c2d70809 0x241629f854502ba 0x932483c3870499 0xeda484c3d707b6) (w 0xe14202490b84d6 0x18e40ca490d849a 0x932487c1f70c73 0x219c341491187c6)) (q (w 0x168443f85548d07 0xdfc12648678ad6 0x16cc0f485929227 0x10a447a49158b56) (w 0x202e40586ee922f 0xeba48cc3c70b41 0x22d426f491b85f2 0x12842fc81f6916b))) (q (q (w 0x16bc0af84d4923b 0x21842e2491f8b56 0x22ec27148618bae 0x200619188009243) (w 0x13ac27a818510a1 0x249619482fc9247 0x202e09b880b1141 0x91400088750ca5)) (q (w 0x6fc0e2887690eb 0x202e0d3880a924f 0x22f2494c3350499 0xb7423e492b82da) (w 0x92c1f3892d8902 0x12cc2d6492f848e 0x24ce3f881249263 0x24d623f828f08f9))))))) (q (q (q (q (q (q (w 0x7e249bc3870b99 0xbc12646398c72 0x1134125844e805f 0x113e18d846e889b) (w 0xec2368c6990da1 0xe2c2af493986c6 0x24f61ae84051277 0x174249fc2b905f9)) (q (w 0x57c2d74941885a 0x24041db49438b56 0x240e481840a9203 0x11fa4a2c0b501e5) (w 0x16824a3c1210662 0x15ac37fc5d90dfe 0x252e3ce846a9293 0xfc44a6c8250e05))) (q (q (w 0x177c209894f8bb2 0x1a0c0fa495188aa 0x1a0e1a781c707e6 0xa7e14f82a510e9) (w 0xa961488287095d 0xb0a4a9c3dd0761 0x2556202840100a2 0x11ec23e811d0681)) (q (w 0x148a4abc24b0492 0x6d42a0495985c6 0x257627c84de92b7 0x257e00c828d0065) (w 0x17624b0c4c10a8d 0x258e36787078e0e 0x24424b2c4b30a8d 0xcbc494491187c2)))) (q (q (q (w 0x14fc0c389589253 0x1a643e149678a8e 0x1b3c34249698d0e 0xa8c27283f10d6e) (w 0xf4c37485a28d6f 0x4c01946e9896a 0xeda4b5c09d0132 0x104c1fa496d84d2)) (q (w 0xc0c00e883492df 0x23ce02888f292e3 0x25ce1f987e908d5 0x1a5a4bac51109d5) (w 0xc5c29746978da2 0xde43f844b7896e 0x6f42b146d1824a 0x7d42fd867c8fe3))) (q (q (w 0x1fc62b487f08bf7 0x12a24bbc30d0a5d 0xc2c2374979898a 0x1764384867c92f7) (w 0x25f638185d88e13 0x252a1d9c2750765 0x104c4a5497f8842 0x1bdc37c87029303)) (q (w 0x16fc381c5d90def 0x197632e82449307 0x25e24c2c6f50b81 0x4ee09685250276) (w 0x12724bcc0b10199 0x14dc2d546a38d46 0x1b364b186cc930f 0x25e42b149638a5e))))) (q (q (q (q (w 0x19f634c867c92f3 0x1bde2ec86f70b89 0x85c4c4c5fd0e15 0x194431f498b8bb2) (w 0x17640fa870b0c7f 0x263e0638205131b 0xec237bc2230ded 0xbf24c8c3af0046)) (q (w 0x119a4c9c301003e 0x6c18249958f3a 0x3ca4cbc90b04d6 0x84a4ccc0050006) (w 0xca44c9499b8446 0x264413a83ae933b 0x26861dc83ae933f 0x268e17e899304ed))) (q (q (w 0x11ea4d2c3dd123d 0xee423d49a787ba 0xb8c16f847a9353 0x1c26384839e9357) (w 0x91434e86f10ca5 0x26b625a849c8ca7 0x1a4e34986790741 0x132425481530b65)) (q (w 0xb040018272935f 0x195e32b82449363 0x16fa4cac30d1329 0x9413946358c6a) (w 0x26d625389b38952 0x1ec625387b10961 0x17324dbc4c10b55 0xabc4d149b98af6)))) (q (q (q (w 0x26f612688011377 0x91247bc2b311ed 0xacc200465b8cb6 0x159c0f28594937f) (w 0x1eac2d149c18abe 0x22c24e1c2050f57 0x5e43de49c58566 0x271e1ee899e8f7b)) (q (w 0x1a1a46ec8dd0489 0x8f423e46878d32 0x26242ec49c98b5e 0x272e09083409313) (w 0x17324c4c9890425 0x14c16049cd8862 0x1a9a4e7c4ed09d6 0x10ec2e6466b8cd6))) (q (q (w 0xfca4e8c5810d4f 0x12024a6c5d9129a 0x1eba4e9c47f070a 0x1fe42e649d58852) (w 0x276612a82f093af 0x26d24edc18102e5 0x27764d3847b0b4a 0x170a4efc269075d)) (q (w 0x130429f49e1911e 0x1e5e2f0879693c7 0x25ba43cc5e310f1 0x17843e5496f88aa) (w 0x1e8e2f087a28f97 0x255a227c5e5089d 0x11544c04957887a 0x25ce22a89729303)))))) (q (q (q (q (q (w 0x1ba241bc247106d 0x17bc00046e98bc6 0x17c62f880008bdf 0x22f5c5eb0001) (w 0x182405340018bda 0x17b630a8124814f 0x492304c6170249 0x186c09246158c32)) (q (w 0x53e30f814e824b 0x77a0bec62102f9 0x195412241df8c66 0x91632c82448c2f) (w 0x77a2ecc70b0bb1 0x1b3c0be41df8df2 0x183e34c860e82fb 0x181a308c6990c21))) (q (q (w 0x194430946078ca2 0x29e32880a68c27 0x197a30cc6f10d39 0x1bcc332461b8de2) (w 0x17ae37985ea8c3f 0x185a304c6f30c11 0x1b8c00046178de6 0x185637186148003)) (q (w 0x912310c6e30cad 0x1a3433342458d8a 0x17be34685ee8c67 0x17c2328c68d0cb5) (w 0xb7c29d45f18c9e 0x193e2ef89808a77 0x11ea32ac45b0d05 0x93c17e465785ae)))) (q (q (q (w 0x196e3e985ae8cb3 0xdaa32fc23f0a89 0x199605c800904de 0x151a333c2a313b1) (w 0x148c0c3812709ae 0x266a346c9050d07 0x8e42e8469981d2 0xdac05c85608d3b)) (q (w 0x1b3e17185448d8b 0x14ca371c5171209 0xab44d146f18d9a 0x1be631f81f48de7) (w 0x159a385c37f1275 0xb1249dc5610702 0xc0c17e8981809a 0xec44c880cc9337))) (q (q (w 0x151c0c3852293b3 0x8e423f49e58a7e 0x27a608f80f293cf 0x14824f5c1e30395) (w 0x27be2e889ed8312 0x1fbc1fa46a78d4e 0x88c20b80e90b8a 0x27ce2be89b693e3)) (q (w 0xdaa4fac971095d 0x120c2b349f78166 0x27ee2f886a093f3 0x47423f49fd8912) (w 0x11fa4ffc4410662 0xd142b14a01823e 0x12ba502c1bd1407 0x28262598a07825e))))) (q (q (q (q (w 0x145c505c2390ba5 0x6f41a289f8941b 0x283e260896693f3 0x151a378c4f90de1) (w 0xd142024a11847e 0x100250ac0e31427 0x9bc1db4a1785aa 0x286e1f089f29433)) (q (w 0x2876037825705e9 0xfca50fc7030b85 0x167a510c5c30fde 0x9dc1814a23840a) (w 0xfca512c04d0006 0x289e2e186990a9a 0x1742514c11f08f9 0x6142924a2b8702))) (q (q (w 0x13ac517c4f5145b 0x277c17c84911463 0x31c1d04a33875e 0x28de00e8008946b) (w 0x1aba51cc5690aa1 0x142c4e74a3b8ca2 0x141432886c0947b 0x27ec243417b82f6)) (q (w 0x1b0627b888a8a0b 0x12143cb885312b9 0xc1c23f48538ad6 0x140c28089329117) (w 0x28fe24987b08a03 0x1a62520c4f90a5d 0x27bc2e64a438bfa 0x16ba522c58713df)))) (q (q (q (w 0x29261c08a47847a 0x289a518c2b91461 0x174a513c41701d2 0x7ac2c84a4b83d6) (w 0x42c05480c0949b 0x29342e94a4f821e 0xb5c2754a4d8b9a 0x294e11785d294a3)) (q (w 0xd5252ac22f0ba1 0xa8c4a7435591ba 0x295e007825c929f 0x151252cc4f714a5) (w 0x29762858a5b8372 0x297e22284470499 0x120c2ab4a618ba6 0x1b0e2f986c294c7))) (q (q (w 0x293449bc385126d 0x299e27c85be94cb 0xed41d780b306dd 0x99426184a694d3) (w 0x29b6241855294d7 0x29be124826514d1 0x167a538c265094d 0xa1c29f4a7383fe)) (q (w 0xa442a04a758516 0x295c1784a778a8a 0x6e42a34a5785e6 0x29ee24689c094f3) (w 0x15da53ec48d09d5 0x157a53fc5a303b6 0x1672540c58106b6 0xb2c1784a7f94fe)))))))) (q (q (q (q (q (q (q (w 0x8a42e84a83859e 0xe8c0518356950b 0xafc2034a87873e 0x1a2c2134a8981e2) (w 0xacc27544278c42 0xec155468b8a1a 0xfa2155c2f505e2 0xb4c3de4a8b8512)) (q (w 0x2a3625a852f0a6a 0x137a547c24f0769 0x90a548c2d30596 0x8409e4a938372) (w 0x2a5e13283ae952b 0x23aa533c56b14cd 0xa2c2544a9981e2 0x1a4c2354a9b8962))) (q (q (w 0x29f416b89ce8d27 0x29d41d74a9d891a 0xa3c14a87d4953f 0x2a8e14a853e9543) (w 0x2a7e2858aa1153d 0x173a552c5c70a7d 0xdb2553c9cf0ab2 0x23dc554c407016e)) (q (w 0x2aae125842b0566 0x2792556c92908fd 0x38c4034aaf852a 0xdaa403c4050ac6) (w 0x1522558c2c1000e 0xf5c23e4ab389ee 0xa1c5344ab5955a 0x130c4f24ab78492)))) (q (q (q (w 0x2a843f14ab9848e 0x2af628b8a4c9577 0x1c05b82c3080d 0x932161c95506da) (w 0x28b255fc4370866 0x28b627584f505c6 0x204a3cec79d08d9 0x1712560c2ab0cc6)) (q (w 0x1084111846d0d22 0x2b0e012813c8d23 0x22d2562c5170b99 0x10142038345053a) (w 0x12a456184a6916b 0x9941ef83b49587 0x2b261dc85ae958f 0x26bc5614acb83f6))) (q (q (w 0x1434199853e959b 0x2b461a28400959f 0x932569c50d09d5 0x2b5e48a8ad58996) (w 0x2b661ef83d90499 0x13d428a804f02e5 0x131c538451589d6 0x10641dd846694e3)) (q (w 0x129c14489b495b7 0x2b7e1c5891495bb 0x1dfa570c4c1136e 0x24523bfc38505ba) (w 0x14fa571c2490996 0x2aa42004ae58a1a 0x144c42785d29553 0x2b9e1c08954909f))))) (q (q (q (q (w 0x12b401081530279 0xacc4ba44ad876a 0x924148891492eb 0x1c1442c855095d3) (w 0x2bb60f5859295d7 0x144c119c2330ba5 0x2bc610485b295df 0x2bce16a82d7134d)) (q (w 0x2bd626a81290b25 0x2b9257bc9290fa9 0xc1c2a24ae59252 0x2bee1478ab895f3) (w 0x72a57ec1890ba1 0x100257fc1e1016a 0x1222580c2e305b2 0xb741264b038ca6))) (q (q (w 0x29061868a40960b 0x173a583c7a70939 0x145c4dc4b098a32 0x1b142af4b0b849a) (w 0x2c362468a708d8b 0x1962587c0030199 0x88c5134659853a 0x28b41258aa8944f)) (q (w 0xdf45544b119462 0x9a42534b138f5e 0xbf414489a2962b 0x2c661be87ae962f) (w 0x2aa258dc29d05f9 0xabc1264b1d855a 0x2c860c28172963f 0xed22c5c58b0b5d)))) (q (q (q (w 0x247a3d9c26b0f66 0xc12591c2490b0e 0xe041264b2580f2 0x204c33182a8964f) (w 0x2cae28985ce9653 0x2cb61c583810f5d 0x93251ac3c31469 0xf45944a45948a)) (q (w 0x2c4615c8b10965f 0x2932598cabf080d 0x29a2599c24d0a22 0xc0259ac24904be) (w 0xaf427a8b378096 0x2c661c28b189673 0x2b4a59dc26105f9 0x15ac2e14ad3855e))) (q (q (w 0x2cfe17c8400967b 0x112a5a0c6170cc1 0x4cc24f4b438492 0x7bc2cf41338972) (w 0x2d161b0824c8973 0x15d632886df0ae9 0x10125a3c2d711f5 0x2d2e2b18b49816a)) (q (w 0x2d360ee83790ae9 0x16fa5a7c28b05f9 0x1e325a6c5c5169a 0xb6429f478d855e) (w 0xc7c26087f716a3 0x2d561d382fc96a7 0x221a5abc2af05f9 0x132c4f24887863e)))))) (q (q (q (q (q (w 0x23fa5acc24d064a 0x91c4dd4b5b864a 0x2d7624786c49377 0x142c55089370499) (w 0x2d860ac854696bf 0x9a43fb89810605 0x2d8e12f899a9303 0xb643414b65848e)) (q (w 0x2d465a889e48d07 0x256a341c6831209 0xb5c4894b67898a 0x1b7e32886de9227) (w 0x12745b4c4b313c9 0xc0c180824f055a 0x5be0b784e496d7 0x277a5b6c37d06dd))) (q (q (w 0x2dbe13483b50166 0x2dc605b80af12d9 0x129c1da81571529 0x2dd613484b116e7) (w 0x2dde25382950f61 0x2af25bcc1510279 0x23e409e4abd8496 0x131442384a896f7)) (q (w 0x2dfe16f824c96fb 0x17442e682df13d9 0x1a5e34b853493db 0xeba5c0c34f0741) (w 0x21aa5c1c25f06ce 0x1fac10a486b8f32 0x2c762158b1c970b 0x1e2a5c3c54b15c5)))) (q (q (q (w 0x31c0fb4b898122 0x2e3624789c09717 0x2e3e1b1825f075d 0x266a599c7f91665) (w 0x2a844cd4b918512 0x1fe2550c2470512 0x2e4e240847f07c6 0x17425cac23d0b65)) (q (w 0x160c2e74b978b06 0x1ae633786b89733 0x7da5cdc5fd0429 0xb8c29f4b9d8c7e) (w 0x31c32a4b9f849a 0x2e8e18e89109743 0x2e525d2c23f1091 0x10b446f4ba78982))) (q (q (w 0x2eae0c385ce9753 0x16b42c9c3870b25 0x15cc2b88500975b 0x2ec607483f2975f) (w 0x225d9c48d0f61 0x193a5dac0210166 0x123427a4bb787a6 0x2eee11185c49773)) (q (w 0x12ee25d84bd0a01 0x2ef6220843d0499 0x2de2419c3331065 0x2d42b14b79803a) (w 0xe1c1be8b4a977f 0x2d2e125899b070a 0x10544b94bc187d2 0xe1c1be855e92e7))))) (q (q (q (q (w 0x17425e2c48d1787 0xae45894bc783c6 0x23d61c288f49627 0x2f2620380b70801) (w 0x2442118c2310ba1 0x2be25e5c3e115ca 0xdf44fb4af989ee 0x2f3649a83e693ef)) (q (w 0x29fa5e7c38707cd 0xcac23f46df8dbe 0x2640ad895e94ff 0x1e842504095812a) (w 0xa644b5415b8b46 0x28ba4afc09d02c2 0x932517ca7d091a 0x9841264bd1852a))) (q (q (w 0x1aa25eac7fb17a7 0xedc1278bd7826e 0x206407b80f3015e 0x1f141ff88a50576) (w 0x71c4538737090a 0x1edc27b893697b3 0x18ec2fa88bb09be 0x30c00d81f51102)) (q (w 0x3bc004826b1216 0xa740e38bd90e36 0x1cf410283ff0576 0x1f1445282ad15b2) (w 0x229c39b84851032 0x24de06186f89103 0x2443c890b0dde 0x157c0de80b50ad2)))) (q (q (q (w 0x123c440873b0ace 0xffc15d88a7092a 0xab456c873d040a 0x220640c87c5114a) (w 0xe1c2d185ff0ac5 0x12bc3db84930966 0x2447c801b0962 0x25b45b882690186)) (q (w 0x1cf410288810e6a 0xab415d83ff15b2 0x229440c85d7114e 0x235a440c3b90f8a) (w 0xb7c278873902ca 0x93424984b3063e 0x1f3425884af0e1a 0x7403d836306b2))) (q (q (w 0x12400489970036 0x1fdc134830500d6 0x1f14452881916e2 0x13ac3e68b7e91af) (w 0x69c3e348f9927e 0x934386831f0e72 0xc143e6806b00f6 0x124447c87371326)) (q (w 0x242c1ac88d706c6 0x206445287c504d6 0x1544454873e96e3 0x175c36986db11da) (w 0x2f6e08b871a97b3 0x23e439b883f17b1 0x1cd4248862d034e 0xb7c46b8b710e72))))))) (q (q (q (q (q (q (w 0x934203870d063e 0xc1c3e6877f00f6 0xd6439d8993060a 0x242c1da834506c6) (w 0x1f14452881904d6 0x86410a4b718e66 0x2f665ec85d30bfa 0x2cfa5eec07d0601)) (q (w 0x224259fc3b711fa 0x22462b185c5037a 0x28ce2788a3309ee 0x238c37a864110ad) (w 0x88c519873717bf 0x1cfc38d8009009e 0x2afc07180af1322 0x10341c2838b101a))) (q (q (w 0x1ce42eb84010816 0x1f141268359167e 0x1012519c819114a 0xbe41d7877f1102) (w 0xd6439988a51466 0xcb43e28819049a 0x28ce4528321064e 0x100c5f0c0af0011)) (q (w 0x2f961c5891e97c7 0x17d43d184630d45 0x1cf425a85d7090a 0x102c03c8be088c7) (w 0x28cc45287c50602 0x2f9e40c89910762 0x9345f383850801 0x10043e24be78f8a)))) (q (q (q (w 0x24ae111892a97d3 0x9ac485801b05fd 0x2f7e1118bde97d7 0x27825f6c0e30bae) (w 0x158c11182150ad2 0x12440b28009016a 0x1cdc51684f111e6 0x1c6c20580e317da)) (q (w 0x2fa42068abf05c6 0x175c458873f17ce 0x2fac39c87f70f8a 0x23fc40c88a51466) (w 0x278651988a51032 0x1ad42e888591471 0x22f4270873f0432 0x1c6c27b816d1256))) (q (q (w 0x38c1fd80f105d2 0x1e418048bd868a 0xbfa495ca33114a 0x1f1251cc26b00f6) (w 0x12cc2a14be78816 0x20fc0cb849d033a 0x191c2b387ff0f4e 0x136c0b68857091e)) (q (w 0x1bd432545438e6a 0x158c10a85690c82 0x192e278849102ca 0xb8c2a187370a2a) (w 0x88c2008385049a 0x2d407783b10e36 0x1cfc5f380e3015e 0x93c12f806b1162))))) (q (q (q (q (w 0xd944f082fd0602 0x22943fb87330f8a 0x2228ac8191466 0x206451c85151256) (w 0xc0a28aca33114a 0xec22a1c26b00f6 0x1ccc495c0af1102 0x28cc2a1800906ca)) (q (w 0x1f1428a82bb1032 0x203420249e1914a 0x2fae09b81f69473 0x1ab40fd8bed8c7e) (w 0x2dae3418b6b0b5e 0xe141c583b10186 0x93449e883f080a 0x1cd4453848f055a))) (q (q (w 0x97c4f08a3904d2 0x150c00483650606 0x229428a82bb1466 0x24324f0c7c51032) (w 0x4a42ca4bef855a 0x12bc249813d0ac6 0x1b9443c4bf1894e 0x229c5578bee97e7)) (q (w 0xedc15683af015e 0x241b289e105f6 0xaec40c8a330a86 0x2fbe45287c50a2a) (w 0x2fbc51c81b91091 0xbec1d783b7015e 0x150c004836513c2 0x145415d8a331032)))) (q (q (q (w 0x7da4f0c8a50f8a 0x120c09784e5118a 0x1cea5f7cb77095e 0x123c4388bf58ace) (w 0x1ac0b68bef0e6a 0x1cdc14e8a330606 0xedc06189e1114e 0xab440c83af15b2)) (q (w 0x21c63e288a50a2a 0x150c43880b10011 0xedc15d8a33040a 0x20641d78ad90e7a) (w 0x1f144528515055a 0x229412f83af052a 0x21f445a48719032 0x2b6439e48b59186))) (q (q (w 0x2fbe25984b50536 0xd945fbc5430011 0xaec519881910e2 0x21c628a88a50f8a) (w 0x220640c8881075d 0x2204135892b0011 0x20341ac892b880a 0x1ccc40c8871049a)) (q (w 0x1f1428a82bb055a 0x118c39d4871914a 0x2d41d8856715b2 0xd9439f84f9015e) (w 0x1ad4375888c88c7 0x118c49e883f12ba 0x1cd42478009049a 0x93c134826b04be)))))) (q (q (q (q (q (w 0xab414e87331032 0x1cfc45287c50576 0x1cdc4f0873910e2 0x2fd25fcc515114e) (w 0x2b64058873d10a6 0xd941d783b70772 0xd8c49e89c097f7 0x1cf41e988530e76)) (q (w 0x2fec5fb493d8e7e 0x28cc40c8495091e 0x1f1415d82ad053a 0x14544538737114a) (w 0x21c439f89e10e72 0xa545f84bf797f2 0x2ddc2498b4b1782 0x2dbc1db8ad90162))) (q (q (w 0x20642a1800906ca 0x1cd25a5c7c5114a 0x21c45fc8b4b17ee 0x229c15682bb13c2) (w 0x1f144528a330a2a 0x1e4618d87908a2b 0x2b64438caaf0d05 0x229417e8819075e)) (q (w 0x20644cb8be293c3 0x1012519c7c5114a 0x27843bf8a331102 0x1f1410287910e72) (w 0x1cfc28a870d0e66 0xedc1dc84950e6e 0x20641d78ad90e7a 0x1dfc02484028f23)))) (q (q (q (w 0x278615d82fd060a 0xebc3e288a50f22 0x1dfc51947919032 0x1e4415682fd13c2) (w 0x229440c83af076e 0x207c47147918f8a 0x23f45ee481f8636 0x9ac28a83ab17d2)) (q (w 0xeae45288190f22 0xeac1d880af0815 0x1e4413587c50012 0x16aa1d5c819114a) (w 0x9ac0664a3395be 0x23cc47e8819114a 0x2064452879117ce 0xeac41c83ab000e))) (q (q (w 0x24f21d5c7c5114a 0x2dac24a8739123e 0xe2c1d8883f0186 0x1cdc1fe83850e16) (w 0xbe414e8495091e 0x97c156824d05f6 0x20643c887c50756 0x1a0a1fec733114a)) (q (w 0x118c1d8873915b2 0x1ccc1fe8405015e 0x93c24a848f0e6e 0x2412f82ad05f2) (w 0x9ac3e283ab0576 0xeae45288190f22 0x247a1fec1c70aa5 0x14ba231c91515ea))))) (q (q (q (q (w 0x17d425a855110c6 0xbf23c8c5d70e7a 0x18b43e34863864a 0x12cc0ce849d0d5a) (w 0x1ac17189670a8a 0xac44798301080e 0x97c00487d1049a 0x1cdc24a824f04d6)) (q (w 0xd8c41f835906ca 0x229440c87c50756 0x2443887b2927b 0xbf415682bb16b2) (w 0x221c45287c51032 0xd9424a88a5127a 0x20643e283ab06b2 0x93456c8ae890e3))) (q (q (w 0x2b7e00d8b70927b 0x1c6c1118421103d 0x2dc4004811901e2 0x101c23183b90752) (w 0x24f412382ad05ba 0x1c3439988a50bae 0xd641b2873f0a2a 0x1ce440c87c506c6)) (q (w 0x229415682fc903f 0x2c6c4ae493d8f8a 0x175c29786c70d62 0x1454386831b114a) (w 0x2257ac4f90e66 0x2fbc00a82fd0576 0x93456c83b515ea 0x1254452881f127a)))) (q (q (q (w 0xc6c3c8835906ca 0x13e439985150e1a 0x21c439c87370e7e 0x1f141b1873b107e) (w 0x207e1d583451032 0x207c12f83a708c5 0x1ce418d84f90f22 0xd6439d883f10e2)) (q (w 0x1cdc1d5834506c6 0x1ccc3e288a51032 0x1cfc24a85150e1a 0x1e4616f8b388757) (w 0x9ac12f8009049a 0x229c45284eb1032 0x21445ad824c903f 0x61440f893f05be))) (q (q (w 0xd6424884eb09ea 0x229440c836506c6 0xeba438c8a70f8a 0x24f63d7893f0efe) (w 0x124427b82231121 0x2cb402784f509e2 0xb74057824d0012 0x10344cb85d7167e)) (q (w 0x1c6c453840b01c6 0x206449e825f157e 0x22463e288a50f5e 0x934580864b09d5) (w 0x2d41d883850446 0x22444798009015e 0x24f412f8abf0e36 0x1ebc4cb840b01c6))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc1d588a710e2 0x1ccc3e288a51032 0x97c45843ab892a 0x12c004464b927a) (w 0x207c47c83050036 0xd8c1ac849109ea 0x2064453864b06ca 0x1b42325c7c5114a)) (q (w 0x13ec27e81d7029a 0x155c0468471113e 0x1f8436384e10aa2 0x188c461887d0c0a) (w 0x1f1c0b686250c56 0x1c6c39c8117034e 0x103421c8279064a 0x1243fd8407049a))) (q (q (w 0xc1c0358adf0012 0x22942eb82fd060a 0x1cdc28a870d0e66 0x1cec1ac8365068a) (w 0x20643e28363107e 0x75e24a83ab0c96 0x7da368c4f70a65 0x7ec40fc55110d2)) (q (w 0x21a62d585b30ad2 0xb7c39c81a717b1 0xd1445e83070fa2 0x101c0b6804301c6) (w 0x1cec39b85150e1a 0x12543258363107e 0x20341b2826b0012 0x75c12f824d0756)))) (q (q (q (w 0x1f1440c8359114a 0x15a40b688ce83af 0x69c29984f70b9a 0x1f1a3e8c5d70636) (w 0x1ecc0358849033a 0x1f4439c83250606 0x97c45a86250d92 0xffc1fc824d0012)) (q (w 0x75c14e82ad0576 0xd8c1ac873b107e 0x229440c834506ca 0x1f1428a870d0e66) (w 0x12541d5864b0e6e 0xffe5f083b083af 0x206441c892b0801 0x20d2325c7c5114a))) (q (q (w 0xc9448083030036 0x203432546c984be 0x1ccc45288190d92 0x75c1d587c50a2a) (w 0x75c32587328d93 0x2fbc46a86948fa3 0xee43bf829708e2 0x97c38d83af022e)) (q (w 0x103440684350872 0x1b2439c831b0fa2 0x1f1445288190bae 0xeac28a870d0e66) (w 0xa544fa411783ae 0x277c325880d0efe 0x1cd413485150e66 0x1f1440c88a5022e))))) (q (q (q (q (w 0x9345358b7683af 0x229c156849315b2 0x229408b873504d2 0x1f1440c835906c6) (w 0x235c3bf84068757 0x229440c83ab0fee 0x1f1408b87350e66 0x1b1c368447183ae)) (q (w 0x664249862309e2 0x188e39c8b15034e 0xa945ad8291025e 0x1fec004824d0096) (w 0x235c56f830700d6 0x1ccc2eb87f7060a 0x1cd413485150e1a 0xd8c1b288a5022e))) (q (q (w 0x1f1440c81d706b2 0x9345da8a9a8c97 0x229c15682bb0926 0xd6423883b50c96) (w 0x9a43e281d706c6 0x206445281170e6a 0xebc5da83b483af 0x1bbc1028b9c88e3)) (q (w 0x1cf42fa80c30b3a 0xee41d58ad912da 0x12c4259812f08e2 0x175c39d8493094e) (w 0x206408b873504d2 0xaec15688a703ae 0x2fca1d5c8a50f8a 0x7dc2b188050ad2)))) (q (q (q (w 0x12bc004812f0162 0x1edc10282950036 0x30c39e8385049a 0x25b44408ad9080a) (w 0xaec1d583630ef2 0x9a439987c5055a 0x206445281170e6a 0x241b284028757)) (q (w 0x1f14238801d0efe 0x206413483050fee 0x1cd41d588d7114a 0x22325c733022e) (w 0x124c49e8adf06ca 0x9a4182864b0962 0x1cd446b88eb114a 0x1f141d58733022e))) (q (q (w 0x2afc229464b9032 0x13c4203835905c6 0xa942588493127a 0x235c47587f703ae) (w 0x192c02587c50e66 0x206413483ab060a 0x75e45281170e6a 0x9345ad82910c45)) (q (w 0x1fdc183840705ba 0x23ac134830500d6 0x235c28a870d0bae 0x192c02587c50e66) (w 0x206413483ab060a 0x4bc45281170e6a 0x27844ef41d783ae 0x9a432581d706b2)))))) (q (q (q (q (q (w 0x229440c81170e6a 0x4bc44141178f8a 0x75e25384b10966 0xeae0fb85f90945) (w 0x114e476816d0f81 0x2c1219fc2d5067d 0x1456205840706fe 0x157c2fcc1e50395)) (q (w 0x13fc2e046238ace 0x1b261b185668c97 0xd8c2af81e50acd 0x1f040e585668f83) (w 0x240c48647c186c6 0x12c40ab813c8f8b 0x190c10a47d1894e 0x242c1be83b49033))) (q (q (w 0x24043e2426b84d6 0x190c10848718762 0x13d459084ea8c87 0x224614a84ae9103) (w 0x145244fc2690961 0x22961828301050e 0x1f42453c2650499 0xb8c22548b584d2)) (q (w 0x154245ec5d10b9e 0x216c2aa48cf890a 0x235e0e3855491ab 0x228212dcb4104b5) (w 0x21f42aa47a18f42 0x2436316819491f3 0x12ba495c1c703e5 0x190c0cd493d84d2)))) (q (q (q (w 0x265e1dc8a8e8c87 0x7e00e801f0961 0xedc1d882650f89 0x226e0e3889a8f8b) (w 0x1d724f0c37f06d9 0x98c46449f5826e 0x9341ae8a389193 0x27941458302951f)) (q (w 0x28ac51c4adf864a 0x2592515c2490862 0x8741084965860e 0x10f44004a39837e) (w 0x9844484af58902 0x1fd45d18b929123 0x2c6e13087f8960b 0x11f459fcba308fd))) (q (q (w 0xa2c13b4b41822e 0x2d6e14482769697 0x15e02b805910ed 0x14fa5b5c4850aa5) (w 0x2f442d64b718996 0x2e432d8b9d8fa6 0x2f062bd85610abe 0x2f4628889eb0b9d)) (q (w 0x2f4432d8bc31781 0x15ec2b0855f0172 0x157c05c8b9c9783 0x13d25cecbc30ac2) (w 0x9ca5e8c4ed05b2 0xc59c87d1074e 0x143426a817317b3 0x4ac094824705be))))) (q (q (q (q (w 0x2f8e05c8bd10396 0x2f8c27582b702e5 0x72c3e9812b0b5a 0x157c05c8b9d17a2) (w 0x1c43864b9d8ac2 0x14d25f3c72d17c7 0xacc4784be98622 0x2fbe28784ec91e3)) (q (w 0xb0400182730fa1 0x2e45ce865a97e3 0x14ba32dc5610abe 0x17944bb4b9d8bba) (w 0x234646885d892ef 0x15042a382df0a45 0x2fce24684b08a47 0x16425fbc24f0961))) (q (q (w 0x2bf42e648db91b6 0x163e46d858e95fb 0x1ba246dc9290a8d 0xbca374c1190636) (w 0x142c2a04bf98cd2 0x17cc350848897f7 0x2ffe15182f097fb 0x4b2473c36711cd)) (q (w 0x1142600c2070412 0x173a601c47d125a 0xb840344c058af6 0x1482170c0930136) (w 0x15a45014c0785c6 0x91c12484509407 0x1cda605c9351813 0x301c2e84c0d89f2)))) (q (q (q (w 0xcdc1264c078b9e 0x61409643318662 0x1fe4406844a981f 0x30461c58a5f05ba) (w 0x22609c1590a81 0x11b260ac07900f6 0x1c2c23d4c17861a 0x7842b04c199786)) (q (w 0x12d429841e983d2 0x30762638acc9837 0x2ae260fc3b71005 0x90a610c2491252) (w 0x22ba611c15302a2 0x174a525c50b1496 0x1502608c5cf1822 0x6c453b4c258982))) (q (q (w 0x8b46084c278a32 0x16b2613c519184e 0x304a614c589040e 0x13344a185b30b8e) (w 0x2d862668b609827 0x2a942d64c2b8efe 0x1334609877f1856 0x304e494847a954b)) (q (w 0x173a615c4cd15e1 0x81c2d74c2d8a16 0x30ac0968589185f 0x2a162d28a849863) (w 0x93428b82290b9d 0x16940968a85070a 0x2a1661884cd0996 0x2a146148aa50259))))))) (q (q (q (q (q (q (w 0x30a60da8546954b 0x161c619c2090b59 0x6d42a08517049a 0x30c40968c29051e) (w 0x79c2d64c29950a 0x2a9461485890ba2 0xcb40914a85950a 0x2a96130899a8247)) (q (w 0xfd2614c2a30e61 0xce41264c318546 0x48e1948122986b 0x9d261bc66b0939) (w 0x30e61b78a69000a 0x258e2ee84f912c5 0x173261dc48d0cb5 0x5b42704c3d886a))) (q (q (w 0x31062098730987f 0x1e52621c1150e35 0x2202622c2950512 0x15fc623c1cb000e) (w 0x3126246855f0ace 0x1c225eccbd90011 0xd145ec83690fce 0x1cbc24683b91892)) (q (w 0x144439f85dd05be 0x2f1412682af14fa 0x2f141268ad30e72 0x9b4134824f091a) (w 0x26bc096470984c2 0x312e246857f17b3 0xaf453e848d0f21 0x1e445e08a2e8f23)))) (q (q (q (w 0x26dc05c8009057a 0x12343848c4b0ac2 0xabc5a2470984da 0x6140b88a7d0012) (w 0x1c26130826d0e12 0xaf412683610011 0x123438484f517a2 0x3122384c26104da)) (q (w 0x157c2be824d055e 0x1c26130848d0e12 0xfcc1de83c5165d 0x19d4340839f07e2) (w 0x1c6c20b85bf0dea 0x2dc39887e7021a 0xef61a2872f06d2 0xef21e2cb390011))) (q (q (w 0x1b142b4859503d6 0x27041e28369015a 0xb9c16f85110e7e 0x29f42f084f705c6) (w 0xb1c56982af0e72 0xbac24684db0496 0x44408341eb8e7a 0x1a3c34c846b0e36)) (q (w 0xe7c33f86750bfa 0x237c39984130782 0xb9e39f8a2f0bb6 0xef638d82190219) (w 0x262c3f680e90422 0x142c39c85e112fa 0x594027804505ce 0x2415e8a7d09ea))))) (q (q (q (q (w 0xe0c1b087310fce 0x1c2c397834506ba 0x123449d81bd178a 0xf162468c4685cf) (w 0x12cc34c886d0b39 0x60c0868ac30e36 0x6f40b989db024e 0x2df409646758bb6)) (q (w 0x1ccc1e0867517de 0x1c6a33ac2bd11be 0x27c40c58189021a 0x1e4639f84f70a4a) (w 0x49c436c4d91585 0x19d43c8882302e6 0xbe415e8009016a 0x1cfc2ed83c5053a))) (q (q (w 0xe3c2c087310fce 0x157c3d785690b0a 0x1c2c5e2893b05ce 0x1c2439e81eb049a) (w 0x9a413682610e5e 0x5ca0f5c24f091a 0x92c4e042e780a6 0x1f1454e82c10ba6)) (q (w 0x604561828b04e6 0x2d405882e7024e 0x7ac24680050172 0x72a33ac05309d2) (w 0x19944e086c50b06 0x2413782c10496 0x12340f580530cea 0x157c2c281ca8ccb)))) (q (q (q (w 0x1994159824d06ba 0x123433a800904ce 0x141b5466580a6 0xd9c004467584e6) (w 0xacc33a470984de 0xda40044791849a 0x1e441238267139e 0x19942b3893b0e12)) (q (w 0x7ac24684e900a6 0xda415f80088ccb 0x1c0e549db9562 0xb045a480089563) (w 0x27040f285c71562 0x99c4ed855f0ace 0x13b40f5824904ca 0x2ac6246866517a2))) (q (q (w 0x2d405887c504e5 0x2fbc26c47c5800a 0x9bc09d89b5024e 0x16142c087c50012) (w 0x7ac15f835d0abe 0x2ac4126893b09da 0x4ee246866517a2 0x16fc2e084170779)) (q (w 0xe3c2ed87990dea 0x2a042af873f0ad2 0x11c028827306b6 0x1cc4160845d0006) (w 0x2ac4126870b0276 0x19942768bd109ee 0x1cf40f5872d091a 0x157c2c283c4808f)))))) (q (q (q (q (q (w 0x4ee246893b06b6 0x15821c7c12910d9 0x14441c785950396 0x9cc09d824d0a1a) (w 0x29f40f58003000e 0x29f209dc48d008e 0xe3e24684f51642 0x25a09dc0470276)) (q (w 0x66c0ca8be7033a 0xc442a38738877b 0x25c3868be305ea 0x19960a88ac2878b) (w 0xef4315866f078a 0x1cb41278899008a 0xa1c02384f502ca 0x7ac401828d0516))) (q (q (w 0x4ec54d812f04ca 0x11e023838f091a 0x29f427a818517b1 0x91c144826713b6) (w 0x15fc2be81eb091a 0x1324607413b808e 0x1e444da8bd114fa 0x1234384813b049a)) (q (w 0x11c2bf857d03d6 0x99e62480468277 0x1df438d8a430ce1 0x2d40558733021a) (w 0x93c1398009134e 0x72a055c1bd0e5a 0x5cc0c080ab000a 0xb6c39889e30e72)))) (q (q (q (w 0xacc16a82d705b2 0x9345e88267053a 0x11c2bf857d03d6 0x2b0a055c48d0ace) (w 0x131c5ec848d024e 0x15fc09d80ab0512 0x2ae39f8047091a 0x30ea086c0b90395)) (q (w 0x2f02055c0470156 0x15fc0e5413b891a 0x11c09d80ab000e 0x99e023848d0cb6) (w 0x5541e287e50779 0x114096885102a2 0x4bc3968165030a 0x93413289da830b))) (q (q (w 0xc0f584f517a2 0x159c023813b0156 0xa3624682671276 0x61412389dd022d) (w 0x93c5178a2d10a2 0x14c53e889903d6 0x5c409684c90952 0x15fc09d80ab051a)) (q (w 0x123402382670ac2 0x93442489ae830b 0x12a40a881850a1a 0x5c453e812d0992) (w 0x24ec2bf828d00a6 0x4ec05582670ac2 0x932023c48d008e 0x1f42055c50d0986))))) (q (q (q (q (w 0x5c6023848d0006 0x4ac0b941859642 0x143e841eb82e2 0x11c1c0836b04cf) (w 0x9341598471091a 0x24ec2ca84c70b4a 0x29f40b8810d0ac2 0x12c40f585b5030a)) (q (w 0xa360238795091a 0x174a133c2670395 0x1f0c34383f1081a 0x29f414e87390bc2) (w 0x1cf41a28181030a 0x1cfc2bd83670fce 0xda43988561051a 0x7ac09682670ace))) (q (q (w 0x1e5424684b102ae 0x309c2a242b3808e 0x189c3c78a2285b7 0x25c38681a7032a) (w 0xa4414c8009003e 0x1ce426c82b30bc2 0x1cfc2bd873d05b6 0x15842b38569051a)) (q (w 0x4b40bf818304ce 0x5940b8818503d6 0x12c40ab812f0966 0x25e0238795091a) (w 0x17cc1e686e10aed 0x1f2c2d1859f0342 0x201442686e50a62 0x4bc10281f30c76)))) (q (q (q (w 0x15840de85e10962 0x1ce409681d10b06 0x4ec28585130e7a 0x55c259854b0b6a) (w 0x13dc02387950962 0x5c6246809709da 0x1584246804704cd 0x55c26c82490b2a)) (q (w 0x4ac02387950962 0x13b40b88bd10a4a 0x196a0c2c48d012e 0x1e54263824d0afa) (w 0x123404b8bd1008e 0x31c0eb4185830a 0x237c39983c1040a 0xd6c1ae872f17e2))) (q (q (w 0x2f142c285db0abe 0x2ac39e812d0e16 0x61426084c317de 0x12c40ab81710e7e) (w 0x13d45e880470f2a 0x11e246809709da 0x24ca04bc4c70499 0xc02015c02d0056)) (q (w 0x16cc39e402d8572 0x1c1a0b8c3b90782 0x13620c2c4850f52 0xf0c3b141d78522) (w 0x92c1a041eb878e 0x1b1c29742678492 0xebc145899e851b 0x8ac113812c8567)))))))) (q (q (q (q (q (q (q (w 0xb6e0d8812c844f 0xcec5f3438f836a 0x2c42fc43bd8652 0x2f0c1ad83b10abe) (w 0x81c09643c59276 0x1616023873a8aef 0x1e022cac24715bd 0x148a2fcc247058a)) (q (w 0xa2c2d94709899a 0x14442e94763875e 0x1ea60b284f08f23 0x1f1623f83d71001) (w 0x6ea402c9090901 0x932436c9290662 0xe2c23e49af8b1a 0x241a4dac3e10b5e))) (q (q (w 0x1dfc60885d105be 0xf6c47a4907851e 0x14ee0c3853a93b7 0x27324eec3a913ed) (w 0x177447649cd8b02 0x27de2ed8b3c91db 0x2e02471c5dd11c5 0x1174333445b88b6)) (q (w 0x290e22b8ada8ccf 0x2a82558c28f156d 0x179460b4aa1851e 0x1d8e1ef8762956f) (w 0x290241bc24b106d 0x17745ef4a418bca 0x1c26093870895a7 0x25223d6c5e10f59)))) (q (q (q (w 0x117435b49498bb6 0x1bce12386f28d6f 0x2024cac5e51329 0x34203fc07f0006) (w 0x12da040c0cf000a 0x177c52140cf8bca 0x115e22b8a3481a3 0x2ada25bc3df1669)) (q (w 0x17845334a3588b2 0x265622c89949487 0x1a424a7c45d129d 0x177422946918bbe) (w 0x299e2f08a8c88a7 0x26ca546c40d0809 0x127a4d9c795091a 0xae44524ab7890a))) (q (q (w 0x2b7e15189f095b7 0x1362590c2550941 0x1c32597c4a91536 0xc4459ec7330242) (w 0xd0423d4b45861a 0x2d26124824b06fe 0xb9e27682e709d5 0x14c2037c06f0119)) (q (w 0x16b439e46358c6a 0x27da5bec4b3096a 0xaf42f44b818446 0x21343684bd98006) (w 0x2fbe15184e497bf 0x1c6a5f8c5690ac9 0x163c5844c178236 0x1104484458f8a32))))) (q (q (q (q (w 0x196032818c984f 0x2d3a0c6c38b08c5 0x167a26ac4d50522 0x2f402b4b4f896a) (w 0x40608080ff0176 0x23ea623c3631321 0x23ee1d883b70512 0x31262c383850b5d)) (q (w 0x312e148828f0b65 0x2a32626c1a70e19 0x1c0c4fb4a8d868a 0x280c2e147038bb6) (w 0x1e6434386f507e6 0x95439649f78f86 0x1cec02387369407 0x16b42c985b2989f))) (q (q (w 0x220a2c9c2090992 0x220e10283c7018e 0x15da628c1c703e9 0x85a2bbc5ad1866) (w 0x1004071834511aa 0x4dc3a248d5880e 0x16b42e485408e8b 0x16cc48385469867)) (q (w 0x31560da84cd18a7 0x315e28b8c110a89 0x93262cc587049a 0x173c2e885171892) (w 0x312662984cb18b2 0x314e2e785390b59 0x312262cc7890331 0x1b642a94c5398a6)))) (q (q (q (w 0x1b660e38485187e 0x65262dc4c11585 0x4b236bc5530dae 0x31546298c5d8b12) (w 0x4b2624cc490362 0x3124629c229045a 0x317e2bd85ac98ab 0x31863a182a30ea1)) (q (w 0x31540da84cd1865 0x1fe423e4c339892 0x30fc46281f29893 0x14640964c55826e) (w 0x30cc103820918c7 0x71c2428c5498cb 0xb341ba8a3a98ab 0x154c13f8149097e))) (q (q (w 0x127c25184e50aae 0x12140b68c55032a 0x18ec45d87a70ffe 0x71c0f9863710fa) (w 0x169c5844a3b826e 0x8b40d88c330a82 0x1922a0cc65150a 0x4dc48e406582ea)) (q (w 0x247606183b082eb 0x19a584c5e30f39 0x10e08781090086 0x1c6a033c5e30f3d) (w 0x1174396410981d2 0xf4c2f184669867 0x65c3f282f298cb 0x13dc14e84e28fcb)))))) (q (q (q (q (q (w 0x243648685d898cf 0x21c2634c32d0a8d 0xa543bc487186c6 0xa3c3bc4c6b8516) (w 0x17743834c6d850e 0x31c60fd824298df 0x2bc2639c1c503f1 0xd3c46b4af18992)) (q (w 0x2b262b48ac891af 0x6643e381370ecd 0x31de27c8c3e98eb 0xbd263cc0b10761) (w 0x2e141fa4c7b84aa 0x31f608f8480970b 0x197263fc4190ca1 0x25ea640c41d0832))) (q (q (w 0x107463f497b879e 0x15ac2b98bfc98ff 0x80c0ff85f29907 0x321609b849e83ff) (w 0x11b242ac07b10a9 0xae45e44c878826 0x322e15d8bb49913 0xc02646c2b91325)) (q (w 0x2672647c0790576 0x13042d6499d8572 0x2e6e5cd85d89923 0x1434649c2af09e1) (w 0x200c15c87e6992b 0x32661958480992f 0xfd202bc0570115 0x2882045c5c509ba)))) (q (q (q (w 0x24a226ec3450ad2 0xc743794a219436 0x2c761258b1c9937 0x321a617c57f185d) (w 0x932643c5dd0636 0x200423d4c9d8f22 0x328620a8bb0993f 0x328e23e890708fd)) (q (w 0x1f9a1bac3750af1 0x236a652c117085a 0xf8423e4ca78996 0x15ec2e84ca9955a) (w 0x32b610f85ec9957 0x30fa657c4150f39 0x9fc25f4cb18906 0x93225fc49f0946))) (q (q (w 0x15144248cb385c6 0x32de4af8548996b 0x7ca634c1b918d1 0x2442101c2030262) (w 0x32645a08cb98856 0x122c24f4c998242 0x32f61e784669977 0x234265fc20503ed)) (q (w 0x122c25148d182da 0x1f8a660c6a1001e 0x24442404cc39222 0x10f42208801198b) (w 0x12042208910998f 0x18642434cc988fe 0xdd42ab4ccb8bda 0x186437084870aa6))))) (q (q (q (q (w 0x7ca1bac5ed0be6 0x13242bb46e1840a 0x1742667cc53199b 0x142c2a24cd18b02) (w 0x29fe0908a7e99a7 0x151a65ac3851969 0xa8c5c24cd58652 0x226402788a499af)) (q (w 0xae4440889989ea 0x5fc0c384f099b3 0x151c28d8ad499b7 0xccc61a4ad58a8a) (w 0x30d60b682108667 0x317c655829514bd 0xce44694cdd902e 0x86420685d099bf))) (q (q (w 0x1b0e361850899c3 0xce626183390a8d 0x2982671c589180d 0x133c1264a6199be) (w 0x3396625847a99bf 0x11f2673c2a31181 0xcdc3fc4ce99222 0x10f44948cc899d7)) (q (w 0x5b440c87c699db 0x33be12784ae9033 0x196a678c2551119 0x15522adc55b0aba) (w 0x17743b0455d9592 0xe1414a83e499e7 0x287a1f2c5af0b5a 0x6dc2a34a1f8826)))) (q (q (q (w 0x1b120dbc32d099a 0x14446494cf58af6 0x33de58f84ea9927 0x2022366c6cd0a69) (w 0x1a5c51a4809826e 0x310439f4697861a 0x107c20d865c9883 0x4dc62c84a08837)) (q (w 0x31660de89888943 0x33e63a080e90e39 0x5ea67dc4c10b65 0x5ee2df85c305a2) (w 0x1e7441282c907e9 0x4b2164c41112fa 0x1407a4cfd83ca 0x161c2d740f58006))) (q (q (w 0x32ee30c8cba99ff 0x7e2680c4c50a8d 0x71c4c4487390e6 0x341609b87349a07) (w 0x16ba65ec30b1979 0x4dc5904d078afe 0x71c1a785569643 0x158405c87d29a13)) (q (w 0x3b42f74d0b8abe 0x14ac0d64d0d81d6 0x34462bf85ac9a1f 0x2fda204c3450811) (w 0xd2443a4bf7825e 0x1fbe3f785be8693 0x5760ae817f0259 0x163a0bfc137156d))))))) (q (q (q (q (q (q (w 0x15043b84875845a 0x314a689c7730ede 0x8a46034d15836a 0x313439c4d178256) (w 0x34663168199189b 0x1dde2f285df0eed 0x6ea68dc16d0edd 0x1c320ddc1290256)) (q (w 0x23b439f4bdb97b6 0x1cfc229873891db 0x190e0b686429a3b 0x1c3268fc50b16cd) (w 0x45438e4d218232 0x349608a87269a47 0x414085838d0181 0x46c0d782428183))) (q (q (w 0xe361bd86de820b 0xb9a36fc12b10e9 0xc343cf48758a16 0x62c16084f29a4f) (w 0x412031c18300c6 0x2ddc1da41058456 0x62e16e84488307 0x2c920c1c2690305)) (q (w 0x322c3fb44f3857a 0x1ec40eb89df14de 0x2cbc1348b1516ee 0x1a3c1878bf883af) (w 0x277c1c08a6894df 0x9a41da4b2584d2 0x2eae5d58c0697f3 0xeda595c22d1655)))) (q (q (q (w 0x1eda545c3b11516 0x14745734c8b84d2 0x14762e885d30b22 0x26543cc85b70519) (w 0xa3618684b50f5a 0x49c0da84c50a45 0xc4c18b838c8b23 0x19c4a587ad0dca)) (q (w 0x2621c6c4b50f32 0x67412147ad8106 0x227625a889c95cf 0x260a366c4b50d99) (w 0x238c3ab4d2989f2 0x26414980329a57 0x117c63d42938126 0x2ffe22e8bfe88bf))) (q (q (w 0x1b7a63dc4551941 0x4a42c946df8a82 0x25ee22c897a8b27 0x321a60dc5e11835) (w 0x178c65e4c8788aa 0x22762f0889c9943 0x163a353c43b0d4d 0xdf45a4458f8256)) (q (w 0x329e1248ca69693 0x287a64ccc99022d 0x177c4a54a1f8bbe 0x4060898100997b) (w 0x32824bdc5e312f5 0x1174618445988b2 0x1a9e2c086a688bb 0x1a5a574c28f15d1))))) (q (q (q (q (w 0x177437846978bca 0x115622a8a1e8de3 0x26ba4b9c0e912e5 0x26be40685d1157a) (w 0x1cd250fc4f90ebd 0x69c3894a039406 0xf9a389c16d1a36 0x1caa618c48113a6)) (q (w 0x10a4494472b81d2 0x11fc3da8aa89943 0x12045c88c309a5b 0x1f2c3e48bfc9723) (w 0x117a3e5c4f918ee 0x24bc5c84bfd8622 0x114e18884529723 0x11fa569c0e915a5))) (q (q (w 0x2f6c3994d2f885a 0x127c008825a97b7 0x167c06e859c9a63 0x1b2c303878f011a) (w 0x12d41888be90da6 0x3762b6825a811b 0x15b62b884230b7d 0x1a041098a051761)) (q (w 0x31b424046078c82 0x267a502c3db1816 0x2fa61b188f71212 0x227c0c1815703ad) (w 0x69c2294183962a 0x114e1b1840083af 0x1c3439683111a39 0x34765f38737189a)))) (q (q (q (w 0x1c6c398841715a5 0x34ce39c8ad38e6e 0x93268ecd1d0e71 0x24b44534d35952e) (w 0x105c5c0492d876a 0x34de38589c09703 0x174a69cc7c70e6d 0x2343964d3b8ff2)) (q (w 0x1ce439e87350e1a 0x1c32046cbe7189a 0x1cc269ec71b0226 0x7ec5734d3f8212) (w 0x3506186845e95cf 0x2cc26a1c38b0ac5 0x13dc2ea4b3181e2 0x97c3fd824c8bab))) (q (q (w 0xd1420686929a8b 0xbda349c40b080e 0x158a24dc19b0936 0xee448e4d4786b6) (w 0x14e0298b36923b 0x163a59bc6e30499 0x163e43a88a30302 0xbf412382d91209)) (q (w 0x60443a4d499336 0x7945e348a39146 0x352e44382fc978f 0x2de05a80b70acd) (w 0x353639b845d0e59 0xd226a7c70b0891 0xcb4647434986a2 0x35461ae8800991f)))))) (q (q (q (q (q (w 0x93423189ab1821 0x2442231c1171826 0x30cc3984d53855a 0x28062178a009867) (w 0x264a6aac1031281 0x31343dc4d57855a 0x175c39c87370e7e 0x45c40089928f73)) (q (w 0x9ac1b7890a9ab3 0x14444eb426b800a 0x200417e490b848e 0x351e2c08d469ab7) (w 0x27026aec04d0605 0x356a6afc801134e 0x356e08b835b075a 0x2b4e08b811f15a5))) (q (q (w 0x20041d68d5d1ab5 0x26926adc11706b6 0x1fe423d4d5d8afa 0xd6c4724d61822e) (w 0x1ce26b1c31d1002 0x359639a873b10a6 0x329441c88c713dd 0x1f9c08b8803163a)) (q (w 0xd144d04ca5800e 0x26b4467859d049e 0x1bec3c287010f1e 0x12d424285d70dea) (w 0x246e48d84009343 0xea44848b0114c9 0x14726b3c117085a 0x2934290812b0312)))) (q (q (q (w 0x45c216895506b2 0x26864d08a428a3b 0x257215ac2b50801 0x1b1c3588d69907e) (w 0x35ae2eb84f90a5e 0x10043808345119d 0x35ac297829d0d8e 0x13e42eb84b50ad6)) (q (w 0x1e5a6b5c73b0e6e 0x1cf42b588cf10fe 0x21fe08b83b907ba 0x233a4d0c56b1341) (w 0x1f762eb85bf0fba 0x2cd231ac5d70c69 0x20046b04d6d87b6 0x1e8a6b0c1171646))) (q (q (w 0x2f7c27846598cb2 0x62445989408f47 0x22ce2168a650256 0x29944598b130a41) (w 0x148608b8b1d085a 0x22ce12582d91551 0x2aba589cae90681 0x11fc58b88f5192e)) (q (w 0x45c19486f30fb6 0xf6c59b4aaf8fce 0x2f7e19483dd07ae 0x356e1d78d5b0011) (w 0x97c48282e30d19 0x2e242a2468d9a92 0x35be64a83011713 0xae4341829516a1))))) (q (q (q (q (w 0xa2c13a4d71962e 0xaec47984069ae7 0x35de5b780089aeb 0x28fe1b183a7147d) (w 0x100215ac2b512a9 0x29926bcc955057e 0x35ee1ee890905be 0x277a6bec3591001)) (q (w 0x38c4444d7f86b6 0x6742a282d90806 0x1bbc31685fd0f8e 0x2f9c0b684b30b3a) (w 0xee409085d71586 0x269c39e856b08f6 0x164408b847f1006 0x24240e3887b068a))) (q (q (w 0x168437287010e6e 0x175c102873f0ad6 0xee440189a70e7a 0x1cec55e811708f6) (w 0x45c4d3847b1212 0x1c6a2cec4931006 0x2407788898446 0x28fc1378903056a)) (q (w 0x170448483db0f62 0x8142d086e71022 0x13e41dc8803022e 0x15ac2eb87390e6e) (w 0x12cc46c42b58e7a 0xad615a873e8f63 0xad45268a3f1601 0xf5c39d84930b3a)))) (q (q (q (w 0x269c23d890907b6 0x2dda15ac803022e 0x1c042a884830d16 0xe9c2b585a10dca) (w 0x2ccc47b873f068a 0xee439d85d7056a 0x81448483db07ae 0x45c4d3873d08f6)) (q (w 0x1a0c20042b59006 0x1b9438088cf068a 0x2af439f856b0b42 0x24241ed83b90bae) (w 0x269c39e847b040a 0x1cec39b8803022e 0xdcc12d459d8e6a 0x21fc429827b05da))) (q (q (w 0xb1c1c98d6b1342 0x127c4d680111212 0xee445086e50f0a 0x12d44018117040a) (w 0x96e39d8737090a 0x233c177827b01b9 0x13dc1a284df0a5e 0x1cfc6b38a4d183e)) (q (w 0x127c127801104b6 0x1ac4380884d135a 0x228437286ed0f0a 0x12142ce8739096a) (w 0xe4c39d85d70e6e 0x242416383d70772 0x269c39e847b040a 0xad439a8803022e)))))))))) (q (q (q (q (w 0x1c040e3887a8023 0x1ce445086e501bb 0x23dc345873f068a 0x1cd424880111666) (w 0xf6c4848205056a 0x1cec23d83b907ae 0x200c08b89a70e7a 0xd14433873e8023)) (q (w 0xb7c102840114ca 0xf5c484873d0f6a 0x45c2eb83b907ba 0x255212dc73b1006) (w 0x16d468e427b942e 0x9ec1ac83311252 0x147215ac1171006 0xbbe08b8a4d1356))) (q (q (w 0x8642aa885b117d 0x30f42e980e30ad2 0x93416a89ab080e 0xdce0e3811714e2) (w 0x101c10c80e3117d 0xe4e12382d508c6 0x312c06181fb18a1 0x17f41c9824d0f9a)) (q (w 0x12142ab86db0c7e 0x1cfc17783730e6a 0x1cec0e3825b056a 0x24a41a284930e6e) (w 0x45c401827b06b2 0x71c12d42b58022 0x2f8212dc0110e76 0xec4177c4051af2)))) (q (q (q (w 0xcbc49483591322 0xbba1b9c803022e 0x45c4c883b111ee 0x1ea446a42ef9006) (w 0xe4e08b82d51356 0x93436d89370f99 0x15ac0e3839310f6 0xd1439d873d040a)) (q (w 0xad412d82ef06b2 0x27a2231c0111006 0x26ac47884f1009e 0xcc42318b1305aa) (w 0xdcc177836506b2 0x200c08b825b08fa 0x96e2da82b50022 0x6a425a856f1995))) (q (q (w 0x14bc2aa85570292 0x18dc426887d0a66 0x1f340618c510c76 0x2934599820509ee) (w 0x136c18385d70e7a 0x45c198870d1006 0xe4a231c73b038e 0xe4e08b89ab1152)) (q (w 0x7ec6288569112d 0xa4462580c30b56 0x118c1c9824d0f9a 0xdcc39c873b038e) (w 0x35ec1778359068a 0x45c008825b0e7e 0x8c803056a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,1089992070801244255),(15,127008760782983),(21,3099395306545140080649),(22,1058466322915647630),(23,954875282531164297),(33,544755279439118145865691332752),(35,16309379303),(41,114363102224523),(43,370240508544743051130977787889309098033158),(49,581900130816645208529855160458),(50,4787228084062333346866659438231690),(51,4464548966684519170080),(55,673463562802440916150167601159),(63,13825605775),(64,1753239),(69,517286689427102108695301729244003095109658),(70,614090803521155588703508135968),(74,7674741838959682371724),(75,1121524415823773900),(83,130869245464505973024653331),(85,8892398125847945208020),(91,133605830647955),(96,56826155070416369027793036),(103,13577312604388663763017),(104,12987070831177098764368),(110,1860055373701865554),(122,14631002247),(128,703177749821736581388625387526),(130,101166680875153),(132,10469728283),(134,14161445043),(139,1835103),(145,1085482423054246044),(146,222104838832168),(153,1612355193965133865),(157,1139547611231772903),(167,124523196595302106745061384),(173,316949223900487379383126261798),(174,128105185681579),(183,1630361895557480459),(184,1044936275129999447),(186,468430990793441302),(189,63140926257732844179407098236942032968),(190,128452353101016640017219596),(191,1612351895698735207),(193,74962330121229603585056975),(194,38689869460746878073749542),(197,9298167940976811344081),(198,5111783788315420822729688700616904),(219,1121528812259319953),(221,131953543487632),(235,4612194984014454595598),(239,126034796609696959604080660),(244,133605830893749),(245,136354474958935),(255,224858248519724),(257,170432422887465),(275,12684951709),(280,1139544860908757149),(281,1139540462862180509),(290,220457719136328),(307,1080981022584717456),(309,8929206034605582499975),(317,8634067138824709480654),(326,2596457950851410630761258081255503),(329,53198934889708114599313542),(335,27506161805062804009533446),(338,127007620407462),(341,6775141880085588885621298107613254),(345,8597218685024632193230),(353,599233709292125307270466224332),(356,38689205319406831163146266),(365,132503232192680),(368,435806883542358030672054009992),(371,129758144512172),(375,71032509456158975961186399),(408,123709286916241),(409,132505379938449),(412,1085494517279621265),(415,8265082710607321956496),(417,1080987070167130256),(420,34759827421229969580310534),(426,34457559077345613054541842),(442,61479310120983581885907971940762877992),(454,21270163250965454835942610633312895008),(455,16174710961),(458,36574286205933822939693106),(460,132506990542897),(462,166033436753934),(469,3800470670434315321366),(473,569517707998579937309006938246),(478,132506252353551),(482,133605831139541),(498,9187577550176570228920),(510,203417436708962),(511,7969961829221534875782),(516,990912328102002771),(525,1837521980522823709),(531,37480131907821365445066780),(550,1135030266232520860),(551,106389641527148872540094481),(553,1094495670428688586),(554,563013731606028348),(555,188022998622290),(556,12987052816778924777545),(557,12618090910408166268950),(558,12765628834750780792858),(559,12322888959833724805134),(568,972895730300936330),(589,6775072554536879025069517388988430),(592,468430990793375758),(598,70126220951342823417364665),(603,9187568539678377894089),(604,113643749955257345633574951),(605,37783396483989687744757812),(607,891425031574052344718489354278),(618,8855486620551492485288),(622,4969712802281476021418593589100570),(633,1058459725174284427),(640,37783101318056363772248104),(642,3911169165215450349574),(650,986403230916870298),(656,5132063721132225676123079964221535),(657,9298244509318241452204),(669,130307833077937),(672,16980582641),(673,968388282986668167),(685,1121529913650340019),(686,111834825621627465345155122),(694,114852675792889122365546525),(698,36272091640008665385730100),(699,136905574121644),(706,15772475506),(709,1121515068766748853),(711,9335169527061703123170),(712,1135039612953878697),(713,1135044011537260713),(714,9298244509316563935374),(746,1139544860908814445),(748,28992077918),(755,213856219643910),(756,8486466158039661658246),(757,216055242899462),(758,213308745809960),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,138555109056627),(763,3449143),(764,8634058125027780444298),(765,188570002669590),(766,3547451),(767,207269954781206),(770,3514641),(771,8377239354493023094520142836768794),(772,216057524879400),(775,3514649),(776,3514653),(777,3547421),(778,218256548134952),(779,216059672625224),(780,3187043),(781,3187015),(782,990912328437547147),(783,3219787),(784,218258695880776),(785,133605831098514),(788,20335034462),(790,3547439),(793,3318091),(794,309520072839564499569942954032),(796,225206372466475030),(799,3547447),(800,3383611),(801,481918148833230862),(805,114852675792886373519163437),(807,563003285842886688),(808,222656742391880),(809,195168951697480),(810,34760011924705549935132694),(811,1013428677374484683),(812,4219253741310097792545858974842955),(813,1121530463943221474),(814,224306009833544),(815,132506990543009),(817,3187019),(818,1044962122311016615),(819,100949254004974105169363023),(820,3383631),(821,2941263),(822,3481935),(823,3514703),(825,3187027),(826,65894353330339971014918343),(827,2842967),(828,3449175),(830,3514711),(832,3383643),(835,3514715),(837,1085496717980950733),(838,41875712501564385193233498910488133839),(840,37782916796577929243131933),(841,36391713812676230963383885471431262230),(843,34155991763780352463994912),(844,1414199008578387997),(846,139104597278881),(849,316946806196426614562297086022),(851,76473524289237686672859340),(852,3800470670434315419686),(856,3383659),(857,2973999),(859,32342381650910976496230442),(860,2974031),(864,1058470171944542317),(865,37480832969660159670714408),(866,9003105606939157643476),(868,1094498968963571890),(870,38690090848697360352673840),(871,1085489020191482032),(872,13577871061738244931632),(874,936862532081139847),(875,35063091961341453757923366),(876,522480785942208615),(879,139104463233197),(880,170432422887462),(881,76473708761179823231574216),(884,36574175471427285135327249),(885,3449191),(888,4612194984015461744688),(889,8486488679886492393677),(891,4722929492203003412509),(892,238048025919510),(895,4722911482202540408888),(896,3383667),(897,4612231017210527318076),(898,28186771550),(899,28455207006),(900,9298280541963685331113),(901,133605831188693),(905,1080992563093446699),(917,1134992876326576155),(930,126457662259239),(945,1121514518809747640),(955,138554572284001),(956,1094495120471548102),(957,1008885488952279089),(958,12322934001327489499206),(959,14832836817),(960,113813011112078),(961,118761685925959),(962,3383655),(963,170977279655950),(964,2941231),(965,94017909022854),(966,1058459725644046478),(967,3449209),(968,1139539913106628796),(969,1117015867454554321),(970,1094503917638443206),(971,13872496542763753201752),(972,27717009502),(973,3088695),(974,4722803383716721328160),(975,4722803383716452892704),(976,108505556931442195259129912),(977,1052320065237725881219909550128),(978,131951059804241),(979,3481959),(981,4722911475605470642232),(982,515045322516402917370663878790),(983,1058466873409683663),(984,1040455772024938535),(985,972895730972352647),(986,119311240405195),(987,977397681265098894),(988,5111761502066551584107880111603768),(989,116562259992721),(990,37480722275689318188646449),(991,166033168400426),(992,1094498968963571858),(993,28723642462),(994,8302025744398761451680),(995,166033436835854),(996,1711436585998581813),(997,63145794622824019616750662465285308460),(998,118211527385238),(999,309521583996834513706558095408),(1000,127008761233542),(1001,12416606354),(1002,1139543212648366288),(1003,1013430877135569050),(1004,1139547611231568050),(1005,1085491219751624864),(1006,2535588437306175303799484397092946),(1007,12684861564),(1008,3514721),(1009,1085491219751575712),(1010,28412708595820634847920142),(1011,14631485535),(1012,2892123),(1013,2842939),(1014,3416379),(1015,12802616916633994494044),(1016,133604756594739),(1017,1013431426891784399),(1018,1139534415280070816),(1019,1040449725382910154),(1020,139103322218696),(1021,1139531116141191322),(1022,1139534415481012378),(1023,3481903),(1024,123709286916303),(1025,14362984543),(1026,1013428127618662560),(1027,94909679945352030904270908),(1028,576517383460880398),(1029,299615645461923309330811199502),(1030,139103053766856),(1031,2892119),(1032,3416445),(1033,213310893555784),(1034,990912324880752787),(1035,1139547611231617208),(1036,481918148698914830),(1037,194067023839246),(1038,270243467983274006),(1039,35063091961359046480805910),(1040,1139547611231699122),(1041,1094504467595583658),(1042,3416411),(1043,16912490617),(1044,968388282987126926),(1045,1139543211977187537),(1046,1139547611231748312),(1047,16644833409),(1048,136355549806721),(1049,1139543210634641553),(1050,936862535235272838),(1051,1013423729370775712),(1052,990912328639307915),(1053,13208413754460270542886),(1054,128650578813027),(1055,133056611278947),(1056,8634085096041432768608),(1057,72846340956976084891861126),(1058,1085495067505434797),(1059,132505111175335),(1060,132505715417264),(1061,72543814295617704243101838),(1062,3481969),(1063,1139539913106604205),(1064,1135039063399211180),(1066,1040445877024596103),(1067,1414199009651957786),(1068,3449203),(1069,3039547),(1070,8634058125027579117706),(1071,8634062630277010899082),(1072,309517654766519300482801418300),(1073,1085481323207401670),(1074,986406530055766216),(1076,616564265231168433073143726102),(1077,38690090848697360352739384),(1078,8301989711201145553064),(1079,113812742193233),(1080,1094495120403939478),(1081,225203073663025166),(1082,1139543212648317100),(1083,1918659564040838266886),(1084,206716307144801),(1085,13651153631026661179442),(1086,3416435),(1088,129207784521866),(1089,576527279736938534),(1090,170431214977074),(1091,132505379938511),(1092,10470006845),(1093,123709823385681),(1094,196819494387782),(1095,3121467),(1096,1040450824827379878),(1097,129207784136843),(1098,1058466322848465038),(1100,8670987648569691422859),(1101,4612231017210594385976),(1102,13577348635934461796369),(1103,1040455773166624934),(1104,113643491664804369251631160),(1105,1139543212648317117),(1106,986402131404865678),(1107,1040449725651321031),(1109,139104597278781),(1110,139102985822269),(1111,1139544862318485724),(1112,1139531116342493384),(1113,8929291605748087439565),(1114,1040455773166624902),(1115,139102986403957),(1116,139100838338653),(1117,3481963),(1118,76473561110659443088392348),(1119,172631043571738),(1120,199018853261386),(1121,3416427),(1122,2974007),(1123,1103514963975757970),(1124,1085481323139809415),(1125,139102986403949),(1126,139102985756733),(1127,13651113095330943262802),(1128,576519582484234290),(1129,1085497268072218825),(1131,1666395641519759447),(1133,1085495068646342832),(1134,186372858675272),(1135,1085491220020134095),(1136,1058466323049865370),(1137,14020088508102268911676),(1138,8302003222551797006486),(1139,73450730012249808406995078),(1140,1013428127551529110),(1141,1094495120404332698),(1142,13577938607485915627568),(1143,1040449725315760270),(1144,1058469622188712090),(1145,114363102093451),(1146,1013431426891849928),(1147,1058469622188753101),(1148,1878064824006098994),(1149,995413729243398294),(1150,995413729243439254),(1151,968388282987135177),(1152,118211594494102),(1154,9150670557827942711496),(1155,139102785249468),(1156,123709622509772),(1157,1139544861915750605),(1158,576512432571498534),(1159,252227970230698006),(1160,136904298930380),(1161,121510196502728),(1162,9298280542513307254996),(1163,123709890977992),(1164,13872528070710125060152),(1165,66499000725604620499034319),(1166,118211593576471),(1167,9187577558973267247304),(1168,1914089222441615402),(1169,9298240006267967512778),(1170,1085491219147604166),(1171,229707772936142854),(1172,132506252378321),(1173,170432020283430),(1174,69823768090473735377911958),(1175,1117016417008984224),(1176,136905573728361),(1177,3099395317540793450536),(1178,123709823721632),(1180,1094495120471548054),(1181,133605831123122),(1182,1044962121573064870),(1183,1058466322915647686),(1184,1139544861244612796),(1185,136905573990569),(1186,98416760938634),(1187,123709823754385),(1188,4612231017210527285304),(1189,4722803383716721393696),(1190,4722789871818260496410),(1191,4722848418613416312911),(1192,563003285842837578),(1193,1121520016703504534),(1194,8634067138824709456076),(1195,8855450584058294812829),(1196,1135037413930541228),(1197,132506990739625),(1198,13356005721448725102666),(1199,8597119583838905966732),(1200,1121528813870252208),(1201,4612194984016132948048),(1202,132502963167313),(1203,9298244509318241820880),(1204,23287824478),(1205,62871522110316105037914252),(1206,1040449725517127830),(1207,12765709902292852490266),(1208,936862535235461264),(1209,38689205305894383349137437),(1210,1139539913509396685),(1211,13577312604388730871887),(1212,1099011913835274374),(1213,12987052816778052313120),(1214,27918336094),(1215,38690238350587407785787421),(1216,70730683825120790760251596),(1217,4722929496601989464156),(1218,15200693646216236204092),(1219,9187577559523492823249),(1220,576512433376870426),(1221,576512432705716250),(1222,576512433108434966),(1223,576527279065849906),(1224,118761685926023),(1225,114363102478471),(1226,508960090381549647),(1227,118207567044679),(1228,10470252679),(1229,8634058125577939419334),(1230,8892389113150192607367),(1231,8486475169637500305608),(1232,4361027586369179789662458217226332),(1233,8486466158589753508040),(1234,75264635363109005894017224),(1235,1121520017039089872),(1236,123709823778905),(1237,130307229155533),(1238,13208413754460270772294),(1239,626472622208528145703354466485),(1240,65894353303314524758671559),(1241,73450914556265487358607560),(1242,1121520016569073824),(1243,1121530463808970968),(1244,1139547611231781084),(1245,8671005660219488985293),(1246,71032878418060948539039944),(1247,1058466873409683661),(1248,9298276039463033012434),(1249,576527279736995928),(1250,9335110967620082966728),(1251,75264118786712700272099528),(1252,1121530462735139032),(1253,72543851153076505290539169),(1254,1139544312226996437),(1255,8707921672962785788108),(1256,1139544312227045589),(1257,123709354016928),(1258,8670983144970466771151),(1259,1139544861982859464),(1260,118761685926034),(1261,1013431426891849943),(1262,119861331779735),(1263,1040450275608510671),(1264,1089992620221554834),(1265,1121528814205984976),(1266,9298244509318241714380),(1267,123709823779005),(1269,12685041810),(1270,9335151511563212128465),(1271,9335151511563212128460),(1272,38690238400127003888533533),(1273,9187573055923462799573),(1274,126458870366247),(1275,4929066279031579845472555744329754),(1276,133597307232307),(1277,195164521971718),(1278,4206317070394803175430),(1279,123708816728209),(1280,123709756670109),(1281,126457662332999),(1282,76171292766769587997114524),(1283,127558852591655),(1284,127006881423399),(1285,139104060407969),(1286,1139543211641512097),(1287,76171514199766513923891408),(1288,132506722107553),(1289,120960977158227),(1290,120960976576539),(1292,1040449725516660871),(1293,9187573055923462873301),(1294,100949106390483070995275783),(1295,8634085101539662078048),(1296,9187573055923462873297),(1297,1693423836756607080),(1298,69521130771167260804972683),(1299,7708172398800220013494627191185437),(1300,123709823844509),(1301,1139531116543705242),(1302,9298240006267967611082),(1303,76171292834334579537576138),(1304,76171182131347190535807180),(1305,9298280542513307295960),(1306,12987016787981905813536),(1307,91819019985034),(1308,172631714603050),(1309,4427736553227272642616),(1310,76473450479738995181469900),(1312,111225787599529900205940815),(1313,114852565094406983399596124),(1314,76473745650166570851860680),(1315,136905573990561),(1316,1121515068766970017),(1317,1139543212648267957),(1319,66498742345067554189582476),(1320,1062978719844114637),(1321,139104060407965),(1322,139104597278877),(1323,6775131975356348764950071230414920),(1324,139102986149997),(1325,132506990542993),(1326,1139543212648169617),(1327,139103053611165),(1328,76473450484245341574242449),(1329,1666456664415027250),(1330,9335169527061367455961),(1331,61147003124512628533347499552801423432),(1332,8929206035155875692742),(1333,1085494518957662409),(1334,1666456664482406450),(1335,106691282672723124969152526),(1337,13872528070710125199413),(1338,132506990485703),(1339,132506990485680),(1340,132506722107537),(1341,76171477315286115515269330),(1342,1094504467595583690),(1343,123709823770769),(1344,1139544311555875029),(1345,12322848430735546228806),(1346,139104932995244),(1347,6937420966373282454330931436748870),(1348,1058466873409249419),(1349,9150593985088197378198),(1350,120406858768467),(1351,9335146996416699236506),(1352,1630361895557636173),(1353,1085470876638642321),(1354,11275657367),(1355,1040450275608510665),(1356,8966104026352293486731),(1357,127008761258150),(1358,73450951463264434129682638),(1359,9335137998014275797193),(1360,9335137988668561154249),(1361,1085497267132694729),(1362,70730683825116942402420937),(1363,5132051339918259620950751416254652),(1364,8929215044004330766538),(1365,8929282601297611768013),(1366,1085491220020101280),(1367,76171219002310741942599775),(1368,1089990971021205705),(1369,1085495067505197165),(1370,1085491220020125856),(1371,13208386729564038815782),(1372,9298244509318174605513),(1373,9335137998014946812064),(1374,9335169527061703000269),(1375,121510733349021),(1376,55497418992198156086805039802011418694),(1377,127558852821160),(1378,1139544862318362829),(1379,1121523315238314134),(1380,136901546647641),(1381,136905572950073),(1382,1121523866068074712),(1383,1085496718383489169),(1384,120960977551443),(1385,8634058099733912494175),(1386,9187564032779745624237),(1387,76171514204273960835252428),(1388,136903762043084),(1389,1058466322848104590),(1390,8560329705974532849870),(1391,316950432973898964300431220765),(1392,76171514204273961841959128),(1393,9298280542513911234761),(1394,8892389116998885998797),(1395,103364830896177),(1396,1135044011537080521),(1397,4722888963654916227154),(1398,1135041812513849533),(1399,1139539913106366621),(1400,136904701575337),(1401,1121520016703463627),(1402,8302030247448095752349),(1403,9335137998015416770772),(1404,132502963200081),(1405,9298244509318174679241),(1406,139104597278893),(1407,12416606363),(1408,130306826453197),(1409,4206317070399232901192),(1410,1139547610023583904),(1411,1914087023150121030),(1412,4464548966684787605536),(1413,76473745663681218024734920),(1414,9187573052624927908041),(1415,10134634635),(1416,623994928667413969166757707983),(1418,1044962122311327951),(1419,8486479672687237652682),(1420,1058466323519676623),(1421,9335092956520846581959),(1422,8929237562002467578061),(1423,1058462474557808840),(1424,1612345848116207695),(1425,9335174029561080512725),(1426,74055635715979087561023695),(1427,134704336044232),(1428,32039633624114613744893962),(1429,139104597401773),(1430,1103511116020621519),(1431,9150666051479267508390),(1432,986399382491603083),(1433,76473708765686172778922184),(1434,8929206035155875651785),(1435,76473708761179823500034248),(1436,1058470171206344843),(1437,1040445877025063113),(1438,10805313552),(1439,9187491979584358441120),(1440,1121517267387154527),(1441,8265136760399987286172),(1442,88518270001231),(1443,121510599155912),(1444,8855450582408893153424),(1445,1049465171377447046),(1446,63140926257734053179022696360545189960),(1447,113643749955257346237980728),(1448,9298244509318241714379),(1449,9187564043225576104141),(1450,8006855317922267128010),(1451,1058460275534569670),(1452,76171514199766512648708300),(1453,1035947225669755014),(1454,73753441168080973772538068),(1455,1139543212648243404),(1456,1121528812326559913),(1457,70730204196260227071967433),(1458,8634058129426297249993),(1459,132506990731433),(1460,9298244509316631068777),(1461,13651113095330943262770),(1462,1089990971155439762),(1463,1040450275608486035),(1464,1121528814205796553),(1465,8523413694331284406439),(1466,1040455773233799375),(1467,9150666051479267909830),(1468,11879637135),(1469,118211594223783),(1470,1098979471732318311),(1471,130306356682952),(1472,14020088512500852285469),(1473,8966090515553747280019),(1474,28413151371721600210911258),(1475,9298280541962477576307),(1476,72846488431826940227346566),(1477,170430141235238),(1478,76171477315285565692346578),(1479,8966104026902922125513),(1480,614088989948012807706455433376),(1481,1139547610023592096),(1482,136904768684193),(1483,1139544311153000629),(1484,1139544312226742453),(1485,576512433376804890),(1486,13577366650333306880080),(1487,8892375600151817486536),(1488,4243165518152532951066),(1489,1121520016837714127),(1490,132505715417249),(1491,1121528813870317729),(1492,9335137992516986142927),(1493,9335151511563211866289),(1494,76171514204269013099806900),(1495,37783396502006285545832488),(1496,12765570287955625000989),(1497,74962367014719950362837190),(1498,116009685147786),(1499,563016480385097760),(1500,1094503917571096746),(1501,14020102025498287898653),(1502,123709890822301),(1503,1099011913835307155),(1504,1139547611231772898),(1505,133605831155925),(1506,1094503917571219669),(1507,139102986346675),(1508,120960977551507),(1509,9187564045425740357849),(1510,74961702841851407526166688),(1511,1117027412326662344),(1512,129207784546474),(1513,1040448076048335047),(1514,76473081472792229632860314),(1515,463924642387001394),(1516,8671005660219421343883),(1517,123155772473377),(1518,7674777890846378377350),(1519,76473450457220447221768399),(1520,85222285721734),(1521,9664323599),(1522,75264487744115471537578184),(1523,13825605647),(1524,601709891971112877298493800648),(1525,170431214977046),(1526,238051180085270),(1527,13355924648408021327914),(1528,1094498968359288949),(1529,1094503917571063974),(1530,124258908258418),(1531,127008760193063),(1532,1040450275608486038),(1533,1139543212648366256),(1534,100949475365900790123339790),(1535,12322906976431257542726),(1536,16711622828),(1537,76170628652458287555674268),(1538,1139547611231781052),(1539,9335151511563211866284),(1540,1135028616763613340),(1541,9298172442926029996188),(1542,128651249983597),(1543,130304208887976),(1544,1139540462124204220),(1545,1085491220020134100),(1546,113809252556943),(1547,10805714972),(1548,1094498969366208720),(1549,13577348635934797389872),(1550,1121523315976634569),(1552,9298244509318174744777),(1553,103365435777184),(1554,1121528814205984944),(1555,1013431426757615773),(1556,119853948723275),(1557,136905372663977),(1558,1139544862318485692),(1559,136905506881717),(1560,9150598488137800417440),(1561,14631419999),(1562,172630506700850),(1563,1508763056686776390),(1564,4908912642396202648349303235002568),(1565,1121530463943221479),(1567,199018853261410),(1568,138553095626845),(1569,10469777441),(1570,1094503917571219657),(1571,1094495120471548039),(1572,1139534415280013472),(1573,136903225057464),(1574,16107307057),(1575,15503081578),(1576,170432020283414),(1577,16980091048),(1578,517973337956999224),(1579,9335137981520594567344),(1580,806214708352221210),(1581,1121528813870399656),(1582,1139547611365474472),(1583,1139547611231748280),(1584,8265123242997524987979),(1585,1139543212782157992),(1586,12987052816779059101776),(1587,1630433370859986986),(1588,132506722099345),(1589,1094502817254269129),(1590,1094495120404390089),(1591,233104854622302),(1592,103365905481785),(1593,170426852622355),(1594,1360215745761771534),(1595,1630371792169033826),(1596,972895731106341011),(1597,1558298803491717149),(1598,123709555343517),(1599,1824026575072108616),(1600,1837537373954220104),(1601,37783396502000237560561704),(1602,196819561537634),(1603,106390084321065885076029457),(1604,1058466873409659027),(1605,8523373161384681005198),(1606,1058466322915647623),(1607,1085487920612253835),(1608,1121530463808970936),(1609,1139539912234213546),(1610,1085496716705767594),(1611,129206979223647),(1612,1121516717631217759),(1613,8486515704233438339277),(1614,9335110968169972957372),(1615,1013430876934668495),(1616,1085491220087267537),(1617,1139534415548350624),(1618,76473487395749538514952287),(1619,1121528813467541680),(1620,1121528813467697312),(1621,1139547611231649980),(1622,1747430194014388253),(1623,38689205319406831364472861),(1624,199026839224427),(1625,130306960687304),(1626,1085489020795486384),(1627,72846488431829688939323532),(1628,1121520017106231513),(1629,117581244339748101895807014),(1630,4612122919274464084000),(1631,170432422789142),(1632,1010267275124060900622499700743),(1633,9187564039926302974112),(1634,1121520016233693344),(1635,9187491980133442781341),(1636,1121520016233332893),(1637,3911169165217732329512),(1638,1121530463137398953),(1639,9335174031760170655916),(1640,1139544311153205436),(1641,1139543212648169648),(1642,1085495068646301872),(1643,264947581558443103177402564634),(1644,129207784661199),(1645,129206173704365),(1646,9335174031207529119901),(1647,1085495617529675945),(1648,139104596238397),(1649,76473745650166568704188588),(1650,9187491979584291283128),(1651,1630362445917413455),(1652,1121520017038999712),(1653,1139534415615631505),(1654,9187564039927443488925),(1655,127558852329543),(1656,1612345298024849487),(1657,1080987064529297504),(1658,76473745663672971553325268),(1659,8707921672962383143112),(1660,981897978934050843),(1661,1121528813870317752),(1662,134702188298408),(1663,1139547609419653304),(1664,1085494517749383337),(1665,576523980530745370),(1666,1884199),(1667,1121529912375050421),(1668,1666395090623094871),(1669,134156727894201),(1670,222657211752454),(1671,91882384153824787821821968),(1672,1121529913448792245),(1673,1053910490579599466),(1674,139104395698353),(1675,1139544862251368629),(1676,1950190589710745614),(1677,131957099724843),(1679,1139543212648358057),(1680,9664471073),(1681,927827291655487521),(1682,1080949679992872993),(1683,38689795628729638756933664),(1684,38690238436166247341867100),(1685,940906973449409311594649436220),(1686,599230989209031176004224843936),(1687,1139534415481405600),(1688,59485062437019035034756677438475403335),(1689,1080992568060379261),(1690,8523368657785053659340),(1691,9298276039463033086162),(1692,166041959661582),(1693,1139540463197946044),(1694,10470162465),(1695,14631010331),(1696,100949475365906288218857486),(1697,1094496219781808306),(1698,76472638732920062094139546),(1699,1139544310817661106),(1700,614091105900292572028834799814),(1701,1085484072322023622),(1702,12766200854575686836250),(1703,76171292771278136769462476),(1704,8966131050149685371087),(1705,9187491979034602627275),(1706,76473561115163589048770715),(1707,986402681496641671),(1708,954876934013116511),(1709,4929160388771727845426521525239903),(1710,616567590663134072626495529160),(1711,5111768927291924475618155717869775),(1712,626472924366146531821111279711),(1713,8966131047950527881366),(1714,599235523049366221189108400202),(1716,896341737088341242671115591754),(1718,8929237561452778873033),(1719,4888645093210661951913003498872966),(1720,5111781311225973615914001228234959),(1721,1049465170840576134),(1722,990912328505090187),(1723,8523368657784717525126),(1725,76473487328187847724949713),(1726,8302021239699354034383),(1727,8966158070098450620623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a12dc2ad1211 0x2bc4ec42b5840a 0xe4e12d811686e7 0x441c98b550801) (w 0x10141b983b08727 0x45c1c9847a88c7 0x1cbc15a873a8727 0x147639e82b58e7e)) (q (w 0x45c0088b1d1222 0x86445f45558726 0x15a431b85d10fda 0x71c102839503ea) (w 0x38c39780c70e76 0x24442aa873d080a 0x441c98117163a 0xc0c04888348b3b))) (q (q (w 0xf9c00282891092 0x11fc2ce837d06da 0x2c7448885550a42 0x11ec08b80110726) (w 0x242408b4091822e 0x24418e891b06db 0x2446be8011022e 0x14741c9c011022e)) (q (w 0x1b1c35888c08a3b 0xbe425384b30a5e 0xc1c2eb8401053a 0x45c194873909f2) (w 0xd7c4638a468aab 0x2e8c39f88010aaa 0x1cdc249851d1682 0x4408b80910726)))) (q (q (q (w 0x17f411188be8aab 0x257408f86bb0e36 0x1cdc08b873b107e 0x101420080e3053a) (w 0x24439f83290e72 0x45c28e80111682 0x247a2cec5550e6a 0x15542ce835f118e)) (q (w 0x2e8c40083290646 0x14741c980110122 0x2cb4523435f822e 0x14745d18b4106be) (w 0x4408b80911002 0x147608f811686bf 0xe442b482050729 0x71c28e80f30152))) (q (q (w 0x1cf4400872f0e76 0x24419485210fea 0x4408b839306be 0x32944f78381080a) (w 0x2441948801063a 0x4408b839306be 0x22fc42d85568153 0x224c39d8483038e)) (q (w 0x86408180e301e6 0x2f2420383450ba2 0x325c3d78b2d0723 0xca429087f50152) (w 0x4404883931002 0x1eba054c11706be 0x29142c38c970722 0x20041af80a91682))))) (q (q (q (q (w 0xca4191831d0726 0x4608b80110122 0x260416c8b790a89 0x2463fb889f1916) (w 0x1cd4054c1c716d5 0x168437287010122 0x237c1dc83d7040a 0x30cc3f381170bae)) (q (w 0x1cdc39d873d0ad6 0x35921afc4930022 0x1ce42b58c330cb2 0x26a439d8735090a) (w 0x1f9c08b835f0306 0x4439b873d1866 0x12e45b5435f8926 0x1e14380878f093e))) (q (q (w 0x121429786c70d96 0x60c27c8735096a 0xd7c18383290e72 0x45c2eb87370926) (w 0x1cf42b58c330fce 0x24221afc0110e76 0x14344844391855e 0xf6c1c887f7120a)) (q (w 0x1ecc6bb439391be 0x45c3fb82bd0722 0x12e609b883a872b 0xbf4372824f0f0a) (w 0x45c1dc83910f2e 0x1cd423d8c330fce 0x45c1c98739072a 0x1cf42b58c330fce)))) (q (q (q (w 0x4439f835f0e76 0xdb61b687e68a3b 0x2dbc290c01b0199 0x1f9c6198269076a) (w 0x12bc2598a228aab 0x30cc13485d708e2 0x23ba2cec36d0fce 0x167415e85558aaa)) (q (w 0xd142a887010dca 0x1f9c0c189df0906 0xdb4619873d0e76 0x313429a459d8022) (w 0x8142cf86ed109a 0x167439a84b50bae 0xd7c183832b063a 0x1cf439d873f0ad6))) (q (q (w 0x45c28e83290e72 0x30ca1afc0111866 0x1f9c08b83dd16ea 0x7ec09b83aa8a3b) (w 0x1a8c25985b30757 0x23941d780c3049e 0x1cd448f84850702 0x1cdc24984f90a3a)) (q (w 0x2ba439f873b0bae 0x200439c831d060e 0x30cc08b87e707ba 0xf745928a468b3b) (w 0x196661987e7022e 0x243c31d81650f45 0x175c09b8c4d03ee 0x248a31dc7350e72)))))) (q (q (q (q (q (w 0x247c1c083af05f2 0x20042ce86590922 0x269c574847d11be 0x1f9c08b835f07ba) (w 0x60a1afc0111866 0x45a048c4930122 0xb64532459d97be 0x26b4127899b05fa)) (q (w 0x1ce445086e50f0a 0x24439a84850b3a 0x11ec1dc83d7040a 0xd7c619873b0fce) (w 0x4439e8737022e 0x443f38117134e 0x1a0e3c189ac8123 0xe042cf86e50f0a))) (q (q (w 0x20042eb89ef0ad2 0xd7c18e8909040a 0x12d439d8737090a 0x124c3f381830e6a) (w 0x24419487390e7a 0x1a8e0088c33022e 0x2424351851d1ac1 0x2441948323063a)) (q (w 0xd7c61987e70926 0x2cca048c011022e 0x269c23d83d707b6 0x139c2aa451d822e) (w 0xca40c18b250b9a 0x1f9c048851d1af6 0x44619811706be 0x15a445582108aab)))) (q (q (q (w 0x17f43c7859f038e 0x59429786d30d96 0x175c27584f509ee 0x124410283070e76) (w 0x1cf42aa8735096a 0x24428e83290e72 0x30cc08b87e706be 0xe0434e45558022)) (q (w 0x20042aa82f9075e 0x24428e8d7b0fea 0x30cc08b835f0fce 0x19646b045558022) (w 0xc8c6bd87f50aaa 0xd7c048851d0652 0x45c00887e71866 0x240618a188023))) (q (q (w 0x158c0de80b503ea 0x18fc3c785a10ad2 0xee42eb86bb0d6a 0x197c55a4091840a) (w 0x45c048895d0e72 0x10142008051053a 0x123c231801106c6 0x92c58089c10906)) (q (w 0x1cdc39e873f12aa 0x118a048c01106c6 0x45c048835f84b6 0x24600883630802) (w 0x24413d825b1235 0x4408b83630802 0x1b9435884de8123 0x12cc5e185a30906))))) (q (q (q (q (w 0x2c0414e8b51049a 0x13dc1dc85d70802 0x9346ab800888c7 0x197c231835d06d2) (w 0x11fc10287371842 0x444018d75022e 0x2244090897088c7 0x200c08b83e70512)) (q (w 0x18fc06381f48a3b 0x6f42aac6bb0e5e 0xe1c241856309be 0x100414e851d1786) (w 0x196639e82050022 0x13e432c835d0a39 0x1cdc00884630e72 0x11fc048873f0e7a))) (q (q (w 0x4846264463822e 0x1f3c376c1170d47 0x118c39a8d710e72 0x200c08b847f040a) (w 0x24439f873d0e6e 0x264c00444638772 0x1e0e4018d751792 0x120c0fb88c509bd)) (q (w 0xa2444884a7025e 0x78c0214797852a 0x2d407981cb0256 0x1f5c41c80110ac6) (w 0x11e41ae8389070e 0x118c195831d1002 0x2444018011022e 0x1b1c62685328087)))) (q (q (q (w 0x230439c85d70d62 0x100414e873909f2 0xc1c195880106ba 0x10c46f801108f6) (w 0x1cdc39f81171006 0x5b427240438122 0x1b9436486b10906 0x15a408185a1128a)) (q (w 0x17342e983b9040a 0x9ec580847b08fe 0x175c39b873d12aa 0x14414e81170086) (w 0x441b184050802 0x441b1840106be 0x13dc32c4051822e 0x4428e865f06ba))) (q (q (w 0x24608b847f08f6 0x123c5e18ba50499 0x443c182ad0122 0x11fc23d87371006) (w 0x72a048c051022e 0x40e2028567016e 0x2403d880b0e19 0x1cd4247810306d2)) (q (w 0x8143db851d00d6 0x27bc2c182bb0e72 0xab4353824d0512 0x1cf423f83b90f06) (w 0x4404880511006 0x1ee08b804308f6 0x7dc048c0c70e5d 0xc7435388008207))))))) (q (q (q (q (q (q (w 0x200c03d835f8652 0x4408b804300a2 0x269c48d827a8087 0x14608b836307ba) (w 0x200c23d8d530f05 0x45c021801100a2 0x2e8c2be8a4680f7 0x200c5a0807b1002)) (q (w 0x4408b804300a2 0x23dc48482ee8087 0x4408b83630f5e 0x35443c140518086) (w 0x1444018c970f5e 0x10e00881170086 0x1463fb82d90cbd 0x16746a483a71abd))) (q (q (w 0xf5c4d38051091e 0x14608b847f1212 0x7dc1b380c312d9 0x12bc097801d0012) (w 0x18fc3c785a30966 0x9a42eb86bb0d6a 0x2574505873e80f7 0xb64158848300f6)) (q (w 0x9a46458b77053a 0xee40088c330fee 0x1cf4102890907ae 0x45c23f87e7134e) (w 0x12e203dc0430e72 0x1e1461982fd049e 0x1cf410288a10dca 0x10c3f38117134e)))) (q (q (q (w 0x150c3dc427b8772 0xee44e083670012 0x123c13d82b107ae 0x1ce439b807b0e6a) (w 0x269c39e820500a2 0x45c3f389090022 0xb6450580431866 0x1ce423f890904f6)) (q (w 0x45c028807b0e6a 0x1cdc00887e71866 0xac46bb40518086 0x11ea03dc7f71302) (w 0x2fc2028c11700a2 0x175c0fa859f037a 0x1b2c31f878f040a 0x1cf425a852f0da6))) (q (q (w 0x1cd42478d5d09f2 0x1a9c06189df0e7e 0x358c39c890906b6 0xca4191831d1002) (w 0x175c39b8051060e 0x10c3f38c33022e 0x4dc0ad40518022 0x81439a824f096a)) (q (w 0xee41c887f705fa 0xe4c39c873d0bae 0x1f9c61989a700a2 0x35da0adc043022e) (w 0x9ee3d987f7057a 0x56e08b815b08f5 0x277c6ae82050e79 0x200418e836d06b6))))) (q (q (q (q (w 0x56c19483230fce 0x10c08b80111866 0xebc4ef82f90c76 0x358c1b6835b0186) (w 0xca4195831d1002 0x30cc028815b060e 0x45c00880430fce 0x13e43ee87348023)) (q (w 0x1ce41a28569098e 0x2b8c3b185af0b66 0x4420682050e7a 0x10e0fd873f0e76) (w 0x1e3c0fb87b10b3d 0x30c37e86fb0c7e 0x99439c83b51486 0x103408b85d71842))) (q (q (w 0x1cfc2b587370022 0x10b415989e480a3 0x45c008842b1212 0x1b945b4859e82b7) (w 0x56c1a288cf0e02 0x10342eb89a10e72 0x10b439f856b0856 0x1cdc39a8011022e)) (q (w 0x10a4126842d00a2 0x45c008842b1212 0x1f742b48a4682b7 0xacc27c8735068a) (w 0x2b8c48a8739098e 0x1034240815b0e7a 0x10c249873f0e76 0x2424214824d0e6e)))) (q (q (q (w 0x4408b842d0856 0x131c2488a2c8087 0x2b8c3b185b307f2 0x242421682050e7a) (w 0x44214842b049a 0x56e0fd8043022e 0xa6c42380170279 0x167a00bc4c3095e)) (q (w 0x18fc37281f71412 0x120c2a886db0e02 0xfe40618017145a 0x9941d783b5068a) (w 0xbbe08b842d0bae 0xacc1c4c23f1085 0x1bd21c8c3af1322 0x13ac27b85bf01ba))) (q (q (w 0x175c1c8834507f2 0x15ac1778481081a 0x10a4126842d0e7e 0x4408b842b1212) (w 0x23ec0618c5081bb 0x10ac2168a2d07f2 0x1bbc31f81170022 0x37439c84b50b3e)) (q (w 0x175c17787350922 0x10a4215824d1212 0x1cfc2b5815b0086 0x1cec0088117085a) (w 0x12441fc8a2c81bb 0x2b8c48a84c70566 0x242421680dd0e7a 0x44214842b049a)))))) (q (q (q (q (q (w 0xbfa021c043022e 0xebc1b283f90a42 0x376126825f11d2 0x56e08b89db0021) (w 0x56c214842b01b9 0x10e08b80110086 0x23ec36480b113b1 0x441b1842b1212)) (q (w 0xdcc47540dd822e 0x123c47d8a7509ce 0x24243bc826501ba 0x44214842b049a) (w 0x56e0218363022e 0x1b940fa87f10b3d 0x26b435687850c7e 0x7d62eb8205096a))) (q (q (w 0x7d439e83ab0ec5 0x374241815b0e72 0x1cd412788fb0186 0x934484877904ca) (w 0x45c00884290856 0x142021c04306c6 0x207a028c73b0926 0x12bc516812f0906)) (q (w 0xebc1a2801100a2 0x14639d873f0ad6 0x12444d08a2d0e6d 0xfe410280510e6a) (w 0x2ba41d780c30e7a 0x1cec239840d0f9a 0x24a439c842d0e7e 0x10ac12682870522)))) (q (q (q (w 0x10c08b80110852 0x144636824c80a3 0x44214842b0086 0x2abc39c4043822e) (w 0x16fc09784f91122 0x1b9c31f881103ee 0x81439b85a10dde 0x11d41448091127e)) (q (w 0x1cfc20685d70772 0x93440187f3085a 0x45c00884290856 0x10bc38d40518086) (w 0xad206ec011022e 0x10c0088117085a 0x135414e8d6882b7 0x2b8c39c84d10e7e))) (q (q (w 0x24fc39b84c70e6a 0x244421689150516 0x10ac126815b0e7a 0x200c00887f30852) (w 0x2eea0fac043022e 0x7d435882b58dea 0x13e406e840d0bae 0x2454145893f0e6e)) (q (w 0x2b8c39c88030fe6 0x9340ad873d1222 0x10c39f84290856 0x56e0088117085a) (w 0xa2449f8afb1ae1 0xbf414e879683eb 0x17fc2b042ef8512 0xbbc39a848f1142))))) (q (q (q (q (w 0x1cdc0fa873909f2 0x144048893f0ad2 0x10b439f83b90512 0x10ac12688030fe6) (w 0x56c08b80110852 0x146021873d040a 0xa2c4e083f91249 0x10b461089e5091e)) (q (w 0xe220fac4290856 0x356413082ef8516 0x1f6c0fa82b9127e 0x10ac12688030fe6) (w 0x56c08b80110852 0x21820fac0510086 0xfe44e084830446 0x103413082fd053a))) (q (q (w 0x10ac12688030fe6 0x13e40ad80dd0852 0x10c39f81f50e72 0x3760088117085a) (w 0x1b1c24086ed1835 0x93c09b883b0f0a 0x45c00888030fe6 0xdce02187390e6a)) (q (w 0x123c4e083f905fa 0x10a439b84f901ba 0x443f9842d0e7e 0x1cf40ad81171006) (w 0x10c0fa873900a2 0xda45df840a81bb 0x13dc27880530012 0x1b942cf856906e6)))) (q (q (q (w 0x1cd44d684b50f0a 0x35645178483049e 0x37415c8a31127e 0x175c02881f50e72) (w 0x1fcc214842b085a 0x56c08b88030022 0x146021873d040a 0x45c24084c71729)) (q (w 0x24445ca848081bb 0x443f9842b00a2 0x7d60218803022e 0x67464c823900c9) (w 0x15a42bf812d0c6a 0xbf41fc82bb0abe 0x147c240842f081a 0x56c48880dd091e))) (q (q (w 0x134414584b30fe6 0x2d6439c84f903ea 0x10b439f87371006 0x10a4215824d00a2) (w 0x19602181170022 0x19449f828b1729 0x93402889110902 0x10a402188030fe6)) (q (w 0x10e00881170856 0x1463fb82d71301 0x4408b83290d1a 0x1960218c330fce) (w 0x1ce40c189a10e69 0x103439b849300ca 0x1fe439f873b0e7a 0x443f38c331ada)))))))) (q (q (q (q (q (q (q (w 0x241206ec043022e 0x56e16b82e30fee 0x13dc2df8bed0df9 0x81439a89050186) (w 0x24241bf827b11f6 0x175c194815b049a 0x1cfc2b587e7081a 0x1cf408b80110ff2)) (q (w 0x33da0fac0431866 0x30cc008824b05c6 0x8140ba43738086 0x23ec1d780c3049e) (w 0xdcc126890906fe 0xe5439a8491096a 0x7d439c873d0022 0x1f9c6198d6d01ba))) (q (q (w 0xdce021873b022e 0x8142cf879b18a1 0x277c0618735096a 0x11cc400837f11fa) (w 0x3740fa873906e6 0x35b43fc873f0ad6 0x1f9c00881170bae 0x10c39d873d1866)) (q (w 0x1fe421f8b6281bb 0x1f9c008811700ca 0x2e32032c0431866 0x2d1c41b87f7074e) (w 0x30cc1c284751212 0x443fc87e701ba 0x2b4a0fac043022e 0x443fc873f0086)))) (q (q (q (w 0x12040328739022e 0x1f9c5b2811703ea 0x1be2032c0431866 0x14bc0de86d3040a) (w 0x1cd424784b50aca 0x30c39f89df09f2 0x1fd439c835b0716 0x11cc19488011ac6)) (q (w 0x1cdc032830708ee 0x30cc00881170bae 0x10c3f380dd0e7a 0x93c0de8bd680cb) (w 0x1c2c1d785630906 0x56c126835b0716 0x9ec39a873d040a 0x19408b801108ea))) (q (q (w 0x10c3f38c3301ba 0x27044898a2c83eb 0x53c5d743738e16 0x31341ea80d70a62) (w 0x7dc450859f0242 0x1e1431f86c70dca 0x175c09b849f0d5a 0x1ce425a8205022e)) (q (w 0x1cd40fa83730906 0x37439e847504f6 0x1cfc61980650fce 0x10c08b80110ff2) (w 0x56c48487da81af 0x8143d089ac829f 0xee41b68837049e 0x10c619873d022e))))) (q (q (q (q (w 0x120c24687350902 0x35c0a7873906e6 0x1f9c00881170ff2 0x10c619806501ba) (w 0x23a43d98d5a81af 0x35c1ed825f1706 0x30cc3f380dd022e 0x4dc0fc40d78086)) (q (w 0x6f44d686ad0c7e 0xebc2b18735049e 0xe2c0618483091a 0x1fd439c837306b6) (w 0xca419188011ac6 0x19406b847708e6 0x4408b873d01ba 0x1960218c330fce))) (q (q (w 0x1274352887d0151 0x15a41c58a69049e 0x1cec24281fb0b5e 0x1941ee8a330966) (w 0x4402187f90fce 0xe640cc40a9822e 0xc04126806b05c6 0x30c1d8891306fe)) (q (w 0x1ab4316863f03ee 0x30cc0088137093e 0x1f9c08b806507ba 0x1cec24280a90086) (w 0x28cc25987370e6a 0x1ecc03d80110ff2 0x30cc032811707ba 0x247a054c0430fce)))) (q (q (q (w 0x443fc80a9031a 0x45c1ee87b300f6 0x10c3f38c3300ca 0x1ac0ce84a08153) (w 0x24941808545049e 0x12cc39a82d705c6 0x1ec00887f912ce 0x19408b83dd0f66)) (q (w 0x35e02187e71866 0x66206ec70b0021 0x18b408b81370d46 0x13e42b485bf0dfa) (w 0xc0439c891f00d6 0x37412682d701ae 0x1ec39a848f0152 0x30cc20685d70f66))) (q (q (w 0x1f9c03283dd0902 0x45c00887f90e7e 0x13aa03dc0430e6e 0xe2c12682d705c6) (w 0xc045c484ee8153 0x5d206bc2d705c6 0xec41d780c3049e 0x7ec06b824d06fe)) (q (w 0x1ecc24080a90b5e 0x1ec13d84910e6a 0xf7451984b31866 0x10c3fc87e700ca) (w 0x35ba06bc1170022 0x1aa206ec2d705c6 0x120c12781fb037a 0x1c2c1d785af0ac6)))))) (q (q (q (q (q (w 0x374126835b0716 0x1ecc2408011026e 0x1941ee827b0e6a 0x10c3f38c33022e) (w 0x1e2a06bc07b01ae 0xb8c18084f10242 0x247c1c5824d05ae 0x1ec13d87b301ae)) (q (w 0xf742408c330022 0x45c03280430fce 0x23a43d980cc80f7 0x30cc03d8b351706) (w 0x1f9c08b806507ba 0x277c48f407b8086 0xc8c400837f0716 0x1941ee807b0652))) (q (q (w 0x4402187e71866 0x1c40eb4011822e 0x24241b188f68087 0x179a032c3d71666) (w 0x255203dc0e501ce 0x85206bc24b06ba 0x229c3bc40dd99f2 0x38405e802a822f)) (q (w 0x130456e402b81be 0x56e27c84e2829f 0x130425481510e11 0xd6c4e3415198b6) (w 0x35a0bac3dd13e6 0x6fc0ef418d922e 0x284c43d41d7817a 0x7d6395875a83bf)))) (q (q (q (w 0x2b7a13dcd2b0ea9 0x1c6c39c84f90bba 0x44398872d0e6e 0x176c2ee877486db) (w 0x1cb44a787368713 0x24a463e43918e62 0x34843994393887a 0x176c1118b9a872b)) (q (w 0x1d2c38e8cf902da 0xe6600887470e9a 0x4407482231709 0x444e187288757) (w 0x118e15183aa87ab 0xf5423189c30eb1 0x118c39444a18022 0x118e25085db0eb2))) (q (q (w 0x1d5c38f84f90ded 0x238a250c0110712 0x1bd4271845d041a 0x1f0c3cc88bb0d0e) (w 0x4427c85dd18de 0x1356008894a8973 0x27da277c9691761 0x114228ec01118b2)) (q (w 0x2a7424682e30e16 0x14c6074851c8a3f 0xeac39485db12f9 0xa8c22e816d104a) (w 0x14721d5c0110212 0x1c943b882230bb6 0x1c6a1d5c1090756 0x17f439b851d90ae))))) (q (q (q (q (w 0x267c1a283f30d12 0xeac0ba8929141e 0x1034604872d0212 0x5d639f87310022) (w 0x114423b89ab0cbd 0x147c4cf837f1806 0x5d61c98c0902ea 0xe4e12382490891)) (q (w 0x30d427289f907e1 0x1a0432082a302da 0x11b22a8c0110d62 0x44187807114de) (w 0x16762bf89b68acb 0x4409b86290335 0x12341718d4e8b43 0x143c09645d7953a))) (q (q (w 0x17fe2a38545099a 0x18a6224837f133d 0x18a431ac2dd0d9d 0x13942418d368c77) (w 0x25f41c888c3068a 0x4439b840d02da 0x190639687370546 0x62e50789f30315)) (q (w 0x6c41c78c011a0d 0x1c2c22486350cb3 0x5d4320818b091e 0xb7417189048317) (w 0x62c2ef87328c83 0x1904314418b82ea 0x5d40c585d70726 0x18a432c863a8c53)))) (q (q (q (w 0x5d40c585d70726 0xb5c66d863482eb 0x1405883b28317 0x6e408d8cb68767) (w 0xb9617282e305ba 0x1f4a0bac1750e61 0xe2c2b185af0766 0x5d439f43b386fe)) (q (w 0x1cdc15184b882eb 0x88c29844b98e72 0x18a61a283908a63 0x12e620684b90e59) (w 0xa844ae463b82ea 0x6ac25a89331906 0x1c3c11089630de2 0x9e419b827b060e))) (q (q (w 0x20442b985710902 0x34a408f8bbd1186 0xe2420684a112fa 0x443aa87590eae) (w 0x34a42cc896284f7 0x1d44008830d132a 0x1d5c3ac875504f6 0xe24206863b0e82)) (q (w 0xcdc240427b82ea 0x4e609c883a8543 0xe2420685310e35 0x49c54a463b82ea) (w 0x14941b98a9b125a 0x110421e8a9d091a 0xf3437f4373823e 0x3ac14f8571040a))))))) (q (q (q (q (q (q (w 0x28741a283f307e2 0x9e41438715075e 0x1d243b4824d0662 0x19bc4be8825060e) (w 0x72a1e6c0110f86 0x29cc092465986ce 0xa7c28181ab0ae2 0x287429785350bde)) (q (w 0x1c3407680eb096a 0xfcc1f887350e5a 0xcdc14383af068a 0x1b941e68bbd04f2) (w 0x1e64412866f0d8e 0xc1c1b9897d0f86 0x10f4220811f0902 0xe2413d840d0c76))) (q (q (w 0x6ae39e801102ea 0xf2414f82570271 0x1cb414684590273 0x3ac39987390e6a) (w 0x267c1a283f307e2 0x25f44128393081a 0x1c1437587c30fc2 0xe2413d81ab0bae)) (q (w 0x1cc439e801102ea 0x110404b85aa8357 0x346c66b4097887a 0x1f4a13dc0110ede) (w 0x1d8c2b3828d8162 0x137448f429f8762 0x10346048109138e 0x1fbc22e43738022)))) (q (q (q (w 0x156425643cd89f2 0x12b626382651896 0xdb60ba851f06d9 0x25c69a84ad0901) (w 0x10f4220811f177a 0x1ce204bc1ab06da 0x175c25c436d981a 0x196204bc175012e)) (q (w 0x16bc2af8561040e 0x1c9c1e68724887b 0x4241b982230e3a 0x18a414f43cd881a) (w 0x10f42b483cd177a 0x25c0d5840d091e 0x47c664429f82ea 0x16ac6048291079b))) (q (q (w 0x22241b944ad934a 0xdce0ba81ab012e 0x3004031822b0181 0x1564066800301ea) (w 0xa1c3e683af06ce 0x47c5de84811896 0xa7c256857f06e6 0x18e04b81ab02ea)) (q (w 0xd142ac84eb0721 0xb8c16b891f133e 0x18c1c983b3049a 0x6ac0ba840d012e) (w 0x17740ba873880c7 0x18e39f873100c6 0x128423184b312cd 0xe641d5875502da))))) (q (q (q (q (w 0x11cc1dc840d0a3e 0x1c9a04bc06307ba 0x1c8c1ea84b5120a 0xe22060c5310e52) (w 0x1d5a060c0c1120a 0x176c102886b120a 0xb8c06087590ea6 0xf6c6138909012e)) (q (w 0xee4206847307ba 0x1d8204bc01100c6 0x13e467340c1943e 0xb941ca894a81eb) (w 0x25c3994175881a 0x441dc81748357 0xa7e4ca873882eb 0xee42ef872d02ea))) (q (q (w 0x113422481ab081a 0x1cfc0318385012e 0x253c5d8872480c7 0x444be88250022) (w 0x5d61328016812f 0x1c820d5c0110f31 0x3a412787270efa 0x19bc1a2845d075e)) (q (w 0x25f43e18097104a 0x1c7204bc0110546 0xb963a1874118f6 0xec431180b10acd) (w 0x25f44128d4c86e7 0x29da1c4c0110212 0x2a0422543938a16 0xe6654e848d05c6)))) (q (q (q (w 0x1ce21d5c2471685 0x112a1d9c72d061a 0x1fe44cf864106fe 0x44277872087ab) (w 0x25dc3de85348893 0xc344ca84b50792 0x1ca4393872308b2 0x1b1c3438bb105ca)) (q (w 0x11843cc87c30d1e 0xe2439842e58022 0x5d21c4c40d105e 0xe2421d87f91252) (w 0x5b410b438980c6 0xfcc34485fd0e6e 0xd1439880110212 0x123c2b0855f037a))) (q (q (w 0x1ada1c4c40d0712 0x17843a4444d82da 0x17843ab44598e96 0x26444bc44638eb2) (w 0x4244a644a18762 0x1cf2256c7310022 0x12841a284ad0bc2 0x34d424744a18e72)) (q (w 0x924123855f0973 0x10341c484a089bb 0xe4641783908713 0x13741a28443081a) (w 0xe261c4806314be 0x1604126838f0c69 0x128603183890b06 0xa8c226849b0e69)))))) (q (q (q (q (q (w 0x19b439b872d02da 0xfcc34486850c5a 0x1cc40088be70212 0x4842478373068a) (w 0xeac49487e302ea 0xe242c0840d0942 0x25c39b417580c6 0x1fe439888310e5a)) (q (w 0x25e0ba8063081a 0x1ce2226c4b906e5 0x12b424dc73d0bc2 0x25c123844d068a) (w 0xe242c0840d02ea 0xd141c8409780c6 0x110c2c0840d089a 0xe240318097088e))) (q (q (w 0x2aec11f8392812f 0x5d62858a9d07aa 0x2a740ba83ab07a9 0x2c42b141758a16) (w 0x48404689d90ad2 0x34d414384810222 0x2a6a046c3b1075e 0xe26246826516e6)) (q (w 0x12b2150c1210541 0x1da2046c08d068a 0x2321c8c76b0bc2 0x10fc21d87f90936) (w 0x18c04b8175081a 0x20c41728448811b 0xdfc22582c70e62 0xeac1cc899f068a)))) (q (q (q (w 0x16d42068175011a 0x236031809709b6 0x142c5538a9f0499 0x1ce44d6873482eb) (w 0x4438286eb0e7a 0xebc1b9824f0906 0xe2422181751062 0x111c222822f049a)) (q (w 0xb9604b8063011a 0x1ccc07581391329 0xfcc39e87390e6a 0x1c1434386eb07e2) (w 0x44418872d0f86 0xe2417283450e62 0x8bc0ba824d04f2 0x2342218447088a))) (q (q (w 0x2360318097081a 0x1294126837f075d 0x301424782e3098e 0x81c0968c531656) (w 0x205c2d58943087a 0x236031808d0af6 0x1ccc04bc3db0ff1 0xe5209cc063011a)) (q (w 0xee4206894b14f2 0xe141f482950f26 0x234417801108c2 0x1cb20bac13908c2) (w 0xee42068175053e 0x2e1209cc139011a 0x1c8463080e902da 0x5d600883dd0ebe))))) (q (q (q (q (w 0x1a3c2fe855101b9 0x11ac06ec16d0d36 0xa7e00887471a46 0x1c94172c0e90c0d) (w 0x376008868f01ba 0x11ac233830d1a49 0x9ea14fc011053e 0x17943a4872701d2)) (q (w 0x5d42a080dd053e 0x22f410c83b9081a 0xf74031857b070a 0x1d5a06ec08d0272) (w 0x1d043a88541132a 0xf741dc840d01ba 0x297c0318139011a 0x23409c83df00c6))) (q (q (w 0x33e4303871c81bb 0x4417241758022 0x9ec4ca872684f7 0xecc234417582ea) (w 0x440ba868f1886 0xf741dc85410e66 0x3fa0bac2190af6 0xaac05e825700f6)) (q (w 0x1af435f86630c2a 0x25dc34b81790a0e 0x184c334884d0966 0x1a6c347869518be) (w 0xc3451a81410412 0x2cac1148757025a 0x1c7c3a981150a82 0x8640ba87410ea2)))) (q (q (q (w 0xe6422588bd058e 0xf741c285b5081a 0x23409c80630af6 0x297c00880dd09b6) (w 0x18c046813907be 0x1ee63c89d880c7 0x1d92046c37f1a85 0xe144cf40bd8182)) (q (w 0x4dc3b440c186fe 0x1ddc679876481bb 0x456008894c81ff 0x30e209ccc290e6d) (w 0x306031899f0182 0x5d65c0888f0d31 0x11ba13dc011073d 0x44235429f8022))) (q (q (w 0xb9600883f4858f 0x11b21b9c01107e1 0x4423343898022 0xe7e00883a28733) (w 0xe821d1c0110749 0x441fb43a18022 0xbce00882f2874b 0xbc217ac01105e9)) (q (w 0x4417b42f18022 0xeae008844e85ef 0x26321eac0111291 0x444c743e98022) (w 0xfce00886fe87e3 0x1c121fac0110bb1 0x444be43f78022 0x112600887c2887b))))))))) (q (q (q (q (q (q (q (q (w 0xaaa225c0110e0d 0x4452b42ab8022 0x113e008898a889b 0x289a233c011150d) (w 0x444f844698022 0x11b60088a8288d7 0x2b02237c0110d21 0x443cf44a18022)) (q (w 0x12e60088bb0895b 0x61226ec01112c5 0x4457541858022 0x140e00886e889df) (w 0x1f92283c0110f39 0x444c1451f8022 0x159e00887028aa3 0x2e122ebc0111311))) (q (q (w 0x4463245d98022 0x19e00880668c0f 0x31ba309c0111611 0x4404546298022) (w 0x18ee00888d08117 0x32ba320c0110de1 0x4465e46598022 0x198e008890c8cbf)) (q (w 0xb22334c0111011 0x445cd42c98022 0x1a360088d028d03 0x21aa1c6c0110719) (w 0x443d546918022 0x1a66008897e8d2f 0x1b3234dc0111a4d 0x4434946a38022)))) (q (q (q (w 0x1a4e48b80c08023 0x30aa2c5c2070b15 0x4a42668209175a 0x13042bb41298a82) (w 0x1a9628d850d091e 0x1aac354c67d073d 0xba402284f08d5b 0x2040138009056e)) (q (w 0x4b40e4813f00fe 0x9c40dc81b1006a 0x14fc24784cd137a 0x2444352854513c6) (w 0xf742b1855f1252 0x95439a402787c6 0x1d14278829d05ee 0x19b40cb819902ca))) (q (q (w 0xe8433f867b0c5a 0x244397803597ce 0x6741ee83b90372 0x123c4de850d0a8a) (w 0x244449483e307ba 0x130428d8576808b 0x24a4488804513c6 0x22022c027068a)) (q (w 0x129c1948d7504da 0x1fe1ee84c1029e 0xf741948d53162d 0x1cd4590872c827f) (w 0x2441d0867b0f4e 0x1f4c2d684b30e5e 0x1fc09f83450772 0x1b1401385610172))))) (q (q (q (q (w 0xe82013c3dd008a 0x8fc55640458bf6 0x16941f18b0b0a46 0x24a44888845004e) (w 0x16945e580270b4a 0x6c456a4027804e 0x1b142bf812c80ff 0x15fc0ac812c829f)) (q (w 0x132c0c385ab0b66 0x304a138cca716e2 0x336c2a24027804e 0x15f44e442b78a1e) (w 0x9e39d802707c2 0x49c0ac89590a91 0x1fe4488827082b3 0x9c621d843f1252))) (q (q (w 0xba62658b950fc5 0x1304385850f091d 0x11dc5ca84510a8a 0x6c431a8271023e) (w 0x117c12a8c3684e3 0xc1c1de872d0e6a 0x1cbc259850f0a8a 0x1c2c2d58483091e)) (q (w 0x18c0d8857d1436 0x30bc09682710fb6 0x934013873b1856 0x30ac09681b10c6a) (w 0x1cec0138c2f05d2 0x9c61748027122e 0x6f4174cd0510e5 0x13c41a281650ac6)))) (q (q (q (w 0x16942478be7006a 0x278c29f814f162e 0xb8c0ce81b9036a 0x24403f824d196a) (w 0xee439d8b470e5e 0x11cc1f183dd07c2 0xf8c47a802704e2 0x1cb2013c02704e2)) (q (w 0xe7c33d866d05ee 0x53e47a8d2c806b 0x26d457685af07ba 0x150411b8239194e) (w 0x1514459824c84e3 0x129e121847908ea 0xf8c253823f029d 0x12020a7c3e107ba))) (q (q (w 0x2c82253c23f0a7a 0x1cd4396845f0cd6 0x2f9c18389c70e5e 0x304c46f847b0702) (w 0x129c1218121122e 0x2b8c2d785b30966 0x152c2a08271029e 0x245c65444a7804e)) (q (w 0x146e11e823b194e 0x9c4253814f19f5 0x53e013854b0a36 0x33c2138c91708f5) (w 0x273a253c2550d5a 0x22fa28dc32f0a6e 0x148e25c86890bfa 0xd3c08484170446)))))) (q (q (q (q (q (w 0x1504398871b0e7e 0x14de0a7811f004e 0x1cba2fdc29d06e5 0x244c5ee466b8a6e) (w 0x304c00280070182 0x13041c0836f1252 0x2b8c09085b30b5e 0xec411e83dd0a82)) (q (w 0x152c0a7866b07ba 0x29241b740c1804e 0x152c0a789dd0166 0x9d2335c0c1004e) (w 0x26441d78ae3174e 0x1cbc013854b0a82 0xf7439742758a6e 0x19ac29b82750cf7))) (q (q (w 0xb140548a4684eb 0x1c03e830115e6 0x3040908991019a 0x53c08f8c090cd6) (w 0xca446f8ae10922 0x9c2a5854104ea 0x14dc33d85370e5e 0xa8c0b6851e8153)) (q (w 0x9d667782f48183 0x120229bc0790605 0xb4c299466b996a 0xc4c34786c70712) (w 0x16bc2658b2685a7 0x10441c4467b8b66 0x5140ca46898612 0x1ab626585468d4b)))) (q (q (q (w 0x61e4f1818712c1 0x328a287c50f1849 0x204421e46b18886 0xce14b80328d6b) (w 0xb1a14bc16d089d 0xa2449f46b787a6 0xd3c08a428f851e 0x142c1c98d3a8d77)) (q (w 0x2b942628b368d97 0x1b36123824b065e 0x1742367ccdf15ed 0x1b4e2c485af03ce) (w 0x26da373ca850e79 0x266a374c4c11796 0x2d842d946ed9636 0x4dc0e386d68ddf))) (q (q (w 0xb0e21682c28daf 0x2912022c1c70089 0x71c0fc46f19356 0x1be615985aa8def) (w 0x14fa37dc7e31891 0x146411946fd9252 0x1bfe2858c108467 0x1c0627582d5139d)) (q (w 0x14c2381c84d0895 0x19f41d14531882e 0x1c1e47c843c8e0b 0x112a384c32d0a89) (w 0x104c163471d9242 0x129625285aa8e3f 0x112a391c2071a21 0x6ac4c2472b9176))))) (q (q (q (q (w 0x2f4a3a1c4f90bba 0x1eec1808303055a 0x1d1e18d83888e8b 0x20023a4c30d053d) (w 0x161e23d85d10b0e 0x9323a8c41505c9 0x4844a380d7126a 0x4ac671476394fe)) (q (w 0x10ec26188da8eeb 0x19bc22447778ff2 0x12ac5bc83028ef3 0x1c76151871c8957) (w 0xbf23bec8270e79 0xda451b478385ae 0x1e1628a840b054a 0x1f42b1838b0f75))) (q (q (w 0x1e141fd8009016a 0x26621fdc2fd060a 0xfec00e82a5157e 0x7617e83050f0a) (w 0x66a1fdc7ff0895 0xfec389c1990e26 0x4f40a985b11062 0xc9414882a5025e)) (q (w 0x2ee428a840b0ab2 0x1243e8877f0fe6 0x74001804b00f2 0x76182806b05fa) (w 0x16c61dd83bf0cb9 0x237a333c7790ccd 0x203c22d47859212 0x141a3c5c3c3053e)))) (q (q (q (w 0x1d423c7c5df0842 0x1aa4224475181d2 0x15ac2a846a984aa 0xc5418c88128aa3) (w 0xc0c1448b468f27 0xf6c03247978602 0x23c009803080cb 0xa6c257830302a6)) (q (w 0x131c13084810b66 0xb34361401387c6 0x23e39584e48063 0x25620a9cd330e7d) (w 0x113a14dc1890b96 0x177422445cb838e 0xe8c1b883568e57 0x6042764357873e))) (q (q (w 0x12442c741818ba6 0x8bc08f86b08747 0xf8c11e8ce48b1f 0x2cb44574799926a) (w 0x1e761928887101a 0x26c04e804100d1 0x1e7e15c889880d3 0xcf2057c0af1029)) (q (w 0xae43c0433d92ae 0x334c1c986fe8f43 0x1e8e3bf8cb48dff 0x1cca320c30d0c81) (w 0x1d723d4c7390bca 0x290439f47ab9082 0x1ec639b872d0e72 0x19e426a8a8d0741))))))) (q (q (q (q (q (q (w 0x47467447b787ee 0x2c8a3dccbbd13fe 0xdba3dec8011746 0xf8467f47c38702) (w 0x1f5e62087328f9f 0x16e001805b0525 0x61a149c5df0e7d 0xc4417a47dd9442)) (q (w 0xe7e063839e85eb 0xb5418147e38786 0x15ec5d547e5860a 0x7e00f807c8fcf) (w 0x34bc23f8aa10ff1 0x1d2a3f7c3290fea 0x337c46d474b8bb6 0x9344248c128fe3))) (q (q (w 0x20261e082c69007 0x34bc1c38d7b1a59 0xd742b1438788fa 0x14dc41a480b8b02) (w 0x203e1258ae48a6f 0x4a40ac57b0abd 0x92c35340138646 0x207e21a8abc8d4f)) (q (w 0x1c7a3a3c5e50e8d 0x17943a4471f8bbe 0x15b62ed856c8e93 0x16a169c5e505a5) (w 0x28944d1405b824e 0x75e10d81d6904f 0x14da0acc15f02b1 0x177c34c415f8006)))) (q (q (q (w 0x1a662f086a28a6f 0xcf2351c5170ba5 0x44c015433d8492 0x44e2f086908057) (w 0x15420ebc1fd03ad 0x179434d45518bb6 0x1961ee80648d23 0xcf228dc3290a35)) (q (w 0xb64162433d8496 0x4dc25a8882858b 0x17441718c048d37 0x20de3dd8542906b) (w 0x20e63c08b7f0601 0x192a41fc559075d 0x2d7c4aa464b8442 0x34bc556832f06fa))) (q (q (w 0x1d642ed875a9083 0x1c642ed87168eb7 0x1c661148b968e2f 0x3a40fa85db0e51) (w 0x2ff43a941f58eb6 0x1c3e3a7870f0eae 0x178639485e10e4d 0x16a393c6b50b85)) (q (w 0x18c362405b8092 0x12402685148e53 0x1d5e3eb85068e9f 0x1cf2146c28d0ac5) (w 0x1ade399882f0d6e 0x14fa421cbc70259 0x1434380854502ba 0x2edc39e415d97a2))))) (q (q (q (q (w 0x211639887330e7e 0x1cca424c20507e5 0x233467342938526 0x1cd45a7873c90a7) (w 0x2186084868090b7 0x140a0aec15d1479 0x1cf439c870d040a 0x26e2281c7330e6a)) (q (w 0xbca0c4ccab0312 0x1d5c39946b98d72 0x8c62c182308eaf 0x219e20389e10815) (w 0x21ae2758c0f09e9 0x85a439c2bb1661 0xd3c0e383a50fd6 0xe143bf8b9e8fd7))) (q (q (w 0x220e1a283a090ff 0x16ca444c2bf1531 0xe145f248919222 0x225e2bf865a9127) (w 0xafc1d88be10809 0xafe22983631322 0xb2e17882cb0941 0x9ea178c89710d5)) (q (w 0xc2c640486b9406 0xffa44bc2c7053e 0x1a8c12643ff9322 0x311c39746a394be) (w 0x1aa244cc3b90782 0x1aa63978091078e 0x1ee666483370f71 0x2424198833b0679)))) (q (q (q (w 0x201219ec9ff100a 0xcf619e89ff0656 0x9c244dc0b1039d 0x149c0a94271827e) (w 0x1f6c054890482a7 0x1df20a9c1530e72 0x21fc57048a1804e 0x228429848a98982)) (q (w 0x1fe439f89170e62 0x22ae2a58bbd0e36 0xdb42ee81ab0569 0x103402388ab0e72) (w 0x2ef438d87f90e7e 0x17f44128468808f 0x6ac1fa843d0dea 0x2ef438d89170e62))) (q (q (w 0x1ce42ee80470e76 0x195215ac7f90e7e 0x42429146558212 0x148e397834f0446) (w 0x1cf40bac1c702e9 0x11c39d82b51152 0x1fe439f89170e62 0x1c6a023cbbd0e36)) (q (w 0x1fe439f8bbd02ea 0x245c398873b0e7a 0x1bd42fe8468856b 0x1cac0d583f50d0e) (w 0x245c39887390bba 0x2ef438d87f90e7e 0x1f6c34948ab8e76 0x2a429188b387ba)))))) (q (q (q (q (q (w 0x1cfc48b8731081a 0x11c5de871b0ff2 0xad645582b50e76 0x1334126818b0259) (w 0x16bc2d9857d0afe 0x62e23a82b5047a 0x15fc266807f0259 0x1c2c23a85af0b66)) (q (w 0x62c15a8047091e 0xb6c2a4452388ee 0x18a2d3c5a70afe 0x5642d386c502a6) (w 0x1c2c12682e30a46 0x11dc23a818b091e 0x11c5de87f9122e 0x2c1c2254153856a))) (q (q (w 0x13ac2598a030906 0xb5c5ae880f137a 0x1cd448b824b05c6 0xad42a587f91142) (w 0x11c0a988b30e5e 0x1c9a0acc153198a 0x1c020c5c5690446 0x1cdc3d3849d0906)) (q (w 0x16ac333844b0966 0x1dfc4c3872d1406 0x62c0ac83070652 0x10340a988b30e5e) (w 0x1c6c39f89170e62 0x22840238735177a 0x54e15a854b0ff2 0xc1c19d8be308bd)))) (q (q (q (w 0x241427b8bba82b3 0x112c33681590e36 0x18c39781ab0dea 0x152c45081530e5a) (w 0x1cfc0238735056a 0x10345de89170ff2 0x274c659890482b3 0x54c02381590652)) (q (w 0x1cfc2068bba82b3 0x152c4508bbd0e36 0x54c48284f7056a 0x1ad423b87f9008e) (w 0xad43fc854b1142 0x14c4398404782b2 0x17745de871b122e 0x11c3fc873f0e72))) (q (q (w 0x19543984153856a 0x62e15182f282b3 0x1a2179c4f91739 0x234a017c1b3005e) (w 0x131c3fc40698a32 0x169e2bd89428a47 0x340232ac16d0d01 0x22b446b46b5836a)) (q (w 0x1c9e43e87ed117e 0x1b3e28589d10d9d 0x161a407c5a70259 0xf1c39e45879222) (w 0xc0c0268d769143 0x1272026c7b30fee 0x19dc25c449d9a62 0x239a33bc34f08b6))))) (q (q (q (q (w 0x1cc2d048ab800a 0x32463948bd82d6 0x52c0a2849e9183 0x60628981808297) (w 0x144e61282df12c1 0x1ab612688870d59 0x2c642b18aff0b5d 0x221c28a857d06ba)) (q (w 0x4b228ac2b9064a 0x32ac40b85a703ce 0x31142388a9a83cf 0x33422d3c48d04ca) (w 0x1fdc03148c5888a 0x145c2e9843505ae 0x10d64c0806285af 0x174421a836316f5))) (q (q (w 0x12bc423812d0b06 0x2d7c13284c300d2 0x1a648382d7049a 0x16ba16bc59105b5) (w 0xf0425644359a16 0x231e0b687be908f 0x233658c828f0499 0x28f2467c18903cd)) (q (w 0x7da468c50b14a2 0x1a840ff86970736 0x112c3d3849f0916 0xf921cdc3f50c7e) (w 0xf962bd88171222 0x23565e28c450499 0x46618781190959 0x1f6a381c7030a69)))) (q (q (q (w 0x134e26984d7052a 0x11f242dc5f510b5 0x11fa46cccc71746 0x67433148e78f2e) (w 0x15ec41a48ef82ca 0x23d61578880906b 0x1b5247cc67d0741 0x221c6a446d58036)) (q (w 0xaf402984f091fb 0x178c2ef8d129207 0x17402980548bbf 0x14e03c88f30562) (w 0x123a022c34f0089 0x242c2e88afd199e 0xf842bd843f19ea 0x283455a40559222))) (q (q (w 0x137439c405d9212 0x20fc53542b18e7e 0x2c344f2824d050e 0x27cc4db882d049a) (w 0x1376260851315b2 0x1340288c45168d 0x136031826905fa 0x134443877f1afd)) (q (w 0xa342d7451380c6 0xa361ad857d0762 0x325415782b702e5 0x133437742b7863e) (w 0x1bbe3f48372899b 0x16aa252c4a5075d 0x1fa623e8c030716 0xcf2014c02900dd)))))))) (q (q (q (q (q (q (w 0x206c3a3406f823a 0x251c488411d834e 0x330c48b433d88fa 0x11fa40dcca90856) (w 0xc343c7466b8cd6 0xe7e1e3839e907f 0x2d5a3cbc7970901 0x91c371431d863a)) (q (w 0x16e62dc85528dc7 0x18840e1834d0aad 0x1b0c35e86bf0bce 0x5e40a4852b0a12) (w 0x198c13f803b001e 0xfd43168ab70336 0x10f443e844b0f4e 0x526242808f059a))) (q (q (w 0x2ffa0e1c2230acd 0x10b428942cd8ef2 0xec405881ca869b 0x304c6a3835b178e) (w 0x148c416434d869a 0xdbc4ec4509919e 0x177411185d68a27 0x10d4595848e8a47)) (q (w 0x30bc284857b101e 0x1af627b8ce68a13 0x159c34683ed0e0d 0x1cea2b3c56b038e) (w 0x1af42e746bf97e6 0x176434282191176 0x17660b682a308ba 0x104620784111025)))) (q (q (q (w 0x252342c8350e75 0x25619087e500c2 0x45a35ecbc10e75 0x1b0e21b843315b2) (w 0x1c1a364c6c90e75 0x1de60e385cb142a 0x19e39e80670e65 0x1cf424d869b0e69)) (q (w 0x178c14f469b8e72 0x1bb621686ec8bc7 0x20722efc5e50bbd 0x3a411188b30122) (w 0x32a467687251816 0x1d540a88767026e 0x152c0e3881b0926 0x150401380a91a26))) (q (q (w 0x1dbc2ef875f0b2e 0x1bec04b8ab48e4b 0x1bec2168840812f 0x18c55a46fb8fde) (w 0x1d2e3a5874c8ecf 0x177639f85dd0e71 0x1d7a3a6c16d0e6d 0x1e240bf45df8bbe)) (q (w 0x1dbe498817f8f7e 0xa4c3c4c541105d 0x204e2578734901f 0x4bc09b87f90512) (w 0x25c04842898c72 0x14ec29c84810512 0x210c09681e50b9e 0x6740de874d047e))))) (q (q (q (q (w 0xa2640781b1036a 0x14e6035830317cd 0x6c40da81e10259 0x210e054877c9083) (w 0xf8c29e804708fd 0x210c3be85af0b5a 0x203c67e82891082 0x1774144c1b50362)) (q (w 0x7343f3849a9083 0xa244208bab03ca 0x145c3f88cfc8513 0x126c49485450a32) (w 0x1ddc24d47e78b02 0x1f9c2af85d1091e 0xa240e681cb0172 0x123c6a487288fcf))) (q (q (w 0x10ec3fc87770516 0xa2c29c82e88e53 0x23ec3fc87770122 0x1ca40e7889b0172) (w 0x18d409084770a8e 0x2f1c60382431282 0x1f9c09581e103ca 0x73e14481bd0e9a)) (q (w 0x79641a89110a11 0x73c2a08775039a 0x7ec2aa84e0839f 0x23ec2af83e50906) (w 0x301405880b909ee 0x72c2bd8cab106a 0x6f44188775039a 0x91c62b42e98bbe)))) (q (q (q (w 0x73c3c482e88a73 0xba614981cf8e9a 0x2a412185a90901 0x17741de85470efa) (w 0x152c0f081cc8aab 0x1df405480270486 0xa240e782e90bba 0x1fd41af88e6839f)) (q (w 0x11fc21f802e83c3 0x15440b402f8662 0x78442f849b12a6 0x1a9c096802f00fa) (w 0x2e42ee822f045a 0x1400380b1016a 0x8e411a89eb039a 0x9ca017c1cf03c6))) (q (q (w 0x73200cc1630032 0x73c0f180270a96 0x4b20b1c77d005e 0x10b420241e1836a) (w 0x1efc680873484e7 0x191c40c87ff077a 0x4b439882110212 0x78410c81bd0e6e)) (q (w 0x1d34017822f045a 0x2d405c81e304e6 0x7860b181cf13d6 0x1cb20c8c1910dc1) (w 0x1ad418383290316 0x64432181370e6a 0x191c322866d0bee 0x1b9c09687310422)))))) (q (q (q (q (w 0x8b410c81bd0e6e 0x78c139874d005e 0x73c4f580b50172 0x203c017c1e102c6) (w 0x123c666812c816b 0x2e42bd881502c7 0x3fc11689eb039a 0xbc05a81e31062)) (q (w 0x1c8c249402f839e 0x32a205ac4c102a2 0x152c57685af0f46 0x8d43be8027136a) (w 0x1daa05cc2931086 0xa4a07fc76d0bb6 0x17dc495418b9086 0x9c3a6819b0c4e))) (q (q (w 0x152c24981511a0a 0x90c0fd877d004e 0xa4c05c85550316 0x124c0a887348173) (w 0x62e14980270a96 0x62a0c8c3290601 0x26d437e41cd826e 0x12cc27b812d040e)) (q (w 0x9c242817f09c2 0x62c0ca86251186 0x6d429381cd0e4a 0xa4c0ce88430362) (w 0x1dc20c5c74d0172 0x11fa0e6c7730bb6 0x73e19484d312ce 0x95439d87670e5d)))) (q (q (w 0xa8c5f782f7090a 0x117c39741e187d6 0x78e23f8ab5060e 0x245c4ac8aa30901) (w 0x7843ad81e31942 0x19bc0e7874b00e2 0x1efc312862b1186 0x67442181b501fe)) (w 0x1c5c0d8874d0526 0x62c0e680b90372 0x1ff 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(8,4442347877523953975019148354519062),(9,1121523315909451977),(11,8892371093803142553798),(12,4706048928651060985213798170566822),(14,73450766932766704241557702),(15,1040455768401371274),(19,136905372737650),(20,82209907568657338397237255),(21,5679292591859628314865799461519377),(22,1058466322915647630),(23,15704940673),(24,37480832969659609914900520),(25,119308287025286),(26,62262926728964229587714062),(33,563012083009576977),(34,4243161012903638138902),(35,132506252452040),(38,8966158072847431033040),(40,70730683838633239379574991),(41,936862535705043083),(42,76473745663672421797535958),(43,370240508544743051130977787889309098033158),(45,6494033124652630548619),(46,9335137992517053259991),(49,1094496220117393614),(50,9335110970919221928151),(51,1117015858796429344),(52,626471111014315102174688477372),(55,123709487816849),(61,118761685926067),(63,1121528812595183789),(64,1753239),(69,63145347830456800377835441619514777626),(70,133605495578802),(71,576519582752784426),(72,1753111),(74,7637875372410832822414),(75,1139543211977138336),(83,130869245464505973024653331),(84,136905372737697),(85,8892398125847945208020),(87,120960977133715),(90,9298280541963685781685),(91,133605830647955),(92,1135039612953428097),(94,9298240005718076661856),(96,3948013103325701865486),(103,13577312604388663763017),(104,12987070831177098764368),(107,8966171583096624423118),(110,131956831289383),(122,13356005721448725045327),(127,1135039612953870465),(128,703177749821736581388625387526),(129,170438664060966),(130,101166680875153),(132,10469728283),(134,14161445043),(137,544997684231733304),(138,576511335945879578),(139,73450766923757856256327884),(140,576514084523597841),(142,34155733486815632425099278),(145,1085482423054246044),(146,222104838832168),(148,136905439977641),(153,1612355193965133865),(156,128657490829387),(157,1139547611231772903),(159,75264524637605818181296335),(164,2596455473157795774643870345019430),(165,1612345298024603689),(167,136905372737755),(168,9298280541963685781730),(169,15101305032),(172,65892213071112827923005462),(173,13356005721448724906026),(174,76473450479738995181469876),(175,114363102445707),(177,9187577555674530742444),(183,1630361895557480459),(184,1044936275129999447),(186,563016481593057309),(189,63140926257732844179407098236942032968),(190,128452353101016640017219596),(191,4243233079294842765354),(192,1139539913509404845),(193,74962330121229603585056975),(194,4722884455657577693222),(195,1121528813870252205),(196,1139547611231649965),(197,1135044011470176385),(198,73450877631245545411035336),(200,1085491219147604110),(213,3383424),(219,1121528812259319953),(221,131953543487632),(225,563016481593065501),(230,1135043461243740266),(235,229255959453725),(239,916142128071627735384957280306),(242,1139547611231690940),(243,9335174031209676865708),(244,133605830893749),(245,136354474958935),(250,9298276025714439364635),(255,224858248519724),(257,170432422887465),(275,12684951709),(280,1139544311152943261),(281,1139543211641249949),(290,220457719136328),(301,8302021240799134081227),(307,1080981022584717456),(309,8929206034605582499975),(312,616566985831266862540575596744),(314,100953866267494516076961806),(317,1540279456911474758),(326,1121529912375304405),(327,1058466323519627465),(329,16913268865),(331,70375925235738),(333,130307833176253),(335,12987084341976047943712),(336,123709555286161),(338,127007620407462),(341,827043686533867342118183862342),(344,1135039054674198608),(345,8597218685024632193230),(346,133056008265928),(347,1085496716705767562),(351,8966176086696251818199),(353,5132048863433349210006662137102540),(354,1067481769178652810),(355,12987084341976316444704),(356,4722803382066446860314),(357,6774587279018832520536411041497158),(358,4722848418062922276934),(361,15200626076826045120544),(363,9298244509318174376113),(365,132503232192680),(368,435806883542358030672054009992),(370,1558296054712582170),(371,129758144512172),(375,72846267088928949446910086),(376,9187573052624592257192),(377,13577366650333239771216),(378,12322933991431280402446),(379,1504245711217672206),(398,1058469621383405766),(409,132505379938449),(412,1085494517279621265),(414,1121520017038639249),(415,8265082710607321956496),(417,1080987070167130256),(420,34759827421229969580310534),(422,76473524293739637032812759),(426,34457559077345613054541842),(427,846853145309220564801958363154),(431,9335147004664445804751),(438,131957099831405),(441,1558296054712647754),(442,61479310120983581885907971940762877992),(451,76473598085216232627986592),(452,12987084341976316379168),(454,2596455474971368998528150712025120),(455,16174710961),(456,1117024664419311718),(457,1139543212648112304),(458,15033565217),(460,12987084341976316444752),(461,21270102386403065147255386858747953190),(462,166033436753934),(463,188024609235014),(464,1540279456911474710),(465,9335169527061703123174),(466,1558295504352788506),(469,12987016787981636993041),(473,131955220553809),(478,132506252353551),(482,133605831139541),(486,136904298856605),(490,563016481593032760),(498,76473745663670222505738424),(500,70372502683670),(504,70376865062962),(505,576527280542253112),(506,3539072),(507,3440768),(509,2482304),(510,203417436708962),(511,972895731106144394),(516,990912328102002771),(520,1747449987975569480),(525,1837521980522823709),(531,37480131907821365445066780),(538,1121530463943147736),(542,3408000),(548,3506304),(549,3473536),(550,827042477460455760500823244872),(551,70372099964954),(553,1094495670428688586),(554,563013731606028348),(555,188022998622290),(556,1117024662808698958),(557,12618090910408166268950),(558,12765628834750780792858),(559,12322888959833724805134),(561,1117024663614005338),(563,846853145309220565352855535686),(564,940939013525417482116043333661),(565,4722929492202801938461),(566,1504253408134668358),(567,4612172460518826835997),(568,972895730300936330),(589,16644964481),(590,7261360160768925175141195976376392),(592,6774587278111916776881606179225670),(594,75264635322574959376261330),(595,3800470680332000682006),(597,70126220951338424833982641),(598,576514084523606048),(603,9187568539678377894089),(604,1558296054712647709),(605,37783396483989687744757812),(607,891425031574052344718489354278),(614,1121528812863619241),(617,74961998034796980729086112),(618,576514084792107040),(622,9187573055923462791344),(631,576524531696156754),(633,1058459725174284427),(640,37783101318056363772248104),(641,1117024664420090000),(642,3911169165215450349574),(643,576514084792041504),(644,1139547611231690968),(647,9187564045425672847533),(649,8929206035155875692690),(650,75264598474127206478651599),(653,72846451650959024357851345),(654,1414216053290786842),(655,2951834876849242325006),(656,10134634639),(657,563012079183962138),(664,1094445086584561693),(667,563003285641101341),(668,1139543210634739888),(669,130307833077937),(672,16980582641),(673,968388282986668167),(680,563016481593196636),(685,1121529913650340019),(686,111834825621627465345155122),(690,38689205310393034637312017),(691,4722929499351238271036),(694,14020088512500382474269),(698,36272091640008665385730100),(699,136905574121644),(706,15772475506),(707,76473745582604878987493564),(709,136903694917813),(711,16980385949),(712,1135039612953878697),(713,1135044011537260713),(714,9298244509316563935374),(718,9187573055923462799541),(720,70375656734734),(723,8966176092743297212554),(728,1837521980254511180),(732,111830250518345513156714546),(741,70376462041114),(746,1139544860908814445),(747,70372771119130),(748,76473560583669009332428826),(750,16913399937),(751,128657893892202),(752,1117024659453255708),(753,12987052816778656350240),(755,213856219643910),(756,8486466158039661658246),(757,216055242899462),(758,213308745809960),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,138555109056627),(763,3449143),(764,8634058125027780444298),(765,1558357077675171922),(766,3547451),(767,9187564045424129376432),(770,3514641),(771,1585333595798208592),(772,216057524879400),(775,3514649),(776,3514653),(777,544988887400448032),(778,218256548134952),(779,216059672625224),(780,3187043),(781,3187015),(782,990912328437547147),(783,3219787),(784,218258695880776),(785,133605831098514),(788,28455182449),(790,3547439),(793,3318091),(794,132505983885488),(796,225206372466475030),(797,70375925317682),(799,3547447),(800,4612194984015663063088),(805,14020102025498824892461),(807,563003285842886688),(808,222656742391880),(809,195168951697480),(810,70375925317658),(811,1013428677374484683),(812,4722803382066648186909),(813,1121530463943221474),(814,224306009833544),(815,563003285909995552),(817,70371965747238),(818,1044962122311016615),(819,38689574294820702671994959),(820,70375656783886),(821,1085491219214500000),(822,3481935),(823,3514703),(825,3187027),(826,65894353330339971014918343),(827,34760011924706101771345942),(828,3449175),(829,9187564034978970435768),(830,3514711),(832,70372771053594),(833,886430358055637240948099702882),(834,1139547608681250930),(835,3514715),(836,106390194929469433955590176),(837,1085496717980950733),(838,70376462188570),(840,508960090113040416),(841,69521536658088626178605256),(843,576527279736946744),(844,544997684231667760),(845,136355549855831),(846,139104597278881),(849,9335137985368885264541),(850,1360118426768850985),(852,963840697122480207),(854,9187564032779678744752),(856,1139534413400637597),(857,2973999),(858,132506654998697),(859,1585403423309398048),(860,1634850650502807566),(861,4722884447410435317786),(862,1139547610694828146),(863,1058472919313989746),(864,1058470171944542317),(865,75264598429083513623601309),(866,9003105606939157643476),(868,1017933926738837618),(869,9335137998014946705584),(870,76473708761182573151494313),(871,76473524293741836055969961),(872,13577871061738244931632),(873,1139547609688113333),(874,114363102060679),(875,4280162595689189474346),(876,522480785942208615),(879,139104463233197),(881,9335169526511208890573),(883,139104395559032),(884,9187577559523358728417),(885,3449191),(886,626468390562259068385643585740),(887,1589821252104241226),(888,5132066196407730724170265777602760),(889,8486488679886492393677),(891,170432020135958),(892,75264635318065312367788238),(893,1139543211977171104),(895,1139543212648005808),(896,8707921672962785812686),(897,576522881690370096),(898,1932092074401251350),(899,576524531696025650),(900,1085497266461343889),(901,133605831188693),(903,6774919088359793276237139554197518),(905,11142914413083662532622),(907,1135043455203942416),(908,139104530170037),(910,4722852930459380867114),(911,12987070831177367224352),(913,136905507012789),(915,126039851738181534543962138),(917,28723617905),(929,563013732679901244),(930,8523382166934332252302),(931,12987016787981905428497),(932,12987016787981637378080),(933,1135043459364692046),(934,1916971),(935,986403230782185611),(936,1558298803491651613),(939,9298167939321503023136),(941,1135043460169998426),(945,8966171585845470650513),(951,616567890828035661192468234282),(954,9335174029561348718773),(955,9335137995815923720368),(956,8117553751127126597674),(957,1008885488952279089),(958,16913465473),(959,14832836817),(960,113813011112078),(961,995409880751382726),(962,8892344074404871397580),(963,170977279655950),(964,139104395985025),(965,316947410253449496662817112086),(966,1058459725644046478),(967,563003285104230429),(968,1139539913106628796),(969,1747449987371507729),(970,1094503917638443206),(971,8302030243050049241230),(972,136904298954953),(973,3088695),(974,9335137998014544224463),(975,1058470171944542347),(976,1058466322848489614),(978,131951059804241),(979,3481959),(980,16107962497),(981,8634112177563386011744),(982,515045322516402917370663878790),(983,1058466873409683663),(984,111230473644551600941629537),(985,972895730972352647),(986,119311240405195),(987,542264285573855104046893105174),(988,1121520013012082833),(989,116562259992721),(990,76473745650164372164190415),(991,166033168400426),(992,1094498968963571858),(993,1103514964244193426),(994,8302025744398761451680),(995,166033436835854),(996,1711436585998581813),(997,63145794622824019616750662465285308460),(998,118211527385238),(999,1139547610023633080),(1000,127008761233542),(1001,12416606354),(1002,1139543212648366288),(1003,138553499271261),(1004,1139547611231568050),(1005,1085491219751624864),(1006,9187573055923462873261),(1007,12684861564),(1008,3514721),(1009,188022998622278),(1010,113813212414094),(1012,623997043992405349193938632860),(1013,4243161012353009795098),(1014,3416379),(1015,1139543211977072800),(1016,8892344070006086434985),(1017,1013431426891784399),(1018,1139534415280070816),(1019,1040449725382910154),(1020,139103322218696),(1021,1139531116141191322),(1022,1139534415481012378),(1023,3481903),(1024,123709286916303),(1025,8892344074404670046384),(1026,1013428127618662560),(1027,94909679945352030904270908),(1028,106390195037559124419862560),(1029,1139544311086096562),(1030,139103053766856),(1032,3416445),(1033,127556637737062),(1034,1139547611231699154),(1036,481918148698914830),(1037,1121528813467689120),(1038,270243467983274006),(1039,9335169527061702992077),(1040,1139547611231699122),(1041,1094504467595583658),(1042,3416411),(1043,8486466158589753491595),(1044,968388282987126926),(1045,1139543211977187537),(1046,1139547611231748312),(1047,16644833409),(1049,1139543210634641553),(1051,968390482009923719),(1052,1067469673812541582),(1053,13208413754460270542886),(1054,128650578813027),(1055,4612194978516896579613),(1057,1135039612349325441),(1058,1135043460573380640),(1059,4722911471756710117408),(1060,70376865300568),(1061,72543814295617704243101838),(1062,3481969),(1063,1139539913106604205),(1064,1135039063399211180),(1065,109417121718475985345175613),(1066,1040445877024596103),(1067,1414199009651957786),(1068,3449203),(1069,931007081019862647212843343928),(1070,8634058125027579117706),(1072,702631916721373226),(1073,1085481323207401670),(1074,986406530055766216),(1075,8929210537655118545042),(1076,616564265231168433073143726102),(1077,12618608887587232473170),(1078,8301989711201145553064),(1079,113812742193233),(1080,1094495120403939478),(1081,986402131270672523),(1082,1139543212648317100),(1083,1918659564040838266886),(1084,206716307144801),(1085,13651153631026661179442),(1086,3416435),(1087,1085495068377948360),(1088,129207784521866),(1089,1540347076943732758),(1090,170431214977074),(1091,132505379938511),(1092,8966176086146227085451),(1093,123709823385681),(1094,196819494387782),(1095,3121467),(1096,1121523865665241272),(1097,9187559539076595622088),(1098,1058466322848465038),(1099,1010265462251925877840346210336),(1100,8966103982366392066137),(1102,13577348635934461796369),(1103,1040455773166624934),(1104,16643727447),(1105,1139543212648317117),(1106,986402131404865678),(1107,1040449725651321031),(1108,76171514204273961841959112),(1109,8966153565948462940307),(1110,139102985822269),(1111,1139544862318485724),(1112,1139531116342493384),(1114,1040455773166624902),(1115,139102986403957),(1116,139100838338653),(1117,3481963),(1118,70375657037835),(1119,172631043571738),(1120,170430141087763),(1121,3416427),(1122,1139544310683238557),(1123,166033437286448),(1124,1085481323139809415),(1125,139102986403949),(1126,1058466323519627468),(1127,1139547611231650008),(1128,76473450479738995382894798),(1129,1085497268072218825),(1130,1094503917571219660),(1131,1666395641519759447),(1132,9187491973536373014685),(1133,1085495068646342832),(1134,186372858675272),(1135,1085491220020134095),(1136,1058466323049865370),(1137,14020088508102268911676),(1138,8302003222551797006486),(1140,1013428127551529110),(1141,1094495120404332698),(1142,13577938607485915627568),(1143,97318255722534),(1144,1058469622188712090),(1146,1058470171139219594),(1147,1058469622188753101),(1148,1932092624492707862),(1149,995413729243398294),(1150,614091105900292572029103235270),(1151,968388282987135177),(1152,118211594494102),(1153,1062978718636040331),(1154,9150670557827942711496),(1155,139102785249468),(1156,123709622509772),(1160,136904298930380),(1163,123709890977992),(1164,13872528070710125060152),(1166,118211593576471),(1167,9187577558973267247304),(1170,1085491219147604166),(1171,229707772936142854),(1172,132506252378321),(1173,170432020283430),(1175,1117016417008984224),(1177,3099395317540793450536),(1178,123709823721632),(1180,1094495120471548054),(1181,133605831123122),(1182,1044962121573064870),(1183,1058466322915647686),(1184,1139544861244612796),(1187,123709823754385),(1192,563003285842837578),(1194,8634067138824709456076),(1197,132506990739625),(1198,13356005721448725102666),(1199,8597119583838905966732),(1200,1121528813870252208),(1202,132502963167313),(1203,9298244509318241820880),(1205,62871522110316105037914252),(1206,1040449725517127830),(1207,12765709902292852490266),(1209,38689205305894383349137437),(1210,1139539913509396685),(1211,13577312604388730871887),(1213,12987052816778052313120),(1219,9187577559523492823249),(1224,118761685926023),(1226,508960090381549647),(1227,118207567044679),(1229,8634058125577939419334),(1230,8892389113150192607367),(1231,8486475169637500305608),(1233,8486466158589753508040),(1234,75264635363109005894017224),(1235,1121520017039089872),(1239,626472622208528145703354466485),(1240,65894353303314524758671559),(1241,73450914556265487358607560),(1244,1139547611231781084),(1245,8671005660219488985293),(1247,1058466873409683661),(1250,9335110967620082966728),(1253,72543851153076505290539169),(1254,1139544312226996437),(1255,8707921672962785788108),(1256,1139544312227045589),(1257,123709354016928),(1258,8670983144970466771151),(1259,1139544861982859464),(1261,1013431426891849943),(1263,1040450275608510671),(1266,9298244509318241714380),(1267,123709823779005),(1270,9335151511563212128465),(1271,9335151511563212128460),(1274,126458870366247),(1277,195164521971718),(1278,4206317070394803175430),(1280,123709756670109),(1281,126457662332999),(1282,76171292766769587997114524),(1283,127558852591655),(1287,76171514199766513923891408),(1288,132506722107553),(1289,120960977158227),(1300,123709823844509),(1301,1139531116543705242),(1303,76171292834334579537576138),(1306,12987016787981905813536),(1308,172631714603050),(1309,4427736553227272642616),(1317,1139543212648267957),(1319,66498742345067554189582476),(1321,139104060407965),(1322,139104597278877),(1324,139102986149997),(1325,132506990542993),(1326,1139543212648169617),(1328,76473450484245341574242449),(1329,1666456664415027250),(1331,61147003124512628533347499552801423432),(1332,8929206035155875692742),(1333,1085494518957662409),(1334,1666456664482406450),(1338,132506990485703),(1339,132506990485680),(1340,132506722107537),(1341,76171477315286115515269330),(1342,1094504467595583690),(1343,123709823770769),(1344,1139544311555875029),(1348,1058466873409249419),(1349,9150593985088197378198),(1351,9335146996416699236506),(1352,1630361895557636173),(1353,1085470876638642321),(1355,1040450275608510665),(1357,127008761258150),(1358,73450951463264434129682638),(1362,70730683825116942402420937),(1364,8929215044004330766538),(1365,8929282601297611768013),(1366,1085491220020101280),(1368,1089990971021205705),(1369,1085495067505197165),(1370,1085491220020125856),(1372,9298244509318174605513),(1373,9335137998014946812064),(1375,121510733349021),(1377,127558852821160),(1378,1139544862318362829),(1379,1121523315238314134),(1380,136901546647641),(1381,136905572950073),(1382,1121523866068074712),(1383,1085496718383489169),(1384,120960977551443),(1387,76171514204273960835252428),(1388,136903762043084),(1389,1058466322848104590),(1392,76171514204273961841959128),(1395,103364830896177),(1396,1135044011537080521),(1399,1139539913106366621),(1400,136904701575337),(1402,8302030247448095752349),(1404,132502963200081),(1406,139104597278893),(1408,130306826453197),(1409,4206317070399232901192),(1410,1139547610023583904),(1415,10134634635),(1416,623994928667413969166757707983),(1418,1044962122311327951),(1419,8486479672687237652682),(1420,1058466323519676623),(1422,8929237562002467578061),(1423,1058462474557808840),(1424,1612345848116207695),(1425,9335174029561080512725),(1428,32039633624114613744893962),(1429,139104597401773),(1430,1103511116020621519),(1431,9150666051479267508390),(1433,76473708765686172778922184),(1435,76473708761179823500034248),(1436,1058470171206344843),(1437,1040445877025063113),(1438,10805313552),(1439,9187491979584358441120),(1442,88518270001231),(1443,121510599155912),(1444,8855450582408893153424),(1445,1049465171377447046),(1446,63140926257734053179022696360545189960),(1449,9187564043225576104141),(1451,1058460275534569670),(1453,1035947225669755014),(1459,132506990731433),(1462,1089990971155439762),(1470,1098979471732318311),(1473,8966090515553747280019),(1475,9298280541962477576307),(1477,170430141235238),(1479,8966104026902922125513),(1480,614088989948012807706455433376),(1481,1139547610023592096),(1482,136904768684193),(1484,1139544312226742453),(1488,4243165518152532951066),(1492,9335137992516986142927),(1497,74962367014719950362837190),(1498,116009685147786),(1500,1094503917571096746),(1501,14020102025498287898653),(1502,123709890822301),(1505,133605831155925),(1506,1094503917571219669),(1508,120960977551507),(1510,74961702841851407526166688),(1511,1117027412326662344),(1512,129207784546474),(1514,76473081472792229632860314),(1516,8671005660219421343883),(1517,123155772473377),(1521,9664323599),(1523,13825605647),(1524,601709891971112877298493800648),(1525,170431214977046),(1527,13355924648408021327914),(1530,124258908258418),(1531,127008760193063),(1532,1040450275608486038),(1533,1139543212648366256),(1535,12322906976431257542726),(1536,16711622828),(1538,1139547611231781052),(1541,9298172442926029996188),(1544,1139540462124204220),(1545,1085491220020134100),(1546,113809252556943),(1547,10805714972),(1548,1094498969366208720),(1549,13577348635934797389872),(1550,1121523315976634569),(1552,9298244509318174744777),(1553,103365435777184),(1554,1121528814205984944),(1558,1139544862318485692),(1559,136905506881717),(1560,9150598488137800417440),(1562,172630506700850),(1565,1121530463943221479),(1567,199018853261410),(1568,138553095626845),(1569,10469777441),(1571,1094495120471548039),(1573,136903225057464),(1574,16107307057),(1575,15503081578),(1576,170432020283414),(1577,16980091048),(1578,517973337956999224),(1581,1121528813870399656),(1582,1139547611365474472),(1585,1139543212782157992),(1587,1630433370859986986),(1588,132506722099345),(1589,1094502817254269129),(1590,1094495120404390089),(1592,103365905481785),(1594,1360215745761771534),(1595,1630371792169033826),(1597,1558298803491717149),(1599,1824026575072108616),(1600,1837537373954220104),(1602,196819561537634),(1603,106390084321065885076029457),(1604,1058466873409659027),(1606,1058466322915647623),(1607,1085487920612253835),(1608,1121530463808970936),(1609,1139539912234213546),(1613,8486515704233438339277),(1614,9335110968169972957372),(1615,1013430876934668495),(1616,1085491220087267537),(1620,1121528813467697312),(1621,1139547611231649980),(1622,1747430194014388253),(1624,199026839224427),(1628,1121520017106231513),(1629,117581244339748101895807014),(1631,170432422789142),(1632,1010267275124060900622499700743),(1636,1121520016233332893),(1637,3911169165217732329512),(1641,1139543212648169648),(1642,1085495068646301872),(1644,129207784661199),(1646,9335174031207529119901),(1647,1085495617529675945),(1648,139104596238397),(1651,1630362445917413455),(1653,1139534415615631505),(1654,9187564039927443488925),(1656,1612345298024849487),(1664,1085494517749383337),(1666,1884199),(1668,1666395090623094871),(1670,222657211752454),(1671,91882384153824787821821968),(1674,139104395698353),(1675,1139544862251368629),(1676,1950190589710745614),(1679,1139543212648358057),(1680,9664471073),(1687,1139534415481405600),(1692,166041959661582),(1694,10470162465),(1695,14631010331),(1696,100949475365906288218857486),(1698,76472638732920062094139546),(1701,1085484072322023622),(1702,12766200854575686836250),(1705,9187491979034602627275),(1706,76473561115163589048770715),(1721,1049465170840576134),(1726,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef43ad81f508b9 0x3020e7c40d122e 0x124c56140c19116 0x11fc556853d031a) (w 0x20940e780c10eb6 0xbac03881970c4a 0x1d340ce8843036a 0x73405c81b90e2e)) (q (w 0xa4c07f8c210316 0x245c028892e8173 0xca44e9847f049a 0x3fc61080b90e96) (w 0x14614988430316 0x266c376826305dd 0x1fe421d842d0fde 0x20ac3968051087e))) (q (q (w 0x8fc66a40b980a2 0x1cb402887ef0183 0x17602e88de81ff 0xa5402e8bcf0d39) (w 0x3fc39687ef11be 0x17602885410172 0x17405cc78900a1 0x92414588fc80bb)) (q (w 0x29dc60840ff89ae 0x1ae4271418b8a8a 0x66c35984e0839b 0x62a0e7c137090a) (w 0x7b20f0cb9905b6 0x158c1b580ad0476 0x1c644a0843b00c6 0x1464017812d0b06)))) (q (q (q (w 0x17417580b903c2 0x7a40f641e380a2 0xdac3bb80ad091e 0x250421d80630ac6) (w 0xbac01785830e32 0x4b402880b900ba 0x1440f0851903c6 0x7866318050815b)) (q (w 0x2e42e8858d1005 0x1cda0f1c0510a2e 0x17402881090bb2 0x1d4c1028c5483d3) (w 0x15040f487550eb2 0x171c3bb84f700a2 0x78c206842d0886 0x1cec0f080b900a2))) (q (q (w 0x339c39841e1815a 0x65c31288c30e6e 0x174175874d17ce 0x7840dc819d09ee) (w 0x24242c682c283c7 0x78c216894108f6 0x145c0f0853b025a 0x17417580510a32)) (q (w 0x3042056c0ad0172 0x2e40568051066a 0x120414a87f883c3 0x174c2a2853f047e) (w 0x1cc40848d4c83c7 0x2b40f081e283d3 0x14462980510172 0x24a42678548815b))))) (q (q (q (q (w 0x2e421d829b0ff2 0x78602880ad036a 0x24409c8a030069 0x11ec1dc83d70e5e) (w 0x73201ac2eb0d6a 0xd418387370272 0xef459e847e806b 0x200a0f1c46100e2)) (q (w 0x1743a681e3006a 0x2b1405681b50172 0x1440f085cd09ee 0x1fb469f8214806b) (w 0x34140cd41ed8c4a 0x17245b381e303da 0x2e402e874d006a 0x1441178219015a))) (q (q (w 0x8e437d403583c2 0xd602880b9006a 0x7341c089550271 0x13dc28b83070ba2) (w 0x2d9c680877711b6 0x6d439b82eb098a 0x6360c6873a839b 0x339c0e782490e62)) (q (w 0x62c29c84f70fe2 0x1894461873705d6 0x73439a81370336 0x6d401a805100ba) (w 0x7363a680b9015a 0x7343f8843b03c5 0x2e40da805d0a72 0xd602880ad006a)))) (q (q (q (w 0xd14241854f17e9 0x67400c84ae80a3 0x660cd8197025e 0x1765f38b050bb9) (w 0x1b5c0fd85690edd 0x230c27085291476 0x1efc242817f0c4a 0x17943b440ad8b2e)) (q (w 0x313405640b98eba 0x5fe01a874d0e6a 0x5fa0e6c0350f51 0x1fe41f182a1183a) (w 0x12a4097863882ff 0x1b644a38735189a 0x16940488911038e 0x13dc2b486f107ba))) (q (q (w 0x5fc2e985d10f32 0x7340f2873b0926 0x5fe39b80350e9a 0x4845c98ceb0679) (w 0x38c3fe8138839f 0x17439688190a3e 0x2e4c1838737189a 0x86401a874d160a)) (q (w 0x8e40bf41e182fe 0x20842bd816283c7 0x7860f181e082c7 0x2c062806d10ed) (w 0x7e40cd819f03fa 0x12a409781951256 0x5040e3874d0992 0x67c0fe803080db)))))) (q (q (q (q (q (w 0x2b451d84e509c2 0x1c5403680b9090a 0x177c2cb80350e9a 0x1b405c40318282) (w 0x17943bd8711015a 0x177c01a874d0062 0x19143ff88bb0bee 0x4b40e382110c8e)) (q (w 0x58c39d849303c2 0x8642da802f0e9a 0x73c0bf8229045a 0x58c39d402f839a) (w 0x1b62c18d168063 0xbe01a802f0935 0x1772056c22f0d61 0x7da017c035005e))) (q (q (w 0x56201ac1310402 0x29a439d872f0122 0x312c143850903f6 0x103421687f908e6) (w 0x5940f680188173 0x4b42488aa90b4a 0x13ac4dc85cd09e2 0x8641168229046a)) (q (w 0xf7448387b50a22 0x2e449a847d049a 0x2e4c582826700ba 0xbc2ee81cf015a) (w 0x114428682e68033 0x1762a0892900fe 0xf844e9851b0fd1 0x302c454849100ba)))) (q (q (q (w 0x53c6548ced0a96 0xbc00c8541004e 0x2ec1a880a68033 0x1b6c68c81350bde) (w 0xbc26d8375024a 0x4c43c38034804f 0x324c1264027804e 0x5ac0138be70026)) (q (w 0x16d424a859702ca 0xbc09d873b038e 0x191442c8374804f 0x9c31c82170262) (w 0x165c26d821f0436 0x71c0d385b5092a 0x9e017813b0e76 0x40420687991939))) (q (q (w 0x192409881350c22 0x1cbc01388bf103a 0xbc09d873b038e 0xd63cc824c804f) (w 0x3a4398842d1556 0x47c090871b004e 0xbc09d82390152 0x64048823d0f9e)) (q (w 0x2a42308739167a 0x1fe464e40278032 0x9c1ee8b95098e 0x6411e82390f9e) (w 0x6405485dd005e 0x5943f58730804f 0x12dc2e3872f09da 0x161c488824d0b5e))))) (q (q (q (q (w 0x34fc44088f5053a 0x47c3de8cd91672 0x124439d823d0f9e 0x1774017823903ca) (w 0x17601380190152 0x21aa03fcd051a31 0x1fc33f86db0aba 0x2f9c0e3872f069e)) (q (w 0x2e540028d72814f 0x2b61ee8a690a26 0x29c338870f0e81 0x8f43e780ad00fe) (w 0x177411c81e50e76 0x1745f380a9004e 0xd202ec0190242 0x124402e842d12ea))) (q (q (w 0x8f411c87cf03ca 0x2a401780270bba 0x9e3be80198032 0xd60318c6b122d) (w 0x6401786cb0935 0x8fc55d405d8452 0x1740178a4b0ff2 0x129c22c407f804e)) (q (w 0x1b1424184e7162e 0x160c5cc88d50722 0x1cbc06386770e76 0x178415088050772) (w 0x110c3fc846310da 0x103421f842d0876 0x64114802f0256 0x17403f81bb0242)))) (q (q (q (w 0x24245e740a7804e 0x11f44a389350ba2 0x4841148019014e 0x9c02e807f0376) (w 0x1fe54e873a80bb 0x29e0dc833b0cd5 0x1bfa054c0190935 0x2a409681b1045a)) (q (w 0x643be805d005e 0x2b6206872680bb 0x1740138d1f0151 0x1b3c1d140b9805e) (w 0x9c05c80a90d9a 0x66017801900ba 0x1504617858b15ad 0x642a08292804f))) (q (q (w 0x1cea017c0190f52 0x2a4c1ca405d8fb2 0xbc41740a98222 0x6c417340198032) (w 0x1cba017c50b0dfe 0x2e61dc83dd08b6 0x1cea05dc5410ee9 0x10fc37641019156)) (q (w 0x61c2ce812c8283 0x56600c8702829f 0x58e246851b1365 0xd3c1a384fb1605) (w 0x1a1c047837309c6 0x6422588bb0892 0x61e0d78be682ff 0x1cfa0cdc8230e75))))))) (q (q (q (q (q (q (w 0x6ee38d81cf0446 0x1cfc24182e706d9 0x16b42b485890aa6 0x1c0c29984b309ee) (w 0xfdc42c87390766 0x1ee40e6c7330032 0x6ac36381c7040e 0x6ec0e641e18032)) (q (w 0x6ac36381c70bae 0x6ee00c81e1040e 0x1ccc2e783b30da1 0x1ce40e782290b12) (w 0x80409241cd8032 0x8440c981671256 0x17bc0e6873f0446 0x1d438d81bb01ca))) (q (q (w 0x17f40f0872d00e6 0xfdc1fa86c70bee 0x640e881ab038e 0x20fc0e6873e8327) (w 0x1ccc08881ab0d8e 0x1c6c39687390242 0x6e40c980190236 0x2f9c39d8187033a)) (q (w 0x64e2b48c2c830f 0xf4c42488b909a9 0xf4c39e41bb8032 0x7461b1873a839b) (w 0x1cea0e4c1c90e75 0x158439d41e18afe 0x7962af873a83c7 0x1cea0f6c5630e75)))) (q (q (q (w 0x152c24941f5891a 0x8d62ac873a842f 0xa7a131c54b06dd 0x6416342738032) (w 0xa4e2bd873a8513 0x168a14dc5810e75 0x642cf429f8032 0xb0e1ad873a8547)) (q (w 0x1cea163c35d0e75 0xda439d42db86c2 0xba61b3873a85cf 0x14ba177c0190a65) (w 0x642df43318032 0xd4600c85c48677 0xe221adc0190b81 0x641cc435d8032))) (q (q (w 0xd8e00c85c286c3 0x14d21b3c57d0e75 0x23ac39d43698032 0xdce2a5849086df) (w 0xfa21c4c01909a9 0x26e439d43918032 0xe8e00c83f08733 0x1cea1dec9d10e75)) (q (w 0x152c53443e194f6 0xfc6540873a87d3 0x6aa21dc7950e75 0x641f941ab8032) (w 0xfd600c83f487e7 0x10f21fbc01907ed 0x64224443d8032 0x112e00c844a8893))))) (q (q (q (q (w 0x1cea227c019089d 0x24ec39d44598e16 0x118e4e6873a88bb 0x11aa234c01908d1) (w 0x152c570446b8032 0x123653e873a88e7 0x1cea248c0191699 0x152c5544493900e)) (q (w 0x129e2a58ae88937 0x1cea254c54b1561 0x152c59944c58d8a 0x135e5d9873a89ab) (w 0x1cea272cbc30e75 0x2e3c39d44eb9706 0x12de2a584b689f7 0x2c42289cbc50e75))) (q (q (w 0x1f0439d45178a96 0x14a632d873a8a3f 0x1cea256c0190959 0x2a3c39d452f945e) (w 0x61600c81848a67 0x13ba29acc3b0e75 0x306439d44ef8032 0x14f6410873a8a77)) (q (w 0x1cea2a4c9b30e75 0x64283454f988e 0x1556602873a8a0f 0x24621e2c3c50e75) (w 0x152c2c945598032 0x157e311873a8abb 0x1cea2b0cc6d0e75 0x64045456390e2)))) (q (q (q (w 0x15ee00c863a8117 0x1cea2beccab0e75 0x4ec39d457f99ba 0x16062a58b1c8277) (w 0x1cea2c1c0190cb1 0x6433145879772 0x162e00c86688b13 0xb220bdc01902f5)) (q (w 0x6434042c98032 0x164e00c868c8b1b 0x60a1c6c0190719 0x152c4d741838a96) (w 0x167e5f4873a8b3b 0x25ca2d1ca050e75 0x152c36f45bf8032 0x170e00c86968b83))) (q (q (w 0x422e2c0191775 0x152c40f40118032 0x9ae2a5826a8b93 0x159205bc0b70e75) (w 0x18c39d45658032 0x168600c85a080c7 0x1cea06bc0d70e75 0x45c39d445388a6)) (q (w 0x45600c8114822f 0x14c639d80190a61 0x4a22adc55b0e75 0x6434441298a96) (w 0x175e00c86ba8b9f 0x1cea2ecc8150e75 0x30bc39d45db905a 0x177e3b1873a8bbb)))))) (q (q (q (q (q (w 0x172a1fdc01907f5 0x643c545cb8032 0x1796391873a8bc3 0x1cea047c019011d) (w 0x6438e401d803a 0x188e00c86668c23 0x1eda312c0191011 0x1f7439d46278032)) (q (w 0x18e62a58b6c8c57 0x1c1a1c3c54b070d 0x202c39d463b8032 0x19162a587c28c87) (w 0x219a323c0190c95 0x62439d46498a96 0x79e0f3873a8313 0x1cea15fc2bf0e75))) (q (q (w 0x1c6439d464b8d9e 0x8c6118873a8cb3 0xa5a32dc0190d51 0x6442442978032) (w 0x199e00c88968cc7 0xad2334c8990e75 0x643ab42b58a96 0x19fe444873a8ce3)) (q (w 0x218228ac5150e75 0xbc439d46818032 0x1a2600c88bc85e3 0x1cea034c0690e75) (w 0x169c39d468d918a 0xf961f2873a8b4f 0x1952026c04d0e75 0x235439d46558032)))) (q (q (q (w 0x1a9e00c88ee8d2f 0x1cea354c01910b5 0xa3439d46b1919e 0x1ace49c873a851b) (w 0x1cea26ec4dd0e75 0xd7c39d4435886a 0x46600c811886bf 0xe6a02ac0550e75)) (q (w 0x64423439b8032 0x52600c81488d73 0xb32046c08d0e75 0xd3439d42cd8032) (w 0x1426284873a869b 0x1cea2b3c0190acd 0x643bc46bb8d86 0x1b0e5cc873a8033))) (q (q (w 0x1cea036c06d0e75 0x53c39d4035806a 0x58e0b1873a829f 0x98a0c3c54b030d) (w 0x13dc1a842639692 0x88c04582148a97 0xd6a045c0e9082e 0x1e9417746c5911e)) (q (w 0x30fa365c7390e66 0x1b3e39a8737107a 0xe42368c06b10dd 0x71c14b46d7838e) (w 0x10041be849a8db3 0x126e33c83f686fb 0x6f40f6445b88b6 0x47c3e28a288db7))))) (q (q (q (q (w 0x110419188048dbf 0x1b7e08f86df177a 0xf32370caf508f9 0x18a1e6c11f11b2) (w 0x104c28346ed885e 0x14640d8818a8de3 0x1e9c225422d845a 0xc4c1b04519893e)) (q (w 0x2fec68a8c2c8627 0x3fc041809a8dfb 0xce453c84cf0532 0x6e437f86a30666) (w 0x8bc2a08007000a 0x4442228439072a 0x26e62187328107 0x18fc49540838106))) (q (q (w 0x1cd40f183f5026e 0x62c19c85c7091e 0x7ec2238445049a 0x1bfc05480830fa6) (w 0x26c11783950372 0x4dc54d87348107 0x2b9c2c440ff825e 0x18fc0b680ff03e6)) (q (w 0x44410b81c707ea 0x1114223824d045e 0x2a9439640ff8e6e 0x134397817f0272) (w 0x4bc09b8735054a 0x1cdc13c8731081a 0x3b42fc8d4c809b 0x1ac0058927006e)))) (q (q (q (w 0x6841ce81f303ee 0x18b431f8687034a 0x1cc41fa84490b12 0x90c0fd873702da) (w 0x1cdc0b68589033a 0x5b42068111009a 0x1ce411780ff0e6e 0x10e42228447049a)) (q (w 0x7ec081404d8106 0x20ec0b3839a81ff 0x67439e8589096a 0x1cbc07f82430afe) (w 0x18fc09b822f0222 0x3fe1fb86eb07ea 0x1cf42c586d10d31 0x8bc121857f033a))) (q (q (w 0xbf41a285fa8207 0x7dc06187cd11f6 0x18c12f810303f6 0x112431f868701fe) (w 0x161439a813707ea 0x10e4398840d0222 0x1114223824d0e72 0x34c0fc40ff89b6)) (q (w 0x18fc09b80d39256 0x4f2081c1c707ea 0x12bc39688551846 0xee414a8995072a) (w 0x99408883e90952 0x93420681030e6a 0xd3c22b417f8e72 0x1cc40bf872f0533)))))))) (q (q (q (q (q (q (q (w 0x13407f84490cfa 0x111c21c84450106 0x18fc1fa404d845e 0x110c02687328107) (w 0x2e8406d867681ff 0x201439780e9018e 0x1cc469e871b066e 0x444216843f056a)) (q (w 0x3fc04d80ff081a 0x2dc058856281b7 0x1b6a058c51f0d92 0x8141ea40b78ad2) (w 0x3fe42c83f681d3 0x18ea0bfc34f0c75 0xd3c2c985d70b76 0x24405c4337838e))) (q (q (w 0xf0424d83a08173 0xd7219cc72f0e7a 0x1eec17f439b8dde 0x1c1422442ff80f2) (w 0xac418d8732888b 0x111e39b870d0e72 0xc14183829d0735 0x8e00d80230daa)) (q (w 0xb0c05988370199 0xe54338439b8102 0x126c2ed85028937 0xc1c01086bf0736) (w 0x1f941268291110e 0x1ecc16183ad0036 0x2041d480b3019a 0xa4620685068043)))) (q (q (q (w 0x1ccc3988c410045 0x2cc06683950047 0x1ecc1a188af068a 0xdfc0598645019a) (w 0xea41d6802107d2 0x8c06643438102 0x1732011c3450166 0xe6e591889f09ce)) (q (w 0xe6c39981cd0959 0xc1c19683050046 0x191406685430036 0x841f4837f0166) (w 0xd0c04083a9075a 0x8bc1704023976a 0x6c59585d1046e 0x5608880cd002a))) (q (q (w 0x1cc414e89510e7d 0x54066801b060a 0x2cc322837f0686 0xea41d683e90046) (w 0x1ccc1a280810042 0x2041d6834309e6 0x8662686ca802b 0x1ccc1ae8695109a)) (q (w 0x49c428843917b6 0xa9420684f7027a 0x1d3c1b9840709e2 0xae43cf80490096) (w 0x2449f8307112a 0x24fc00d8d4b0f76 0x7441ac88950572 0x2041d680b3002a))))) (q (q (q (q (w 0x2cc00d8008802b 0x8e04083ad060a 0x4dc39e84b310d1 0x1cd444e8159090a) (w 0x1ccc39c87a5189a 0x6ac36387370e1a 0x8c00182ff116a 0xea41a280c31a96)) (q (w 0x74410b8359075a 0x1cfa011c0150102 0x137c2b4836d13de 0x20f446188c909de) (w 0x2439a843d0036 0x9345da889f0e6e 0xa741fc82ad0576 0x7441ac82170046))) (q (q (w 0x5404080b3068a 0x2400d885c8047 0x20401183ad0166 0x560598b0f002a) (w 0x1ac60a8c4d0b15 0x313434c873c8037 0x33605985208047 0xc1c39c8c4d02b1)) (q (w 0x12bc25983290656 0x1ce40118734827b 0xca41c0813d134a 0xc1c191832b1002) (w 0xeb45da80cd0606 0x2cc58780150102 0x1d840d388c6802b 0x18b43af87110eba)))) (q (q (q (w 0x372011c3f50a0e 0x4dc37b40818636 0x3361fb85f70e6a 0x15ec2f3821b1959) (w 0x1b640e380e701ca 0x32fa06ec131026a 0x12cc409413d818e 0x170c097824f0932)) (q (w 0x18fc102813d073e 0x4f6224867d07ea 0x8de39780910bc1 0xa961dc840d0d61) (w 0x228409e42e18e7a 0x2d6a09ec5970e5e 0x2d416b42ff874e 0x545fc40b5984a))) (q (q (w 0xc1656c82d793be 0xf7416b431b96a6 0x22c414784fa8647 0x141a147c1d10572) (w 0xc7448443438a5a 0xe060a0847a863b 0xe6e16b877f0fed 0xe7e0fa80050abd)) (q (w 0x14ec2ad851b09ad 0x10ec0fa824908ba 0x2ac35385448753 0x93426b8bd1065e) (w 0xe7c1d4836b0b4e 0x140fa843b025e 0x195a002c6bf0006 0xd9c2d2824d05aa)))))) (q (q (q (q (q (w 0x1429484c705e2 0x1afc21d815703ea 0x140fa87d0800b 0x1c1b5855e800b) (w 0x93413082650582 0x140fa8bd10b0e 0x2ac1b385348157 0x2415e854882af)) (q (w 0x49c59784d9004a 0x26c2012c1f50a4a 0xb6c161802511be 0x2f4434b85870336) (w 0x2ac22c8249000a 0x157a012c15703ea 0x14ea012c02503ea 0x9400382c105f2))) (q (q (w 0x2ac0028bd10b0e 0x8e423e402583ea 0x1164012829b0ba2 0x7d45e886970156) (w 0x11f414389ca804b 0x18c26240ab88f6 0x2ae05584590b8e 0x9343fc829b0d39)) (q (w 0x7d405582610fea 0x1428886970a16 0x55e40087008157 0x2c7a0cdc3a70ce9) (w 0x279c2e9426584c2 0x12340ab826500fe 0x140fa80ab077a 0x269c2d285488157)))) (q (q (q (w 0x7d40cd81e507c2 0x66e23d80ab000a 0x9944e7807f048e 0x123400281f502ae) (w 0x273c17c847a80ff 0x1fc12584e508b2 0x1fe00281f5091a 0x58a0abc1f50a75)) (q (w 0x14bc46f8157078a 0x92412584e508b2 0x1fc27480ab03ea 0xb7c0cd4157804a) (w 0x55c03f824d05c6 0x14bc33288da82c7 0x7d41238a9b0516 0x1fc27480ab000a))) (q (q (w 0x23d2002c157004a 0x7d412682df1672 0x55c03f800502c6 0x116c2b48aca800b) (w 0x1512012c63b0722 0x2f24079407f8666 0x97c08040ab880e 0xdba079c2e9076e)) (q (w 0xe1454541018572 0x23dc48441578762 0x179a0b1c1d1057e 0x5fa039c07500e6) (w 0x292a0cdc1d503ba 0x12cc44841dd91a2 0x91e2b481e283eb 0x9ca124c3c10bc5))))) (q (q (q (q (w 0x9f4166424b8786 0x572132c4650822 0x864108415d83ba 0x15e014805683bb) (w 0x22d4139c34514c5 0xaf61a280b6850f 0xb06402843f08fd 0xe42166c40d0229)) (q (w 0x2ea05bc3f3016e 0x33b465440bb8452 0xb5c31c896c85b7 0xbc615d88a485bf) (w 0x1c4a0afc26102bd 0x1cf217cc06b00f2 0x2d2c13d85ab0782 0x23b213dc72f049e))) (q (q (w 0x1ce439b8c4d0f4a 0x1d942e28720865f 0x1e41ca40bd817a 0xe0c5e6433385e2) (w 0x100c0838a29079a 0xbc402082bb085e 0x1e469e83330222 0x1fcc0af404185e2)) (q (w 0x10bc69e4107922e 0x100c6be847e82bf 0x444020833302be 0x10617880790576) (w 0xbfc1f189250d35 0x6c39a415f8e5e 0x41c15d8007124a 0x1cd200dc2f10c3a)))) (q (q (q (w 0x41c03c8c4d0b16 0x30430e82f100d6 0x57c240801b0516 0x41c3f989170576) (w 0xaec20580030c3a 0x187448b87f311fe 0x1f343a7401b8576 0xbc415d801505fa)) (q (w 0x2f4040870c8183 0xbc403c802305f2 0xfd4316801b0082 0xdcc3cf81ab0dea) (w 0x18d2011c2bb06de 0xfd43168c75033a 0x97c439824d0046 0xdcc3cf80c11a8a))) (q (q (w 0x1ac203840d0736 0xd6415d836f05e2 0x1cca011c2bb0816 0x176c04881eb0022) (w 0x1045ea8b4b16b6 0x1924001872f0036 0x102c1bf8023000e 0x472008c2bb080e)) (q (w 0x1ce43868735026e 0x352c00e87330103 0xbc403c806b0022 0x1c324801b0082) (w 0x101c1bf840d0046 0x9da008c2bb0816 0x352c27b8a0f14ea 0x1e9418a84910e7a))))))) (q (q (q (q (q (q (w 0x1bd41df83c1060e 0x1cfc0d5865f0a0e 0xc00887330e1a 0x6c02082f100f2) (w 0x8c00386490e5e 0x102c203837f081a 0x19f413d40118576 0x352c12784a30d56)) (q (w 0x1ccc39a8081026e 0x120c11a82e3119a 0x443cf84f10b0e 0x19241a2840d06fe) (w 0x6c011840b080e 0x1ac03c804b0082 0xaec003800305e2 0x1cf430987328023))) (q (q (w 0x2144647898717b6 0x23420681cb0256 0x2c6459689d50862 0x20e4183845303a2) (w 0x13c40168bd906e6 0x13c15d80070f3e 0x1e008804901e2 0x1ccc38d878f0e7d)) (q (w 0x221c1ac88b10037 0x1e0418085e9060e 0xc647819117b6 0x4402480f10576) (w 0x96400583568007 0x1cbc2f689270ce6 0x7140bb867d034a 0x16842c480b103aa)))) (q (q (q (w 0x1b6422786550892 0x1cd439c816d026e 0xc24783eb0e6e 0x440718037000e) (w 0x44078809a8007 0x1c1958d3c800f 0x44024830101e2 0x11bc39940078576)) (q (w 0xd1445889d50e7e 0x13dc41c80ff0aae 0x1cdc3cf84f10906 0x13c07186d9038e) (w 0x1c18083070f02 0x3c438d80490576 0x20e42e940078022 0x6f439f8643101a))) (q (q (w 0x195414b82190446 0x38c38d8007189e 0x124001878101e2 0x22001c2bb0022) (w 0x1012003c0031912 0x265c41d401183a2 0x240c15b401d8226 0x1202011c31f0a1a)) (q (w 0x23e201bc47d0fe6 0x198c1c884490a9a 0x268a020c205018e 0xa9c0b7404990c6) (w 0xc1c55983508097 0x1e6468006809f 0x1f5a03cc42d0cb1 0x154a040c40d0ba6))))) (q (q (q (q (w 0x22dc331408d892e 0x1cfc3ef80db017b 0x3061028c4307aa 0x734621804d0179) (w 0x35a078c4610e7a 0x2a2c0ab87350a26 0x6f403d80c3110a 0x18fc0e881ed016e)) (q (w 0x29e41d9407b87ea 0x1ec3eb8607060e 0x170c34785690966 0xe5407881ab0cc6) (w 0x734060820508c2 0x1ec62040f18e7a 0x118433189950ad2 0x1cf410281cd0e5a))) (q (q (w 0x13c30340ff8e72 0x15a4259807b0fae 0x170c07f868f0dea 0x89c0d981ab0cc6) (w 0x3c410c822f0fbe 0x1cf40e682050182 0x13e23083951886 0x1ee1b280ef11c1)) (q (w 0x44c2598c690e71 0x14ac2c440c18b86 0x24ac627816d09c2 0x24f439c8483025e) (w 0x12cc39a8c69162a 0x170c060863f1176 0x8141ca83f50896 0x1184027873d039a)))) (q (q (q (w 0xcc2758c14809f 0x150c04e809912d6 0x3c61ec828c8067 0x24f2019c0330f76) (w 0x4dc39a82d70b52 0x20c49540ff825e 0x17c0d7803301fe 0xe540fd82091802)) (q (w 0xc845ab40338222 0x9a42588305042e 0xe5409781370e6a 0x34e0e380d28107) (w 0x20e04183f50c7e 0x8643ef87d70a95 0x1ec1578c9309e2 0xe740ce87370486))) (q (q (w 0x1ac60a81730b16 0x414190809500a6 0x18b40d586f50e6a 0x1344126405387ea) (w 0x16bc2d9812d06ce 0x7b203dcad90bba 0x14a07fc1c903c2 0x55449e8735026e)) (q (w 0x4b40d9809d12be 0x25460a82e901fe 0x20c03d832100c2 0xe546218033020a) (w 0xce02784610222 0x56433784b304e9 0x12cc0ac40538892 0x1ce40ce812d0bca)))))) (q (q (q (q (q (w 0x66409780528107 0x162c316873500a7 0xecc041818707ea 0x90c054819d0e72) (w 0xcc3968227025a 0x300408884611886 0x4dc0694083809e 0xfd439a863f012b)) (q (w 0x14ac1ad409d8aba 0x16b456785690e72 0x2f44241849f0966 0x16841ce81650e6e) (w 0x18b40d586f50b16 0x4dc1fb86eb07ea 0x1cc42b4845481ff 0xb540b084530b5a))) (q (q (w 0x24e04c809305ba 0x1ce42d685690e85 0x1cd426e84c9189e 0x444049806b01fe) (w 0x310c230839500c2 0x8bc3ef809d00f6 0x20c0d982430432 0x11841ca8c431802)) (q (w 0x1eb2030c111009e 0x2b642b0867f0a9e 0x1aec21b8abf091e 0x3c452780630162) (w 0xe0c1ec83fe80f7 0x42c0878a4f00b6 0x25ac1838361081a 0x34c09b8735158e)))) (q (q (q (w 0x1a3c06180d50c7e 0x1ec0d586d707ea 0x17c0d7810503f6 0x18409581270456) (w 0x13c01983951886 0x90a019c4610222 0x21da027c1b30412 0x134a02dc16702d6)) (q (w 0x21fc5a381b50fee 0x2ad433583db07ba 0x44a02fc3290fb6 0x14041774061840a) (w 0x1bc019873280f7 0x24240a989468067 0xa840a9408387b6 0x444041c08308fa))) (q (q (w 0x2012019c0330136 0x2ef4220842f0952 0x34f436f81110dda 0x1cd2049c033072a) (w 0x44c0cc824f140e 0x1ce4626872d05ea 0x12cc337862d0e1a 0x2f9c2e1844907ea)) (q (w 0xee41ee873d040a 0x1b7c049847d156a 0x4440198d3d072a 0xf5448e8c508067) (w 0x7406181f68127 0x347c1b9401d826e 0x306c39a409990ea 0x1b0c03684f70b0a))))) (q (q (q (q (w 0x332c2a9409d8452 0x31fc09240d58406 0x41e032847c81ff 0xb5a085c6a90e71) (w 0x6f42bd410f8772 0x49e69f8592823b 0x23a412f8015075d 0x4ae035858a802b)) (q (w 0x1cda039c0730bd9 0x15cc07f41558db2 0x55e2f885b081ff 0x81425689650b85) (w 0x160c176875082b3 0xe44052858c82bf 0x16ec3058167017e 0x534213824501fe))) (q (q (w 0xa7c14182cf06f6 0x3842f1828910f2 0x183434786e501be 0xfac0d583d3040a) (w 0x3e407e88be817f 0x18dc30787ed01be 0x61206fcc510c7a 0x1a92006c00d001e)) (q (w 0x6f4028400f828e 0x4dc67881f900a3 0xc2c46e846681c3 0x19e4336846d0832) (w 0xfdc2258389095a 0x3f6327873e81f3 0xb2207fc2931655 0x121c34f86511a1a)))) (q (q (q (w 0x51e21e887d1a12 0x12cc14f879b1255 0x58618b84ac829b 0x141a0b7c29b110d) (w 0xc1c55c41738f4a 0x6162068abf06ba 0x3e20c3c6b90e79 0xd145fa41918782)) (q (w 0x27ec2454199837a 0x43e087872e835f 0x72611982310259 0x5320eac7831335) (w 0x227c58a83b9025e 0xb5c397414d85ae 0xc720f0c3b90782 0xd720f5c2d704d2))) (q (q (w 0x1a104c309083a 0x3552115c79d101a 0x327c20380ab165a 0xc15c842d0fea) (w 0x245c3f98b3a8463 0x98419382fc8467 0x1724432895484b3 0x199a13ac21714d6)) (q (w 0x8244bd865d0792 0x130c255854684ef 0x138424181e284f7 0x5a432384ff0ad2) (w 0x984192801683c7 0xa0e10781f8802f 0x45a146c483011d 0x45e214842b13b6))))))))) (q (q (q (q (q (q (q (q (w 0x1bec1c389ed1a5d 0xd7c697429b885a 0x45c12d8452853f 0x15a400c411785ae) (w 0xf241e78a6684b7 0xab44f742a78d8e 0xf241e7817a855f 0x1bd420986f10c9e)) (q (w 0x5e427042b78356 0x103c310416982d2 0x103410581de82f3 0x38c2b5855106b6) (w 0xa24140817a83bf 0x1b34325417b86ba 0x174c11a88a28513 0x93211ac50b115e))) (q (q (w 0x2cda15dc7bb1052 0xfc444388fd04be 0xa2c482425f891e 0x58a145c50b0faa) (w 0x8d420042cf885a 0x1fc4068929067e 0x142c231839319a6 0xee420682be80ff)) (q (w 0x1a11ac749146a 0x1894124840d060e 0x58c20683628493 0x1b240f6848f0ad2) (w 0x1fb44088213037a 0x29d402442bf83a2 0xa3c285822b0f3a 0x38c15f40498572)))) (q (q (q (w 0xa9c30941018202 0x53a115c1ab0d22 0xbcc155414f899a 0x187c30b827d050a) (w 0xbe451802e84fb 0xa9e1ac83d9133d 0x15a407186c50425 0x2fd40f28405037a)) (q (w 0x16cc33d82b283cb 0xf7c4e28ad88427 0x155c2b48345094a 0xaae24182170aa6) (w 0xd144f78b010b99 0xace2a985570ad2 0x48423e82a1122d 0xed41ac88a6857f))) (q (q (w 0x27f404742dd8762 0x47c55a42e382da 0xca408f8b9085d3 0xbd610b815085e3) (w 0x245c59f42f98a82 0x16c0cb42ff806e 0x90a02dc3f50c5a 0x63e0ce818f03ba)) (q (w 0x65e15f8cb90679 0x77623f89350681 0x5a2184c29d05c5 0x10e452941698912) (w 0xc2c63384068617 0x68449343158872 0x31c40fb431d834a 0xc7e4638137033a))))) (q (q (q (q (w 0x16820b0c3cf02c1 0x15ea141c1370506 0x24120e0c1c1043a 0x1034183845309ce) (w 0xee44808389095a 0x87605886b303a2 0xc8662986c30259 0x142c03f81b50362)) (q (w 0x2334150807c80ff 0xb4003842b122e 0xb61948003133a 0x11fc0ce812b0f2d) (w 0x6c6194811f0cd6 0x5447282c30499 0x6d606180911212 0x1bb401a8a110b45))) (q (q (w 0x58c2cf82cf1942 0xdc64d88cc806b 0xb54568886a8543 0x11f423f81dd0772) (w 0x30c414a896683bb 0xdc40d86fb08fe 0xbc214ac32900be 0xb0e08f82db0dbe)) (q (w 0x7543cb82fb162d 0xca402f87db08fe 0xb9c1b9888083ab 0xae44708adb182a) (w 0x14b41a842cf8006 0x8bc3ef87d70ce2 0x8340f981fb0486 0x162c2d0819d041e)))) (q (q (q (w 0x6ac37a83f50c7e 0xb5639a81371a7e 0xbc603b85eb0c01 0x1f5c1a8400b8016) (w 0x1c2452e84f70e7e 0x6741068739065a 0x2c2c585a105aa 0x28439a873101da)) (q (w 0x2140d586f505d6 0xc742f98cc0841b 0x83c3df800f0342 0x7dc0fc81d3038e) (w 0x1ce40768283026e 0x18fc31687350e62 0x3e1fb86eb07ea 0x4dc1a8820b03f1))) (q (q (w 0x297427b873f0fae 0x1cd40dc832d0e12 0x1bd41fa863f001e 0xb3c10684db0356) (w 0x120c66c400f81c6 0x74e47083450aae 0x83606585051a11 0x1cbc4b6826b050d)) (q (w 0x71c24a80c3041a 0x154c0ed805a841f 0x1a84301848700ee 0x4d40c785f10002) (w 0x31440fc81fb028a 0x1cc407580ed041e 0x125462781c703a6 0x17f431f84db001e)))))) (q (q (q (q (q (w 0x2141fb885907ea 0x2a000c0e305d6 0x115a007c0390142 0x1b245fa872f068a) (w 0x3c0fc81bd038e 0x2140b681370b42 0x123c39a873705d6 0x1f7c123845480b7)) (q (w 0xc7c0de820b038e 0x4dc2d0800f03f2 0x16c3988d3f02da 0x112433e8735091e) (w 0x2141fa863f0c5a 0x439b873305d6 0x6b401e815a83a7 0x1824092862f0bde))) (q (q (w 0x374184403d9472 0x93438d825901ce 0x1cfc3fd83151456 0x30d410c8177007a) (w 0xe740a1813503e2 0xbac050800f0f8e 0x230c1fa85fd0c5a 0x12540718085087a)) (q (w 0x7ec0c740a182da 0x56e1fa85fd0722 0x2940e381e30079 0x50c09a815b037a) (w 0x17f431687c7073a 0x230c0d586f507ea 0x1da01ec16d087a 0x4c409a86090c02)))) (q (q (q (w 0x18fc61a81f90442 0x1de2fe816d1472 0x1dc0e382c70809 0x1ac01c87450866) (w 0xfd418a873f007a 0x38c0b6843d1186 0x5a201cc2eb010a 0x3742f889270d42)) (q (w 0xe740a1813502b6 0x230c1fa862d0f8e 0x28ac39f403d887a 0x17f461a80770432) (w 0x10141c581ec80ef 0x1dc0de81c7058e 0x39401e806b0e8a 0x28401c871b01ce))) (q (q (w 0x1cdc175808507ea 0x1cba01cc49501c6 0xf610b819b113e 0x12241f78343187d) (w 0x6b4092803d05c6 0x30d434f863102ee 0x4bc09a81f11a1a 0x3c3e3839d0286)) (q (w 0xfd42fe862d05d6 0x125439b843d1186 0x5a2007c0ed01d6 0x343449381c70d3e) (w 0xe740a1813502b6 0x230c1fa862d0f8e 0x15d201ec0ed087a 0x166c1bc82d10502))))) (q (q (q (q (w 0x1c7c378845506a2 0x90c11787df0fae 0x82c0e381bf03f6 0x6540fc81f7033a) (w 0x3c01e82f1026a 0x34fc07580ed02da 0x74c24a80390e62 0x11243f080010e6e)) (q (w 0x1bd41fa863f0c5a 0x1ccc17580850356 0xc1c1488c888003 0x3e44a893f182a) (w 0x1cd413487e30e5d 0x19f466c8483111a 0x93c1fb86eb0892 0x1ccc007c00f007b))) (q (q (w 0xb94067817880ef 0x89414e84f70c9a 0x76439c84f509da 0x24ac017816502ce) (w 0x4dc1b985930b96 0x242052c5b50e6a 0x1cba067c78d0576 0x7cc079831d0196)) (q (w 0x90c64981fb049a 0x16840ce816502d6 0x33c0358c150b16 0x1a343dd8a5d0e72) (w 0x1a1c07b822f014a 0x1b1c1fa863f0892 0x30c39a81370356 0xe5c1d8872e814b)))) (q (q (q (w 0x10541a283890772 0x1a1c052871b18f6 0x29606182c90892 0x2ca41aa816b0b95) (w 0xa041cb83710146 0x19c44b7871f022a 0xbac052873f0fae 0x136c22487e10d0e)) (q (w 0x1dc39887330592 0x27409640a38002 0x6e40d9873d0e72 0x414121857f033a) (w 0x20ec39c409d845e 0x17452e824f0e7a 0xa741a2830705fa 0x1c6c3a88c7b0b06))) (q (q (w 0x1b1c2248687013a 0x2761fb86eb0356 0x2ca4035816b0b41 0xa0414e83710602) (w 0x25bc38f8115060e 0x27439f87d70ce2 0x7dc0de81c703f6 0x1cd409b80a303f2)) (q (w 0x11243f0868705d6 0xb2426d83f50c7e 0x403b87310e66 0x32416f872e813b) (w 0x27e061820f013e 0x3542cd85bf0449 0x185432681c706ea 0xaa41a9895103b2))))))) (q (q (q (q (q (q (w 0x76409286330bde 0x7e46288135028a 0x172c0b3816b013e 0x12546278593038e) (w 0xfd431f82eb013a 0xb2426d83f710b2 0x403b87310e66 0xc7c058809080ef)) (q (w 0x18fc3168735091e 0x343c151409d87ea 0x15a439e862f187e 0x7b402e86090906) (w 0x5dc0a181ef17ea 0x30543e3839d05ce 0x18b4321874500d6 0x230c0d586e507ea))) (q (q (w 0x6fc0de8085087a 0xec146845c813f 0xe74035800b0e8a 0xfd431682eb03e2) (w 0x7140de816d010a 0x13dc05a836c810b 0x30543a240a38e7e 0x120c5fa845d05ce)) (q (w 0x2fc39e80a3187e 0x27c39f8857010a 0x6f40df8219013a 0x1ccc36c82970caa) (w 0x10f446183f50bfa 0x21603b87370002 0x27e39981bb0e79 0x1742be83450599)))) (q (q (q (w 0xe7202ec731013e 0x197403585f30262 0xc1c14083710602 0x1bc41108115053a) (w 0x1cfc3eb896f0e3e 0x6f40df821900ba 0xb2436c82970caa 0x1f8434387330e62)) (q (w 0x1cdc1fa862d0892 0x603b8001010a 0xc1c02ecc8d00f9 0x2b6c203840d0a0e) (w 0x1cf203bc2b90006 0x1e94124850b08e6 0xe6c46685070e5e 0xd143d78b01081a))) (q (q (w 0x13c424183730aae 0x71c2e5816509ea 0xfdc42c84490fc2 0x79c39e40858572) (w 0x103412483b9109e 0x1e940b9872f095a 0x11243f08049051e 0x12fa024c5850572)) (q (w 0x149c0d186690d5e 0x162c28384ad18fe 0x1f4183827f1a32 0x24fc24f888d00d6) (w 0xf409b8483112a 0x1cd4024873f19b2 0x1dc07180850b0a 0xc1fb86eb07ea))))) (q (q (q (q (w 0xe8c397403d8e1a 0x65404485068093 0x1c6c06e80fb073a 0x18b40b68c35062a) (w 0x10f446183f50bfa 0x1de0e380e30e1a 0x1cd436784850b71 0x1cf42fa887880fb)) (q (w 0x8204fc1ab0dca 0x1f404f82f90146 0x71c03b873f186a 0x6ac36383f50bfa) (w 0x10f446183f710b2 0x1b9a03bc7370e66 0x224397822d0d72 0x231c2d080b1189a))) (q (q (w 0x5b43868735091e 0x5cc1dc8016813f 0x62401840178712 0x1cbc0e580cb0672) (w 0x19642f8834505ce 0x103420d84050022 0x39c072809f002e 0x9e40b683150e36)) (q (w 0xfd431687fb0a66 0x38c01e843d1186 0x12b41df8c80802f 0x22439785f30a0e) (w 0x1684058819f0346 0x18b439a848f118e 0xfd42fe816d1472 0xe24312810e8063)))) (q (q (q (w 0x1e92052c4490fc2 0x1ae412683071572 0x101c163872f055a 0x29420684050022) (w 0xa7400f88a4816b 0x28c61f84e30906 0x5b401880b50e7a 0x38c03b80170e7e)) (q (w 0x1c34001843d1186 0x4399803d0e6e 0xa7400f8838802f 0x13dc61f84e30906) (w 0x1034052407782da 0x1dc2aa85d30e7a 0x27c0de82190c86 0xfd431682970caa))) (q (q (w 0x1de001843d1186 0xa74136845d1a95 0x30fc27180090906 0x1f2c2de80ef0e72) (w 0x1bd436380a5016a 0xc21e88c30356 0x125439f822102da 0x120c0a88020816b)) (q (w 0x2d439e80a3187e 0x215c01881bd0e36 0x1dc39f82970caa 0xf439b80170db2) (w 0xfd42fe87330e1a 0x10f446181ab0d8e 0x103452c40178002 0x160c28382ef0e36)))))) (q (q (q (q (q (w 0x1b1c3d28739189a 0x204052403d8356 0x2641b9873d18a6 0x142c01785410b82) (w 0x1de3988733007a 0x33409b80d91255 0x32c0a340818e6a 0x1cbc1a780250776)) (q (w 0x125405282d70e7a 0x1bc41dc83190102 0x1dc39f87d70e3e 0x18fc22487e1038e) (w 0x5c398873307ea 0x20626d80010e1a 0x12cc29f816f0df9 0x142c0178483093e))) (q (q (w 0x4dc1fb86eb007a 0x1e4a04cc5850e6a 0xadc1e485991976 0x1c7c64383f70dd6) (w 0x17fa05ac4490fc2 0x1cf4013c027071e 0xc1c1dc8023016a 0x1f5c338871f02e6)) (q (w 0x1cd409b80990e7e 0x1f8426d80810b0a 0x5c39887330892 0x2232040c0010e1a) (w 0x121409b80998292 0xfdc37587350d9e 0x2d60b6843d1186 0x18ec27185690ba9)))) (q (q (q (w 0x230c20683ed07de 0x150439e40bf887a 0x2fc28380a50f4a 0x8640b685b5016a) (w 0xfd42fe81c7186a 0x1ce40a8873c819b 0x1f5c643807d014a 0x1b6461a80cd0e7e)) (q (w 0x11243f08217038e 0xfdc42c83f50bfa 0x1cc4399843d1186 0x1ae2066c7370e1a) (w 0x231c2d0872f0112 0x1cf40b6873504be 0x1ad43468886819f 0x196438d812d045e))) (q (q (w 0x33c052840d082a 0xf42a0822d0e7a 0x1c3439883f50c5a 0x231c04485a0819f) (w 0x53c39e408982da 0xc1c0448735014a 0x1c7c37881730772 0x334067873f0fae)) (q (w 0x1cc438680810e6e 0x18b422487e10e66 0x600b800107ea 0x111c19884830d81) (w 0xb5c39a84b5093a 0xee41e4841d0e5e 0x19c28386b902c2 0x1cf43d287390e7e))))) (q (q (q (q (w 0x1bac0d586c705d6 0x321c39f401787ee 0x206398870d0e72 0x1cbc066c3070495) (w 0x28d412a82ca81ab 0x39e1df83bb061a 0x1a42075ca030fc5 0x3ce39680ef81b2)) (q (w 0x81439e8ad90425 0x5c433340fb83f6 0x2c8406584b30be2 0x1cfc07d872f1182) (w 0x3cc39c868b005e 0x1f84396868906e6 0x7e41fb86eb0892 0x18fc49581fb038e))) (q (q (w 0x3ce39a813707ea 0x1cb439980ef0e71 0x1cfc06c864e81df 0x3cc39880ef02ba) (w 0x71c31f81f91256 0x1ccc39a813707ea 0x24a06cc00106e6 0x1cbc24386a103fe)) (q (w 0x5fc2a98221068a 0x12542b5856710f6 0x21641fa863f038e 0x73434840ef87ee) (w 0x3ee396873901e7 0x1b4c15581810259 0xd9405783b0820b 0xd1453184b0815f)))) (q (q (q (w 0x24137899108e2 0x41400d8a89015e 0x4b2004c3f710b2 0x160c369871b15de) (w 0x1cbc00487311882 0x103407d8af10786 0xecc3488a350772 0x71c39980d90e72)) (q (w 0x439684490fc2 0x314c0c985528013 0x2be68f802f0906 0x31fc32883710711) (w 0x21ec2a984870d3e 0x216439e897b0bea 0x1f8439f820907ee 0x8ec28741058892))) (q (q (w 0x154c2b48c910aee 0x15742608c5b0906 0x216400480af020a 0x1ccc39681c707ee) (w 0x426d80d9092a 0x15bc27e85f28013 0x154c1bb89770cba 0x12d40b081331522)) (q (w 0x71c41e8691146a 0x1cb439a87390e7a 0x6ac36384490fc2 0x230c1fb88590dd6) (w 0x341a440d9887a 0x1be43978d41077e 0x154c2ab8569068a 0x20f41dc804b1522)))))))) (q (q (q (q (q (q (w 0x1ce40e38691146a 0x1f84337872d0e6a 0x230c1fb88590892 0x26461f400d887a) (w 0x1eac4fa816d18ee 0x1bac39b87610eba 0x12e21e88c307ee 0x12c006c00d01b1)) (q (w 0x12e00480010e6e 0x4e4132861b0899 0x266224866f0e62 0x12cc15888cb0661) (w 0x103410c80fb159a 0x1a4451a82110772 0x1ce41d9816d038e 0x1f8410b87370e5a))) (q (q (w 0x1b1c1fa85fd0892 0x12c00480010356 0x1f405a404b8e66 0xfdc42c81c70af6) (w 0xe7203ec43d1186 0x86c10f80e500e6 0x71c2bd86d901ba 0x1c32039c3f50c5a)) (q (w 0x2fc2b284f714c2 0xc54398813919ce 0x10f446180e302da 0x9da05fc57b0432) (w 0x1cfc0e082210be6 0x80c039871b017e 0x1f840e3857b0db2 0x1f41fa863f0892)))) (q (q (q (w 0x1cf40948c5a80e7 0x1ccc396807d00e6 0x2439b82170096 0x8d439840098002) (w 0x1ae43f084130e5e 0x1cd422485070456 0x1cba025c4db189e 0x1112039c23501ce)) (q (w 0x6bc06580bf81c2 0x95467886891182 0xfd431f84db026e 0x492065c3f70dd6) (w 0x166463f87c90c8e 0x25ec51a84f9097a 0x1cf439f87b10d22 0x11243f0872d0e72))) (q (q (w 0x3660d586f50d8e 0x1cb439e865b0e69 0x141a072c54101c3 0x1cb4348804b05c2) (w 0x1ca025c3b30e72 0x1a44378866f0fc2 0x12c39f86710892 0x1cb439987390766)) (q (w 0x12e2c2873509b6 0x22340e282570be1 0x2c4061848303f2 0x18fc3448137043a) (w 0x1ce1fb86eb07ea 0x1cc3978a030321 0x1cd4396873d04ee 0x11243f083eb0b0a))))) (q (q (q (q (w 0xe3c31a89be80e7 0x12cc1d785e515b2 0x120c446849f049e 0x32c39780b103a2) (w 0x1cfc1fb86eb00e6 0x1cd409b872d00fe 0x256c0e440738b0a 0x1cbc259871b00c6)) (q (w 0x2234678849f02be 0x1cb4285802f0906 0x1cc42c28735026e 0xfdc37584490d0e) (w 0x122c1bc8652805f 0x12cc27b849f0676 0x1c340dc8a790a8a 0x1c7c1838281061e))) (q (q (w 0xbc39f86711882 0x1f8437a86eb0b9e 0x1cc422481ab07ee 0x1cd409b804b00e6) (w 0x1cb439984db0b0a 0x1a441528506805f 0x28e4499407381e6 0xddc14281a50342)) (q (w 0xac432085fd083a 0x5b41fa86910a0e 0x1cc03fc73f0e72 0x1cb439983b30e72) (w 0x158446940738e6e 0x23c27b829d1162 0x744241848f187e 0x10f4461816d0162)))) (q (q (q (w 0x29e466f812c81cf 0x35c32c81b91066 0xc1c187840d0e1a 0x39c39786b90c4a) (w 0x1cb42a0822d0e7a 0x1472073c4490fc2 0x114c1b7818501c6 0x120c247808f053a)) (q (w 0x11243f0816d0162 0x3ce39f83f50bfa 0x95434f8489011d 0x189407c8c7f05da) (w 0x1f844bd86b90782 0x1d40ab408f8892 0x1a242d080f91182 0x18fc39a8a03026e))) (q (q (w 0x11243f0820907ea 0x28c65840758e5a 0x23c39e807502a2 0x39c39f80f30e5e) (w 0x230c0b6872d07d6 0xe3c0c54075887a 0x1c32047c22f0d86 0x1bc42b2830714b6)) (q (w 0x1c6c047873f1882 0x4e4308875109ee 0x112434380750e62 0xbc39b816d00e6) (w 0x400487330e5a 0x38c08d80848003 0xae400184070156 0x1d1c007870c8013)))))) (q (q (q (w 0x11243f08009081a 0x3e39c87330002 0xc5c01f834b1651 0x1d4463d85cb0592) (w 0x1a1c38d81090b06 0x1dc040403f8892 0x11243f0803f0236 0x1ccc26d82eb0002)) (q (w 0x3e00787310e72 0x44c39781830e69 0x1cf40e682050746 0xfe0e38739042e) (w 0x1c6c06e80a103f1 0xfd431f81c70236 0x7c42540778db2 0x2d416b826900ee))) (q (w 0xc2da82170e6e 0x189c0718154803f 0x7c39780910786 0x7e000800f0e66) (w 0x1de08d8d3f02a9 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033696288),(1,14698537099),(2,1058472921126355058),(3,1058466873409667279),(4,581898317464813771733250875424),(5,2877795668186798088202),(6,594281949503860066417032044576),(7,8855495624452211630112),(8,990912328974418034),(9,1121523315909451977),(10,1013428677844263113),(11,5111781310923520800075957163270176),(12,990912322330320938),(13,1135030261869314080),(14,108210298805175458980487224),(15,76473413536707402831650848),(16,1657456619301240940),(17,132506923425997),(18,75259875432023019672190998),(19,9187564045424666476748),(20,82209907568657338397237255),(21,5679292591859628314865799461519377),(22,1085496717913841871),(23,1058469071559737376),(24,4746653365865862977518673003282449),(25,1761313),(26,596758131813971356198897303666),(27,1013430327178813600),(28,70730683829619989119377435),(30,9335133444378949541920),(31,9150666053127259447393),(32,66528171720791),(33,563012083009576977),(34,4243161012903638138902),(35,132506252452040),(36,14362288178),(37,8855495624452144513056),(38,9335061429120135864353),(39,1121499672650973329),(40,6644457523),(41,91282422285617300163133454),(42,76473745582603780147036274),(43,370240509092378016368033973029368041185294),(45,6937351678003875156892238090084379),(46,71032472513126280408981642),(47,1085491219684516000),(48,66528037625944),(49,995415378846400626),(50,9335110970919221928151),(51,1117015858796429344),(52,626470506182407361891413753970),(54,1139542662825025650),(55,123709487816849),(57,8855491120852517142560),(58,596757829176602456795464343584),(59,1053962170377838707),(60,1139534415481184370),(61,7464236253308889878526526742724648),(62,128658296430699),(63,76171181554815510403211296),(64,106394770366084283988975648),(65,123709487841425),(68,1360145918250852369),(69,114860719424487788259270685),(70,111829918476949987696984103),(72,1753111),(73,93699684065910105492578360),(74,170432020668449),(75,1139543211977138336),(76,318540519071353937437880835157081662808136),(77,15033663521),(78,70730646936121396339556459),(79,50183488869935757775244270320963297312),(81,1135044011000389741),(82,8523328073703642333216),(83,132506251952273),(84,1085490668116574241),(85,990912328102019210),(86,126039851265291479042154522),(87,111834973452351214009081906),(88,124259512541298),(90,1053968764964331627),(91,7748177509190992330774),(92,103372345069028729326297179),(93,139104932937909),(94,1139531664621248600),(95,108210298300753606735347734),(96,7637605134989089505336),(101,1058408591507775567),(102,1585381974309789728),(103,5132029051556352944852138826932256),(104,12987070831177098764368),(105,170432020135969),(106,1585384730605133856),(107,8634067138824910782578),(108,623996742056138876508258967584),(109,139103052914721),(110,63229099565085),(111,34760048804665854431305750),(112,136354878636238),(114,1139543212312674510),(116,68727597850712),(117,1540357530223124567),(119,8522958778535406026843),(120,136903627808882),(122,13356005721448725045327),(126,1134960438518939680),(127,1139547610694393970),(128,69290776216066026246931111978350821436),(129,7718363169),(131,76473229073770815925444768),(133,113648325319812956455591992),(134,14161445043),(135,127007485272150),(137,544997684231733304),(139,8523409192380924551282),(140,53332220174353),(142,12013363260),(145,1085482423054246044),(147,119857237352508),(149,9597411376),(156,128657490829387),(157,1139547610694869106),(158,1753209),(159,75264524637605818181296335),(160,76473192207307015183794383),(165,1612345298024603689),(166,69823804979453879015858232),(168,9298280541963685781730),(169,15101305032),(172,8892123343589384847392),(173,720603431458627606),(174,9335137998015014060238),(177,8670983145520625279090),(185,1080943081916432416),(186,563016481593057309),(189,63145469517484062153582065170546065440),(190,128452353101016640017219596),(195,1116946039740956704),(198,70730462468694406227099762),(203,1121520016971530385),(204,124252465029171),(213,413),(216,1085491219147235431),(218,1013423729302978583),(219,1121528812259319953),(221,1139514067938713632),(225,563016481593065501),(230,16643792985),(231,139104932864145),(232,120410953375858),(234,72846414743959527830970528),(235,229255959453725),(238,56829365167630458233721542523000848471),(239,940946263575440282888371535899),(240,1040445321497026649),(241,114861309107808598112428077),(242,559615396757690417792672432188),(244,12766200861180407545948),(245,1058472921126330575),(250,1121520015965093993),(257,170432422887465),(262,7504776311600451459777816042815498),(265,616566985831226327944771764408),(267,15705333875),(275,12684951709),(278,16980517037),(280,9335110970919221919951),(281,8523409193480704614602),(283,7895724430837257207840),(290,220457719136328),(293,1585320400987488288),(300,1040445326933696657),(301,1103502869682610218),(305,594279228978066643760893263987),(307,1080981022584717456),(312,616566985831266862540575596744),(313,1666456670857748530),(314,42041866001037499714235459890570707059),(317,72846304045471340477096134),(318,534985032062155697479532943587712833282124),(324,76473708761182573151199346),(325,76473708761182573487063239),(329,139104933027954),(330,8892384609550565236896),(332,1540294300989612119),(333,9335106467319594090611),(335,76473192180282117944770674),(336,71032878418063697452327072),(337,1693419988130267192),(339,75264118759691102709203144),(343,626471413208890030132980998347),(344,1135039054674198608),(345,7505118023555179703296150748282930),(346,123709890822259),(350,64329081315379),(351,123709756735633),(352,1139534415212970144),(353,8892384609550498128029),(354,1067481769178652810),(355,120410819158130),(361,15200626076826045120544),(363,127008090284239),(365,1121528813467205789),(366,8523382169133892862102),(372,1085491220020125853),(377,13577366650333239771216),(378,9298280541963685781619),(379,1504245711217672206),(380,1121528814071767155),(383,9187491979033931481248),(386,1121523315238363340),(389,139104060399773),(393,12987016787981905887309),(397,1121528813870309583),(399,93702893700318979666272278),(400,1139540459640914034),(401,1121523315909517519),(407,13577938677313427341409),(411,563013181447528474),(413,1711436585663037532),(414,1121520017038639249),(422,76473450461724046782029938),(424,1711436585126035516),(430,1585320401323032608),(431,9335106467318923386994),(433,1711436585662906428),(435,136905641074802),(436,1657386792259289136),(438,131957099831405),(441,15436898419),(446,8117553800061971415155),(448,76473192207307014848250063),(452,53332488683552),(454,307045703955184262902547415072),(455,16174710961),(456,3758506006),(458,15033565217),(460,1139547610761887858),(462,166033436753934),(464,1540279456911474710),(465,8120885298),(466,1558295504352788506),(469,12987016787981636993041),(473,131955220553809),(486,136904298848413),(490,563016481593032760),(498,76473745564587181741637746),(506,432),(507,420),(509,303),(510,203417436708962),(516,990912328102002771),(531,37480131907821365445066780),(538,1121530462802215026),(542,416),(547,9298240005718076948584),(548,428),(549,424),(553,990912328974811250),(555,188022998622290),(559,12322888959833724805134),(564,114860719424487788796141597),(565,563009333156724765),(585,94909679841768689114169404),(592,6774587278111916776881606179225670),(595,1135044009322422387),(596,981902930294153331),(603,9187460451637516640371),(604,1558296054712647709),(605,37783396483989687744757812),(618,76473708734155476956676211),(622,9187564043225575850098),(640,37783101318056363772248104),(641,1117024664420090000),(643,53332488618016),(644,1139547610023657586),(650,75264524660120517112094834),(651,623994324019996184869802205299),(652,57181517660198),(657,563012079183962138),(664,68727127891997),(667,563003285641101341),(668,1139543210634739888),(670,1139547610090455154),(672,16980582641),(682,1139547610761625714),(684,1693419988130127928),(686,1135044010798555251),(694,14020088512500382474269),(698,36272091640008665385730100),(701,7181140018),(702,1139547609687883890),(704,8302021239149329752179),(705,436899197002973213),(706,15772475506),(709,6912606222),(711,16980385949),(712,1135039612953878697),(713,7718010906),(714,9298244509316563935374),(718,626472622171535567917967384691),(719,581901340000777810079152406642),(721,76170628638939238846660722),(737,66527433523256),(738,1711436585126035485),(747,517964540790104090),(748,1139547610090717298),(751,8634089657373205602418),(754,136904768397426),(761,224853617901608),(762,138555109056627),(766,3547451),(767,9187564045424129376432),(770,3514641),(775,3514649),(776,486447589735653418),(780,3187043),(785,3948067152569081397327),(788,28455182449),(789,9187564043226246914162),(790,3547439),(797,63779392602162),(799,3547447),(807,563003285842886688),(810,7181139994),(812,139102986346610),(813,117655865188431),(817,8121122904),(821,1085491219214500000),(823,3514703),(824,1135030266030063648),(828,3449175),(830,3514711),(832,85768014364714),(833,886430358055637240948099702882),(834,1139547608681250930),(835,3514715),(837,1085496717980950733),(840,508960090113040416),(841,69521536658088626178605256),(854,9187564032779678744752),(858,132506654998697),(859,1585403423309398048),(862,1139547610694828146),(875,7717978134),(876,7718395930),(879,123709488226461),(880,1013428677307007133),(881,9335169526511208890573),(883,139104395559032),(884,9187577559523358728417),(885,3449191),(888,563003285842821152),(889,8486488679886492393677),(893,1139543211977171104),(895,1139543212648005808),(900,1085497266461343889),(917,28723617905),(929,563013732679901244),(962,8892344074404871397580),(968,1139539913106628796),(969,1747449987371507729),(976,1058466322848489614),(978,131951059804241),(979,3481959),(983,1058466873409683663),(984,111230473644551600941629537),(988,1121520013012082833),(989,116562259992721),(1003,138553499271261),(1007,12684861564),(1008,3514721),(1009,188022998622278),(1015,1139543211977072800),(1018,1139534415280070816),(1019,1040449725382910154),(1024,123709286916303),(1025,8892344074404670046384),(1026,1013428127618662560),(1037,1121528813467689120),(1043,8486466158589753491595),(1054,128650578813027),(1058,1135043460573380640),(1065,109417121718475985345175613),(1067,1414199009651957786),(1068,3449203),(1077,12618608887587232473170),(1085,13651153631026661179442),(1089,1540347076943732758),(1090,170431214977074),(1094,196819494387782),(1097,9187559539076595622088),(1098,1058466322848465038),(1104,16643727447),(1110,139102985822269),(1120,170430141087763),(1121,3416427),(1123,166033437286448),(1126,1058466323519627468),(1131,1666395641519759447),(1135,1085491220020134095),(1137,14020088508102268911676),(1144,1058469622188712090),(1147,1058469622188753101),(1156,123709622509772),(1163,123709890977992),(1167,9187577558973267247304),(1173,170432020283430),(1178,123709823721632),(1183,1058466322915647686),(1198,13356005721448725102666),(1200,1121528813870252208),(1203,9298244509318241820880),(1213,12987052816778052313120),(1245,8671005660219488985293),(1257,123709354016928),(1259,1139544861982859464),(1261,1013431426891849943),(1266,9298244509318241714380),(1280,123709756670109),(1281,126457662332999),(1289,120960977158227),(1300,123709823844509),(1308,172631714603050),(1322,139104597278877),(1334,1666456664482406450),(1340,132506722107537),(1343,123709823770769),(1355,1040450275608510665),(1366,1085491220020101280),(1370,1085491220020125856),(1375,121510733349021),(1377,127558852821160),(1380,136901546647641),(1399,1139539913106366621),(1400,136904701575337),(1404,132502963200081),(1406,139104597278893),(1410,1139547610023583904),(1420,1058466323519676623),(1425,9335174029561080512725),(1438,10805313552),(1442,88518270001231),(1470,1098979471732318311),(1475,9298280541962477576307),(1477,170430141235238),(1482,136904768684193),(1488,4243165518152532951066),(1492,9335137992516986142927),(1521,9664323599),(1523,13825605647),(1525,170431214977046),(1527,13355924648408021327914),(1531,127008760193063),(1535,12322906976431257542726),(1536,16711622828),(1541,9298172442926029996188),(1545,1085491220020134100),(1546,113809252556943),(1547,10805714972),(1549,13577348635934797389872),(1552,9298244509318174744777),(1567,199018853261410),(1568,138553095626845),(1574,16107307057),(1575,15503081578),(1576,170432020283414),(1581,1121528813870399656),(1582,1139547611365474472),(1595,1630371792169033826),(1602,196819561537634),(1604,1058466873409659027),(1615,1013430876934668495),(1620,1121528813467697312),(1636,1121520016233332893),(1641,1139543212648169648),(1644,129207784661199),(1648,139104596238397),(1680,9664471073),(1692,166041959661582),(1695,14631010331),(1705,9187491979034602627275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2259379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cd42b4883d0aa5 0x216425b82d7123e 0xeac1dc823707ee 0x1cc403b870d0f4a) (w 0x1f840e38739003e 0x3c399803f0892 0x10842e2401f8002 0x1c6c08d8020807f)) (q (w 0x7c39f836d007e 0x1ccc0d586c70dea 0xfa007c00f0002 0x3134169401f89f2) (w 0x1ce407b811b084e 0x31440ed85788043 0xed41a280c30c76 0x128436e824f075e))) (q (q (w 0x8438d841f048a 0x19bc1dc81ab038e 0xddc1fa863f0892 0x8639c86910a0e) (w 0x842c18c170079 0xf0c1e883d30e5e 0x1ce434883b30b6a 0x972010c4db0e5a)) (q (w 0x31345f180290b16 0xf0c1e886610942 0x107408d827d0e1a 0x8439f801b0de2) (w 0x19bc302800109b6 0xddc0d586c70892 0x1ce434883b30a0e 0x86007872d0e66)))) (q (q (q (w 0x4b457e816d04b5 0xf4405d8af10132 0x3424a81cd0786 0x1cb439c86910772) (w 0x1ccc1d98507081a 0x1fc0108737001e 0x1cb41d980210e6e 0x62006c00f0e66)) (q (w 0x71c0b6857b115a 0x6610280c0801f 0x1cf40e687350a06 0xa600680218b0a) (w 0x1ce439a8b7d1909 0xfdc241823d0dd6 0xa409d86bd0526 0x34017800d0002))) (q (q (w 0x7341d980668053 0xd8a010c00d0042 0x108411185371592 0x1cba01ec1ab0dea) (w 0x92c20682b908a6 0x46c3d281730102 0x12c11e803d0e36 0x3401480010e7e)) (q (w 0x1ccc01084490fc2 0x16d40e6838c8043 0x1cd439e8739001a 0x111c00f8c168053) (w 0x12d437a80290e7e 0x1ce439e87350356 0xa601087370002 0x439e82390375))))) (q (q (q (q (w 0x1c6c08d8016807b 0x364052801f0fae 0x1cdc39c873d0e7e 0x401e81ab0dea) (w 0x176200bc0290042 0xf92014c53d021a 0x8f42be8685060a 0x123c039803d8472)) (q (w 0x84000806d0052 0x1cba00bc00d002e 0x1ce125804b8162 0x1c6c08d87a50102) (w 0x7e39c873f003e 0x230c00f848318ed 0x6ac21e87e10dea 0x439f87390892))) (q (q (w 0x340108737002e 0x8e437f400d8e66 0x340008017847e 0x6c57c803e803f) (w 0x1cfc0dc811b0e36 0x3a200dc1ab0dea 0x84a010c73d039a 0x1de3458cd9047a)) (q (w 0x16bc12082070bfd 0x19c40bd83070ad2 0xee41e580771882 0x1f8439f84db0a4e) (w 0x1de0d586f50892 0x1cc420680090e59 0x2632783890232 0x241e180770e5d)))) (q (q (q (w 0x6c386873f0042 0xdcc000800d003e 0xc1c003872c80ef 0x1adc0338119081a) (w 0x11243f081cd108a 0x3f4466873080ff 0xd9c39785af0786 0xbc01186ad01e2)) (q (w 0x1c3403f823f047a 0x4006801f0036 0xee45ca402f80ee 0x1cfc01080090982) (w 0x3400f801b0e1a 0x2601785850002 0x6ea00dc5b50169 0x27c067401f845e))) (q (q (w 0x1cdc00d83f50c5a 0x73400c402f8012 0x8b42a086e7005e 0x1cfa00cc735001a) (w 0x19c2017c70d0062 0x18b4386802f0112 0x6439b807d07ea 0xfa017c0090e6a)) (q (w 0x46c384871b09ee 0x6439f802f0372 0x3400081ab0dea 0x1c342598a788033) (w 0x19c08c85c3060e 0x150437381cd040a 0x64396800d045a 0xc60398670805f)))))) (q (q (q (q (q (w 0x10841e1804b03d1 0x1c3408d871b0a6e 0x1cfc03e8031061e 0x112434387e1005e) (w 0x123c39b80010e5a 0x1b9a000c0090032 0x66006822d003e 0x167410b826104f5)) (q (w 0x1ad409682290cb2 0x1cc40f08067060e 0x1504052840d082a 0x103413a401f8dce) (w 0x61c1ae80990e5e 0x1254386830f00ce 0xbe39684490fc2 0xc60dc81cd02b1))) (q (q (w 0x61c1ae80750131 0x1c34017830f00ce 0x7c396897b0062 0x2439b84490fc2) (w 0x1b9c2a08001092a 0x6438d800d045a 0x198c2db8c3e8033 0x1e4c30c80210912)) (q (w 0x784386841900ce 0x1cdc39e8031014a 0x230c00c873f092a 0x340048001087a) (w 0xe3c0668960803f 0x130418d85e50e5e 0x11243f0801f05f2 0x7e00680090002)))) (q (q (q (w 0xc40e681190e19 0x137406a40218e7a 0xbd42f2838f12c2 0x11243f080210982) (w 0x400c801f0e5a 0xa8a000c00d0012 0x71c2b5892b011a 0x600087328013)) (q (w 0x1cc40938ce10971 0x1bac00e400d8e36 0x661fa83f70c7e 0x6439783c70b85) (w 0x1ce41028735096a 0x10b408340198e7a 0x7e14d829e803b 0x2c1400e81dd0e5d))) (q (q (w 0x2aa010c42d039e 0x162a017c2b90006 0xbc018cc4d17ce 0x73c2168021023e) (w 0x8639a84490cfa 0x73c39a8b050061 0x2c8c0a98c9e807f 0x175a00ac3dd002a)) (q (w 0x154284404b815a 0xc202ac72f0096 0x47c69f8055002a 0x10f40108731007e) (w 0xaca010c735039e 0x2ec014883d038e 0x34fc02a403f885a 0x1cc421e83cd002a))))) (q (q (q (q (w 0xfdc42c8735007e 0x98a00ac021091e 0xed41d785090166 0x2ffc397824f07ba) (w 0x5439683110c46 0x73c386803f0e62 0x123c39c87350e6e 0xfdc42c84490cde)) (q (w 0x400c80158042 0x1cf4102810a8043 0x58a01fc1ab0dca 0x15601b82a113b6) (w 0x44c08083c70e5d 0x47c38d82050446 0x15639a843d00aa 0x58c2cf842f0b45))) (q (q (w 0x120c23a868280cf 0x2c40b181d100ce 0x1cf401f805501c2 0x1cd439f86290f4e) (w 0x14c438d40558e72 0x1cc439f813d0dbe 0x1c6c037803080cf 0x1cb432d806f8a62)) (q (w 0x154398803f00ce 0xfe39a873f0e7a 0xff202ac0010042 0x1ce39a883d0bea) (w 0xaa03ac3f710b2 0x24445081a9040a 0x10342128a7f0e1a 0x280438d85c50ada)))) (q (q (q (w 0x12d41798c1b060e 0x1cfc39e873706da 0x112430787390e6a 0x1cbc0d586f50d8e) (w 0x1d624780750162 0x47c37083b900c1 0x1cdc398808b0e36 0x1ce439a873f0e7a)) (q (w 0xfd42fe84490d0e 0x18603a81ab0dea 0xc4438680830cb5 0x1cb425a82b1168a) (w 0x1ce439a873d0e6e 0x402a806180c2 0xf7401b40558042 0x49c29840758542))) (q (q (w 0x88c03a80778e62 0xc203ac3cd0e36 0xc203fc735032e 0x1cd4234871b0f72) (w 0x20603f87310e7e 0x20403780cb0e5d 0x1d4396807f0e62 0x17f439f872b0d0e)) (q (w 0x1cd40d586f507ea 0x1743d0406f8e72 0xc017815308ee 0x1da02ec121023e) (w 0xc203bc71b0446 0x47c090807700ba 0x17639a873f00de 0x1cc4206893505fd))))))) (q (q (q (q (q (q (w 0xf3438d808b0b8a 0x65c20681e880df 0x1bc01887b9067a 0xc639f836d0e6e) (w 0x155c071829d0811 0x20f40e3859312ba 0x10f446183f710b2 0x354c055406f8e6e)) (q (w 0xee4435407f8006 0x10d4397834500fe 0x15a403780b103ca 0x17143988743081a) (w 0x47c38d808b0446 0x1cfc39b836d0062 0x19f424787390e6a 0xfd42fe84490d0e))) (q (q (w 0xc602e81ab0dea 0x86000802100aa 0x334c181819d0255 0x15639a83290516) (w 0xc8200bc0170df5 0x5c0ae83730512 0x5e285822d00aa 0x1b8c0da820517d5)) (q (w 0x1cf439a83290036 0x5c1fa863f0e6e 0x17604b80e480ab 0x221200dc01b0e6d) (w 0x4e469f83a50332 0x81400d80b10e62 0x1cb402e811f0cb6 0xfd4343863f00aa)))) (q (q (q (w 0x123c39a873d0892 0x6e0008021002e 0x11fc4dd81b108a1 0x156194805f13a6) (w 0x47c38d817500cd 0x4016873100aa 0x1cf439f87350042 0x2ad4397405d8036)) (q (w 0xc1c19a845f02a6 0x2f9c2c5819d0cd6 0x19bc3968735014e 0x14c4398405f8892) (w 0x1c6c1028009006a 0x216402f811f0cb6 0x6ac1fb863f0dca 0x1cf402e872d07ea))) (q (q (w 0x8400087350e7e 0xa540ea40098036 0x228425985c280bb 0x2c4379872f13ca) (w 0x1c6c102808b0e62 0x123c194805d023e 0x1cfc22486870e7a 0x1bd41fa85fd0e6e)) (q (w 0xfdc42c80730356 0x1be058865a80cf 0x1c6c32d806305d1 0x1cb403787310116) (w 0x1bd442c807300ce 0x6ac1fb86870bfa 0x1cf439b844907ea 0x18e24787350e7e))))) (q (q (q (q (w 0x6c01080010012 0x206c60581528013 0x1da00dc2db1952 0x6c08f873f005a) (w 0x1a4c609402d8a82 0xf7401a8b87054e 0x280c05f40358a82 0xd4033c72f0122)) (q (w 0xfdc03b863f0dd6 0x47c016872d07ea 0x150439a873f0036 0x11ec2658966805b) (w 0xd6194813f04e2 0x19a037c07d0e6d 0xd4396806f0162 0x1bac38d808b0e62))) (q (q (w 0x1a1c31f85fd0dea 0xfd40d583f7023e 0x1cfc39b801b0892 0xb424785410e6a) (w 0x401080090037 0x1cf400e80488013 0x814022401d838e 0x7ac1dc872f0122)) (q (w 0x1352010c5850fea 0xb0404184a904ce 0x1cc4010813d0b0a 0x762c2873d003a) (w 0xdc0f585811199 0x242454b83408043 0x23dc0248083100a 0x71c010863b068a)))) (q (q (q (w 0x3bc39840218b0a 0x7439f85f50042 0x762c284db0e7a 0x19411c879105b9) (w 0xe8c1c8872f0186 0x8142c281c7085a 0x77c25d82a28043 0x1bd442c81d70846)) (q (w 0x10f40e185230dca 0x1cfc2fa81ab07ee 0x16140e387390042 0x74102811f0e36) (w 0x37c5d040218e7a 0x81439780911142 0x80c02b402d8e7a 0x181431f821b018a))) (q (q (w 0xe445a28c4d17ce 0x1cb422483f5024e 0x1cc469f802d03d6 0x2cf438d82050042) (w 0x71c00e811f0242 0x2400084610b0a 0x2da010c73d0e72 0x45c39780911106)) (q (w 0x1cfc1dc820507aa 0x112433e801f006e 0x31345f38d38805b 0xa6c21685df006b) (w 0xe8415e8662806f 0x2441dc83a30082 0x1c3404182bf0e5e 0x1cb401b873f0086)))))) (q (q (q (q (q (w 0x1cdc39e8739005a 0xfd431684490cfa 0xf5c40082c0805b 0x4f201bc7f5027a) (w 0x1cfc045871b0dbe 0x214c32a4037806e 0x163c0f48d3f081a 0xdc396843d1186)) (q (w 0x6ac37a802d0e62 0x112434383f50bfa 0x1cfa022c73d0e6e 0xdc396804501ea) (w 0x1cf439c802d0e62 0x17f422486870e6e 0x230c0d586f507ea 0x1564087402d887a))) (q (q (w 0x2aa022c2050cc6 0x126001842d055e 0x5b4626805902f9 0x24421288a10056) (w 0x15c408b85c50e5e 0x1cfc2fa836d0446 0x1cdc02285690092 0x1b94224860f0896)) (q (w 0x2cf409081ab0dea 0x81408f871b08c2 0x18b401a873d005a 0xae016812107ea) (w 0x24243fb82d913ad 0x15a416b847907b6 0x1b9439e8045027a 0x22c39f80350356)))) (q (q (q (w 0x48438d802b0e62 0x17f437a802d023e 0xfd40d586870c5a 0x84022c7370892) (w 0x1cba010c0090002 0xc2c04d40498066 0x17d446b405789ee 0xcc09e873c80b3)) (q (w 0x25439a40658002 0x30045be851880cf 0xa4c35e80ff0906 0x1cd409b806700df) (w 0x19400083f50c7e 0x145c07540678e72 0xfdc33c803306e6 0x3222039c0490e66))) (q (q (w 0x305419387bb1126 0x24fc035858b189a 0x120c446824f112a 0x1cc065872d19b2) (w 0xfdc375873500ce 0x19e03280010092 0x34fc3ef804d0ba1 0x12446b804b0ad2)) (q (w 0x1bc2da87310e66 0xfdc42c843d026e 0x1be14c80488097 0x52c2ba85010675) (w 0x94c1a38051037e 0x115c0fc81f70626 0x4dc06383c30fc6 0x12c39f87d700de))))) (q (q (q (q (w 0x1cd439c80670e62 0x6ac37a868f0b2e 0x1bac33c83f50c7e 0x4024873307ee) (w 0x40c000404b80ca 0x145401340518e6a 0x32c3968023119a 0x12c39a804900a2)) (q (w 0x90a011c00100ca 0x6e40db81fb044e 0x1cb40638d2103ee 0x8c03b80510196) (w 0x12c2a0873f026e 0x44403283f50c7e 0x1cd439980010092 0x85410c809c8047))) (q (q (w 0xfd42fe863f00b6 0x1f40b683f70cf2 0x1b401440278e6e 0xec005831e8053) (w 0x13e447184e30432 0x9c014873f0fae 0xe744608c4d034e 0x4dc0b688c700fa)) (q (w 0x1cd4399811105d6 0x6ac37a848f0e6e 0x230c1fa863f0c5a 0x40248023087a) (w 0x1ccc075873900ca 0x402483f70cf2 0x209c16283008017 0x16541968709004e)))) (q (q (q (w 0x674043806b0e1a 0x44409b88c7073a 0x1cdc39a87330066 0x401183f50c5a) (w 0x3ac032800b0a82 0x12439983f70cf2 0xd3c012400b8002 0x336413987ae8047)) (q (w 0x16140e383a2804b 0x1cf400080490016 0x13c62e85d0804f 0x26c2da87df15de) (w 0x161408880db072a 0xae412c8abe8077 0x7f403d4025804a 0x1b5c128813102b6))) (q (q (w 0x44406387e301a6 0xfd431f86c7038e 0x1a3c06883f70cf2 0x1cb41d980490356) (w 0xfdc42c81c7004a 0x1ccc1ca87390b0a 0x401d873f0136 0x1b5a012c00b004e)) (q (w 0x9406380a903f6 0xec2ae809b044e 0x1240058585004e 0x3b410640258002) (w 0x1cc401183370192 0x1241fb8859004a 0x1cfc0e384db092a 0x2c2c280270076)))))))) (q (q (q (q (q (q (w 0x4740f140258002 0x36c00740278442 0x120c02b8c3e8077 0x1cdc2a0803b0052) (w 0xee000843d1186 0xe456184b30f61 0x54436386d90aba 0x10f44618c3f0906)) (q (w 0x2e2a01cc1ab0146 0x1a842f981310402 0xcbc01c8489004e 0x28e461f848302a2) (w 0x44401d873f0146 0x1cdc0b68733092a 0x18fc0d586f50d8e 0x10f446183f50bfa))) (q (q (w 0x1940008049004a 0x31c01140278016 0xe63988049038e 0x155402682190d01) (w 0x120c61f84f70732 0x1ccc2a080390052 0x10f4461873702da 0x1cc40328001004a)) (q (w 0x93c3f14029804e 0x12cc158830705fa 0x544197804f1586 0x864241872d053a) (w 0xd4461f861109c6 0xa439f87d70146 0x230c03280270e62 0x10f436386f50cf2)))) (q (q (q (w 0x1cdc0b681ab07ee 0x1240888733004a 0x8c2000c00b0002 0x161415c81eb06fa) (w 0xf2005c001085a 0x10403c400f801e 0x1ad41dc872f025a 0x8b40918ba90f0a)) (q (w 0xab400780210e7a 0x7c08f87370156 0x24000842d0016 0x28a401740038006) (w 0x8cc00388011632 0x15ea003c0010572 0xb1c64f400b838e 0x15a4005849300fe))) (q (q (w 0xfd411185fd0e86 0xf34009871b122e 0x1cdc000802b0e72 0x198c39e400b800e) (w 0xe82007c2f90bea 0x1cbc04880e31426 0xee4007811710ae 0x19f42fe871b11be)) (q (w 0x11241fa811f122e 0x1cdc00582951842 0x2e00080070e7e 0x2952001c0090006) (w 0x1124343800d0886 0x1641e68076801b 0xd3c2b4800d0e7e 0x1cc40f5872f11ae))))) (q (q (q (q (w 0x400283f710b2 0x8a002c0030012 0x36191872f0122 0x1cf4102814d0279) (w 0x3610b81c7001a 0xf411c80bd0e79 0xe040a083b908fe 0x1712006c00d06be)) (q (w 0x1c6c0d584170dea 0x1cfc010836d079a 0x140018731001a 0x22a007c0010012) (w 0x1c6c37a86870bfa 0xb0c0d5844907ea 0x1cc4006873f001e 0x2400280030e6e))) (q (q (w 0x7400c40038002 0x4440008b050fde 0x15401f40058006 0x403a82a10e6a) (w 0x1cfc00180330222 0xf3438d400d800a 0x313c398846900b2 0x17f442c800d000e)) (q (w 0xfd41fb86f50d0e 0x1439f81ab0892 0x136c00180490002 0x1fbc0168018800b) (w 0x182003c001160a 0x1c000805d0062 0x1c6c1e6873c801b 0x2c398808b006e)))) (q (q (q (w 0x1cdc003873f001a 0x1a1c0d586f50222 0x141fa85fd0892 0x62001c0030002) (w 0x72002c001002e 0x2bc00080210222 0x16140e383f710b2 0x44402f4005800a)) (q (w 0x1e0008009007e 0xe8c10280930e5d 0x16140e3887b068a 0xfdc31f8859000e) (w 0x1cf4002873f07ea 0x1c402940058006 0x5438681a70622 0x42a081cf0e72))) (q (q (w 0xfd431680030e5a 0x6c0184007800a 0x313418880528017 0x40cb870d00e2) (w 0x3639c83f50c5a 0xad423e83dd0171 0x1cc403b8cc9094e 0x19f4001872d001a)) (q (w 0x2c2c2873f0892 0x360028001000e 0x8f41b488f103e9 0x1dc29180e3189a) (w 0x47c0908b450e36 0xc3968739001a 0x71c39f81ab0d8e 0x1c002800b0b0a)))))) (q (q (q (q (w 0x29b462d400d8002 0x157400686e90ad2 0x1c0058585038e 0x400283f710b2) (w 0xc0728018800b 0x182003c0090066 0x1c000800500c6 0x140228000800f)) (q (w 0x120c5fb4009800e 0x5b45f7839d05ee 0x29c398813917c6 0x18b4224866f0df6) (w 0x421e88c307ea 0x1439b8009000e 0x242005c0030e5a 0x200a006cc5104ea))) (q (q (w 0x35c11c823f0a72 0x18fc001842d001a 0x1c004800507ea 0x1cf4000800b040a) (w 0x8e41eb8068801b 0x34fc09e86d9069a 0x1cf4005811f001a 0x1c00080050e6e)) (q (w 0xf5406b400b8012 0x3623e8aad0772 0x3e31f80dd1255 0x304c071801107cd) (w 0x1c6c007818d10ae 0x1cfc102800d023e 0xfd42fe87370e7a 0x240018c21122e)))) (q (q (q (w 0x1c002800b0002 0x4f4174871a801b 0x1cfc02387310116 0x6ac37a87370e7a) (w 0xfd42fe84490d0e 0x140048c21001a 0x1e00580070002 0xc00283fb0069)) (q (w 0x260038001039e 0x65c005c0430e19 0x1c6c3dc800a801b 0x34398813908d6) (w 0x1cfc1b687390e6e 0x2c0218b3c8017 0x1cdc39687390e7e 0x24002800308c2))) (q (w 0x4b2001c0070002 0xbd4260862b0bca 0xc00d85410b22 0x38001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h55 h59 h61 h76 h95 h96 h97 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 (R u12 Z1402 12) 27),(R (R Z2323 u111 111) u125 125),Z3384⟩,⟨(R (R Z351 u79 79) u87 87),(R u34 Z1810 34),(R (R Z2486 u111 111) u128 128),Z3733⟩,⟨Z695,(R (R Z2008 u111 111) u119 119),Z2767,Z3881⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z2997,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1509 29),Z2345,Z3531⟩,⟨(R u1 Z417 1),Z1855,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u96 Z823 96),Z2041,(R Z2802 u114 114),Z3952⟩,⟨(R u23 Z1186 23),(R Z2193 u59 59),(R Z3094 u59 59),(R u23 Z1186 23)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1649 96),Z2370,Z3589⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1900 u97 97),Z2678,Z3816⟩,⟨Z970,Z2060,(R (R Z2907 u119 119) u128 128),Z4104⟩,⟨(R u29 Z1242 29),Z2229,(R Z3199 u61 61),(R u29 Z1242 29)⟩⟩,⟨⟨Z288,Z1778,Z2435,Z3644⟩,⟨(R u12 Z590 12),(R u98 Z1944 98),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1012 82),Z2100,(R (R Z2960 u123 123) u125 125),Z4137⟩,⟨(R u82 Z1316 82),Z2261,(R u63 Z3269 63),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1438 96),(R Z2327 u125 125),Z3410⟩,⟨Z363,(R u98 Z1827 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3741⟩,⟨Z720,Z2013,(R Z2779 u50 50),Z3885⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3004,(R u82 Z1120 82)⟩⟩,⟨⟨(R u12 Z146 12),(R u96 Z1539 96),Z2356,Z3540⟩,⟨(R u65 Z437 65),(R Z1875 u33 33),(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨(R u82 Z907 82),Z2045,Z2870,Z3959⟩,⟨Z1198,Z2200,Z3117,Z1198⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1736 98),Z2376,Z3595⟩,⟨(R u27 Z528 27),(R u34 Z1906 34),Z2682,Z3827⟩,⟨(R u18 Z983 18),Z2067,(R Z2911 u128 128),Z4110⟩,⟨Z1271,Z2235,Z3221,Z1271⟩⟩,⟨⟨(R Z298 u66 66),Z1789,Z2457,Z3680⟩,⟨(R u29 Z628 29),Z1955,Z2736,Z3860⟩,⟨(R u29 Z1032 29),Z2109,Z2965,Z4154⟩,⟨(R u82 Z1329 82),(R Z2275 u76 76),Z3318,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2331,Z3456⟩,⟨Z387,(R u98 Z1837 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3759⟩,⟨Z777,Z2021,Z2787,Z3909⟩,⟨(R u23 Z1135 23),Z2166,(R Z3015 u114 114),(R u23 Z1135 23)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1545,Z2361,Z3550⟩,⟨(R u65 Z446 65),Z1882,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u27 (R u23 Z922 23) 27),Z2052,(R Z2881 u55 55),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u96 Z1223 96),(R (R Z2219 u111 111) u123 123),(R Z3121 u123 123),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1751,Z2380,Z3620⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u34 Z1917 34),Z2693,Z3831⟩,⟨(R u82 Z997 82),Z2080,(R (R Z2933 u59 59) u61 61),Z4124⟩,⟨Z1288,(R u12 Z2241 12),(R (R Z3226 u125 125) u128 128),Z1288⟩⟩,⟨⟨(R u23 Z310 23),(R Z1793 u97 97),Z2461,Z3688⟩,⟨Z653,(R Z1979 u55 55),(R (R Z2750 u119 119) u125 125),Z3866⟩,⟨Z1059,(R u34 Z2119 34),Z2977,Z4160⟩,⟨(R u27 Z1355 27),(R Z2297 u61 61),Z3327,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,Z2341,Z3491⟩,⟨Z403,(R u98 Z1841 98),Z2604,Z3763⟩,⟨(R u12 Z795 12),Z2029,Z2794,Z3917⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2177,Z3085,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u95 Z1635 95) 96),Z2365,Z3575⟩,⟨(R u65 Z452 65),Z1892,Z2656,Z3808⟩,⟨(R u27 Z937 27),Z2056,Z2898,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u96 Z1228 96),Z2223,Z3195,(R u96 Z1228 96)⟩⟩,⟨⟨Z261,Z1766,(R u63 Z2390 63),Z3637⟩,⟨(R u12 Z575 12),(R u98 Z1937 98),(R Z2699 u114 114),Z3837⟩,⟨(R u82 Z1007 82),Z2091,Z2946,Z4131⟩,⟨(R u18 Z1299 18),Z2252,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z1299 18)⟩⟩,⟨⟨Z330,Z1799,Z2479,Z3719⟩,⟨Z678,Z1985,Z2755,Z3875⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),(R Z2991 u50 50),(R u18 Z1089 18)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2307,Z3335,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1403 27),(R Z2324 u111 111),Z3385⟩,⟨(R (R Z352 u79 79) u87 87),(R u34 Z1812 34),Z2488,Z3735⟩,⟨Z700,(R (R Z2009 u111 111) u119 119),Z2768,Z3882⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z2998,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1510 29),Z2348,Z3536⟩,⟨(R u1 Z421 1),Z1866,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R (R Z825 u76 76) u79 79),Z2042,(R Z2804 u114 114),Z3955⟩,⟨(R u23 Z1188 23),(R Z2195 u59 59),(R Z3096 u59 59),(R u23 Z1188 23)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u96 Z1658 96) u128 128),Z2371,Z3591⟩,⟨Z512,(R Z1901 u97 97),Z2679,Z3817⟩,⟨(R u18 Z971 18),Z2063,(R Z2908 u119 119),Z4105⟩,⟨Z1245,(R u12 Z2230 12),(R Z3200 u61 61),Z1245⟩⟩,⟨⟨Z293,Z1779,Z2440,Z3661⟩,⟨Z618,(R u98 Z1948 98),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z1021,Z2102,(R (R Z2961 u123 123) u125 125),Z4139⟩,⟨(R u82 Z1319 82),Z2266,(R u63 Z3270 63),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u29 Z1453 29),(R (R Z2328 u111 111) u125 125),Z3417⟩,⟨Z377,(R u98 Z1828 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨Z721,Z2016,Z2781,Z3886⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3007,(R u82 Z1121 82)⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1540 96),Z2357,Z3542⟩,⟨(R u65 Z440 65),(R Z1877 u33 33),(R Z2643 u119 119),Z3791⟩,⟨(R u82 Z910 82),Z2046,Z2872,Z3960⟩,⟨Z1201,Z2205,(R (R Z3118 u123 123) u128 128),Z1201⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),Z2377,Z3596⟩,⟨(R u27 Z532 27),(R u34 Z1910 34),Z2690,Z3828⟩,⟨(R u18 Z985 18),Z2070,Z2912,Z4112⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R u12 Z2236 12),Z3223,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z300,Z1790,Z2458,Z3683⟩,⟨(R u29 Z637 29),Z1958,(R (R Z2747 u119 119) u125 125),Z3861⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2112 u97 97),Z2966,Z4156⟩,⟨(R u82 Z1332 82),Z2276,Z3319,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2332,Z3458⟩,⟨Z400,(R u98 Z1838 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u12 Z788 12),Z2025,Z2788,Z3913⟩,⟨(R u23 Z1141 23),Z2170,(R Z3016 u114 114),(R u23 Z1141 23)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1546,Z2362,Z3564⟩,⟨(R u65 Z447 65),Z1886,Z2647,Z3803⟩,⟨(R u27 Z926 27),Z2053,(R Z2883 u55 55),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u96 Z1225 96),(R Z2220 u123 123),(R (R Z3122 u123 123) u128 128),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1754,Z2381,Z3632⟩,⟨(R u12 Z571 12),(R u34 Z1922 34),(R Z2695 u114 114),Z3832⟩,⟨(R u82 Z998 82),Z2083,(R (R Z2934 u59 59) u61 61),Z4127⟩,⟨(R u18 Z1290 18),(R u12 Z2242 12),(R (R Z3227 u125 125) u128 128),(R u18 Z1290 18)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1794 u97 97),Z2472,Z3697⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1982 u55 55),(R Z2751 u125 125),Z3868⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R u34 Z2122 34),Z2978,Z4161⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2299 u61 61),Z3328,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1506 29),Z2342,Z3495⟩,⟨Z404,Z1850,Z2610,Z3764⟩,⟨(R u96 Z817 96),Z2031,Z2795,(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2179,Z3087,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u95 Z1637 95) 96),Z2367,Z3577⟩,⟨(R u12 Z460 12),Z1893,Z2664,Z3809⟩,⟨Z953,Z2057,Z2901,(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z1231 u87 87),Z2224,Z3196,(R Z1231 u87 87)⟩⟩,⟨⟨Z276,(R Z1768 u33 33),(R u63 Z2394 63),Z3639⟩,⟨(R u12 Z584 12),(R u98 Z1938 98),Z2700,Z3841⟩,⟨(R u82 Z1008 82),Z2093,Z2948,Z4132⟩,⟨(R u18 Z1303 18),Z2254,(R u63 Z3265 63),(R u18 Z1303 18)⟩⟩,⟨⟨Z333,(R u34 Z1800 34),(R (R Z2482 u111 111) u128 128),Z3721⟩,⟨Z681,Z1997,Z2756,Z3876⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z2992,(R u18 Z1094 18)⟩,⟨Z1394,Z2309,Z3337,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 (R u12 Z1404 12) 27),(R (R Z2325 u111 111) u125 125),Z3397⟩,⟨Z353,(R u34 Z1813 34),Z2499,Z3738⟩,⟨Z718,(R (R Z2010 u111 111) u119 119),(R Z2776 u50 50),Z3883⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3001,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1526 u32 32),Z2349,Z3538⟩,⟨(R u1 Z423 1),Z1867,Z2623,Z3786⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2043,(R Z2805 u114 114),Z3956⟩,⟨(R u23 Z1189 23),(R Z2196 u59 59),Z3111,(R u23 Z1189 23)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2374,Z3593⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1903 u97 97),Z2680,Z3823⟩,⟨(R u18 Z972 18),Z2064,(R (R Z2909 u119 119) u128 128),Z4108⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2231,(R Z3201 u61 61),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R Z295 u66 66),Z1780,Z2446,Z3663⟩,⟨(R u29 Z624 29),(R u98 Z1949 98),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z1023,Z2103,(R Z2962 u123 123),Z4140⟩,⟨(R u82 Z1323 82),(R Z2271 u76 76),(R u63 Z3272 63),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u29 Z1455 29),Z2329,Z3432⟩,⟨Z378,(R u98 Z1829 98),Z2525,Z3756⟩,⟨Z722,Z2019,Z2782,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1126,(R u98 Z2161 98),Z3010,Z1126⟩⟩,⟨⟨(R u12 Z159 12),(R u96 Z1541 96),Z2358,Z3543⟩,⟨(R u65 Z441 65),Z1880,(R Z2644 u123 123),Z3792⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2047,Z2875,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1208 u32 32),Z2211,(R (R Z3119 u123 123) u128 128),(R Z1208 u32 32)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2378,Z3601⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1911 34),Z2691,Z3829⟩,⟨(R u18 Z986 18),Z2074,Z2922,Z4113⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R u12 Z2239 12),(R (R Z3224 u125 125) u128 128),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u23 Z303 23),Z1791,Z2459,Z3684⟩,⟨(R u29 Z638 29),Z1959,(R (R Z2748 u119 119) u125 125),Z3862⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2114 u97 97),Z2968,Z4157⟩,⟨Z1337,Z2283,Z3321,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2333,Z3488⟩,⟨Z401,(R u98 Z1839 98),Z2594,Z3761⟩,⟨(R u12 Z790 12),Z2026,Z2789,Z3914⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2171,(R Z3017 u114 114),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u96 (R u95 Z1633 95) 96),Z2363,Z3572⟩,⟨(R u65 Z449 65),Z1887,Z2652,Z3805⟩,⟨(R u27 (R u23 Z934 23) 27),Z2054,(R Z2884 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u96 Z1226 96),(R (R Z2221 u111 111) u123 123),Z3177,(R u96 Z1226 96)⟩⟩,⟨⟨Z244,Z1763,(R u63 Z2385 63),Z3633⟩,⟨(R u12 Z572 12),(R u98 Z1932 98),(R Z2696 u114 114),Z3833⟩,⟨(R u82 Z999 82),(R Z2088 u33 33),(R (R Z2935 u59 59) u61 61),Z4128⟩,⟨(R u18 Z1293 18),(R u12 Z2243 12),(R Z3228 u125 125),(R u18 Z1293 18)⟩⟩,⟨⟨(R u23 Z319 23),(R Z1795 u97 97),Z2474,Z3716⟩,⟨(R (R Z670 u79 79) u93 93),(R Z1983 u55 55),(R (R Z2752 u119 119) u125 125),Z3873⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),(R u34 Z2125 34),(R Z2989 u50 50),Z4163⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2300 u61 61),Z3331,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u29 Z1507 29),Z2343,Z3496⟩,⟨Z405,Z1852,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z818,Z2039,Z2799,Z3949⟩,⟨Z1182,Z2183,(R Z3092 u59 59),Z1182⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u95 Z1638 95) 96),Z2368,Z3578⟩,⟨(R u12 Z471 12),Z1894,Z2665,Z3810⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2058,Z2904,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1235,Z2226,Z3197,Z1235⟩⟩,⟨⟨Z277,(R Z1770 u33 33),(R u63 Z2396 63),Z3641⟩,⟨(R u12 Z585 12),(R u98 Z1942 98),Z2710,Z3847⟩,⟨(R u82 Z1009 82),Z2096,Z2958,Z4135⟩,⟨(R u18 Z1306 18),Z2255,(R u63 Z3266 63),(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u34 Z1801 34),(R (R Z2484 u111 111) u128 128),Z3722⟩,⟨Z690,(R (R Z2005 u111 111) u119 119),Z2757,Z3879⟩,⟨Z1100,(R u98 Z2145 98),Z2994,Z1100⟩,⟨(R u27 (R u12 Z1397 12) 27),Z2311,Z3339,(R u27 (R u12 Z1397 12) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1433 96),(R (R Z2326 u111 111) u125 125),Z3399⟩,⟨Z361,(R u98 Z1826 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3739⟩,⟨Z719,Z2011,(R Z2778 u50 50),Z3884⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3003,(R u82 Z1115 82)⟩⟩,⟨⟨Z139,(R u96 Z1538 96),Z2354,Z3539⟩,⟨Z429,Z1868,(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨(R u82 Z906 82),Z2044,Z2859,Z3957⟩,⟨(R u23 Z1192 23),Z2198,Z3112,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1735 98),Z2375,Z3594⟩,⟨(R u27 (R u12 Z522 12) 27),Z1905,Z2681,Z3826⟩,⟨(R u18 Z981 18),Z2065,(R (R Z2910 u119 119) u128 128),Z4109⟩,⟨(R u29 (R u27 Z1248 27) 29),(R u12 Z2233 12),Z3220,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R Z296 u66 66),Z1782,Z2456,Z3668⟩,⟨(R u29 Z626 29),(R u98 Z1950 98),Z2732,Z3859⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2106,(R (R Z2964 u123 123) u125 125),Z4153⟩,⟨(R u82 Z1325 82),(R Z2273 u76 76),Z3317,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u29 Z1464 29),Z2330,Z3437⟩,⟨Z384,(R u98 Z1836 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3758⟩,⟨Z723,Z2020,Z2783,Z3908⟩,⟨(R u23 Z1130 23),(R u98 Z2163 98),(R Z3013 u114 114),(R u23 Z1130 23)⟩⟩,⟨⟨Z186,(R u96 Z1542 96),Z2359,Z3546⟩,⟨(R u65 Z443 65),Z1881,(R (R Z2645 u119 119) u123 123),Z3799⟩,⟨Z917,Z2051,(R Z2880 u55 55),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u96 Z1222 96),(R (R Z2217 u111 111) u123 123),(R (R Z3120 u123 123) u128 128),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z2379,Z3613⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z1916 34),Z2692,Z3830⟩,⟨Z995,Z2076,Z2932,Z4114⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2240,(R (R Z3225 u125 125) u128 128),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z307,Z1792,Z2460,Z3686⟩,⟨Z651,Z1969,(R Z2749 u119 119),Z3864⟩,⟨(R u29 Z1043 29),(R Z2115 u97 97),Z2969,Z4158⟩,⟨(R u27 Z1343 27),Z2285,Z3325,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2339,Z3489⟩,⟨Z402,(R u98 Z1840 98),Z2598,Z3762⟩,⟨Z792,Z2028,Z2793,Z3916⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2174,Z3071,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z194,(R u96 (R u95 Z1634 95) 96),Z2364,Z3574⟩,⟨(R u65 Z450 65),Z1888,Z2653,Z3806⟩,⟨(R u27 (R u23 Z935 23) 27),Z2055,Z2897,(R (R Z3976 u15 15) u79 79)⟩,⟨Z1227,(R (R Z2222 u111 111) u123 123),Z3194,Z1227⟩⟩,⟨⟨Z249,Z1765,(R u63 Z2388 63),Z3635⟩,⟨(R u12 Z574 12),(R u98 Z1936 98),(R Z2697 u114 114),Z3835⟩,⟨(R u82 Z1000 82),(R Z2089 u33 33),(R (R Z2938 u59 59) u61 61),Z4129⟩,⟨(R u18 Z1297 18),Z2250,(R u63 Z3235 63),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z322 u15 15),(R Z1796 u97 97),Z2476,Z3718⟩,⟨Z671,(R Z1984 u55 55),Z2753,Z3874⟩,⟨(R u18 Z1087 18),(R u34 Z2128 34),(R Z2990 u50 50),Z4164⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2302 u61 61),Z3333,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1508 29),Z2344,Z3508⟩,⟨Z406,Z1854,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R u96 Z819 96),Z2040,(R Z2800 u114 114),Z3951⟩,⟨(R u23 Z1185 23),(R Z2191 u59 59),(R Z3093 u59 59),(R u23 Z1185 23)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u95 Z1640 95) 96),Z2369,Z3579⟩,⟨(R Z484 u2 2),Z1898,(R Z2673 u50 50),Z3813⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),Z2059,(R (R Z2906 u119 119) u128 128),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2228,(R Z3198 u61 61),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z287,Z1777,(R u63 Z2399 63),Z3642⟩,⟨(R u12 Z588 12),(R u98 Z1943 98),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨(R u82 Z1011 82),Z2097,(R (R Z2959 u123 123) u125 125),Z4136⟩,⟨Z1311,Z2257,(R u63 Z3267 63),Z1311⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u34 Z1802 34),(R (R Z2485 u111 111) u128 128),Z3724⟩,⟨Z694,(R Z2006 u111 111),Z2762,Z3880⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z2995,(R u82 Z1103 82)⟩,⟨(R u27 Z1398 27),Z2320,Z3341,(R u27 Z1398 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
