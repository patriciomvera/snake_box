import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094074901) (lf 62129722499121) (lf 14630469662)) (node (lf 7674638256168252850316) (lf 1468229558381068294) (lf 3195139) (lf 16107044928)) (node (lf 119857237680266) (lf 16309182611) (lf 3547567) (lf 119857237680266)) (node (lf 7046766631) (lf 15101198496) (lf 3219847) (lf 7046766631))) (node (node (lf 10134610055) (lf 1515577) (lf 134156727894226) (lf 13825761358)) (node (lf 14161436819) (lf 50033081294923) (lf 3277079) (lf 131955220676686)) (node (lf 18144022470681) (lf 53332287332377) (lf 3162451) (lf 18144022470681)) (node (lf 94569476931722) (lf 6913024071) (lf 113259361976336) (lf 94569476931722))) (node (node (lf 5033517067) (lf 1414163272302936090) (lf 991347) (lf 475182)) (node (lf 1253527) (lf 7315628109) (lf 3227941) (lf 133055940280416)) (node (lf 53330676293649) (lf 1810525) (lf 3514795) (lf 53330676293649)) (node (lf 8707709976289488486540) (lf 16712016103) (lf 10201096216) (lf 8707709976289488486540))) (node (node (lf 43433863553039) (lf 139100905971869) (lf 16712106168) (lf 14630469690)) (node (lf 17044376608787) (lf 62128917192781) (lf 3162419) (lf 136355146301546)) (node (lf 434221) (lf 138553499295962) (lf 3408241) (lf 434221)) (node (lf 132503030800529) (lf 1941613) (lf 113260167282716) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 12416622741) (lf 1657386792259289136) (lf 15704342558)) (node (lf 1812111379) (lf 15503843527) (lf 3293443) (lf 13825065027)) (node (lf 121506840682651) (lf 5704933397) (lf 3260741) (lf 121506840682651)) (node (lf 11879653543) (lf 133606435250403) (lf 3473789) (lf 11879653543))) (node (node (lf 13356032135) (lf 66524816023593) (lf 2007157) (lf 15033720928)) (node (lf 86321931657363) (lf 129207314800843) (lf 3244315) (lf 123159932829786)) (node (lf 18144022437905) (lf 51133398278171) (lf 3359067) (lf 18144022437905)) (node (lf 7315234859) (lf 127558852821190) (lf 128652524994576) (lf 7315234859))) (node (node (lf 11476787339) (lf 35738222026797) (lf 2039929) (lf 14630469678)) (node (lf 48932092846103) (lf 1504246261309030414) (lf 3162407) (lf 15704342629)) (node (lf 123705863905425) (lf 53332555816989) (lf 3342691) (lf 123705863905425)) (node (lf 1360113478899384334) (lf 136905372803241) (lf 10201374744) (lf 1360113478899384334))) (node (node (lf 43433863667727) (lf 35738222010417) (lf 1711436585663037500) (lf 15704342586)) (node (lf 50029725442067) (lf 14027448465) (lf 3359035) (lf 138554572243056)) (node (lf 1482915) (lf 1843297) (lf 3539313) (lf 1482915)) (node (lf 63225878437907) (lf 68727060930605) (lf 128653330300956) (lf 63225878437907)))) (node (node (node (lf 1335443) (lf 12416606375) (lf 132506722107568) (lf 16912449566)) (node (lf 3422773267) (lf 1712327) (lf 3514795) (lf 15704342595)) (node (lf 8117288054694580748428) (lf 6241820693) (lf 3342663) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 827491) (lf 83572547584016) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 16711622837) (lf 112434528969722038816768052) (lf 16107044899)) (node (lf 98966516727957) (lf 119860593516682) (lf 3359007) (lf 131956025983066)) (node (lf 53328528793617) (lf 1558295504352788506) (lf 3539291) (lf 53328528793617)) (node (lf 7315365933) (lf 1908841) (lf 138548129792016) (lf 7315365933))) (node (node (lf 13624500363) (lf 68723570860077) (lf 8121032793) (lf 15704342574)) (node (lf 84628054252200188107194376) (lf 114363102478478) (lf 3162411) (lf 16912449637)) (node (lf 352291) (lf 68725987057741) (lf 3391851) (lf 352291)) (node (lf 35737416622121) (lf 1630362445917470762) (lf 133051108442136) (lf 35737416622121))) (node (node (lf 113259362508938) (lf 1441187618644951072) (lf 139104664527069) (lf 16912449594)) (node (lf 32437673615371) (lf 16175079633) (lf 3277117) (lf 32437673615371)) (node (lf 1368103) (lf 1585320401323098144) (lf 3211639) (lf 1368103)) (node (lf 1089970077883973778) (lf 110016824881924623227781164) (lf 138548935098396) (lf 1089970077883973778)))) (node (node (node (lf 2617368583) (lf 1466519) (lf 7718330451) (lf 1335354)) (node (lf 12013723795) (lf 1712265) (lf 3293449) (lf 123159127523406)) (node (lf 1288047087694594062) (lf 14094483606) (lf 3408207) (lf 1288047087694594062)) (node (lf 58827831894059) (lf 1892455) (lf 9664053264) (lf 58827831894059))) (node (node (lf 2885804043) (lf 136901614280857) (lf 139104933028021) (lf 16643981347)) (node (lf 1252013892092182534) (lf 6241755211) (lf 3490079) (lf 15033213024)) (node (lf 35736342732817) (lf 990912328639266970) (lf 3408225) (lf 35736342732817)) (node (lf 12685025453) (lf 13282196222757368004648) (lf 10939990040) (lf 12685025453))) (node (node (lf 95118293082253) (lf 35738221912093) (lf 13872496542763149099064) (lf 16912449582)) (node (lf 828750302635278484) (lf 53331750412365) (lf 3408175) (lf 136354877866086)) (node (lf 1400995) (lf 139103322218715) (lf 3244397) (lf 1400995)) (node (lf 62126769446957) (lf 129758144512202) (lf 10469359644) (lf 62126769446957))) (node (node (lf 82209907429036952849072140) (lf 811075) (lf 139104597278908) (lf 15033172032)) (node (lf 120407060603027) (lf 1728595) (lf 3440961) (lf 120407060603027)) (node (lf 1035920284480454790) (lf 15101296848) (lf 3342711) (lf 1035920284480454790)) (node (lf 7852171315) (lf 139104396091565) (lf 475166) (lf 7852171315))))) (node (node (node (node (lf 155659) (lf 7852236853) (lf 1657386792527921232) (lf 15033171998)) (node (lf 7674638256168252850312) (lf 1695943) (lf 3219847) (lf 16241279040)) (node (lf 119857170497674) (lf 133605361344659) (lf 3178821) (lf 119857170497674)) (node (lf 3825606697) (lf 123709823778976) (lf 3375485) (lf 3825606697))) (node (node (lf 13355835527) (lf 35737953542169) (lf 134156727894194) (lf 14630469667)) (node (lf 7748434236364146507923) (lf 58829979639883) (lf 3375385) (lf 133054732320846)) (node (lf 18144022470673) (lf 66526963769369) (lf 3178841) (lf 18144022470673)) (node (lf 1417261) (lf 6913024039) (lf 119856431841296) (lf 1417261))) (node (node (lf 9597722763) (lf 1414162721943142426) (lf 991335) (lf 524334)) (node (lf 1237139) (lf 1695823) (lf 3260709) (lf 136354475212896)) (node (lf 88521223381137) (lf 53332555817045) (lf 3539297) (lf 88521223381137)) (node (lf 26941189349391) (lf 136904835915945) (lf 113259898847256) (lf 26941189349391))) (node (node (lf 25840603750411) (lf 139100905906333) (lf 16712007864) (lf 15033172026)) (node (lf 17044376608779) (lf 62128917192721) (lf 3309875) (lf 138554169589866)) (node (lf 10773348927599370633250) (lf 123160135155868) (lf 3457393) (lf 10773348927599370633250)) (node (lf 97318323159184) (lf 68727060930667) (lf 119857237147676) (lf 97318323159184)))) (node (node (node (lf 1335431) (lf 16443187381) (lf 132506990739664) (lf 16107044894)) (node (lf 1812127763) (lf 13893165191) (lf 3326211) (lf 14630469699)) (node (lf 121506572230805) (lf 6241853525) (lf 3293509) (lf 121506572230805)) (node (lf 15637749927) (lf 128658297348258) (lf 3506557) (lf 15637749927))) (node (node (lf 1188972292932182022) (lf 66524816023577) (lf 68727597867123) (lf 15435874339)) (node (lf 99516339658901) (lf 120410416439435) (lf 3277083) (lf 14630559834)) (node (lf 35736342749209) (lf 1558296054712647754) (lf 3391835) (lf 35736342749209)) (node (lf 4094042157) (lf 127558852821158) (lf 131951059927056) (lf 4094042157))) (node (node (lf 13624270987) (lf 35738222026781) (lf 8121131113) (lf 15033172014)) (node (lf 84628054144109948558278664) (lf 1504245711217672206) (lf 3211559) (lf 16107044965)) (node (lf 88521156264080) (lf 68725718605853) (lf 3178857) (lf 88521156264080)) (node (lf 1360112928808026126) (lf 16712016041) (lf 126454038577176) (lf 1360112928808026126))) (node (node (lf 113809185431691) (lf 1441187618913452080) (lf 1711436585662906428) (lf 16107044922)) (node (lf 50031738724379) (lf 132506252353743) (lf 3391803) (lf 136355683172466)) (node (lf 1482921) (lf 53332555800657) (lf 3309941) (lf 1482921)) (node (lf 11289920812058490978322) (lf 68726792233005) (lf 131951865233436) (lf 11289920812058490978322)))) (node (node (node (lf 89070240874630) (lf 12416606359) (lf 1085497268139327664) (lf 376867)) (node (lf 5570256915) (lf 1908935) (lf 3547567) (lf 16241279043)) (node (lf 8117414157133615939724) (lf 7852433429) (lf 3162443) (lf 8117414157133615939724)) (node (lf 1400875) (lf 860261) (lf 85771570872336) (lf 1400875))) (node (node (lf 10268844169) (lf 12416524441) (lf 139104933028083) (lf 16107462768)) (node (lf 1237015) (lf 128656686538890) (lf 3408159) (lf 133055537627226)) (node (lf 53330676293663) (lf 121510733439179) (lf 3244381) (lf 53330676293663)) (node (lf 11879686315) (lf 66528037642343) (lf 85772107743256) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 68723570860061) (lf 8121032761) (lf 16107044910)) (node (lf 101715631349911) (lf 114363102445710) (lf 3195179) (lf 128658296356966)) (node (lf 417827) (lf 53332555702301) (lf 3457387) (lf 417827)) (node (lf 35737416622097) (lf 1630362445917274154) (lf 136349643374616) (lf 35737416622097))) (node (node (lf 113259362508934) (lf 581699) (lf 139104664527037) (lf 548928)) (node (lf 50029859659787) (lf 15101206673) (lf 3350935) (lf 50029859659787)) (node (lf 10847144904496058220550) (lf 1585320401323032608) (lf 3252619) (lf 10847144904496058220550)) (node (lf 1482805) (lf 139104396091627) (lf 286750) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 12013854871) (lf 63228563054643) (lf 1335360)) (node (lf 14161207443) (lf 1908873) (lf 3457297) (lf 13825253454)) (node (lf 1288047087694561294) (lf 1720470) (lf 3457359) (lf 1288047087694561294)) (node (lf 90068884478223274941366282) (lf 7047274595) (lf 9664151568) (lf 90068884478223274941366282))) (node (node (lf 5033287691) (lf 33539064422427) (lf 136355885498548) (lf 16644333688)) (node (lf 10268893331) (lf 6241787981) (lf 3522847) (lf 126458870415456)) (node (lf 53330676293661) (lf 120960977617050) (lf 3440993) (lf 53330676293661)) (node (lf 15906250925) (lf 136905372803303) (lf 10200924184) (lf 15906250925))) (node (node (lf 1171471) (lf 68723839311917) (lf 136905641238713) (lf 524346)) (node (lf 828750302635278472) (lf 62128917192783) (lf 3457327) (lf 138553901154406)) (node (lf 1466531) (lf 123709890977949) (lf 3309933) (lf 1466531)) (node (lf 62126769446953) (lf 129758144512170) (lf 10469457948) (lf 62126769446953))) (node (node (lf 6493974569610265067656) (lf 1459221260487196738) (lf 139104060407996) (lf 827456)) (node (lf 120407060603019) (lf 12470512450370236071954) (lf 3473729) (lf 120407060603019)) (node (lf 1384489) (lf 123709823778976) (lf 3424633) (lf 1384489)) (node (lf 4094107701) (lf 138554371817644) (lf 524318) (lf 4094107701))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 1657386792527921200) (lf 827422)) (node (lf 7674638256168252833928) (lf 1892551) (lf 3227907) (lf 16643981376)) (node (lf 85837127663781805736280084) (lf 133055538421906) (lf 3195205) (lf 85837127663781805736280084)) (node (lf 7046832169) (lf 1859683) (lf 3391869) (lf 7046832169))) (node (node (lf 11208417415) (lf 66524816023605) (lf 134156727763122) (lf 14631067738)) (node (lf 15944596496403) (lf 99739700883462732043010058) (lf 3424537) (lf 136353267253326)) (node (lf 35736342749213) (lf 1549304248486494232) (lf 3211609) (lf 35736342749213)) (node (lf 3288703019) (lf 6912794663) (lf 123154966773776) (lf 3288703019))) (node (node (lf 13624254603) (lf 1548349) (lf 942183) (lf 548910)) (node (lf 1237127) (lf 1504246261309063238) (lf 3309861) (lf 138553498501216)) (node (lf 123705863938201) (lf 53332555817037) (lf 3195235) (lf 123705863938201)) (node (lf 1360113478899417126) (lf 15638257833) (lf 119856968712216) (lf 1360113478899417126))) (node (node (lf 43432789794827) (lf 103915929829532) (lf 2072701) (lf 827450)) (node (lf 32437673631771) (lf 15101206735) (lf 3326259) (lf 133057014022256)) (node (lf 1384611) (lf 138553297944732) (lf 3482023) (lf 1384611)) (node (lf 1466419) (lf 62129722712109) (lf 123155772080156) (lf 1466419)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 132506990739632) (lf 16241279006)) (node (lf 3422740499) (lf 127007486173319) (lf 3350935) (lf 15033172035)) (node (lf 121506840682637) (lf 7852466261) (lf 3342661) (lf 121506840682637)) (node (lf 12416589993) (lf 133056343859362) (lf 3539325) (lf 12416589993))) (node (node (lf 84122371432583) (lf 11511308765289616048152) (lf 68727597867093) (lf 15436374118)) (node (lf 98966248267922) (lf 129206509461643) (lf 3375389) (lf 126458467762266)) (node (lf 53328528793625) (lf 1558296054712647706) (lf 3473755) (lf 53328528793625)) (node (lf 3288702989) (lf 127558852591782) (lf 133050571571216) (lf 3288702989))) (node (node (lf 11476885643) (lf 68723839311931) (lf 8121131097) (lf 827438)) (node (lf 84628054252200188107210772) (lf 114363102478534) (lf 3309863) (lf 16241279077)) (node (lf 123156108116120) (lf 68725987057749) (lf 3342697) (lf 123156108116120)) (node (lf 1450033) (lf 1925227) (lf 128653061865496) (lf 1450033))) (node (node (lf 113809185431687) (lf 1441187618913452064) (lf 1711436585126035516) (lf 16241279034)) (node (lf 32437673615379) (lf 123709085573265) (lf 3506491) (lf 138554706460786)) (node (lf 1482925) (lf 53332555735073) (lf 3342709) (lf 1482925)) (node (lf 16308936883) (lf 110016382146554406048989228) (lf 133051376877596) (lf 16308936883)))) (node (node (node (lf 2617319431) (lf 1515687) (lf 1990771) (lf 1335342)) (node (lf 5570453523) (lf 1630345) (lf 3383707) (lf 16643981379)) (node (lf 8117414155484147122316) (lf 14161600663) (lf 3342667) (lf 8117414155484147122316)) (node (lf 58827026571307) (lf 893029) (lf 9663922192) (lf 58827026571307))) (node (node (lf 1138699) (lf 16711622825) (lf 136905641320629) (lf 16241279011)) (node (lf 17044108140563) (lf 128657491845258) (lf 3440927) (lf 136354072559706)) (node (lf 18143888220177) (lf 120410684874907) (lf 3318163) (lf 18143888220177)) (node (lf 12684992683) (lf 62129454243881) (lf 10200793112) (lf 12684992683))) (node (node (lf 86321394720907) (lf 35738221977629) (lf 8120901689) (lf 16241279022)) (node (lf 6789122479188201341064) (lf 113813011087502) (lf 3244331) (lf 131956831289446)) (node (lf 811043) (lf 68725987057693) (lf 3506539) (lf 811043)) (node (lf 62126769446959) (lf 1630361895557480490) (lf 138548666662936) (lf 62126769446959))) (node (node (lf 113259295359110) (lf 614467) (lf 139104597410012) (lf 13825065024)) (node (lf 50031738740763) (lf 16174948497) (lf 3375425) (lf 50031738740763)) (node (lf 15503532199) (lf 1585320401054597152) (lf 3277175) (lf 15503532199)) (node (lf 3825639475) (lf 132507057873069) (lf 1335326) (lf 3825639475)))) (node (node (node (lf 2617434119) (lf 1368215) (lf 134706483716307) (lf 1335363)) (node (lf 12013756563) (lf 127557309087880) (lf 3162391) (lf 126457662455886)) (node (lf 1288046537603203086) (lf 1622166) (lf 3490127) (lf 1288046537603203086)) (node (lf 90068884532266470469812234) (lf 7047274567) (lf 9664200720) (lf 90068884532266470469812234))) (node (node (lf 2885902347) (lf 1414163272303001642) (lf 138554908754100) (lf 16912449571)) (node (lf 10268893319) (lf 7315529805) (lf 3178789) (lf 128657893703776)) (node (lf 35736342700049) (lf 120960977551514) (lf 3473761) (lf 35736342700049)) (node (lf 15906349229) (lf 16175145191) (lf 10201022488) (lf 15906349229))) (node (node (lf 25840603766799) (lf 68723839311901) (lf 16712106216) (lf 548922)) (node (lf 828750302635262088) (lf 53331750412305) (lf 3506479) (lf 131957099724906)) (node (lf 1859747) (lf 139103053766813) (lf 3285391) (lf 1859747)) (node (lf 62126769446929) (lf 129758144315562) (lf 10469507100) (lf 62126769446929))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 3162371) (lf 15435874368)) (node (lf 85772310036618) (lf 16309248211) (lf 3506497) (lf 85772310036618)) (node (lf 3288670247) (lf 15101296800) (lf 3449251) (lf 3288670247)) (node (lf 3825639445) (lf 138554573168812) (lf 548894) (lf 3825639445))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 1657386792527724592) (lf 15435874334)) (node (lf 1204243) (lf 1630343) (lf 3260675) (lf 16912449600)) (node (lf 85837127663781805736280076) (lf 7852433491) (lf 3227973) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 106994141352965631956762658) (lf 3416479) (lf 7046897705))) (node (node (lf 13355901063) (lf 35737953443865) (lf 133605831098546) (lf 15033172003)) (node (lf 46730922074131) (lf 99740291233316286277107722) (lf 3522841) (lf 138552290541646)) (node (lf 53328528793629) (lf 1794139) (lf 3277145) (lf 53328528793629)) (node (lf 4094009387) (lf 128108608413863) (lf 126453501706256) (lf 4094009387))) (node (node (lf 10403045515) (lf 35738222026805) (lf 205616728391782) (lf 13825065006)) (node (lf 1253401) (lf 1504246261309063182) (lf 3326245) (lf 15435874405)) (node (lf 123705863938193) (lf 68725987057755) (lf 3309923) (lf 123705863938193)) (node (lf 1360113478899417102) (lf 16712081641) (lf 123155503644696) (lf 1360113478899417102))) (node (node (lf 25840603750407) (lf 138551150149804) (lf 1711436585663037532) (lf 15435874362)) (node (lf 50029859676187) (lf 16174948559) (lf 3211577) (lf 136355548954736)) (node (lf 1417379) (lf 138553499295900) (lf 3506545) (lf 1417379)) (node (lf 63225878454323) (lf 68727060930637) (lf 126454307012636) (lf 63225878454323)))) (node (node (node (lf 1335435) (lf 1515699) (lf 132506990543024) (lf 16643981342)) (node (lf 5570224147) (lf 15503777927) (lf 3482023) (lf 15435874371)) (node (lf 121506572181645) (lf 5973385237) (lf 3211591) (lf 121506572181645)) (node (lf 15637881001) (lf 133056612294818) (lf 3383707) (lf 15637881001))) (node (node (lf 10268778631) (lf 12416622745) (lf 68727597867061) (lf 15704809578)) (node (lf 98966516703378) (lf 129207314768011) (lf 3391773) (lf 128657491050586)) (node (lf 35736342749201) (lf 1558296054712582170) (lf 3490139) (lf 35736342749201)) (node (lf 4094009357) (lf 127008761233574) (lf 136349106503696) (lf 4094009357))) (node (node (lf 13624369291) (lf 33539064504349) (lf 8121131065) (lf 15435874350)) (node (lf 84628054252200188107210760) (lf 936862535504150670) (lf 3326247) (lf 16643981413)) (node (lf 319523) (lf 53332555767837) (lf 3359083) (lf 319523)) (node (lf 35737416622125) (lf 1630362445917470794) (lf 131951596797976) (lf 35737416622125))) (node (node (lf 79174434898054) (lf 1441187618913386528) (lf 14020088509751603462204) (lf 16643981370)) (node (lf 50029859659795) (lf 132505178595473) (lf 3522875) (lf 138555109113976)) (node (lf 98967590600866) (lf 1585320401323098192) (lf 3162487) (lf 98967590600866)) (node (lf 16308920467) (lf 110016824868412175078228012) (lf 136349911810076) (lf 16308920467)))) (node (node (node (lf 1543626759) (lf 1515671) (lf 64329148424243) (lf 475171)) (node (lf 10403111059) (lf 1908945) (lf 3178761) (lf 119860592590926)) (node (lf 1288047087694594070) (lf 1720518) (lf 3359055) (lf 1288047087694594070)) (node (lf 58827831877675) (lf 958565) (lf 10939924496) (lf 58827831877675))) (node (node (lf 1812062219) (lf 16711622809) (lf 139104664576181) (lf 16241680498)) (node (lf 17044108140551) (lf 5436448843) (lf 3473695) (lf 138553095848026)) (node (lf 35736342732825) (lf 120960977617098) (lf 3375457) (lf 35736342732825)) (node (lf 15906218155) (lf 66528037642281) (lf 10200834072) (lf 15906218155))) (node (node (lf 95117487743115) (lf 68723839311925) (lf 66527500640313) (lf 16643981358)) (node (lf 720660063086346376) (lf 1712209) (lf 3359023) (lf 133056342933606)) (node (lf 1368227) (lf 105181121517887267174711324) (lf 3539307) (lf 1368227)) (node (lf 62125695688721) (lf 130307900334251) (lf 10469228572) (lf 62125695688721))) (node (node (lf 1187857) (lf 680003) (lf 139104597409980) (lf 14630469696)) (node (lf 85232590957988797898440714) (lf 132506252353681) (lf 3408193) (lf 85232590957988797898440714)) (node (lf 15503515783) (lf 123709890896033) (lf 3309943) (lf 15503515783)) (node (lf 4094074931) (lf 139104127639725) (lf 376862) (lf 4094074931)))) (node (node (node (lf 4764917767) (lf 101167016493206) (lf 134706483585203) (lf 13825064995)) (node (lf 14161240211) (lf 1663051) (lf 3211543) (lf 128656685744206)) (node (lf 1318945) (lf 14094483606) (lf 3539279) (lf 1318945)) (node (lf 129204227498123) (lf 7047274535) (lf 9664225296) (lf 129204227498123))) (node (node (lf 5033385995) (lf 1414163272303001626) (lf 138555110105268) (lf 16912769148)) (node (lf 10268893319) (lf 5436448781) (lf 3195173) (lf 131956428636256)) (node (lf 53330676293657) (lf 120410617757850) (lf 3490145) (lf 53330676293657)) (node (lf 15906218125) (lf 132506789404841) (lf 10201071640) (lf 15906218125))) (node (node (lf 43432789811215) (lf 95509714816837451367415836) (lf 136905574121656) (lf 13825065018)) (node (lf 1269787) (lf 62127843434513) (lf 3522863) (lf 133056611369066)) (node (lf 434217) (lf 139103322218653) (lf 3375473) (lf 434217)) (node (lf 132503030833297) (lf 129207784521898) (lf 10469531676) (lf 132503030833297))) (node (node (lf 7674638247921714299016) (lf 56630151012359) (lf 3187075) (lf 15704342592)) (node (lf 119857237680274) (lf 14698569875) (lf 3522881) (lf 119857237680274)) (node (lf 3825541159) (lf 123709823778976) (lf 3187075) (lf 3825541159)) (node (lf 7852204085) (lf 1974385) (lf 13825064990) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a378c2fd062d 0x1672379c1d703ba 0x1bd6379859903aa 0x1a9437bc2db0589) (w 0xb4237cc6e70d86 0x102237dc2d50522 0x163c25846fd8dea 0x172a380c4f50dff)) (q (w 0x163c27a47038646 0x1c1e380826e8e0b 0x1b9c35f83230b9d 0x1c2e07a81168e13) (w 0x13fa386c04900dd 0x1c0c35d44ff8926 0x124427e47038db2 0x15ea387c4b904e2))) (q (q (w 0x3d4331457b8afa 0x1c4e1c483a88e23 0xdd238ac58f09ad 0x3d433347178266) (w 0x1bfc29b47198d5a 0x13a238ec11b0e37 0x1c7e29b84e98b1e 0x1c8636a82e30b4d)) (q (w 0x1c8e30582e30b29 0x58c28585350989 0x135a393c27b0e4b 0xaa419b44d78e0a) (w 0x1cae17e83368e53 0x157a396c02105a5 0x274213472f8b1e 0x12ee24984ba813b)))) (q (q (q (w 0x1304398c5730ab1 0x1cc4283473387de 0x157a1f7c27b07de 0x75413847318e2a) (w 0x136c2b284b68e6b 0x1ce612585ea8e6f 0x1cee136824b0bc5 0x46239ec0bf0639)) (q (w 0x1d06099873f81ea 0x71a37ec3b30df9 0x17dc2fc87438332 0x4cc09785a48e8b) (w 0xdd422b84088e8f 0x13d429b855f04e2 0x1d2617682d288af 0x110c35983890d59))) (q (q (w 0x15fc270474b8882 0x13860b181eb097a 0xc723a6c24d04d5 0x1cdc08c474f8522) (w 0x1d4e27484f48ea3 0xf723aac3f30815 0x1c0408d475787e6 0x1494192475984de)) (q (w 0x150429f44838906 0xdcc3adc4fd0a4b 0x146a3afc26f0ebb 0xbc41c0451b8aca) (w 0x14762a0851c8ec3 0x1c6c1b944dd89ba 0x16142c384f68ec7 0x1d9e2c785288ecb))))) (q (q (q (q (w 0x124427647698a6e 0x1db62c384ea8ed7 0x1dac297476f8966 0x189631280128ed7) (w 0x4a3b8c7670b05 0x186c00947738c7e 0x18a631480128c37 0xb3230cc6190025)) (q (w 0x1d6c13747758512 0x136e24784da8eef 0x3fa3bcc4fb0392 0x8fa07fc101001a) (w 0x1cbc258410183ca 0x102424985688963 0x1dee24984de8e5f 0x12e22c2c5870b09))) (q (q (w 0x160425f44918922 0x9ea25cc16309ce 0x18fc0b7477d8a06 0x58c24684c68c7f) (w 0x9ec0fe8724891b 0x131e219846083fb 0x1a0a392c2ff0635 0x58a3bfc6850882)) (q (w 0x10cc21147338e66 0x1de63bc826e8f03 0x14dc28bc58f0a2d 0x1e162c3852a8f07) (w 0xb4a3c3c3c708c5 0xa0c16947898512 0x1e36219845c8f17 0xb243c7c51b096d)))) (q (q (q (w 0x9ec24185048f23 0x1e4e025806e8907 0xcda3cac2d3059a 0x92c2f847978556) (w 0x92c2f34799849a 0x92c336479b8cce 0x97432c479d8bda 0x1c3c08d479f8bb2)) (q (w 0x1b3c25c822c8f43 0x185630a80128973 0x46a310c6210025 0x10423d1c1c90e6e) (w 0x55c0bc47a58522 0x6240c5841082f3 0x181c07285e68313 0x123c2b147a78cce))) (q (q (w 0x1b141a586a88f53 0x163c2a747ab8bca 0x94c0cc82408a9f 0x1eb60e982708b1f) (w 0x10323d7c7310809 0xa2c16947b187c2 0x1ed60c681e28f67 0xa723dbc76504d9)) (q (w 0x15fc23e418f831e 0x58c00284bd053b 0x1eee0cc81ca8f73 0x1ef60e384d704dd) (w 0x11f623f847d0009 0x136223fc5850ac1 0x13ae27584d98b0e 0x195a2b0c7530481)))))) (q (q (q (q (q (w 0x13ba3a9c66f0332 0xf8423644938926 0xe360ae838c89df 0x1efe024804b07bd) (w 0x13ea3e0c3f307b5 0x9c4247c563091e 0x91423c4563880e 0x1f161f984748f87)) (q (w 0x11d23e3c5650aa5 0xf4a3e4c47b041a 0x161c2a847cb8332 0x1f3e1f0847a8f9b) (w 0x71a3e8c3bd0815 0x13642a847318e62 0x140c2bf852089b3 0x140c2bf85128a43))) (q (q (w 0xde2152c27b054a 0x74c2d5451385d6 0x11b22a8c1d50ca6 0xa0c18e47d387c6) (w 0x1f5e17e833e8fab 0x7223ecc3e3080d 0x11c16847af8f5e 0x1f7612985dc8fb7)) (q (w 0x9923efc2830599 0xa2c18f47e18372 0x1f963a783788fc7 0x1174231820b0879) (w 0x1f9e1d884628417 0x4a26fc72f09bd 0x160c23645b98b72 0xa742814495892a)))) (q (q (q (w 0x4a14ec27b000a 0x1ddc1b8416582ca 0x1cbe17183748a07 0x159a3bbc2fd0675) (w 0xbf418d45678a82 0xf2e1e5845c8fd3 0xd0408b871b06e1 0xbf43eb833701be)) (q (w 0x1fb62c384b28fd7 0x1fbe14b82910759 0xaca3f8c3890841 0xace19d8337009e) (w 0x14a23f9c25d04d9 0xdba24ac32b092a 0x1fd616d82c70f06 0x14aa3fbc3e3079d))) (q (q (w 0xcbc385852b8fda 0x39c19747ed81ea 0x6ec1fd47f98546 0x14b21fdc4110816) (w 0xdd22a9c5530aca 0x1fee08c871b8e36 0x16ca3fec0e5022d 0xc7a3ffc5910246)) (q (w 0xd1c19748018512 0x1f6e02787da9007 0x2016196876906e1 0x101229fc5670a7d) (w 0xb121dbc3b703b6 0x46a2b3c3750f06 0x45a403c2c70f1e 0xb6c20148098e36))))) (q (q (q (q (w 0x5d41df83aa9017 0x203e09685ba901b 0x193a286c50d04f5 0x3042dd48118886) (w 0x205616b83789027 0x9b440bc76508d9 0x190240cc24d027e 0x2076321881b849a)) (q (w 0x9e18b80270635 0x207e16880230599 0xdba410c253047d 0x190a411c4030a7e) (w 0xdc4412c5f70266 0x20a611a8462904f 0xdca415c2db080d 0x3d4099832d0ed2))) (q (q (w 0x20b632085f70c86 0x16ea417c1310bed 0x4cc40248318292 0x19042fb864301ea) (w 0x141e283827a9067 0x11fe201847f08cd 0x117241ac3b10805 0x10cc23a48378776)) (q (w 0x20ee061831a9073 0xf72407c80f0bed 0x90a41ec193053e 0xb403e483f81ea) (w 0x210e0a385989083 0x1092422c05f0bed 0x119a423c43503da 0x3d419748498852)))) (q (q (q (w 0xb7c42183829097 0x142c13d438385ae 0x109c102843e8a17 0x4dc136484d8842) (w 0x4fc321484f8456 0xb1c3c1837290a3 0x215607a864090a7 0x14ba290c52104f5)) (q (w 0x1c14294452f8a82 0xdc438f823e8a53 0xac22a0c13301ea 0x1c161ed83d900a2) (w 0x1c7e321822b1025 0x102a42bc289062d 0x17c08c48598776 0x17c3c8811890b7))) (q (q (w 0xe2e0ae838a8f23 0xe3a0f8c15b03e1 0x5640d0438f82ba 0x66e0a8819a8343) (w 0xa9a140c2730501 0x5440ce42a784ea 0xee61c983b8833b 0x7aa218c3970861)) (q (w 0xe541f841eb82a6 0xfb61ca83ec87e3 0x5ca17dc27705f5 0x5541c34173829e) (w 0x13860a984e0870f 0x1225cc6390971 0x122c00244898912 0x120624080048917))))))) (q (q (q (q (q (q (w 0x12242c4850009 0x12f40b14005890e 0x12f625f8162890f 0x58a25fc4c102c5) (w 0x13140b144c18986 0x130e282827a82c7 0x111a13dc50904f5 0x15c422344c58aea)) (q (w 0x14262bb84468a0b 0x111a2b8c579088d 0x161c25744478ade 0x12962be84a4895f) (w 0x129a24dc5650935 0x15fc24e44a78a02 0x13262bf84c8893b 0x111a268c57f09a1))) (q (q (w 0x16042a244478afe 0x134e2c084d28a03 0x12f2240c5810901 0x160426144bd8b02) (w 0x12162b984848987 0x141a25fc573097d 0x157400245078ae6 0x13062ae84c0800b)) (q (w 0x126213dc55d04f5 0x14d424444998a6a 0x142e29a850a8913 0x1392267c4f3099d) (w 0x13cc24544e589e6 0x55e0ab80128917 0x4a0b4c1690025 0x564009415d82ba)))) (q (q (q (w 0x56e0ad801282b3 0x4a0b3c1670025 0x17d400944f38c3a 0x151631680128a6b) (w 0x4a2aec6370025 0x18ec00945658c66 0x15ce31780128adf 0x5ba009c5970025)) (q (w 0x3c0b7400b8016 0x46008816e801f 0x5be1c88279070d 0xa361468177075d) (w 0x56a1c3c0eb1041 0x9b22bac00f0016 0x8ac13845778496 0x9bc24784068af3))) (q (q (w 0x15fe059831a8afb 0xb2c2c0c78f0231 0x165e08c85f68b0f 0xb3415ac04b0569) (w 0x96c24645f585a6 0x1bd43cf826e8c3b 0x934247826e8c5b 0x18ce1a587f88c5f)) (q (w 0x158a31bc7a9080d 0x166437a822b05be 0x190c0a281470b76 0xe0c2ec4563823e) (w 0x18ee21f84248707 0x1852410c845058d 0x211600780110016 0xb1a42ec2f90849))))) (q (q (q (q (w 0x17c16f85818b02 0x21863e683ce90bf 0x218e06180c50c29 0x119a432c58508d5) (w 0x11aa433c58307c2 0x110432b48698eca 0x1462436c65510d7 0xa8c24a486190c2)) (q (w 0x85c18d486f87c6 0x21ce295832c90e3 0xcb243ac51b0595 0xe1e2358387082e) (w 0x17da43bc70104d9 0x6dc1fe4879822e 0x21f61ec887b87be 0xc7243fc1470de9))) (q (q (w 0x142c2ad48818166 0x12c30a43ed87da 0x9c04b86148ab7 0xcdc19d804f0636) (w 0x1f6c40f86149107 0xf9c3934335866a 0x161423443e787d2 0xa7c06f833c8e4f)) (q (w 0x2216154887c903f 0x1182443c2f90635 0xe1a444c2210852 0x10221c3c34b01d6) (w 0xcb2445c271091e 0x16ea446c0e70696 0x51432186f50af2 0x83421d4579823e)))) (q (q (q (w 0x15e60a38578841b 0x83623a820d08f5 0x3d438b87690661 0x11d632086430bee) (w 0x122c3b4c5110501 0xcbc00d80370126 0xc5a447c6f70656 0x1bdc195827d05f2)) (q (w 0xfc2448c5170ece 0x140a1f8c3cf0352 0x148417d48938276 0x1486151832a85f7) (w 0x1bdc140c01b0501 0x17da44ac2db058e 0xbe4195485590aa 0x1444049848a912f))) (q (q (w 0x2182288c03d0036 0x143c2a3889502de 0x20ca2a3c4c30a16 0x143c140486185f2) (w 0x9b244ac2c7058a 0x26c1824899827e 0xa1444dc31d062e 0xa141de83a8913b)) (q (w 0x228614283a8913f 0xa14451c0c10639 0x16ec221864f114b 0xa1418e48a78646) (w 0x229e45386569153 0x227a455c3890e09 0xa4420548ad8712 0xa5c20648af8526)))))) (q (q (q (q (q (w 0xa0416248b1881e 0x22bc18e4281858e 0x1bdc28882809167 0xf4c3fa832b065e) (w 0xec438986510546 0x19141f08823050a 0x144632782db0c26 0x1fd2411c3271155)) (q (w 0x208c32882a3111e 0x145c3b3854f0a22 0xdbc22185370c9e 0xb0c309864505b6) (w 0x229c43586550cae 0x1fd61c4884c8a23 0xf3c2aa8525104d 0x229c1f0889f070a))) (q (q (w 0x193c45686510546 0x144432986570886 0x2252411c86b0caa 0xdc00d80930902) (w 0xb14163832f0656 0xdbc29b85170ece 0x87c1d383168037 0x2114110871f03da)) (q (w 0xec41df81df08b2 0x15ec32b840b081e 0xbec18388270a76 0xcbc195809305f2) (w 0x194415186450c9a 0x14dc3b38655115a 0xb742cc882506e2 0x208c00d82d705b2)))) (q (q (q (w 0x193c45686510546 0x229c28886530886 0x195432b86130c8a 0xe241ec401b90d6) (w 0xf3c1c2889e8127 0xf8445686510546 0xe9e0ba83ac860f 0xcc06d4459850a)) (q (w 0x1c7c11585bb0286 0x190c13882210c86 0x16641de8411039a 0x176416b82dd06da) (w 0xc1c2ab84ff0692 0x195400d84430c9e 0x16ea1b6c65710d6 0xb14428827d1146))) (q (q (w 0x1474292836d06ea 0xa8c45383070aaa 0x110c32788ad0ca2 0xc1e43586550cae) (w 0x21141b6c3bf08b1 0xc1c23d826304c2 0x19641a485d90682 0x110c327801b068e)) (q (w 0x157c41a43078cae 0xa0432885170e26 0xb6c32786550a8e 0x191432684c30a1e) (w 0x7b421b84228503 0xfdc1e2884508b3 0xa8c32883890e26 0x193c32a82850502))))) (q (q (q (q (w 0xd0c1a2886b07c2 0x110c00d83470cb2 0xa0618386530cae 0x21140ba83c50759) (w 0x193c142826304c2 0x1764221828108f6 0xd041a383490cb2 0x122a00dc6570036)) (q (w 0xb24162803b002e 0xa0609d86428077 0xb16283853306ad 0xcf417f80fb0c29) (w 0xbf44414307866e 0x195c220865506af 0x1f5c07d8366878b 0x144614283168a1f))) (q (q (w 0x1476136875b06e1 0x1954299c2fd0a21 0x195c22184410c9e 0x143a00dc01b0c92) (w 0x3ec3eb450f855e 0xc601881908a77 0x6461c4887b0125 0x151e1d782930755)) (q (w 0xc722aac24b1125 0xa1c18e457b851e 0x20d645783169047 0x20d2435c763022d) (w 0x1074382483587e6 0x1c1420e847690f7 0x76c114874c9107 0x1fd414f88968e9b)))) (q (q (q (w 0x18b4321488f8322 0x17643cf884e8c5b 0x190c09c862c909f 0x20c2316c5990bb2) (w 0x18b6321862d109e 0x101c38983e30ca1 0xa4437e86f50c9e 0x1bf616b82f3052e)) (q (w 0xf9c11481db04d5 0x11b4235842f085a 0x10b62bc862c87cf 0x226a2bcc2f106f1) (w 0x4f4409462d8522 0x1bd438f84ff04e2 0xbcc3a785690b32 0x210a37ec6430dfa))) (q (q (w 0x223408d85d900be 0xc7417c80b30bee 0x110c3278285062e 0x10b427a86ff0ece) (w 0x194c37e837b023e 0x195c1ab85790c92 0x6c325886d0cb2 0x194c37e83808e3f)) (q (w 0x21b432c86570ec2 0x204237ec01b0c96 0x195c17e8317050a 0x20c645688109027) (w 0x2044421c3bd07f5 0xddc43686571062 0x6c325871f0dfa 0x1944447864e9063)))))))) (q (q (q (q (q (q (q (w 0xd942b183e30886 0x13d43b388130c92 0x1bf44188653085a 0x195c436871f0682) (w 0x10b600d864b0cb2 0xcac296851b1041 0x193c38986510546 0xbe417e86490886)) (q (w 0xbcc1488599062e 0xe041a082d7052e 0x192c436865706fa 0xef41c645638036) (w 0x1bf61f987550e0a 0x194402f82a3100d 0x2cc38985990bee 0xc7416b829705e6))) (q (q (w 0x110c327828506f2 0x6c325886d0cae 0xf143248563023e 0x39c4398116878b) (w 0xc7417c80b30bee 0x110c3278285062e 0x158c1a0811f0cae 0xd64324835f0bb2)) (q (w 0x10b400d864b078a 0x2dc03287b88037 0x6ac12a81db016a 0x9b413881170232) (w 0x1ec212ac4ff0976 0x13540cd43c5839a 0x1114327419b897e 0x12342a683b8885b)))) (q (q (q (w 0xeac10a8462897f 0xeae1e088a0842b 0x82a26ac0c50af5 0xf1c105454d8776) (w 0x11ac444826c8ac7 0x634422471f849a 0x201e10b831c8f63 0xf04409c28508c6)) (q (w 0x1954216801b1043 0x213e126826c9063 0xcea436c3b10415 0x934137487381f2) (w 0x8561dd82149113 0x117e21c823108bd 0x1e82446c2970415 0x1182447c6f500be))) (q (q (w 0x98c23d48938462 0x20a244bc3f7112b 0x18bc20443c38786 0x228617887548c5f) (w 0x229e222889d0c9d 0x22d613082631089 0xc9c453c8a70ca9 0xd041a58382916f)) (q (w 0x21e605988788707 0x140a45cc8550659 0x22d423c48bb849a 0x22f61a083490bb2) (w 0x176245fc2f90661 0x23061a08349112e 0xbe4461c293062d 0x231616d882d905a))))) (q (q (q (q (w 0x1662463c4351125 0xb5c16e840f03be 0x194c1e48845105a 0x194a464c8c7118a) (w 0x19641a383c7118a 0x1edc23548c58036 0x16ec09f881b0f6f 0x10a411082370c86)) (q (w 0x231440dc45d08c6 0x231632c801b068e 0xc6a465c2fd1185 0xd5c17e850f10c6) (w 0x233618184268a1f 0x192c462850f0c91 0x230446448c59062 0x1174463884507ee))) (q (q (w 0x2306219864b0796 0x1924464c8cb08b9 0x20c446284331182 0x77c20948c18036) (w 0x23163ad83748827 0xf8c20188910abd 0x233e1a382a305b6 0x233c468c3c70ca5)) (q (w 0x233e1d886510036 0xf3a469c53f06e5 0x206c00d43c5878a 0xf3e32c88cf068e) (w 0x100c12283e108ed 0x14f427f87a904da 0x190c09f83730a86 0x233e11082370b76)))) (q (q (q (w 0xa0645a82810bb1 0xec423082db119d 0x6c418843308ba 0xf3c219845d11a2) (w 0xf2c45e801b1062 0x6c41883cf0866 0x109a1e7c8c10c96 0xa141c588b58426)) (q (w 0xc6c18b88c308c6 0x233e00d883105fa 0x1922464c4331191 0xf3e46083cf119e) (w 0x203e4228239101d 0x1ec2422c05900f5 0x1ec6205841107ea 0x1662460c3f908ed))) (q (q (w 0x47c0a385f7111e 0xe041b280b30c86 0x223e1108379063a 0xde41c0887f06c9) (w 0xa4c193888e90ff 0x6c1e78461052e 0x233e3788648911f 0x223e4188293111e)) (q (w 0xde41c0814706c9 0xb0c43d831691a3 0x20c4193888f0526 0x11fc1f083e30ca2) (w 0x223c21483b10cb2 0xb7c468859888ff 0xf3c14b832708fe 0x11fe4188293119e)))))) (q (q (q (q (q (w 0xb22447c3890755 0x17dc27f805f0a3e 0xe042cc811f04e2 0x9f4148887f11a2) (w 0x8841e78643100e 0x11fc43fc01b08c6 0x190c3cf87b6919f 0xa441c0811f0f3f)) (q (w 0x19641ab86f106b6 0x118c110845d0852 0x233c00d883108fe 0x51c3cf48cf879e) (w 0xb7c2cc8381023e 0x10a432c88cf05ae 0x11fc231822108ba 0xfea23fc01b079e))) (q (q (w 0x117423184350f62 0x11fc32982f1078e 0x11fe00d83cf1062 0x1e7e1e7829706f1) (w 0x19243cf838310fd 0xf3c23f83410cb2 0xd042bc865306ae 0xe0e1e7883108fe)) (q (w 0x39c19682550a61 0x191432686430bee 0xf1c32982210c26 0x19241af85d9023e) (w 0x34c2dd837906b2 0xa5c1c08293063a 0xe0c219846108ba 0xbe400d8831079e)))) (q (q (q (w 0x20c4219845d1186 0xde41a083830036 0xe0c219845d052e 0x6e00d8831079e) (w 0xea2069c253070d 0x16c2cb42558512 0xe1e144889a8707 0xc721e7c1b70341)) (q (w 0x185223fc28b0e5a 0x11da2cbc06d00d6 0x1cb6407828107ee 0xb5c02d871d06e5) (w 0x17dc16682d510a2 0x2cc06082ab0b76 0x135417f831d0c2a 0x111432788570512))) (q (q (w 0x192c32a801b0c8e 0xb4a38ec8b70c92 0xa243ba847f0ab6 0x156c04d831c8ab7) (w 0x226a2adc8570512 0x27c19a479f8506 0xcd61548729067a 0x20c60ec81db0919)) (q (w 0x23c43fc1f509c1 0x1c2c2a0826d03b6 0x17dc126850303b2 0x193441986410c86) (w 0x150c25d84ff082a 0x1964325850f0c92 0x218418d408f8e3a 0x21442dd85418182))))) (q (q (q (q (w 0x192c287808f0c92 0x1922047c71d0ca6 0x16ec325850f0a82 0x23c1b8871d10a2) (w 0x6ac25f408f8c96 0x80c2018407030a 0x100e16b855a830b 0x184c3268399030a)) (q (w 0x119c236853d0f52 0x6161f185390b0a 0x22e432445418cb2 0xe2c21082f905fa) (w 0x161423384290a82 0x191c29b85390ece 0x196432883e30036 0x142c2b584308a83))) (q (q (w 0x23c2a088268ad7 0x23e329871d0c96 0x3d417c88790635 0x17dc32088251066) (w 0x150c25d88c90c92 0x11841e5872c8a83 0x184e219854106e2 0x20bc2ad82e90b31)) (q (w 0x195c2a0808e8e5b 0x1f22a0c64b0e3a 0xc0423b8597037e 0x108440782810536) (w 0xe2c230845d0796 0xb5c171855b0b32 0x15041b8836f023e 0x10cc329801b0c8e)))) (q (q (q (w 0x1c7432b808f0c26 0x21443f5408f8c96 0x218c2dd82ab0bee 0x2cc00d86470182) (w 0xa0632482fd1002 0x17dc428870b0c81 0x200405980c10b76 0x150c25d88610c96)) (q (w 0x209c00d86470c96 0x1c7432582810c96 0x23c408801b0c8e 0x6144478650811f) (w 0x191c32c86530cae 0x1cb41b941858036 0x191c0c2855b05ae 0x20b440d41858036))) (q (q (w 0x2222140c6570cb2 0x190423686430802 0x16142a184ff103a 0x196441282810a72) (w 0x80c186856a8503 0x10841f188488407 0x143c17e86510716 0x196432982810c92)) (q (w 0x1614325871d030a 0xab416841858a72 0xdbe2cb86150503 0x1e2a200c3011075) (w 0xb5c17185990b2e 0x119a287c82506e6 0x143a101c46d0406 0xc5a287c6530802))))))) (q (q (q (q (q (q (w 0x61428745418506 0x1c74325801b0c8e 0x143e1498806830b 0x184e219845d08c2) (w 0x61632b871d030a 0xa4c21182130639 0xa2445146418716 0x16ec221864f0ca3)) (q (w 0x23c0c2872d8646 0x23e325801b0c8e 0x61617383c707f5 0x1ec23efc2e70fbd) (w 0xf1c22e8463086a 0x191c32b818505ce 0x10d6047871d0036 0x10cc3d8c3c708b9))) (q (q (w 0x23c38e8657086a 0x1dd415a82d2886b 0xb9c2ad42b58512 0x17d614185f48e3b) (w 0x6c323871d1021 0xe0a047c435011e 0xfcc458438390aa 0x1fae0f28422886b)) (q (w 0x952403c53f06e9 0x195c327880f8776 0x2212408c441088a 0xb54010857b071a) (w 0xc1e15483070516 0x156e12a82970ab5 0xc1c1c784450c9e 0x19241aa85d90682)))) (q (q (q (w 0x192c0478659068e 0xc1e32a801b0c8e 0x19241a082e70669 0x191c325808f068e) (w 0x204432343358036 0xc1c19a838f0036 0xd5a183c6590caa 0x192418383358682)) (q (w 0x192c0478659068e 0xd5e0bb83ac860f 0x215a181c30310e5 0x1766144831d0136) (w 0xdbe1b785970f65 0x11c30a80210af5 0xaa417f833d05aa 0xa2404783410e52))) (q (q (w 0x156a30ac01b0c8e 0x191c4538615071e 0x10b632a842d0036 0x165a2adc8791001) (w 0x166416982fb010e 0x14dc1ba872f05ae 0xbe4194855b0dfe 0x10b420a86450c9a)) (q (w 0x192c0478343068a 0x21e00d86470512 0xa24324838305a5 0x192414f84748653) (w 0xe0c16a447585ae 0xa24324832908ea 0x14dc20183748653 0x191c04383290dfe))))) (q (q (q (q (w 0x194c324864b0036 0x21e00d86470e3a 0xca621983cb1179 0x21c32784430cae) (w 0x192c0478307085a 0x1cb432b40878c92 0xc1c00d86470652 0x192c0478649085a)) (q (w 0xcd40474087810e 0x192c4128087085a 0x23e1728380810f 0x21c0a3801b0c8e) (w 0xa0c1808316860f 0xcd605d80d68653 0x1e521c1c2e506f1 0xb94201c28308fe))) (q (q (w 0xc1c00d8647010e 0x191c172837906ca 0x902183c0870036 0xccc18b442d8ed6) (w 0xb9414182cd08eb 0xde4043801b0c8e 0xc1c00d864705ca 0xbf42a04307810e)) (q (w 0xca41b784028ab7 0x6c32382e5114e 0x191c17285f5010e 0xde21b7c0870036) (w 0xb94183836f06b2 0x6e043801b0c8e 0x96012809b02ad 0x22ea043c28b0639)))) (q (q (q (w 0xc3c0fe4307868e 0x4140c181ad057e 0xd542814107820e 0x145c16441ad84ba) (w 0xd1c3ae888883fb 0xc3e1c483de857f 0x1f621b7c8171111 0x8ac28e4403891e)) (q (w 0x135c0e345998646 0x9b40ff846a89af 0x744243461584ae 0x3cc2444647839e) (w 0xd242aa40ef81de 0x91c111826c8aab 0x73c0e881628c93 0x193604a84e08c97))) (q (q (w 0x103a327c783058d 0x39c08c46538372 0xa2c03682d28cb3 0xc5c012831c8517) (w 0x137e26f81c8804b 0x1c763ec81990e61 0x56a394c56104dd 0xc0404e40998132)) (q (w 0x1cb617e8426813b 0x2222397c1a70f71 0x9ba201c1dd0806 0xf62398c24b0272) (w 0xf4a1e7c3df079e 0xa241d744d989b2 0x1e0e3bd81c48ed7 0xeb23d9c2890639)))))) (q (q (q (q (q (w 0xa4c18e47b98512 0x205e3a785f49023 0xb4a40dc1d31111 0x207617383fb0526) (w 0x29607480a50209 0x1652074c3c70815 0x1682412c06100d2 0x209e41285ff00ba)) (q (w 0xdd2416c2df0811 0x1e82327c2db0c9e 0x4c42ce482f83aa 0x1782098c6790bf6) (w 0x20ce32f85ff01ca 0x19ac30580e50bd5 0xe0408483649077 0xb6c163410986f2))) (q (q (w 0x19d403485fa9093 0x3c005855c90a3 0x3c005861890ab 0x3c29a48618022) (w 0x186a431c0110016 0x21ce005800f0022 0x35a43cc389075d 0xb8c350402f805e)) (q (w 0xd242f8488585ba 0xbc420848a7868e 0x198c1a485da916f 0x10361f9840c9173) (w 0x1526246854902dd 0xc6a45dc2a3058d 0x21d429648bd8602 0x1ada43ac32b04fa)))) (q (q (q (w 0x229e45385e306aa 0x2172464c43308ed 0x229c3d5485d8852 0x229e07d833c8f57) (w 0xb6c1b948cf855e 0x23561d9840491a3 0x235e0ef81e110c5 0x210a46cc03301ad)) (q (w 0xfe4329484385e2 0x236e02780fc8ca7 0x11da46ec3c91051 0x10e4449447787e6) (w 0x237e15186009127 0x11e2470c2a3065d 0x83c23048e384c2 0x57c0f5420f8846))) (q (q (w 0x122426684e302e6 0x8f412080190122 0x1c5427481c5038e 0x57e0cc826b09ea) (w 0x13a40e380370481 0x57c27a80378e2a 0xda0afc19904d6 0x6641e840378332)) (q (w 0x138e1a38600899b 0x108c21b83bd0321 0x1440cf886303da 0x1c4c1c483af0316) (w 0x5dc29a48e5850a 0x239e1d781ef02ef 0x23944738301084d 0x23940bb82850712))))) (q (q (q (q (w 0x5de1428389075e 0x62c1fb845910c5 0xf6c1428713075e 0x1eba472c38902ee) (w 0x1fc2ca882703ae 0xec447387bf055a 0xa141d781710e26 0x5dc1ed83e107be)) (q (w 0x10fc21185f70712 0xa1438982970536 0x6fc0dd816d0c16 0x5dc1ed88e507fa) (w 0xa1438983c10712 0x5de1428713077a 0xb4210ec21d0639 0xc8c2da45f78552))) (q (q (w 0x107c05081f08f5f 0xbe421340a1840a 0x27e04f831a83e3 0x181c102c1770c19) (w 0x118a20fc4430882 0x180a472c3170526 0x1d1e3a385950282 0x10223e7c7cf080d)) (q (w 0x372469c34111a6 0xb6c1ba40dd8156 0x193e034864e91cf 0x1d7e125813b0ebd) (w 0x15d2098c7470261 0x9dc17d45758022 0x15ae1cb856a85f7 0x1ca0d6c13b0359)))) (q (q (q (w 0x1662038c071000e 0x10fc2114073827e 0x1d1e12e87b68b33 0xd6411084290ce2) (w 0xde4231845d0682 0xa4433384430cde 0x176c08f82850526 0x23a632d814701fe)) (q (w 0x16c2475c52506e1 0x682476c6a705ba 0xf6e1ed83d900a2 0x23be2d282df0d31) (w 0x15ba478c0c10b69 0x23ce005800f0022 0xf5247ac2a30661 0x154c1ea48f78546))) (q (q (w 0x230621d88c08aa7 0x2c007801102b9 0x130626084f091f3 0x122a278c2fd004d) (w 0x122a071c0e301c2 0x1ea420448fb816e 0x23fe14b846291fb 0x2176196885d08d5)) (q (w 0x240630681770c11 0x2c00780110b71 0x3c00585729207 0xe7441645738022) (w 0x3d425b87910f52 0x1e4602f82df0e7e 0x2416008800b02b1 0x1cfc483c0e50bc5))))))))) (q (q (q (q (q (q (q (q (w 0x13643a149098232 0x3d448344d98332 0x242e15187ec920f 0x3c008800b0c51) (w 0x3ac07a85d6921b 0x71c39b873e921f 0x4400585449223 0x4442a4913801e)) (q (w 0x71c26e82c690ab 0x245e02e8910922b 0x1cba48cc2910de1 0x246e0e481c50072) (w 0xee248ec1d504dd 0x1a620c0c39f0302 0x1743d043b980d2 0x13942b6491f83a6))) (q (q (w 0x7ae0fc81eb0862 0x13962a886f50d01 0x24862e5812b0c0d 0x462216c42d065d) (w 0x245a491c0f500ba 0x8ac44c49258332 0x187612b861c9133 0x14322b6c8310ad9)) (q (w 0x10c2493c351069a 0x1faa0ffc1ff0ada 0x10bc2a444318852 0x640b9442b8856) (w 0xa9200cc1c5038e 0xd1c1a8834d05b6 0x16143d487d30fb2 0xa9613784f709f6)))) (q (q (q (w 0x23aa1f7c2c107dd 0x11ac3db858b08aa 0x113c226851c885f 0x207c1ea442f885e) (w 0xf56274854f0482 0xb4603582ab05a1 0x1eda227c0f108f9 0xbcc1c0451d823e)) (q (w 0x15b60ee882c8a93 0x1fae2c2878510b9 0x217607a834710d5 0xbea475c3bf0819) (w 0x14ac3fc42fb8612 0x22de1e388b68613 0x11e2494c2e3080d 0x3b422744798866))) (q (q (w 0x19c0318488889f 0x24b61f9840e9257 0x1faa497c737038d 0x1bea498c34701ea) (w 0x40449847bf8f7e 0xa8c425493181ea 0x131613d84c49267 0x24d60d981bb07b9)) (q (w 0xf8c01b82a507a5 0x9bc27a854f0332 0x104201bc24d03aa 0x24de17a82a5878e) (w 0xfb449cc1990479 0xc342b5816103f2 0x1614236846b057a 0xc1c27a84f709d2))))) (q (q (q (q (w 0xd1c126826f057e 0x8f4048887e861b 0x2cc385423d8482 0x24f602c80809277) (w 0x1f4249fc171043d 0xbd420847d185ea 0x114c2024941877a 0x8dc1e084629287)) (q (w 0x251e034873e928b 0x1f2a466c1ef1199 0xe6c20247cb8546 0x25261cf81c88737) (w 0x6643a184eb0481 0x252e13e83ac89d7 0x121624284a901ed 0x12a608d87370395))) (q (q (w 0x11aa12fc4c104bd 0x1743ac44c1868e 0xb6c2d5473783a6 0x20ba442c8850b42) (w 0x5c44a5482f80d2 0x253611381629297 0x24124a7c0690235 0x8e42304905801e)) (q (w 0x120424f42398872 0xfcc37049518172 0x3bc32549538dce 0x74c03087bc92ab) (w 0x18de31b84b692af 0x2342415c1d51055 0x202a4acc82b0a7e 0x184229fc8d10a7e)))) (q (q (q (w 0xf8431b44e389c6 0xc2618486588c6f 0x202e1a9834f0a19 0x1fca4adc4bb0cb1) (w 0x8ec0e347f38e02 0x9bc0e1824092bb 0x118a0e1c4fd09da 0x77c49e495f8776)) (q (w 0x25861568052927b 0x2124b1c0590225 0x98c4b1496585ae 0x35605580d492c7) (w 0x1b824b3c1d31249 0x110435149698ea6 0x127e24f80b892d7 0x25b61fb82631191))) (q (q (w 0x1d624b7c05500f9 0x14a419549718166 0x1a7c1f186a08a53 0x25d6221860692e7) (w 0xd0c28649778c1e 0x25ee09385dc92f3 0x177241fc199107d 0x8dc4af497d8692)) (q (w 0x260624e877c92ff 0x212a4c1c3490ff1 0x119a4c2c1990aa6 0x256c29847718ee2) (w 0x261e4c1812712b7 0x217e15180e710bd 0x26262ff89230b41 0x262e33581990db9)))))) (q (q (q (q (q (w 0x17e2319c95b0c65 0x1b4a4adc65f00d2 0x49c3fe498d888a 0x4cc09685be824f) (w 0x4cc09f85b4825b 0x3c0058624931f 0xc8c35240118022 0xc8c33749918b86)) (q (w 0x175419186ee9327 0x264e4c985bc932b 0x265e37783550bdd 0x1c224ccc02b0195) (w 0xdc41b9899105b6 0x1842d1470986d2 0x75c0e449918d2e 0x264635885a31322))) (q (q (w 0x25ce353897308d9 0x1e021e7c2a9079d 0xfcc1ed499b8aea 0x45c034883287b7) (w 0x3d435b48338236 0x110c337499d8ce2 0x3d42cd499f8cce 0x46c08b805d0b46)) (q (w 0x30c062815c9343 0x110422186d69347 0x269e22286ea934b 0x16b44d4c4410b5d) (w 0x1a8c16e85ac9357 0x19c40cc86e2935b 0x265c46786b4935f 0x265e3778341068e)))) (q (q (q (w 0x269e4d289a70db1 0x1a924d8c4410dcd 0x111436a496b92d6 0x1a7422286a29367) (w 0x256c07a8696936b 0x26de08d811700d2 0x19824dcc2851101 0x13542b748b99172)) (q (w 0x10241ce82c89377 0x176c0738660937b 0x27061d282c8937f 0x157c3bd85170392) (w 0x75c41689c38ad2 0x14ee157853a938b 0x178a014c02902f1 0x71a0bcc7fd0e16))) (q (q (w 0x24a437347518ea2 0x1f4c35849298b5e 0x1ab422186b4938f 0x272e22186e09393) (w 0x20603d82990101 0x12fa0dfc1bf07f9 0x5b446043938726 0xfb61ca83ec897f)) (q (w 0xfba0aac1550855 0x50c2a443ef872a 0x1cde09787368857 0x217a460c12f123d) (w 0xe5c0aa485f8246 0xe5e0ef893682ab 0x164a0dbc1b71209 0x1ffc2da491f8252))))) (q (q (q (q (w 0x1ffc090891e8fff 0x1c7616f871c923f 0x14a440c27d1101 0x75c38e49cd853e) (w 0x273e072823e8e3b 0xbcc1bf49d184a6 0x24ee25d893a93a7 0x1384265800102e5)) (q (w 0x1332000c153097a 0x5f40008391072a 0x9040e581ab03ee 0x60cc8743107e) (w 0x12dc3b687cd09b6 0x18220a9c0f50966 0x4d42ca417d8e8a 0x4d648f87ff0bae))) (q (q (w 0xe4635d84430d85 0xe5648789070c01 0x133636980010d59 0x54e0348153128d) (w 0x1512392c0c30e49 0x263c2fd47458886 0x1540a647ff825a 0x16f2041c08300fe)) (q (w 0xcea48fc65b027e 0x1ab42f382fd01f6 0x1cc18381ad0682 0x1b542e5824d03aa) (w 0x267c22186db0cfa 0x6c20087ff0e8a 0x110c38141ad934e 0x6b61b481ad0e8b)))) (q (q (q (w 0x1ab24c7c4430cf9 0x30436d83070fd2 0x263c0ea899f0886 0x25d60998974860f) (w 0x269c00d898f060e 0x110c36a4307835a 0x1eda183c30713ab 0x113412686ad068e)) (q (w 0x11364cf844308aa 0x11344ebc4430db5 0xc6c17e898f12ea 0x6b44d383070182) (w 0xc1e061861a835b 0xc54226c2e9059d 0x276603582ab067e 0x169c303822b1181))) (q (q (w 0x46a4edc4430b96 0xb6c03484570dfe 0x1c0439a445783aa 0x172c356822b0e16) (w 0x27764cf844312ee 0x181c4ec84570d39 0x263c4ee89db0886 0x115e06080b30036)) (q (w 0x25e24edc4ff0e69 0xc8c05a83710916 0x13f4292871705c2 0x1ab411580b70e6a) (w 0x1b1c38185cb0c0e 0x2774221862b0d1e 0x1c5e01a801b06d2 0xa02403c8070811))))))) (q (q (q (q (q (q (w 0xcc03e428180d6 0x1ac0a1805512f3 0x276a4eec2d70e42 0xdd4403854308a6) (w 0x277434e49db83aa 0x15542f389db05b6 0x13aa2aac01b03aa 0x1e6c369852f0386)) (q (w 0x1c844ee8281065a 0xdae33382d706d6 0x1154204848f0e69 0x1a72228c1d508a2) (w 0xbe422882db06d6 0x1ab407a85550636 0x1c5c22186670c0e 0x115c00d898f03aa))) (q (q (w 0xd743cd850286d7 0x193c34e44eb8682 0x13ac19e829f0556 0xb6c22844eb83aa) (w 0x13ac18e82830d3a 0xdac4c784430c0e 0x6b600d81ad08ae 0x15403582e912f1)) (q (w 0x115e4ba898e86d7 0x10044d241ad835a 0x6b60d684430a8a 0xb3a275c97b0bf5) (w 0xb5c16d869d0506 0x110c023804f13b6 0x155600d81ad131e 0xb5c16d87db0d39)))) (q (q (q (w 0x6c221855508a2 0x27a2aac1ad131e 0x110c2a2809f812e 0x25da0d6c555035a) (w 0x263c0d685558266 0xdae0a1836a835b 0x20120d6c1ad13a9 0x1ca327c0f5110e)) (q (w 0xd041ae85cb0f36 0xbf43f4833b0182 0x9c4229840880e7 0x1c864be86768e2f) (w 0x13ac09d81330bad 0x13ae1ae833a8277 0x201633e81330c0d 0x19fc33b88f50ce9))) (q (q (w 0x186c099853492eb 0xb8c14085ae92f3 0x23441b986a505ae 0x13f43708525132e) (w 0x1a543778889006e 0x9024bdc1d50d9e 0x13a4140897d92d2 0xb6c27a85af0d4a)) (q (w 0x1d7c13782d705c6 0x754125834901d6 0x14c2171c66f0cae 0x261419783a30f06) (w 0xa0c17482cf053e 0xdac05681150682 0x24442d7805b00aa 0x1b844b48459124a))))) (q (q (q (q (w 0x195c0ea86d90716 0x269c00686850dce 0x24a2056c66f01ea 0x64c3d483dd07c2) (w 0x16bc4918917096e 0x1ea428d89bc822b 0xb6c4a38069096e 0x45403586fa86d7)) (q (w 0xb8c2f780ad055a 0x19bc4bd836b0d4a 0x1b6432b868503aa 0x1544b040ad8dce) (w 0x16c2d7819312d2 0x13a439f89230482 0x91413784f50dfe 0x3d41b586a5015a))) (q (q (w 0x1ad417185ef0c1e 0x1b9c32b866f03aa 0x2b60d686d90d0a 0x183c16d80691229) (w 0xaac15786a512d2 0x269c05687d7053e 0x1a14373865703aa 0x10044d340ad835a)) (q (w 0x6b4056856f022b 0xdac37d86a4815b 0x13c36c865703aa 0x1ad4307866f008e) (w 0x6b43738685015a 0x1bfc2bf812685c7 0x9bc4d384f505fa 0x17bc12586e703aa)))) (q (q (q (w 0xb8c07d860f0cae 0x2b40d686850cde 0x49c04f856e824f 0x183a056c0ad035a) (w 0x1a1405681278266 0xc1418d40ad835a 0xb8e0e98742835b 0xd1c1b5c24d085d)) (q (w 0x1e0e17385f48aff 0x1b4c4bb81530d3a 0x2b400d899f0886 0x24a64d38917882a) (w 0xdc4327893b0a85 0xf6c20e88348c9f 0xd243e285e7112e 0x30445948978682))) (q (q (w 0x25dc44b864f0e06 0x19f42bf86db07e6 0x269c1b4899f0886 0x16422bfc0ad1252) (w 0x1662171c5cd05c6 0x5640b4815b0f82 0x110c356415982ba 0xf6a2bfc57f0c9f)) (q (w 0x269a0dac7c1036a 0x1b6a381c57f0eee 0x267c221867d06d6 0x22221b5c7030682) (w 0x1cc33e4703839a 0x15fc4d3836b0886 0x269c48b864e80e7 0x12ec08b897686d7)))))) (q (q (q (q (q (w 0x3043a283710a86 0xcdc1a0831b0166 0xbf4396815b009e 0xdac04e80df06d2) (w 0x27603989a70716 0xfcc17e8367066d 0x13c02680fb07ba 0x2b4039836902b2)) (q (w 0x27c2bf89a7013a 0xbbc140404d80e6 0x13622b804c80e7 0xd74157838b1099) (w 0xb4204ec33b067e 0x7940f8409f85de 0x1bbc156875683e3 0x1d4418686e10326))) (q (q (w 0xffc02e81d3124a 0x3d409986cf0d2a 0x1ac3c542d18c1e 0x105416885af05de) (w 0x1932168c66f0d6a 0xcc40d581d103ee 0xa8c3a18241107e 0x3d436786e112d2)) (q (w 0x6ae32b80690cde 0x7de3b6824d1261 0xe941ee829f0b0d 0x1a40e381c90326) (w 0xc340e688b0861b 0xf340fb86ef12a6 0x1db43c284db0356 0x1a944a384b3096e)))) (q (q (q (w 0x1ad433780f505a2 0x4cc36c80ad07fe 0x195c2b786850c1e 0x6ae4d38415009a) (w 0x17bc1d280e50b0d 0x1a94034809d0952 0xabc15580b312d2 0xbf43eb87e9053e)) (q (w 0x6ac33786d90cae 0x1a143078133134e 0x27608a804d0ade 0x68208ac0c30fd1) (w 0x68620783dd126a 0xcf20d5c04b05a5 0x1daa0fbc2ab0fb6 0xa242ec802502ba))) (q (q (w 0xb4610e83ac804b 0xb42186c3bd050a 0xccc16742d1852e 0xcce030871c859f) (w 0x173a1b5c11f0701 0xc6222bc5ab027a 0x15b43354319850e 0xc5a2bfc59b0cbe)) (q (w 0xa4418b42cf859e 0x36c10480ae8b57 0xfcc38240af81ae 0x16f409b85da8bb3) (w 0x1a9c47086b68c9b 0x271c35746578dc6 0x1e1432b832d0e3b 0x8418e46578b0a))))) (q (q (q (q (w 0x4942c947458046 0x3d41964593825e 0x1a94221869c8eaf 0x1c2c29587568eef) (w 0xbe44bb89c90fb7 0xf1c1de83170166 0xddc1fd82931022 0xbc41c08341023e)) (q (w 0x225e0998676877b 0x1802458c08d09c1 0x4942f14897912e 0x4842fd48b38c02) (w 0x6a090c5dd0b7e 0x4ac2d949178332 0x3ac129842c924b 0x93438e40eb8546))) (q (q (w 0x24cc30542538cee 0x1c0440d471d8d62 0x51c2d0801b1312 0x1a5c33a8761023e) (w 0x13bc07449298d4e 0x206c27b89770b0a 0x1faa499c24d0b2a 0x12cc3b681018202)) (q (w 0x93449980f5128e 0x109c1eb80529267 0x9c10c88af0c36 0xa7c17c831b062e) (w 0x12cc3c2884b0eae 0x22b449985fb128e 0x13bc45740538802 0x2cc27b831d0b0a)))) (q (q (q (w 0x168c12687371036 0x1c402986010cee 0x47c17883410036 0x14e3b0810d028e) (w 0x8640b588290c75 0x22bc3d283f503c6 0xbe418d83171186 0x216c25987850eae)) (q (w 0x1adc30885b101ea 0x4241a0892900a6 0x1d840a3811f05e2 0x2382029c365077a) (w 0x14c1b042198a56 0x12ec0e1873e80a7 0x3d43ab85310a5e 0xf5e4a3801a877b))) (q (q (w 0x18ee47085310976 0x225c35447a581ea 0x13dc27481009097 0x1bfc4a3410189ea) (w 0x42494c01b09ea 0x251a499c1e103be 0x25ca49ac8e10a56 0x144249dc675049a)) (q (w 0x934437895385f2 0x17fc30585fb0c12 0x10fa4b0c0530682 0xbe421284e103e6) (w 0x1d5c0cb81e5012a 0x1d9c3a68241047e 0x16342c184ff0926 0x19d4352893b049a)))))))) (q (q (q (q (q (q (q (w 0xd0434d86a10d3e 0x6a04ac0f5082a 0x2cc08e819780d2 0x195c2598285063a) (w 0xd04126851105f2 0x6a08ec0f500a6 0x238429687c70f96 0x474340867f07c6)) (q (w 0xd044b080f5012a 0x10c4235409580a6 0x263c342411d847e 0x160c08e824d0863) (w 0x1d5c29887670926 0x213417c897701ea 0x2561a080950716 0x1714095822b109d))) (q (q (w 0x1804142831d0182 0x163427f84430d5a 0x25433b82530d6a 0x125204ac0530682) (w 0x6441f082f9053e 0x93445587f50323 0x94e1a086810daa 0xd0445581910a21)) (q (w 0x304490870a8323 0xcb417c831b0166 0x16342c184bb0ece 0x18ac34786c707ce) (w 0x3d4080867d01ea 0x94c1a08191083e 0x64602980950886 0xc740b6821b0b31)))) (q (q (q (w 0xe2414283fd0a8e 0x93433e816d9156 0x14c04a84430322 0x13b4248870a8323) (w 0x7942e9823f0256 0xc6c21280b30182 0x60c458421b81ea 0x94e42788890e16)) (q (w 0x4ac2d7842b0ba5 0x8fc0fc8253025e 0x1d5c29884bb0926 0x1054214821b05f2) (w 0x93407a81010d9e 0x20f419741f98682 0x160c24987670482 0xfa40fc846b0b1a))) (q (q (w 0x3d4126834107c2 0x1c2c09585d283f3 0xbe418d80b30182 0x160c25d8767065a) (w 0x3d40fc846d0b1a 0x1a1412683650c1e 0x14c1a081910dce 0x26420c8c361012a)) (q (w 0x12c00d81bb00fe 0xa6c14b877b0562 0x11b41fe87130b1a 0xf840df828502e2) (w 0x1ab4455887d0a8e 0xd04126874b0886 0x2540c886770d6a 0xf0422e407f80a6))))) (q (q (q (q (w 0xa5c1b5884e812b 0x107443e41918442 0xa1420e83a88377 0x25604a85110782) (w 0xa7c0dd41bf80fe 0x7c43ab41bb8656 0x3d42498767047e 0x24ec2ff858d0b06)) (q (w 0x124c2c1811c83e3 0x3d408ec5310ece 0x23920fcc60b0e3a 0x7e210dc31b116a) (w 0x4743ab41f990de 0xbe40fc860901ea 0xd041c581f10436 0x47603f81bf00a6))) (q (q (w 0x646230819108b9 0x2cc148836b0e15 0x1d5c17c831b062e 0x16342c184bb0ece) (w 0x6440f8c42908d6 0x19d42ff80f50202 0x16520fcc07f0682 0x3d40a3860b0ada)) (q (w 0x13ec08083810f52 0x11740c883b1052e 0x88428e83808203 0x64618b88e50522) (w 0x1d9c0c882f90375 0x404214846b0b06 0x47c3ed41018682 0x2cc17c81918702)))) (q (q (q (w 0x6ee40888c3052e 0x17ec0dd81f108b9 0x4740fc83650202 0x40603f80530682) (w 0x4761f1877111c1 0xc5c05982910321 0x6462fd887b0636 0xcb40c8876710cd)) (q (w 0x47433f887105f2 0x6ec22e84630852 0x19d434085fb01ea 0x14c1a08101049a) (w 0x24c2080c36100fe 0x646259811d8eda 0x7f20ddc1d50035 0x222431784f5073a))) (q (q (w 0x168c02f81dd05be 0x7c608f81470c02 0x774214886904d5 0x23fc2d1845d0442) (w 0x7c41c082f3052e 0x1a5c03f834106ca 0x19dc12680530d62 0x1fe08081bf0d5a)) (q (w 0xd82080c7451081 0x4ac3ed407f80fe 0x2cc06085d50c22 0x144414282f9063a) (w 0x1a1c03f86b70682 0xef400d41bf80fe 0x1b6c22186ee83e3 0x16c40ee879083f3)))))) (q (q (q (q (q (w 0x1e420fec11f028e 0xbcc2d881dd025e 0xd9430881fd0702 0x1ba434386b70d4e) (w 0x1fc0df86db00a6 0x494492405386c2 0x6fe22186ba80ff 0x1ac20fec5210c11)) (q (w 0x1fda129c69705b6 0x251c30142b18546 0x110c2f743a98d52 0x1b821dec79b0496) (w 0x133422186b511c2 0x1db43c287cd09b6 0x1a448484b3096e 0x1ddc4bb89070036))) (q (q (w 0xd043b0811f061a 0xfa6029835f082a 0xff634b87db0bfd 0x182c27f824b1239) (w 0x1f6c29885d70bf6 0x20ba215c90f065a 0x19dc30086b10456 0x6c21586b50b8a)) (q (w 0xbe418e80b307fa 0x1b4a215c511050a 0x18ec4e4443f9396 0x1ddc4bb8907087e) (w 0x4d2215c42b0923 0x10ae215811f0a92 0x124e17981490701 0x1d3a248c8a50921)))) (q (q (q (w 0x47c1c084958182 0xd041f4842b0922 0xd8c1f4c05306be 0x179409286028857) (w 0x1dda09dc13b0cf2 0x54c00d4491861a 0x10fc07a8934899b 0xd0400d830d12ee)) (q (w 0xc3435d44918922 0x27228ec6c30886 0xa1414380d70216 0x1ffc060831d0066) (w 0x124408f81310a3a 0x1ab204ec42b07d2 0x27435a8443061a 0x180c4dc890a813b))) (q (q (w 0x42e1a086990d7a 0xff61a089b907f9 0x1c220fec75703f9 0x7f43b38537114a) (w 0x144417c810b07fa 0x1bdc36a410b8682 0x9f437c84430d76 0x2cc296831d0a36)) (q (w 0x3d4151890b11c2 0x42c3bb8977087e 0x228c2e3410b8682 0x19e4301812b050a) (w 0x7f445287fe83fb 0x10c4099839083fb 0x42c0fe839192ee 0x1c5a085c09d07d2))))) (q (q (q (q (w 0x14f427f87a90376 0x225c16d88d10a86 0x1ad433b86a90d62 0xfa404e810b0d2e) (w 0x2754373409d8682 0x7f605483348217 0xbe418e80b30fb5 0x5dc2888285066b)) (q (w 0xa8417d41778682 0xcb41978105014a 0x13d427b8767095e 0x1e6c2e5822b04da) (w 0xfa622186c70bce 0x12bc08280a505f5 0x5e43f684b30542 0x7c417c831b0166))) (q (q (w 0x1b3c2e985ef0496 0xc6c060841507d2 0x1ddc1de81f105f2 0x243c0bb89770862) (w 0x6fa052c09d0682 0x2941af86c302ee 0x2432052c09d00a6 0x151c389818b08b2)) (q (w 0x22ac1c4828507ee 0x8742a3417780a6 0x193c0bcc389050a 0x29604e80a50d6a) (w 0xfcc41a88af0669 0xa86062882283e3 0x2b402681f10d69 0xd040bc89770542)))) (q (q (q (w 0x296052809d00a6 0xbcc3a780c10269 0x29408f83630702 0x1b0c0bb81be826b) (w 0x274029813506be 0x15d401980dc82ef 0x1ffc389818b0422 0xfdc23884230262)) (q (w 0x22ac1c48285075e 0x10c206ec369023e 0x5dc09a80dd0aaa 0x276029809d014a) (w 0x117426383c10c81 0x184c04e40a58866 0x220c41a405380a6 0x1ce4340409d87e6))) (q (q (w 0x16d409b85d6826b 0x1a1a03fc12100fe 0x1982090c5f1024a 0x14a439a413780a6) (w 0x62e3b2891c82ef 0x19ac2fc885f0b35 0x7c632f86690bb6 0x2182108c2190231)) (q (w 0x3620efc1df03c2 0xd8206cc22f0156 0xbe443a42199086 0x17e217dc31b063a) (w 0xcd632d86630266 0x8660298219133d 0xbec11080b31181 0x17e44ad84630b36))))))) (q (q (q (q (q (q (w 0xbc41c083c7028e 0xa8c1b0865f0682 0x197c334865b0036 0x198410c836500a6) (w 0xedc0aa421980a6 0x1f1c2c182b108ce 0x96c29687670f52 0xf8c151886f0656)) (q (w 0x196c335866f12a6 0xd0432f86690ce2 0x55602982190732 0x5520c5c18b0fa5) (w 0x5560298661012a 0x83a1b4c053133e 0x1d9c2c184670852 0xd0410d82f90656))) (q (q (w 0x19c433582a307c6 0x14c1c5865f0cd2 0x4dc1b481550432 0x83e456899e82ab) (w 0x83c4cf816d02a9 0x1e820b6c05302aa 0xfd43da420f825e 0x3a445b8463028e)) (q (w 0x86617883c70ec2 0x166c11080b3041d 0x83e17988ff0e9e 0x218417d819f1399) (w 0xec42318829042e 0x166c03882df138a 0xe04084810d028e 0x86433581d5041e)))) (q (q (q (w 0x197c46383410cb6 0x17e415086190cce 0x2540aa801b12b6 0x14c0b6840106ca) (w 0x256463886080e3 0x4260ea895b038d 0x1c609b807106c1 0x197c2fc895b130d)) (q (w 0x19ac1d8853e821b 0x22b41f080dd0e26 0x197c1a088ab050a 0x19fa06ec07100a6) (w 0x1e8209bc5dd0612 0x13e20aac05f03ba 0x4e42ca416d894a 0x49c36141398bae))) (q (q (w 0x83e46f8608824f 0x267a10cc8f91335 0xbe40bb421b861a 0x8ac4cf85110036) (w 0x196c151864d0b7a 0x19ac32f86690cde 0x124c0f841778436 0x5de1a0821b02ee)) (q (w 0x5dc331810d0035 0x14c33486610bb6 0xa84186804c821b 0x247a0bbc6630cde) (w 0x1341b982851146 0x19bc44882a10a6e 0x198c0bb866b05b6 0x4341af86690546))))) (q (q (q (q (w 0x14c1a086610cbe 0x9144b8410d80e2 0x17e4408895b023e 0x22843b0809d039a) (w 0x16f204ec01b086a 0x15fc13884930456 0x12dc37f87a909ea 0x256c09280e70232)) (q (w 0x19ac0ea83b30bf2 0x1c40bc8667013a 0x176c337865b0cc2 0xd8c029810d0036) (w 0x198c06e899e813b 0x434038809d06be 0x1c4052809d80a6 0x17e44ad87a0814b))) (q (q (w 0x193433580b303aa 0x88411b83c71022 0x196c21984c708ba 0x1c404e801b00a6) (w 0x25b41e5809481bb 0x14c05280dd0866 0x4e2029c071013a 0x18b41bc40718b26)) (q (w 0x1fe44c183410d82 0x196204ac6b30d46 0x25429884bb032e 0x25635186b3024a) (w 0x176a04ec1290b39 0x198432f86690612 0x37602f811a814b 0xb22073c05d0235)))) (q (q (q (w 0x154088410d9102 0xe041ac862c8273 0xd6c44e417786fa 0x7c6190850c82f3) (w 0x86e15181991229 0xbee0e4894b0591 0x8c442a83f901d1 0xc2617888dd0f0e)) (q (w 0xcae39f8701109d 0x1f52184c3090ac5 0x1f521b0c14b0182 0x1d14035855d0186) (w 0xb3c3cf436186c2 0xd8417283790506 0xde41ad879e859f 0xb3e04782cf05ca))) (q (q (w 0x17b21b0c91d0035 0x47c092837d02f2 0x5dc446838086c7 0x964113848c82ef) (w 0x9663ac87a103f6 0x9f42c380410ea1 0x2d418e80e30916 0x1a412c80b3016e)) (q (w 0x1044a285d08083 0x1b340bc80418bda 0xb3c35186350d26 0x15c418486e503aa) (w 0x18341b183990892 0x1a4c366804081c7 0x75416786a30c6a 0x11242b883090dca)))))) (q (q (q (q (q (w 0x10630683630732 0x123400c81a704dd 0x88c11384ff0ef6 0x7542b6888b0ad2) (w 0x9f401d4019899e 0x2cc05a8517063a 0x88413888c109ea 0x16b400c83b108c6)) (q (w 0x1040a281470ba2 0x5dc071837905ae 0x1b340ea857106c6 0x1b9422486350d26) (w 0xb3c351860d0612 0x66341801b0732 0x11ac2c684ff06c1 0xd6c37685ed04ba))) (q (q (w 0x47c149889b06b2 0x23fc1bc83810682 0x1b9423084630852 0x143c01dc6830612) (w 0x25438286de8083 0x11c41ac835f0bda 0xb3c020845d0416 0x1a0c3068019071a)) (q (w 0x16b405981548033 0x641bc82f30e9e 0x88411b85d10256 0xb3c35186830076) (w 0x6618486e50c1a 0x1cc401dc7010231 0x26e4460404181ca 0x195445285d10456)))) (q (q (q (w 0x1a0c4d586eb134e 0xb2204ac60d0032 0x1d2435140e389ba 0xb4a0aac05b00d2) (w 0x43408d417780d6 0x1a8a12cc6ff0a2e 0x55603481550512 0x17b40a3817913a5)) (q (w 0x13d437f811901ca 0x19540aa866d04e2 0x1744115860d0256 0x1a0c4d38095114a) (w 0x9b2167c0190dd6 0x17b43ce80e50076 0x1b9417b8381028e 0x4ac11582cf03aa))) (q (q (w 0x19540aa88a50ba2 0x1a0c30680950cda 0x6600c89a70dd6 0x16c03487890d45) (w 0x5564a089a6812b 0x1a0c32a81d50dca 0x7543728411078e 0x1a0a167c6830caa)) (q (w 0xb0420342f783aa 0xb8429b855f06e6 0x7404580b88613 0xd8e08d81c90232) (w 0x1a41b2c2830d45 0xc2437f871506c6 0x148c293849d04f6 0x31c0608325063a))))) (w 0x1a0c09986930d9a 0x112400c86c10c1a 0x4f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(12,16242188402),(13,46),(18,127007485673606),(19,1720455),(20,126457193234599),(23,720660063086346375),(24,70124486732194071539032209),(27,20771479611373918284407259527203119136),(29,1445673074652561422),(32,160950038533970314825782403086),(38,1117019160418656353),(41,133605495619790),(56,85771571175457),(57,1085496716705276043),(63,10470228001),(64,792721505079378060),(65,554660008236408864685138469000),(67,13892763783),(71,15101190304),(73,1094504467595583690),(74,73148535419258516692787215),(76,98416425255046),(78,648553532928286745),(79,1085487920612253835),(80,16443400371),(82,4746623651377054813670966399590414),(86,1117024664419352673),(87,5903660749251633365128),(105,940939013525403965817992208413),(106,55617266144289887205113992),(108,815239504021627030),(110,10551893412126692392977),(113,1364634672860545038),(115,10551749296938616537105),(116,136905372827856),(117,309517351981630540618521722909),(119,122407096840658888262115334),(127,14631010459),(128,7674566194725924208775),(131,25942769225122153660669548427196984680334556897306),(132,91281499948405366939050026),(133,136355549855856),(134,1504246261308645390),(138,16309248147),(142,1032515439619671655611281924127),(144,1134992876326101023),(147,1117015860943790113),(150,83569393541151),(152,15033565217),(154,1080949679992578107),(155,4746470112355399432226868566417422),(156,66496823744058005491163275),(157,15033663521),(169,2312459644815663563120083462258719),(170,1117025764669522065),(171,91819019944070),(172,74962367019223544285446278),(173,98416089710726),(174,124804368777350),(175,155186539809360769894013406616960666820642),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(182,2629913),(183,194621209362531),(185,1324114368224616454),(187,936862535235281035),(188,1089998118517973149),(190,1360215733547810830),(192,197920146923559),(194,1135044011470176463),(196,132505111175335),(197,309519165923766780676683456544),(199,936857586560737416),(200,710651029405472784137509625887),(203,5301854223),(205,2150183021712667094620374800023562),(206,10994736881380184383498),(208,8892393622246639878282),(213,936862535571259531),(214,133055537922194),(218,1139543212648317117),(219,130304208887976),(221,7583834161),(223,126458870571104),(225,1059696320886729280101571313679),(239,1085466478122246202),(245,4427745561524495081490),(248,123314123386405014953541657),(251,990912328505090187),(252,138555109982332),(254,720662262310920328),(255,19940793260981850140194676532354359330),(257,63140865398124028221031242144504447042),(258,129208119345182),(261,138555177189608),(262,1139547061408858332),(263,1053962164874338334),(264,264946977058585738679398121486),(266,136905372786914),(268,9335174031206992150696),(269,264946674421302480245042307086),(270,1622183),(284,139104932503705),(286,6368958896100940945220405467365416),(297,8855419053355559501905),(298,127558852821199),(300,15237370936287136309262),(303,2515266397298923014271456770277404),(317,5050919200533899026479980254461999),(320,1058460275534078091),(325,114363102011527),(326,127008761307271),(334,247613398103490317664657686534),(336,135),(338,136905372598448),(339,12175328519691929477130),(344,109412398870107956041179215),(345,1053963273782313166),(346,1053969321029140687),(351,309514329630138468605683433504),(354,307039356319764441765379588124),(359,8929160977164671008817),(360,15503859910),(369,6125867102185684126416274194628622),(379,1089933789570146351),(381,6775072593529606585026371066912782),(385,1094495670428213395),(387,83022390018112),(388,15200626076826045120544),(390,1974503),(391,1094503917571096746),(396,14094090375),(404,16309149843),(405,309512515282083774287235506190),(409,37783101309046414865981457),(410,15032860705),(427,127558852591751),(432,1441214007528095776),(433,6125995886027391267883892699496462),(434,133054262558798),(437,15101198369),(438,16175128745),(439,309517654212968340240143351840),(449,15101296847),(451,133056410894543),(453,15705358563),(454,16242229475),(455,16242262243),(456,136354878717985),(457,36271648864090106494255138),(458,119857236893723),(459,136905372311697),(461,13577312604388663779376),(467,127558852591785),(468,708169410360348741612343779360),(469,16711999714),(476,8265069139324829949967),(478,9150620974240502358075),(481,16711999657),(482,109416679050661412314103857),(485,16712106153),(487,1058470171944542346),(490,1022604971449958754996294475818),(491,10551947481162623221791),(493,1139543212648317100),(499,517282369375258677201055587894100954152994),(502,33853944816845430664478764),(503,37480722275694266527793196),(504,7383693401798483610300883088785451),(509,1135039612953886928),(512,1990803),(513,309519165923712737481087778833),(518,1139543212648366256),(521,8892393620597372199057),(527,15771574302),(534,27808651491857247890653210),(535,37783396411922745173442592),(536,16644882496),(538,139104396075184),(543,136355147202666),(547,213863065600102),(550,932356186828841102),(551,117570471193471488694116358),(552,36574175408367542557073440),(555,8855121781696299016225),(559,139104932921525),(570,121510733373638),(571,1139544862318485692),(572,1139547611231649980),(574,14351864145614343323654),(575,13960339591),(576,14499438098204019736582),(577,36271464338120168576663576),(578,1825580289944514897476308764278790),(579,14315123789751604543522),(580,14942159955973048975366),(581,15089733908562725388294),(582,15089887040847405711394),(583,3023169),(585,15100747921),(586,1712281),(588,3318025),(589,3481873),(591,1765424249612419078),(594,3449113),(595,3547417),(596,14206428078128464511811598),(599,3416349),(600,3023135),(604,74957828291418468139728920),(605,3547423),(606,14499591230488700059682),(607,9335169527061702738093),(608,14020088509750865256508),(609,1769969634775760962),(610,36271980905509824229900354),(611,139104933011640),(612,3186983),(614,282282671486287056044931940383),(616,3186987),(617,3219755),(618,1892487),(619,1445681871819456526),(620,32644945066125572801159182),(621,3481903),(623,34155991687194967395319822),(624,34458075442046894512341010),(625,1135026959375114270),(626,131951059410991),(628,3383611),(629,1139531116342124698),(631,1711498158918041660),(632,16309248135),(633,80273610948675),(639,3547457),(640,3219811),(641,29319845722916825407553568),(642,215512333041766),(643,1787984033285242946),(644,222109402808422),(645,1824012830304206914),(646,1837523629186318402),(649,132506252443855),(651,3383631),(653,3481935),(658,3514721),(661,2842911),(663,3514715),(665,16309346523),(666,80273610948638),(669,1094503916765421707),(672,1720527),(674,1035908187906162790),(676,15100805265),(678,1135044011537342695),(679,3383659),(680,1080943079768596527),(681,1562807901146923050),(685,16309248207),(686,1089951383434608754),(688,1445688469694529562),(689,138555177189617),(690,1080944184179867760),(691,29319698112943136233275424),(693,36272091640008665385680948),(694,13577312602188029632529),(695,1116972981198831736),(696,224308426063974),(697,1053941280395296874),(699,11806208973589243494429),(700,16175079644),(701,15503376519),(702,34156139261156903793066016),(704,24181431311140196295327758),(706,3416445),(707,23879015370781403396653070),(711,94905289007684416478355482),(715,932325396946477102),(725,1720529),(732,684627416971264024),(748,9335137998015014060238),(762,128657491886287),(763,1058466322915647630),(778,114859759342597481028821024),(780,80273610948666),(781,80273610948672),(782,123617277192009961460531234),(784,927821796849270862),(786,981864992377716826),(788,1008886590141939808),(790,16242131153),(791,309519165813032273038830600224),(793,309517351944682983435171766286),(795,1292663392767180848),(799,1135006073687965820),(803,117269494144196338226946082),(804,11806208973589042167833),(805,122105197422654854925770786),(807,126458467917914),(808,15503843481),(809,1139543210836074669),(888,16309248198),(889,7583703057),(890,9664602161),(893,13893189774),(894,76473487400253688167137486),(895,3383583),(896,2629919),(897,11806713413031996907552),(899,1292568831210160160),(901,10551947470165694996502),(902,94017909022854),(903,1292568830941724704),(904,1008859099196284955),(906,3383599),(907,911220587444230069240163860512),(908,1035947767907999771),(909,1292586425275514912),(911,940931153109499728499986358304),(912,981870487184056384),(913,1080943081916342302),(914,1794195),(915,1878069771875745852),(916,19647258443765338347929626),(917,133605428519114),(918,133605831172274),(919,16616688737389691836617105506075492358),(921,2515288693821595256373964144181282),(922,11806425149669892284448),(923,2398346971400487747601),(925,792347517355601883927392223264),(926,13288808583),(927,10551947470165694996494),(928,86441775180659589822799886),(929,11142315338119512449038),(930,1171591),(931,37783211921949165929889821),(935,1712278),(936,14508844018487257410519054),(937,136347495784491),(938,1139543212648366288),(939,12765561280206010277919),(940,19647258394216945615552526),(941,2892097),(942,1445708812874547232),(943,29319845686888028321480733),(944,16175079584),(945,1292586425543950368),(946,3121473),(947,3383643),(948,224307217752070),(949,127008761307302),(950,3416379),(951,2580767),(953,1134987379708313724),(954,127007553347786),(955,136354878570574),(956,19647258394225192422604814),(957,3547439),(958,1747451636638908482),(959,16644980800),(960,1139547611231699122),(961,132506856407247),(962,3416411),(963,16712081592),(965,13960339598),(966,139104933011688),(967,2744607),(968,2292167328366708793777896890294289),(969,111610095067270),(970,936862535235272838),(971,990912328639307915),(972,1134992872366907451),(973,1035913683047817277),(975,16242131151),(976,19647110820264355939139598),(977,14508844000472858901004302),(978,32342160285471893740584991),(979,126454307012635),(980,3481969),(981,1135030266030686301),(982,11806208971939372072977),(983,684613670324084766),(984,16712106225),(985,15503843478),(987,37783211921949166198521888),(988,127558852665510),(989,11142315338119445266446),(990,19647258394225192691040270),(991,1058470171139195019),(992,1139543212648317098),(993,139104597278781),(994,1139544862318485724),(995,3481963),(996,139104060407989),(998,3416427),(999,111230510447942460804562992),(1000,132506990731409),(1002,1695894),(1003,133605361270938),(1004,13577366650333239574576),(1006,702630265642000443),(1007,16174932170),(1008,103915929870492),(1009,115462613680263),(1010,15101296790),(1011,16711614569),(1012,16309248150),(1013,1032515441575152628765896966170),(1015,15503859878),(1016,1099011915513651410),(1017,10588994084000590200861),(1018,9298276039463637147858),(1021,29319698112917294823981070),(1022,10551803340134145040406),(1023,10201341985),(1024,127007687565462),(1025,12765709902292852490266),(1026,126450683093025),(1027,34155991763778153507848224),(1028,29319698112917294823981078),(1029,15052993577442286780445),(1030,132506655146153),(1031,1121528813870399695),(1032,1908886),(1033,16712007911),(1034,15101296721),(1035,128657491878038),(1036,309517654397557380915957006361),(1037,96718677547955175890878481),(1038,1135039612953682062),(1039,120960976511003),(1040,2040039),(1042,79170139185167),(1043,113259361722383),(1045,111225344855148633803726895),(1046,13577312602188029493265),(1048,123616834470152191827386402),(1049,86445796863591736867545110),(1050,139104396075218),(1051,136905574195431),(1052,1139547611231781084),(1053,131951865233435),(1055,94904624852840169098043423),(1058,53199119357155448965939336),(1059,136905506832565),(1060,12322934001327489499150),(1061,123159932780577),(1062,1135043461848514770),(1063,11806479192865622130720),(1064,113253993013263),(1065,29319845686895725909377038),(1066,1089970077414260850),(1067,15503868111),(1068,1121528814205984976),(1069,10551893412126692425745),(1070,309514329630138465305336471574),(1072,98967590600762),(1073,98967590600734),(1074,1878069771875614780),(1077,29319845686869884500394006),(1078,138555177189481),(1081,98967590600768),(1083,1292568831210225696),(1084,1094503917571063974),(1087,34458075464564892649193490),(1090,1080977169931051089),(1091,1228883),(1092,11806479192865622065184),(1095,136905507037415),(1097,16980582581),(1098,1139540462862180509),(1100,11806461196059701379097),(1101,16242131142),(1102,16242237658),(1103,16175128802),(1105,1622169),(1106,1892505),(1107,990912328102027403),(1108,1892502),(1113,981870486714064929),(1116,1008926173768163386),(1117,12322906976431257542670),(1118,16308682899),(1119,1558361475654434842),(1120,2398328957001978265617),(1121,1908946),(1122,1445708812606111776),(1123,16712097973),(1124,1139547611231781052),(1125,16309362907),(1126,133605831172243),(1127,1058466873409249419),(1128,12987016787981905813536),(1129,66797320966296613190762528),(1130,13577348635934797389872),(1131,1085466478122246174),(1132,720660063086346385),(1133,111610900471954),(1134,16712081577),(1137,1139544860908757149),(1138,16711827640),(1139,12987016787981637378080),(1140,8301931138016234053690),(1141,9335137998015349260457),(1142,9298086833846011830353),(1143,8265069165717538734161),(1144,10133684248),(1145,1116991675178483832),(1146,12765628834200420999194),(1147,13355924648408021327914),(1148,124806650757288),(1149,1012654900665982928595003260938),(1150,1914091971019407408),(1152,127001244287006),(1153,810742502202212376),(1154,98967590625448),(1155,981870484633411611),(1156,86446239585456102966550542),(1160,225322920576877649162462814222),(1161,1035926881885814886),(1163,7181131819),(1164,16309248209),(1165,3367548648892260790728930442054176270729756678),(1166,11806425149670160719904),(1169,86441553675605619815735313),(1171,15053106169082507141186),(1172,11843219566322291834911),(1173,122406174417886809864421391),(1174,1139543212648169648),(1175,1292559484488859662),(1177,8892312527214696603738),(1179,136905372336273),(1180,11585037196439035723823),(1182,72845455256526777952116878),(1183,101167016362023),(1185,13577348635934797013040),(1186,16711999641),(1187,86441553765684210439553055),(1188,11142306355109513519118),(1190,1000285777286411091199117246489),(1191,10551893420373096783894),(1192,19948530510337430280814598),(1194,136128068075627420567365118791552516448262),(1195,23878683284360327426474001),(1196,279807093454708262015361998880),(1197,113253590360079),(1198,91276150149420264703877134),(1199,136905372786872),(1201,76472675437228434505547921),(1202,6493974569610130817105),(1203,264946673867810079443064709137),(1204,136355146301483),(1205,136355683876942),(1207,62870046285209169762017416),(1210,104580717454789893650120730),(1211,16644882462),(1212,657601420891791393),(1214,94909827478717237681414170),(1215,136905372786841),(1216,1256559277255524418),(1221,1080992560945946667),(1222,128658296430698),(1225,1116976276981882938),(1226,9298275989428407902297),(1228,46528334626496956945752466662210273286),(1230,1135026961186545691),(1231,16644882490),(1232,86446239531406310368337942),(1233,15234949258),(1234,16242229369),(1235,16644980966),(1236,136349106462736),(1238,8929151952371149709393),(1239,1135035757279698987),(1240,136355548913776),(1241,131956831314032),(1242,133056343687246),(1243,86446239810629487265308694),(1244,1892375),(1245,1117019710979915896),(1247,981870484566302747),(1248,12322888955985366671374),(1249,111527207249060129654824974),(1250,279805884750195533073965260814),(1252,136354878668890),(1255,11584825526706189361181),(1256,11585118260681968443421),(1259,138553901154425),(1260,8080606234080179265675),(1261,299615645240530850851462701088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a043c0c5010d 0xc9630680690faa 0x1c2c1b4c9d90d65 0x1a4351805d0b5a) (w 0x4cc059811701be 0x19b400c86c10d06 0x1bfc19280c30aba 0x183403486a3010e)) (q (w 0x6c43f38404864b 0x884111822702c6 0xc2439a891d0a16 0x1a4c36684f50abe) (w 0x6436086830c6a 0x60417088fc8613 0x9c42a5877d09f6 0x2dc064803d08fa))) (q (q (w 0x72408c81c7016a 0x1bfc38a83250236 0x112413d85d10612 0x4cc31a86930d9a) (w 0x64360860d0d06 0x174432886a28193 0x1bac228832305b6 0x1a0c09980c9134e)) (q (w 0x32600c86c10c1a 0xd8c12c82b71301 0xa2435180690596 0x1bfc38a851704fa) (w 0x9c406084f5063a 0x1bac19184550ba2 0x4cc34986cd134e 0x64360860d0d06)))) (q (q (q (w 0x9ee11b87868303 0x1a8c03482d904b1 0x88413884f50506 0x1b0434181330f0e) (w 0xb2215bc31d0032 0x145c1b282c980d2 0xc26306831d04fa 0x1bb421c81a310a9)) (q (w 0x89c30e8461091a 0x9c413782210446 0x87a0d1c6350d9a 0x102a050c4610142) (w 0xb5c22d843d07f2 0x87c3d886e4843f 0xa4050823110aa 0xe640d184f50612))) (q (q (w 0xadc285850d0a12 0x1a0c099831b063a 0x237422486c10c1a 0x1b940c0827b0ba2) (w 0x1b3434980190192 0x68c10b87868347 0x32606486e50302 0x60616c834506e5)) (q (w 0x68e06280c30ab9 0x46210fc0891331 0x2d4245427b81ca 0x18343ff87a0856f) (w 0x6436080b30182 0x24bc08d43098d06 0x33a1b1c05d064b 0x5600a83230456))))) (q (q (q (q (w 0x68c02880490df5 0xb2416b82ce80a3 0x73430686d7074a 0x195434181d30b5a) (w 0x111c00a8172819f 0x191c26480cf0732 0x13d40e3864903a2 0x1bfc25284db0a36)) (q (w 0x253c25484b5096e 0x174402886a300d2 0x1b34336860d0182 0x1a0c00c86c10c6a) (w 0x560c980b30caa 0x1b04028c1330c19 0x54067c6830032 0x253c16d871a802b))) (q (q (w 0x1a417486a2859f 0x3221b2c60d0caa 0x195400c86c10642 0x8ec070825e8193) (w 0x1f640fd891b034e 0x1ea4138826f038a 0xe7c1da84ff0ef6 0x202440385430a7a)) (q (w 0x87c49540e186ea 0x19b210fc0670932 0x87c0b1823b8492 0x9bc08b81fb044e) (w 0x13fc25d84a704e2 0x1a0c31a86930d9a 0x1dc06780b30caa 0x183406085d10192)))) (q (q (q (w 0xf941cd83d0843f 0x3bc1b44195832a 0xda606f86350d26 0x22618880890539) (w 0x5b639a816d0199 0x2240b682231299 0x18d434986cd06d2 0x68c01a80b30d06)) (q (w 0xdc403486a300ce 0xbdc064821f0a86 0x183406085d10caa 0x22606780190d82) (w 0x142c01580a70195 0x89c0b184991256 0x129427a82710446 0x22408b84b50dfe))) (q (q (w 0x87c2ab8569032a 0xbdc06480e105c2 0x1b0431a86930d9a 0x33c05986830032) (w 0x19c06085d100ee 0x68c1b282810dbe 0x183432a80690d46 0x1b9404f879e80ef)) (q (w 0x1a8c0d186d700ee 0x254306865500d2 0x1de306865506ca 0xdd437282f70191) (w 0xa2416982d705de 0x195400c86c100d6 0x14dc06085d10346 0x2cc03b811b0dfe)))))) (q (q (q (q (q (w 0x1312044c60d019e 0xae404ac3230642 0x29e163837506e6 0x32e06682010c95) (w 0x142411588990612 0x129432a86830c6a 0xb6404a84f5096a 0x146c37f8537014e)) (q (w 0x1834059811b096e 0x22435180cf00ee 0x1b0406085d10732 0x38636686930032) (w 0x884115895f0dd5 0x3842858311019a 0xb64372809506e2 0x22435180a705b6))) (q (q (w 0x1b0434986cd0732 0x3042e886830032 0x12dc28d84b5094a 0x1dc08d86ff0a6e) (w 0x22630680cf0166 0x1a8c16787870dc9 0x33407d822113b2 0xd3c18886b30bda)) (q (w 0x17440d186550686 0x269c25a84a50182 0x1bfc29b83710112 0x183405980770236) (w 0x25606780190d82 0x58c3ac81a70649 0x29e11182270c96 0x29c18480cb04d9)))) (q (q (q (w 0x195434186350d9a 0x12d425280c10ba2 0x1dc08d86ff09ea 0x142c30680cf0166) (w 0xdd41b882bb012a 0x6436086930d9a 0x1dc08d86ff0a6e 0x25630680cf0166)) (q (w 0xbdc37282210f0d 0x3042e880950192 0x29e04489a70caa 0x1ac208829b0105) (w 0x1b0416b82d90d46 0x27c35140838032 0xd1415c86b3058e 0x64360808306e6))) (q (q (w 0x14dc25b851b0346 0x2cc03b811b0dfe 0xbdc37281cd019e 0x3042e880950192) (w 0x702041c6550c1a 0x1bb442a83f900ae 0x7c4246861d03e6 0x29c13682450106)) (q (w 0x7440e786e511ba 0x25406481cd05ee 0x1bfc27a8089134e 0x3042e880770236) (w 0x18d434986cd0346 0x195434180190d82 0x183400a80cf0166 0x26b41418794802b))))) (q (q (q (q (w 0x1744064837505ae 0x6436080c50182 0x1bfc29b868303a6 0x542d6805d0236) (w 0x183406780b30caa 0x740bf872e802b 0x7240e3808b007a 0x12ec3bd811b0232)) (q (w 0x1ecc4d2407783f6 0x11f427380b5045a 0x1a4c3668487097a 0x1a0a041c0150c6a) (w 0x25fc1c640898476 0x66437686df0f82 0x64c32a86831112 0x17440e286eb0cda))) (q (q (w 0x1954113817f0452 0x1a0c27f82710ef6 0x27e227866c812b 0x25404184871012) (w 0x1a403186a30112 0x9bc0fd807700ce 0x18d434986cd04e2 0x150c27f86550d06)) (q (w 0x29e00c86c106ea 0x74c2d682ef0f15 0x2002065c6830caa 0x1c9435940cf85fe) (w 0x1b403587410aba 0x1b0433680cb00b6 0x19540e985ad0032 0xac06840e18d06)))) (q (q (q (w 0x2e4111826d0402 0x1424b86470942 0x22c00f803f08fa 0x253c16482c70232) (w 0x74407086a300d2 0x129c28b80a703a6 0x150c29b84ff0976 0x18d434986cd06ea)) (q (w 0x195434180190d82 0xa601480a0803f 0x118c1e488c3063a 0xfe0e682a48057) (w 0x7c4d682d702aa 0x2860e680190d82 0x66426c881f0ea1 0x202c1a1825f0d66))) (q (q (w 0x64360848d0a1a 0x9bc0fd84650682 0x18d432a868304e2 0x1baa053c6cd0d26) (w 0x8a442a85d10472 0x2e6341817b044e 0xa7c151833d0d65 0x69c3a883d301be)) (q (w 0x1dc2ab80b9014e 0x1a4c366827104de 0x195403486830c6a 0xd0c07b40a78682) (w 0x122c255850d1016 0x22c00e803d000a 0x4640e481c70e86 0x13d437f8715129e))))))) (q (q (q (q (q (q (w 0xfcc1fc86df014e 0x1b0431a86930d9a 0xf8432a80690032 0x7401e848a800b) (w 0x4640e481c70116 0x1a437f8715129e 0x2e6444866c814f 0x1bb449380a709ea)) (q (w 0x18d434986cd000a 0x1a8c16c86550d06 0x28400c86c1003e 0x1bb405c8682800b) (w 0x1a0c137824508f6 0x21641c640b98682 0x1d0c36f820d0f82 0xf41a186ed090a))) (q (q (w 0x249c045801d0326 0x7240e3850d1016 0x1c54053894f0232 0x1405c84f50dfe) (w 0x18d434986cd0682 0xb6432a806905ae 0x64360801f0d46 0x1dc13840058142)) (q (w 0xdc4281854309fe 0x1a8c03480a1000a 0x1b0431a86930d9a 0x1632a86830032) (w 0x20c243809f022d 0x2240338063012a 0x140c13881fb00ee 0x150c27f84bb01c2)))) (q (q (q (w 0x18d434986cd06e2 0x195434180190d82 0x543d9403d800a 0x19e306800500c7) (w 0x19c041c787134d 0x19e34182710442 0x6641ea83a30389 0x19540fb83cf0dbe)) (q (w 0x19b436b838d0e2a 0xd1c359866d049a 0xd0434180190d82 0x8d41fc88548113) (w 0x269c041847b0462 0xf243e488548107 0x1172045c6530816 0x20c04583c708e6))) (q (q (w 0xd044d380890dda 0xb5c03384f500c6 0x183401e8005003e 0x1bb449682b480c7) (w 0x1b0406786b3068e 0x19e2ae80150032 0x19c041c2a5134d 0x32c2d6806b00da)) (q (w 0xf403181cd03a6 0x1a0c00f82d7000a 0x1f52002c60d0caa 0x734041401f802a) (w 0xc74014831a807b 0xf406485d1046e 0x1400a89a711ba 0x1400a88a8800b))))) (q (q (q (q (w 0xefc1198030800b 0x1dc28f402982ea 0x13d4164827104de 0x1b3418e825904fa) (w 0x5434186350d26 0xc6306865500d2 0xc40e982f50b59 0x7c351800505ae)) (q (w 0x1eb2002c6550d06 0x11444ed403d918a 0x19e0c3839280c7 0xc2036c7b30d45) (w 0x1b0416d865505ee 0x1b400286e50032 0x20442314031802a 0x9c403b826e80db))) (q (q (w 0x8dc036407789fe 0x1dc2a1837480db 0x1b3430680c900d2 0xbdc34186350d26) (w 0x7c35182db0caa 0x1b42e886e50d82 0x540028031134e 0x1b0434180510032)) (q (w 0x1ac4b740058032 0x6612e891c802b 0xcc200fc0f50cb5 0x79412140318a56) (w 0x6a412040518332 0x51c1be40838362 0x230c22e408986be 0xd641bb86fc8117)))) (q (q (q (w 0x27e1fc8894812b 0x28607a80310e7d 0x146c1bc82d7058d 0x46410884b70682) (w 0x1dbc12040b98546 0x32e1a083728193 0x1042068c34706e1 0x22e405240e1877e)) (q (w 0x1cd403484d6814b 0x5143b040f783aa 0x5b639d867682ab 0x5d619b88db0675) (w 0x15920bdc1250aed 0x19da0c3c0c3018a 0x19840b681939166 0x4b6096867882db))) (q (q (w 0x20aa0cac4450009 0xec13741a3891e 0x70615487be8077 0x23620d1c1a31239) (w 0x5141bf41c58286 0x734475414586be 0x80603482ca83ef 0x39a108c05d0f45)) (q (w 0x1c1c42d40e7825e 0x4ac096421f83ba 0x4b63ff85c70c06 0x8b613787650981) (w 0x802119c4e30c05 0x1afa11cc94f0f1e 0x20211dc88511de 0xa8c2c0405780ae)))))) (q (q (q (q (q (w 0x16c41b186108103 0x105c2604243935e 0x1e142c2823f0eae 0x1cfc07a84b30eda) (w 0x6ac3ef4259868e 0xa6e144825f85ce 0x4ea14ec1770f29 0x48c2ce42b589d6)) (q (w 0x1c603885dd0bf6 0xa2091c4330841 0x1e5c159402983c2 0x3ae1a580ea8567) (w 0x1020cdc1510335 0x1c14e4041824a 0x49616f89c4800f 0x492026c4490099))) (q (q (w 0x304036412580c2 0x607a800080db 0xee02e81d30075 0xc5a14ec1d306c5) (w 0x6241d642bb883a 0x106c47b4189877e 0x30c0b342cf8662 0x1c8409b4167818a)) (q (w 0x4de33b86790cea 0x64612681910e81 0x1b8c35b81530ce1 0x19ba17bc6a70c22) (w 0x17ea184c5bd0456 0x18042fc8611057e 0x1a5c07a865e867b 0x3d447a434b8bfe)))) (q (q (q (w 0x241c064890886c7 0x24244df811886cb 0x11e023810286d3 0x20aa081c1270d09) (w 0x1afa093c9470962 0xdd6301869901ee 0x6f623c81bd1071 0x2dc08c895500ed)) (q (w 0x95c25d89b700d2 0xd1c068842f0a86 0x197433285bd1326 0x1124330865f0c2e) (w 0x182c0ee859484af 0x180a19ec33d0bf6 0xd1c353437f8772 0x182c03486a08727))) (q (q (w 0x176c12e86708737 0x10dc47143af8f32 0xe4e1c98696876b 0xf721b7c24d06dd) (w 0x124379811b0c6e 0x186c2fd859d0262 0x1d1416b82e505d2 0x1a0416a82cd00b6)) (q (w 0xc7405983170602 0x6dc1ef43b78cea 0xb6c33a41b787b2 0xb6c33543b98d02) (w 0x25c0ae84268793 0xabc18d833b0132 0x9e39582fd004e 0x66a04bc92706e1))))) (q (q (q (q (w 0x183a001c4e10006 0x97a04cc5b50456 0x250c135419b8506 0x16342c484ff0f52) (w 0xb940d5877484d7 0xa0c00341ab8512 0x1004043853505ca 0x47c3a385fa800f)) (q (w 0x11741c082210852 0x14cc2eb897708c6 0xd6c30889191196 0xd04003805306b2) (w 0xf46220860e800f 0x35e06d820901ad 0xf2a104c907137d 0x92c33a43cb8866))) (q (q (w 0x9f416443d38bc2 0x4bc10f43ad875a 0xf560ea8406843f 0x1dd4169804b0049) (w 0x41c1b843d988fe 0x14dc137826d06e6 0x12cc37f84af09ea 0x1f5c02941078496)) (q (w 0xf9620a856287bf 0x180c33c80410cc5 0xe7c03340418bca 0xf2c103821887d3) (w 0x5ea103c479098e 0xea0bdc24b0ac2 0x1d1418343cb825e 0x1d1430d83010636)))) (q (q (q (w 0x1f7c14183b687eb 0x1d14037804b0586 0xedc03583f4876f 0x6f60de8206876f) (w 0x462103c0690c0d 0x6427a86ff0f4e 0xe0408f85e70db6 0xaa43ef40198c0e)) (q (w 0xb9400c86d5030a 0x20740c586d4830b 0x62e36d85f70da6 0x47c0c5805b0309) (w 0x9741a082e50702 0xd6c2f383590db6 0x661038018830b 0x6414b89190415))) (q (q (w 0x61434e835b06b2 0x11bc1f080e88033 0x10a413684f70b0a 0x47c231845d0442) (w 0x1b541788761078e 0x1b6c2f3825d0032 0x661a0835906b6 0x1da074c0f50661)) (q (w 0x1c2a0c2c1d300ba 0x3520c5c84f0e02 0x3143f140d5845e 0xa241688774840f) (w 0x47c2a4422f8552 0x4ec168c07104bb 0x182c20185fa8663 0xff63ad884e87eb)))))))) (q (q (q (q (q (q (q (w 0x8ee16b83790475 0xfec14882bb113d 0xeec41b878d111e 0xfee14483d88577) (w 0x102e02982e700a6 0x1522201c4030b21 0x7041e74411828e 0x8ac191803c8383)) (q (w 0xd04429403d827e 0x4fe19f833b053e 0xa7c29b80cb066d 0x37c08c85810dfe) (w 0xaf439940cb827e 0xade15b81f0827f 0x174a15ec0c5060d 0xcde2e583078886))) (q (q (w 0x16421e7c4410009 0x66c2dc44178822 0x1fcc4a743298652 0x47c2e185bb0b7e) (w 0xd6c2d987e90166 0x118c11085b500a6 0x15e41e385630ec2 0x158a20dc3370baa)) (q (w 0x106c175847f0652 0x102a20dc30d066e 0xca2205c57906b2 0xd641bb805308fe) (w 0xca620d87610af2 0x65619481950b95 0xdde20d83590af1 0xca41bb889d0329)))) (q (q (q (w 0xca61e0878c832b 0x6ae0d5853300a5 0x16cc204835f1029 0x6542e7824b04d2) (w 0x61400d43778b7e 0x1fc0bc837c8837 0x7a44a84421823e 0x5e12080170072)) (q (w 0x3943fe827b13a2 0xb5c436862e8073 0x5e42c8837903ba 0x13a401c85b30822) (w 0x9341b084f50dfe 0x173c2e085b70baa 0x174c2da85bf032a 0x11142e584210882))) (q (q (w 0x7743e74039800a 0x7a62df81950b9e 0xb5c0f4841b0ad1 0xd7c131859106f2) (w 0x17242e085b70822 0x240c21085b50b7e 0x8fa0f4c3c31126 0x13a43fe827b002e)) (q (w 0x3941b084f50dfe 0xe40f485b30496 0x11042e585d30842 0x173c2e085b7088a) (w 0x142da85bf032a 0x4bc20b40178b7a 0xe62da85bf00fe 0xd640d5802500a5))))) (q (q (q (q (w 0x24c38a82e28357 0xf5414f84f507c2 0x147c2b482c70e2e 0x170c2c88825030a) (w 0xde41c182d705e6 0x16dc19485d30356 0xe426a85c90b82 0x7542da85bd002e)) (q (w 0x6542e785bf0b76 0x171405987e88127 0x17120d5c947129e 0x215c05982fd0e16) (w 0x1bfc0d585c30f66 0x24c2ea888909ea 0x16d42df85bb03aa 0x173c00b80390b7a))) (q (q (w 0xd043ab4093832a 0xbb418d82f906f2 0x248c38585910166 0xe42de85b50b8a) (w 0x5c2ad87670dfe 0xddc1d985d283d3 0x9c42ea8221098e 0x13d42af8889123a)) (q (w 0x16f42df81d503d2 0x6542e780170072 0xcda0f4c0930b96 0x7a400d42e38126) (w 0xca6109846283d3 0x175416b82f30805 0x6a19bc1bd06f2 0x1bfc0f485c30356)))) (q (q (q (w 0x5c01c85bd0b6a 0x65419b85ce8357 0xe400b85bd0b7e 0x24e04985cb060e) (w 0xbcc126821f0b21 0xb8c0de83790baa 0x173401385c501ea 0x16fc0ca85cf0126)) (q (w 0x170c00b85bd0b6a 0xc4c0ff409383d2 0x11ac072810507ce 0x16cc1d78889109e) (w 0x14c1ac835b0baa 0x160c0f480930682 0xe40d584f5095a 0x16dc2de8017082a))) (q (q (w 0x6542e785c90b82 0x101200bc5b50b7e 0x13ec23487a90896 0x37201cc26f04d6) (w 0x12049c05f021a 0xd143be40dd90f2 0x1cb400241058686 0x47608e8004821b)) (q (w 0x1a920cac0170b8d 0xcea02fc5af00be 0x79c11f41ab86b2 0x232c02941e9849e) (w 0x93e45e800483ff 0x16542fc813d07e9 0x9ae2da85fb0c22 0xb8e2ca812b0b21)))))) (q (q (q (q (q (w 0xb8c09e812f0b69 0x3d4126823e85c7 0xc4e1268258860f 0x1219bc7af0c1d) (w 0x7b400242fd85fa 0xd1621b800483db 0x121bbc4250009 0x10541c743898712)) (q (w 0xf5620e8004871f 0x12182c4150609 0xc0400243e78866 0x7be0f780048603) (w 0x121fac4150efd 0x10541c644038fae 0x82e20a820a871b 0x1220bc84d0009))) (q (q (w 0x211c002441b9072 0x10863fa8004883b 0x226a106c4150419 0x10542a64423882a) (w 0x109e4478004884b 0x12215c4151139 0x105431644338de2 0x10062008004886f)) (q (w 0x1221cc8c70009 0x105421d43038606 0x10f63c080048877 0x12fa225c4f10009) (w 0x2324002444f882a 0x1166465800488a3 0x1222dc7e90009 0x131c002446188f2)))) (q (q (q (w 0x11a63f5800488cf 0x269a187c30f0009 0x10544da446f882a 0x11ce20a896a88e3) (w 0xe1a23cc7f10009 0x23340024387882a 0x5660ac800488ff 0x120d6c4150359)) (q (w 0x14c0024115822a 0x1216395800480a7 0x12245c5330009 0x1e3400241238246) (w 0x25620a8094891f 0x12003c0070009 0x9c00242198432 0xf7e1ef8004804f))) (q (q (w 0x121dac3b50009 0x64400244918a76 0x6f60de80048323 0x1215dc2bb0009) (w 0x10540bc43b7876e 0xf3e20a83ce82f3 0x12205c40b0009 0x4d4335400583fe)) (q (w 0x7fe15182ce826b 0x19fc33a80eb0bb9 0xb3e033840481d7 0xf620dcc1b904cd) (w 0x145c049426785ca 0x1c9c27b40938dfe 0x10561ad805287b3 0xbd420944978af2))))) (q (q (q (q (w 0xad224cc3c70827 0x1f7434342b58356 0x160c38f449d875e 0x12961a088d08943) (w 0xbf2253c9790c51 0xec446944a9888a 0x1c8c19e848f037a 0x12a422287df0c16)) (q (w 0x6c0e985350096 0x181c2fd85950282 0x8404d804d0c1e 0x12ac11783868957) (w 0x182c1d884de845f 0x1dac407825502e2 0x954117838e84ab 0xb5c478803d0c1e))) (q (q (w 0x8429a804b0eea 0x16542fd81d30956 0x8be02d809b0036 0xa6c19e821708cd) (w 0xf4307822f05fa 0x12ac3ba88f105ae 0x12c2ca85fb0282 0x26c010801b0a6a)) (q (w 0xf614482668043 0xde20a0c3e10809 0xb32117c2e5000e 0xb9411784230556) (w 0x26c0438535062a 0x5de1748176845f 0xe2c23382130879 0x18c3074213815a)))) (q (q (q (w 0xfec14b801b091e 0x5dc391826b0426 0xaac15683050c12 0x8bc09686030bf6) (w 0x14d412f860b0182 0x95618a809b010e 0x8bc301802105a9 0x1132010c31504aa)) (q (w 0x14d412a802100d6 0x8604d8087062a 0x61c3b981d51111 0x15bc30c87df0432) (w 0x1bfc222844309ea 0x16e42a2812b0236 0x186c0b3802502d2 0x16c035859702ca))) (q (q (w 0x21c04d80b305aa 0xf8c0ce406b8182 0x121c1cf84d1080a 0x53c44486650cce) (w 0xf741cf814082cf 0x101a0a0c2430db6 0xf7416683e105ae 0x119c4cf8743087e)) (q (w 0x5fc0d381670282 0xc9411081fb006a 0x2474386806f0f46 0x136c3d485510e6a) (w 0x46c37f84f5096e 0x84c4d7403580b6 0x19dc32d83b710ba 0x4b401a83250cf2))))))) (q (q (q (q (q (q (w 0x21c05982d705ca 0xb343ef805b0182 0x1ba201ac01b0dea 0x42c126822108ce) (w 0x115c33587590f42 0x30405980350d02 0x1f7c00d84e500b6 0x1ee41d88408806b)) (q (w 0x12dc0b8898b0f52 0xb5c08d87a3064a 0xf41fd830f025a 0x30405982fd006a) (w 0x1394043870d00b6 0x1f7c010806b0036 0xf63f783fa806b 0x199c0e081991319))) (q (q (w 0x5c401e838d088a 0x4c201ec7a3064a 0x108c01e811f011e 0x1f7c00d84e5006a) (w 0x16c010806b0166 0x3d4018403585aa 0x168c2cd89a10063 0x4e14f80130556)) (q (w 0x262c204871707d1 0xf60a882d705ce 0xaa430c80a10c49 0xa74108803d055a) (w 0x23040fd829f05f2 0x6bc37f84f50f52 0x39c25b849b00f2 0x1cdc0e982d700ba)))) (q (q (q (w 0x196a009c2f90026 0xaac02e86770142 0xbe4009861b0b3a 0x27400b4013853e) (w 0xb4c009813105c6 0x8404380c1006a 0x1c2a009c0b30136 0x4c00d40318062)) (q (w 0x4e01a80870f26 0x4a01ec4450ccd 0x12a4312401382ee 0x151409586190062) (w 0x4c30d80250b72 0x21c0608035053e 0x8404d82f90166 0x11402781108027))) (q (q (w 0x960a181388043 0x196a009c3150025 0xcb2018c49d075e 0x4ea01ac7ab0412) (w 0x1502010c11f0042 0xc1402940458026 0x215c00987b2809f 0x9dc13a80e880bb)) (q (w 0x167c2a4868c80d7 0x19cc2fe812f0266 0x174344406f823e 0xc6c10b88e480f3) (w 0x110c34a409b85fa 0x26e245868f0136 0x10ba04ec40109e5 0x154c03540e7868e))))) (q (q (q (q (w 0x282074c5fd0332 0x1a22037c5fd00de 0x16c03740a18df6 0x26c345827704ea) (w 0xab404e406f8cba 0x1a24043806f0142 0x1bc074869080df 0x1a2c32e827904ea)) (q (w 0x1912037c6450136 0x1ac296851b0402 0x1bc32e809b0d16 0x1ae2fe827504e6) (w 0x1a3a037c24b139d 0x17404dc06b088a 0x1a244dc8238813b 0x4cc13a8273013a))) (q (q (w 0x26c34686730bfa 0xd6c3f2409d8c8a 0x251c13d868b0bbe 0x27411c80b30cba) (w 0x9cc165851f0976 0x17f2050c5fd04ea 0x1e603c80a100d2 0x1ac1be81790661)) (q (w 0x191403c809d023e 0x87406e406b8136 0x3cc08c4079850a 0x2d447d406580ca) (w 0xe8447b409b80d6 0x14b428d87c70402 0x125c33c409d8546 0x17ec07a80eb1006)))) (q (q (q (w 0x1a1c09184308143 0xbe41c581990142 0x3d419383cd12ea 0x111433e40a18bf6) (w 0x3761798378816b 0x200c19986790b3a 0x1a0421881230d0e 0x25d402980a105f2)) (q (w 0xb0c2fd80f5013a 0xf341c5867d064e 0x2761518199016a 0x103a050c0530379) (w 0xf0c43940b585ea 0x82a074c3f71126 0x109c07480eb8782 0x3ce43b811681d3))) (q (q (w 0xa2a088c70f0231 0x32408b412385de 0x167409485fa8193 0x322094c2e30b7e) (w 0x30c067413981ea 0x4f609e87ac819f 0x11e20a0c27d0acd 0xc6a0b3c421068a)) (q (w 0x5a600682ff030e 0x5de1a3875d109d 0x6a0bfc0bb049d 0xfc447b41878076) (w 0x1ac24441a78546 0x70603582c4835f 0x142a108c06b0a0d 0x1ac261421380d6)))))) (q (q (q (q (q (w 0x866035847c842f 0x80a10ec06b0901 0x1ac2b5420380d6 0x3be03580ee845f) (w 0xfb20afc06b02bd 0x1ac01b424380d6 0x95603583ee806f 0x1da12fc06b1015)) (q (w 0x1ac0f8407780d6 0x29e03580a683e3 0x25a133c06b0905 0x1ac083409780d6) (w 0x6160358184820f 0xada082c06b0209 0x1bfc08c406b80d6 0x9ba135c4f501be))) (q (q (w 0x74c0be427392ba 0x5f600d85fb0b2a 0x19e42d2803b0c05 0xa0c3a782cc84eb) (w 0x4e15585410026 0x1a1a13bc2fd0675 0x9e630886c50266 0x48409984110d89)) (q (w 0x1a1a090c6110d0e 0x184409085b1025e 0x4be14783568243 0xe7c1ce80e30391) (w 0x21fa071c9c30812 0x11b2099c183034a 0x121a0c1c2510106 0xb6c06541a58432)))) (q (q (q (w 0xd1c3b1873e8433 0x9c40fd806684a3 0x45a0fdc4f504de 0x88439a42838dfe) (w 0xa3e0f080e08513 0x4214bc64b0035 0x19da118c231046a 0x87424f401f803e)) (q (w 0x2fc01680d6846b 0xa6e21b841481af 0x86a017c0bf005d 0xe2c20b421b85be) (w 0x2c143818e853b 0x47c080400b80b2 0x1641c0813080b3 0xe040964059823e))) (q (q (w 0x16608f80590203 0xba080c11f0201 0x36a017c37b021e 0x4c401680d70016) (w 0x16408080bf005e 0xe0409d400b823e 0x1aea005c11f0016 0x1044094402f900a)) (q (w 0x1fe096805980fe 0xc6206bc2990015 0xb941be835b009e 0x16405f800b0012) (w 0x16405f80af023e 0x2606b8009023e 0x4b422182370205 0x2fc06d857b005e))))) (q (q (q (q (w 0x2408f812d01ae 0xbfc07c83388013 0x2c45384a68017 0xba005c13b0012) (w 0x11042228103128a 0x129c00980fb07be 0x2c09d812d0012 0x2ec05481c48017)) (q (w 0x4c409d812d0016 0x3e415a81208017 0x36a027c13b05fe 0xcc03d818d0182) (w 0x12c0558963001e 0xd7402a802101f6 0x47c0278279094e 0x4c409d812d0012))) (q (q (w 0x2ac0dc400f8016 0x8602a80250226 0x1f403d829108ea 0x47c02a804b0066) (w 0x1194098813b025a 0x129c01981fc804b 0x4b4004811f004a 0x129a012c1310276)) (q (w 0x3c01280fb01f2 0x2e004813b0016 0x2c1ad811f06f9 0xdf2005c00b05a2) (w 0x2c08f808f0536 0x4b2007c25d00e2 0x1f52007c00f092a 0x3c1b54025808a)))) (q (q (q (w 0xcc00a40458722 0x4c409d812d023e 0x540bf84a6802b 0xe04096800900a6) (w 0x3040d64015823e 0x4ec00a803303fa 0x47c1c0812d0262 0xe04222802e802b)) (q (w 0x82017c00f023e 0xa54042807d008e 0x129c02a80c1063a 0x5401781bd02fe) (w 0x4c409d800b0012 0x47c0078381025a 0x2603f88a5008a 0x9ba005c0ef0c95))) (q (q (w 0xc44109400f8492 0x3341b88181052e 0x128c29b864904e2 0xff4068401589ea) (w 0xbe1ae85e48043 0x1aa2022c3890bb1 0x5a42b240478e22 0x5440a781ca8097)) (q (w 0x13d40598282809f 0xdcc019896480ab 0x19d2019c1430682 0x11a202cc677128e) (w 0x41c1eb40718682 0x1b0c33785ef0692 0xfd436786390d6a 0x1ee104813b0882))))))))) (q (q (q (q (q (q (q (q (w 0x17a435e8349020d 0x29409b80010d92 0x12cc3e6876d0412 0xda425b84db009e) (w 0x59c0db40018276 0xcbc17c880d053e 0xe2402287ab006a 0x6c10483990002)) (q (w 0x4ec1b484b30f0a 0x84c14b826e8003 0x92c03781f506a6 0x178c0b68107069e) (w 0x1aac35486610cee 0x136c27a804f0002 0x12cc25b86ff0eda 0xb0c00d806906d2))) (q (q (w 0x603d82090276 0x1bba01ac27d0b0d 0x5ac0f1407b8626 0x10d423b87d10876) (w 0x23ca03ec3f3089e 0x984131826f03ee 0x20fa03ec07d048a 0x3d4370896903fe)) (q (w 0x1ea03fc01b0cde 0x1f3427a807f00fa 0x12cc37f876d0f0a 0x19bc00d8069128e) (w 0xfd435a86c30206 0x23e203dc0010882 0xf12042c09f0f92 0x147c28c80770f9a)))) (q (q (q (w 0xe141d3827d0402 0x27c430880d077e 0x19a402982a3076a 0x7c07a86650c2e) (w 0x11400d80690002 0x622047c07b0586 0x161c16b886104fa 0xa8c45d83b5013e)) (q (w 0xb0c022866900a6 0x29608c84b70a36 0xb7407081e10b51 0xe9c13e82c905ae) (w 0xed404f8573077e 0x2940a986bd00a6 0x23c08c84b70a36 0x41618399008a))) (q (q (w 0x23e00d806900f6 0x19bc052c8a504ad 0x11c00f80f5133a 0x29433840a98586) (w 0x296331865b0cde 0x2ae34281910ddd 0x26542ea822b0029 0x34200ac1910da2)) (q (w 0x542df86870646 0x2ac45480b30182 0x8ac0ca40158a6e 0x1b14454832b0182) (w 0x29400a86790d86 0x136c02780690586 0x2a408c84b70dfe 0x1ec00d8069011e))))) (q (q (q (q (w 0xdb400840158012 0xb0c02983b5013e 0x1bfc27a88988023 0x2cc06089b70b8a) (w 0x1adc126801b1152 0x1ad433082c30022 0x54354884b0cee 0x19ba000c00100f6)) (q (w 0x25410640118882 0x1e143e6807f07e6 0x6c4a384b30eda 0x416184410ec2) (w 0x34c2f740158022 0x1db43c285850822 0x251c1e584b31352 0xfd4377824d0036))) (q (q (w 0x4400a80f50882 0x1da200ac0090002 0x13d405b8201014e 0x4f40e988c10a3e) (w 0x16f4184859b030a 0x18cc2ed81550822 0x102c338801b00d2 0x185c32d86690546)) (q (w 0x5403c83990cca 0x229400b407b8002 0x102c17b832b0456 0x1a40a9867f0dc2) (w 0xb0c1cc807b0036 0x24000801500f2 0x4ac0aa85c4802b 0x168a03dc6770326)))) (q (q (q (w 0x6641b289570822 0x1adc126801b00d2 0x1ec33b86610816 0x1ad422080790d5e) (w 0x11cc000c0150002 0x1f0c09c401580ba 0xc7418b80b307aa 0x664029889f050a)) (q (w 0x11434f865f0036 0xe9a022c001002a 0x174022407b877e 0x1a9c1c9842e808b) (w 0x664115817a80ff 0x229434f85e1002e 0x1fc34c80790822 0x1a9400d803b0b42))) (q (q (w 0xd2c33a86a7049a 0x11400a80010cbe 0x110435a401580ba 0x5402e8696802f) (w 0x6a000c0090002 0x11616d801580c6 0x197c33786630cd6 0x71c0d481fa80ff)) (q (w 0x49c3d484db0812 0x1bfc31c82db03aa 0x251c22089b1096e 0x11cc1cc801b00d2) (w 0x25622086c2811f 0x114354408f811e 0x23c34b86b50d62 0x15b203fc00100fe)))))) (q (q (q (q (q (w 0x92412387a900ce 0x77410f84b70222 0x3d402f85af0e7e 0x24a41b040678c72) (w 0x10442f7824b011f 0x11041cc86e700ce 0x1fc000801108e6 0x24fa00bc05d002e)) (q (w 0x2400b40678166 0xe64266401787ea 0x19ac35880790dba 0x1fe00b80010d42) (w 0x197c33780450cc5 0xb6c0fd8408814b 0x2a441885708153 0x13d41b08249048e))) (q (q (w 0x1c2c25b86ff0f52 0x1a9436189b90732 0x652057c6cf0c72 0x1cd411588a90182) (w 0x1bfc27a80450036 0x26e405280af0e16 0x58c1a18212808b 0xb8422a822906e2)) (q (w 0x91c00d80630e6a 0x13d429b83610492 0x1c2a05dc61f0d36 0x1a6405d86ff1372) (w 0x11605280af008a 0x1ad435482530029 0x1fc00b8001008a 0x5620882088003)))) (q (q (q (w 0x1e8413e88a30611 0x6c4ad81d50472 0x1e433482a300fe 0x5445f4045802e) (w 0xb7c13e859b063e 0x147c29882c70402 0x6c4ad81d500ee 0x19a415180450166)) (q (w 0x1e403f86650c2e 0x17a200ac0170002 0x26bc16b85cd028a 0x244438b822b0496) (w 0x1cd448e86e11112 0x6c0a981d500d2 0x12dc37f87a909ea 0x403c807f0732))) (q (q (w 0x541eb8015002e 0x16844b3801a802b 0x9341e986a70112 0x13a448b8240808b) (w 0x1a7c022836109ea 0x1fc00a865f0696 0x5600b800100f2 0x1adc41680890b45)) (q (w 0x15a4126820908a6 0x1dc3de875101ee 0x6c0ea80690332 0x1a5c33086b50d5e) (w 0x1fc00a86230d56 0x17400b800100f2 0x13d4274897c8003 0x1e433f401586c2))))) (q (q (q (q (w 0x19dc1cc864302a6 0x400b86750cb6 0x61a000c00900ba 0x6a00bc0e50496) (w 0xd041b98543030a 0x11446789ba808b 0x32c17f80170bde 0x19bc361805f05ba)) (q (w 0x11cc4d486cf0c72 0xf7200bc0010882 0x233c157834109de 0xdca022c0750092) (w 0x25a024c2d906a2 0x124111848d03e2 0x50c17a893c80bf 0xa40f988f300f3))) (q (q (w 0x11402f85d30972 0x73c377824d109e 0x14dc139807d03a2 0x1bfc2c284db09ea) (w 0x18e436784b3096e 0xfcc106407f8036 0x192c3bc408986ba 0x296113822302e6)) (q (w 0x1494024806b012d 0x132c052884f09fa 0x2dc04d821d035e 0x1494019406b849a) (w 0x10c02288cf0b16 0x364479403380ea 0x1de40e6803300f2 0x8d40148143003a)))) (q (q (q (w 0x1bbc126806b0ba6 0x1fc08d80b30112 0x3c407685ef09aa 0x1b3c239839901ca) (w 0x76220801b0c72 0x192c1a783530425 0x92c0f4810704de 0x1bfc27a84b30eda)) (q (w 0x17c25c40338232 0x8fc0e881cf03ce 0x1bbc1268889109e 0x14dc01985ef00fa) (w 0x12cc37f876d09ea 0x1b3c239801d0232 0x1a4220801b0c72 0x11cc33786c30036))) (q (q (w 0x5e00b80010882 0x15ba00ec55f0151 0x233c19d84d505fe 0x37c0cb81188067) (w 0xd7400e86ff0066 0xe64124824b0bde 0x20a019c6e70c72 0xb0412a81c101ca)) (q (w 0x149446888e70616 0x15f427a84fd09d2 0xf34193803306c2 0x1b9c16d86cf08ca) (w 0x422086e70376 0xce2398011002e 0xec428f81710759 0x93431780770ef2))))))) (q (q (q (q (q (q (w 0x1b9c37782db03aa 0x110403486cf0c72 0xcc00880170036 0x2008c09508e6) (w 0x4600880178916 0x3e27a800f0039 0xaa41f982e70341 0x174008401d8026)) (q (w 0xd82008c01707ea 0xc418e80e500aa 0xd6c1ac82850bde 0x9ea019c66f0002) (w 0xd8403484f50dfe 0x233c2f7824b0036 0x1c9426a856f0066 0x1b9c00080110cde))) (q (q (w 0x4622086a5061a 0x1a9c019c24d0075 0x4400b40438b42 0x2400b83f500ba) (w 0x1b8403487ba8023 0xe3c44f40178d4a 0x5202ac011008b 0x5633780e50496)) (q (w 0x7540078715038d 0x1b0c373896900d2 0x6c31c86a50cde 0x15400883990882) (w 0x15ba02ac3f50012 0x4c1c7828d019e 0x55a02ec0110002 0xa34009876b019e)))) (q (q (q (w 0x1761e7805c80d7 0x268c400405580aa 0x1ae00982fd00d6 0x105a03ac0b308b5) (w 0x1e618182b302ba 0x5d413d8341020d 0x1b2c0b485eb1076 0x1a406582db0c62)) (q (w 0x56c0ae810c80fb 0xbf41ae83030566 0x402a848a80ff 0x1bbc1f0820c80ab) (w 0x9241268247059e 0x5e403b87bd0ad2 0x17bc03481d501ee 0x1b9c00a801b12d2))) (q (q (w 0x1b3c31c866f008a 0x1541cc844108e6 0x424583f50022 0x5600b866e8023) (w 0x174008c0090021 0x6000801100d6 0x4fa008c0870099 0x9a446a84090362)) (q (w 0x172c1d982250452 0x8ac2e785c90b6e 0xf841ec826c802f 0x156000846e808b) (w 0x272202ec001133d 0x402e806b81ea 0x17bc1ae82768107 0x22607280df0dde))))) (q (q (q (q (w 0xbf436d84eb0f4d 0x179204ac0df0886 0xba04bc1ab09d6 0x254044402f86b2) (w 0x154000808300ba 0x116c062804c8107 0x11ec1ea81b4809b 0x22641a83f30f8a)) (q (w 0x25a400a83a311ed 0x1f3426d8089087e 0x14c4a384b3096e 0x6c35a86d90d4a) (w 0x1a40714015804a 0x1a94373809583aa 0x1b9c36c82db0036 0xef448e409b8d4a))) (q (q (w 0x1bfc2d784f50822 0x1b640ea89470f22 0x1b0c00d86a50dce 0x21c05640a58136) (w 0xef41af83828153 0x2c2056c01b0796 0x30c0518377068a 0x3fc2b781ef0602)) (q (w 0xbb4208828b0502 0x1b0c05685af0926 0x5435a80a50152 0x92c0a385ee8147) (w 0x259c39483810b5e 0x28c370896905ca 0x2a4361801b03aa 0x5437386b5014a)))) (q (q (q (w 0x20c02a80010dde 0x14c044401580ba 0x10fc0a986ac8113 0x224051c4430eee) (w 0x66c0ac40898036 0x21e3c18401010e 0x1aec2e584930b4d 0x40438088814b)) (q (w 0x51435d408780aa 0xef400b82d705b6 0x75448e87350e2e 0x1ddc00d810b0886) (w 0x12dc37f87a909ea 0x65c3bb4017879a 0x6a00bc0170232 0x21c00080170146))) (q (q (w 0x154041805d002a 0x22605987d4810f 0x8ac20883bd01e6 0x1aec05680a50b4e) (w 0x5400080110886 0x275c043808300ba 0x432008c001002a 0x20d41c5843f00a2)) (q (w 0x1a408c84b30eda 0x5600d877705fa 0xbf4103815b0219 0xe2c028c47f0026) (w 0x9a00ac015003a 0x26c361401d86b2 0x1d4200bc01d002e 0x6c4b481d500d2)))))) (q (q (q (q (q (w 0xa7c01a831e803b 0xd7403f8485018a 0x12cc3b6806f0bce 0x4340f282fd0232) (w 0x7422181970716 0x540858777002e 0x5744d1824e802b 0x54009820700a2)) (q (w 0x402e81f905fa 0x46008808300aa 0x4e4688341004d 0x15e436181970155) (w 0xb0c02986b508ca 0x7640ed8002802b 0xc1c444891d03ea 0x12cc37f876d09ea))) (q (q (w 0x9340c5870b0192 0x23c373400381ea 0x1ad4008824d002a 0x144a00ac0550cde) (w 0xc1c36181e500e2 0x1c2c259876d023a 0x4ca00bc0f5049a 0x9044278889011a)) (q (w 0x1bfc3b684f5060e 0x7607a824d0966 0x19bc35a8089002d 0xd60448002802f) (w 0x5435280170dce 0x1ad43678055079a 0x193a00ac0110cde 0x6fa00bc99f01ea)))) (q (q (q (w 0x193c028c24d01ce 0x267c16180530af2 0x464380891c80df 0x1bc00d80690216) (w 0x5400b899f049a 0x1be00080550022 0x48c039840102b1 0xec22187770b4e)) (q (w 0x267c12680170036 0x1ddc3638034802f 0x193c1e6810b0886 0x4037899f002e) (w 0x5602a80150022 0x744a388170d49 0x1d4c00d80c90166 0x10fc12686cf0d6a))) (q (q (w 0x110c26686ac802f 0xee17585f4806b 0x42c1f181bb0071 0x14401a87770076) (w 0x10fc00b84430d5a 0x402e806b049a 0x5602a80150022 0x5e2b782af0539)) (q (w 0x1e9c35d80250829 0x31400b804d0886 0x45422d840304ee 0x119400080df05fa) (w 0x5e008801500aa 0x10a4013834108d5 0x79408683770716 0xbf43b68585047e))))) (q (q (q (q (w 0x12cc03a8116804f 0x17400b824d004e 0x5400880550002 0x5608381188023) (w 0x5d200bc11d09ed 0xbf4006849106ce 0xcec1ad85dc801b 0x10c201ac0df01ca)) (q (w 0x600480010022 0xeec10584370ea9 0xbd43aa40118002 0xee1c782148073) (w 0x415d80010022 0x1dec02780768023 0x1afc126808e809b 0x198c34c86a90d8a))) (q (q (w 0x1561e4865e80a3 0x1ba400d839b0321 0x93400b836080bb 0x15402e82db0d4e) (w 0x42400d405d84a6 0x194158825b033a 0x1dec25d854f06c2 0x150c29b816f09fe)) (q (w 0x14141b9850109a6 0x19c432f866b068e 0x1961cc80010892 0x217443586d10209) (w 0x111c45480f50166 0x422480650732 0xd3410b850480cb 0x13f429283730092)))) (q (q (q (w 0x1adc358824d06c2 0x19433086ab0d2e 0xe64224805100ba 0x4008842b0142) (w 0xd8c20c81a68023 0xf5a024c7850f9a 0x8442ac80490966 0x263436387a50686)) (q (w 0x12616c83ff088a 0x263415181970b01 0xf4238804901ea 0x1261c684650bb2) (w 0x11c2028c4450db5 0x1441268259032e 0x2182024c049007a 0x166c1cb88dd0872))) (q (q (w 0x2a028c65f05ba 0xb2403b811904fe 0x197c30b866512b6 0x161430a801b0976) (w 0x14dc29c84ff0a2e 0x199c02883730a86 0x2e0508671068e 0xe5c46e84390c7d)) (q (w 0x1924325405191da 0xe9413382130392 0xdcc16487fb0686 0x13d429b818100a2) (w 0x12dc37f84db0a36 0x112400d8069128e 0x1b4436d86a701ea 0x1d5a02ec0a10c7a)))))))) (q (q (q (q (q (q (w 0x1c2c29780b3110e 0x47400d84b30386 0xd1c12680f50322 0x44024800b00ba) (w 0x1114356400b8002 0x17600580110093 0x1d643bc81ed00cd 0x8c415281cd1266)) (q (w 0xb5c16e85a3072e 0x2702032c01b00d2 0x1a402687790a3e 0xa9417a85a280cf) (w 0x19403381cd03a6 0x93434b86ab0d5a 0x6c33080a10d6e 0x1ae060802a80cb))) (q (q (w 0x4008805d00c9 0x754007400b8016 0x1bfc22289b30c56 0xf4224801b128e) (w 0x2c000801108e2 0x38a024c0110092 0x19ac32f895b03aa 0x199c02a801b00bb)) (q (w 0x1960de86e880ab 0xb6c0ea80e3001d 0x64426d804f00ca 0x251c03484b70dfe) (w 0x5c444404f8892 0x7540de86a7049a 0x14c00d804f0d42 0x2c008800100aa)))) (q (q (q (w 0x25400d40178092 0x1ab412986970d62 0x2e008800b002e 0x24da00bc4450d75) (w 0x9344448275039a 0x1bfc27a80a10d8a 0x400b801b0752 0x11c34c80110cc6)) (q (w 0xea400d40478016 0x6f43628003003a 0x11c35f844500a6 0x1aec3318001079a) (w 0x1aa434c86b90022 0x7409c40038016 0x93400d83a90332 0x1ae433180a10d8a))) (q (q (w 0x435e86a90d32 0x440058003002e 0x2e4dc894e8007 0x41e088130001) (w 0xf6c0d984348023 0x1e9c00a401d8f82 0x1114363862b0bce 0x169a00ac34106ba)) (q (w 0x27c209879b12ae 0x2374449891307f2 0x11144c68199078e 0x541c6801d0036) (w 0x400d8069007a 0x541f28000802b 0xa9a00ac0030022 0x145446880f10572))))) (q (q (q (q (w 0x150c08c87431092 0x1bfc38a8517014e 0x1a40ea800f009a 0x26cc363862b0036) (w 0xc9c0008449088a 0xc008801500aa 0xca200ac01108e2 0xa9201ec45b08b2)) (q (w 0xb5c16e859b03be 0x107410c80cb0cd6 0x22a023c06905fa 0x10ca024c2fd07ce) (w 0xa7c059823904fa 0x13e17e833f08b6 0xb5c152870300a1 0xa8402540518092))) (q (q (w 0x13d4028807d01f6 0x13c06f81190dfe 0x1a417e82190196 0x54000801b008e) (w 0x341c540478006 0xf4062810d0c42 0x4024840108b6 0xc0088015008e)) (q (w 0x1c9446781648023 0x1694020835d010a 0xe41f9812f039a 0xec1dd801d081a) (w 0x1094000801b06fe 0x5600880010006 0xbc17f88cf0c51 0x37c07280970bca)))) (q (q (q (w 0x4441108462803b 0x6c0ea812f003a 0x2dc0d2401d8782 0x89c12480f101da) (w 0x1ef43a883250446 0x7435e819906ea 0x1b41bf81d50b8e 0x1afc35c86270036)) (q (w 0x1bfc005801a803b 0x1b14126836109ea 0x400a86bf003a 0x4434c86630006) (w 0x2222005c011002e 0x1bfc17a84f5007e 0x13c06f811904ea 0x1b14126837f0d32))) (q (q (w 0xc005801b0092 0x5600886630002 0xdfc027826b1239 0x124362824d0036) (w 0x5435f86990cc6 0xc00080110016 0x8bc0b082428007 0x4629280128017)) (q (w 0x4940eb80611291 0x6f402480528027 0x13a427a84a0802b 0x761218202802f) (w 0xcd432d80030bf1 0x1494252841a805f 0x24740d184fd07c2 0xd041f089588073)))))) (q (q (q (q (w 0xe4122846108a2 0x17ec301860b0bfe 0xee00089768073 0x241201fc4450c0d) (w 0xabc1ee819f0786 0xf04097845f0c36 0x111433e80e905fe 0x401286750196)) (q (w 0x1114215867c8083 0x19f2020c6790082 0x4020844501d6 0x17ec33c83b910a2) (w 0x14d2020c0250036 0xd743928047919e 0x1f8402b82648097 0xf84392847b0a6a))) (q (q (w 0x92c3af81a30682 0x209c02585d7029a 0x4bc22f82fb00b6 0xb6c22286070782) (w 0xbc0ea86030bfe 0x145c21580250006 0x181c007806d0e2a 0x183c0ea85f3088a)) (q (w 0x180c2ff82db00c6 0x104001802f0c16 0x175a007c0250036 0xd041aa8725008e) (w 0xec4292812f11a2 0x18bc30384fd0c02 0x18442228889057e 0x180c16d81d5001e)))) (w 0x10400185ff0c16 0x3e012801b005e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031647),(1,1008919570590990367),(2,128107937382514),(3,123709890117662),(4,33),(5,297140974715077105773691174988),(6,9298217482222046371954),(7,1080993118218510368),(8,1062223586178946012098683592736),(9,11142342383908612857873),(10,139104932708466),(11,95212095336201290183565344),(12,616563661100777467167625453615),(13,46),(14,4237311748845011274922681567000504553160933420),(15,119851062648859),(16,309514329630174497402702463008),(18,207),(19,1032511514078871907357809926170),(20,1085494515131949201),(21,1121528813802946710),(24,16912711741),(25,309504657042841293923350167569),(26,68010157973018285940400155),(27,2535581007247792759326507889188896),(28,5132066196407250982662525256204318),(29,2031846),(30,136903895965810),(31,15435980830),(33,41874860400153510006591727773377880090),(34,71633467020638500919115808),(36,139104932814962),(38,1072086299564922611997035716622),(39,66194370734529441240973343),(41,121510666289266),(44,708167596528753335715554918431),(46,72543149699350865264459823),(47,3925101312742167678799194081404364583195639833),(49,36574175444396339576037408),(51,17115838884785441999624115487615746079),(53,1121528813802946713),(60,5111781309109984496703073864958066),(61,132506654916777),(63,9335106464016898244722),(64,264946674421302465400494309390),(69,16712106194),(73,15237370936287136309265),(74,34155954793723863614480415),(76,1116976274834137118),(78,69517182640943952485113903),(79,1139543211641249949),(90,132506990280849),(92,557105359801759038414996586510),(106,6678442016945168629896),(110,15101296785),(113,34155954793723862473629710),(134,124259512238194),(136,19647110820264355939172366),(154,131951865233469),(160,60147638590538854070566944),(170,132506251927705),(175,18943669410322057190275958781101072418),(187,309514329630138468605683499040),(190,1360215739990261774),(193,114859537981668596111482906),(222,139104932823154),(245,4427745561524495081490),(258,129208119345182),(263,1053962164874338334),(268,542281209981927381692559122446),(269,2292177231887023076820097089806350),(278,309520072249192106574746091552),(279,4427745561524495286324),(281,1135030266030170142),(285,1080984870673580113),(286,6368958896100940945220405467365416),(296,309514329630138465305336471566),(303,1837523630058872861),(317,10551803340134145040398),(324,11806749435231946006560),(327,1085494517749325969),(336,135),(350,10134569024),(351,309514329630138468605683433504),(382,14698569842),(390,1974503),(411,1116976276981882910),(421,119860592492571),(439,37782916774043986778521632),(453,15705358563),(454,15436898419),(455,15705333875),(458,119857236893723),(461,1080977167783157775),(469,16711999714),(474,1139531664151781490),(476,1080977166776803392),(488,16643940382),(498,138555177181299),(512,1204338),(520,15100780689),(522,1013431426018943090),(527,15771574302),(529,14631354483),(534,27808651491857247890653210),(535,37783396411922745173442592),(537,14698463346),(540,16711590002),(549,14697947250),(557,14698070130),(567,16644882547),(568,126457662562382),(581,15503941746),(582,15089887040847405711394),(585,15100747921),(588,1121528814205509777),(618,1892487),(621,3481903),(625,1135026959375114270),(626,131951059410991),(628,3383611),(639,3547457),(641,29319845722916825407553568),(658,3514721),(666,80273610948638),(699,11806208973589243494429),(700,16175079644),(706,3416445),(711,94905289007684416478355482),(725,1720529),(748,9335137998015014060238),(781,80273610948672),(895,3383583),(896,2629919),(906,3383599),(908,1035947767907999771),(916,19647258443765338347929626),(926,13288808583),(944,16175079584),(950,3416379),(982,11806208971939372072977),(987,37783211921949166198521888),(1036,309517654397557380915957006361),(1037,96718677547955175890878481),(1040,2040039),(1043,113259361722383),(1049,86445796863591736867545110),(1053,131951865233435),(1058,53199119357155448965939336),(1064,113253993013263),(1073,98967590600734),(1074,1878069771875614780),(1083,1292568831210225696),(1092,11806479192865622065184),(1106,1892505),(1131,1085466478122246174),(1134,16712081577),(1140,8301931138016234053690),(1144,10133684248),(1152,127001244287006),(1166,11806425149670160719904),(1180,11585037196439035723823),(1195,23878683284360327426474001),(1241,131956831314032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x862017c0250029 0x94433b804185fa 0x2144000802f0d0e 0x17ec33a86790772) (w 0x9400d865b0d02 0x44300402f801e 0x184444482bf09fa 0xb6c0ea803b0072)) (q (w 0x17fc3058603040a 0x3c01780030bf2 0x19f2007c0250036 0x17ec00084450756) (w 0x19da008c00f071e 0x9433a801f0102 0x11141d58606805f 0xb6c00d80630c1e))) (q (q (w 0xc2ff860b0c06 0x94007838f0022 0x2144020802e8023 0x19d433c867f0772) (w 0x9400780030d02 0x183a017c01b0022 0xdc03186110072 0x182c301860905b6)) (q (w 0x17e430285fb0bfe 0x3c008801b005e 0x14c06e400f804a 0x13d414484628023) (w 0x169c20480930762 0xb5c02682f30ad2 0x641bc806903aa 0x11c4303867d0d8e)))) (q (q (q (w 0x3c23784451366 0x219200cc01b004a 0x3ec1a084b30062 0xaf421483790232) (w 0x22c2d580350d0e 0xbf4024845b009e 0x196c2fd867510a2 0x172017c03b004a)) (q (w 0x197c333859b05be 0xd600d80250cd6 0xde17e85ab06f1 0xe6007801906b6) (w 0xe0421988e9009d 0x199c01a809505ae 0xbc33585f90cbe 0x3c012801b0032))) (q (q (w 0x247438088328083 0x12422d80310166 0x9c3744047804a 0x20ec13d80490966) (w 0x941cd81350bd6 0xe401d80190036 0xbc01d80470082 0xe4007801b0032)) (q (w 0x9c0038036804f 0x17ea003c00f0032 0x66012865b00b2 0x136c00880130b39) (w 0x19f400c8445096e 0x9400786810cea 0x108a009c0070036 0x44411084630526))))) (q (q (q (q (w 0x11c438c81d500d2 0x6c01284451366 0x940088034804f 0xd60098007001e) (w 0x9c00780250021 0xde003803b0026 0xe6012834b0085 0x1c642d380330db5)) (q (w 0x8ec0de803901c6 0x4c013803500a6 0x209c27280070076 0xce012801b006e) (w 0x1b54374824d00cd 0xcc0de86cb0d42 0xd401280530476 0x1c01d8013004e))) (q (q (w 0x9e00d803709ca 0x4411d882701c5 0x182c22281d500a6 0x4c01386070bfe) (w 0x6c012800f000e 0x175c125815e800f 0x17cc24984110132 0x209c10d85948023)) (q (w 0x75448086010022 0x17ec2ff84410916 0x94307860b0bf2 0x40038399001e) (w 0x2084003400f8036 0x1cf2003c009001e 0x41e8400f8046 0x8cc17e80788023)))) (q (q (q (w 0x1844126842f0682 0x180c2fd85f90c1e 0x27c43140138002 0x4c03f8053076a) (w 0x5540128011040a 0x1c000803b0052 0x218c00788448023 0x2f401680d511ae)) (q (w 0x1c01d80290022 0xb5c0a0400f8002 0x27c431828f00f6 0x1fc029820f076a) (w 0x46220841f0026 0x1d8430183370c1e 0x1c01d80250bfe 0xec26a800f0002))) (q (q (w 0x9400885fe801f 0xcdc01d860f000e 0x3c0a181470c06 0x3e01d84d50002) (w 0x5f2008c8a50075 0x1eb420f84f50e2a 0x6c41380110132 0x17ec307800f0b2a)) (q (w 0x1d82007c0250002 0x116c1ca40118292 0xdc4246825e8027 0x13d41368455044a) (w 0x13a40e781d10a4a 0x4c120872909da 0x255c2ca80110c06 0x110448080c10332)))))) (q (q (q (q (q (w 0x18142f9860f000e 0x175c12580250bfe 0x4600085f90bf6 0x664120848b0729) (w 0x13d422084e91202 0xec00880990aee 0x3c2eb824b0036 0x42fd85f90c1e)) (q (w 0x9400140018012 0x3e11b802a8007 0x4003823700d5 0x10541af83e48023) (w 0x4e003802506f2 0x8e07d82a10c35 0x3f42c7800d0cfd 0x12cc3b680230bba))) (q (q (w 0x196c02780df0232 0x1a1c20088510cea 0xc33e8445002a 0x8e00080250036) (w 0x60c16c83210039 0x1db42c2853706e2 0x1bfc04e834704a2 0x6400f86770966)) (q (w 0x111400a86870046 0x196c224800707fe 0x214433c86750cf6 0xc33e80110b7e) (w 0xe00080250036 0x1c2bc835907c9 0x1b4c2ec83e48023 0x4435687190172)))) (q (q (q (w 0xe34238844500d2 0x20ca008c007004a 0x2cc017822110ee 0x14018845b08c6) (w 0xbc42bc801300a6 0x1c0008011002a 0xe00180250036 0x3e2da88f1001d)) (q (w 0x54006844b0a69 0x3601284010002 0x341c5803d0219 0xc0008607088a) (w 0xc8416c800a801b 0x840bb88190f6e 0xfac117400b849a 0x140c1b7822d0642))) (q (q (w 0x2d2008c24d039e 0x11b42ca81cd07c2 0x13fc2c2881b1112 0x4402f85430a72) (w 0xf3400582270446 0x93430285f307fe 0x1edc19081ea8017 0x8f200cc24d0042)) (q (w 0x6411382230022 0x66449c842d0122 0x5c0058609041e 0x934006860109c6) (w 0x180c22280150c22 0x17ec30285f90892 0x3c30380250bfe 0x1c00080030036))))) (q (q (w 0x88421480448017 0x52c231845d0932 0x4c0028863049a 0x15e421c87610c22) (w 0x237401f801505e2 0x9400780c70016 0xc2fd85f9000e 0xc3400340018002)) (w 0x90002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h91 h95 h97 h100 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1305 18),Z2875,(R Z3971 u79 79)⟩,⟨Z403,(R (R Z1770 u36 36) u43 43),Z3319,(R Z4075 u96 96)⟩,⟨(R (R Z668 u79 79) u93 93),(R u107 Z2106 107),Z3620,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z974 18),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3868,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1394,(R (R Z2959 u123 123) u125 125),Z3994⟩,⟨(R u65 Z452 65),Z1854,Z3427,Z4110⟩,⟨Z778,Z2236,Z3697,Z778⟩,⟨(R (R Z1070 u87 87) u93 93),(R u59 Z2608 59),Z3906,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3019 59) 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u107 (R u91 Z548 91) 107),(R u34 Z1922 34),Z3491,Z4138⟩,⟨Z797,Z2329,Z3763,Z797⟩,⟨Z1126,(R u100 Z2681 100),Z3926,Z1126⟩⟩,⟨⟨Z310,Z1545,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4055 u93 93)⟩,⟨Z619,Z2025,Z3553,Z4160⟩,⟨(R u18 Z894 18),(R (R Z2376 u102 102) u106 106),Z3827,(R u18 Z894 18)⟩,⟨Z1227,Z2753,Z3949,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),(R (R Z2884 u55 55) u64 64),(R Z3976 u79 79)⟩,⟨(R u1 Z411 1),(R u107 Z1789 107),Z3325,Z4079⟩,⟨Z701,(R u34 Z2126 34),Z3637,Z701⟩,⟨(R u82 Z997 82),Z2525,Z3877,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1412,Z2965,Z4000⟩,⟨Z486,Z1892,Z3445,Z4124⟩,⟨Z782,Z2283,Z3733,Z782⟩,⟨(R u18 Z1083 18),(R (R Z2641 u119 119) u123 123),Z3913,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1502,Z3071,(R Z4024 u87 87)⟩,⟨Z575,(R (R Z1983 u47 47) u55 55),Z3498,Z4143⟩,⟨Z821,Z2333,Z3774,Z821⟩,⟨(R (R Z1154 u31 31) u55 55),Z2691,Z3932,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z320,Z1617,(R (R Z3199 u61 61) u64 64),(R Z4060 u93 93)⟩,⟨Z625,(R u100 Z2044 100),Z3589,Z4164⟩,⟨(R u82 Z903 82),Z2435,Z3832,(R u82 Z903 82)⟩,⟨Z1254,Z2768,Z3956,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1369 91),(R (R Z2910 u119 119) u128 128),(R Z3980 u79 79)⟩,⟨(R u1 Z423 1),(R u100 (R u98 Z1826 98) 100),Z3337,Z4093⟩,⟨Z719,(R u34 Z2135 34),Z3651,Z719⟩,⟨Z1021,(R u34 (R u18 Z2551 18) 34),Z3895,Z1021⟩⟩,⟨⟨Z184,(R u91 Z1424 91),Z2989,Z4009⟩,⟨(R (R Z511 u66 66) u106 106),(R (R Z1900 u97 97) u102 102),Z3460,Z4129⟩,⟨Z786,(R (R Z2302 u47 47) u61 61),Z3741,Z786⟩,⟨(R u18 Z1094 18),Z2647,Z3917,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1509,(R u59 Z3079 59),(R Z4029 u87 87)⟩,⟨Z591,(R (R Z2008 u111 111) u119 119),Z3517,Z4151⟩,⟨(R u18 (R u1 Z836 1) 18),Z2343,Z3803,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1187,(R (R Z2722 u55 55) u61 61),Z3937,Z1187⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z1631 u31 31) u64 64),Z3220,(R Z4064 u93 93)⟩,⟨Z632,(R u100 Z2054 100),Z3602,Z632⟩,⟨Z917,(R (R Z2458 u47 47) u64 64),Z3852,Z917⟩,⟨(R Z1286 u93 93),Z2779,Z3960,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 (R u91 Z1379 91) 95),(R u59 Z2926 59),(R Z3986 u93 93)⟩,⟨(R u65 Z446 65),(R u100 (R u98 Z1838 98) 100),Z3357,Z4105⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3682,(R (R Z748 u31 31) u47 47)⟩,⟨Z1038,Z2594,(R Z3900 u87 87),Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1436,Z3004,Z4013⟩,⟨(R (R Z536 u27 27) u43 43),(R u34 Z1910 34),Z3465,Z4133⟩,⟨Z791,(R Z2324 u111 111),Z3759,Z791⟩,⟨(R u82 Z1113 82),(R Z2671 u36 36),Z3921,(R u82 Z1113 82)⟩⟩,⟨⟨Z287,Z1514,(R Z3097 u64 64),(R Z4033 u87 87)⟩,⟨(R Z614 u108 108),Z2013,Z3538,Z4156⟩,⟨(R u82 (R u65 Z862 65) 82),Z2358,Z3813,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1197,(R (R Z2747 u119 119) u125 125),(R Z3943 u87 87),Z1197⟩⟩,⟨⟨Z377,(R u34 (R u1 Z1669 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4070 u96 96)⟩,⟨Z651,Z2064,Z3616,Z651⟩,⟨(R Z966 u87 87),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3857,(R Z966 u87 87)⟩,⟨(R u18 Z1297 18),Z2794,(R (R Z3965 u79 79) u93 93),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1306 18),(R (R Z2880 u55 55) u64 64),(R Z3972 u79 79)⟩,⟨Z404,(R u107 (R u100 Z1777 100) 107),Z3320,(R Z4076 u96 96)⟩,⟨(R (R Z670 u79 79) u93 93),Z2109,Z3632,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z981 18),(R (R Z2487 u108 108) u128 128),Z3873,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1406,(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨Z455,Z1866,Z3432,Z4111⟩,⟨Z779,Z2242,Z3725,Z779⟩,⟨Z1076,(R u59 Z2609 59),Z3908,Z1076⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1473 u31 31) u61 61),(R u63 (R u59 Z3023 59) 63),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u107 (R u91 Z554 91) 107),Z1958,Z3493,Z4139⟩,⟨Z814,Z2330,Z3764,Z814⟩,⟨Z1132,Z2682,Z3928,Z1132⟩⟩,⟨⟨Z314,Z1546,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4056 u93 93)⟩,⟨Z620,Z2031,Z3560,Z4161⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2377 u102 102) u106 106),Z3829,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2755,Z3951,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R (R Z2906 u119 119) u128 128),(R Z3977 u79 79)⟩,⟨(R u1 Z417 1),(R u107 Z1790 107),Z3327,Z4083⟩,⟨Z704,(R u34 Z2128 34),Z3639,Z704⟩,⟨(R u82 Z1000 82),(R (R Z2537 u97 97) u114 114),Z3878,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),Z1413,Z2966,Z4005⟩,⟨Z497,Z1893,Z3446,Z4125⟩,⟨Z783,(R (R Z2297 u47 47) u61 61),Z3735,Z783⟩,⟨(R u18 Z1087 18),(R (R Z2642 u119 119) u123 123),Z3914,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1503,(R u59 Z3073 59),(R Z4025 u87 87)⟩,⟨Z587,(R (R Z1984 u47 47) u55 55),Z3500,Z4145⟩,⟨(R (R Z824 u79 79) u96 96),Z2339,Z3793,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u100 Z2693 100),Z3934,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R (R Z1628 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),(R Z4061 u93 93)⟩,⟨Z628,Z2045,Z3591,Z4165⟩,⟨(R u82 Z907 82),Z2446,Z3848,(R u82 Z907 82)⟩,⟨(R Z1259 u27 27),Z2773,Z3957,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u91 Z1370 91),(R Z2911 u128 128),(R Z3981 u87 87)⟩,⟨(R u1 Z424 1),(R u100 (R u98 Z1828 98) 100),Z3339,Z4097⟩,⟨Z721,(R u34 Z2137 34),Z3661,Z721⟩,⟨Z1023,(R u34 (R u18 Z2557 18) 34),Z3896,Z1023⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1428 91),Z2992,Z4010⟩,⟨Z512,(R (R Z1901 u97 97) u102 102),Z3462,Z4130⟩,⟨Z787,Z2307,Z3745,Z787⟩,⟨(R u82 Z1103 82),Z2652,Z3918,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,Z1510,(R u59 Z3080 59),(R Z4030 u87 87)⟩,⟨Z597,(R (R Z2009 u111 111) u119 119),Z3519,Z4153⟩,⟨(R u18 (R u1 Z838 1) 18),Z2344,Z3806,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,(R (R Z2724 u55 55) u61 61),Z3938,Z1190⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u34 (R u1 Z1663 1) 34),Z3221,(R Z4065 u96 96)⟩,⟨Z633,(R u100 Z2055 100),Z3613,Z633⟩,⟨(R Z941 u27 27),(R (R Z2459 u47 47) u64 64),Z3854,(R Z941 u27 27)⟩,⟨Z1288,Z2781,(R Z3961 u79 79),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u91 Z1381 91),Z2932,(R Z3988 u96 96)⟩,⟨(R u65 Z447 65),(R u100 (R u98 Z1841 98) 100),Z3395,Z4106⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3684,(R (R Z749 u31 31) u47 47)⟩,⟨Z1046,(R u59 Z2596 59),(R Z3902 u93 93),Z1046⟩⟩,⟨⟨(R u1 Z207 1),Z1455,(R (R Z3015 u106 106) u114 114),Z4014⟩,⟨(R u107 Z542 107),(R u34 Z1916 34),Z3467,Z4135⟩,⟨Z793,(R (R Z2325 u111 111) u125 125),Z3760,Z793⟩,⟨(R u82 Z1115 82),Z2678,(R Z3922 u87 87),(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1515,Z3112,(R (R Z4050 u93 93) u96 96)⟩,⟨(R Z616 u108 108),Z2019,Z3540,Z4157⟩,⟨(R u82 (R u65 Z864 65) 82),Z2359,Z3816,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1200,(R (R Z2748 u119 119) u125 125),(R Z3945 u93 93),Z1200⟩⟩,⟨⟨Z400,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3227 u125 125) u128 128),(R Z4071 u96 96)⟩,⟨Z653,(R Z2088 u43 43),Z3617,Z653⟩,⟨Z970,(R (R Z2483 u108 108) u111 111),Z3860,Z970⟩,⟨(R u18 Z1299 18),(R (R Z2804 u102 102) u114 114),(R (R Z3966 u79 79) u96 96),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R (R Z2881 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨Z405,(R u107 (R u100 Z1780 100) 107),Z3321,(R Z4077 u96 96)⟩,⟨Z694,(R (R Z2115 u97 97) u106 106),Z3633,Z694⟩,⟨(R u18 Z983 18),Z2488,Z3874,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1407,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z460,Z1874,Z3434,Z4112⟩,⟨Z780,(R (R Z2247 u36 36) u43 43),Z3726,Z780⟩,⟨(R u18 Z1077 18),(R u59 Z2614 59),Z3909,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1500,(R u63 (R u59 Z3029 59) 63),(R Z4020 u87 87)⟩,⟨(R u107 (R u91 Z558 91) 107),(R (R Z1979 u47 47) u55 55),Z3495,Z4140⟩,⟨Z816,Z2331,Z3767,Z816⟩,⟨(R (R Z1151 u31 31) u55 55),(R u100 Z2683 100),Z3930,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z315,(R (R Z1547 u93 93) u96 96),Z3177,(R Z4057 u93 93)⟩,⟨Z621,(R u100 Z2042 100),Z3561,Z4162⟩,⟨(R u82 Z901 82),(R (R Z2380 u102 102) u106 106),Z3830,(R u82 Z901 82)⟩,⟨Z1235,Z2757,Z3952,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),(R (R Z2907 u119 119) u128 128),(R Z3978 u79 79)⟩,⟨(R u1 Z420 1),Z1791,Z3328,Z4085⟩,⟨Z712,(R u34 Z2131 34),Z3641,Z712⟩,⟨(R u82 Z1007 82),(R (R Z2538 u97 97) u114 114),Z3879,(R u82 Z1007 82)⟩⟩,⟨⟨Z172,(R Z1418 u27 27),Z2977,Z4006⟩,⟨(R (R Z509 u66 66) u106 106),Z1894,Z3451,Z4127⟩,⟨Z784,(R (R Z2299 u47 47) u61 61),Z3738,Z784⟩,⟨(R u18 Z1088 18),(R (R Z2645 u119 119) u123 123),Z3915,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1504,(R u59 Z3074 59),(R Z4026 u87 87)⟩,⟨Z588,(R (R Z2005 u111 111) u119 119),Z3505,Z4147⟩,⟨(R (R Z826 u79 79) u96 96),Z2341,Z3800,(R (R Z826 u79 79) u96 96)⟩,⟨Z1182,Z2700,Z3935,Z1182⟩⟩,⟨⟨Z333,(R (R Z1629 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),(R Z4062 u93 93)⟩,⟨Z630,Z2046,Z3595,Z4166⟩,⟨(R u82 Z910 82),Z2450,Z3849,(R u82 Z910 82)⟩,⟨(R u91 Z1265 91),Z2776,Z3958,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u95 (R u91 Z1372 91) 95),Z2912,(R Z3982 u87 87)⟩,⟨(R u1 Z426 1),(R u100 (R u98 Z1829 98) 100),Z3341,Z4099⟩,⟨Z722,(R u107 Z2211 107),Z3670,Z722⟩,⟨Z1027,(R u34 (R u18 Z2560 18) 34),(R Z3897 u79 79),Z1027⟩⟩,⟨⟨Z194,(R u91 Z1429 91),Z2995,Z4011⟩,⟨Z513,(R (R Z1903 u97 97) u102 102),Z3463,Z4131⟩,⟨Z788,Z2320,Z3756,Z788⟩,⟨(R u82 Z1107 82),Z2654,(R Z3919 u79 79),(R u82 Z1107 82)⟩⟩,⟨⟨Z275,Z1512,(R u59 Z3081 59),(R Z4031 u87 87)⟩,⟨Z612,(R (R Z2010 u111 111) u119 119),Z3521,Z4154⟩,⟨(R u18 (R u1 Z840 1) 18),Z2345,Z3808,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1191,(R (R Z2726 u55 55) u61 61),Z3939,Z1191⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u34 (R u1 Z1666 1) 34),(R (R Z3224 u125 125) u128 128),(R Z4067 u96 96)⟩,⟨Z634,(R u100 Z2056 100),Z3614,Z634⟩,⟨(R u91 Z952 91),(R (R Z2460 u47 47) u64 64),Z3855,(R u91 Z952 91)⟩,⟨(R u18 Z1290 18),Z2783,(R Z3962 u79 79),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 (R u91 Z1384 91) 95),Z2946,Z3991⟩,⟨(R u65 Z449 65),(R (R u100 Z1850 100) u108 108),Z3422,Z4108⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3686,(R (R Z750 u31 31) u47 47)⟩,⟨Z1048,(R u59 Z2602 59),(R Z3903 u96 96),Z1048⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),(R (R Z3016 u106 106) u114 114),Z4015⟩,⟨(R u91 Z546 91),(R u34 Z1917 34),Z3488,Z4136⟩,⟨Z794,(R (R Z2326 u111 111) u125 125),Z3761,Z794⟩,⟨(R u82 Z1120 82),(R u100 Z2679 100),(R Z3924 u93 93),(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1516,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4051 u93 93)⟩,⟨(R Z617 u108 108),Z2020,Z3542,Z4158⟩,⟨(R u82 (R u65 Z866 65) 82),Z2365,Z3823,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R (R Z2750 u119 119) u125 125),(R Z3946 u96 96),Z1202⟩⟩,⟨⟨Z401,Z1746,Z3317,(R Z4073 u96 96)⟩,⟨(R (R Z665 u79 79) u93 93),(R u107 Z2102 107),Z3618,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z971 18),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3861,(R u18 Z971 18)⟩,⟨(R u18 Z1302 18),(R (R Z2805 u102 102) u114 114),(R Z3967 u79 79),(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R (R Z2883 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨Z406,(R u107 (R u100 Z1781 100) 107),Z3323,(R Z4078 u96 96)⟩,⟨Z695,(R u34 Z2125 34),Z3635,Z695⟩,⟨(R u18 Z985 18),Z2512,Z3875,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1411,(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨Z463,Z1877,Z3439,Z4113⟩,⟨Z781,Z2276,Z3729,Z781⟩,⟨(R u18 Z1081 18),Z2630,Z3912,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1501,(R u59 (R (R Z3042 u27 27) u43 43) 59),(R Z4022 u87 87)⟩,⟨Z565,(R (R Z1982 u47 47) u55 55),Z3496,Z4141⟩,⟨Z818,Z2332,Z3773,Z818⟩,⟨(R (R Z1153 u31 31) u55 55),(R u100 Z2690 100),Z3931,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R (R Z1548 u93 93) u96 96),(R (R Z3198 u61 61) u64 64),(R Z4059 u93 93)⟩,⟨Z622,(R u100 Z2043 100),Z3582,Z4163⟩,⟨(R u82 Z902 82),(R (R Z2381 u102 102) u106 106),Z3831,(R u82 Z902 82)⟩,⟨Z1242,Z2767,Z3955,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 (R u91 Z1368 91) 95),(R (R Z2909 u119 119) u128 128),(R Z3979 u79 79)⟩,⟨(R u1 Z421 1),(R u107 Z1792 107),Z3335,Z4091⟩,⟨Z715,(R u34 Z2132 34),Z3644,Z715⟩,⟨(R u82 Z1011 82),(R (R Z2539 u97 97) u114 114),Z3881,(R u82 Z1011 82)⟩⟩,⟨⟨(R u100 Z176 100),(R u91 Z1423 91),Z2978,Z4008⟩,⟨(R (R Z510 u66 66) u106 106),Z1898,Z3452,Z4128⟩,⟨Z785,(R (R Z2300 u47 47) u61 61),Z3739,Z785⟩,⟨(R u18 Z1093 18),(R (R Z2646 u119 119) u123 123),Z3916,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1506,(R u59 Z3075 59),(R Z4028 u87 87)⟩,⟨Z590,(R Z2006 u111 111),Z3506,Z4149⟩,⟨(R u18 (R u1 Z833 1) 18),Z2342,Z3801,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,(R (R Z2721 u55 55) u61 61),Z3936,Z1184⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1630 u31 31) u64 64),(R Z3203 u64 64),(R Z4063 u93 93)⟩,⟨Z631,Z2047,Z3596,Z4167⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2456 u47 47) u64 64),Z3850,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u91 Z1277 91),Z2778,Z3959,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 (R u91 Z1373 91) 95),Z2922,(R Z3985 u93 93)⟩,⟨(R u65 Z443 65),(R u100 (R u98 Z1837 98) 100),Z3351,Z4104⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3680,(R (R Z747 u31 31) u47 47)⟩,⟨Z1032,(R u34 (R u18 Z2561 18) 34),Z3899,Z1032⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1430 91),Z2998,Z4012⟩,⟨Z517,(R u34 Z1906 34),Z3464,Z4132⟩,⟨Z789,(R (R Z2323 u111 111) u125 125),Z3758,Z789⟩,⟨(R u82 Z1109 82),Z2665,Z3920,(R u82 Z1109 82)⟩⟩,⟨⟨Z276,Z1513,Z3091,(R Z4032 u87 87)⟩,⟨(R Z613 u108 108),Z2011,Z3536,Z4155⟩,⟨(R u82 (R u65 Z859 65) 82),Z2354,Z3809,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1192,Z2733,(R Z3940 u79 79),Z1192⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),(R (R Z3225 u125 125) u128 128),(R Z4069 u96 96)⟩,⟨Z643,Z2057,Z3615,Z643⟩,⟨(R u91 Z963 91),Z2476,Z3856,(R u91 Z963 91)⟩,⟨(R u18 Z1293 18),Z2788,(R (R Z3963 u79 79) u87 87),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u91 Z1391 91) u123 123),Z2948,Z3993⟩,⟨(R u65 Z450 65),Z1852,Z3424,Z4109⟩,⟨Z777,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3688,Z777⟩,⟨Z1059,(R u59 Z2603 59),Z3904,Z1059⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1470 u31 31) u61 61),(R (R Z3017 u106 106) u114 114),Z4016⟩,⟨(R u107 Z547 107),(R u34 Z1918 34),Z3489,Z4137⟩,⟨Z796,(R (R Z2328 u111 111) u125 125),Z3762,Z796⟩,⟨(R u82 Z1121 82),Z2680,(R Z3925 u96 96),(R u82 Z1121 82)⟩⟩,⟨⟨Z309,Z1525,(R (R Z3119 u123 123) u128 128),(R Z4053 u93 93)⟩,⟨Z618,Z2021,Z3543,Z4159⟩,⟨(R u18 Z891 18),Z2371,Z3826,(R u18 Z891 18)⟩,⟨Z1224,(R (R Z2752 u119 119) u125 125),Z3947,Z1224⟩⟩,⟨⟨Z402,Z1765,Z3318,(R Z4074 u96 96)⟩,⟨(R (R Z667 u79 79) u93 93),(R u107 Z2103 107),Z3619,(R (R Z667 u79 79) u93 93)⟩,⟨(R u18 Z972 18),(R (R Z2485 u111 111) u128 128),Z3866,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2859,(R Z3969 u79 79),(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
