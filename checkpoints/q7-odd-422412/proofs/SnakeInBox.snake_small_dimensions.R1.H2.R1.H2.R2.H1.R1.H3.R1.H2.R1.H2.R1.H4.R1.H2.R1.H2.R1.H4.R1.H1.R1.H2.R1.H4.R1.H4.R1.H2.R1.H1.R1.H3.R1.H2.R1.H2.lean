import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2571455 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 11677859886) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3020251149) (lf 647243) (lf 112434676557187076642734132)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 133053390700723) (lf 1540279456911474758) (lf 3391773)) (node (lf 119859250970779) (lf 1414162721943142426) (lf 68725987057693) (lf 3244381)) (node (lf 123705863938193) (lf 56630687948871) (lf 136904835915977) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 47832446984211) (lf 14630649946) (lf 47832446984211) (lf 47832446984211)) (lf 16443154581) (lf 66526963769431) (lf 3244331)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 9298154428528259072156) (lf 3424627)) (node (lf 1876141) (lf 5973352521) (lf 68727060930637) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446959) (lf 63228026216531) (lf 16980549869)) (node (node (lf 84628054252200188107210760) (lf 1876080) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 100617260679318) (lf 136903762043033) (lf 3522875)) (node (lf 18144022470673) (lf 9298010295745849426076) (lf 1859683) (lf 3391869)) (node (lf 15503646887) (lf 50033081278475) (lf 843855) (lf 123155906297886))) (node (node (node (lf 97317584773257) (lf 14630469699) (lf 97317584773257) (lf 97317584773257)) (lf 797232803100295312) (lf 7852466261) (lf 3227907)) (node (node (lf 50029859676187) (lf 16241279088) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 121510733439131) (lf 3293511)) (node (lf 53328528744465) (lf 869298094524989600) (lf 7047274535) (lf 128652524994576)) (node (lf 12416524425) (lf 7315496973) (lf 134706483716307) (lf 917539)))) (node (node (node (node (lf 1368215) (lf 102266795671606) (lf 1368215) (lf 1368215)) (lf 7315365933) (lf 114363102478534) (lf 139104664576213)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 119311441748167) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 103366643826842) (lf 123709890977949) (lf 3440993)) (node (lf 8265006124671624773784) (lf 13893181639) (lf 1925227) (lf 133051108442136))) (node (node (node (lf 5033271307) (lf 12482797626) (lf 5033271307) (lf 5033271307)) (lf 385067) (lf 123709085573321) (lf 16712114361)) (node (node (lf 118208171548823) (lf 15369764960) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501828630) (lf 66526963769429) (lf 3195187)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 1585320401323098192) (lf 3309941)) (node (lf 56628540153895) (lf 14027399367) (lf 139104127639725) (lf 10469900316))) (node (node (node (lf 3154370577) (lf 119859653066816) (lf 3154370577) (lf 3154370577)) (lf 35737416572945) (lf 133605092925651) (lf 16980484285)) (node (node (lf 119309428007063) (lf 16644874360) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 136903761928345) (lf 3440961)) (node (lf 35736342749209) (lf 1441187618913452080) (lf 133056343867619) (lf 3383707)) (node (lf 3825606697) (lf 129207314784459) (lf 7584194641) (lf 10604118046))) (node (node (node (lf 792721505079361672) (lf 917571) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284424723) (lf 14832804051) (lf 3350935)) (node (node (lf 32437673615371) (lf 138554706460786) (lf 32437673615371) (lf 32437673615371)) (lf 101717107875993) (lf 120960977551514) (lf 3375437)) (node (lf 88521357631633) (lf 811075) (lf 128108608643239) (lf 138548129792016)) (node (lf 32438747504683) (lf 15906480331) (lf 134156727894226) (lf 100067235512366)))) (node (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 118761685926086) (lf 3178789)) (node (lf 86322065875085) (lf 35738222026805) (lf 121510733389981) (lf 3162467)) (node (lf 352291) (lf 14430101703) (lf 130307900137643) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 123157785346106) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 123709085524113) (lf 16711884985)) (node (node (lf 12282224791) (lf 133055940280416) (lf 12282224791) (lf 12282224791)) (lf 101717107957911) (lf 123709622509781) (lf 3408183)) (node (lf 88521357615255) (lf 139100906021021) (lf 12986944727638820388896) (lf 3408249)) (node (lf 11745435815) (lf 15638077641) (lf 1135037413527748780) (lf 95668115193886))) (node (node (node (lf 5301854219) (lf 126456722931776) (lf 5301854219) (lf 5301854219)) (lf 106114751783085) (lf 133055269994707) (lf 2072769)) (node (node (lf 6789122479188201341064) (lf 15435956326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 1794139) (lf 3178821)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 893029) (lf 95667175669776)) (node (lf 7046766601) (lf 128657491869899) (lf 7583965233) (lf 11677319203))) (node (node (node (lf 936845490254913672) (lf 119860592590926) (lf 936845490254913672) (lf 936845490254913672)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3383707)) (node (lf 50031738707979) (lf 106115288604825) (lf 53332555817037) (lf 3424599)) (node (lf 106113677910169) (lf 1745097) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 129205167038635) (lf 14027432077) (lf 133605831098546) (lf 113261375242286)))) (node (node (node (node (lf 13490069641) (lf 15369420854) (lf 13490069641) (lf 13490069641)) (lf 12684992653) (lf 53331750412305) (lf 66528305946681)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 1777753) (lf 3326245)) (node (lf 103914654638221) (lf 68723570860077) (lf 123709890863261) (lf 3309933)) (node (lf 1417385) (lf 5436416071) (lf 129758144315562) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 128655343566906) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 1008921229187940496) (lf 1711436585663037532)) (node (node (lf 963870386419859607) (lf 15436914790) (lf 963870386419859607) (lf 963870386419859607)) (lf 101167352135846) (lf 136904298930391) (lf 3359035)) (node (lf 10738720918) (lf 139101174472861) (lf 123709622460577) (lf 3539321)) (node (lf 15503532199) (lf 8560262142083443769480) (lf 925743) (lf 10603749406))) (node (node (node (lf 82209907429036952849055752) (lf 136352327729216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 5973385299) (lf 138555109933248)) (node (node (lf 7969822190145161576584) (lf 15704391786) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 1558296054712647706) (lf 3293509)) (node (lf 35736342732817) (lf 106115288670369) (lf 1941733) (lf 113259361976336)) (node (lf 15637749927) (lf 6241787981) (lf 1666395641519816786) (lf 13825064995))) (node (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 16443416725) (lf 3178773)) (node (lf 120409073901723) (lf 1531963) (lf 68725718605901) (lf 3391835)) (node (lf 123708011454623) (lf 1876181) (lf 66528037642343) (lf 113259898847256)) (node (lf 128655344107691) (lf 8707854109071898132620) (lf 68727329415221) (lf 11677769774))))) (node (node (node (node (node (lf 1237129) (lf 133052584837166) (lf 1237129) (lf 1237129)) (lf 7315234859) (lf 647239) (lf 139104933028083)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 1540279456911474710) (lf 3490077)) (node (lf 1286173) (lf 103916399648923) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 123708011454621) (lf 12027736546106405347394) (lf 136904835915945) (lf 126454038577176))) (node (node (node (lf 900812294652559497) (lf 136351656640566) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719399) (lf 101553901283135817486237712) (lf 13872496542763149099064)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424759956) (lf 53332287348761) (lf 3326251)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 1843297) (lf 3506547)) (node (lf 125356406571176) (lf 7047094345) (lf 68727060930605) (lf 15369207836))) (node (node (node (lf 112161729937549) (lf 12885450816) (lf 112161729937549) (lf 112161729937549)) (lf 62125695688721) (lf 50033618214931) (lf 16980549853)) (node (node (lf 84122774184073) (lf 16241279077) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 123709622493337) (lf 3350935)) (node (lf 35736342749213) (lf 9298023808193998979228) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 843823) (lf 15369224222))) (node (node (node (lf 114909770817673) (lf 15033172035) (lf 114909770817673) (lf 114909770817673)) (lf 864788446778294416) (lf 6241820693) (lf 3293443)) (node (node (lf 50031738724379) (lf 16643981424) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 120410684874907) (lf 3342663)) (node (lf 53330676293657) (lf 581699) (lf 6913024071) (lf 9664593936)) (node (lf 15637881001) (lf 100344827939109294114947084) (lf 134706483716275) (lf 16241279011)))) (node (node (node (node (lf 1630359) (lf 105565330604086) (lf 1630359) (lf 1630359)) (lf 11879686315) (lf 13960339658) (lf 139104664576181)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 4094074901) (lf 119311441748119) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 103366643761306) (lf 139103053766869) (lf 3490145)) (node (lf 8265006124671624741008) (lf 127008023060679) (lf 7315742763) (lf 136349643374616))) (node (node (node (lf 221195) (lf 113262180548666) (lf 221195) (lf 221195)) (lf 385063) (lf 114912858284177) (lf 136905641107641)) (node (node (lf 12282175639) (lf 126458870415456) (lf 12282175639) (lf 12282175639)) (lf 1396146674501730326) (lf 66526963769417) (lf 3309875)) (node (lf 1302559) (lf 139100906021045) (lf 1585320401323098144) (lf 3342709)) (node (lf 56628540203047) (lf 14564270279) (lf 130307900154029) (lf 133051376877596))) (node (node (node (lf 5301854225) (lf 123158187999296) (lf 5301854225) (lf 5301854225)) (lf 62126769446953) (lf 133605361361107) (lf 1139544861982818492)) (node (node (lf 101715094446217) (lf 16912449637) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 9150593986187843240136) (lf 3506497)) (node (lf 53328528793625) (lf 1441187618913452064) (lf 133056612303075) (lf 83572547584016)) (node (lf 3288670217) (lf 129207314800843) (lf 7584194609) (lf 133051511095326))) (node (node (node (lf 936836693155217544) (lf 16241279043) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225878470707) (lf 16443416787) (lf 3449251)) (node (node (lf 50029859659787) (lf 138555109113976) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297257) (lf 120410617757850) (lf 3244369)) (node (lf 106113677910173) (lf 630857) (lf 127008828350631) (lf 85772107743256)) (node (lf 90068884478223274941366282) (lf 13758980237) (lf 134156727894194) (lf 102266258800686)))) (node (node (node (node (lf 1188989886728896521) (lf 119858981978166) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685025453) (lf 53331750412365) (lf 9298262528114529304756)) (node (node (lf 17044108140563) (lf 136353804124246) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 118761685926038) (lf 3195173)) (node (lf 103914386186389) (lf 35738222026797) (lf 139103053766813) (lf 3309923)) (node (lf 417827) (lf 15503843527) (lf 129207851638955) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 12483076154) (lf 5033385995) (lf 5033385995)) (lf 11812593834) (lf 1008921229322191048) (lf 136904835801273)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (lf 101717107859607) (lf 136903762043093) (lf 3424567)) (node (lf 87971601793174) (lf 106115557138589) (lf 15101305041) (lf 3424633)) (node (lf 127005338443943) (lf 15638143177) (lf 925803) (lf 100066161770526))) (node (node (node (lf 5301985311) (lf 128655746220096) (lf 5301985311) (lf 5301985311)) (lf 97318524526737) (lf 133055538430163) (lf 2040033)) (node (node (lf 7969714099905612644488) (lf 133056342933606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 51133398278171) (lf 3195205)) (node (lf 18143888220177) (lf 12953559225) (lf 958565) (lf 100065222246416)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 62129722695729) (lf 12214255651))) (node (node (node (lf 7674638256168252833928) (lf 123159127523406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 14564368533) (lf 3211529)) (node (lf 102815008792731) (lf 136901614182553) (lf 68725987057755) (lf 3490135)) (node (lf 123705863954585) (lf 1876169) (lf 127558852591782) (lf 102264782405656)) (node (lf 129205167055019) (lf 15906611405) (lf 2007157) (lf 117659421818926)))) (node (node (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 62127843434513) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 15369715802) (lf 47832447000599) (lf 47832447000599)) (lf 12416622741) (lf 53332287348821) (lf 3162407)) (node (lf 103914386137229) (lf 68723570860061) (lf 139103053717661) (lf 3285391)) (node (lf 1482921) (lf 5973286983) (lf 129207784521898) (lf 113260167282716))) (node (node (node (lf 42333143965709) (lf 12483166266) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622125) (lf 1728595) (lf 1711436585663037500)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 101167352135830) (lf 123709622509721) (lf 3391803)) (node (lf 10671571094) (lf 139100905971869) (lf 15101272225) (lf 3187075)) (node (lf 12282355879) (lf 1663051) (lf 876647) (lf 113260301500446))) (node (node (node (lf 97316510998665) (lf 138551351017536) (lf 97316510998665) (lf 97316510998665)) (lf 106114751766673) (lf 6241820755) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 133056611369066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 1558296054712582170) (lf 3342661)) (node (lf 53328528777233) (lf 12953526449) (lf 2007269) (lf 119856431841296)) (node (lf 12416589993) (lf 7315529805) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 102266796671155) (lf 9003002018649834406036) (lf 3424537)) (node (lf 102265185861787) (lf 1414163272303001642) (lf 68725718605853) (lf 3440987)) (node (lf 88521223381137) (lf 125358554317000) (lf 66527500754985) (lf 117657945423896)) (node (lf 1417261) (lf 1695823) (lf 68727597867061) (lf 15369355310))))) (node (node (node (node (node (lf 1368201) (lf 136351119769646) (lf 1368201) (lf 1368201)) (lf 4094042157) (lf 114912858300615) (lf 136905641320661)) (node (node (lf 10182981059645553156114) (lf 119861129461846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639475) (lf 1540279456911376406) (lf 3522845)) (node (lf 33537319477261) (lf 102816351084699) (lf 123709890978005) (lf 3375457)) (node (lf 106113677861009) (lf 118211393167559) (lf 1049465172316979368) (lf 128653061865496))) (node (node (node (lf 106507) (lf 138550679928886) (lf 106507) (lf 106507)) (lf 3288719399) (lf 123709085573325) (lf 16712114409)) (node (node (lf 10671562903) (lf 136354072559706) (lf 10671562903) (lf 10671562903)) (lf 1499191) (lf 66526426882121) (lf 3211569)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 53332555800657) (lf 3539315)) (node (lf 1368103) (lf 5436416009) (lf 110016382146554406048989228) (lf 126454307012636))) (node (node (node (lf 112161730035853) (lf 113262583201856) (lf 112161730035853) (lf 112161730035853)) (lf 35737416605713) (lf 63227757748243) (lf 16980549821)) (node (node (lf 101715094462613) (lf 16242221170) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 136903762026649) (lf 3375425)) (node (lf 53328528793629) (lf 1581121) (lf 133606435250403) (lf 3506557)) (node (lf 3288670247) (lf 120410416455883) (lf 647215) (lf 126454441230366))) (node (node (node (lf 114910844559497) (lf 15435874371) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 7852433429) (lf 3318163)) (node (node (lf 32437673615379) (lf 16912449648) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719513) (lf 120960977617098) (lf 3162443)) (node (lf 53330676293649) (lf 614467) (lf 6912794663) (lf 133050571571216)) (node (lf 15637749897) (lf 14027432139) (lf 134706483585203) (lf 16643981347)))) (node (node (node (node (lf 1630375) (lf 12214362166) (lf 1630375) (lf 1630375)) (lf 12684992683) (lf 13960339654) (lf 136905641074869)) (node (node (lf 116560313385109) (lf 128657222615126) (lf 116560313385109) (lf 116560313385109)) (lf 7852236853) (lf 119311441649815) (lf 3490079)) (node (lf 103914654638235) (lf 102816283967642) (lf 121510733455517) (lf 3514795)) (node (lf 8265006124671490523280) (lf 14430052551) (lf 7181459531) (lf 138548666662936))) (node (node (node (lf 352267) (lf 117660227125306) (lf 352267) (lf 352267)) (lf 97318524510375) (lf 123709085573265) (lf 16712016089)) (node (node (lf 14429659287) (lf 128657893703776) (lf 14429659287) (lf 14429659287)) (lf 1396146124410372118) (lf 53332287234073) (lf 3326259)) (node (lf 2080595991) (lf 103916399599773) (lf 1585320401323032608) (lf 3252619)) (node (lf 10847144907794660253730) (lf 15638012103) (lf 1135037413930598604) (lf 136349911810076))) (node (node (node (lf 5301985297) (lf 12885729344) (lf 5301985297) (lf 5301985297)) (lf 62126769446929) (lf 133605361377491) (lf 2072825)) (node (node (lf 119309428007061) (lf 16913309820) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 8265118743802991411352) (lf 3522881)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 827491) (lf 85771570872336)) (node (lf 7046832169) (lf 119860593524939) (lf 7584161873) (lf 136350046027806))) (node (node (node (lf 936845489248239752) (lf 16643981379) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3514795)) (node (lf 50031738740763) (lf 136901614297241) (lf 1810525) (lf 3359063)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 127558852821190) (lf 86871619387416)) (node (lf 102816082665643) (lf 14832771277) (lf 134156727763122) (lf 105564793733166)))) (node (node (node (node (lf 10268844169) (lf 123157516910646) (lf 10268844169) (lf 10268844169)) (lf 11879686285) (lf 53331750412361) (lf 9298276040562678857908)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 12148170901) (lf 118761685827734) (lf 3227941)) (node (lf 103914386186381) (lf 35738222026781) (lf 139103322218709) (lf 3342691)) (node (lf 811043) (lf 15503909063) (lf 129758144512202) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 15369453626) (lf 5033517067) (lf 5033517067)) (lf 11812593830) (lf 1008921229322190992) (lf 1121530463204868280)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 119311441764505) (lf 3506487)) (node (lf 87971601793174) (lf 106115557073053) (lf 15101304993) (lf 3449251)) (node (lf 12282306727) (lf 14564270217) (lf 925799) (lf 102265185058846))) (node (node (node (lf 1216014783430656010) (lf 12885819456) (lf 1216014783430656010) (lf 1216014783430656010)) (lf 106114751783081) (lf 133055538446547) (lf 2040001)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 1558296054712647754) (lf 3227973)) (node (lf 35736342732825) (lf 106115557105825) (lf 1876195) (lf 102264245534736)) (node (lf 11879653543) (lf 5436448843) (lf 1990771) (lf 12482723875))) (node (node (node (lf 1543675923) (lf 13825253454) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 16443482325) (lf 3244303)) (node (lf 120407194837147) (lf 9150449853405433594024) (lf 53332555816989) (lf 3539287)) (node (lf 106113677910161) (lf 1745101) (lf 127008761233574) (lf 105563317338136)) (node (lf 102266259734699) (lf 14832738445) (lf 68727597867123) (lf 119858445107246)))) (node (node (node (node (lf 13490135177) (lf 128655075131446) (lf 13490135177) (lf 13490135177)) (lf 15906218125) (lf 62128917192781) (lf 1693419988130267192)) (node (node (lf 30238650327059) (lf 126458467762266) (lf 30238650327059) (lf 30238650327059)) (lf 16443187381) (lf 66526426882133) (lf 3309863)) (node (lf 121506572181645) (lf 68723839311925) (lf 139103053652125) (lf 3359091)) (node (lf 1876137) (lf 7047028807) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 133053390143546) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 50033618231379) (lf 1711436585662906428)) (node (node (lf 84628054144109948558278664) (lf 15705350250) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 828762948696850582) (lf 136903762043081) (lf 3440955)) (node (lf 1318945) (lf 139100905906333) (lf 15101206689) (lf 3219847)) (node (lf 127005875364007) (lf 50033081294923) (lf 876623) (lf 117658348077086))) (node (node (node (lf 114908697043081) (lf 13825065027) (lf 114908697043081) (lf 114908697043081)) (lf 106114751733905) (lf 7852433491) (lf 3187075)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 1558295504352788506) (lf 3162439)) (node (lf 53330676293661) (lf 12953526433) (lf 1892455) (lf 123154966773776)) (node (lf 11879653513) (lf 5436448781) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 3422773267) (lf 13825343566) (lf 3422773267) (lf 3422773267)) (lf 133053122248883) (lf 1761367) (lf 3490073)) (node (lf 119857371906203) (lf 1414163272303001626) (lf 68725987057749) (lf 3490139)) (node (lf 123705863938201) (lf 1630279) (lf 66528037642313) (lf 119856968712216)) (node (lf 3288703019) (lf 663631) (lf 112434528969722038816768052) (lf 126455514972206))))) (node (node (node (node (node (lf 1630345) (lf 138550143057966) (lf 1630345) (lf 1630345)) (lf 7315267629) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 1540278906820018198) (lf 3359007)) (node (lf 51131384569877) (lf 103366643826858) (lf 123709890977997) (lf 3408225)) (node (lf 123705863905425) (lf 127007486189767) (lf 1117020815994978472) (lf 10201464856))) (node (node (node (lf 2885787659) (lf 105565599039546) (lf 2885787659) (lf 2885787659)) (lf 401455) (lf 114912858316945) (lf 16712114393)) (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501828646) (lf 66526426882073) (lf 3162419)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 53332555800609) (lf 3277173)) (node (lf 30239724216359) (lf 7047159881) (lf 139104127639757) (lf 128653330300956))) (node (node (node (lf 2080514059) (lf 117660629778496) (lf 2080514059) (lf 2080514059)) (lf 62126769446957) (lf 120410953392339) (lf 16980484317)) (node (node (lf 119307817394327) (lf 16643981413) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 123709622395033) (lf 3408193)) (node (lf 18144022437905) (lf 35738222010417) (lf 128658297356515) (lf 3539325)) (node (lf 3825541159) (lf 129206509478091) (lf 7584194665) (lf 128653464518686))) (node (node (node (lf 114910844690577) (lf 15704342595) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 14564368595) (lf 3326211)) (node (node (lf 50029859659795) (lf 136355683172466) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184567) (lf 120960977617050) (lf 3342667)) (node (lf 88521357631641) (lf 680003) (lf 128108608643271) (lf 136349106503696)) (node (lf 1400875) (lf 14832738507) (lf 133605898215603) (lf 16912449571)))) (node (node (node (node (lf 108862792450184) (lf 113261912113206) (lf 108862792450184) (lf 108862792450184)) (lf 11611234445) (lf 13893189830) (lf 139104664330421)) (node (node (lf 116560313417877) (lf 14362214486) (lf 116560313417877) (lf 116560313417877)) (lf 7852171285) (lf 118211661586583) (lf 3522847)) (node (lf 121506840682651) (lf 1548349) (lf 139103053766861) (lf 3539297)) (node (lf 319523) (lf 127008023109831) (lf 130307900334283) (lf 86871887822876))) (node (node (node (lf 614411) (lf 119859250413626) (lf 614411) (lf 614411)) (lf 96768768688294) (lf 123709085556881) (lf 16712016057)) (node (node (lf 118209782161559) (lf 15033303136) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957927) (lf 66526963769369) (lf 3359031)) (node (lf 1288047087694594070) (lf 139100906021037) (lf 1585320401054597152) (lf 3375481)) (node (lf 100617059377319) (lf 14564335817) (lf 1135037413930598572) (lf 138548935098396))) (node (node (node (lf 3154370571) (lf 15369502784) (lf 3154370571) (lf 3154370571)) (lf 91882494582086001678942224) (lf 119861130461395) (lf 2072801)) (node (node (lf 119307817394313) (lf 128658296356966) (lf 119307817394313) (lf 119307817394313)) (lf 66524279136297) (lf 9150593986187708924056) (lf 3547567)) (node (lf 53328528793617) (lf 1441187618644951072) (lf 860261) (lf 86871082516496)) (node (lf 7046897705) (lf 128657491853515) (lf 7584161841) (lf 138549069316126))) (node (node (node (lf 936845490254913676) (lf 117661569302606) (lf 936845490254913676) (lf 936845490254913676)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3547567)) (node (lf 50031738707987) (lf 106115288703129) (lf 53332555817045) (lf 3408215)) (node (lf 88521357598865) (lf 1679561) (lf 127558852821158) (lf 95667712540696)) (node (lf 129204361732267) (lf 15906513101) (lf 1099011914909499570) (lf 11677491246)))) (node (node (node (node (lf 11342585993) (lf 12214640694) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 62128917192783) (lf 2039929)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 118211594469526) (lf 3309861)) (node (lf 121508719730843) (lf 68723839311931) (lf 123709890928797) (lf 3211625)) (node (lf 10773348927599370633250) (lf 1646665) (lf 129758144512170) (lf 102265050841116))) (node (node (node (lf 15944059559947) (lf 126456320278586) (lf 15944059559947) (lf 15944059559947)) (lf 11745444006) (lf 1008921229322158224) (lf 2072701)) (node (node (lf 14429905047) (lf 15435874405) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 123709622509769) (lf 3522871)) (node (lf 10738720922) (lf 139101174472877) (lf 15101272273) (lf 3506553)) (node (lf 127005875314855) (lf 15638012041) (lf 925775) (lf 105563719991326))) (node (node (node (lf 1187857) (lf 133053792796736) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 1744981) (lf 1843393)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 12765561280206010400794) (lf 3260741)) (node (lf 53328528777241) (lf 12953559217) (lf 1908965) (lf 105562780467216)) (node (lf 12416524455) (lf 6241755211) (lf 64329148424243) (lf 12885426211))) (node (node (node (lf 1812111379) (lf 15369617486) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 14832803989) (lf 3522833)) (node (lf 120409073885339) (lf 9150449853405299277976) (lf 68725718605909) (lf 3359067)) (node (lf 123705863954577) (lf 1876173) (lf 1908841) (lf 10201096216)) (node (lf 128654538801323) (lf 15906480269) (lf 66528306159669) (lf 123156980039726)))) (node (node (node (node (lf 92919001391241) (lf 12214730806) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 62128917192777) (lf 1693419988130136120)) (node (node (lf 47830836371475) (lf 128657491050586) (lf 47830836371475) (lf 47830836371475)) (lf 12685058197) (lf 53332287348809) (lf 3408169)) (node (lf 121508719730829) (lf 68723839311917) (lf 9298167940976811344076) (lf 3391859)) (node (lf 1482925) (lf 4899528713) (lf 68727060930667) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 63228026200147) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210772) (lf 917605) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 119311441666201) (lf 3506491)) (node (lf 18144022470681) (lf 9298023808194401697964) (lf 1013430876934635680) (lf 3375485)) (node (lf 15503581351) (lf 58829979639883) (lf 876591) (lf 119857371365406))) (node (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 864788446912544936) (lf 6241853525) (lf 3195139)) (node (node (lf 32437673631771) (lf 138554169589866) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 121510733439179) (lf 3211591)) (node (lf 35736342700049) (lf 12953460897) (lf 7047274567) (lf 126453501706256)) (node (lf 15637815465) (lf 7315628109) (lf 1666395090623021106) (lf 15704342563))) (node (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 133053390684339) (lf 48934106587159) (lf 3522841)) (node (lf 119859250954395) (lf 1414163272302936090) (lf 68725987057741) (lf 3539291)) (node (lf 106113677893777) (lf 47834058006599) (lf 108807456308923179341512744) (lf 123155503644696)) (node (lf 4094009387) (lf 5302214727) (lf 112434676543674628493180980) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb2476c44d0921 0x1d5a477c243049a 0x23be47787510482 0x23c62da85b710f1) (w 0xf1c479c3af06f5 0x102a47ac40f081a 0xea420548f78822 0x2b424a48f9881e)) (q (w 0xf1c1bd838511f7 0x23442dc87fc91fb 0x16d42e1880091ff 0x1a1a47fc8ff1203) (w 0x241636289038e92 0x15e44594907825e 0x12bc3c149099156 0x24363a486c49217))) (q (q (w 0x238c45784af0f0d 0x2446076812e921f 0x22943e6883f02a2 0x2456213840a9227) (w 0xd3c366c66f0d99 0x235448588aa922f 0xc2248cc5b51217 0x1a1c097891301ba)) (q (w 0x9341a786c50ce2 0x1e2c3b381510596 0x1cca48dc8230f9a 0x247e364891d8e6a) (w 0x243c00485751231 0x12542f0859511fa 0x156c24c83910922 0x1824320864f0c9a)))) (q (q (q (w 0x2486126834e9233 0x1f0421581490eba 0x20c2491c0b3081a 0xebc267492581da) (w 0x101c2f08491124f 0x1904327864d0b2a 0xb6c49149298c12 0x248e2ad83c706f6)) (q (w 0x2424495c5450ad9 0x193c457864d0aee 0x24b61d8840c9213 0x22bc49188f50929) (w 0x188c399866b0d92 0x1dfc16d85f31212 0x193432788b31232 0x2426494855b0c12))) (q (q (w 0xdea491c8f50921 0xf1c47e892f897e 0x156c49185e10b2a 0x1cba47ec6090c82) (w 0x156c47a49319206 0x24ce39a870891eb 0x24de29789358e66 0xb340a889398c3e)) (q (w 0x24ee471881f0f92 0x1f1249ec1510a5d 0x1c2449e893f8b6a 0x15e416d86229283) (w 0x186a311c7c50eda 0x3b441b49438af2 0xc244a18945913a 0x19c4343812f01ba))))) (q (q (q (q (w 0x188c0a8893d0e0a 0x246c4a0866b0e66 0xee4208842b1276 0x24400180b70166) (w 0x17cc2f288f5092a 0x242448c86450c9a 0xdec496856d0796 0x24a42ad8609078e)) (q (w 0x18242ad892311fa 0x1a1e48187048c47 0x248a47ac7490e5d 0x18242ad86230bc2) (w 0x1ae63a486b88c47 0x23f646884210ebd 0x24263e484210e9d 0x65c36c87030d2d))) (q (q (w 0x247c1a7491986da 0x16d4455491b8c3e 0xe443114923915e 0xe1c496856c8c47) (w 0x223c2da888b1253 0x16541e3837b0c46 0x24b62ad86090c82 0x1aba49dc5b51115)) (q (w 0xf2c27248f591ea 0x24b42a2893a9283 0x103a311c623111e 0x7642c3492d86fa) (w 0x15b420383b1128f 0x2526326838f0aea 0x233a4a5c391081d 0x22344a4894d8b6a)))) (q (q (q (w 0x252631188d90ab6 0x23ca4a7c44d09c9 0x254e206895187ca 0xf9420649558922) (w 0xec42b6894c92af 0xe444ab837b081a 0x2364304855b1292 0x103a4a4c623111a)) (q (w 0x151c2f0838f12aa 0x156c311888d1292 0x10ac1bd46238c12 0x65a4a6c4271293) (w 0x6dc34b81a303f6 0x207436c82bf0cca 0xb3416a857d06da 0x24446781cf0586))) (q (q (w 0x250c30f861b087a 0x1bb43998481090a 0x1c1438486710cd6 0x109c3b081650a5e) (w 0x10441d4837b07a6 0x219c3ef85f30ab6 0x102c1be84a11176 0x190c272889f081e)) (q (w 0x237446c860b0c12 0x188c32788ad0c9a 0x16d41c988ce839f 0x2c09c41fb91b2) (w 0x15cc0e0881c8c87 0x250c30f88cf059a 0x14bc384866b0e66 0x10ac1d8876102ca)))))) (q (q (q (q (q (w 0x103420883e506f6 0x7ec332c5f30ab6 0x128446c8609039e 0x193c456864d11ba) (w 0x199420741cf8c46 0x250c336873683f7 0xe4c24088cf0de6 0x12842f981fb06fa)) (q (w 0x237445681cf0876 0x1824327864d11b2 0xb3449c41cf8c46 0x1d7c40d81fb82ca) (w 0x207c0fd87628ccb 0x7ee25086650b6a 0x238c39bc5b511a9 0xb0449181fb12ab))) (q (q (w 0x102c2f18411084e 0x2c1bd83c70b2a 0x156c1c98389001a 0x1824327864d0be6) (w 0x19bc34749598c82 0x10341e389488d1f 0x7cc11b4949881e 0x25524aec1bb12b7)) (q (w 0x6ec15f495f8c9a 0x7ec3c380ab12c3 0x1ccc30f82c305b6 0x14bc384866b11fe) (w 0x17cc2da840d0822 0x23fa0fdc1650942 0x1e0c05582bf0376 0x1ccc30f82c305b6)))) (q (q (q (w 0x199429787090cd6 0x12842f981fb11fa 0x18244ac894902ca 0x104420641fb8ab6) (w 0x193c0fd89228ccb 0x1cce13c830683f7 0x7ec3b185b50ebd 0x188c4ac894912be)) (q (w 0x7ee2ad8609039e 0x15d40ec89290b0d 0x25640fd85450ada 0x188c0e7864d0ab6) (w 0x7ee120834e839f 0x188e45084f50f51 0x25261a785d10a5d 0x1ea24acc0a31221))) (q (q (w 0x7cc3da495f862a 0x16d441d49638f62 0x29409c4965906e 0x25a62da885092cf) (w 0x19440e7896b90aa 0x16541e3837b1252 0x19440e788530c82 0x25a2320c55b0c12)) (q (w 0x214c42a86410a8a 0x23420e7c651039e 0x103a320c5b30b76 0x78c15c492992a6) (w 0x1d724a9c1b70ae6 0x1e724b4c151029a 0x22143bd84f502ce 0x14bc29684a1095e))))) (q (q (q (q (w 0x6fc2b9496d827a 0x25c6216840c92df 0x1a9a4b9c1770271 0x65c13786910e76) (w 0x1a9e16682a684df 0x18524bac3170691 0xa4413d429d853a 0x25e635c86c492ef)) (q (w 0xc5c1a5897b85f6 0xf2c3d3497d82a2 0x15ba4bfc79f0f36 0xbbc0d14981837a) (w 0x1d043a187069307 0x261e0548138930b 0x1cfa4c4c2c301b5 0xba4068498b8ce2))) (q (q (w 0x263e386870a931b 0x264e29689918d96 0x14b2335c66b0d65 0x1d0c36346b38d0e) (w 0x265e1a689958e82 0x1c144ccc7490ded 0x267633686be9337 0x1a244cfc7430d75)) (q (w 0x26764ce86fc9343 0x101a4d1c9990e7d 0xbc44c149a5871e 0x24be25a892e9307) (w 0x1aba4d3c42506f5 0x247c30f46af8e92 0x26ae35786c49353 0x99417e49ad8556)))) (q (q (q (w 0x26c633686b4935f 0x1bc24d9c68d0556 0x26de34589b58e6a 0x1d2437649b9890a) (w 0x1a2a4dec72f1377 0x6f416049bf8cd6 0x270e287837a9383 0x205440884a11045)) (q (w 0x271e4dd8704938b 0x1a323a0c7430e81 0x243437649c98cda 0x212c16688b28ddb) (w 0x1c2c29649cb902a 0x193c412466d8cda 0x273e368836c939b 0x1eea466c8cd0345))) (q (q (w 0x21124e8c7c90b6e 0x275642a89d38b6e 0x19a60cb86690d31 0xd3234cc55b0bd5) (w 0x3e409d49d79322 0x276e0f9823093b3 0x1ac24eec1f30b31 0x180c2f549df933e)) (q (w 0x27862a285968c07 0x1be24f1c1bd0469 0x279e37789e58e86 0xe3c20649e989b2) (w 0x27b61c2840c93d7 0x27be3e485b30f8d 0x8da4f8c1bd0ae5 0x17043dd49f3837a))))))) (q (q (q (q (q (q (w 0x16f43e349f58f8a 0xc543d749f78f76 0xc543d249f9862e 0xc5441e49fb906e) (w 0xc8440349fd8f56 0x171442249ff8f26 0x15542ad85e89403 0x16ec2da88d89407)) (q (w 0xc8c1398306940b 0x28261f28438940f 0x282e206840f075e 0x283646c85bf1001) (w 0x28342dc85b30ffd 0x1fcc2508804941b 0x1fdc2df88ac941f 0x22d427d88969423))) (q (q (w 0xfbc2d84a138f42 0xdd421c4a158ab2 0xe4c2064a1786e2 0x1c8639a87209433) (w 0x1d2438e4a1b8d7a 0x103250fc6c5143b 0x59c09a4a218722 0x67c17a4a238152)) (q (w 0xe440074a258332 0x18f44ca834a944f 0x1c7c3a186b09453 0x1c764c5871c9457) (w 0xee2298c9350a61 0x1cbc310498b83c6 0xa4414c8308945b 0x1cc63a08730945f)))) (q (q (q (w 0xbf2518c1ed0465 0x196a519c34b12f2 0x43488a358e76 0x12bc30f4a37832e) (w 0x28ee2fa87cc9473 0x1f3a38fc7430e3d 0x196c0004a3b9476 0x5ac09b465b8cba)) (q (w 0x28f6005840c8cbb 0x188251fc5f50bb9 0x7e247ac2ab11ea 0xb343c54a418416) (w 0x25e417f4a438596 0x1fa416687ec948b 0x29261e2840e948f 0x28e2337c66f0d81))) (q (q (w 0xf2c4a546c185a2 0x12bc29886c09473 0x292e048813a8a63 0x1cfa2a4c5550a91) (w 0x5c43bf4a4d8d72 0x22cc15289cb05a2 0x29461e5840e949f 0x8da529c9350c41)) (q (w 0x295e0d28a5583ce 0x289a52cc1f30465 0x1eda0eec1d503ba 0x9ac2ef4a5b859a) (w 0x142e28589c294bb 0x1243ae49c389ca 0x84c1194a5f8f82 0x7541194a61841a))))) (q (q (q (q (w 0x299613582fc94c7 0x1b92533c25d00d1 0x17d444146e58e76 0x29ae1e584ea94d3) (w 0x15c2536c5770c41 0x8fc3b145718aee 0x18fa11fc8ef1002 0x14f42064a6f8b3e)) (q (w 0x29ce168885894e3 0xdea53ac0090275 0x125c24983850962 0x12dc1c2849494ef) (w 0x29ee22684ea94f3 0xdea53ec38f081d 0x141c2724a7f8a0e 0x2a0e18d87989503))) (q (q (w 0x24542c00d092d 0x2a26237837a950f 0x98a545c53d0271 0x12c424a4a8d833e) (w 0x12c425b837a951f 0x2a4e1c884969523 0x29fa54ac46906f5 0x1d0c3774a978a0a)) (q (w 0x129c30f46bb8d76 0x2a6e329884a9533 0x18fa214c429134d 0x1b42338c6710e7e) (w 0x1b461b68001146a 0x99e1338269146d 0xc32134c2790581 0xb2c3b749a784f2)))) (q (q (q (w 0x15542a34a358fd2 0x275e4eb852a8a8f 0x124a54ec4210a5d 0x24bc47d4a9f889a) (w 0x2a8e23a85e89543 0x101a552c44b09ce 0x14242734aa78796 0x2aae343852a9553)) (q (w 0x2ab627583e709cd 0x17c2557c099025d 0x15ac2a44ab184f2 0x2ad63a186889567) (w 0xef61de83c10da1 0x2ade1d883a90ae5 0x2abc55cc9a105fd 0x12e42494abb81be))) (q (q (w 0x2afe190834a957b 0x179614b85e50c21 0x1bda4d4c9a90695 0x14ba338c4d50ce2) (w 0x2b0e2428ac1938e 0x193440583171049 0x2ad437c4ac58caa 0x3b426d8911156b)) (q (w 0x110c21e86d0958f 0x17642c684dc9593 0x1c343a187230df2 0xdea565c68d0d12) (w 0x14ba263c4c70986 0x37c0974acd8d0e 0x12bc49b8620959f 0xe3c24b49378af2)))))) (q (q (q (q (q (w 0x2b4e27984da95a3 0x102a531ca63046d 0x266c2954ad58776 0xe4c2034ad789b2) (w 0x16542cd8211142a 0x238c2fa85d90a82 0x22bc327865311ca 0x28342dc88ff0776)) (q (w 0x1d0c39186f909ba 0x37434686890e1a 0x1764386872295b3 0x1c4c26e85430dfa) (w 0x198c20587030776 0x238c000842d0bea 0x21a445f876311ca 0x22bc32786530fc2))) (q (q (w 0x11042dc85bf0b86 0x124027809f01ba 0x110456c80dd025e 0x84450a840a95b3) (w 0x15041dd85950b36 0x1c8c37c85d909ba 0x2b2c38687430ffe 0x1a3606e868d0d12)) (q (w 0xb0c1a785cf0c39 0x1c8c2ee82650576 0x1d2438686c50e5e 0x34a565c6f70dfa) (w 0x14dc29e8089000e 0x102c20787930852 0x137426c83bb09f6 0x24405187e91596)))) (q (q (q (w 0x1a34557812f0ede 0x200440388050bea 0x1fec3fb864f0ca6 0x1a3606e844115b2) (w 0xf0c33386c30dcd 0x169c2ca4acb8002 0x4e256dc3c715b3 0x9e42f54add82de)) (q (w 0x2b86079813695bf 0x3d409b4ae382d2 0x161a573c16915cb 0x26c43794ae98c0a) (w 0x2bae4df82a89363 0x1bc637889330a55 0x4ba499cacd025d 0x2b3605189b99372))) (q (q (w 0x1dba576c4150a5d 0xcc43c94aef8296 0x13cc27a880715e3 0x6d417482be95e7) (w 0x1b6e36d836c95eb 0x34257bc0d50edd 0x342b74af9802a 0x2ba457ec56d15f7)) (q (w 0x17a430485b10332 0x1dba574c3750a8a 0x265431f4aff815e 0x2c0e32987f69603) (w 0x2afa379c70d0de5 0x4da582c70f0d9a 0x4da063c13b018e 0x1b3c35b4b07827a))))) (q (q (q (q (w 0x2c2609c87b08d6f 0x2c2e248800b0925 0x283a586c1870a7d 0x1d1431f4b0f8c9a) (w 0xbf2385c70b0e1a 0x5d409c4b118636 0x2c5618281f49627 0x2ba258bc5b71001)) (q (w 0xafa574c8ff0ff6 0xaea58cc00d0016 0x2c7615c8b1b8012 0x185458fc58315f9) (w 0x17a42f882970346 0x169c2d588ff0a8a 0x2ba63fd8ae906f6 0x102a590c99b0a59))) (q (q (w 0x28c0974b2387de 0x2c9e0c3876e964b 0x1ca2594c3bb0ce1 0x17fc36c8b2b8e06) (w 0x76c15f4b2d86da 0x1c244da8482965f 0x2cce00582c09663 0x58c3d889870edd)) (q (w 0x68a59ac13d02a2 0x11ac303837b0b56 0x2ce60db856e966f 0x1fec58fcb1f166d) (w 0x2cde47f854515d2 0x269459dc5b70fe1 0xdec22783e907de 0x2ba447f87fb167b)))) (q (q (q (w 0x17f459586e0967f 0x105c20f828d0706 0x1bbc29486390902 0x1d243a187050e7e) (w 0x135433886f70df2 0x1fcc108859b0776 0xdd422b84490b62 0x1fbc26884f3167e)) (q (w 0x16742ea87fb0ff2 0x15142ae8ae90876 0x18dc30b880111fe 0x166c58a84e88dc3) (w 0xdec1f483f30b56 0x1fd437cc5450896 0x151459b86e10bd6 0x2ba4326880711fe))) (q (q (w 0xdb2370cb030ff6 0x2cf447f46d58daa 0x2c5657487fb09a2 0x41409e81290f25) (w 0xdb420e83e30a5a 0x17f4393871b0dae 0x1c1439f8639051a 0x19c437b87490dd2)) (q (w 0x127c2cd83bb09aa 0x1fcc108821b043a 0x112423684690b62 0x13cc58a837508ae) (w 0x16742ea87f90fde 0x200447f85450876 0x193440386e10c2e 0x41658187fb15d2)))))))) (q (q (q (q (q (q (q (w 0x1fd437c8b1f0bd5 0x151457487fb020a 0xe4c2b6410591fe 0xe4c2ba43e38b0e) (w 0xf8e1f181b908af 0x414338c8011676 0x4163fd88ff0a8a 0x1b862b689470ae9)) (q (w 0x1ec2374c41115a9 0xf1c20546f995de 0x251e1bd84290e93 0x2a02574c0dd09b5) (w 0x3b426d4a818792 0x12144e3852895df 0x1b6636c836c9607 0x185258ac3c909c9))) (q (q (w 0x2c7e2f485f1052e 0xd2a595c6510fd9 0x186a59bc2db02aa 0x2bc43f54b3d926a) (w 0x1bf2578c0ed01c2 0x243437b46fd8e1a 0x243605182a88def 0x1652582cb050a55)) (q (w 0x37409d4b3f879a 0x291c16d8afe9683 0x247c1a54aff8fda 0x20025a2c6211687) (w 0x1fec3384b479676 0x2d261c784908ce3 0x15142f486050ce1 0x293431e467191fe)))) (q (q (q (w 0xdec1e38b469697 0x15142ca87fb0ce2 0x1842338c10511fe 0x156c30946118ab6) (w 0xa762ad829c8c27 0x161230ac55b0c29 0x155c2c345858aae 0x16c62ac85b08b0f)) (q (w 0x16ba2d6c5590b59 0xd1411f45af8ab2 0x17962ad85e4847f 0x15fa0f5c19103d5) (w 0x154c2ff457f8a9e 0xf0e1b283c28bff 0x17f2300c5530c01 0x64c13845fd8aa6))) (q (q (w 0x9b60c9826c84e3 0x6b22d2c5510b49 0xd8c1c141ad831e 0x6560ca85428707) (w 0x9ba2a1c0ab15e9 0xd94565426f8326 0xef61b283bc9597 0x2564c3671591)) (q (w 0x199c00046638cc6 0x197e32f80008ccf 0x65a000c6610001 0x1a4c0cb46618d22) (w 0x1a4e34a81968d23 0x74a0cbc697032d 0x1b4c1b641d38d3e 0xdb636b836c8d2b))))) (q (q (q (q (w 0x19ea340c7430d01 0x1c3433e467b8e6a 0x1a0e38686828cfb 0x19fa33bc6cf0ced) (w 0x1b3c342467f8d9e 0x1a5e39d87108d0b 0x1a6a34fc73b0db9 0x1cf4354469b8e76)) (q (w 0x197e39e865e8d53 0x1a52348c73d0d21 0x1cb400046958e7a 0x1a4e39686928003) (w 0xdb2367c72d0da9 0x1c0c331436d8e36 0x1b4e38186d88cc7 0x1ab2351c6c30d45))) (q (q (w 0x1b0c33346ad8d86 0x15341b481948ccf 0x152e2aa854a832b 0x2aea2f2c46b0bc9) (w 0x127436946c3827e 0x1b56240849d894a 0x1b8236bc37d080d 0x112c1e683930ca6)) (q (w 0xe5422746d986f6 0xf2432986e10dbb 0x19c43fd86d906ea 0x23fc08285450b2a) (w 0x1c0e0718b108db3 0x1dbc3d880ed155d 0x1c3609e817d02da 0x2afa388c3150695)))) (q (q (q (w 0xb6c1a7471b85b6 0x1cd6366834c8e5b 0x120a355c6630d55 0x102a39dc61f137a) (w 0x3cc092473d878a 0x2a8e2348aa28e87 0x2aee2f5846b0be1 0x2afe47789ff0699)) (q (w 0x136a36cc6d91419 0x13ec071863f1346 0xdf437049a38636 0x2c460e082be95eb) (w 0x4e25a6c6670e29 0x27ac3f84b4f8166 0xd3c48f862096a3 0x2d4e21d85ec923f))) (q (q (w 0x2d562bb81a50ae5 0x139a5abc2390e69 0x2d6624180dd0876 0x3525adc395092d) (w 0x279c2414b5d814e 0x1104253809909b2 0xdf4048848696bf 0x15043d886e1026a)) (q (w 0x13642ec80dd01c2 0x2cea5b0c7fb0882 0x28745b087f31692 0x18f439f89bb1332) (w 0x195c29a87ed13fe 0x20142fa879309da 0x200440386d91006 0x1fd428b846908de)))))) (q (q (q (q (q (w 0x1fec1bd85150a0a 0x26c39d451591fe 0x145632985148a6b 0x26ec4cc8a1d16c1) (w 0x175c26c473b8e7e 0xd3a59dc63d0e06 0xb6c04c84830dda 0x1fb43b787b1094e)) (q (w 0x60c0be816d11de 0x1b52376c13d0302 0x654370871306fa 0x3845af46d58a82) (w 0x5dc0c387b10ede 0xc8439d863c96bf 0x1cee40285f509f6 0x200439d85b50ff9))) (q (q (w 0xdf4243473b8fda 0x26ec5b1c40f16c3 0x291c051834f0d8a 0x4925b2c7ed0fd2) (w 0xb6c187876f0112 0x16525b3c34f069a 0x18e41dd85410b3a 0x28743a084d50bb2)) (q (w 0x2da636286c71332 0x1a360a6868d16cd 0x2d9c18b80f30fd5 0x2d745234b67869a) (w 0x2b843f589750586 0x2d9c0af876f0112 0x1fb4291868d0f62 0x10b43a8864f100e)))) (q (q (q (w 0x23fa346c6570a7e 0x13e42ec85b50daa 0x1b145b489bb143a 0x23bc39d87930d1a) (w 0x1fe429f8b47085a 0x14543fd837b0fde 0x195c22085891002 0x200c32788070bea)) (q (w 0xd32346c8050db2 0x13ec5af8b6911de 0x4f4376879313fe 0x1fb440385f50d1a) (w 0x201422086570c9e 0x1a3640086d91006 0x13ec19089970c79 0x1cee0ac86d58bea))) (q (q (w 0x166c4cbc2110b61 0x15245aec59515c3 0x2d7e2488b49080a 0xb0c57f82db15ed) (w 0x1d0c3d84af78fda 0x25d40a6830f0fd6 0x1b823a1c34f0692 0x176447f8541071e)) (q (w 0x2bdc3a186c5143a 0x1e4c5af843b08da 0x10b43a888ef0e76 0x1fec1bd853f168e) (w 0x1a343f988010a2a 0x201c2fa86570fda 0x201436c88030c9e 0x1b3438d876e8e87))))) (q (q (q (q (w 0x18f44778747030e 0x1fb427d83210daa 0x23fa38dc13d0bea 0x1d0c29e8b4713d6) (w 0x1a36506868d0fe6 0xd3a3a1c09b0905 0x10b43a888ef02be 0x16dc39c87f10d9a)) (q (w 0x1fb416d85f50c3e 0x24404c8b0895ef 0x187c39789bb0906 0x1fb440382db0bea) (w 0x126440286570c9e 0x1fcc22084c30ede 0x1fec1bd868d0962 0x14d2261c6d91006))) (q (q (w 0x14ec261453585a2 0x1b4c38c44c38d1a 0x1a3610485a58b4a 0x1c6634887170afd) (w 0x1762584cb4d0329 0xf2c27445638ac6 0x2d7e0588138969b 0x12025b3c0471611)) (q (w 0x2504506492d925a 0x2dae05580d496d3 0x17742ec807b16cd 0x1b144818a1d025e) (w 0x2d945b582c3069e 0x1fb440187d10fde 0x103a03dc0dd0ea2 0x2a2e5458b658016)))) (q (q (q (w 0x16cc03d4b6789c6 0x1ec40a685b500f7 0x17d43f684e316ce 0x1b64401864f100e) (w 0x14fc21688ef0ea2 0x11b421d86570a2a 0x129c3b787fb06f6 0x2db61e58a0c96d7)) (q (w 0x5342ae807b0edd 0x2dac3d888ff15ee 0x11b45b684e916ce 0x1d444778b690876) (w 0x1fec1bd8b47085a 0x17d432b87ed1002 0x1b64401864f100e 0x1fd428a853f100a))) (q (q (w 0x111c585407b8986 0x2d9e271840a95ef 0x2da45b38b6d09d1 0x14f458b87f116d7) (w 0xdec57b87f300f6 0x130c3fa85150ff6 0x2bde0a38aae80f7 0x1ec2338b69168d)) (q (w 0x1fec1bd84c30fea 0x1d0431d407b8a2a 0x14561e58b5c8987 0x2cee27d80e31675) (w 0x136203dc65300f5 0x1dba5a3c0e109f6 0x5f43f688ef0e5a 0x2d760c0813d0306))))))) (q (q (q (q (q (q (w 0x4a25b4c7210df5 0x13dc3694b6d811a 0x1fec0d144f78e26 0x2dc60ae89d696df) (w 0xb0c13282bb148d 0x146c28e837a96e7 0x147621d84d48a37 0x10ec2ca83bb09a9)) (q (w 0x12425bac6710a8a 0xe2c2b64b7788a6 0x23ee1ca88fa96f3 0x2c7a5bdcb350fd9) (w 0x15142ca4b7d8a8a 0x2e063288b7a96ff 0x2e0e30484490bd1 0x19c25c2c60b0bd5))) (q (q (w 0x2e1e3fd837b0896 0x1be25c4c3eb00d5 0x2d6a37cc0b3015a 0x11345854b8b816e) (w 0xfd61fa806a971b 0x19c25c7c9850a55 0x2e463fd8b7d06e2 0x16c25c9c69d0359)) (q (w 0x166c082821106de 0x15ba5cac54516fe 0x15ca5cbc575075a 0x2cc42954a6d94da) (w 0x2dc618a8b709663 0x15145bf83e7167d 0x2e6e1ca84949733 0xc34185829304f9)))) (q (q (q (w 0x1ace359812e973b 0x9e43f482d10551 0x9dc2f54b9f84ca 0x1144540460b8c16) (w 0xeec28e4ba186ea 0x1fb228ecb951722 0x27fc59b4abf957e 0xc3c31e4b378f26)) (q (w 0x1fb40ac8abe9723 0x2c9a55fc7510f26 0x2afe3f68abf166e 0x2afa593c1f10b61) (w 0x137c5be4abf96ba 0x165226fc7fb172a 0xc2a593c59b164e 0x176259bc32503e2))) (q (q (w 0xe2c5bb4ba38a82 0x9e415c4ba586e2 0x1444286837a974f 0x166c1f989968a1b) (w 0x1a840f549978b2a 0x2cc5cd46938d26 0x2ea605984948d43 0x14b25d5c169026d)) (q (w 0x140418d870b8e16 0x2ebe5d58792975b 0xb0415f829104fd 0x2ece05881c11763) (w 0xdea4a8c46712a1 0x7d25dac4bd0966 0x2ede2ca859b0b56 0x2de25dcc5810ad9))))) (q (q (q (q (w 0x2dc5cd4b798b02 0x1324262837a9777 0x2efe04c8932977b 0x23ce23783ed11e5) (w 0xd2a5e0c45109c9 0xc5c1a64bc3862e 0x2b661e48ad8978b 0x2b0a13ec27d060d)) (q (w 0x2f125e3c14b0132 0x3625e4c7ed11de 0xdd403d4bcb803e 0x15a415f4bcd86e2) (w 0x2f3e18b89d68ad3 0xaec0db827316dd 0x2dbe0f880b7057e 0x15a25e8c13d00d5))) (q (q (w 0x7c418345698c66 0x58c5e74bd384f2 0x2f5e04b812e97ab 0x2f661f983e909c9) (w 0xdea588c0ab1621 0x9e41844bdb87da 0x181c13b85ec97bb 0x2f8601e806897bf)) (q (w 0x2de25f1c44f0bd1 0x4b426c4b798a8a 0x1b5e1dd86d6825b 0x1ec259dc31b1675) (w 0x37407680e3175e 0x120436b84d4975f 0x2f0236bc9bb1332 0x2f9628a899706ea)))) (q (q (q (w 0x2f025f3c3cb0815 0x2fa6479894108ce 0x1324262874906f5 0xe3c2b644c98ede) (w 0x2fae23389408e93 0xd3c3f58b6f1469 0xfbc4778bc90b32 0xf1c3668407084e)) (q (w 0x23fc506870f071e 0x2ed42608b350a56 0x126458b87f10ff6 0x1322477c7ed1002) (w 0x1b5c382852b02c6 0xe0a264c4990ff6 0x199c56586e306d6 0x135426c803300f2))) (q (q (w 0x2664019c4830902 0x104429487051376 0x16cc2da8a0d0992 0x1fbc47787f30882) (w 0x126458b87f10fa2 0x1e640187ed1002 0x2ed41e28a7d11fd 0xdae58b87f10ff6)) (q (w 0x28341e58be90815 0x201c03c87f506d6 0x1fec32686550c62 0x1e63fb8b170fe2) (w 0x1a921b5c21103e9 0x2c82127c24f0d22 0x103c1dd84d50df2 0x2d241c7843b092a)))))) (q (q (q (q (q (w 0xf0a264c4110fee 0x1652318c9cf0dca 0xa1c30046918a92 0x1c4c0ca85d90bbe) (w 0xdb61b686d30e4e 0x11d623a846b1281 0x27aa352c4a30e85 0x1fc447f87f50992)) (q (w 0x1fc203cc079162e 0x103a264cb171432 0x1b963f886e38726 0x1d4437cc0a515b9) (w 0x5440b2876f0f62 0x2794383852d02c6 0x110437283bb09aa 0x1fb458b84c90822))) (q (q (w 0x1e43f988ff0caa 0x1e640187f70fea 0x2834372c3cb14f9 0x1c9e58b87f111fe) (w 0x15223a1c3cb17c9 0x28341e587430dc6 0x193403c872711df 0x13a203ccb170fe2)) (q (w 0x2c5c5a847278a1a 0x2cd61c18480946b 0x17d430d85c70c71 0xce220803296a3) (w 0x2dbe1b8838516ed 0x2f261dd855d0d21 0x2d425f2c46f17d5 0x1c1c3848741123a)))) (q (q (q (w 0x10ec4964be98a52 0x2b43b7492d9282 0x2fae24c84af092a 0x2fb631085cf069d) (w 0x1fb421d8ad115fe 0x24743288b8109aa 0x1c2440386cd1332 0x14a45f4870f0e0a)) (q (w 0x104453e83bb17d6 0x2c5c3f8838f146a 0x1fd403c88050fee 0x1b9447f88011006) (w 0x2bfe47f8b170fe2 0xf2c4a08b6709d1 0x26164c2863c96cf 0x142a496c3cb1259))) (q (q (w 0x2fa4403892d11f2 0xcc3fa83cb0ff6 0x14a438289bb1332 0x1f442c4855d0822) (w 0x200458b87f10fde 0x23fc3f988030992 0x20143fb8aff141e 0x17d431e407980f2)) (q (w 0x1f461d886e08993 0x283249ac9350a55 0x92c334407980f2 0xf2c47b4aff848e) (w 0x18e4398861a9703 0x17d45f485c90b9a 0x2fa62eb82a88e63 0x135236bc4410dad))))) (q (q (q (q (w 0x162422080331792 0x2dea5e4c9991376 0xe1c4954b7b8caa 0x135421d86710b02) (w 0x2e541dd83cb0fea 0x2c5c3f888ff17df 0x2fc6382899900f2 0x14a42088a1911fd)) (q (w 0x2c5c3f887f717e2 0x2fce20889ea97e3 0x17f636987290bf9 0x1ca64028bf11419) (w 0x4141bd83c716fd 0x15143fd8b791706 0x2fd61f38a8897e3 0x1ca6402864d0e51))) (q (q (w 0x151449587d11469 0x1fc43e8c38f0ff6 0x185c51aca0d162e 0x2f8a5fbc0790e52) (w 0x17241b886390be6 0x1cfc1c985290dc2 0x15144f289990e0e 0x1fc440087fb0a3a)) (q (w 0x283440384d1162e 0x2fee1e58b9497f3 0x2fe43fa8bfd941a 0x185c58b87f117ee) (w 0x23fc3fb80790e52 0xdc457a848097f3 0x73c2f48be30876 0x1fc43fd87051376)))) (q (q (q (w 0x134430b87f3162e 0xf8a57ac5450b12 0xf8e2a287fb06e2 0x14a45ffc4111431) (w 0x283458b87f115ea 0x24ac1d8840695eb 0xf2c56c8b87070e 0x15dc2b94b878a8a)) (q (w 0x2d565aa86209803 0x1fd45c3cb871419 0x2c5c3f88bf715ea 0x1e45fc87290fee) (w 0x2fbc506472991fe 0x1fc440287051332 0x2dec2964af5962e 0xa9a5bdc9eb0822))) (q (q (w 0x143f480d70586 0x99435b81c10012 0x2dd42368abb0dfe 0x694338810506f6) (w 0xe4c49585750b02 0x2e545fd83c70fea 0x128c3b78a0d0a8a 0x1fec57a8b7b0fe6)) (q (w 0x201424c8b170fe2 0xa3423085fc820b 0x17f630285e8851b 0xa3631f828d0c71) (w 0x1e43fb810511fd 0x416402864d0e52 0x23fc30b8a35141d 0x4143fb80790e52))))))))) (q (q (q (q (q (q (q (q (w 0x4161e3891480f3 0x101a338c5f31721 0x245c3874729878e 0x28d62dd87fe922b) (w 0x1fa41688b550555 0x24448887b1016a 0x9ea57ac38f15a2 0xf9c54a4b558526)) (q (w 0x26ec4cc8032952b 0x17b2019c52b0e0a 0x23fa338c3090ce2 0x18fa28ec9990a3a) (w 0x2f243824b758b92 0x9942ef4b7b8a56 0x2e7c48887ea9723 0x12842974b958132))) (q (q (w 0x2f261be8664973f 0x1e42798a390fe9 0x283458b87f10fee 0x2c5c3f888ef100e) (w 0x1fdc03c84f30fea 0x26ec4964bef900e 0x10443fb852f0e0a 0x1fc403c84ed16ce)) (q (w 0x1994499492d962e 0x2fe60e0845697ef 0x2fee0e083930ae5 0x1fc251ac92d1469) (w 0x13cc3fa8b1717fa 0x23fc03c87f7100e 0x119c2294bef97de 0x192c57987ea97fb)))) (q (q (q (w 0x119c238858f15ea 0x1fec1d789290dc2 0x1c3c35b868f09da 0x103c4028709123a) (w 0x2bc43254af3871e 0x244235858f025e 0x12545858b770dc2 0x2a843b78af316de)) (q (w 0x27ac3fd840f078e 0xe3c387868f0c9a 0x1fdc3fa807909da 0x2bc658b87f117de) (w 0x2b445cd8467124d 0x103c1e380b31542 0x27ac3268af10f62 0x2c5c3f8838f0ff6))) (q (q (w 0x14ba578c7f317de 0x1fc43f98af117e6 0x23fc50687f7162e 0x19345f5880495e3) (w 0x1fc447f87f7071e 0x2fbc3f98af1162e 0x15b41d986e095e3 0x9b45d7875095e7)) (q (w 0x2a7416a82cd00fa 0x1c244a484dd0bbe 0x26d436689e50e3e 0x65459a86f50dde) (w 0x273c35686970d3e 0x2c5c3f787f90db6 0x2445b9426d8882 0x247424185df0c42))))) (q (q (q (q (w 0x1c1438489bb143a 0x15f4370852f0a82 0x1fb41368397083e 0x13bc27887fb0ca2) (w 0xeec400855d0b12 0x1fc4203864d100a 0x1fd45788441162e 0x1fdc03c8bef1006)) (q (w 0x252659e852e8d5b 0x2cd257ac64d17dd 0xaea34fc9cf0d3e 0x1b8452385411722) (w 0x15f431082c30ca2 0x2bd4402869f072e 0x287448e84830122 0x14bc38287091376))) (q (q (w 0x1fe43fd86ad0822 0x13bc2788bef0fde 0x2bc422087f700f2 0x157458b87f51006) (w 0x9b43f643979002 0xdb420583bb0ca2 0x1c242978411083e 0x120437789b50e3e)) (q (w 0x1fbc3fc839706fa 0x1e427784f10c6e 0x200c57884410fee 0x2c5c3f885890fea) (w 0x9b6400855d17de 0x23fa1b6c6f30e45 0x283a136ca0d04da 0x2bc423e826d15ea)))) (q (q (q (w 0x1b943f8426d8fee 0x29241bd4397962e 0xe3c3fd8a87088e 0x1d242ba89eb0762) (w 0x9b41c783970a96 0x24b21cbcb170fe2 0x2fbc13687f7161e 0x2ee2136c3970fe6)) (q (w 0x9b45064397870e 0xfbc1bd426d91fe 0x28345f887d08d3f 0x2fbc1368b170fe2) (w 0x73c1f18be28d5b 0x283432685890a8a 0x9b458b87f10d5a 0x1ec21f1c8ff17de))) (q (q (w 0x2b4404880b317ee 0x1b02356c0dd071e 0x1ec43f4812f1262 0x125c0598091016e) (w 0x17a426785f3070a 0x1dbc35685471706 0x20141e280dd125e 0x193427284e71282)) (q (w 0x1fec5c6844d0932 0x9b403c84ed0fee 0x2c5c3f883e317de 0x9b45c38bee80f3) (w 0x9b658b87f107c6 0xf8a272c3890819 0x1fcc13687fd146a 0x2fbc03c8b0f00f2)))))) (q (q (q (q (q (w 0x27ac3f940798fee 0xf8e220848284db 0x5443b786f90f61 0x2fbc32887ed02c6) (w 0x2caa356c7f700f2 0x2fbc356875102ca 0x120203cc7f700f2 0xf1c50646ad8882)) (q (w 0x102c1d5807b0dcb 0x1fc45e6842912e2 0x1f4603c87fb162e 0x14fa3fbc5f51351) (w 0x1fec5e684290fa2 0x1e458b87f10302 0x25c41c388fe8fa3 0x1ec03c8b170fe2))) (q (q (w 0x1f4603c87d10a32 0x10a454886e51349 0x1fec58b87f1179a 0xf1c2a547fd80f2) (w 0x24b61b786e1080e 0x2d440ca857d09ed 0x1cbc2ec85b30c36 0x1bbc4dd871f0e82)) (q (w 0xf4c496837d0d5a 0x11042ae85f50baa 0x57c16d891a87a7 0x1fcc1e984c70ede) (w 0x1fe424c88ff0ffa 0x1fc45e684290fde 0x195c3f687fb162e 0x194c40285f51002)))) (q (q (q (w 0x10a420643d380f2 0x2c5c3f88079179a 0x13de47f83870ff6 0xf4c29f851900f6) (w 0x2c5c3f88bcd0852 0x1fb411f87510ff6 0x8fe3fa80790cae 0x8fc40184f70db1)) (q (w 0x1e43e88b170fe2 0x129c136423f900e 0x10a42fa861f11fe 0x1fec58b87f1179a) (w 0x1fb4329880505b6 0x19c2136c0790cae 0x10ec3f580dd09a6 0x1bb43868af7172a))) (q (q (w 0x200c36c89ed0fe6 0x1abc3a0891d04da 0x1b1436386c91206 0x5f45ae87b10ede) (w 0x1fd411f813d02da 0x2c5c3f88bcd0852 0x1f443a888070ff6 0x1e432988051002)) (q (w 0x8fc2848b6a847f 0x1fc403c8bcd0852 0xbfa11fc7fb162e 0x1b5c3f9426d933a) (w 0x2f3421484990ffa 0x23fc3fd8b170fe2 0x2e8c4cb43d380f2 0x14843f983e70882))))) (q (q (q (q (w 0x23fc1e9853f13d6 0x18f4506873f143a 0x10a43fa84fb0e36 0x1fec58b87f1179a) (w 0x1fb44ff88010f26 0x20142fa823f0cae 0xf4e40380790ca6 0x265c03d83870a91)) (q (w 0x2d9c1e58507080e 0x10a42ea83d3141a 0x2c5c3f88079179a 0x137c47f407b8ff6) (w 0x23fc4958a0c87a7 0x200c36c83b30756 0x1ffa203c07900f6 0x1d0431f859f0a3a))) (q (q (w 0x14fc55f86c50d8e 0x10a43fa852109f6 0x1fec58b87f1179a 0x1b641b78793100e) (w 0x2014400807b1006 0x195c3f689ff0ca6 0x8fe203823f00f2 0x2f3421483d316cd)) (q (w 0x1e411f86530ff6 0x2c5c3f8807b1006 0xe14248407b941a 0xf4e13282b8847f) (w 0x1e603c864f00f5 0x1ee1d981df0b0d 0x1362203c3eb0085 0x1514370449181c6)))) (q (q (q (w 0x50c09b87b289a7 0x2cc09d44df827a 0x14045ba852c89ef 0x2d3440e4507902a) (w 0x16cc40984ed101e 0x17d436a863d0b6e 0x263c28386531046 0xd3436386cb0e82)) (q (w 0x137e19084df103e 0x206c283c3cb0dc5 0x14762db85b5101e 0x15f63b889670f65) (w 0x1b5609e81550286 0x203c36bc5b7103d 0x1b861c884948db3 0x16cc28ec51d1039))) (q (q (w 0x14b427a88130ddb 0x2054365898f0842 0x5cc0b7881f0ea6 0x16d440d470d869a) (w 0x10343a8c3930e37 0x256c40447d1903e 0x1fa440e8315037e 0x16e42d9834d1036)) (q (w 0x1c6a3f5c6d50b6a 0x9043f48235037e 0x1c3c36687eb0472 0x1fa23f5c6d50a5e) (w 0x1fc611c8241046a 0x20223fac417103d 0x1fa23fcc30f0616 0x1fee11c82410466))))))) (q (q (q (q (q (q (w 0x207a3fec4f3179d 0x207a3ffc81d0b66 0x207a400c81b0b6a 0x13cc4eb48058b72) (w 0x201e3268ac5104a 0x15f248dc7f5101d 0x15f609e815102c6 0x16742cf85991039)) (q (w 0xd345e287f8925b 0x24c625d84948ff3 0x204a121c243103d 0x27b627684f309d2) (w 0x275a4ffc5011609 0x2712507c3210a02 0x207251ac64d0c9e 0xb6c4114a4783e6))) (q (q (w 0x275c120881e9493 0x1e5440583210a02 0xc3255fc16902ea 0x19344124ac583e6) (w 0x264c5e24af19046 0x3d4409499389e6 0x2411a4af58f2a 0x8e412187e9160b)) (q (w 0x2c3e2dc87e88487 0x4a58bc5450b35 0x7441ec86950ce6 0x14bc29583a308ba) (w 0x120c310861f0182 0x26ec48e867b131e 0xd3c36286c90d96 0x205c406882305b6)))) (q (q (q (w 0x4e40884a302c6 0x15d20e8c5b7101d 0x207420786738b26 0x16d42d9880f1036) (w 0x1fa411b881f0b6e 0x1a560058009100a 0x203a595c2590469 0x2cd61dd83bf081e)) (q (w 0x2cf62078427079d 0x273440a4b4d881a 0x202a4e6c4f509f6 0x207a5a8c81f0fe2) (w 0xc6c31f47f18fe2 0xbfc0f3823296bb 0x19bc40f82410fd2 0x202418a823901ba))) (q (q (w 0x5d440581690f2a 0x2d9e3a986950272 0x14b4257850115e1 0x1f444074af18a5e) (w 0x1f4657884110fea 0x25cc40a816f0ee2 0x4e40b48795027a 0x2d9c38787530d2a)) (q (w 0x119c49447f581f2 0x2d9e5498391092a 0x207c1208a590fd1 0x1fc25a6c239169a) (w 0x5d44058b4d001a 0x5d45a847f18272 0x207459a84da969b 0x8cc38281f31332))))) (q (q (q (q (w 0x90420b87e915e2 0x1fc4407800d103e 0x202c09e80dd01fe 0x8e40b7877102ea) (w 0x2d340b48795139a 0x25cc40a87f51026 0x1fc63a986950272 0x105c26c899b15e1)) (q (w 0x124c40f880f0876 0x1264251881116ce 0x5bc3b880dd1032 0x273409e8973102a) (w 0x1a5409c81690f2a 0x291c49647f58ea6 0x2afc31f87e90b3e 0x193440f88250642))) (q (q (w 0x136c1dd872d1046 0x1c1c36689990e82 0x1fd4295870f0e0a 0x37426889cd01fe) (w 0x5a43ca816f0ee2 0x20540ba880b0fe2 0x4e409e875312e6 0x263c3e844d18d2a)) (q (w 0x202418a834d0d96 0x1dc4268881301f2 0x1fc40b4879502de 0x25cc40a81751016) (w 0x1a5409c813d0ea6 0x1a56210881e89a3 0x170440d472d8a5a 0x20645b38b9b101e)))) (q (q (q (w 0xa42d08ac88fa3 0x2b4c31f84d90216 0x1a144cc87410642 0x1cb438787050e0e) (w 0x2022014c8170fa6 0xa44c9879501e6 0x127c412881f049a 0x1a543e88811146a)) (q (w 0x4c426880dd0932 0x924143826e8053 0x2f5431e82fd048a 0xb6c490426f862e) (w 0x20943268823103e 0x2b5c221844104de 0x3cc0b388090ee2 0x1b3426880dd102e))) (q (q (w 0x1c1c3a0870f0cde 0x1faa137c0290a56 0x1e54268881f0842 0x9be014881104de) (w 0x2b5c40d843b16b5 0x9bc5b3880f0b82 0x4c406e88190052 0x9be48a8a9c8053)) (q (w 0x207c25782db049a 0x59c32687711046 0x13d42798795104a 0x207a014c4d10052) (w 0x63418a870d049a 0x3e407a88090f2a 0x134402b80291026 0x2022014c3450a46)))))) (q (q (q (q (q (w 0x2b9407c879516e2 0x168626881390486 0xb5c0428039032d 0x16406080bd05a6) (w 0x198c32d80110cf2 0x203c20c83c1077a 0x110c21e83bb081e 0x16844098ad709b6)) (q (w 0x1c1433b867f1332 0x1f4c406852b0e1e 0x90c04880dd102e 0x2044251800b09a2) (w 0x4e405287710166 0xb6c13740118052 0x20943268823103e 0x128c268824309e6))) (q (q (w 0x2943b880b31022 0x4600880290272 0x1b2c40f898f1539 0x1e544048315069a) (w 0x444098ae501f2 0x29440887710946 0xa409c82430166 0x13cc57a401189a2)) (q (w 0x167c28e40298a02 0x3d44048795175a 0x1084328882501f2 0x1344008880b103e) (w 0x2df45bd882080b3 0x10e41f78811138a 0x102c47c8a7d142e 0x16dc2da880f1036)))) (q (q (q (w 0x203440c85b3103a 0x195429180570fa6 0x136421d84db0776 0x266406e80591026) (w 0x207c210852d0e0a 0x1944412802909a2 0x207a008c0111016 0xc142f640298dda)) (q (w 0xeec21d85f3125a 0x136c26c863d0c7e 0x1b1c41089990e82 0x3741a6873b0d8a) (w 0x3fc19089cd049a 0x209432988230206 0x202c268881f0c9e 0x204c00888150cae))) (q (q (w 0x29543f440298052 0x1b1435c85b905fe 0x20240048bc5062e 0x1e540b680f30272) (w 0x193c41280dd0052 0x202c268881f049a 0x4600888150cae 0x2052014cb011789)) (q (w 0x58440580598cae 0x2943b8408582be 0x4409e8139010a 0x8d4587401189a2) (w 0x4ec1af881f0012 0x1c6a042c011026e 0x82c13181df0ae6 0x2145878237046a))))) (q (q (q (q (w 0x4409d800b0012 0x246a02bc81f00ae 0x4ec0058411081a 0x9dc0d140bd8022) (w 0x7b412b843b0ce2 0x202411b82350906 0x14045e287e91042 0x24440c8abf09be)) (q (w 0x245a680851016 0x15c3a981690f2a 0x1c144dd870f0d9a 0x2f429787070e82) (w 0x4f405287710946 0x4ec0598811026e 0x193400940bd8022 0x1d4c5a680bd104a))) (q (q (w 0x202c09b809100ae 0x1dc40598009010a 0x4e008813b014a 0x15e40f840d03a1) (w 0x2c00988150a7a 0x4600881370276 0x203a009c3cb1025 0x3a4333408580a6)) (q (w 0xc741a540bd81ca 0xa2431e424385aa 0x1982137c31d0696 0x2f12144c23b047a) (w 0x27b216ac317148a 0x1b42009c4f30026 0x135407580e708b2 0x1f4c40686fd09b6)))) (q (q (q (w 0x107c00887b3102e 0x7cc58742d7883a 0x2f143fc8809063b 0xb5e2be82d70d96) (w 0x20241dec31d0615 0x15f44eb8807061e 0xd1431b85230cb2 0x1b3418e87f88783)) (q (w 0x14b44c9870f1012 0x207c2be83c105ae 0xf2c40983bb0026 0x7241038a368027) (w 0xc2c187834b0c7e 0x9bc40b87d3101a 0x1c3c36687070e82 0x1fa432d8288840f))) (q (q (w 0x4c137820703e6 0x1b3440b87d3101a 0x37438387410e1e 0x3b440480e701d6) (w 0x1c144cc83bb15a6 0x443d983cb1026 0xc9c1de881e8027 0x1e5440480131016)) (q (w 0x2b4c06e80e101da 0x204c1dd80110f66 0x4e38289990796 0xd32103c31d103d) (w 0x81c185830f0ff6 0x202c40f870f0d9a 0x4c4128ae90ca2 0x1c144cc8aef1012)))))))) (q (q (q (q (q (q (q (w 0x1ecc1dd83cb1026 0x164c11b40138022 0x198a103c1bf0aea 0xdea137c0e701d6) (w 0xd2a16bc5190a2e 0x65a169c31105a6 0xc3211dc23b047a 0x24a211ec30b0526)) (q (w 0x13d456b431d9032 0xf0606e82fe877b 0x10f623884670bd1 0xc2a22cc5930465) (w 0x14dc02b44d183e6 0x14762a2843c89bf 0xc7636b831d101d 0x208c0a584c50ee1))) (q (q (w 0x13cc29487310026 0x206c28e88210932 0xc3c5ab40138b6a 0x24f432582330e1e) (w 0x202c2c785930afa 0x2094326865115e6 0x16e440d87e90026 0x11c4207881f0b6a)) (q (w 0x126426f8815063a 0x206402b88f30822 0x443d986d7101e 0x20645f289288027) (w 0x204a02bc6d7101e 0x186a009c0570026 0x4c3ff40578bea 0xc76233844e8027)))) (q (q (q (w 0x53c26fc0110f65 0x163e27985288afb 0x8da2cfc9c71279 0x1d4440f45a1801a) (w 0x13cc39840138026 0x162e2c5863a8ce3 0x8da33bc46f14fd 0x261233cc2351482)) (q (w 0x6cc2b746958bea 0x4e00986d88daf 0x3cc376c16d026d 0x1c6e4dd8a2c8e1b) (w 0x1352396c3e5079d 0x279c240473b9336 0x9dc183475189ba 0x165c1f483cc8fa3))) (q (q (w 0x68a3f8c59b0fd7 0x1c03547f59032 0xcd419987f48ff3 0x9042bc891e8ff7) (w 0x2dfc2a28ae0900f 0x2bf41d9837a9237 0x17aa28ec5450a3a 0x8c2303c2770c0e)) (q (w 0x86402149218366 0x1fd2496c123024a 0xdea49ec2ef05e2 0x56c3c74985870e) (w 0x279e1c88408939b 0x12524f6c4891251 0x69447a4a2d8012 0x28d62b685750aee))))) (q (q (q (q (w 0xd3a520ca450699 0x11a45ed49ad935a 0xea4523c4eb09d2 0x9ea52ac40f0816) (w 0x29fe2f885e9052e 0x103c396c72d0819 0x10344a88494957f 0x2b261af823292a3)) (q (w 0x17c2570c38f1415 0xa5c2f84ae9889a 0x17c214bc44d0bd2 0x2bc6226829704f6) (w 0xd3c57ac2390465 0x2c3e0dd86789603 0x2d9a59ac1bd057d 0xb2c4d64b4d8166))) (q (q (w 0xc540ac834c935b 0x2a4c233849496a3 0x11b406a4b578722 0x166c1b5859496b7) (w 0x2dae1c7857486d7 0x17725b8c3cb0b35 0x9ac1534b7384d6 0x155c3a488b896f7)) (q (w 0x25445684b838aaa 0x27b24a8c38f14fa 0xe3c2b949ed88ce 0x2e4610d85b0970f) (w 0x15d25cac42111c1 0x2c415f4ba38016 0x11462348450975f 0xb025dcc42d0815)))) (q (q (q (w 0x2f3e11b8bcd860a 0xe601b8039146d 0x2f562cb83e90b35 0x2f6e02680530e9d) (w 0x2f6c3dd80490eb1 0x2fae02987c097c7 0x1e825f7c0a30905 0x53c3ab4bf18642)) (q (w 0x1ea25f9c84b0f6e 0x2fde41d87c901be 0x1e2601c5010a55 0x2e441854c0597c6) (w 0x215a5c8cbd50b2e 0x68a603c76504b2 0x9440d14c09918a 0x20d40d14c0b84aa))) (q (q (w 0x303607c830c906b 0x8da607c98f0e45 0x1f0c0d14c118376 0x305642781a29827) (w 0x305e0dd80ab0581 0x30662f58abb0539 0x176c38ec71d0991 0x24d649a861e9837)) (q (w 0x3a185ca610615 0x15142ba4c1d8726 0x30862a2856e983f 0x8c2611c299060d) (w 0x113a612c1db03ae 0x740694c2788d2 0x8dc0f78678803b 0x30ae2d485969853)))))) (q (q (q (q (q (w 0x7b41854c2d83de 0x308e1488c228617 0x106620c842110f9 0x30be27984f50f5d) (w 0x8d2618c1730271 0x108449b4c338376 0x30d614882c0926f 0x20c249bc161126d)) (q (w 0x6ec1604c378cae 0x1e7c28088a69873 0x3e427b4c2f985e 0x29a6534887e9877) (w 0x8d2378c6f107c5 0x6fc11b4c3d8362 0x1fc60f987f0987f 0x256a620c0090271))) (q (q (w 0x17cc5a94c438012 0x311604d8ac296a7 0x2092509cc2f1425 0x6fc11a4c478ca2) (w 0x10bc218837a9893 0x10d41b784369897 0x10de20b852c886b 0x245a1dfc3bf09b5)) (q (w 0xecc2c349178472 0x18ce31981e3189b 0x24aa627c4f30f7d 0x15ba628c3b30756) (w 0x16e43e44c538b06 0x274262bc7b118ab 0x129c29a4c598726 0x316e31782be8a6b)))) (q (q (q (w 0x1f240df85b90f61 0x31662a28c590aea 0x3a62ec3b10b0d 0x1dfa62fc0b10376) (w 0x22ca630c4a1094e 0x3186630878b0946 0x224c44384af0ef5 0x128c437489398c2)) (q (w 0x128c4584c618ef2 0x9fc15c4c638f12 0x8be0f3822e98cb 0x1f2a633c1ef0465) (w 0xdb42ef4c6998b2 0x8d21b6c44107c6 0x2f5a635c1df03b2 0x1a8c3734bd7827e))) (q (q (w 0x1d3c0b287c08d47 0x79c2cc46e792d2 0x96c12e87f492d3 0x31be04380da98db) (w 0x1fc13285f30545 0x1d0408482fd0c7a 0x1fe18d8681133e 0x133225bc4b70ced)) (q (w 0x24f2266c36f06ea 0x1b9c5f9467785ca 0x24f605b8c388dcf 0x2f1a58fca03163d) (w 0xd943184bc78946 0x283e0ae8a0e8c63 0x2e25b7c4bd16dd 0x1525f9c175030a))))) (q (q (q (q (w 0x1eba000c0010cea 0x17aa02ac8b5028a 0x2ec233acabb0c2a 0xf2c5dc4c398376) (w 0x31ce005857298e3 0x2bea63ac4ed09cd 0x295257dc92b0a8a 0x8440fc4a558796)) (q (w 0xb740d141f98b22 0x156459f421185c6 0xdf41dd875098ef 0x55c3cc4c798816) (w 0x15bc5cb858698f7 0x31fe0b58ae498fb 0x2eba640c1f50b2d 0x106c4394c838376))) (q (q (w 0xc6c264441b8eba 0x32161e588f88993 0x321e2cb8bd50b61 0x221a464c8c90345) (w 0x22c4644c89707c6 0x32360bc88b09917 0x281a647c657115d 0x30620fbc19f03ee)) (q (w 0x11042ec4a0784f2 0x324628c8a909833 0x68a108c5550421 0x9cc0d14c938aaa) (w 0x23942fa88e0992b 0x1eac27d88a2992f 0x11b423582a29933 0x20404180389937)))) (q (q (q (w 0x17a201cc10b0212 0x3dc2744081889a 0x166c559840e8107 0x9e458d8ba6993b) (w 0x6d464a82ba9637 0xeac5444c9f8012 0xf8a650c493092e 0xdf42b84ca3894e)) (q (w 0x32961c484088ae3 0x329e64382170b2d 0x8d2654c1df18f9 0x6f415c4cab835e) (w 0x31d621d8c74995b 0xaec15f81b71929 0x13645a9863c995f 0x1a5634a852a96a7))) (q (q (w 0x258c3e289210f61 0x1f244f785b50b72 0x954490435786ae 0x304c17c83568f63) (w 0x1f1a1abc3250646 0x1ec24b1c7cb18b2 0x26c47a4cb183e6 0xaa247ac2d1094e)) (q (w 0x30946494cb384d6 0xbac6494cb59846 0x1e040d14cb785c2 0x22f645e81a28f03) (w 0xb9c1718c930ce9 0x21de43b81a29973 0x32ee2e185bf119d 0x32f607680df0f3d))))))) (q (q (q (q (q (q (w 0x1dea117c1a5045d 0x4a23bdc0a3012e 0x3b43c74cbf8086 0x3843cb4cc181c6) (w 0x1ed404c882c9987 0x2644084cc58ee6 0x1d723bdc77b0ee2 0x14a2408c1470296)) (q (w 0x22a40d14cc7895e 0x332e45c81a29993 0x11345568ca109cd 0xeb41d988ec9943) (w 0xea41d788ec875b 0x23b605182aa8753 0x298a666c0df17ad 0x7c46154ccf83e6))) (q (q (w 0x281c3148ade9857 0xb745e98cb899a3 0x2fac4394cd386a6 0x3356120834c97d7) (w 0xd2a66bc0a50275 0x4ea66cc2cb0292 0x329c1194cdb8162 0x337e1fb85b099bb)) (q (w 0x147a5a3cab5168d 0x33860928121007e 0x21ea5b9c44116e5 0x97a671c5c50b7e) (w 0x5243e24ce583b6 0xabc1184ce78f06 0x9e42f642af860e 0x9b613684da99d3)))) (q (q (q (w 0x33ae10e821700dd 0x4ca676c179026d 0x7cc66e4133814a 0x13fc27e86da99df) (w 0x1fce2dc87f289fb 0x2bb2678c009174d 0x2ac15f4aed8956 0x33d60e281ac99e7)) (q (w 0x32a222bc1bf08ad 0x26064f18981037a 0x31f2654c1a512b5 0x19a267bc56f18d6) (w 0x2232163c2cf058e 0x6f44ad42cf8b66 0x33e60df895a911b 0x145267dc1e70601))) (q (q (w 0x13cc2964cfd820a 0x303e60785da99ff 0xe4c680c207081d 0x24ec16785b710de) (w 0x14545918594859f 0xb3c3f9493b8796 0x130e26186c6859f 0xf4e0de82c307a5)) (q (w 0x1972167c2cf111d 0x6cc629465d81e6 0x2c8e1e385988fe7 0x2afa629c0911681) (w 0x113a681c237001a 0x2d4a682c5f11576 0x1cf25a9c74113ca 0x108467f473d884a))))) (q (q (q (q (w 0x341e0d286a699ff 0x119403a83a10da1 0x14b431e83dd004a 0x42c084812f0a56) (w 0x1a0c4e4898f0e7e 0x140417e86bf0d72 0x1aca012c31b01be 0x124203ac0ed09e6)) (q (w 0x1174300410989ea 0xf7634d86608743 0x4e222ec7150329 0x1ae4532446582da) (w 0x14c43746018d8a 0x342e04e865a9a13 0x652686c99915a5 0xe842ef4d0f8d2e))) (q (q (w 0xe8639581950bb6 0x19a633086690d2e 0x1ef21d0c7150741 0x3b45a94d118ef6) (w 0x26be07689af09e6 0x344e10582170b31 0x17fa59cc1e31671 0x118630e862108c2)) (q (w 0x17fe14982990571 0x233a68ac1ef13e5 0x21fa68bc641140a 0x1e5268cc8db0b7a) (w 0x1aac1384d1b859a 0x177622085dc8d57 0xd0a518c2531461 0xd0e184830d041a)))) (q (q (q (w 0x18fa68ec0531105 0xb1411d86d307b6 0x347e02588728477 0x34861b18367090d) (w 0x88c691c23500f1 0x1aaa111c239034a 0xd3a03ec19300fa 0x24fa124c2c90492)) (q (w 0x1aae4f787c918b2 0x2bae0518aeb1649 0x1662692c4f30c79 0x94c11945ab8b56) (w 0x35e24c80d69a4f 0x27d2694c3210f35 0x1d8a4fac9f718b2 0x16cc45049f78092))) (q (q (w 0x16f42d9887c98b3 0x1aac39887ca9a57 0x105c3b14d2d8f92 0x21e220cc4190eb2) (w 0x15ca697c5c50b86 0x14c43f4d318b06 0x34d602988809a67 0x1eca69bc4f30de1)) (q (w 0x29243b84d39810a 0x29cc3ba4a499486 0x26c3b64a739486 0x1de269dc47d0ef6) (w 0x95c6554d3d80a6 0x2c8e2d38b229957 0x34fe197832b1991 0xe0a6a0c1b9172d)))))) (q (q (q (q (q (w 0x16e442a4d438dbe 0x30061be8c009a8b 0x17146a3c5b910f9 0x1d9c16687529a93) (w 0x353602987c89a97 0x2392627cc4f0f9d 0x22826a7c7a90642 0x1ed26a8c7a901c2)) (q (w 0x1f126a9c82b00a6 0x6dc6324d5592c6 0x89c11482d498cb 0x153c30d4d5781da) (w 0x28c4094d598aa6 0xf6c3464885910a 0x23b21edc6390c7a 0xfc03546399356))) (q (q (w 0x54431c834e8d1b 0x2ac0e08c1c8c73 0x7ec6a74c1d802a 0x15145064d4f8696) (w 0x13cc4724d5b91fe 0x357e07688089abb 0x3426b0c03f0245 0x1bac2114d63810e)) (q (w 0x116c1cc84f10d9e 0x348424184850a56 0x24744da87051ab2 0x2444499868b1206) (w 0x2f4a211c0ed0942 0xba45e5445b865e 0x5740b2874c8dd7 0x35960e085469797)))) (q (q (q (w 0x359e16684a10c41 0x15a184c2770611 0x15e43f88810942 0x1eb2026c04d0ed1) (w 0xb344404d1b9a36 0x22406d4d69901e 0x131404480d49ad7 0x9ac22085de898b)) (q (w 0x22fc43489189adb 0x13cc44f49198fc2 0x2441554d6f91be 0x3c43314d71834a) (w 0xbd617a80d89ae7 0x1e62077c0ef1ae5 0x82c0d14d73828a 0x35de0a287969aeb))) (q (q (w 0x35e643880530f7d 0x35ee0a2814f0e99 0x34a6becd4d10f9 0x1543e74d7f8012) (w 0x66c0cf826080ab 0x35ec4e6874e84c3 0x35ee0a087a0939b 0x21524fbc9f70f91)) (q (w 0x1dd26c0c78702c6 0x1db26c1c1510296 0x1daa6c2c15102c6 0x1e3a6c3c14b028a) (w 0x361e6c3876d02ae 0x22026c4c8c10345 0x68a6c5c779095e 0x12bc41f489b9136))))) (q (q (q (q (w 0x14043d44d8d8ee6 0xf3c6524d8f91ca 0x1e342518894994b 0x362c20b890e912b) (w 0x3646291852b0a5a 0x364e0a781610ed9 0x364c3a7814b0e95 0x1e1c0ab87a89b2b)) (q (w 0x49c23b808c9b2f 0x2aac4884d998242 0x19544644aab89e6 0x5fc12d83609b37) (w 0x367e1998c089b3b 0x87c2088be71419 0x2d645574da19a92 0x26ec387868f0132))) (q (q (w 0x368462a852f0e0a 0x52c62a4b5989da 0x29445064b5996b2 0x87c242837d1b43) (w 0x26429587051376 0x368e62a8d4916b2 0x52c32a8d2d0f99 0x23925accb591b46)) (q (w 0x2d665ac8d2d8b72 0x368e19a83331135 0x2aae4158aab10e1 0x52c5ac8d1d00a6) (w 0x108a68ec0990946 0x238c450883b0092 0x2d6468e83fb0b72 0x195404c84a30296)))) (q (q (w 0x26dc48840498ca2 0x2ffc499442387c6 0x9e46698b1c96b3 0x12410f8a0d17ff) (w 0x155464a8b1c99a7 0x2cdc06e8b589a3b 0x23dc4994b599a3a 0xb746498b3701ba)) (q (w 0xf2c3a1854916b2 0x52c10f8d49141a 0x12404c84a308fa 0x34dc470404999a6) (w 0x16e447bc8e51142 0x52c6698049166f 0x12632880990946 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23576488659887274332389386),(8,12215115830),(9,14564114486),(14,7969898751338826875028),(18,20771215915279992755492794126762762269),(20,309517654212968340240143351840),(25,1282437145588709876344517400990511179273355296),(28,3166841946425577600608726120165309177573613585),(36,3914958190339864872841145898754073),(38,1134986279256711215),(42,9298167906338033598497),(43,7626800102380126336271084390375502),(44,106115086680118),(58,309514329630138465305336471574),(60,1425454),(61,136355079987377),(62,34456821090472030252523530),(63,69289822828910869351608530264234631194),(64,1099011914909573335),(65,990912328102273181),(66,927841582420713503),(94,15089733922307694649371),(99,119307683184793),(107,6789090952341407989849),(119,14942272563558670942235),(130,129206509478033),(132,12765583798204147130397),(150,12765561280206010048535),(153,87971601793177),(202,194620672491619),(203,14905419600110310195234),(214,1324114368627277863),(231,1139545412208287850),(232,113261912399926),(233,125732122414916735919767560),(238,968387731217784982),(245,10994736874783114616842),(251,8633945524040772264110),(252,130305752514731),(253,11806425149669892284448),(259,1058472919649796271),(264,1022423230701822124),(273,401447),(279,96768767647783),(285,2329486767356351424437063343924869841002446768916767563810),(286,102816485294234),(287,972895731106570441),(289,11806479223652350337056),(292,11806208971389213605905),(295,2271877479334687806636249575604240),(304,99517682008208),(307,2028404386284037923462673126932490),(308,1094477526070509718),(310,27808651491857247890653210),(311,14942272563556993196059),(312,11289920815357093109778),(318,8929070911221921120426),(324,117269494144196338226946082),(326,517249969341432039186687935647780430217282),(331,1094498968963571893),(334,1135043461982617785),(343,56826413437437686773571754),(355,123617129618052973334986786),(359,1753174),(361,11806208973589042167833),(362,37781330205425513064038426),(363,1026944424931295389),(378,41210449345230768672792641907717226632),(388,1094478076094881946),(389,102816082665626),(398,119861331804371),(417,76169411027718040785748122),(427,869298644481982494),(437,1058470170803519662),(438,34760233285634986286137366),(449,1468229558850879559),(459,1121523315976560841),(464,8276139231400080858977336694308914),(468,1094495120404390089),(470,1094502817254269129),(478,29319808829438021958082586),(479,12765628834750780792858),(480,1414215499172503594),(481,12175328513094859710474),(489,1040432130981044275),(493,517249969260297448407461202620828797698114),(494,10884029392041627942946),(497,12618090910408166268950),(506,8154397742012795330696),(515,111611974123661),(524,113259362132049),(525,8265069165717538734161),(529,284753715345052498618726211606),(532,1026944424327389391),(538,123159329751184),(539,12987016787981905813536),(542,133605831155925),(552,133055739773139),(555,127008761307311),(556,1058470720626360495),(557,9335147005211651268781),(558,224307486441571),(560,931043344219167655751412285492),(562,123705729720470),(570,1103511116020621519),(584,12765561280206010277917),(590,122408203798455938494070850),(603,8412728729038447386839),(609,1445724207648178236),(610,75263491412736369298186390),(611,1026944424662892697),(612,114852565094406981989916701),(614,1008925627905581208),(616,1058449279075868826),(617,74962366992199753001402566),(623,12214255646),(626,13960339657),(635,14429708442),(638,123315045737123898500644930),(643,129208120205519),(645,1139536064883155144),(646,1026942225773822109),(650,9298217483321558556876),(653,1139536064882999453),(654,8966176092744169758924),(664,299616551934913576221182001177),(666,4464634531228745654297),(673,12282306713),(675,15705358563),(676,16242229475),(677,16242262243),(689,13651113095330674655303),(692,75264229494205337832972438),(696,1040455769877454919),(702,819708462119526417),(703,13282160193960348811304),(706,128108541313192),(707,136355079848104),(709,14020088509751536091179),(711,12987070831177367224400),(719,12654903332112488210463),(720,13356097706),(722,2271899778577775247328590166507564),(725,1058458625931321514),(726,138554371817676),(727,138554371817644),(728,138554371571884),(750,13651113095329869389874),(754,136355885244595),(766,1121529913046376658),(767,103916131229862),(768,11843327642267988451354),(769,1139547611231699122),(771,1121529913046163637),(773,1139544311555645621),(776,1117027414004367540),(777,1135041812513849524),(778,1135043461982617780),(785,981870488190722141),(792,262473514573395310948597170186),(793,15638143161),(796,240186664156269352916145717279),(800,1884267),(801,13355974815),(813,1751936541212688394),(814,106115422740637),(815,1769950939722170378),(816,14315123789751604543522),(817,1823994135250616330),(818,13893156945),(819,1842008533760098314),(820,4125806661722910743014263376384913609589063714),(821,3449143),(822,1932097572630560800),(823,3547451),(824,37783396492999085485940824),(825,8671010157771131019430),(826,9298276039463032750258),(827,869296444452053046),(828,128655344132262),(829,3449113),(830,3514649),(831,3547417),(832,3416349),(833,3514653),(834,3547421),(835,2892063),(838,7674768860558251925640),(839,3547423),(840,1090000867968205002),(841,2150183021712667094620374800023562),(842,309521584070576447957808676896),(843,3187043),(844,133606032556210),(845,3186983),(847,1067478470241165512),(848,127008090284191),(849,2711851),(850,12618009843415447429145),(851,11437526296992653131814),(852,3219763),(853,16308748318),(854,12618090910408166268998),(855,3383607),(857,29319845686869884500394006),(859,3547447),(860,3383611),(861,2810171),(864,13872496542762679066649),(865,26296350451642499535708185),(870,3547457),(871,14647165200672710262850),(872,247613398103517356855681761290),(873,14942313105852063088706),(874,819690869933482013),(875,1044962122311000233),(876,13825916982),(877,15052993570294320398402),(878,1040451374918820039),(880,118761685901462),(881,15503843530),(882,113813212455086),(883,1008911880251637793),(884,13892198475),(885,65288746528717261354746001),(886,123705729720474),(888,284755528881373903497283764246),(889,3514711),(891,2842945),(892,10671562897),(894,3514715),(897,11585118278274758623261),(901,37782916796576829731733536),(902,123707608785053),(904,11806208973589243494429),(908,2271889873848535090615370251567138),(909,1544801199621603384),(910,13688047119174080364604),(911,3416435),(912,3449203),(915,8412701696994047139994),(916,1058460275534569670),(918,1053962173465321670),(920,37783396492999085485949016),(921,1094478076094898346),(922,1950094376806252576),(923,136354877866097),(925,1589821252104241226),(926,123709756661965),(928,3416445),(929,76171255918323485374070991),(932,1044962122311327951),(936,27506309415048039130251290),(957,963870386016215063),(960,810742502202212376),(984,1040437628540108969),(1000,1094478076094881962),(1013,8670987648019868508330),(1016,8670987648019868377263),(1017,1121523315976298665),(1018,819754099772031030),(1019,309521584070535900715876286496),(1020,936858134638633100),(1021,7121294492848293650486),(1022,309514329630174497402702397472),(1023,15704965174),(1024,15436529718),(1026,12214255663),(1027,299615645461891771489036132384),(1032,1008885483583037465),(1050,837768498281513018),(1083,927840490828922958),(1090,8043744286519219970071),(1094,1058472918575931567),(1097,1117015867252736089),(1098,9298122867041077305433),(1101,981883686357368922),(1118,1053941280395296874),(1124,1116991675178483832),(1126,1135006073687965820),(1142,11437373169657520111647),(1143,9298249004670323908782),(1144,15436726385),(1145,125359158403281),(1146,4464580488031405129753),(1147,5111766448989824747455107666542614),(1148,13893189833),(1149,127008090284185),(1150,1035907085978312785),(1151,1884334),(1152,1425511),(1153,3383583),(1154,2629919),(1155,1445673074652561430),(1156,711647912471961630),(1157,9150621011629736509529),(1158,11437373169657520209951),(1159,1117015863091658841),(1160,10551947470165694996502),(1161,5801383230797183359292692140400662),(1162,1589806406348177440),(1163,1950155949793017888),(1164,33853022344527157685223464),(1165,9298253517067185127626),(1166,3449209),(1167,36573843362462369216593952),(1168,1040428282691272873),(1169,15436873824),(1170,8264979067335235330075),(1171,9150593986187708997784),(1172,1026940026280861894),(1173,1094503917638443206),(1174,66498447071048940483936400),(1175,1026940026482163865),(1176,1013428126947156118),(1177,29319698112917294823981078),(1178,36574286124867380446691360),(1179,36574175471427282584936465),(1180,36574286124865180886564896),(1181,1135036313882026191),(1182,118209782366383),(1183,126454441320478),(1184,1058466873409683663),(1185,13872496542763753201752),(1186,8486484160886587252763),(1187,8670996659067816632520),(1188,36574286156395326617550880),(1189,14430101706),(1190,1026937277300465809),(1191,1094495670428688586),(1192,1040456872678252694),(1193,1040440377856114857),(1194,16644882552),(1195,113813212455110),(1196,86441553801713007995387935),(1197,129205167055014),(1198,129205167120559),(1199,702623118883528763),(1200,101167352111254),(1201,1040418382992457758),(1202,15436562490),(1203,10738720921),(1204,129758144315435),(1205,15436611648),(1206,871575682010008341325995057232),(1207,127558852591791),(1208,123708951281809),(1209,123705729663121),(1210,11806479192865622130736),(1211,102266998014131),(1212,2629947),(1213,1445688469694595114),(1214,309514328670813196232205615135),(1215,7490080713748104462364),(1216,1117019716348993711),(1217,1026926830329102489),(1218,8523422699330979070151),(1219,118208238706841),(1220,7969714099905478328377),(1221,65289669010057027776749704),(1222,55314591967526261657600136),(1223,3514721),(1224,2892097),(1225,309514329630138468605683433504),(1226,3121473),(1227,1135036313882042570),(1228,3383643),(1229,2892123),(1230,2842939),(1231,3416379),(1232,2580767),(1233,4612172457219889520669),(1234,1040449725382910154),(1235,1094477526070542490),(1236,36574286084320138514333728),(1237,2629943),(1238,19647073926779507122053142),(1239,8458542304514273450104985848602655),(1240,2810167),(1241,1292563883072208918),(1242,3449175),(1243,2810143),(1244,26599578080260235488083990),(1245,3383639),(1246,3088727),(1247,2547999),(1248,1040432131183337622),(1249,9335079442422691348680),(1250,9150593984536427307062),(1251,2892119),(1252,3514655),(1253,9150593972441799458873),(1254,711654512695975969),(1255,14315123807345938333762),(1256,13825720350),(1257,113262583488576),(1258,13825998912),(1259,29319845722916825407553568),(1260,120409073901718),(1261,1058448728581857446),(1262,1062978718233223343),(1263,2580791),(1264,1094504467595583658),(1265,127005875372207),(1266,3416411),(1267,118211460325578),(1268,1544785255830536218),(1269,127008023118031),(1270,1026940026482221263),(1271,15704768542),(1272,1044962120432017583),(1273,127005875364010),(1274,133604488495134),(1275,86871083188271),(1276,1134992872366907451),(1277,8486340029205837258813),(1278,8929061886975671803965),(1279,37782510927659966457446429),(1280,113262583087151),(1281,16309330130),(1282,1917031),(1283,76171477315281164759933111),(1284,1008921229120831632),(1285,1008925627435761808),(1286,1917102),(1287,4612122915974116933661),(1288,128657894260832),(1289,1135030266030686301),(1290,138554371612844),(1291,123159598211216),(1292,15503851727),(1293,3039547),(1294,3383667),(1295,3039553),(1296,14430109903),(1297,968361341596418201),(1298,1116998273120780461),(1299,968387730479431816),(1300,37783211921949166198521888),(1301,3039543),(1302,118761685827751),(1303,102816753819802),(1304,102816082665617),(1305,19647258443769736931311642),(1306,571996609764109550677930729494),(1307,247607957051759260403119570954),(1308,129207314866383),(1309,9298275992726473170974),(1310,13960339607),(1311,13651153631026661179442),(1312,19647258443765338347929626),(1313,1116976274834137143),(1314,1445688469694529562),(1315,8412701700842472407194),(1316,1116992773347090489),(1317,10671570967),(1318,3121467),(1319,74961665682618988334882871),(1320,129207314800838),(1321,1589837195895308344),(1322,1058471271456170138),(1323,11744403495),(1324,129205167063215),(1325,7084261359569871495198),(1326,13651108582383788974135),(1327,1008893187614048303),(1328,12685009069),(1329,11745444009),(1330,11585073225236054728730),(1331,7121204408759574691976),(1332,9298248997517256466510),(1333,1058466323049865370),(1334,113647550331341190040584248),(1335,14020088508102268911676),(1336,123708951281825),(1337,1116998270905163831),(1338,11208482970),(1339,68917073721256414755258518),(1340,1013428127551529110),(1341,1094495120404332698),(1342,127008023109834),(1343,1094498968359354550),(1344,1058469622188753101),(1345,7084252354570109820987),(1346,118211594215574),(1347,14430126247),(1348,1026942225639637192),(1349,1013424829016653983),(1350,864790646137094288),(1351,1013428127954157718),(1352,1026944424662982860),(1353,118211594543254),(1354,1026942225236975816),(1355,1026944424931451080),(1356,13872496542762007986201),(1357,136902083346496),(1358,12987016787981636993041),(1359,1094495120471548054),(1360,1026938926232289433),(1361,133605831188693),(1362,1094498968963555482),(1363,1058466322915647686),(1364,1013430326775750810),(1365,36225641522068786905825204900550926358),(1366,120410617782426),(1367,10551929440923711389721),(1368,1094498968359362743),(1369,133056142303399),(1370,2842911),(1371,127007620407462),(1372,1292566082363932698),(1373,133605831123122),(1374,1121520016703504534),(1375,128657491878086),(1376,1544788004408262688),(1377,29319698144468883111936022),(1378,1058448728716075162),(1379,27808651491856696322809878),(1380,106114617524385),(1381,32039412254177977467813898),(1382,26599578080272879938953242),(1383,10551803340134145040406),(1384,1040449725517127830),(1385,12765709902292852490266),(1386,13960339531),(1387,29319845736440270149648410),(1388,1139539913509396685),(1389,1139539913509298381),(1390,87421443293329),(1391,1099011914909311159),(1392,8523404687681785553040),(1393,102815008792721),(1394,120407261962397),(1395,120407194837137),(1396,1094498968963571890),(1397,26296202859679909463449626),(1398,12987052816778052313120),(1399,12765561280205473407007),(1400,8966135553749580988598),(1401,9150625517433354133702),(1402,11745443889),(1403,10551929440373620023313),(1404,6789122479188201341073),(1405,133606435258599),(1406,15571149026),(1407,123616834470152191827386402),(1408,11806704430571753766944),(1409,29319845722928921377816598),(1410,11812593815),(1411,10671570977),(1412,32040297801471359153487882),(1413,14497276114),(1414,8302025743848535433361),(1415,128655344197807),(1416,127005942538393),(1417,106113543618705),(1418,1058466873409683661),(1419,1094503917571096746),(1420,13356171447),(1421,133603213639863),(1422,12349530290),(1423,9298276039463033012434),(1424,1562802403186180128),(1425,1139539912234213546),(1426,10551929453568162258970),(1427,9298217483320551882939),(1428,61357597517900201402712124),(1429,106114617491601),(1430,2515308503280075497729613917339700),(1431,824256049930616982),(1432,29319845722928921511723030),(1433,109413689344166),(1434,1040432681274695830),(1435,5111766448989271304599947293491222),(1436,1040455771153162409),(1437,940939013525403965817992208413),(1438,8634058126127695184017),(1439,8707921672962785788108),(1440,10671538203),(1441,1697892797673570336),(1442,36573843362462369485094944),(1443,10588994098295986184221),(1444,1040450275608510671),(1445,1418702609883824188),(1446,125358755668127),(1447,14429716639),(1448,11806208973588706598929),(1449,1032515441575152628765896966170),(1450,103916332564659),(1451,118211795869846),(1453,65289853522526062886723734),(1454,14020088505352482938909),(1455,12282232991),(1456,1540340479806816278),(1457,12618505302596712546326),(1458,13893189783),(1459,125358755668118),(1460,3039579),(1461,1040455773166624934),(1462,544757697290793403921059741836),(1463,9187568539678377894089),(1464,1058470171944542378),(1465,111829918476942290041921591),(1466,14020088508101262188604),(1467,8929206035155875692742),(1468,9187573052624927908041),(1469,11437499272096421175334),(1470,623996742166823858302160109778),(1471,1094504467595583690),(1472,129207314800721),(1473,125908511481958),(1474,1139544311555596466),(1475,1044962121573064870),(1476,7674768884197953249416),(1477,127008023134391),(1478,133605361385687),(1479,1715924790516842528),(1480,9298217483319410770074),(1481,1819510327638032423),(1482,1089933788496666641),(1483,127008761258150),(1484,73450951463264434129682638),(1485,127008090284182),(1486,1089973926376063130),(1487,12987052816778589241376),(1488,8929282601297611768013),(1489,127008760971415),(1490,8929264583050610270409),(1491,1094477526137757862),(1492,118761685827743),(1493,87421711761553),(1494,37782916796570231252451357),(1495,101167352037535),(1496,1089973376687325334),(1497,1089998115900416159),(1498,1121521666105204940),(1499,8670987640872774353070),(1500,123708951314577),(1501,127008090284215),(1502,1121521666105114777),(1503,240186967199489069562191888409),(1504,8929215044004330766538),(1505,11806479192865622130720),(1506,11806479192865622065184),(1507,3579060207452397232153),(1508,13892198471),(1509,702640713217089569),(1510,6899906536318566621334),(1511,6899906538517589876886),(1512,936828446482432033),(1513,8966176069101918019757),(1514,129207784546474),(1515,10551785325185745502233),(1516,130306826453197),(1517,86871082917935),(1518,1094478076094898330),(1519,1121529911972421813),(1520,6494033124652764766344),(1521,113260302041135),(1522,1058466323519676623),(1523,129207314809039),(1524,93696068076206599713513494),(1525,1008919576832639023),(1526,931027628072796158036596424736),(1527,12617969311018801094687),(1528,8264843975289668640829),(1529,7896075758342134489233),(1530,1026942225639629000),(1531,837756402579406875),(1532,127008761307319),(1533,127558852665527),(1534,133055538471123),(1535,9298253517064634851511),(1536,127004733939783),(1537,12987070831177165439005),(1538,113261375897744),(1539,8929021365024385925136),(1540,1089970077414260850),(1541,1026926829993599151),(1542,986391134678106271),(1543,1589834447854518322),(1544,12282355882),(1545,810742502202261534),(1546,864790096045736000),(1547,100617260753049),(1548,13651113095330339184727),(1549,309521584107551004197323767858),(1550,1040445325658235025),(1551,1094503917571063974),(1552,1094503917638443174),(1553,102816753819818),(1554,101716571013289),(1555,121510666354899),(1556,102266326851750),(1557,1139539913509134509),(1558,1139539913509036205),(1559,1135026963334570077),(1560,123705729687702),(1561,12282364079),(1562,833266548525547670),(1563,106115355115578),(1564,1089973376687399062),(1565,120410953179295),(1566,11812593833),(1567,15503581354),(1568,11208491167),(1569,129205167054999),(1570,240186967199489090454523478041),(1571,106115086909494),(1572,15503589551),(1573,1026944424327389329),(1574,136355079987368),(1575,9298140884736309698590),(1576,1094503917571219657),(1577,10670530583),(1578,10603585566),(1579,11678236702),(1580,14630608986),(1581,1121524412602171542),(1582,136355079921832),(1583,891813343278653576),(1584,7896134288640320413774),(1585,8929233021562488823895),(1586,73148535320217816925634729),(1587,129204428857517),(1588,1058472916629209118),(1589,15637799081),(1590,7121262966551994310710),(1591,65288783476248604570755208),(1592,1058469622188728465),(1593,127558852329623),(1594,120406858768467),(1595,8671001163217602461900),(1596,515045625596097268704669745178),(1597,7084252339176946802713),(1598,1117019716348870822),(1599,120409476554909),(1600,8707921672960638042284),(1601,101167352111263),(1602,129207314800841),(1603,1135036313881641130),(1604,846818694760842776950768074774),(1605,846824135148410040490903928854),(1606,8929093414924862767200),(1607,12952928352),(1608,8412728729038313152669),(1609,124806650757288),(1610,8412557571359201657000),(1611,1135040155125457008),(1612,8929206002164486258781),(1613,7859263338288086687922),(1614,8929282591400865906855),(1615,8412557571909225906343),(1616,8966144560948835467414),(1617,103367622207080622914215958),(1618,8634058125577939419337),(1619,1135036313881682090),(1620,129205167054887),(1621,100617059377297),(1622,1040432681274720431),(1623,69823878640316744065187990),(1624,8671010152272834715817),(1625,11437499272096421175318),(1626,8375664084311025746090),(1627,1121521114201645228),(1628,623995229164649726271867469996),(1629,15705358383),(1630,981870484633411611),(1631,544755279439118145865691332752),(1632,711654509138894875),(1633,6862891406993494630427),(1634,7896044219949998620695),(1635,12987052816778924785689),(1636,1008905284121591904),(1637,1035926881885814886),(1638,10551803352778528759833),(1639,129205167055017),(1640,9298253512116429856951),(1642,11806425149670160719904),(1643,10671571097),(1644,11806208974138932191257),(1645,12282224794),(1646,1135036313881665706),(1647,138554371309709),(1648,41875225666782005104206695762565955729),(1649,15705161775),(1650,864792845160399020),(1651,8486213926217247629345),(1652,1099011913835569335),(1653,1067467472507240593),(1654,123708011438234),(1655,1135036313881764015),(1656,1094477526137757847),(1657,101167352037529),(1658,1324114368828653607),(1659,1117019716348928166),(1660,129208119943343),(1661,1414224295198343194),(1662,9298217483321558556817),(1663,106390084321065885076029457),(1664,1058472919918231727),(1665,1053962173465092266),(1666,1094498968896454834),(1667,11437733493362508881970),(1668,963883575726694431),(1669,117570471175457090184601610),(1670,15237573608169932406810),(1671,213862125977699),(1672,7896026205551489368087),(1673,129206173704365),(1674,1058472918307430573),(1675,1917158),(1676,133056612122738),(1677,9150404801458388541468),(1679,1008919572671356945),(1680,188022327369750),(1681,11812519982),(1682,14020088509750865256508),(1683,96218878656657),(1684,7600761188634916823101),(1685,1687659),(1686,16912449583),(1687,15436726319),(1688,1121523314097201318),(1689,1089984367172116511),(1690,1117005965338992671),(1692,927841589400092719),(1693,6715326495140123959319),(1694,927825089276403736),(1695,9335061411529963667552),(1696,127008761258153),(1697,1765467134257332295),(1698,12885426223),(1699,13825065007),(1700,1687599),(1701,9150404794861318774800),(1702,86868935434287),(1703,96723363430780763346690080),(1704,981870488190181403),(1705,927843788423381039),(1706,711631420401696798),(1707,37782289463144991374442527),(1708,206716307021912),(1709,16309313710),(1710,1134968685258842203),(1711,6863008500583537827867),(1712,66498483964537087903039633),(1713,55617266144289887205113992),(1714,128658095661223),(1715,113643491624268673533354039),(1716,9150512902143969075257),(1717,65289853400915678606860424),(1718,111829881506892948957519927),(1719,9298212975316300472413),(1720,1396207703839670327),(1721,7084252339176946802719),(1722,1026919682966642856),(1723,6862891410292029530143),(1724,981897979068366895),(1725,8264843959342521901073),(1726,113260301778991),(1727,7969745628951496261768),(1728,864774698855833633),(1729,864774697848676383),(1730,711652310518341665),(1731,711654513232846881),(1732,98967590600816),(1733,9150512885652569923662),(1734,9150422813660022513722),(1735,1134992875521319005),(1736,106394622638973019944091680),(1737,711652310518079505),(1738,711652313672720417),(1739,702645112270495777),(1740,56826155070416369027842188),(1741,869293695673106552),(1742,7121289990348513452177),(1743,73147133381172415805235314),(1744,120410416398510),(1745,8043649714780571410522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571455,get4 s2571455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc2a28ba3057d 0xb8c10f8a0d11fe 0x11f447740498092 0x87c0248d49166e) (w 0x194404c84a30296 0x23be54282be8093 0xb3c2268a85816e 0x11345c54b378092)) (q (w 0x2e2e2388b0a96b3 0x2d642a38081163e 0xa765c5829c8103 0x11cc094803d17c5) (w 0x3ec1c684cf0a1a 0xac454f8ca1092e 0xa742f485ed1926 0xd4c2268a030a46))) (q (q (w 0xb7417382cf06ba 0x11ce02480bb166e 0x2a1254fc0491a11 0x202542c44d05c6) (w 0x2a1454f40818caa 0x28e4040447388e6 0x12423982cf089a 0x354c4888d788103)) (q (w 0x284c6c8870f0d1e 0x4b46bc44738a46 0x11cc6c887051332 0x2b5a096c5231426) (w 0x2a1627980ed095e 0x226c46688351b36 0x2a144644a9f8296 0x52c44d88cd106a)))) (q (q (q (w 0x220c6c58aaa9193 0xcd46ce4a8580a6 0x11cc59bcbe31557 0x1c45f144738caa) (w 0x133e26783750866 0x2ec0968b37153d 0x11ca54fc6550296 0x280c47781a30122)) (q (w 0x2c7413a8a9f0876 0x1240408d090176 0x40467044738296 0x1124096808d17c6) (w 0x342405d85230876 0x19540a580490102 0x11cc1a9835d05ba 0x1c1c684ce811b))) (q (q (w 0x17b415884970926 0xd741ad808d053a 0x2ec291865508e6 0x2a12046c0491a12) (w 0xafa096c0910caa 0x234171812d036a 0x236040814b0176 0x4b642080ed114d)) (q (w 0x15cc14ecc5d0819 0x2c7415a88ff071e 0x12404682cf043e 0x2bcc24a44738caa) (w 0xe3c5c185e7099f 0x1032477c55d15a2 0xe445ab8a2d124e 0xb3c23982bf0caa))))) (q (q (q (q (w 0x23402480bb0a46 0x2a1610f8a0c88e7 0x68c464843b1405 0x280e47c84389193) (w 0xb7446481a116cd 0x12416780b705ce 0x206040808d08e6 0xb3a0d0c21f11fd)) (q (w 0x11ce02482e7816e 0x11cc15d88ef11fd 0x204171808d043e 0x20632a8049059e) (w 0x9a2046c2dd1971 0x151c239c0b70382 0x7dc16786550cea 0x87c040827917fe))) (q (q (w 0x2e0c26740818092 0x2463e41f7871e 0x23742d988e2899f 0x7de2ae81f69193) (w 0x15b2477c19b18c9 0x2a9c2294a9f8aae 0x12542a58467124e 0xb3c1c781f715a2)) (q (w 0x148c32a8d4905ce 0x23fc04080490176 0x5fc1b04049843e 0xe3c24a4081864e) (w 0x5fe0bf812485cf 0x12662a86510091 0x281a493c5b50f91 0x1e1258ecbd30a8e)))) (q (q (q (w 0x16e43c34b378b7e 0x2e2e588804916b3 0x1a56280831b0d29 0x299a5ffc5b911c5) (w 0x2e2c47f4c65803e 0xf2c1b54b8b843e 0x2e2c1728b589973 0x24443cf40498092)) (q (w 0x77c2b742e5959e 0x1e8c0d141b7836e 0xf244cb8bc09717 0x128c4474cd386ea) (w 0x29bc4504ce18f0e 0x1044206841894df 0x1dcc251882c9a13 0x1dac251879c9a3b))) (q (q (w 0x2ebe0e08bae9a6f 0x16bc2d683ef19d5 0x16be2dc8d968b5b 0x34ea10ec21d19bd) (w 0x22e46054cdf854a 0x16962a885a499d7 0x99a012c1450049 0x54c01c41938326)) (q (w 0x99e2a285e88073 0x220a2f4c15d13fd 0x2ebc0d0405780ae 0x2a621aec35d0092) (w 0x1e1c471888f192e 0x1241ae8b5e93ff 0x1d6c27a874c8093 0xef607183bc86bb)))))) (q (q (q (q (q (w 0x1245d7c5b9115d 0x26456740498cae 0x354e07187ae9a77 0x217a6bcc33306c1) (w 0x38c44e4d219a42 0x6bc4ed4d918f4a 0x366e0de8c7c93b7 0x367641684a11061)) (q (w 0x23c446885c110f9 0x222c253878291e3 0xe043a1882a9b4b 0x26ec1f18485105e) (w 0x129c2fa89430e5e 0x20f441d8837198a 0x20fc3b9882d1082 0x7cc64343818a92))) (q (q (w 0x16ec46b482d864a 0x16ec469494391be 0x17044394cc591b6 0x17044414da79156) (w 0x36ae2da8d889b53 0x27343ae8d7b0f81 0x36242da8cca939b 0x16ec41b42e385c6)) (q (w 0x16ec44f4ccb9072 0x4fc3d04d7b913a 0x36be02587629b5b 0x2c2a6d8c25118cd) (w 0x2a062268a811522 0x2dac0fb81d9099d 0x37c17e41f78e92 0x9544f144cf8636)))) (q (q (q (w 0x132627d84c88e93 0x235a6d9c5bd10f1 0x24fc3e44da99b52 0x36de0f382fa9b6b) (w 0x3b41be8a511139 0x23f404c8933178e 0x222c3c187c51156 0x2f9a445c8f10b6a)) (q (w 0x22ba501c3cb1406 0x2f1e471888f0942 0x20fa68fcd1f0eb9 0x32f43df4d9d9b3a) (w 0x12403c4db99982 0x36ee0a78a9c8093 0x1e26dec25d06c1 0x296468b4dbf8b7e))) (q (q (w 0xd826e1c35f1b83 0x345c41681f3194e 0x194402485491b86 0x370e0f681a2905b) (w 0x124416835b1b81 0xd4c58e808c905b 0x20b432882791636 0x278c1398c0a811b)) (q (w 0xaba416c1bd0572 0xd6c1a9821103da 0x2344c08555105a 0x364c3a5408d8092) (w 0x1d0c47b42118296 0x224c10888f11116 0x2c46da80ab0702 0x96432b80911a2e))))) (q (q (q (q (w 0x152404686510092 0x321c68b4211859e 0x12412882bf045a 0x84610885490ca2) (w 0x329c11680b7057d 0x194410885491a2e 0x36ac67542118092 0xabe12a825104ea)) (q (w 0x84415781bb0571 0x8460248c330092 0x248a157c5b311b9 0x325a108c6570422) (w 0x238a1a9c9490b6e 0x15c1a983818b6e 0x31742058709123a 0x81c684852f0aee))) (q (q (w 0x365444982cf13e2 0x2ecc58880b70016 0x1d2404686570ca2 0x302c13a854b04b2) (w 0xae44f18b350aaa 0x84402481bd1302 0x21cc0058d0080af 0x152c02b88af0b6e)) (q (w 0x278c2aa8c0b04ea 0x6f459a82b91302 0x15e02486570422 0x1241718c671a2d) (w 0x278c02b835b05ba 0x12602b835b0092 0x1eda02bc2db100d 0x1d5a046cd831b0a)))) (q (q (q (w 0x464036421182c2 0x2e3c692411980e2 0xad411b42e389e6 0x1d26215840886a7) (w 0x13a421d84ed1661 0x8443ba480789d6 0x20b66b987b68423 0x2fb2445c4490bd9)) (q (w 0x1c3c38486cd123a 0x17442e6891e91ef 0x1e3a47bc8f70a5e 0x20b6416815d02a2) (w 0x247e42281510f75 0x1f124f8c51309cd 0x16d458ec85102a2 0x298c68982629663))) (q (q (w 0x214a5f6c233171f 0x32ec03c4ceb8b76 0x33ae67588509977 0x1de26b9cd2f00f1) (w 0x5ec06a4d938b82 0x36ce6d988ce9b57 0x371642d85010f31 0x36cc2dd85c110f5)) (q (w 0x5940b1874a9b67 0x37260a88c149b8f 0x1d5a6e5caa30a3d 0x2f2e5e5879902b6) (w 0x37363e18151109d 0x2d426e7c5bb11b9 0xe4c2a44a45948a 0x2d461e58a5106d6))))))) (q (q (q (q (q (q (w 0x1de26e8c27912a5 0x76c6e14dd38292 0x2eda6e1c235046e 0x114c5494dd58792) (w 0x18cc15e4dd796ae 0xaf65b585e70ae6 0x29da445c6091115 0x29de21284290892)) (q (w 0x2f026ecc46d01a5 0x2bca6edc37507d2 0x111c2144a9f953e 0x23be59c88ee95e7) (w 0x299259cca1b14c9 0x286c2ef4ddd81ba 0x337c6884a1b94ca 0x2c7c54a899699bf))) (q (q (w 0x5643a54a959546 0x377e25387789a23 0x37860aa815f0e99 0x2ea2688cd110ed5) (w 0x6945bd4ba98722 0x37961e7840e9bc7 0x30c26f3c8c106f5 0x3d43764de9814a)) (q (w 0x36414d808e9bd7 0xda45844ded81a6 0x34466f08d109613 0x229a539ca731015) (w 0xefe46f8883077e 0x36da6a9cd53114d 0x16dc46c4db784ca 0x29bc44f4de19a56)))) (q (q (q (w 0x1d044f283bf09b2 0x5340a1874c877f 0x37be07684d894df 0x1f026f8c911156a) (w 0x20466ca877f1022 0x214a48fc91f10e5 0x21226cac8ad02a2 0x5943b04df382a2)) (q (w 0x37ce6f987be9beb 0x1e7a6cacd950f8d 0x1eda6fbc7bf0286 0x37e63cc8775027e) (w 0x1e126fdc1490ed5 0x28d26fec85302c6 0x2a8c2904a3585a2 0x14865cc854507e6))) (q (q (w 0x336666c8097120d 0x22b263bc55518ed 0x57c3ae4df59bea 0x21426e3cdc70efe) (w 0x37cc44b4dff8b82 0x15141f98dca9c03 0x37fc4224dcb9732 0x34ac6f0887a9bff)) (q (w 0x265c21d8b289c07 0x15142ce8aa3163e 0x2a8e27688f11732 0x2152594c845062e) (w 0x2ca455185b7062e 0x1c1c21b4aa39c06 0x38166e588f09653 0x380c70286571545))))) (q (q (q (q (w 0x22842db88709547 0xb5a551caa31c0b 0x2de42908dcb0ab2 0x23c45518e031732) (w 0x26be4cf89ae9547 0x2de647285b71105 0x16dc4724aa39546 0x5445908aee9c0f)) (q (w 0x37ee0a18dfa9643 0x21143dd814d0eb1 0x382e1c68aa09c13 0x15562aa855715f9) (w 0x1f0257ecdfd1159 0x20b442587a10286 0x26ce4d9812e9bfb 0x380c47886471731))) (q (q (w 0x8444254aa39546 0x28b45cb42119b8e 0x38362a2838b1b8f 0x383e13d897718dd) (w 0x2152708ccc105f9 0x16dc439495f92be 0x5543c74e13915e 0x37e66fc8dfb0eda)) (q (w 0x23c2694cd291105 0x2e6a290ce030a42 0x3cc5114e15960a 0x385e1ca896e9447) (w 0x15d2698c1b31a61 0x13da70cc395037e 0x16dc41d4e1b81e6 0x2a8e5518e1d9056)))) (q (q (q (w 0x1fc270fc5c500f1 0x7cc1838b0b0bce 0xc342f38b0a9c43 0x2a4471081171722) (w 0x7cc290851918ee 0xf9c4ee41179c06 0x11bc58545e787e6 0x45c2f3851f08d2)) (q (w 0x383208bcaa31c06 0x15142aa8a951922 0x147e2908e0311e2 0x45e6e581171ae5) (w 0x147e3298e030a3e 0x45e28f81171c05 0x147e3c781590e9d 0x14863d4815d115d))) (q (q (w 0x179e45981510f99 0x2a5640a81510f65 0x45c3238b991c05 0x29bc28f411791e2) (w 0x191e53488808a3f 0x13262648a4d0e05 0x266438283fd0a59 0x28ca526c40109b6)) (q (w 0x2cd416082c304ca 0x1a3c0974a33837a 0x29be119807894d3 0x1dee3bd8cdf0f65) (w 0x1e2551c16d0f31 0x26dc2434b9980a6 0x1e9418d883698ef 0x1f1436187a499bf)))))) (q (q (q (q (q (w 0x1242361c783106e 0x279426c4d73933a 0x24446614dcb8d12 0xf144d24cc3825e) (w 0x388632988b09c1b 0x13cc3d58ae71145 0x278c03c4ae78a02 0xd3466a82391c47)) (q (w 0x389e1298c489c4b 0x1d92370c0b70dc1 0x1dc3684e29849a 0x1dc097446388c6) (w 0x1d9203bc093017e 0x58c3c481650df2 0x23a2368c1510f96 0x5843b28ae70ca2))) (q (q (w 0x34343824ae78f12 0x10442078cc70776 0x21fc2da88d31432 0x19544734cc78b6e) (w 0x238432888e9198e 0x2b9406e88a30f12 0x299c6044cc7826e 0x299e19a8333022a)) (q (w 0x4f40058ae7198d 0x2b9e05286d110ae 0x331e11985b91005 0x1eac0ab80a50f11) (w 0x9746044ae795ce 0x31404380691556 0x16e447040c38186 0xbbc6044d0d9006)))) (q (q (q (w 0x96c12e80db1c57 0x1ac034812911e6 0x21fa716c8c50186 0x23842068e2f8b6e) (w 0xbc47154e3180be 0xf471883611c57 0xc0058a671c5a 0x1eac3b2878910ae)) (q (w 0xbc101819294cf 0xbf417f84db0c7e 0x1c1c33789990e82 0x13cc294870f0e0a) (w 0x119c27388a301da 0x12645de83af0996 0x2084038841101b6 0x23140558003015a))) (q (q (w 0x70c291886b1186 0xce408f8c0911d2 0x20f418783330236 0x38ac01f808106c2) (w 0x24a4699402f807a 0x5fc237837b0756 0x3024043833318de 0x96412e805b1006)) (q (w 0xf401f8e2b005e 0xbe3d587cb118a 0xcd41998c651811 0x1eac01780c30242) (w 0x5143c4876514ce 0x2b9c3e5814b029e 0xbe3688857027a 0xdec470842b1c5d))))) (q (q (q (q (w 0x11dc065807307da 0xcd455581270242 0x206462825b007a 0xdec47084271c5d) (w 0x7c06c8073075e 0x2240438c0904ba 0x30e0408e2b118a 0x344090801f1b3d)) (q (w 0x30e0408e2b0186 0x46c065cdbd1811 0x30220bfce2b010e 0x34400f805b1af2) (w 0x20471580c302fe 0x53c0a287650f56 0x215c09e81350f96 0x342040c02f0da2))) (q (q (w 0x454088836100b6 0x30e2058e2e80b7 0xd84094806517ea 0x7c0108c090666) (w 0x238446280d101aa 0x21c065417f9c56 0x38ac02d817f0226 0x34c479807280b7)) (q (w 0x1e40f788da8197 0x96c66385b90b66 0x1d943d5805b11c2 0x215c09e814f028a) (w 0x16e040802f0da2 0x16c040c1390f95 0x20202dc02f027a 0xbc02d87890296)))) (q (q (q (w 0x17c094402f827a 0xbc32b88b080b7 0x44e1f785988103 0x234a0bfc13d12cd) (w 0xb5c20683870b6a 0x14cc01788b1118a 0x5fc3e581430f56 0xbc458808110ae)) (q (w 0x38ba0c9c8e11c5e 0x23842d988db078e 0x131c1fc88c5098e 0x23140c9813d0a7e) (w 0x1f2a0e1c02f1162 0xfc3d5814312ce 0x131c04088570386 0x231409e81930a7e))) (q (q (w 0x30a0e1c02f1162 0x14fc26381c307d2 0x23140c988e1027a 0x38ba061c02f1162) (w 0x22c447080c3085a 0x86c09440c3805e 0x1f2a0c9c5b1043a 0x30c3b2814d02fe)) (q (w 0x2862061c08110ae 0x16d443f88d3085a 0x57c3b288e10b6e 0x20442b80c30f12) (w 0x3022017c02f1162 0xc8466a408185be 0xebc1d58aa68187 0xeae4cd84da8387)))))))) (q (q (q (q (q (q (q (w 0x21621f4c6650a59 0x14a625384a31536 0x120a299c13d16bd 0x26f454c46d19376) (w 0x2a8a401cca30bea 0x266e279884b09f6 0x2a624dec53d1479 0x110426e4a678bea)) (q (w 0x2a8e59c8b729537 0xf32553cab509b9 0x308c13e43cd87ce 0x2ad6135883a9557) (w 0x202a573c23700f1 0xbfa59cc7750136 0x29ca101c2090406 0x256c03c42099492))) (q (q (w 0x31be22084d894e7 0xb961728cc3105d 0x2cfa661c0b11761 0x26b2663c59507ca) (w 0x33624d6c0970292 0x7cc5804cd98292 0x35a66b488449a67 0x35e625380990905)) (q (w 0x7aa52bca570601 0xf5c0f5c3c30d46 0x37bc26e81ff006a 0x19bc37e830105fa) (w 0x3b42ef87250e46 0x380c2a288f0806b 0xf0e27d8b5283ff 0x2aba351c1ef1a4d)))) (q (q (q (w 0x3845eb4b538292 0x367e69980789a4f 0x2f426b0c5191ac1 0x2ac4c64bd1802a) (w 0x13cc295498d8036 0x10341e289849b7b 0x14b24c2c94d0816 0x13d426d4e2b8842)) (q (w 0x7360e687189c5b 0x138623484e1089d 0x2dca38cca531805 0x28c5f78cb30c32) (w 0x1c844da86ff0d6e 0x9a237dc4410df6 0x136c4244a538162 0x9a2718c3bb0796))) (q (q (w 0x3fc5388e33801a 0xf2c058813b0272 0x38d4545840a9c6b 0xbfc2ce89689517) (w 0x209a4b4c31b16ba 0x19bc3a089691c66 0x4f4296870f0e0e 0x103c20880b10272)) (q (w 0xfa24b4c0dd0816 0x1c14529800d0a66 0x1e644b48e311332 0x212c6e28cdb01ba) (w 0xf2c07f885b1516 0x212c6e28cdb12d2 0xfa642d87991516 0xc040f385c315cd))))) (q (q (q (q (w 0xe4c160885104ca 0x2664718840f001a 0x14ac38787050cde 0x266c42587750946) (w 0x211c09e816d02ce 0x21240588b670272 0x37407980f5104e 0x216c1f48cdb109e)) (q (w 0x126c24f86da87d3 0x266e251852e92d3 0x128c29789c707c5 0x291618a8a4494a7) (w 0x28da545c0e31c59 0x2fc0e582050516 0x1de060834f00ee 0x8c461282131b11))) (q (q (w 0x195402441cb8532 0x9cc0dd8dc28093 0x3622102c8c112c2 0xb02118c2df05d2) (w 0xd2a102c1bb040a 0x23046e1407780ee 0x345a145c2050566 0x256c24286211802)) (q (w 0x1b1436489bb123a 0x129c5828239069e 0x5244718091111e 0x2c449e87870f92) (w 0x81415882b30586 0xa2c16e88550462 0xb841758d888517 0x241c1a5428b8516)))) (q (q (q (w 0x7b40e5830685bb 0x81415982b10516 0xd4c0dd82b90397 0x6dc68b428b840a) (w 0x230411a82b9192a 0x72c678854b03da 0x72e14581f3040a 0x7cc0e581bd1a2d)) (q (w 0xc5c13641cb8516 0x9b61c482d6840b 0x1032145c5b51139 0x37dc42442b1800e) (w 0xd4e2d987a68567 0x241e26383eb0ff1 0x209a600c4c70a7d 0x1fe2612c83f059a))) (q (q (w 0x241c5dc47f9807e 0x1aa483c42d081a 0xac61f380450562 0x325646985b511c1) (w 0x241c29f826d0561 0x94c216840d1772 0x9b437284c684db 0x85416b804484db)) (q (w 0x54206806b0712 0x2bbc3cb42b1885a 0xac2372c78f0f3e 0x10b4136853f07ce) (w 0x50c3d6426d9772 0x3b441d42b190b2 0x360c42543e79142 0x2b165628078920f)))))) (q (q (q (q (q (w 0x267c3a0858b05f5 0x2bbe5a38d268b17 0x3334267c9a1099d 0x26c46594b4784d6) (w 0x32cc4d58bc29363 0x20f404d8a5299e3 0x349e41788310ee6 0x22426c1c4030909)) (q (w 0x37de0488dc592a2 0x231404880a31b89 0x2e261f28b889b8b 0x2a2202bc4a700ad) (w 0x35606880d5076a 0x225a02dc06700b5 0x6403543b58a5a 0x156c2ac864a9513))) (q (q (w 0x22ac0a587828ab3 0x524483455b8f8a 0x2343bf87c1120f 0x221c1b688969c5b) (w 0x26546924e319162 0x36846a44995869a 0x345a6d0c21f0016 0x1e44ad854b0aea)) (q (w 0x2c15a82791b42 0x256c55f8e029b43 0x22842088a529c67 0x352450c88e10f0e) (w 0x2ebc04688ff0b72 0x2441678e3300f2 0x2c05b80ab056a 0x12405882791b42)))) (q (q (q (w 0x1161f58044856b 0xad2089c3e50225 0x14e450542b58ca6 0x33844574539881a) (w 0x38ce2dc80789b43 0x212a71acc4f0f81 0x37344544bf197e2 0x106420d88ae9b9b)) (q (w 0x106e6a480788833 0x165a204c3f10811 0x105c6304e3783e6 0x26847084e399b42) (w 0x1e843e088971a76 0x221e418877f110e 0x38460eb8a2f0345 0x128c71dc09b0909))) (q (q (w 0x2b260f98ac89c7b 0x251e21484e5128d 0x2b3a4abc957081d 0x255c1bd44cf899e) (w 0x3906006840c9c7f 0xafa2ebc5d71a49 0x10ec24042b5856a 0x390e2e188aa9a4b)) (q (w 0x3916006800b04d1 0x161a480c1bb1201 0x254c2b98ab70c5e 0x138c3228bdc9c8f) (w 0x151c55885eb19a2 0x392658d8279079e 0xcc41968cb70cb1 0x164c399830d01fa))))) (q (q (q (q (w 0x391c7248a511a0a 0x2c42068957081e 0x2c6c13c8009016e 0x135c1da4e4b9c8a) (w 0x1b143658999131e 0x33a409e8d4f0876 0x284c314813907d2 0x116c196865901fa)) (q (w 0xc3461180dd1926 0x2c6c16185930e66 0xeec0dd8079036a 0x391413c82c114a2) (w 0x17ac0e78cd0876b 0x39242088589076a 0x7047208957081e 0x2c6c13c8e4b0582))) (q (q (w 0x304447f43b59c8a 0x391a22dc5450b26 0x103c22d8e490382 0x391413c840d12ae) (w 0x2c6c1da864f19a2 0x21e402b8880876b 0x83443b895305d6 0x3744d38bdd145e)) (q (w 0x7ec362890316a6 0x524701895b00f2 0x2c43bc886f0f76 0x9e413480ab016e) (w 0x21f458d82c31c8a 0x23c202bc049108a 0x1241da80570382 0x7ee57a807880af)))) (q (q (q (w 0x1eea1daccd5069a 0x16cc429445b9ba6 0x18a611b8e3289af 0x384434ccc930d31) (w 0x75c13c89a7041a 0xaec1608bdd0532 0x253420642bb84f2 0x21de0df8b9690df)) (q (w 0xada15ac2b50571 0x21e605581b505d2 0x2bd60da82eb0569 0x1bc03680150311) (w 0x1a6634c81a28313 0xd82368c6d10d89 0x1d5a5a9c25d05e2 0x147c3cc87b70282))) (q (q (w 0x308e1fd8de08283 0x2d4a483c0bb120d 0x4fc69d4b53830a 0x33460c08d60827f) (w 0x382a66ac3f31bb5 0x61c1364ce986de 0x334e56c8cd284db 0x732349c1910d25)) (q (w 0xaf456841cd8a9e 0x8ee1a3823a857b 0xaf21b9c37319d1 0x7cc5c842bd871e) (w 0x33a62608b8c8a9f 0x324a69dc173026d 0xa72195c32f0656 0xe4c4b78c4903be))))))) (q (q (q (q (q (q (w 0xcbe52d87b2853b 0x29b252dc22311d9 0xb4449a4a6d8932 0x23e434f840a9ac3) (w 0x23e663380788d3f 0x28fa248c4410921 0x266c3ba4c678882 0x2254279877c9337)) (q (w 0x11f4297852d0946 0x361c6d6877e9ba7 0x1dcc16d883e9b5b 0x1b5c0ef89209bb7) (w 0x1f3c4c987b68daf 0x20aa490c7bf0f6a 0x1eee3dd887101da 0x2cba336c66d0d7d))) (q (q (w 0xa1403e4b2f83aa 0xa162f3885880fb 0x2022197c32f0f99 0xb3447145e7984a) (w 0x14b2612c81f10aa 0x11c430a4de18756 0x382e1668bc28c2b 0x1d3a708c31719b1)) (q (w 0x24843db87c9049a 0x276c0ed8ba69243 0x13cc44141af835e 0x1e5c190884093b7) (w 0x404092432193f2 0x21c64ed8870974f 0x276e44085c111a9 0x2d7a720c391157d)))) (q (q (q (w 0x11442754e4782d2 0xc5c014445189d2 0xf561ea86308053 0x2152724c5bf10a5) (w 0x39364298e4b8b66 0xc02727c39312d5 0x110413584dd133a 0x164c2ba896a9ca3)) (q (w 0x4e42078009046e 0x2702729c1390016 0x344ad4e5584ca 0x7bc59782629caf) (w 0x12409c8067171e 0x235c3288850971f 0x19bc17f8cdf13f6 0x337e455852f0e1e))) (q (q (w 0x8d272cc65111c9 0x23c06b4e5b801a 0x285c66f819b03b6 0xd7c29e8263031a) (w 0x19c208813d12ca 0x30a4003813901ba 0x396c006823703ce 0x23e68b800b1cae)) (q (w 0x5b406bca17089d 0x36846224cdf81ea 0x5e40b888af0f0e 0x1ea43b18a4510aa) (w 0x337c04785b5103e 0x10140338b8f059e 0x8e41be80dd0822 0x345c72b89651cb6))))) (q (q (q (q (w 0x2c09c813d0722 0x23c4006823703ce 0x10162da88d6811f 0x192c16a8a4591ca) (w 0x5ac086846b12d6 0x102c07f844f03f2 0x8dc0f3808f17ce 0xe44006813d09c2)) (q (w 0x395c4b2800b0272 0x396c11c80dd1a2e 0x125466f408f91e2 0x11ae09c81690a72) (w 0x14e665f8b551a09 0x16c0d182931a09 0x11b42c9853904ae 0x113c11b8c2906f2))) (q (q (w 0x2c1409884e108aa 0x11ac05980090162 0x1034207895701fe 0x23c468b808f14a2) (w 0x3264474408f91fe 0x212c0ac875c8263 0x21120accbcb0f42 0xb921bcc855082e)) (q (w 0x13f2235c483136e 0x1056295852f082a 0xbec01881fd0d25 0xb6c3e644e185fa) (w 0x95c60945398eda 0x6fc49f49b784a6 0x24fe4f787c912b6 0x1f2a5e5c01517c1)))) (q (q (q (w 0x26745324c458d56 0x132613584c89933 0xd8229ac4410a69 0x16cc41c4cdf85de) (w 0xa6c0694e5d9076 0x33043cb429b81b2 0x38665e882f01c2 0x211265ecdcb025d)) (q (w 0x1d4a18ac79b062a 0x1d6a660c80b029a 0x204a6e5c849029a 0x16d43d24d5f9abe) (w 0x1f240a187a89cbf 0x1f34253876c9cc3 0x1e5402487989cc7 0x2112732c2d105b6))) (q (q (w 0xbb4588445b88b6 0x86410787329ccf 0x39a61c088808433 0x120a732ce650ed5) (w 0x2fa64dd86af17d2 0x39ae22484b50925 0x15141c58c511b8d 0x1dfc0ae87748717)) (q (w 0x5543d04c518ed6 0x205457587c09b8f 0x2f940e1837a9cdb 0x2f9665488268387) (w 0x1a3c35b89110556 0x14bc2e686209953 0x824654870f0e72 0x16e403c88591016)))))) (q (q (q (q (q (w 0x241c42c84af10aa 0x1dd440580970a46 0xaac6598be49953 0xde25f2c0970d6e) (w 0x1c3c297841117ce 0x12bc654884917ca 0x241c104880b10b2 0x21521bcc7750a46)) (q (w 0x12bc39c86210b9a 0x118e1d2846297cb 0x4bc06080bf009e 0xf645f2868f0cfe) (w 0x210c426852f0a56 0x148c48384af0fae 0x8ac1554907812e 0x1e4483870f0d6e))) (q (q (w 0x21643ba809706f2 0xbfa1bcc2091016 0xc8c18449079696 0x1f4619187d08613) (w 0x21543b1814d0f91 0x2f961768cf29697 0x37ba654ccc10f65 0x2122660c4410df6)) (q (w 0x17d45b94cf394aa 0x15b43168a9e9cdf 0x35fe00a8d7e8adb 0x135a14fc29f024d) (w 0x24cc42480dd14aa 0x1dd471684a314a6 0x4ac42780910156 0x2ec2738c0491096)))) (q (q (q (w 0x1e442981c112b6 0x39c42dc85b312d6 0x1034208842d10aa 0x211c727804910ae) (w 0x317c7194e718092 0x393c206806310aa 0x12473887b716be 0x4f45af8e2c80c7)) (q (w 0x28644b54c5f8092 0x124425842d1c9f 0x1be409e899a9ce3 0x18d24cdc04916be) (w 0x128442c82ed0c0a 0x392a302c0490932 0x30744b54e4b8092 0x148c0248e2d1ce7))) (q (q (w 0x150c2c286049ceb 0x1242948775183a 0x266c73a852e8a53 0x259c73a45298a52) (w 0x1616291813d18be 0x3fc1e5844b1385 0x2c472383e90276 0xfec02b8049109e)) (q (w 0x1816739877487d3 0x1edc4138799027e 0x2abc302413f8092 0x124413884901da) (w 0x266e28689408c0b 0x1edc09f86050896 0x1c3c347858507d2 0x253472588530a52))))) (q (q (q (q (w 0x15c42784110856 0x39c472783fb0092 0x18e024884700c6 0x2954225899b01f5) (w 0x3b426e413f86e2 0x10ae587807887d3 0x10ae21580491c91 0x3740768cdb0f6d)) (q (w 0x73c32545298092 0x2b4c220885b10ae 0x2a7442a41cf89ba 0x128c0e789990e0a) (w 0x5b408787751096 0x4f407f8167021a 0x1d5c0588b5f0276 0x8dc2c883bb0b12))) (q (q (w 0xf2c42485290376 0x35d2087c049104e 0x2ac43c82b705be 0x2bdc180877504ca) (w 0x124427868f0cde 0x6dc4b541cf83ce 0x215c2f882750346 0x1bfc26e843b0882)) (q (w 0x14a408787b7039e 0xeec1e585931092 0x8d44138757109e 0x1240dd823703de) (w 0x30844b5410f8856 0x6de0cd81df04fe 0x6dc6ba82df057d 0x272457b87750156)))) (q (q (q (w 0x213c13283010d7e 0x79c11a88270eae 0x6de02481bb046e 0x25aa0e7c04904c5) (w 0x6dc0e781db195a 0x6ec11b81ef046a 0x102a0dbc42b0092 0x6ec11a80b1171e)) (q (w 0x73c0db87b6839f 0x43e087842b0092 0x213c06e852919e5 0x124413810f0092) (w 0x1246a2410f8856 0x43e08781b780f2 0x18c087895d036d 0x33aa0dbc049108e))) (q (q (w 0x15c024854b17f2 0x18c08781b707f6 0x345a031c049108e 0x73e2a5810f97f2) (w 0x340058bcd0b35 0x141c52884510a92 0x9fe1fd80570796 0x540f0827305ed)) (q (w 0x12400782c1057e 0xbde23380d2856f 0xfec02b827f039d 0x22b42dd88aa839f) (w 0x10ae31782b484ff 0x238c04884a706d9 0x1e1c13288e11142 0x150c4a985b9195e))))))))) (q (q (q (q (q (q (q (q (w 0x155c62e819903c6 0xb3c50c81c10856 0x15042a5895d00f2 0x15c1c98bfb17f2) (w 0x3292294c1cf07f6 0x22221b7c36f0762 0x153444c88c31832 0x128424043b18aa6)) (q (w 0x1d9c63387688a87 0x257447f45538eb6 0x103c0e78957079e 0x2cca2abc5291632) (w 0x25746e18abf04e6 0x2d7c37342738376 0x1efa2c2c049027a 0x67413145f19b96))) (q (q (w 0x8dc139823503da 0x155c47f80490376 0x22c20cec529039e 0x2282139c7cb1266) (w 0x23843c3888f14a6 0xae413285b91c62 0x317c44981e31ba2 0x73c208842d18ba)) (q (w 0x150460e8bfb00f2 0x70415b809117f2 0x28640ce88ff0726 0xdbc2c342b791fe) (w 0xdbc5fd8d1686df 0xadc0dd895b1956 0x2fea0e7c19d039e 0x73c47f81c10856)))) (q (q (q (w 0xad465b810e856f 0xadc0dd895b1462 0x226a087c19d039e 0x193428a88cd0ffa) (w 0x20d464983770946 0x18c0d18cc90f02 0x43c33c8c29059e 0x317c0dd82350472)) (q (w 0xc844eb8886833b 0x8742ca41cf9426 0x16d46d0421d880e 0xb3c19081cf0d86) (w 0x101c2048042856f 0xcfc08082b71b32 0x19340c5826514a2 0x2fec64182b91632))) (q (q (w 0x6740ef81db1956 0x19e461480630092 0x8e411b81e7021e 0x67662f81bb046a) (w 0x28f4033805f0241 0x66c11a804904c6 0xae414a82bf0bfe 0x40461481bb05c2)) (q (w 0x6ec33c8b1914a2 0x43c0ce82e11906 0x3474267876c8243 0x221c44a8d370946) (w 0x18c0908321039e 0x317c11a8239059e 0x99415f80911906 0xb8458c8a510572))))) (q (q (q (q (w 0x6ec0878679033a 0x4860dd8be50c9a 0x23fa0cec3c706d5 0x73e5f281210382) (w 0x1f244578bbf0f0d 0x307c33c8d5a856f 0xe4c0e083fb00ae 0x29442a5436f97f2)) (q (w 0xdde5fc839306de 0x2dc5cd82bd1bad 0xf9c15b42bd8382 0x16e416787c91b42) (w 0x4840e78e2d00f2 0x330c02484110ca6 0xaf4087836f0382 0x24420e7ca1906ee))) (q (q (w 0x2aba15bcbc3120a 0x4b63c687cf025a 0xaf63e28d571139 0x282c00780650819) (w 0x48437080b70722 0x23fc32981bb046a 0x2e244f34121839e 0x541c88aa1129a)) (q (w 0x4f40248b5f1b9a 0x358a0e7c0ab16ae 0x11bc02d436f85be 0x1ac4a6808901a6) (w 0xdde5f0803d0426 0x3c04483890995 0x68c0da898d0dd6 0x37f46e6836f06ee)))) (q (q (q (w 0x161400a81cf16be 0x2ac0908049027a 0xbde23682f6839f 0x8d20e7c1cf18bd) (w 0x9e4682436f922e 0x1f0c0a187a286ef 0x9b40384389909e 0x4f4204c42d002a)) (q (w 0xe240a08df91bfa 0x16dc3cd442b8092 0x132e2db87a888df 0x147c09e87a30811) (w 0x1e3c1a28dfd1bf6 0x48423745158f36 0x16dc4bf451f8f52 0x1e7c27684e90a53))) (q (q (w 0x194c3d089930a5a 0x2f14365898f0f52 0x19543cc864d0f5e 0x162409582f901f6) (w 0xeec50986e48aaf 0x105c3cd840b17ce 0x194c3d085570822 0x266409582f90f52)) (q (w 0x19343d78bc50d8a 0x1ea41a986550f32 0x1e46248e5e86a7 0xd4c120c2390482) (w 0xd4e32a87990f52 0x19543cc82410f51 0x1e8467f85288483 0x1b2c4c787a90ca6)))))) (q (q (q (q (q (w 0x1e6432687af178a 0x34dc3fe45298caa 0x132c3cd897f169a 0x1e8c294874d0df2) (w 0x19343d786530f42 0x38f2265c6550f32 0x2d34207879d06fa 0x26ec3b5846f0f46)) (q (w 0x11be3d78bc50d8a 0x37416a81e717d9 0x132c2378cd70df2 0x1ea432987a10f4e) (w 0x19543cc864d0f5e 0x90471987a90b66 0x1e543d483530f1e 0x1be462842418a3e))) (q (q (w 0x9046fe816302b2 0x19543cc86530f42 0x1e467c87a68483 0x1e5c3d485b90b66) (w 0x294406b42418482 0x397a06bc653081a 0x2a32120c7a90482 0x2c2c16743538336)) (q (w 0x1e6c14e87a488df 0x16e42db85b50f26 0x1e6c2e087a48997 0x14a60048ba28a3f) (w 0x161a2abc1bf19ed 0xd3a0f2c3b703ca 0xede36686b714b6 0x11be24c84a108dd)))) (q (q (q (w 0x1b1423f8a1d147d 0x132c3d4447f99e2 0x174c31d42418482 0x2f3c09d43498692) (w 0x2ac61c44cb8376 0x172c2e8870a8b0b 0x17fe4c88bc28ba7 0x18161c78b831c7d)) (q (w 0xb0459782911ae9 0x1bf426a46c39906 0x1bae13a8d048dcb 0x3fa361c22d0d85) (w 0x2cc09c813b02d6 0x33743e885488e17 0x1e060f98a591816 0x215a3c9c3310e65))) (q (q (w 0x60e0c181811c52 0x2444e08dc51041 0x1b1443f8903025e 0x1e5e42b834d0b6e) (w 0x2c004807b0ae5 0x1e7600a80d101b6 0x29423d1cc630a5d 0x47406d47c38016)) (q (w 0x20d632688e68ffb 0x2b4a43cc0ad05cd 0x59c4b348878776 0x7cc61f8c949113) (w 0x16dc14e887e9137 0x23842da88d30c9a 0x21e444849179a1a 0x238243cc4990942))))) (q (q (q (q (w 0x310c4a9c8db0b66 0xb44155495d9a1a 0x16d414e88d292ff 0x14b24c6cd0d1c5e) (w 0x1d940c388b10a02 0x1e2443f83fd0096 0x263c5678ccd1b8a 0xbfc41086bf1392)) (q (w 0x8cc11a81e7037a 0x37c18d813d1a1a 0x1eac41e88e9192a 0x1e5c47041878f96) (w 0x1b1435c82fd04ca 0xc6c6868345069a 0x10a23cbc23901be 0x25045f388b11936))) (q (q (w 0x1fc27681310a02 0x2b3c267868904ca 0x16dc46d887f1b8a 0xd5441088e10b66) (w 0x215c0248c0b06b2 0x23140c38c950f2e 0x37c474813d1a1a 0x1fe41e87ab0f96)) (q (w 0xd342968c8d10ad 0x26643668705030f 0x268c26d85c90dfe 0x2f9c451813101c6) (w 0xc6c09e840b0776 0x1eac2d988db0472 0x2954451435591d2 0x231406e80e306b3)))) (q (q (q (w 0x9c01d81ea8f2f 0x42c17f84db0402 0x9e340899f13ca 0x4f43638707030d) (w 0xbfc0f38c3e8077 0x236c3cb803b133e 0x141c09841879a1a 0x236c1aa8411030e)) (q (w 0x8e42da85b311a6 0x4c647487ab0636 0x61e2d9879711b5 0x215c3b2824d05aa) (w 0x5e609e817902ee 0x267c39f8b750075 0x4f417f85d30d72 0x5e44588501030e))) (q (q (w 0x2384098823303ce 0x20f43d5831b1a1a 0x238201dc07f11d2 0x4c643f807f8b6e) (w 0x4c20bcc4a71c75 0xe4c348403b8076 0x61e0808a510796 0x194c29f84c70411)) (q (w 0x10b408284ed1c4a 0x236c3b2863f11a6 0x16cc12685cb0b6a 0x238442b834b118a) (w 0x11c0498a3683d7 0x1d9409782d3048a 0x5f40c087cb0f12 0x21ac3f1803b02da))))))) (q (q (q (q (q (q (w 0x4c2049c2f91186 0xd2c0e4809303d6 0x1ae44e486c50e7e 0xb5418b82ff0d7e) (w 0x24e31b865710ae 0x2f9c07a8a15030d 0x13cc45183cb09d2 0x26320c3c63709da)) (q (w 0x61a0f5c8e10caa 0x140446d87ab03de 0x343447085d30b66 0xb5418b82390466) (w 0x22c409881eb10ae 0x80617c8d0d0126 0x806100891711d1 0xb4e25788790f11))) (q (q (w 0x20216ac60d08f5 0x2e54603408185d2 0x20459a43559a1a 0x26405187891042) (w 0x3022040cd0d0122 0x24c41e447b999e 0x24e68681e703e6 0x28c0408d151041)) (q (w 0x4ac68682730b97 0xa4614889c08c1b 0x12be3c484af1069 0x34346998bc31079) (w 0x21fa31fc2cd005e 0x105e2088417081a 0x14b41aa89fd0699 0x1bfc4cc86cd0e0a)))) (q (q (q (w 0xf2c4518a8b09ea 0x343411b8c9d0776 0x40c17c8239005e 0x2b4a081c9530262) (w 0x23da1aacbc50dee 0x193447088e71492 0x23a464a84af13e6 0xd56686802f06aa)) (q (w 0x228c1aa81eb10ad 0x8dc64e83bb0796 0x22244a982391a1a 0x8040f381030f56) (w 0x3432081c131005e 0xe4c55f42019136 0x3464662813b01f2 0x335a1aac95d0402))) (q (q (w 0xd5441e810301ba 0x10443d18890895f 0x1b2c4c78a3d09ee 0x5ac42b82cb069e) (w 0x2c43cb88210f56 0x12bc3c4807f10fe 0x3744a9813b026e 0x8e41aa883d0206)) (q (w 0x325203fc523005e 0x1fc081cd0d1892 0xd561db86f480ff 0x37da1dbc8c514a9) (w 0xbc46282730c1a 0x21fc03f87cb0a46 0x23842da88d30b6e 0x94c04089b884e7))))) (q (q (q (q (w 0xdf41c787651122 0x343413984170842 0x40c03f87cb005e 0x16d446985b710fe) (w 0x204534427391c2 0x1d94448874704a6 0x10842928a21051a 0x10442e4841d083e)) (q (w 0x1f2c01788c310d6 0x1934474810300fe 0x21fc13982d311ce 0x16d44698d0d0b6e) (w 0x344c0c3408191c2 0x1eac1db83cb01ee 0x1acc27985011146 0x40c03f87cb005e))) (q (q (w 0xb4c473864d11d2 0x234c2db887f04e6 0x20604088e10b6a 0x24417385cb1121) (w 0x234c13984990102 0x23842db85b510fe 0x20603f87cb1a1a 0x3b445183cb1a25)) (q (w 0x343410984d1107a 0x374081807f0f96 0xa4c23d41038102 0x34340f984d1061a) (w 0x40e081808101ba 0x40c41e80ed06b1 0x37403f87cb118a 0x14ba03fc1310102)))) (q (q (q (w 0x26d438284851792 0x254a040c68b1206 0x7542b9407f80fe 0x1094394410383be) (w 0x40c6ba8c3e8263 0x16dc43f838f06a6 0x23844488d0d118a 0x21fc21689ea830f)) (q (w 0x22c432b81870b6e 0x61e470889100fe 0x34340c38e151121 0x9ce03f8e20830f) (w 0x236c1c784290e51 0x12c42db85b310fe 0x224447081871522 0x61e03f88b1118a))) (q (q (w 0x1b14076890315ed 0x2f143b287890f96 0x60c0c0817d02da 0x1fc458802f0076) (w 0x8da01dc8e9107a 0x295455980dd0126 0xbc68688c514a2 0x11f43a1807f1162)) (q (w 0x16dc43f88e9030e 0x4dc3e5418191c2 0x34320c1c0dd01da 0x35c409c428d93e6) (w 0x1abc4ac87cb046e 0x18fc16686c51206 0x60c049828d1042 0x215c0c088a30076)))))) (q (q (q (q (q (w 0x22c401788e903d6 0x20f40c38d0d00fe 0x193c470827311ce 0x254c100807f1162) (w 0x26ec6c1402f992a 0x129c310872f0077 0x15dc65b884510b2 0x15d43ba8847036e)) (q (w 0x2ac49e8c290ae6 0x32b404882c30016 0x22340de80491382 0x21540db89d280ff) (w 0x110401a40938092 0x305410b89e08303 0x9d44f181df1aea 0x6f4024884f1842))) (q (q (w 0x2dc5d8407f80fe 0x24c03f888d037a 0x393403fc0490fda 0x16e44b580938092) (w 0x61e2db87868307 0x9ac01a41b78ef2 0x10ec3b885410efa 0x2c2c5dd8e191472)) (q (w 0x1e143c180790ef2 0x16cc2da85b90b6e 0x1e414e877883bf 0x16d42dc85b70f06) (w 0x2c2a0f5c7870ca6 0x2d643b7420188a6 0x1de4680878284e7 0x19e43c385b70b6a)))) (q (q (q (w 0x4e407980090016 0xba139c273026e 0xa4e1be828d983e 0x273a102c4f30409) (w 0x2d3a169c4ef09e2 0x1fe44ab430d827a 0x9cc6284359884e 0x4f43bf8d85068a)) (q (w 0x2dec11082fa84e7 0x2ba4017422184d6 0x105e6c98782876f 0x22ca20ec9af005d) (w 0x107e3e68767029e 0x207a213ca170819 0x14aa23dc7870136 0x322a1aeca9d06ba))) (q (q (w 0x7aa253c77f0136 0xeb454b44af812e 0x373c46a43ad822e 0x51432b88b289eb) (w 0x2552158c7ad0562 0x83c0224525987e 0x10b4136806f0466 0x4f41c481411772)) (q (w 0x16e42db8079108a 0x11642a8dfd1bf2 0x7942c381e301b5 0x9040a1804483c7) (w 0xec382420f8d56 0x24459a403b8146 0x172e13987748713 0x94c12b8dc9136d))))) (q (q (q (q (w 0x1d7c0a688508c1b 0x207c57787a88c7f 0x1f2447287871142 0x8541098b6c8d03) (w 0x1d3c0a4874a842b 0x57c0a6876c8d23 0x16dc6d7415f8d22 0x24e0498dfe8d23)) (q (w 0x1aae076831705f9 0x72413582c509c1 0x100c1fe8ac28393 0x26604c84a30807) (w 0xba13ec5d504f9 0x277c18044e193c2 0x1136226802e8def 0xba13ac275005d))) (q (q (w 0x17ac017427784ee 0x17b62f6802e8bd7 0xba2f7c5ef005d 0x175430845458a8a) (w 0x184e2ea86128c23 0xba2a5c5d50a95 0x178401745e38bc6 0x114e2ea84528bc3)) (q (w 0xba304c609005d 0x112c01744498892 0x11562ea84548897 0xba140c5d50501) (w 0x29ec017427984f2 0x15262ea85488e53 0xba3a3cab1005d 0x2c7c017474b954a)))) (q (q (q (w 0x9a6134802e8e9f 0x2dda3b2cb7d005d 0x24ac017476f8baa 0x1e5e55d802e8f13) (w 0x2e923d1cb7f005d 0x17545d947ab8baa 0x1f8e2ea8bc08f97 0xba3f6c5d51741)) (q (w 0x10f401744d389a6 0x1fe62ea8b6e887b 0xba3a1c5d50e85 0xa5c017482195e2) (w 0x20d62ea8bb0852f 0xba41ec91b005d 0x147401746078c0e 0x180e301802e8a3b))) (q (q (w 0xba423ca07005d 0x2bec01746758cea 0x215e5c6802e909f 0xba435c5d5192d) (w 0x2b7c01748799636 0x1cce399802e90ff 0xba446cb85005d 0x29fc017489197be)) (q (w 0x228e5e9802e9137 0xba1d4c3a9005d 0x182c01748b19942 0x230e682802e8c17) (w 0xba462cb17005d 0x356c01748d393ea 0x23862ea89fe91b7 0xba133c267005d)))))))) (q (q (q (q (q (q (q (w 0x175466948e79502 0x222e445802e91d3 0x375a48bc5d519a9 0x29dc017491b8baa) (w 0x254e2ea8b509257 0xba477c5d511dd 0x11cc0174117822e 0x253e4a7802e88e7)) (q (w 0xba323c5d50c8d 0x1754555495d934e 0x26462ea8d26931b 0xba4cdcc21005d) (w 0x15c01749a397ba 0xf0e1e1802e80af 0xba34cc699005d 0x17545ce42bb8576))) (q (q (w 0x26be2ea8bfc934f 0xba4dacce9005d 0x17f401749b79c8a 0x11462ea84508bfb) (w 0xba10cc219005d 0x1e4c01741af835e 0xe2e1c5802e8f27 0xba184c309005d)) (q (w 0x1bac01747d18fa2 0xec62ea83b08dd7 0x16124ebc5d51871 0x39ac01745858baa) (w 0xdde1bb802e93bf 0x80209fc13f005d 0x175425342018baa 0xeb61d6802e894f)))) (q (q (q (w 0xba107c20f005d 0x352c3ab402f83fe 0x17564af883a83ff 0x369a4f0c5b7115d) (w 0x132a454c8a9169a 0x289c70144cb8166 0x380a4f1c26300c2 0x256c0f689e303ba)) (q (w 0x2cc09c8237046a 0x19c20688f083bb 0x151c18285ea93c7 0x6344f18a590466) (w 0x2a1c2608627135e 0x7740df800d145a 0x13dc07c8e1b0ca6 0x1a620c6c0b30272))) (q (q (w 0x151c0f683050c16 0x17aa0eeca590466 0x189e183832b0c8a 0x35ec36682cd1a65) (w 0x2b5c3878849114a 0x4f406e88a90a56 0x6fc2658011031a 0x2cc09c853b0932)) (q (w 0x13dc07c8a870876 0x192a265c00d145a 0x17942ac81a3042e 0x8b4313830304ee) (w 0x132c2768a1303ba 0x28b4543853b135e 0x386c0df800d0362 0x2cc09c84f701f2))))) (q (q (q (q (w 0x3904701418d831a 0x3e40c6895b0363 0x3e40d8418d89ee 0x4e40c68ac909ee) (w 0x35cc381418d8166 0x33c03080228363 0x3c2b983b30206 0xe543508139046a)) (q (w 0x32ca011c0b3037e 0x2292030c6c50d5e 0x227a067c8970942 0x404093410398b2) (w 0x7760b18272824f 0x1f1a116c5b71055 0x202a139c7a7028a 0x52c26f43038cae))) (q (q (w 0x132e08d80688767 0xdec42b84b10865 0xea64a783a907ca 0x1eca29dc57d1029) (w 0x195c0088815028a 0x11dc06a45598f2a 0x1b5440540d586ea 0x14fa23bc7950ab2)) (q (w 0x34e22acc4c70ffa 0x202c12c87e9147a 0x4f406880a5152a 0x4cc54a880a8afb) (w 0x21c0888c6d0bcb 0x1c401f85590afa 0x11dc09e881900d6 0x4441b085e48ab3)))) (q (q (q (w 0x15f623b813d0236 0x4f42be801301b5 0x35ac625405f80be 0x20641f8805f098e) (w 0x35aa02fc477027a 0x31b22becc4b0a6e 0x29454a45e58666 0x16c2f2880b0c4f)) (q (w 0x206406d80d111e6 0x2a522f2c477027a 0x21c636880b0df2 0x17c034857d0bca) (w 0x11dc09e88190ab2 0x1fec065812880bf 0x206417782f118da 0x3340648477027a))) (q (q (w 0x156656e8a948197 0x4a40ed82990fe9 0x312c28c8a2500e6 0x11dc09e88190ca6) (w 0x334064855906ea 0x2a52039c80b00be 0x1cc26385198272 0x17c064813d1032)) (q (w 0x131c2ac40739016 0x20644058073007e 0x1ce02f80c908ee 0x1cc33b803d0195) (w 0x4ca039c05f08ee 0x4f405280d30222 0x742064c47700e6 0x207c40c813d0812)))))) (q (q (q (q (q (w 0x19dc40580c9152a 0x32602f8477007a 0xa643fa81db00d1 0x194c28b8a250252) (w 0xd143138477027a 0x31602f80c50192 0xbbc065cc6d00d1 0x312c3134111827a)) (q (w 0x44440580c500d6 0x32402f813d1032 0x1ac625851880bf 0x34c04480c91032) (w 0x11dc039813d00be 0x314065880a818b 0x1cc064805f0536 0x300202fc015027a))) (q (q (w 0x8416b803f00ba 0x1d4c32b853a8043 0x44654405d80be 0xc0a02ec05f00ba) (w 0x1dc400887b30292 0xecc40a405f80ba 0x17e02e877100be 0x1b6440086530539)) (q (w 0x1ce40f85b90fd2 0x20a062c3bb1079 0x151440d40c98792 0x1ffc2da87e919de) (w 0x33ba065c81f0b72 0x28ac65941118a8a 0x2d0c30e413396e6 0x6b415341d1859a)))) (q (q (q (w 0xc0e0b18dc6854f 0x172c1818c7b1095 0xece6c387c08607 0xf8e22089e907c5) (w 0x11de3cf8145112d 0x16d443989a51155 0x16ec40d45198b6e 0x193c3a7453b903a)) (q (w 0x10f621e844d0972 0x35b225cc09b1965 0x39ba2accb7b1456 0x7cc2a5457d8e3a) (w 0x20ec1de87a88bcb 0x6e00d80d08c4f 0x129a084cc990211 0x129e379898f0a56))) (q (q (w 0xd2a322c4410d49 0x179422b4677859a 0x26341b045e5987e 0x179470146998092) (w 0x216a2f2c07919f2 0x1e236ac3211506 0x16d4460471d9c6e 0x1dc42aa88b88ee3)) (q (w 0xb3425088f68aab 0x1fa605b89d68ee3 0x398a3fac0b71235 0x120a3fdc0ab0242) (w 0x14e42bb871b8e36 0x1fec0908bfb0f9a 0x1243db843b0122 0x1ef60558db50f7a))))) (q (q (q (q (w 0x1ef43fdc48b0dc1 0x1cee39d852c8f7b 0x1ff609e81230281 0x206648880ed154d) (w 0x2944454cb0f1975 0x11aa45cc7fb021e 0xb3c0c588930246 0x38452089648317)) (q (w 0x29c432781230642 0x1b42070c0430316 0xb0c5dc834f1126 0x9d437582b90b26) (w 0x79c0708cab0346 0x2c3c6088c290472 0x40416788ff046a 0x10ec0488121021e))) (q (q (w 0x18c00487bd0092 0x113c2368375184e 0x15543fd88b908aa 0xa346f240e18156) (w 0x48e227845506ea 0x152c55b844b06f5 0x15d45288a3d12ae 0x384091818b8aaa)) (q (w 0x57a070c0090ff6 0x3840558e2d12e2 0x3863fd804900c6 0x48e44b88191061) (w 0x215215cc42d1619 0x121c167446b82a2 0x38600580e08da3 0x62c0058a511a2d)))) (q (q (q (w 0x209a375c00b0012 0x24b236ac6d50642 0xb923dec37508d2 0x76c3fe80db02fa) (w 0x82c13181010086 0x24458282371886 0x229a0bec0030012 0x193c3fe8bc51032)) (q (w 0x240c11c80430d8a 0x10ec0be8b051852 0x25ac1dd8c4508da 0x310c4b281010cae) (w 0x103c1e7828d11fe 0x24405c831d184e 0x1154004844f06ea 0x5f6070800b0dd6))) (q (q (w 0x2064105c28b1141 0x5f421c8a3c8ff7 0x1bac227837506e2 0x1ff6489885882fb) (w 0x103c20883bb0e75 0x120a39dc00b147a 0x22e6250859f8b3e 0x3672460c65112d5)) (q (w 0x310c0a8859f1032 0x311404888ff1182 0xdd41e78009051a 0x2c20783bb089e) (w 0x5f415c8a3d0822 0x10ec07082cf0172 0xc7461384550c9a 0x22e442449138dd6))))))) (q (q (q (q (q (w 0x248a45cc8a5112e 0x193432888b91226 0x241468c450122 0x103c2278375079e) (w 0xae451e84110016 0x309c22a80b902fa 0x38416786eb063a 0x271c2c749138876)) (q (w 0x235c250892d8906 0x1c6a4c6c5b511aa 0x12842bc8bf31312 0x263444e88a51172) (w 0x239238dc2cf0122 0x1c6c4508bc7125a 0x1c6e16780911246 0x215427981510e75))) (q (q (w 0x20da45cc8a111ca 0x16d44b58b211886 0x195420284f311fe 0x28f420888b90516) (w 0x1954005840f0776 0x3114489871b1246 0x103c20883cf051a 0x2c004843b147a)) (q (w 0x11b41ba84550006 0xc7461382b9089e 0x38405c86eb02fa 0x1124247886e8173) (w 0x2e20bec5550172 0x13cc39d428b815a 0x1c6e14688fe8dd7 0x20de05c848f0012)))) (q (q (q (w 0x310c62287fb12c9 0xa3420783bb106e 0x5f414588110012 0x2e4247843b0122) (w 0x1efc627873a82fb 0x109c3b7473b8f82 0x2e4245848f02fa 0x16d440c88a0884f)) (q (w 0x23fa3fdc09112ca 0x22aa3fdc7fb1886 0x1fec44e88d70dd6 0x1cec247840f0776) (w 0x38ca3fdc43b0172 0x239442088379886 0x21be04888190dd6 0x48e45788370245))) (q (q (w 0x2282437c09110de 0x2dac2c9886f0c52 0x2421d873b0ff6 0x2e4247840f0776) (w 0x1cee10380788c53 0x103c2da85b9113a 0xde43db47fb9142 0x194410487fd11ee)) (q (w 0x2442dc80791886 0xb4403b885486f3 0x1e1c47180eb0ca2 0x207c45f88690fc2) (w 0x266426e83790f92 0x1c14366868f0cfe 0xde6048852f0e1e 0x16d42dc873b1215))))) (q (q (q (q (w 0xeec1bc890f081e 0x1f021bcc7fb081e 0x18a432683790246 0x2884208840f0776) (w 0x38421d80910516 0x48e05c848f02fa 0xde63da814b0ee5 0x77e0a581df0f0d)) (q (w 0x16d42dc873b0ab5 0x1df20efc1df0f92 0x23fa314c7bf0296 0x16c34c859316d6) (w 0x77c1bc8c43064e 0x38b409e846d1b0e 0x109c1458a21081e 0x1dbc004812308d2))) (q (q (w 0x2e40be848b091e 0x29944ce84dc83bf 0x2e9c418830f01da 0x225c4578dad106e) (w 0x103c1dd81df0f82 0x48c09e805f0516 0x11a423680e10876 0x122c247817d0ede)) (q (w 0x2e42478a510172 0x245b58d168247 0x2e422681230a96 0x48c2478abe82fb) (w 0x1032091c0b902fa 0x2e42478abf15e6 0x235a0bec5550246 0x25943e2881b168e)))) (q (q (w 0x1ef434082410b6a 0x10b421d864f0a7a 0x7ac214844908da 0x404103855512b6) (w 0x10342078a5112b6 0x10b42dc89f683bf 0x103405681df00f2 0x123c070800902fa)) (w 0x2cc05cc1230172 0x1c3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23576488659887274332389386),(8,12215115830),(9,14564114486),(13,6789163015433339715732),(14,7969898751338826875028),(16,564568665895151981096003018889),(17,127008022847647),(18,2535548817783202240660741470543901),(19,4649849668905177246855952763819621033412083729),(20,37782916774043986778521632),(23,15235399794),(25,1282437145588709876344517400990511179273355296),(26,19109802617489906538005272892369387551),(28,386577386038278515699307387713842374189073),(29,13023797680640209903647),(34,864778000343236641),(36,1581239),(38,1134986279256711215),(42,9298167906338033598497),(43,102816619053134),(44,106115086680118),(45,66498631664601462463430801),(46,100065826226209),(47,12214255649),(48,11843327641718031310870),(49,117661637206080),(57,15100985398),(58,309514329630138465305336471574),(59,239478555724302879372056982676053456799775627191435274),(60,1425454),(61,136355079987377),(62,34456821090474779031592970),(63,1058472918306521134),(64,86748064946293707244830742),(65,990912328102273181),(66,927841582420713503),(70,864778000075071521),(71,1035943925255495835),(73,927847088636035118),(76,3579060206900091281433),(92,116012369559703),(94,15089733922307694649371),(97,96718677764131256539545629),(98,9298217486069330231371),(99,119307683184793),(100,8670960626971792859293),(101,1135009922649309238),(103,9150593986729276547159),(106,68916926138282329018409110),(107,75264303204611642241892496),(112,118211661652119),(119,14942272563558670942235),(129,15705260122),(130,129206509478033),(132,2332717292293651395036583345496090),(135,117661637238967),(136,9298217486068189880434),(137,129206643695786),(139,995415378846400626),(140,7674696811760307019912),(144,16711803063),(147,544759510679549847462653173900),(150,5801393134317497642352485331558432),(152,1058469621383405766),(153,287236849089221411387440816150),(159,581900735316480047882897178738),(160,864778000343892001),(172,1008911880117420065),(175,711652313672458273),(188,12618117929805699014681),(191,10671562785),(192,19109802617489906722472713629464903711),(193,105565398114368),(195,10201194520),(196,554660008826812768582666166412),(197,69823546707022453740454039),(198,118210050777247),(201,76171071383316655280201876),(202,194620672491619),(203,14905419600110310195234),(206,8670987641972487307438),(208,1884207),(214,1324114368627277863),(215,8670811988390866919538),(216,37782326473739374294351901),(219,13825671192),(225,8670996655769617293516),(228,427413762655321143917864083924467887513646),(229,102816619552880),(230,277330306866150144393750085666),(231,123159195344929),(232,36574286156377732552253472),(233,125732122414916735919767560),(238,1008889885924794401),(241,74961997971732838896312468),(242,16644907145),(251,1117019716349255887),(252,130305752514731),(253,11408908334),(255,9150449851753615007760),(256,981903480452710515),(257,1414190210337841178),(258,309514329630111447007919161370),(260,1116998272919207993),(261,15436824666),(263,864778000343646241),(264,1008911879848984609),(266,544757696995631995089851752600),(268,842273747243212914),(270,9298217483318403924109),(272,6369444173129812637842476311650351),(273,401447),(278,113262180835386),(279,96768767647783),(280,833266547921461360),(285,284361177655804617240852458975203837999482091549876258),(286,102816485294234),(287,972895731106570441),(288,1277980),(289,11806479223652350337056),(292,11806208971389213605905),(295,2271877479334687806636249575604240),(304,99517682008208),(307,1099007517198532722),(308,842273746773524594),(310,8412728721339046895761),(311,14942272563556993196059),(312,11289920815357093109778),(313,8633787881006215995425),(314,100617462112370),(315,102816485367922),(316,102816619585650),(318,6936818044912748806259),(319,128658297323616),(320,102266796662899),(322,9150593972440189042721),(324,117269494144196338226946082),(326,1058472919313989746),(328,8523229028602338467990),(329,1058472917166080071),(331,1017933926738862194),(333,7969808679346279465096),(334,136354945687727),(335,66497598520821549844570252),(339,767611684168065468537604784168),(343,136355146301553),(344,1116978477548183583),(345,8043645194137707954209),(346,1121499123901980838),(347,309512515282083774287235506198),(348,8302025743848468324497),(349,842273745968218226),(350,4665493998454194643506903682244640),(355,123617129618052973334986786),(359,1753174),(361,117269494288334069109948482),(362,75263749811297729922900116),(363,1026944424931295389),(366,19647258430245742634549270),(369,37783211944481459865616416),(370,86446239720617418101612566),(371,1040450275608486038),(378,41210449345230768672792641907717226632),(379,7859263322892843270280),(385,1008911880117485601),(388,869297544567668850),(389,102816082665626),(390,14429708321),(394,7600923335263932358715),(398,119861331804371),(400,1135009371148263485),(405,1139535512979595432),(407,9150449851754554531870),(417,76169411027718040785748122),(420,7708107968795989421022639869624376),(425,105565264421008),(426,103668599058188042988945439),(427,869298644481982494),(428,932357833546244241),(430,871575679870109442291643645984),(437,1058470170803519662),(438,34760233285634986286137366),(439,15975668589031089176608),(441,14430052505),(443,8338910223695779127410),(448,16643981391),(449,1468229558850879559),(452,1040432681274695703),(453,1058472920455127154),(459,1121523315976560841),(464,8276139231400080858977336694308914),(468,68916889271832825082527858),(469,1589821252104175642),(470,70428341721281187605495922),(472,1666451723256750181),(473,8264852999535111446558),(474,11806681881237535555616),(475,1017933926738837618),(478,29319808829438023770046493),(479,8458388797232750554108603306311706),(480,1414215499172503594),(481,1032495794575179479080858001434),(486,121510666289355),(489,1040432130981044275),(490,262473514573408822846990909450),(493,517249969260297448407461202620828797698114),(494,10884029392041627942946),(497,34760011924706101771321366),(499,981886980864598043),(500,12765556771658043711519),(506,8154397742012795330696),(513,3579064714900919287830),(514,138553901154417),(515,111611974123661),(516,8412728721337906045073),(522,8276094665860160089353458796740640),(523,126457662865432),(524,123159127916625),(525,1687726),(526,1032479775902164654429017956383),(527,9150593953747551846433),(529,284753715345052498618726211606),(532,1026944424327389391),(533,932345738784112673),(538,123159329751184),(539,12987016787981905813536),(542,8338941751643963318386),(548,118211795902578),(549,120410819158130),(550,120410953375858),(552,986405979695562867),(553,119860996235379),(554,119861130453107),(555,127008761307311),(556,1058470720626360495),(557,7600923336368410181665),(558,224307486441571),(560,931043344219167655751412285492),(561,16617236411973846406574652797659201545),(562,123705729720470),(565,864752707616120863),(567,115456841883737),(569,1040449723973427314),(570,1103511116020621519),(571,8265123215508592926751),(573,819738702582046743),(575,3579439765654531617179110517549393493321203744),(584,104576326562183576145059869),(590,122408203798455938494070850),(595,583961764442307558823894739001171610361888),(599,1013393482733314071),(603,8412728729038447386839),(604,93695994163116321169399833),(609,1445724207648178236),(610,75263491412736369298186390),(611,1026944424662892697),(612,37783396492986988307603485),(613,57128238951367436309504136),(614,1008925627905581208),(615,37781108803955435071840278),(616,1058449279075868826),(617,74962071826278523992588402),(619,128655746277440),(623,12214255646),(624,1062978720179241074),(626,13960339657),(634,136355147202680),(635,14429708442),(638,123315045737123898500644930),(643,129208120205519),(645,1139536064883155144),(646,1026942225773822109),(650,5829873731719403937820),(652,8265109733304529985632),(653,1139536064882999453),(654,8671010171516301705330),(655,126457662898204),(656,1008892085954682913),(658,136351187288184),(660,15503999127),(664,299616551934913576221182001177),(665,12282224673),(666,36574286205931623916429337),(668,9150296712868308394014),(669,128658296979510),(673,12618117935304398225478),(674,129208120270962),(675,15705358563),(676,15436898419),(677,15705333875),(679,9298217483319410811034),(681,7505115550092362133623752429551632),(682,229),(683,136354945843375),(684,284755831075917288663650066470),(685,8486511167094544711713),(689,13651113095330674655303),(692,75264229494205337832972438),(694,127008761389254),(696,1040455769877454919),(702,2535600816705977789725482202652727),(703,13282160193960348811304),(706,837770147750158451),(707,136355079848104),(709,126035128903319903525101618),(711,12987070831177367224400),(719,240186967199498103152007438358),(720,13356097706),(722,277331515939597768003812868140),(725,1058458625931321514),(726,1135037413930041489),(727,702645111263453217),(728,138554371571884),(741,1008911879848075288),(745,37783101264017565484982304),(746,864793393506418749),(747,940872213031940002235445379123),(750,13651113095329869389874),(752,134705409843314),(753,134705409581170),(754,127006143307822),(755,9150449853955188408377),(756,4612122915974116999197),(757,134155586650226),(758,134154512908402),(759,1099002567986659442),(760,8043645194136902647841),(766,1121520566325100658),(767,13023964301730452537376),(768,11843327642267988451354),(769,1139547610090455154),(770,8523364152535823220838),(771,1121520564580032626),(772,139104664330354),(773,1139534963089514610),(774,475423383278404302773246763041),(776,1117027411990839411),(777,1135041810500321395),(778,1135043461982658740),(785,981870488190722141),(787,460560846853634004508767567904),(788,8043492068447883051041),(792,262473514573395310948597170186),(793,15638143161),(796,240186664156269352916145717279),(799,8486367044206531452959),(800,1884267),(801,13355974815),(802,103367400765086945107173401),(803,9298276019114752237646),(813,1751936541212688394),(814,106115422740637),(815,1769950939722170378),(816,14315123789751604543522),(817,1823994135250616330),(818,13893156945),(819,1842008533760098314),(820,4125806661722910743014263376384913609589063714),(821,3449143),(822,1418687215110324256),(823,3547451),(824,37783396492999085485940824),(825,8671010157771131019430),(826,9298276030114096889970),(827,11806461178467179749408),(828,128655344132262),(829,3449113),(830,3514649),(831,3547417),(833,3514653),(834,3547421),(835,2892063),(838,7674768860558251925640),(839,3547423),(840,9664323615),(841,262473513392659557448776220682),(842,309521584070576445756839034909),(843,3187043),(845,3186983),(847,1067478470241149130),(848,127008090284191),(849,129204361732241),(850,12618009843415447429145),(851,11437526296992653131814),(852,3219763),(853,94905288935630121780789279),(854,12618090910408166268998),(855,3383607),(857,29319845686869884500394006),(859,3547447),(860,3383611),(861,2810171),(864,13872496542762679066649),(865,68915524023598193443070102),(870,3547457),(871,14647165200672710262850),(872,1540348725808381974),(873,14942313105852063088706),(874,1135012671697158205),(875,1040455770481967273),(876,13825916982),(877,15052993570294320398402),(878,1040451374918820039),(880,118761685901495),(881,15503843530),(882,1932094823784398922),(883,1008911880251637793),(884,13892198475),(885,62567482644770605918470176),(886,123705729720474),(888,284755528881373903497283764246),(889,3514711),(891,1400651923061030938),(892,10671562897),(893,859166961513258265664530341919),(894,3514715),(897,11585118278274758623261),(901,981902929220288671),(902,123707608785053),(904,11806208973589243494429),(908,309521583664748076135027572765),(909,1058454775761518706),(910,1062978719843835950),(911,3416435),(912,3449203),(915,8412701696994047139994),(916,986406529451376754),(918,1053962173465321670),(920,37783396492999085485949016),(921,846779546565165170),(922,1950094376806252576),(923,136354877866097),(925,1058472919649796142),(926,123709756661965),(928,3416445),(929,76170997623370208167714931),(931,1017928977057505394),(932,932356187030601873),(933,1017933926604423282),(935,9298276030116244635762),(936,27506309415048039130251290),(946,623996741871657937073956601970),(952,36574175444400187866800160),(957,963870386419859479),(960,76170997641389553070071983),(964,1058473471284658290),(969,9334894775044075135090),(971,124259109585010),(974,614088081740830405415163560081),(977,1062978720179503218),(981,8523377665534265466995),(984,1040437628540108969),(989,8043708259925788049435),(993,129207314800791),(997,1040433780786192499),(1000,869297544567799922),(1009,8117553798412569755763),(1012,968376186748395635),(1013,8670987648019868508330),(1014,8670983144970533838963),(1016,8670987648019868377263),(1017,1121523315976298665),(1018,981902930159788147),(1019,309521584070535900715876286496),(1020,9187460451637516640371),(1023,15704965174),(1024,15436529718),(1025,309521584070549423609117614102),(1026,12214255663),(1027,542278793642921171429886263318),(1032,1008893188151312417),(1036,27506087995559712257204246),(1040,8338914727845095194738),(1046,864778000343506977),(1050,837770147146154099),(1054,9298217486069330952306),(1059,76171477238698530483658866),(1063,129208187412594),(1067,120411020517490),(1077,1134973634403524720),(1080,9298140911124588765262),(1083,127008761258159),(1084,102816686727282),(1087,1099002566443196530),(1090,8043744286519219970071),(1091,12766061198457352970266),(1092,10671595673),(1093,1139528917520367730),(1094,1139534962686836850),(1096,1121511768487010418),(1097,1117015867252736089),(1098,9298122867041077305433),(1101,1017928976990388338),(1105,8670816494190054449266),(1108,128658297012407),(1112,8412701704137785655410),(1118,1053941280395296874),(1120,16980426816),(1121,1017933376915914866),(1122,1058472919582457970),(1124,16644915320),(1126,1135006073687965820),(1129,113260301795358),(1133,15235137650),(1136,931007081019790602812944941112),(1139,8670996659068286460018),(1140,8670987648570161209459),(1142,11437373169657520111647),(1143,8523413677836462268531),(1144,1884366),(1145,125359158403281),(1146,4464580488031405129753),(1147,36574175444400737622622240),(1148,129204428841006),(1149,127008090284185),(1150,1035907085978312785),(1151,1884334),(1152,12282290279),(1153,3383583),(1154,2629919),(1155,37783211921946417352228890),(1156,711647912471961630),(1157,9150621011629736509529),(1158,11437373169657520209951),(1159,1117015863091658841),(1160,10551947470165694996502),(1162,1589806406348177440),(1163,1067473522573025395),(1164,33853022344527157685223464),(1165,981902930159517811),(1166,3449209),(1167,8265069192108837552161),(1168,41875103907943642026640147687741325342),(1169,15436873824),(1170,8264979067335235330075),(1171,10604044318),(1172,1026940026280861894),(1173,68917073721255864999002226),(1175,1026940026482163865),(1176,1013428126947156118),(1177,29319698112917294823981078),(1178,36574286124867380446691360),(1179,36574175471427282584936465),(1180,36574286124865180886564896),(1181,1135036313882026191),(1182,118209782366383),(1183,102816082542622),(1184,1058466873409683663),(1185,138554170458236),(1186,8486484160886587252763),(1187,1058471271858864335),(1188,36574286156395326617550880),(1189,14430101706),(1190,1026937277300465809),(1191,990912328974811250),(1192,1040456872678252694),(1193,8670956116773820547187),(1194,16644882552),(1195,13893214406),(1196,86441553801713007995387935),(1197,129205167055014),(1198,842273747041992818),(1199,864776897878794299),(1200,101167352111254),(1201,1040418382992457758),(1202,15436562490),(1203,10738720921),(1204,123314123386405015691821122),(1205,15436611648),(1206,871575682010008341325995057232),(1207,127558852591791),(1208,123708951281809),(1209,123705729663121),(1210,11806479192865622130736),(1211,102266998014131),(1212,2629947),(1213,1445688469694595114),(1214,309514328670813196232205615135),(1215,11437526291493953937430),(1216,1117019716348993711),(1217,1026926830329102489),(1218,8523422703179605336209),(1219,118208238706841),(1221,65289669010057027776749704),(1223,3514721),(1224,37222805907830878543908830464879026208),(1225,309514329630138468605683433504),(1226,309520072249192106574746091552),(1227,1135036313882042570),(1228,3383643),(1229,1058473471284396146),(1230,2842939),(1231,3416379),(1232,2580767),(1233,846779546565034098),(1235,842273197286178931),(1236,36574286084320138514333728),(1237,2629943),(1238,2398324453952576544793),(1240,12654984380961251581974),(1241,16926990787607296603275286),(1242,1121516718168154226),(1243,109413957820530),(1244,26599578080260235488083990),(1245,3383639),(1246,123708950978711),(1247,2547999),(1248,1040432131183337622),(1249,9335079442422691348680),(1250,9150593984536427307062),(1252,3514655),(1253,9150593972441799458873),(1254,1008893188419747873),(1255,14315123807345938333762),(1256,13825720350),(1257,113262583488576),(1258,13825998912),(1259,837770147750133875),(1260,120409073901718),(1261,136354878570616),(1262,1062978718233223343),(1263,968391028141899890),(1264,15033172047),(1266,3416411),(1270,1026940026482221263),(1271,15704768542),(1272,1139531116342124698),(1273,127005875364010),(1275,86871083188271),(1276,1134992872366907451),(1277,8486340029205837258813),(1280,113262583087151),(1281,8670978641370436698256),(1282,1917031),(1284,1008921229120831632),(1285,1008925627435761808),(1286,1917102),(1287,4612122915974116933661),(1288,128657894260832),(1289,1135030266030686301),(1290,138554371612844),(1291,123159598211216),(1292,15503851727),(1293,284755830743754298146871984154),(1294,3383667),(1295,3039553),(1296,14430109903),(1297,968376734893449369),(1298,1116998273120780461),(1300,37783211921949166198521888),(1301,3039543),(1302,118761685827751),(1303,102816753819802),(1305,4685689757393953241241532473016346),(1306,571996609764109550677863374870),(1308,129207314866383),(1309,9298275992726473170974),(1310,13960339607),(1311,13651153631026661179442),(1312,19647258443765338347929626),(1313,1116976274834137143),(1314,16913318012),(1315,8412701700842472407194),(1316,1116992773347090489),(1317,10671570967),(1318,3579082731498452025370),(1319,74961665682618988334882871),(1320,129207314800838),(1322,1058471271456170138),(1323,11585343440663337033754),(1324,129205167063215),(1326,13651108582383788974135),(1327,1008893187614048303),(1328,12685009069),(1329,11745444009),(1330,11585073225236054728730),(1331,113643639274792352479641625),(1333,1058466323049865370),(1334,113647550416927178166837304),(1335,11812552750),(1336,123708951281825),(1337,129205166981166),(1338,11208482970),(1340,1013428127551529110),(1342,127008023109834),(1346,1916975),(1347,14430126247),(1348,936859234150260876),(1349,12765583798203610259485),(1351,1013428127954157718),(1352,1026944424662982860),(1353,118211594543254),(1355,1026944424931451080),(1356,13872496542762007986201),(1357,12765664862997775466522),(1359,1117019716349272262),(1361,287236849089221411937397956634),(1364,1013430326775750810),(1366,120410617782426),(1370,837732760126152755),(1372,1292566082363932698),(1374,1121520016703504534),(1375,128657491878086),(1376,1544788004408262688),(1377,29319698144468883111936022),(1378,1058448728715903022),(1379,27808651491856696322809878),(1381,32039412254177977467813898),(1382,26599578080272879938953242),(1383,10551803340134145040406),(1384,1040449725517127830),(1385,12765709902292852490266),(1386,13960339531),(1387,29319845736440270149648410),(1388,1139539913509396685),(1389,1139539913509298381),(1392,8523404687681785553040),(1393,102815008792721),(1394,120407261962397),(1395,11409866798),(1397,26296202859679909463449626),(1398,12987052816778052313120),(1402,136901748514985),(1404,6789122479188201341073),(1406,8634085138375918829601),(1407,123616834470152191827386402),(1408,11806704430571753766944),(1409,29319845722928921377816598),(1410,11812593815),(1411,10671570977),(1412,3911169165216524156938),(1413,14497276114),(1416,127005942538393),(1417,106113543618705),(1418,1058466873409683661),(1422,8486367051903113371681),(1425,1139539912234213546),(1426,10551929453568162258970),(1427,9298217483320551882939),(1428,15348200029416728420384),(1429,106114617491601),(1430,2515308503280075497729613917339700),(1432,8486367051903851569185),(1434,1040432681274695830),(1435,128653061382168),(1436,7084369463005371957271),(1437,940939013525403965817992208413),(1438,8634058126127695184017),(1439,8707921672962785788108),(1440,10671538203),(1442,36573843362462369485094944),(1444,1040450275608510671),(1445,864777999538323489),(1446,125358755668127),(1447,14429716639),(1449,869298093518168209),(1450,103916332564659),(1451,118211795869846),(1453,65289853522526062886723734),(1454,14020088505352482938909),(1456,1540340479806816278),(1457,12618505302596712546326),(1458,13893189783),(1459,125358755668118),(1460,3039579),(1461,1040455773166624934),(1464,1058470171944542378),(1465,111829918476942290041921591),(1468,16913121404),(1469,11437499272096421175334),(1472,129207314800721),(1475,1044962121573064870),(1476,923349534779777160),(1477,810742502202245148),(1480,9298217483319410770074),(1481,1819510327638032423),(1483,127008761258150),(1484,11677589535),(1485,127008090284182),(1487,12987052816778589241376),(1491,544759510679549847462653173908),(1492,118761685901471),(1493,87421711761553),(1494,37782916796570231252451357),(1495,15033172015),(1498,1121521666105204940),(1499,8670987640872774353070),(1500,123708951314577),(1502,1121521666105114777),(1505,11806479192865622130720),(1506,11806479192865622065184),(1507,1117015867252408409),(1509,6494033124652764831889),(1512,936832844864520225),(1514,129207784546474),(1515,10551785325185745502233),(1516,130306826453197),(1517,86871082917935),(1521,113260302041135),(1523,129207314809039),(1524,1022573837773095336522956595222),(1525,1008919576832639023),(1527,12617969311018801094687),(1528,8265006121920630620221),(1530,1026942225639629000),(1531,837756402579406875),(1532,127008761307319),(1535,16643981359),(1537,12987070831177165439005),(1538,113261375897744),(1541,1026926829993599151),(1542,986391134678106271),(1543,1589834447854518322),(1545,810742502202261534),(1547,100617260753049),(1549,309521584107551004197323767858),(1550,1040445325658235025),(1553,1917007),(1554,1116998272918880313),(1555,121510666354899),(1556,102266326851750),(1557,1139539913509134509),(1558,1139539913509036205),(1559,1135026963334570077),(1560,123705729687702),(1561,12282364079),(1562,833266548525547670),(1563,106115355115578),(1565,120410953179295),(1566,11812593833),(1567,15503581354),(1568,11208491167),(1569,129205167054999),(1570,10604134430),(1571,106115086909494),(1572,15503589551),(1573,1026944424327389329),(1574,136355079987368),(1577,10670530583),(1578,10603585566),(1579,11678236702),(1581,1121524412602171542),(1582,136355079921832),(1584,7896134288640320413774),(1586,7121204408760111603852),(1588,1058472916629209118),(1589,15637799081),(1591,12765664863547799822362),(1592,1058469622188728465),(1593,127558852329623),(1594,120406858768467),(1595,1292580927314640918),(1596,515045625596097268704669745178),(1598,1117019716348870822),(1599,120409476554909),(1600,8707921672960638042284),(1601,101167352111263),(1602,129207314800841),(1603,1135036313881641130),(1604,846818694760842776950768074774),(1607,12952928352),(1608,8412728729038313152669),(1609,124806650757288),(1615,8412557571909225906343),(1617,103367622207080622914215958),(1619,1135036313881682090),(1621,100617059377297),(1622,1040432681274720431),(1624,8671010152272834715817),(1625,11437499272096421175318),(1626,8375664084311025746090),(1628,8670987648569691291822),(1630,27808651527870649867649046),(1631,544755279439118145865691332752),(1632,299616249518986732075724759071),(1635,8707921672962785812686),(1636,1008905284121591904),(1637,128658297012282),(1639,129205167055017),(1640,8301958157414907936913),(1643,10671571097),(1644,2398346975798534291481),(1645,12282224794),(1647,7121289988699447361689),(1648,963853890657984601),(1649,15705161775),(1650,864792845160399020),(1651,8486213926217247629345),(1654,123708011438234),(1655,1135036313881764015),(1656,309519768837001462063827255318),(1658,1324114368828653607),(1660,129208119943343),(1661,1414224295198343194),(1662,9298217483321558556817),(1663,106390084321065885076029457),(1665,1053962173465092266),(1667,11437733493362508881970),(1668,108861315620945),(1669,117570471175457090184601610),(1671,213862125977699),(1672,702645114417717281),(1673,129206173704365),(1675,1917158),(1677,9150404801458388541468),(1679,1008919575893114911),(1680,188030850195478),(1681,11812519982),(1682,1540347076943732806),(1684,9298086840439994327101),(1685,1687659),(1686,16912449583),(1687,15436726319),(1688,1121523314097250473),(1689,96722736381154319414001696),(1690,1117005965338992671),(1691,7895909108658951888924),(1693,123705729695897),(1694,927825089276403736),(1695,9335061411529963667552),(1696,127008761258153),(1697,1765467134257332295),(1698,12885426223),(1699,13825065007),(1700,1687599),(1702,86868935434287),(1703,96723363430780763346690080),(1704,981870488190181403),(1705,9298140883638609731611),(1706,711631420401696798),(1707,37782289463144991374442527),(1708,206716307021912),(1710,1134968685258842203),(1711,8043618185727237677083),(1712,299616551934913580619228512281),(1714,128658095661223),(1715,113643491624268673533354039),(1716,9150512907648506642489),(1718,111829881506892948957519927),(1719,9298212975316300472413),(1722,1026919682966642856),(1723,6862891410292029530143),(1724,12618117929806504124441),(1726,113260301778991),(1727,7969745628951496261777),(1728,864774698855833633),(1732,98967590600816),(1733,9150512885652569923662),(1734,9150422813660022513722),(1735,1134992875521319005),(1736,8486484144393913065499),(1738,8634085138376321482785),(1739,702645112270495777),(1740,56826155070416369027842188),(1741,9150625516330956480680),(1742,9150593984536695742522),(1743,96722736381093845670412320),(1744,1008923974476628057),(1745,8043649714780571410522),(1746,8486466127797655748697),(1747,126458871267424),(1748,138553901826172),(1749,65288783368158364753363089),(1750,8264852999535111446559),(1752,129205569708205),(1753,15705358542),(1754,15436333086),(1755,1414228700761129019),(1756,981871590654828571),(1757,12987016787981636984849),(1758,12987070831177367224352),(1759,1425515),(1760,126456387993775),(1769,871585958027008451779867836448),(1770,8670987648569557074094),(1772,65289853522512868277403784),(1773,9150422813657874776121),(1774,11585253399457786454071),(1775,7600743172038122463310),(1776,29319845736435871566266394),(1777,11437733490063571353655),(1779,116561924391024),(1780,15100797081),(1781,123709756268701),(1782,65289816399338940839149704),(1783,12765561280206010277919),(1784,27808651527885493341773846),(1785,8043645194133748531233),(1786,8634085111984552419361),(1788,864778000343957537),(1790,1008911880251736097),(1791,126457663193152),(1792,8265123235304366096417),(1793,1917134),(1794,14631419994),(1795,16912449615),(1796,7600923336367873310753),(1797,96718677800160054364004384),(1798,8523382168583667310797),(1799,534846318737317434148089176200),(1800,37781330205429360616488985),(1801,15034073184),(1803,127558852731055),(1804,127008761372847),(1806,13825949754),(1807,1425487),(1809,127005875372078),(1810,96722588789153246367678496),(1811,127005338476689),(1813,12987016787981905428497),(1814,1008911880251703329),(1817,1425521),(1818,9298167939323516395550),(1820,67707742032707874103959633),(1822,12618009843414642122777),(1825,126458870366255),(1828,128655745876015),(1832,284753715308100463677694885914),(1833,71032029719193326229643328),(1834,1040432130981806131),(1835,129205972459695),(1836,12953026672),(1837,13356105903),(1838,15704997946),(1840,711654510548230177),(1842,702645112874147868),(1843,136904701304985),(1844,16644685944),(1846,4543710409148386094868209466605594),(1847,916113412467674390415538610231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f409b84e316c9 0x48e05c80e108aa 0x164c0f9827b0ce9 0x8dc2078abf06a6) (w 0x194c004800b046a 0x112c21686570c9e 0x48e2aa84290246 0x1094207871b079d)) (q (w 0x1554214844b0246 0x11520bec00b0012 0x2e409b80b301f2 0x11520efc53d02fa) (w 0x77c50680b312a6 0x28f405c812302fa 0x2e2091c0b90162 0x16cc457417d8162))) (q (q (w 0x48c1e581df915a 0xf3c146892283d7 0x7ac22a844f06ea 0x48c23e80090016) (w 0x7ac05982ce83d7 0x104456041eb8172 0xb3c4498a3d0906 0x81e091843b0122)) (q (w 0x2c004818b0e59 0x1bac3be428b9a2e 0x26ec24186a5112a 0x19346e980110e0a) (w 0xf2c2068411040e 0x384167800b0516 0x2e421d809103d6 0x16cc45640e182fa)))) (q (q (q (w 0x2e405280e083d7 0xdf424786d081c3 0x103a103c43b0122 0xf3a070c00b01c2) (w 0x62c2ba84550a8a 0x255c20780b30012 0x23a0c5c0b90016 0x35c09b830315c6)) (q (w 0x4f409188930caa 0x294059800b01c2 0x1374105408f8172 0x1bbc4f2813701ba) (w 0x10ec048808f0906 0x2cc07082cf027a 0x23e1dd83cf0172 0x62c04784e3026d))) (q (q (w 0x2e4005840f12ae 0x24a2047c0e1027a 0x2e62aa848d096a 0x45a06bc08f047d) (w 0x2ed458540e188a6 0x15541bd41178aaa 0x62e2aa892e8247 0x10a211fc5550a15)) (q (w 0x1554548428b8aaa 0xdee2aa892886f3 0x1d921e7c555098d 0x15540d144258aaa) (w 0x109e2aa8bb48347 0x1432214c55511e5 0x15545de44558aaa 0x122e2aa84d288d3))))) (q (q (q (q (w 0x2d32246c55516cd 0x155428d44c78aaa 0x138e2aa895089a7 0x270a285c555148d) (w 0x1554605450d8aaa 0x14762aa851c8a37 0x312a29ec55513d9 0x15545fa46818aaa)) (q (w 0x1b462aa8c9e8d33 0x239a375c5551161 0x155439346ef8aaa 0x1c9e2aa892a8e37) (w 0x32423b2c555152d 0x155416b476f8aaa 0x9b62aa826c85af 0x25323dec5551ae9))) (q (q (w 0x15544a347fb8aaa 0x1a7e2aa869e8ffb 0x261240dc5551305 0x155452a48378aaa) (w 0x1b0e2aa86c290df 0x1e02204c5550811 0x155409f47818aaa 0x70e2aa81c2827f)) (q (w 0xea21d6c5550759 0x155406a43a98aaa 0x862aa802081ab 0x25fa25bc555096d) (w 0x138c16745558136 0x2fc23180c09163 0x170c6aa43d987b2 0x1872231c0791b7e)))) (q (q (q (w 0x185c14e43498692 0x1e42da87c513a2 0xad245cc7c90b72 0xad60cf82e10da2) (w 0xb9e5a4808f05cd 0x89c1a746d1884e 0xda452e48e78596 0xd941f448f386ce)) (q (w 0x2d043dc43e986ce 0x33ea1f4c3e909ba 0xf2c285859b01ba 0xd9c1b283e88a17) (w 0x244e0dc828c87d3 0x32e2494c5451275 0xd8c2a1492b8a8a 0x3214286454386ce))) (q (q (w 0x24be22683cb125b 0xb9c1c78957084d 0x21a42dc87ee928f 0x2546621848c929b) (w 0x33ba4bfc39106f5 0x16d443249838c9a 0x1b5c0d1498590d2 0x4440f9860b1856)) (q (w 0x151422b41118a8a 0x21744c4c94d0daf 0x16cc43389850b6e 0x1c8c479898d90d2) (w 0x23cc67c882891e7 0x261443485b310ce 0x16cc43348f3929a 0x26144348cf9134b)))))) (q (q (q (q (q (w 0x2cc69049af929a 0xd41f487b90122 0xda41c98a5110c2 0x219c1fd821f06ce) (w 0x26bc414826b0b66 0x1bcc4c2894d10d2 0xde21f4c8f30dfa 0x16dc42e41318262)) (q (w 0x262443483e911e7 0x269443488f3130a 0x16d443443e990d2 0x262607c82ba91e7) (w 0x26024d2ccb5108d 0x16e443449af8a8a 0x271e05b84e29387 0x138a4f1c5b710d1))) (q (q (w 0x2d61f4880d016a 0x20344a680b11381 0x23ce479886507d2 0x1ddc1768b351299) (w 0x150c04884a310da 0xd8c42f8d210902 0xd8e1f4880d06ce 0xd8c05a89e310b9)) (q (w 0x2f9c2858828816b 0x137443080f9190a 0x2174058813b01ba 0x15242dd85c110ce) (w 0x1bcc37e80b510ca 0x177c39287230cde 0xda41b288f304ca 0x26341f4880d06ce)))) (q (q (q (w 0x37453540b590c6 0x5f6048817d025e 0x2dc31082c31669 0xb9c5c384990aee) (w 0x2dc2b44365837a 0xb9c5c3836510da 0xd8c4f1885d16d6 0x1c8c50e86f30e5e)) (q (w 0xd9c1b482650bbe 0x1fbc0de8863131a 0xfa440689851386 0x1bd449e836286cb) (w 0xd9465682c306de 0x210c05a87b902a2 0x20340de88630092 0x26144e187ef07d2))) (q (q (w 0xb9c258837a816b 0x24472a4363871e 0x217414e886486cb 0x194c43485b70b6a) (w 0x212a05ac94d016a 0x68a1b3c8b50ca2 0xad615a836995ea 0x15143d183ef164d)) (q (w 0xdc4227842487d3 0x194c2b6848b145a 0x150e327828d0a8a 0x16c40cc800d18f9) (w 0x2f5427085698a8a 0x193c32985450a86 0x194c36e84248adb 0x2cfa2ddc64f0a86))))) (q (q (q (q (w 0x15142dd83750726 0xdd441e45438a86 0x15b42a185910c9e 0x1a1c6de45438b76) (w 0x2dc0878be28adb 0x78403c826900d2 0x68c4d281b503b6 0xca4196887906d2)) (q (w 0x1ccc3c9810d022a 0x142429f410d81e6 0x786340853e836b 0x333c185823d0345) (w 0xf2c394432983e6 0x21cc56888aa86d3 0x164645785b70b6a 0xbe46dc8ab905c9))) (q (q (w 0x16ee55c812e85cb 0xab4476802b00f9 0x2d434786b7164a 0x1d5c0a387b680fb) (w 0x24820a3c15f0eea 0x3b42dd415f9212 0x59448a8e2a8dbb 0x13c42778b2c82cb)) (q (w 0x18b42454729816a 0x2e6c1ca838b0f12 0x238c705883a8717 0x122e4728855103e) (w 0xb3c3bbc09109c5 0x1abc47682ab0f27 0x8ac113834f0d8a 0x6841a28c25103e)))) (q (q (q (w 0x9a42a28d648f47 0x1e923dcc0ab06ee 0x22dc3ee87c5004a 0x9605a88ab11ae) (w 0x1fbe297803b13a1 0x203659280dd0651 0x20a615489bf025d 0xe2c00483950519)) (q (w 0x380c3968a7c907b 0x385a396c83d072a 0x352403c8cb1189a 0x13041fd8c2311e2) (w 0x210c4bf887c9087 0x12344784843896a 0x210c0568b9b10bb 0xb9c26081f69087))) (q (q (w 0xcb40f8827c90bf 0xcb612c885484fb 0x218647f895111e1 0x39840a28c8f10a9) (w 0x24d2431c7a90f92 0x238c45782d10296 0x13b424c84bd096e 0x52c28488ae897b)) (q (w 0x1e1a432c7c910c6 0x22bc0a8888f0132 0x219e0a487868133 0x1044145852d115d) (w 0x21b643588e290d3 0xb2c04b814919e1 0x242632788e491e7 0x207c3f7c3fd0fdd))))))) (q (q (q (q (q (q (w 0x36840a588550092 0x1f2443e87870132 0x2f1204cc8af111e 0xbbc6c4488f8446) (w 0x184388491585e2 0x28342a188fe80c3 0x248622081b08e23 0x102c27183c71a2d)) (q (w 0x1c4010806e926b 0x380a010c42d04da 0x2d2a136c8f10a86 0x38424a6c7870042) (w 0x2dca4a8c83b07ce 0x9ac41449858e3e 0x26fe41d83e7131b 0x207c61280a305b9))) (q (q (w 0xa1c39449c190aa 0x1c1430f852b1b7a 0x1a2c4818399123a 0x2c94566893315d6) (w 0x215461281510146 0x270e471881f117e 0x36f414383a30e51 0x1c1430f86210a56)) (q (w 0x20a43458903123a 0x1272143c12f1266 0x2d433143a3816a 0x198e05a8666893b) (w 0x1b4a333c0b50d9d 0x2d44e746cf816a 0x1b6e05a86da8da7 0x197a32dc0b50cb5)))) (q (q (q (w 0x2d4137465f816a 0xce05a803284df 0xe205ec0b50179 0x2d42d24039816a) (w 0x13f605a84fc8b4b 0x8ea4e7c0b51a15 0x2d41ed423b816a 0x3be05a80ee87b7)) (q (w 0x25a203bc0b500ed 0x2d40004969816a 0x105605a84148003 0xf62169c0b505a5) (w 0x44470140b5816a 0x2e6402b411191e2 0x278e0c688fe87b3 0xfd2086c10d12b9))) (q (q (w 0x6145c4894f07da 0x215c0c5804b0ec6 0x125c0038a9310fa 0x300c72c4185889a) (w 0xfd642b849907db 0x22bc37785470879 0x2f5c481870507ea 0x125c1ca81850f0e)) (q (w 0x215c2268049103e 0x195c1f688ae830b 0x24409789030e0a 0x215c4318499030a) (w 0x4ac06e87a901fa 0x243c168828681fb 0x148c32a814b11c6 0x1e1c024881f117e))))) (q (q (q (q (w 0x61604880ad191e 0x22840c2872d10b9 0x3f606e80fd01ee 0x1f2407c872d13c5) (w 0x146c6e040fd81fa 0x1cb407e830911fe 0x1adc13282a8830b 0x14ac2f9870f0bda)) (q (w 0x238c43282d1097a 0x45c3c387c9115e 0x2cc2768699096e 0x2ab424c8091015a) (w 0x215c27586eb09ce 0x207c07e8185089a 0xac09740fd8092 0x1b34347867f00ee))) (q (q (w 0x1e1c2958a430e1e 0x2b42768117103e 0x139c5568091016e 0x11343f088bf0dd6) (w 0xae0a888570932 0x1c1405f81070a55 0x2f5c34589030cf6 0x544165809719b2)) (q (w 0x9e405b82c080ef 0x95c14b8d88820f 0x6242a3807904a6 0x1d8c1f583c91afa) (w 0x12c28783a90a1a 0x17a443e839511ca 0x62c6128a93092e 0x1e1c1b989b5015a)))) (q (q (q (w 0x37407b87a900ee 0x3f442a812b0056 0x207c42b8499115e 0xae2268a87020e) (w 0xae0158c3b0f91 0x253c37783c51c05 0xac42b84b706f2 0x1de37785468057)) (q (w 0x36040a88a230f91 0x3f645788550a42 0x23c2083c38b1c05 0xac24a83910e5a) (w 0x41e08388f0822f 0x45c0838b5712fd 0x23fc6218abe820f 0x41c015800b0e5a))) (q (q (w 0x21f470f81110057 0x1240c1402b8056 0xecc0958dac820f 0x60e29181dc822f) (w 0x309a0c2c12b0855 0x67c10a40e181c2 0x7760cf827c8313 0x129a10acc2d0a9d)) (q (w 0x275c03c425788fa 0xa5e083885484fb 0xc260518c771649 0x1e21d4c3fd0a5d) (w 0x14c02b43b38cf2 0x11cc3dc43c59082 0x8342a389a301ee 0xba433a88cd03e2)))))) (q (q (q (q (q (w 0x43443c82ed05be 0x4ac0a4820f0f1a 0xb7e024885b04f2 0x235a174ca5907b1) (w 0x9a442385451202 0x16f402b42ed9082 0x26921f5c84111be 0x1e40f9830714c2)) (q (w 0xfac4208279078a 0x1f3c05882ec878b 0x14b2176c3eb078a 0x10440bb88b51426) (w 0x14026806d00d2 0x220c52c826900f2 0x9e460681210162 0xba43e7404d821a))) (q (q (w 0xd2c365898f009a 0x7c4451830f0426 0x13610c804910b6 0xb7404881bb04d1) (w 0xc1c4ae830f01ba 0xb8417588cd03da 0xbe443c82c305da 0xf64024885b04f2)) (q (w 0xddc315849480db 0x9a46b289b710fe 0xbac17088cd009a 0x262416182f905da) (w 0x21e403687cf0162 0x1c340b188b4809b 0x28bc05383430f1a 0x12442d82790576)))) (q (q (q (w 0x21e402682df0f9e 0x1e3461888b480db 0x1ebc0aa815d0162 0xb7c3e7806d01e6) (w 0x136024885b009a 0x1b646f85b311c9 0x68a053cc3300f1 0x30d411a82bf03b6)) (q (w 0x256c15f81bb1852 0x1ce4533415d8376 0x194c6ed883f06de 0xb3c0dd87731082) (w 0x114433989da8427 0x4bc06e88a502fa 0x10ec55442198122 0x299c6bc812d0f5e))) (q (q (w 0x17042ba8da4825b 0xc5c3bc85930fee 0x1df43c6817d08a2 0x2b3c06e8219025a) (w 0xb3c0488911025e 0x1f3453387ce825b 0x194c167812d0eda 0x1b2448189bb123a)) (q (w 0x84c005834f0d8a 0x2dc05582350472 0x256c11b815d0162 0x5f420b412d8376) (w 0xb6c132877d195a 0x240c35c821905f6 0xc5c5e286dd0d8a 0x866161809103ce))))) (q (q (q (q (w 0x8643c682db11d5 0x84c09686530a72 0x2dc055800b046e 0x8d411c815d0162) (w 0x24a096c1bb12b6 0x124096806380c6 0x24e0ae80b7043e 0x219a031c04900c5)) (q (w 0x116c03189d10b6e 0x24c0a389710092 0x2c058821f0092 0x193c0ae80b70156) (w 0x10c19f8d9880c7 0x255c538810106a6 0x23c43278a5112e2 0x2c461482350092))) (q (q (w 0x18c146895b0156 0x10e0ae81bb0016 0x6ec005828d11e1 0x2592049c06302ba) (w 0x24c5288c4505ca 0x193c021820f0daa 0x2c40058063051a 0x8dc0f3815d0122)) (q (w 0x10e02481bb12b6 0x1e1a031c0b70919 0x196c3e480951112 0x17541888661139e) (w 0xd143f088bf1076 0xbec01882fc8127 0x5ec00a80d88063 0x4b6300834c812b)))) (q (q (q (w 0x5761658097137d 0x9ac4df8aeb0f25 0x1a4a109c3e71076 0x87c45f8219805a) (w 0x130404a42698b12 0x2c9409782cf0122 0x9a418086bf1392 0x20ec13583130baa)) (q (w 0xb0c0ae878707ce 0xd141528c250592 0x2442464269858a 0x2c9409782cf0577) (w 0x9a453286bf1392 0x234450283e71076 0x345c42f8e0284d3 0xb3c0ae87870a96))) (q (q (w 0x20ec13583e715d6 0x81455e8590857f 0x198c26e83a10876 0x9ac2e080510802) (w 0x276097809d0122 0x27443e84e304d1 0x1f840fe82450ec6 0x1af439086fd1142)) (q (w 0x24459282cf0cee 0xd141528c25025e 0x1ae4362834b058a 0x1afc4e4822700f2) (w 0xf9c41d812d14ca 0x81602389ce813b 0xb1404e8661049e 0x4bc1a582270592)))))))) (q (q (q (q (q (q (q (w 0x1afc35c89c90d8a 0x1f8445f8a65025a 0x1d8a04ec3e71076 0x273c2608047012a) (w 0x2c9409782cf0122 0x170c10c40958fc2 0xc0433488bf0b12 0x254344899f0e3e)) (q (w 0xb2461282cd0cc2 0xa943f088bf0586 0x5743c383e704d6 0xd142ea83130622) (w 0x20ec2c4809d062e 0x120c63a852a812b 0x1b1436589bb131e 0x14bc07580b4848b))) (q (q (w 0x27244c7812f0a56 0x2d604b814b0cfa 0x93e3af81610f05 0x9a644082d10ef1) (w 0x6fc09c85b50ab5 0x4f43c38235160a 0xb862db876285bf 0x2112172c13d1881)) (q (w 0x16dc57e82e99ca6 0x8d412c832d0b66 0xa7412742eb827a 0x1d643b186550b6a) (w 0xb94175821102c2 0xb8405d852302c6 0x2ec29182e505d6 0x156a127c16302c2)))) (q (q (q (w 0x204459581bf124e 0x2ec291824f1c5a 0x19446ae424f8296 0x338414683e305c3) (w 0x37400488a1059e 0x31fc04880b30016 0x2ec5068b131756 0x365c47f80790b72)) (q (w 0x315c03c85b90176 0x58c42a814b049e 0x1d8c12780790b72 0x58412780790b72) (w 0x16e44b387868177 0x58605d813d00f2 0x19542da829d0f05 0x58409c80a50f0e))) (q (q (w 0x6da052c0bb027a 0x2ec09e80a512ce 0x1d8c2db8758814b 0x58605289d1029e) (w 0x58e3b1814f0f91 0x1d7c127c6550539 0x1e42da8161029e 0xb9605281630b72)) (q (w 0x1e4172824f0f89 0x5840b185b90b6a 0xba442940a5814a 0x16e42d985b700f2) (w 0x5fc373416190aa 0x148c05280bb0b96 0x93e2a2889a82c7 0x148c05d817f0b95))))) (q (q (q (q (w 0xb9623587c882ff 0xdb439185270dc9 0x11042ba85411ada 0xeec04880ad059e) (w 0x103c007826b1be6 0x540df805f14a2 0x2ec2e581cf0726 0x24fc3da8c690a46)) (q (w 0x58c17285b900f2 0x60416742e982fe 0x209c056854104d6 0x33e4146800f0aea) (w 0x29446f98015037e 0x544083805f0726 0x148c05d85cb05d2 0x16e403c83fb0b12))) (q (q (w 0xba60bf816305ca 0xbae48f85b705c9 0xba60bf852305d2 0xbb641381510f69) (w 0xcb63e7815110b5 0x20b4306833b00b5 0xb0c09982ce8687 0x34c06d8091015a)) (q (w 0x183c6f981a3003e 0x17cc304847108ea 0x20b40468089027a 0x68c655805c8267) (w 0xbb4046860f0266 0x2cc202ec6a314b2 0x103a046c2350366 0xcec32581f9001a)))) (q (q (q (w 0xb9402e808d0346 0x29643518233046a 0xdc42918433105a 0xcf4094405d86ea) (w 0x11a406d408d807a 0x2674637413385e6 0x292c15641f985fe 0xcee12c8c4885e7)) (q (w 0xd1632385b710d9 0x1e21b7cab5103d 0x293442243a1966a 0x20a21e2c31701da) (w 0x381c43843d9812e 0xf621f5ce0509e6 0xa4459a43d985a2 0xfb652b86a68523))) (q (q (w 0x19da1ecc26b07b1 0xb4a1faca6512f2 0x1445768401939e 0x13cc3f388cb131e) (w 0x1a9c117830080a3 0x2dea117c6b50d7e 0x1e220bc1e70dee 0x3b4413442b8d46)) (q (w 0x94437344339092 0x5414d425184a6 0x224091443d815a 0x11c66bb87b488d7) (w 0xb7a239c2591c65 0x20442dc807904b2 0x2ec3c380bb0a46 0x11d614e807885bf)))))) (q (q (q (q (q (w 0x1e216fc30d05bd 0x19441a0447d975e 0x129e26482408907 0x1b4453e845903ed) (w 0x16d443988ab06b2 0x77c12c88af0b6e 0x4f432b8811022e 0xb7c23e830d05be)) (q (w 0x123c14641178cae 0x132c06842df8716 0x2d4c00f82f1015a 0xd6609e811704ba) (w 0xd845e5881b022d 0x68a22cc117027a 0xd6422c8333066a 0x11f612d81a288b3))) (q (q (w 0xbbc04380ad15f1 0x11641ac813d08fa 0x5146644359822e 0x124a22ccb8b1826) (w 0x22b223ecded1bb2 0x16e42d980790d46 0x11640a284b7915e 0x195c08b835916a6)) (q (w 0x12f41ac8240897b 0x27bc2dc842a897b 0x2d4c22c84bd0f92 0x12f632b8359022e) (w 0x132e3e68a3b1835 0x16cc2a085970f8d 0x9ac32a87c90996 0x1542388501188a)))) (q (q (q (w 0xcdc192820d0436 0x12f4187804900be 0xd643c786570f82 0x8341ab8482841b) (w 0x38ca106c4bd06b2 0x22b42da88ab1962 0x9040a288af0b66 0x83422c86510682)) (q (w 0x86e32b8359097a 0x8341ac81450481 0x83632b821b096e 0x22bc3e481450f51) (w 0x1efc2a08cfc8437 0x9ac25384cb13a2 0x14042d987c70f9a 0x1f043da8c450636))) (q (q (w 0x90410d804900be 0x195c32880550caa 0x16e410d432586b2 0x1e419d88aa866f) (w 0xc940a285b90b6a 0x195c1ac821b0482 0xd84239821a828b 0x83417781450646)) (q (w 0x195c08b813d06b2 0x138c05c82e6828b 0x83613083608173 0x5144e682ef0666) (w 0x86e09e81170cae 0x11540708007092d 0xdcc24680d101aa 0x53c3b040d5815a))))) (q (q (q (q (w 0x27744e885b303be 0x101c056848d1086 0x35465f812907ee 0x45c04382ef0436) (w 0x2734199813d033e 0x872070c657028a 0x40433c894f0a92 0x1470b840701c2)) (q (w 0x3442c381250252 0x1944056837301aa 0x21c199821b0caa 0x4f40cd819f05de) (w 0x195c0a289cd022e 0x206c00d81a281ab 0x1c24a401b815a 0x1040c580d301c3))) (q (q (w 0x4f409480ad0036 0x195c0a289cd022e 0xcd400d404181aa 0x273408b813d0082) (w 0x6e06a8657028a 0x7625f80ad0039 0x273408b813d08aa 0x10600d8657028a)) (q (w 0xe4424a84291441 0xf3428c4125815a 0x49405288af086a 0x51408b801b0082) (w 0x53c3e7401b8cae 0x45a020c8b50ed2 0x38406c4125815a 0x3860928117027a)))) (q (q (q (w 0x1e40a2839117c5 0x53c1bd8be2829f 0x94403c80e10112 0x68c19a813d06c2) (w 0x5144e680d50036 0x2f8a00dc1170cae 0x3860a28125091a 0x38403c82551879)) (q (w 0x514052401b8036 0x38452f88f881c3 0x51406a82f10346 0x6c1ad81170cae) (w 0x195c07088af03d6 0x13645b48a3e8037 0x45c4c3801a81ab 0xfc4034401b827a))) (q (q (w 0x54c3cc406980e2 0x1152070cd110eae 0x6c7168dfd06e6 0x2b44984117861a) (w 0x14243b28df9071a 0x45e186801b022e 0x4960a3868d06f1 0x45c29f84bb1bf2)) (q (w 0x45e186801b027a 0x51601f829f19a1 0x794003857311e1 0x194c5108117000a) (w 0x4f4346818a822f 0x38b437380151bfa 0x53e00d830d022e 0x48c0d1838d1315))))))) (q (q (q (q (q (q (w 0x1ac01ec03f007a 0x10f406980d90112 0x1b9c0568015029e 0x4f408b8e2d1bfa) (w 0xb5a035c30d0036 0x2f44373853f06e6 0x45e186801b027a 0x51c29f8a8905ad)) (q (w 0x6c09e81171c5a 0x8041d64117861a 0xe3400c83b91442 0x51c29f851705ae) (w 0xc3400d813d1c5a 0x47400e401980d6 0xf200ec53f05ae 0x10f406c80d30112))) (q (q (w 0x2b400e86e7002a 0x6c09e81170032 0x5423e4019861a 0x646fc8141015a) (w 0x66186801b027a 0x20c200ecb1d1155 0x54346403d85da 0x12ec0c58dfd0dce)) (q (w 0x64186801b027a 0x38b40928018822f 0x6c08b8df9027a 0x16b41fc411d861a) (w 0x514080895b07a2 0x1bc0c4825f0346 0x288408e8017000a 0x12c41bc876f007e)))) (q (q (q (w 0x38b46fc81470c9e 0x4f40358019022e 0x1b9a00bc30d0036 0xc3400d81471262) (w 0x1a0200cc003000e 0x6400a8e2d151e 0xc3400d80070006 0x2e6c4784003802e)) (q (w 0x31746358e1e800f 0x380c66385490ae6 0x64c003800b0012 0x2c2c223844908da) (w 0xb5c258864f08b6 0x10c4340842f085a 0x4f46fc81470ca6 0x1e00b830d0036))) (q (q (w 0x8d411b81db0f79 0x24c40068c050033 0x1a04145829b01b2 0x12ec05680d30112) (w 0x1c00b8003027a 0x2b425d847d061a 0x1e001813d000e 0x16ac6ca85b31a99)) (q (w 0x76c03c8ce50f7a 0x2e2400680690032 0x247c1b984950246 0x36406980890ff6) (w 0xc00b813d087a 0x38b405686e71bfa 0x1ae00d830d000e 0x75c61e857311fd))))) (q (q (q (q (w 0x4a414c81a303b6 0x4f40668633011a 0x62c1f884291bfa 0x130400b86e70cb2) (w 0x1c1868e2d00d6 0x4f4034406f8036 0x75400740698dce 0x196419e81a300d2)) (q (w 0x37f409e80d1010e 0x16d407e40699c5a 0x113454f8127003a 0x1a432586110bc2) (w 0x122403780d1010e 0x2b46fe8003027a 0x62c1f783f10852 0x130400b84b50cb2))) (q (q (w 0x1c1868e2d00d6 0xe5447840038036 0x1fec0568003092e 0x1b9c716806b096a) (w 0x5c00d830d000e 0x1e4f0891e8007 0x102a00bc32d1169 0x1264173401b8ff6)) (q (w 0x38242db8b4a80d3 0x258c0a6876080d7 0x23617288ae80df 0xb92066c2e9115d) (w 0x29e200ec01d0b6a 0xe1409140d181ae 0x7fc0a6832e81af 0x4060b48b4e81fb)))) (q (q (q (w 0x45e24a853d092d 0x47650c83931679 0x365457e86f91be9 0x22f2092c52310a6) (w 0x49419a833318ca 0x35bc2be4127827a 0x119c27385ed113e 0x2d5408c83af0246)) (q (w 0x12440e8003059e 0x237c1938839061e 0xccc45e825d0672 0x237430a8125066a) (w 0x45401f80db0266 0x7c093811f0236 0xccc19a88bd05e2 0x7e092813d0672))) (q (q (w 0x4f41b082591419 0x2f2a08ac125003e 0xbbc45e825b027a 0x49400f8b53022a) (w 0x7c05d8784803f 0x1be43c2401f82c6 0x9cc0ad876102ae 0x4da00fc01f0f4e)) (q (w 0x23c09c411581fe 0x12141cc852e8233 0x46e27f84fd12d2 0x16d443d829d119d) (w 0x47e32a88d90b6e 0xaa2092c38f157d 0x47c50641278d6e 0x4ce13582ac823f)))))) (q (q (q (q (q (w 0x21244538a0f112d 0x333c03c41418f3e 0x53e0f68078828b 0xc220a9c30b00f1) (w 0x1104076881907fe 0x1e20abc8a51102 0x1b3c389415b9a62 0x64e18b87f68313)) (q (w 0x1e20eac5ff1b79 0x24746ac41e58aae 0x2444076868b050e 0xa3c1d2872883db) (w 0x14ac6de8d591532 0x1c1439780bf0182 0x2b0c37a89bb0cfe 0x1e205fc09b1c7a))) (q (q (w 0x270c62240c19602 0x86e3c080788403 0x1e469989051019 0x9460d28292843b) (w 0x1ab212dc32900f1 0x11042fa80330ac6 0x1c1450e89bb09e6 0xec1d4425d9b7a)) (q (w 0x11042798df08077 0x2cd4148801884bf 0x127434e4261837a 0x249444b41ad835a) (w 0x32cc1a381c884e7 0x2bfc05e812c8393 0x12841574287862e 0x23bc6cd428f978e)))) (q (q (q (w 0x231c1698cbc8523 0x127c051844101da 0xb3c4e280cf0942 0xa663b888a08527) (w 0x1adc33781c91789 0x28c09941c98d9a 0x128439b8bc68267 0xcbc47b87c8853f)) (q (w 0x108a176c7b70f9a 0x197c6a142ef8146 0xb5e16b853e85e3 0x55e0518157107d) (w 0x1a22185c3171545 0x1b62186c317083a 0xf7415343238146 0xca60488260864b))) (q (q (w 0x208c475831714c9 0x244519432d90b2 0x2be0578834865f 0x267c15b83d30d55) (w 0xc92199c9110d12 0x1ad41a78b7b038a 0xc4c18880510d96 0x9ac16683f51052)) (q (w 0x13cc3f388cb104a 0x14607685c5149a 0x20540e2c31707e9 0x1460768051116a) (w 0x3b418b832f0665 0x28c1c582ce864b 0x5406d432f8122 0x1a603482ce81b7))))) (q (q (q (q (w 0x22044078e0b1105 0x362a199c8451056 0x1cd439240af815e 0x62c04b878a866b) (w 0x25e24c88b31266 0x128413582cd1cd9 0x31e42064339938a 0xd0625082ee867b)) (q (w 0xd1e6ab832500f1 0x272448889590f25 0x3b4411832d0d7e 0x2bc1948932865b) (w 0xd942cf4357837a 0x150422084a1006a 0x1e41ab8981059e 0x3b434888811a92))) (q (q (w 0x347c70185890832 0x2de05b826086af 0x26420182310711 0x2dc1678e27178e) (w 0x8c65cc812b0b6e 0x128401a83650845 0x34ac05b82cf0882 0x220410f82910a82)) (q (w 0xd5c70982310836 0x1e41928e068463 0x8c4702432580a6 0x11b45d342319c3a) (w 0xd5e0bd849308a6 0x192c09482a10c21 0x62c25a85a7007e 0x12c3b1817b06ae)))) (q (q (q (w 0x2441678a4d09da 0x2bac3c3830f12be 0x5741fa82bf137e 0x4ac40f8c2506de) (w 0x1442db838101da 0x100201fc55d0702 0x1d641268165008e 0x2443d584d306ae)) (q (w 0xb3c44184990956 0x20a43bc830f062a 0xfd43b881c511ee 0x203c6b4826b07b2) (w 0x21f443a87d91102 0x3874076812b007e 0xfe7028e130462 0x220a025c64f0649))) (q (q (w 0x12c1a380518c9e 0x2422025c03f1c3a 0x3874076881f038a 0xe042db803f0096) (w 0x203c0e2805082bb 0x3874076815d1102 0x229a01fc03f0096 0xfc702404b8c9e)) (q (w 0x12641738d9c807f 0xb0c5888dda80a3 0x20ec418805111ee 0x164c4f9415d907e) (w 0x2ee4148854b0317 0xa8602180788463 0x20ec0ae85b91cba 0x16e423a415d807e))))))))) (q (q (q (q (q (q (q (q (w 0x2442192c8e3057f 0xb3c5e383578102 0x22bc13080b70122 0x279416c81d286b3) (w 0x1d440cb839f073a 0x1b4c18983111536 0x2904565849d0cb6 0x13c27784f1013e)) (q (w 0x108c11382290456 0xb3c5e384410066 0xd6403c8dbf138e 0x157445787e1117e) (w 0xb3a0e9c0ed07f6 0x1264250822985ce 0xafc0e9435991ee 0x74e0ae803f064a))) (q (q (w 0xfc0e982bf1141 0xafe1a3890883a7 0x1e414880430a95 0x57415f83258b72) (w 0xb0c30e42bf83a6 0x18ec13285c7195a 0x28743a0891d0bb6 0x2f1436286c70d92)) (q (w 0x229c12683170bea 0x8c432785410eb6 0x22842dc80790522 0x5740e982bf114a) (w 0x3094109415d807e 0x74e0ae803f103e 0x20fc2f388f71061 0x814488421380a2)))) (q (q (q (w 0x198433487250d1e 0x1e4c414420584d6 0xc4410282c915d6 0x1574126812d0626) (w 0xa4a102c26b01da 0x110417780351a1e 0x208c13588b3059e 0xe3c33280968463)) (q (w 0x1d9c082823105ce 0xcb446e8637040a 0x157446387e51046 0x3b42dc85b307f6) (w 0xfc0ae81d30426 0x26645658a9a812f 0x1c14023809f09e2 0x27145cf84230066))) (q (q (w 0x4c21082e7059e 0xb344e581ff0fa6 0x84c07683fb0aba 0x1a603488f6808f) (w 0x27e3a9875d0ee2 0xce40518dbb1029 0x244404884e3059e 0x1b143658903131e)) (q (w 0x11c04f824d069e 0x11e10980ed0256 0x1fec3ca80891b55 0x108c19e83bd0122) (w 0x2e416789c50882 0xb3452489cb0026 0x263204fc0ed0586 0xb9c27180130122))))) (q (q (q (q (w 0xbbc47b881483ff 0x27c0ff82cf0672 0x84c0768097008e 0xfc09581d30b66) (w 0xb34034404782ba 0x228444b88130ee2 0x57401f8047114a 0x1a62578828808f)) (q (w 0x25e41f864f0659 0x27e173838f0261 0x39c24384a505e1 0x2c940518bef01d6) (w 0x26ec04f82cf0882 0xd3c72e86c51206 0x1f541fd855d049a 0x28c1aa84868263))) (q (q (w 0xd8c1be82cf0882 0x4c43aa842d081a 0x74c04b88090bce 0x4c601f815d008e) (w 0x25e04b82cd00e5 0x4c25d826b00d1 0x9ac575406985ce 0x25c03482cf00e6)) (q (w 0x57401f813101da 0x33c40254069808e 0x204c1668363110a 0x11c034882f114a) (w 0x1e201fc03f02ba 0x17c6a480478b0a 0x239443583171546 0x228447187870c9e)))) (q (q (q (w 0xb3c457883b07ce 0xfc001814902a2 0x1a62db891e8097 0x25e025803f0256) (w 0x1cbc39f82c30691 0x1c9450e8cad0d9a 0xd42ec831704ca 0x193c2a086471106)) (q (w 0x34ac03c88810522 0x110411685b90b6e 0x12c01f8003059e 0x220a098ce05012e) (w 0x16dc32786470616 0xc167822d01da 0x25c098805f1c0a 0x38b2025c03f0096))) (q (q (w 0x25e09586e7183a 0x1ad41dd86f316c5 0x28c37d8cb309ba 0x110404b805f1396) (w 0xf41428e0104e6 0xc0a882cf0256 0x1e1a01ec04b007e 0x4f44a640978042)) (q (w 0x1d5401087728263 0x614192813082bb 0xf402581490256 0x25c7304185807e) (w 0x154a04bc13d1696 0x3f43278cb31456 0x17c1358003059e 0x12641c382d681fb)))))) (q (q (q (q (q (w 0x3f4216833d081a 0x28c28a815d01da 0x4ac220818500be 0x50c0a682cf027a) (w 0xfec01f80030292 0x1df207ec03d0096 0x3f415985f10042 0x4f40a4804b007a)) (q (w 0xb3a01ec12b007e 0xf643ba83410172 0x212442581071016 0xfe4e988270866) (w 0x2bac34486191309 0x12e16782ef12b2 0x9ac2d98853013e 0x274c01f81071016))) (q (q (w 0xfe41384331092 0x214a07ec03d052d 0x2242d9834300ba 0x13cc205801b002e) (w 0x13b471686e71096 0x24341638714802f 0xc6401a86b7032a 0x39bc55185b30e4a)) (q (w 0x5c327885b0bea 0x16e454d80790776 0x17c13586fb1982 0x11044e983fb01fa) (w 0xfc00182cf008a 0x10cc413885910aa 0xf43eb884d1092 0x1e200bc55d0256)))) (q (q (q (w 0xbc4c0401b84c2 0xfe029803d80f2 0x26cc5e381a505bd 0x380c197824f03da) (w 0x22bc01f881f184a 0x238c450883b10fa 0x5c136801707ce 0x1164d78078807f)) (q (w 0x11201ec5b90079 0x16dc01f404580a6 0x123c0d2828c80bb 0xcbc1c5889b1366) (w 0x1dc41678e03005e 0x2204439880f1ad2 0xf4095805d0f76 0x23aa01fc017007e))) (q (q (w 0x9b401f405d8c9e 0x15145fc403f802e 0xdf419489b881fb 0x49455f82cf178e) (w 0x41e07e8a0d07ce 0x26e20a6c9af1c65 0x2cd40488abf06fa 0x22b414788f70586)) (q (w 0x283409285b3059e 0x53472e80ed055e 0x41e01f8017020e 0x5c08385431cb9) (w 0xd1c327806c824b 0x5c0838543024a 0x40c0a688a0820f 0x20ea083c107002e))))) (q (q (q (q (w 0x150c083803f0426 0xe2c5e34125802e 0x226c197808f03da 0x238c457881f184a) (w 0x15142a18107007e 0x1e2092c125002e 0x5762dc814d88ae 0x5c2a2803f024a)) (q (w 0x20544e288f6824b 0x74e0928e5c830b 0xe3c08ec11d1415 0x2f1c4e141ed85ce) (w 0x5c45781ed059e 0x3b40928107007e 0x28c45841ed83a6 0x2e452441ff8122))) (q (q (w 0x84c47b81ea8427 0x1ffa109c2e70932 0x1dc40f5422d859a 0x84c167822d030a) (w 0x41c01f81ed055e 0xc5c4844185824a 0xfc1b182cf1382 0x6140e980ed020e)) (q (w 0xadc32788de83d7 0x8b43ff80a30b66 0x7ac1578363059e 0xfc09281d3030a) (w 0x1dc41674125820e 0x151444b81f7030b 0x40c45288a10a86 0xfc08381251026)))) (q (q (q (w 0x41e4ea803f802e 0xd5a092c03f052d 0x7dc16781d38942 0x150c2a2832f1096) (w 0x21644138849002e 0xfc092880b020e 0xfe01f885509ae 0x5c0958543000d)) (q (w 0xfc0a88e03007e 0x2e5c23581e2800f 0x41e28e85451336 0x4ac45785b31b29) (w 0x843c2412582a2 0x15140ae88ae83d7 0x1c0a880170a86 0x4c410741ed807e))) (q (q (w 0x1ba098c1490256 0x49409885b303d6 0x4f40a4800703da 0x5c095803f041e) (w 0x150c174884a800f 0x135c01f8007002e 0x14b2003c00710aa 0x13f200bc41309fe)) (q (w 0x62c148403f8cc6 0x144c274805300f2 0x1c09580dd17ee 0xb6c588878680df) (w 0x240c362834f0586 0x6f441a8091025e 0x1be037805300f2 0x1bc11c80531c45))))))) (q (q (q (q (q (q (w 0x29b2037c3810b6e 0x2441678b9b072a 0x24740df8cb3121a 0x1b1436480790d5e) (w 0x33d2092c34f1a92 0x1c9435b86a71a92 0x1c5434e81950bbe 0x27c421d80bd093a)) (q (w 0x37407480e517ee 0x4c63f085890256 0x2e6c2b98c3d1899 0xb3c04881bf072a) (w 0x14c575882900f2 0x309409282390262 0xe04003836f103e 0x387403785b70aba))) (q (q (w 0xb6c2c2877880df 0x128405782ce824b 0x49447b40af9102 0x220443e81bd015e) (w 0x32cc0488b9a815f 0x10ec23741258d5e 0xa9c358871f0bbe 0x198434b869b032a)) (q (w 0x19dc123824b0622 0x126409286c5069e 0x9ac3b888f7059e 0x1e4057880f1ad2) (w 0x21d43ec88811a92 0x16242ae806f10fa 0x1be70986591c3a 0x112057c4a10805)))) (q (q (q (w 0x2bc1c0404580de 0x11441082cf0646 0x27840378545000e 0x2be06e8a40808b) (w 0x1bc022803d10f9 0x203c4108184807b 0x2204439887d007a 0x1c0378545008a)) (q (w 0x11606e886e807b 0x33c2037c5771291 0x141c01e41258146 0x115c65c403d800e) (w 0xf44ea41318a8a 0x351a01ec0070a0e 0x10c03c818580a6 0x33c4703418b807a))) (q (q (w 0x12bc1ca893083d7 0x1cc16681eb0122 0x171c31d41ed807a 0x1b1c18b874103a2) (w 0x203c19986471106 0x387432781ed10fa 0x7b60c58e69007a 0x7aa109c64f0079)) (q (w 0x7ae03980a3059a 0x203c6b481251105 0xb3c70e821303d6 0xf40c58e6903da) (w 0x15a40cc8c80824b 0xf240e0828d18fa 0x62e4d7854506d6 0x1c01e81998c9e))))) (q (q (q (q (w 0x112c12741eb824a 0xa344dd8b6083db 0x1e424581bf0d8a 0x109421d8d490b6e) (w 0xb3c19181ed0c9e 0x4940f585451042 0x121a109c03d000e 0x1abc4dd88ed04a2)) (q (w 0x203c6b483330d8a 0x193c212843b0426 0x2084167832303da 0xf4092854503d6) (w 0x27540038507000e 0x278201ec0070a0e 0xf4095891f02a2 0x7ae1c38748824b))) (q (q (w 0x1f8c047801505ed 0xf2c0f584551282 0xc09e8007024a 0xf43738dfd1c5a) (w 0x2b6408341258256 0x62e2a2818b0382 0x240dc888d05e9 0x2b6428e81071c1e)) (q (w 0x5432c818b0a8a 0x37f4716813d000e 0x49401e812b0dce 0x35fc63980d2820f) (w 0x1a0404481e3002a 0x14241e7853f0862 0x540c3845a802b 0x9040a4813d00d6)))) (q (q (q (w 0xc3f6812b0286 0x141c0838007007a 0x1ac01e4015800e 0x155c6ea406b8256) (w 0x1ac340853f0a3a 0x142409e819903da 0xf40a181070482 0x1ae00a8545000e)) (q (w 0x25045f3844b0515 0x904284801500d6 0xf40038143020e 0x1e003850713aa) (w 0x5645d87df007d 0x105201ec0071c05 0x5c57686db0952 0x12745c98132802f))) (q (q (w 0x4b436280e90d5e 0x3742dd403f869a 0x204592406b83ce 0x2832069c0a30113) (w 0xf601e8007053a 0x1a9c18081a90431 0x2592083c6af0d72 0x2444eb4125807a)) (q (w 0x1fa416784a10846 0x88c20b8232830f 0x41c362834f0472 0x87c2c488bf11a2) (w 0xfd4189831111fe 0x9ac10580ed059a 0x62e11c822e820f 0x66635786b907d9)))))) (q (q (q (q (q (w 0x2bfc29684f10db5 0x1b14382834f0ba2 0x1f7425484ab0332 0x41c2da88f7116e) (w 0x9ac16683f50622 0x3b447f81871002 0x4944aa89230416 0x9340b24107807a)) (q (w 0xb3c5e38d2482cb 0x29444a5850d06fa 0x16a0c3c3cb190a 0x10e42368a41061e) (w 0x37407d823f0a1a 0x1144642869f0472 0x70c3708be71866 0x166c0f3859515b2))) (q (q (w 0x142a02dc5490796 0x32145f386f50cde 0x28e416741b9830e 0x200413581b90ee2) (w 0x25544b288ff00b6 0x41c49188f10a92 0xf468b803d0256 0x1aac2eb8dee80b7)) (q (w 0x1b1c35c89990e82 0x1a4a083c3170d8a 0xb40fe824305b2 0x241c0838a29102e) (w 0x3b42798995038a 0xb66ab83170bea 0x106a0dcc2e30415 0x82a0e1c7e90fea)))) (q (q (q (w 0x128416781c3005a 0x25542fa83170372 0x24ec478402d807a 0x2594522802d0a92) (w 0x248c02d8589007a 0x16c4a1802d807a 0xb427a405b807a 0x162c00a41b9807a)) (q (w 0x1b1c07480e5074e 0x7140e881931452 0x14ec13582cd1c16 0xc5c0dc85f51152) (w 0xf40168ccb00b6 0x5601e802d04fe 0x5401e864f1489 0x16e261834a805b))) (q (q (w 0x255416680431001 0x140a0dccd1711fe 0x80c38080ed01be 0x171c1d385a50cce) (w 0xf7c35c891d0c3a 0x117c36286c90aa2 0x64c5e18a2900b6 0x259418b86410372)) (q (w 0x148c01689550bea 0x25aa00ac03d002a 0x5600a802d807a 0x6202dc72b08c1) (w 0xb0206fc9610376 0x37e0dd80df04ea 0xeda0dccb81173d 0x267c17e826500ee))))) (q (q (q (q (w 0xb3c04881d280ef 0x82c491806301be 0x37e32788f111fe 0x70e4af85b513f5) (w 0x45c4458b2301ad 0xbf417f826503ce 0xb7436280910d72 0x173c02d41c58696)) (q (w 0x22dc3ee88d115fe 0xf1c1c28de680b7 0x24620e8c40b081a 0x13c43b184ab0492) (w 0x21a43fd852f09de 0x16c2da81d10822 0x24743628705069e 0x345c478868b1206))) (q (q (w 0x9940c5405b859a 0x16c362888b069e 0xb3447f89031392 0x62e15d812e80b7) (w 0x714188831300b6 0xb340768d1711e2 0x1dc4100405b9002 0x248c02d82cf053e)) (q (w 0x200400a89550256 0x193c09280ed007a 0x4944aa80df0416 0x35a02dc03d002a) (w 0x291206bc11713be 0x258202dc03d00b6 0x23dc40082c302fa 0x1a3c4dd81870ee2)))) (q (q (q (w 0x6e4250870f0e0a 0x24bc167864f1246 0x255447888ff1a2e 0x291400a805b007a) (w 0x170c15e405b807a 0x16c31b865881bf 0x5f60218d16822f 0x3444ef89350245)) (q (w 0x12bc16784bb0e4e 0xb3415b80910146 0x255408b817d1002 0x37c03c88f10416) (w 0x49400a803d0256 0x37440340d180b6 0x11459240df825e 0xda406e8076808b))) (q (q (w 0x1dc02282ce80ef 0x382c36286c71206 0x255408b80431002 0x34447888ff1a2e) (w 0xf4092805b062e 0x1ba45634015802a 0xb2021c4f300ea 0xf44914015802a)) (q (w 0x339a016c01502a2 0x4ac31f87a50042 0x864788143027a 0x16d43c384091695) (w 0x4ac01688f10042 0x540a4813d007a 0x1e200ac03d12d6 0x13a2010c053016e)))))))) (q (q (q (q (q (q (w 0x2c62d402d932e 0xf60e0899b051a 0x1160e3818f0359 0x14e0ef85450aad) (w 0x32cc07280450559 0x1a1c06f404584d6 0xb9c259860480b7 0x195c44b40758aba)) (q (w 0x47c22b8dbe80ef 0x16205bc5070a96 0xa746df40598092 0x2dc098811f01a3) (w 0x6e4250805a816f 0x12436c405b8796 0x1ad44c78dba81bf 0x39407480450002))) (q (q (w 0x1944323861a8003 0x24cc34585cd123a 0x1f6443e8001164a 0x28c2ae812b0fde) (w 0x11605b8d491cd2 0x37c02284a11cd1 0xea022c2cf016e 0x11441588091b3a)) (q (w 0xb3c05b80490a46 0x11632b8e128077 0x112074cddf1101 0x79201dc0b70076) (w 0x378a08bcd49005e 0x106439c8b2b0d6e 0x49629189390c3e 0xe545cd807b12dd)))) (q (q (q (w 0xec6a480791892 0x1ee05b8091022e 0x1c5400b8195181d 0x25bc12a8586802f) (w 0x9a4624839506e6 0x1e43288345024a 0x12436c803b1a92 0x49605b8e69022e)) (q (w 0x5c1fe80bd1265 0x16dc3f088bf11ca 0x1574734807b024a 0x9ac32883451a56) (w 0x2dc08b80490db2 0x126447d8d8a802f 0x16dc47d890e80f7 0x148c00b849900f6))) (q (q (w 0x387405b81170076 0x5e05b8045016e 0x204c2c4825d188d 0x1f4c41187ff138a) (w 0x238a01dc5230092 0x2c9203dc8a10682 0xbbc3ed80810002 0x8c2000c0a307f6)) (q (w 0x16e400080cf0942 0xb3c01d807b0b66 0x61fd85230092 0x238c1ec80b90f0d) (w 0x17d4452403b87ce 0x1c7c48885db114e 0xab435a86b11392 0x1ec46268b87034a))))) (q (q (q (q (w 0x138c0488a7d0b26 0xec2dc80790ca2 0x4c2a0854b04d6 0x12400082e703ee) (w 0x2102000c0170aba 0x20ec009c6510ce2 0x441f882f00a2 0x312000c523002e)) (q (w 0x26642128ad306ea 0x36f456b87050876 0x357c328882509e6 0x1243ff89c51026) (w 0x22201dc523002e 0x1e42dc83e7178e 0x1ee16780a30a46 0x1b4147856d12b1))) (q (q (w 0x194436b85230206 0x5c167803b00f6 0x151408e403b8002 0xec173838f03ee) (w 0xee0008523002e 0x20ec036c54502b9 0x6000803b1cba 0x293443e87311105)) (q (w 0x3b4734865107d6 0xee00b80011c0a 0x2c2a03dc4a102ad 0x220444180d50876) (w 0xb3c32883eb149a 0x9ac01d849900f6 0x470280df01da 0x45c0008e1d002e)))) (q (q (q (w 0x16e464780018002 0x1c44457403b80f2 0x12a03dc0790b72 0x232407681f704d6) (w 0x12e081854b1cba 0x6541eb845f0311 0x20646f8839b0a9a 0x11041778309006a)) (q (w 0xfec051807701da 0x2b4568407784d6 0xd41ec843b0efe 0x27c44b82731166) (w 0x1dc16781f70a82 0x87c1fd855d04d6 0x16402585890076 0x461b80170002))) (q (q (w 0x5c029803a802f 0x11200bc6570002 0x384a000c0170002 0x254c506401784da) (w 0x12e3fc80748077 0x19540004059859e 0x195c17088ae8003 0x20ec47188a11982)) (q (w 0x12402f803b0b72 0x1e40008003059e 0x13141bd80d880eb 0x1de2ba8009000a) (w 0x6c203ac65500e9 0x141c2a5408189f6 0x2b603a84570113 0x1bec26e858d06d9)))))) (q (q (q (q (w 0x3b4220801f051e 0x28c08181df1192 0x17c1358003059e 0x368c66f40b78092) (w 0x1a8c11a81b30346 0x225c052862904b2 0xeec72840bd827a 0x8cc2d881e70b2a)) (q (w 0xb3c12c81050d46 0x1944024805f0006 0xe8c3798c88818b 0x330473784f90e46) (w 0x31420f81630082 0x3b4051812b0ca2 0x162422080350a9a 0xb3c1fd821f016e))) (q (q (w 0x12402f826b0006 0x110401a81950e26 0xb3c2ae812b017a 0x9ac10f83fb0006) (w 0x2dc2c4804900be 0x19442538054806b 0x4ac01a84770562 0x20c201ac04900be)) (q (w 0x20bc028883b0026 0x2f423b4013907e 0x16242a081810256 0x4c13580b7006a) (w 0x402f8003059e 0x1d410f83fb0092 0x4e32b8655015a 0xcec0524035830a)))) (q (q (w 0x4c0008e130083 0x4e32b803500f2 0xd66df801f1421 0x20da028c92b1419) (w 0x14c052801f03da 0x12432a80d100a2 0x36a00fc0130002 0x230c13d8977052a)) (w 0x2943c3819d0a3a 0x283403d85b90296 0x4f4024807911b6 0x14600980010006))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040437629277175839),(1,1761313),(3,9150643533478849101855),(8,12215115830),(9,1040437629277855775),(10,136352328269855),(11,119860592787552),(12,101716906598566),(13,127005875159086),(14,8486511185786644996129),(15,69823731210491987519553567),(16,1040449723704139807),(17,127008022847647),(18,623991301299312499258460430386),(19,4649849668905177246855952763819621033412083729),(20,37782916774043986778521632),(21,118210050277488),(22,9298217483321558515866),(23,15235399794),(24,1414163272303001611),(25,156547503123621811077211596800599508926496),(26,128657894260769),(28,47189622319123981246824399612898648081),(29,986402130331287667),(30,1121525515335164018),(31,86062534449152447851824828839845156601116689093091346),(32,1040437628539510817),(33,512544958775088601273431482390),(34,13826007136),(35,837770146273452078),(36,1581239),(37,9187519000082476818547),(38,1135009922716500082),(40,69823509795512210425233439),(43,102816619053134),(44,9187519000081939193942),(45,4766908537161725260207902129643542),(46,136354542354552),(47,12214255649),(48,284745856257174233466464870422),(49,14430101687),(52,8265069192108837838881),(53,51687297549436662562676758),(54,1058472919917543537),(55,70424393627088876133285920),(57,15100985398),(59,5050891987919362433336825118695577),(60,1425454),(61,119858445303904),(62,8782565635006407006921444039057430),(63,1058472918306521134),(64,4612095891077415190557),(65,990912328102273181),(66,927841582420713503),(68,1040456323190874227),(70,1008911880251375649),(71,14161666199),(73,3772805504495305943272654243029002),(74,39050494402023955194540573574253772831),(75,557135586673847535387002806296),(76,8265105228602438516848),(78,36225235698085299616916780016313040927),(79,1058472921126330575),(82,106112536551457),(83,12282363950),(87,46848273857044879218393120),(90,71281879755114352782148243267682295833),(92,127008023109785),(93,6509830169),(95,164715609056293214608402239853931062886425),(96,11806681854848652394528),(97,96718677764131256539545629),(99,119307683184793),(100,8670960626971792859293),(101,1135009922649309238),(102,8671010169315599974433),(104,136354945687659),(105,512536495962291888944903872538),(107,7933032308978427805810),(112,7084252369418885275673),(116,9150512885652033036366),(119,1824007880823816219),(126,1058472919918108786),(128,118208171581585),(130,129206509478033),(131,6510963002542203947807878729392159),(132,2332717292293651395036583345496090),(134,842273747042017394),(135,117661637238967),(136,113262248452210),(137,129206643695786),(138,981886984086872220),(140,116012369576095),(141,67797768039999964398932169738355474454),(143,15705055338),(144,16711803063),(145,14228750536),(147,1950089428668399638),(150,284745856294081232413839851546),(153,93695994163116321102151711),(159,71032472535644281364529266),(160,623989487689375270816709279792),(162,129205167005742),(163,864778000075456545),(166,127008761307182),(167,102815948431406),(169,102815948292142),(172,1008911880117420065),(173,1121523314097201198),(175,5111707020012651614580096152895518),(176,105563854987328),(177,9664471073),(178,4169401060404111015953),(188,12618117929805699014681),(191,105563787370529),(192,19109802617489906722472713629464903711),(193,83569393803297),(194,13824811039),(197,10552505997883349393434),(198,118210050777247),(201,309521584070535900715809177632),(202,194620672491619),(203,14905419600110310195234),(204,1022591367418737079345844994074),(208,1884207),(209,12081004712),(215,8670811988390866919538),(216,37782326473739374294351901),(218,8302021240248908120221),(219,13825671192),(220,871580820129416288927610495008),(225,69520319015320778973880379),(228,589389831027239135962893374267281216110614),(229,102816619552880),(230,277330306866150144393750085666),(231,123159195344929),(234,309514329630174497402702463008),(238,8670811987840976789619),(239,15705309280),(240,8302025743848803926161),(242,136354945843246),(246,71032915284526946693070962),(252,284754017687187867269845041178),(253,11408908334),(255,1040445317067300887),(258,11601353006101201503134279967886823547722038141069315061047313),(259,188030649950359),(260,1116998272919207993),(261,15436824666),(262,58337607600939421387718800),(263,864778000343646241),(264,1008911879848984609),(266,8670987630975357657242),(269,9298217485518836817966),(270,4766829272729370187430001906024479),(272,6369444173129812637842476311650351),(276,127008090218582),(285,34712057819312087065533747433459632737751801389090),(286,102816485294234),(288,1277980),(290,794823699591872109683300106262),(295,8671010161618616500338),(299,71284395073505132211378290059744043040),(301,129205166882862),(302,170161290366645055612344402610657182367776),(303,2535585955985303265378411156332566),(307,1099007517198532722),(311,1824007879146070043),(312,11289920815357093109778),(314,100617462112370),(315,102816485367922),(316,102816619585650),(318,837770146072125486),(320,102266796662899),(323,4560672553392917500976819464418758313734570015),(324,117269494144196338226946082),(325,123709286916303),(326,1058472919313989746),(332,539778430713542864487787716640),(333,7969808679346279465096),(334,136354945687727),(335,74961887327304886010978391),(336,129207717257262),(346,136901748514988),(348,8302025743848468324497),(349,14430101527),(359,1753174),(361,14315123814493904920648),(362,75263749811297729922900116),(370,864777997390716961),(371,127008090284239),(373,8265069192108837707809),(374,614076294640216583453972627486),(375,284753715345052498620269723679),(377,11437697482706760646694),(385,1008911880117485601),(388,26297162157928485549760538),(390,710615365687965782955581202463),(394,7600923335263932358715),(398,119861331804371),(400,1135009371148263485),(405,1139535512979595432),(407,8671010108833265868823),(410,1670871199909281824),(411,1008893188418953249),(413,127006546452625),(418,1135043459364593779),(419,571983611118188938019704406047),(425,105565264421008),(428,571990864525631769989467275296),(430,871575679870109442291643645984),(435,123153624596544),(439,837769593967476787),(443,8338910223695779127410),(449,1468229558850879559),(459,1121523315976560841),(464,1040432681274490926),(469,1589821252104175642),(472,1666451723256750181),(473,128655344058414),(474,11806681881237535555616),(479,8458388797232750554108603306311706),(480,1414215499172503594),(481,1032495794575179479080858001434),(482,34231515423619814515075923824446013471),(486,121510666289355),(487,123709622419609),(490,262473514573408822846990909450),(493,63140865388219903370051416335550390344),(497,34760011924706101771321366),(500,76170997645882707940958322),(501,1135026966690013277),(506,299616248522722925113529073690),(514,138553901154417),(515,111611974123661),(524,123159127916625),(526,1032479775902164654429017956383),(531,136903762043084),(533,129204227285038),(539,12987016787981905813536),(549,120410819158130),(554,121510733349021),(555,127008761307311),(558,224307486441571),(561,95668115750942),(562,123705729720470),(564,136903761952921),(570,136354945687598),(573,819738702582046743),(575,3579439765654531617179110517549393493321203744),(581,792357796619728951528634843168),(582,14430101654),(584,104576326562183576145059869),(604,93695994163116321169399833),(610,75263491412736369298186390),(611,14430101663),(612,37783396492986988307603485),(614,1008925627905581208),(615,37781108803955435071840278),(616,1058449279075868826),(623,12214255646),(624,1062978720179241074),(626,13960339657),(635,14429708442),(643,129208120205519),(646,1139531116342493384),(654,1058472920589369458),(655,126457662898204),(658,136351187288184),(660,15503999127),(664,299616551934913576221182001177),(665,12282224673),(666,36574286205931623916429337),(668,9150296712868308394014),(673,1058472921126355058),(674,129208120270962),(675,15705358563),(676,15436898419),(677,15705333875),(682,11437526309087280939033),(684,284755831075917288663650066470),(696,1040455769877454919),(703,13282160193960348811304),(707,136355079848104),(711,12987070831177367224400),(720,13356097706),(727,702645111263453217),(728,138554371571884),(745,37783101264017565484982304),(750,13651113095329869389874),(753,134705409581170),(754,127006143307822),(756,4612122915974116999197),(757,134155586650226),(759,1099002567986659442),(766,1121520566325100658),(769,1139547610090455154),(771,1121520564580032626),(773,1139534963089514610),(777,1135041810500321395),(785,981870488190722141),(787,460560846853634004508767567904),(792,262473514573395310948597170186),(796,240186664156269352916145717279),(800,1884267),(801,13355974815),(802,103367400765086945107173401),(803,9298276019114752237646),(813,213857293451274),(814,106115422740637),(815,216056316706826),(816,14315123789751604543522),(821,3449143),(822,1418687215110324256),(823,3547451),(827,11806461178467179749408),(828,128655344132262),(832,123709286916241),(833,3514653),(834,3547421),(841,262473513392659557448776220682),(842,309521584070576445756839034909),(843,3187043),(847,130306356666570),(848,127008090284191),(850,12618009843415447429145),(851,11437526296992653131814),(852,3219763),(853,94905288935630121780789279),(854,12618090910408166268998),(855,3383607),(857,29319845686869884500394006),(859,3547447),(860,3383611),(861,2810171),(864,13872496542762679066649),(865,6752305564330484818070),(870,3547457),(872,1121523315238363340),(874,1135012671697158205),(875,1058472919918043250),(876,13825916982),(881,15503843530),(883,1008911880251637793),(886,123705729720474),(888,284755528881373903497283764246),(892,10671562897),(894,3514715),(897,11585118278274758623261),(901,981902929220288671),(904,123709689282674),(908,309521583664748076135027572765),(909,986399382491603098),(910,1062978719843835950),(920,37783396492999085485949016),(921,846779546565165170),(925,1058472919649796142),(926,123709756661965),(928,3416445),(929,76170997623370208167714931),(931,1017928977057505394),(933,1017933926604423282),(935,9298276030116244635762),(952,36574175444400187866800160),(955,127008023109655),(957,963870386419859479),(964,1058473471284658290),(971,124259109585010),(974,614088081740830405415163560081),(977,614080828111832955135581224991),(993,129207314800791),(997,1040433780786192499),(1000,869297544567799922),(1012,968376186748395635),(1013,8670987648019868508330),(1016,8670987648019868377263),(1017,1121523315976298665),(1018,981902930159788147),(1022,129207717494991),(1023,15704965174),(1024,15436529718),(1025,309521584070549423609117614102),(1026,12214255663),(1054,129208120172658),(1063,129208187412594),(1072,129208053063867),(1077,1134973634403524720),(1079,129207314800794),(1083,127008761258159),(1090,8043744286519219970071),(1091,12766061198457352970266),(1092,10671595673),(1095,11806479192865621991456),(1096,1121511768487010418),(1097,1117015867252736089),(1098,9298122867041077305433),(1116,10604191774),(1120,16980426816),(1121,1017933376915914866),(1122,1058472919582457970),(1129,113260301795358),(1133,15235137650),(1136,931007081019790602812944941112),(1139,11806208971389616259097),(1140,8670987648570161209459),(1144,1884366),(1145,37783174906860529969782809),(1146,4464580488031405129753),(1147,36574175444400737622622240),(1149,127008090284185),(1150,1035907085978312785),(1151,1884334),(1153,3383583),(1157,9150621011629736509529),(1158,11437373169657520209951),(1159,1117015863091658841),(1160,10551947470165694996502),(1161,1058472919314014322),(1162,869296444452053104),(1163,1067473522573025395),(1165,981902930159517811),(1166,3449209),(1168,309519769833269774274917711901),(1169,15436873824),(1172,9298217486070337626226),(1174,9335110967620082983114),(1178,968388282987159702),(1179,36574175471427282584936465),(1180,36574286124865180886564896),(1181,1135036313882026191),(1182,118209782366383),(1183,102816082542622),(1186,8486484160886587252763),(1187,136904701567183),(1192,539798076791228337436114542617),(1194,16644882552),(1196,86441553801713007995387935),(1198,842273747041992818),(1199,864776897878794299),(1201,1040418382992457758),(1202,15436562490),(1203,10738720921),(1205,15436611648),(1206,871575682010008341325995057232),(1208,123708951281809),(1209,123705729663121),(1210,11806479192865622130736),(1211,102266998014131),(1213,1445688469694595114),(1214,309514328670813196232205615135),(1217,1121525514999652527),(1219,118208238706841),(1223,3514721),(1224,37222805907830878543908830464879026208),(1225,309514329630138468605683433504),(1228,3383643),(1229,1058473471284396146),(1232,2580767),(1235,842273197286178931),(1236,36574286084320138514333728),(1237,2629943),(1238,2398324453952576544793),(1240,12654984380961251581974),(1245,3383639),(1246,123708950978711),(1251,127008023109815),(1256,13825720350),(1258,13825998912),(1260,120409073901718),(1261,136354878570616),(1266,3416411),(1275,86871083188271),(1276,1134992872366907451),(1280,113262583087151),(1281,8670978641370436698256),(1284,1008921229120831632),(1286,1917102),(1287,4612122915974116933661),(1289,1135030266030686301),(1290,138554371612844),(1291,123159598211216),(1292,15503851727),(1293,284755830743754298146871984154),(1294,3383667),(1295,3039553),(1298,1116998273120780461),(1306,571996609764109550677863374870),(1308,129207314866383),(1309,9298275992726473170974),(1310,13960339607),(1313,1116976274834137143),(1314,16913318012),(1319,74961665682618988334882871),(1320,129207314800838),(1329,11745444009),(1330,11585073225236054728730),(1335,11812552750),(1336,123708951281825),(1337,129205166981166),(1338,11208482970),(1346,1916975),(1349,12765583798203610259485),(1375,128657491878086),(1378,1058448728715903022),(1385,12765709902292852490266),(1386,13960339531),(1389,1139539913509298381),(1392,8523404687681785553040),(1394,120407261962397),(1395,11409866798),(1397,26296202859679909463449626),(1409,29319845722928921377816598),(1410,11812593815),(1411,10671570977),(1412,3911169165216524156938),(1417,106113543618705),(1418,1058466873409683661),(1426,10551929453568162258970),(1428,15348200029416728420384),(1429,106114617491601),(1435,128653061382168),(1436,7084369463005371957271),(1437,940939013525403965817992208413),(1442,36573843362462369485094944),(1449,869298093518168209),(1450,103916332564659),(1453,65289853522526062886723734),(1454,14020088505352482938909),(1464,1058470171944542378),(1465,111829918476942290041921591),(1468,16913121404),(1480,9298217483319410770074),(1487,12987052816778589241376),(1492,118761685901471),(1493,87421711761553),(1494,37782916796570231252451357),(1495,15033172015),(1499,8670987640872774353070),(1505,11806479192865622130720),(1506,11806479192865622065184),(1507,1117015867252408409),(1514,129207784546474),(1516,130306826453197),(1517,86871082917935),(1523,129207314809039),(1524,1022573837773095336522956595222),(1525,1008919576832639023),(1528,8265006121920630620221),(1535,16643981359),(1537,12987070831177165439005),(1547,100617260753049),(1556,102266326851750),(1557,1139539913509134509),(1559,1135026963334570077),(1567,15503581354),(1568,11208491167),(1569,129205167054999),(1570,10604134430),(1572,15503589551),(1577,10670530583),(1578,10603585566),(1582,136355079921832),(1584,7896134288640320413774),(1588,1058472916629209118),(1592,1058469622188728465),(1600,8707921672960638042284),(1601,101167352111263),(1602,129207314800841),(1603,1135036313881641130),(1609,124806650757288),(1617,103367622207080622914215958),(1619,1135036313881682090),(1625,11437499272096421175318),(1628,8670987648569691291822),(1630,27808651527870649867649046),(1643,10671571097),(1645,12282224794),(1649,15705161775),(1651,8486213926217247629345),(1654,123708011438234),(1655,1135036313881764015),(1656,309519768837001462063827255318),(1663,106390084321065885076029457),(1665,1053962173465092266),(1667,11437733493362508881970),(1668,108861315620945),(1672,702645114417717281),(1673,129206173704365),(1675,1917158),(1677,9150404801458388541468),(1681,11812519982),(1682,1540347076943732806),(1684,9298086840439994327101),(1686,16912449583),(1687,15436726319),(1690,1117005965338992671),(1691,7895909108658951888924),(1693,123705729695897),(1694,927825089276403736),(1695,9335061411529963667552),(1696,127008761258153),(1698,12885426223),(1700,1687599),(1703,96723363430780763346690080),(1704,981870488190181403),(1705,9298140883638609731611),(1707,37782289463144991374442527),(1712,299616551934913580619228512281),(1715,113643491624268673533354039),(1718,111829881506892948957519927),(1732,98967590600816),(1733,9150512885652569923662),(1734,9150422813660022513722),(1735,1134992875521319005),(1736,8486484144393913065499),(1743,96722736381093845670412320),(1744,1008923974476628057),(1747,126458871267424),(1748,138553901826172),(1752,129205569708205),(1753,15705358542),(1754,15436333086),(1755,1414228700761129019),(1758,12987070831177367224352),(1759,1425515),(1774,11585253399457786454071),(1776,29319845736435871566266394),(1780,15100797081),(1781,123709756268701),(1790,1008911880251736097),(1791,126457663193152),(1793,1917134),(1794,14631419994),(1796,7600923336367873310753),(1797,96718677800160054364004384),(1798,8523382168583667310797),(1801,15034073184),(1804,127008761372847),(1806,13825949754),(1810,96722588789153246367678496),(1814,1008911880251703329),(1818,9298167939323516395550),(1820,67707742032707874103959633),(1822,12618009843414642122777),(1825,126458870366255),(1828,128655745876015),(1832,284753715308100463677694885914),(1835,129205972459695),(1836,12953026672),(1837,13356105903),(1842,702645112874147868),(1843,136904701304985),(1844,16644685944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14436b804103bd 0x4e0098001003e 0x3524052833b00f1 0x40098e13003f) (w 0x4e2dc883a8003 0x103a000c6570001 0x468b40418b42 0x23c4437820a80a3)) (q (w 0x14400080dd01da 0x15651c88f080a7 0x15416780a300b5 0x2004478865512aa) (w 0x23c202ac0490002 0x10c46b405b8576 0x10c47240758b6a 0x23c4328805b00ea))) (q (q (w 0xb3c14f80d280b7 0x154105865500b6 0x14c47889231002 0x14e02880010092) (w 0x23c412c8e5b14a1 0x14c0288001014a 0x4491800111fe 0x2664443840e80a3)) (q (w 0x163c581870506fa 0x194446b405589e6 0x16c2da8e5880b7 0x14038841100aa) (w 0x8d432a89550942 0x23fc105825901da 0x409e80a511e2 0x17c00182cf0146)))) (q (q (q (w 0x248c028804900a6 0x4fc09140518002 0x21bc4a24053990a 0x4028896480ab) (w 0x15542b281788003 0x2028c5b50f0e 0x2c246b640018cae 0xf2c08c892c80b7)) (q (w 0x1d6620867880e3 0x2962088ad515a5 0x1d544208cff1075 0x1f0c09c40ad905e) (w 0x1d46df811e816f 0x16e423a87c4817b 0x432a87c90b6a 0x2de05b80bc818b))) (q (q (w 0x8a43e240c5818a 0x1cc42da84990942 0x1f343e487cf1c6a 0x1f0432a8651188a) (w 0xca067c0c50002 0xfec38582cf178e 0x22bc47284f30fc2 0x39443a740d39142)) (q (w 0xeec50b81e70b26 0xb3c2078b2b046e 0x1c2c51e800b0012 0x4dc08c80dd0272) (w 0x195447f820b12ca 0x2c4c10640d58ca2 0x23c4bb827b16aa 0x1c2c2a2824f1186))))) (q (q (q (q (w 0xa7403c85b901a6 0x1242c480d50aba 0x194432a80cf018a 0x12426f80cf017a) (w 0x33e47880c58002 0x1e2069c00113a1 0x36e6a480238046 0x15cc20c806f1cd1)) (q (w 0x259c0058b2b1126 0x4e403c80db037e 0x34c3288d49068a 0x384c0678655018a) (w 0x314469406f818a 0x4e2067c00100de 0x23c401780db8a52 0x1be03780cf018a))) (q (q (w 0xd7c03c8c490f89 0x1f2403785b90b6a 0x2b8417340c58002 0x20fc2808730819f) (w 0x152206fc83b1082 0x40e328893b0a0e 0x22943be82d10971 0x37e6c680de822f)) (q (w 0x47624c82e71215 0x19bc1058b3b11ad 0x1d0438289990e1e 0xd7406781258e0e) (w 0x4762da8241023a 0x1c1408b89990921 0x224c12b835d0d6a 0x37c617811d059e)))) (q (q (q (w 0x132445041178482 0x37c08b88e311ca 0x264402c40df8482 0x45e4b287550842) (w 0x23f43d281250a59 0x24843be411d985e 0x30bc69b84a3112a 0x1e7c3c88032824b)) (q (w 0x17e40e386928257 0x18f42d18cb3055a 0x2d7404d82fb0062 0x9ac453877d0636) (w 0x26641d8812b0922 0x1ad435f87230e8a 0x4941ae82570e0a 0x9ac08e804b059e))) (q (q (w 0xfec2dc85b5022e 0x12b43184117985e 0x300c5ae83e1006e 0x263c39f810b1516) (w 0x1afc35c86830dfa 0x6c40718703087e 0x1ea447288a10636 0x22fc1b787870ec6)) (q (w 0x30bc06f81171076 0xfec02481030ca2 0x5ac0ba81710b12 0x248a01bc06f018a) (w 0x6c4459844100b2 0x194445a8a130992 0x1e841358103112e 0x3140b580371062)))))) (q (q (q (q (q (w 0x115c320403780de 0xdc08f854b141a 0x243a062c0d3006f 0x1e32069cd8b0b6e) (w 0x39a449c869505a2 0x19541a2824101a6 0x5ac0b886511c3a 0x1bc06281750832)) (q (w 0xde01b8e13006e 0x1e943d68e65126d 0x1c62062c74d0ed6 0x1e0c5d682d10b8e) (w 0x16d406288d71216 0xaac6298038818b 0x15842bd86850d6e 0xc6c60187190e1e))) (q (q (w 0x363c48788d105a2 0x1e1c3b187a911ca 0xe64aa87e1117e 0xe42da88fd0189) (w 0x79201cc95512ca 0x17aa062c5450b72 0x17cc270866f1b6e 0x300c298859d0e1e)) (q (w 0x243c471831b175a 0x20ec3c388e51b1e 0x3161208545018a 0x3142088a190831) (w 0x5c40ba816b0072 0xdc0378001188a 0x1e201cc6550ca2 0x1b4709406f8dae)))) (q (q (q (w 0xdc01c88af1246 0x380a01ccd17006f 0xdc08f803901a2 0x104433640378caa) (w 0x1e3432288a68073 0x3162bc88f480db 0x1e2068c1ef00f1 0x6ec03c40d383e6)) (q (w 0x38e0df807881bf 0x1e2081c21f03e9 0x94c03c410b837a 0x4765318078822f) (w 0x1e2092c21f176d 0x1fc403c412b9852 0x4fe60b80788263 0x1e20a1c93d00f1))) (q (q (w 0x2c1403c414b9906 0x57610f8c8082af 0x32e20b5c21f11b5 0x1fcc03c4171843e) (w 0x5e670c807882eb 0x1e20becc4900f1 0x85403c418789a2 0x63e0e580788313)) (q (w 0x1e20cecc3f00f1 0x24fc03c41ad90ee 0x6ce72b80788363 0x1e20d7c1af00f1) (w 0x1b0c03c41bb9a06 0x6fe6778078837b 0x1e20e0cc4300f1 0x63403c41c58a4a))))) (q (q (q (q (w 0x71e10f8462831b 0x1c420e5c98300f1 0x44403c41d1843e 0x6600c80788223) (w 0x1e20e9cdb100f1 0x87c01a41df8fd2 0x1ee10f807a806b 0x1e201dc21f0075)) (q (w 0x10403c407580ea 0x1e60cc80788083 0x36d20ccc003059d 0x28ec5b941e38002) (w 0x2c52880d483d7 0x78c01b813d0272 0x4f403a40d591e2 0x16fc06a81e3006e))) (q (q (w 0x1d0a03ac0d5023e 0xc08f89630112 0x22632887c90b66 0x38d42d9873112c5) (w 0x1f3c25089d10112 0x43e087c90f9a 0x195403a80370332 0x4f405b40898ca2)) (q (w 0x11205bc089006e 0x7e03a8037003e 0xf8c1274045816e 0x374048808f09e6) (w 0x2c4c4508bc711ca 0xc0b185b9026e 0x194423a80450332 0x19540448037027a)))) (q (q (q (w 0x11d45d7804900ea 0x11603a8655023e 0x22401b813d0179 0x151201bc0450b12) (w 0x7a022c5411ada 0x426f401f806e 0x632b801f0092 0x7e00080151b69)) (q (w 0x348a01bc0ef032d 0x103c0388067001a 0xf2c0b88a030816 0x25aa038c54915b6) (w 0x14416740758002 0x13dc66b86af1376 0xfd41a580dd0d8a 0x243c2974089859a))) (q (q (w 0x340b381691a12 0x8e40ab8d230272 0x2de3628705069e 0x32cc07881a90125) (w 0x2dc35780790d4e 0x16d404481c30626 0x248c13582cd0002 0x70c1fa40898342)) (q (w 0x261c09d816701ba 0x23dc167890b0152 0x82c04488d10ee2 0x7c00089651246) (w 0x259c0c14089859a 0x224049c13d1246 0x255400f807100ea 0x2ea4167407191e2))))))) (q (q (q (q (q (q (w 0xb3447b87710932 0xdf44dd8d248113 0x321452887050a1a 0x2a625083cb0372) (w 0x1adc4dd888900a1 0x2d1439c872f0386 0x2f616680011ace 0x35644480ff19ad)) (q (w 0x157c05f80ef8f0e 0x2f1c05488a1017a 0x22446884c7059e 0xb344b280711246) (w 0x7c049801f00ea 0x1964478895500ea 0x3d443740718002 0x18462983f48113))) (q (q (w 0xb343d789f9017b 0x1040f383c0817f 0xe4078c3cb10de 0x193c038403997ce) (w 0x4a423c85ee81ff 0x164c19f827b1ca2 0xd4c0f383bb080e 0x4ac20789710a2e)) (q (w 0x1ff40ab82cf15ce 0x37405980090016 0x1bb423281190416 0x2594000816d0112) (w 0x260d088f1054a 0x1e946c884fb004d 0xb3a013c8d70ebe 0x5dc0138051098e)))) (q (q (q (w 0x3c4105811502e6 0x1b1c35786b91376 0x2419086770d8a 0x25944b588f107f6) (w 0x3fc2c480010342 0x452013c071003e 0x9c09e80710012 0x3442004c01f01fe)) (q (w 0x259c478808918e2 0x7c013813d00e2 0x264aa800900ea 0x37402a40278c9a) (w 0xf2c38d405195d6 0x29941c2820b01ba 0x130435c84950d56 0xb3c3c186c50122))) (q (q (w 0xc5c4798bc319e2 0x2401288d700a2 0x44b5826b004e 0x2dc2012cdb511e2) (w 0xc5c4be809d03ce 0x162401285b511ca 0x25941358549004e 0x23c4000896b1246)) (q (w 0x174c09640259b6a 0x82c4a284f300a3 0x44b583170b6a 0x9449d8095080a) (w 0x248c4b588f11b6a 0x25942a480270002 0xa42e48992804b 0x235c18b84f30ba6))))) (q (q (q (q (w 0x377409d40298b6a 0x33c436280910d72 0x3ba02ac3171786 0xa447280550596) (w 0x25ac478893b0416 0x44b280251246 0x36d2012c549004e 0x4491896b02a2)) (q (w 0x24c03a4071804a 0x24329802500e2 0x2c5421d8308804b 0x37407d845506fa) (w 0x32145288053059e 0x31144788a3910de 0x24d406b4053804a 0x14b404882cf0822))) (q (q (w 0x1c1c3c38043164a 0x3b420e89510d12 0x14c105802909e6 0x23c46228a45062e) (w 0x9c4b280751246 0x355c4504025804a 0x194c01240438b72 0x140412040258012)) (q (w 0x75201cc0890072 0x14e6d087870596 0x82c01484c701aa 0x23c452283170072) (w 0x4491896512d6 0x194c0d08025004e 0x2b9418140258012 0x36d2013c13d12ce)))) (q (q (q (w 0x248c4b581510126 0x2432980250002 0x9607583d48013 0xa6425825f1091) (w 0xe64ac89a10d55 0xa63db80a30051 0x1bd4165809b024d 0x422036c06d0f1a)) (q (w 0x222436a87af1aa6 0x22d4453844100da 0x1b6135800110b6 0x1dd459c84a30de1) (w 0x2102038c7991112 0x223c099406d80da 0x1af435c866b0d8a 0xb2c04d8cf080eb))) (q (q (w 0xd2c4d5890c8113 0x1f0425082ec8127 0xa6445240958f9a 0x11d400440d5912e) (w 0x3ae00389d081af 0x35c01180010012 0x335c23d40ef8012 0x1dc449c870517d2)) (q (w 0x39a416684a1173e 0x3d45d584191c26 0x35c15289d5012a 0x3c60008009000e) (w 0x1dc44af80bd0f51 0x3c47098e69059a 0x387416789d5012a 0x2400380d7054a)))))) (q (q (q (q (q (w 0x1e405b40bd8002 0xb347098bab01ba 0xdfc0e640799cd2 0xd3c3568d670626) (w 0x1b344dd891d0cee 0x1c3c38287090bee 0x1e420c8b9f1272 0x12843b887e110fa)) (q (w 0x15747098e69059a 0x2f406a809504d6 0x35c70e82cf13aa 0xa940048001000e) (w 0x12843b8862680f3 0x110403c8e131cd2 0xb3c4ea80bd01aa 0x1e6077800101ae))) (q (q (w 0x2404f800101d5 0x25603c80090046 0x1f3c0f58a1f1c15 0xb3c28387bf0c9e) (w 0x1ed43db89d10f9a 0x1e40008009000e 0x11d470e40b7812a 0x11d442240bd8012)) (q (w 0x1de206ac8550b6e 0x24404d813502e6 0x1e6c1fa806101ba 0x25ea06bc2cd062a) (w 0x257c0ce867703ce 0x37ac73480d70b6e 0x35e13582cf08ea 0x3a40c9864f16f1)))) (q (q (q (w 0x26c465140eb9cd2 0x3ac2db878708f6 0x11d47348e0512ce 0x2fa075c2a502da) (w 0x15402e80550c9e 0x204475405581d6 0x1104444864f1a36 0x15452182cd114a)) (q (w 0x2f413580d501ae 0x1e40008009016e 0x1561528095059e 0x2400388b90f99) (w 0x5fc709405d8002 0x17423a800100f3 0x6da04ac00900aa 0x381432783450a6a))) (q (q (w 0x2de73489671bd6 0x9046f48155036d 0x2540b080b708ea 0x24000805d08ea) (w 0x15602a8199027a 0x15202ec47f0325 0x351402a40958026 0x33c6a440b78002)) (q (w 0x1843bb8d48817b 0x315405e81010f52 0xb340008009000e 0x15405b80950b72) (w 0x359c0d2857080c3 0x24743538481008a 0x1b2435789bb143a 0x8942ac40bd8d8a))))) (q (q (q (q (w 0xc441448697032a 0x110405e8677069e 0xb34135855d0b12 0x22840548d48817b) (w 0x2f1c0c988e5017a 0x22fc4578061059e 0x15416685b90fc2 0x2ffc05b80950012)) (q (w 0x27c6a4406180aa 0x239402e848a813f 0x16e404f82cf0c9e 0x2402a82a5059a) (w 0x18404a826b0002 0x17602a8bff016e 0x3154030c17f175d 0x4004800700aa))) (q (q (w 0x8844ba400780ba 0xc5c36686b70cde 0x22842a08170813f 0x27c39285dd0bb6) (w 0x352432788e510d6 0x1c04a826b0b72 0x1740cc8055059a 0x1e02a8bff016e)) (q (w 0x1c9435c803100b5 0x33c404f86c50142 0xc618b826b1786 0x79202ac23b0a59) (w 0x16e00380090a8a 0xdc40cd8587109d 0x93c461844f04f6 0x20f42a28d4902e2)))) (q (q (q (w 0xa94004800700b6 0x16e3f588c4800f 0x1c1439f80550699 0x7a401b40558d8a) (w 0xde35c82fb05fa 0x1760d285771335 0xa6c51281d70345 0x25dc5ad409581b2)) (q (w 0x27e2a28797049e 0x121a050c64d000d 0xc3c1be82fb0d76 0xb54151873b0876) (w 0x18bc091808b0502 0x15ba045c5810c4a 0x18b404540a981c6 0x1c00482a50152))) (q (q (w 0x1152045c26b03ce 0x133c120808b035a 0x38741358b790146 0x22e05080091276) (w 0x14b471c86f90831 0x140435f898f1806 0x436a824105f6 0x6dc04489d48153)) (q (w 0x22c4e880a91112 0x5e416781e70002 0x38741358b791c26 0x22e05080091276) (w 0x384c045802705d5 0x5742ca81750346 0x449d8c870b62 0x22e00480a1000e)))))))) (q (q (q (q (q (q (q (w 0xf24474812502f1 0x6da045c0090116 0x27444ea88f311f6 0x45bc8e1d0046) (w 0x1c21386d10142 0x1c3688d490012 0x40c2cc40b78012 0x141c00440bd8796)) (q (w 0x3940fd803e817f 0x2994164819103ce 0x54403a809305f6 0x67203ac31704d6) (w 0x6dc44480a903ce 0x1d44e880270112 0x2de470e89d504d6 0x157400080bf1c26))) (q (q (w 0x1d616780090142 0x1d4054c0bd1a91 0x2842d880b7017b 0x2dc1e486e2816f) (w 0x130447d40cf8012 0x3564e888f3036e 0x8c5bc8e1d13aa 0x28400480070002)) (q (w 0x286a05ec0cf017a 0x38744ea826b062e 0x10ec27480dd16f2 0x28545ec83f31c1a) (w 0x2400080bd122e 0xf2404585410142 0x2a6054808b816e 0x245c50a8e0d1a91)))) (q (q (q (w 0x284004808b0152 0xa442d408b816e 0x2a60a680088053 0x2de3e78181114d) (w 0x46c22285d3007d 0x1c3c39282870bbe 0x72416282c90dea 0x1efc3ed88850126)) (q (w 0xa9416788a11132 0xcd201fc31704d6 0x13cc02287c90ba6 0x15742c4803f0072) (w 0xc5c2a0826b059e 0x1f0401c8896808b 0x162401480b7008a 0x1162a0826b059e))) (q (q (w 0x2405485930339 0x142054c0090dc6 0xfac1e2809d01da 0x384c5bc89d513a2) (w 0x38742c480011c0a 0x109c35040518142 0x6dc4448240813b 0x1104044c0890102)) (q (w 0x3814135809d059e 0x38740288b7913aa 0x22c00480070002 0x274204ec0a90142) (w 0x384c4ea815102fe 0x27600080a9013a 0x1ed40ff826f0d65 0x1b5418f8889032e))))) (q (q (q (q (w 0xb243668773069a 0x93438782c50596 0x13cc056842102ca 0x20c4420882f0eaa) (w 0x1f5441988271076 0x1f02056c0090002 0x2205ec00102be 0x1172067c0070096)) (q (w 0x225c3ed803f050e 0xfe4508899114e 0x232c47282050ed1 0xa0c01f80390fce) (w 0x11401481750346 0x405e80cf059e 0x185c004855d0b12 0x2b413583fb000e))) (q (q (w 0x284045809d020a 0x284c0fc8140808b 0x31c44480dd0daa 0x184c31a8499099a) (w 0x8e4131835303b6 0x79c2b3856b1a46 0x41400081130b2a 0x1a7c025840b081e)) (q (w 0x12c16783c706ea 0x28400380ad008a 0x2404e81050116 0x8444448158808b) (w 0x408280450dce 0x2245bc4045813a 0xb3c4ea8e050882 0x3874028826b0046)))) (q (q (q (w 0x12e05080090002 0x2742028c00113a9 0x1e40288e1302a2 0x4022804b00f3) (w 0xdc02a40458116 0xc424f82c50592 0xc5c13580330936 0x2394450805909e6)) (q (w 0x16e43f088bf10aa 0x16240008baf0026 0x28400380090aba 0x16e4046403187f6) (w 0xc40308001006f 0x1666a480318002 0x29ba022c08b008a 0x11406883cb1a26))) (q (q (w 0x1c2044c0cf00c3 0xb3c01484410102 0x212413584f30112 0x4413884b10b6) (w 0xa603080a1054a 0x284056811714dd 0x1c6030804501a2 0x1a5c65e849f05a5)) (q (w 0x65407682ef0146 0x229c05b87cf0882 0xfa045c26b1196 0x9ac01c8093058a) (w 0x57a01cc317059e 0x157404580390856 0x162401482cf008a 0x18404483fb00e2)))))) (q (q (q (q (q (w 0xfe00080090142 0xfc45a80390f81 0x284004855d0b12 0x224038802900c2) (w 0x37435782f28073 0x6945e2812d0d8a 0x29bc57383170472 0x224167803900da)) (q (w 0x184014807104d6 0xa602280a101a2 0xc201cc0011a89 0x352014c0290076) (w 0x2de46a489d50046 0x1c05080291c3a 0x352403a80010012 0x16402540238052))) (q (q (w 0x142011c0290046 0x9c4e84029817e 0x40148e1302a2 0x672013c0bf0046) (w 0xc4022800901a2 0x403c4027804e 0x1c32980270046 0x20ec2dc80a88047)) (q (w 0x8c01c806e804f 0x10c69640298012 0x24ec013806f0052 0x258c00385450c9a) (w 0x9e00480230b12 0xf245ea806b0059 0xa40d681228053 0x15140f68b79062e)))) (q (q (q (w 0xcbc0138e1d13aa 0x1c326858912c6 0x415280090046 0x2de418689108053) (w 0x275401480171c0a 0xcbc003864d0002 0x16244b180271c3a 0x9c6a480090046)) (q (w 0x27c0b387a8802f 0x113c18e82650102 0x93c461843b011e 0x16e447288a100a6) (w 0x20f45d780131a8a 0x1934000893b00de 0xa9400480070a8a 0x3874009c0170046))) (q (q (w 0x8e4057813a804f 0x6740be852903ce 0x9c4ea8b79062e 0x1c2a2864d0002) (w 0x4c00b80230012 0x1c32980131a92 0xdd42d8815c8027 0x230c13d844f033e)) (q (w 0x193449d806f049e 0xc4ea80178a8a 0x415280070026 0x384a013c0230012) (w 0x16244b1802702a2 0x1c0118003002e 0x36c00982a50012 0x4f401180090a8a))))) (q (q (q (q (w 0x1e00386530026 0x345a004c6530029 0x40044013800e 0x5e00086588013) (w 0xeca011c4751c05 0x2a14009800701c6 0x2c413e4007800e 0x4e003801f0022)) (q (w 0x311200fc0071001 0x4e0098001002a 0x37c05381bd15cd 0x1c00980110162) (w 0x9e00380108027 0xb0c29c80ab0741 0x1f343db87c106b2 0x5400387b30f92))) (q (q (w 0x6a014c0130002 0xa401380318162 0x7c09080138026 0xe632680128053) (w 0x2f1201dc5070ffd 0xc5c27985d3020e 0xec4098039104a 0x202440f88150f66)) (q (w 0xa400380011016 0x48401380130242 0x1bc3ff40138026 0xe600380290026) (w 0xe4085806f0765 0x17a009c0130052 0x4e0038013039e 0x7e00982a1003d)))) (q (q (q (w 0x1c26f80090025 0x7e00f8d168013 0xecc00482a10025 0x2600f80090216) (w 0x16e400440138342 0x400a87c9003f 0x1c00f881e8053 0xa43e58012803f)) (q (w 0x3f40094029803e 0x22009c01f0052 0x7a004c013150a 0x17a004c0090242) (w 0x2742009c0070a66 0x560048001002a 0x5e00b801f8c9a 0xa600480070db1))) (q (q (w 0x24000807f1bfd 0x11c63040398052 0x24409780dd048a 0x240c0ef82cf0036) (w 0xc5c2db8e250d8a 0x38744e883471c0a 0x21f200dc00911e2 0x262010c0090042)) (q (w 0x23c400d80211cce 0xe45bc89d11c26 0x7c00480170052 0x196401e88f0802f) (w 0x400f80170052 0x380c0048d490012 0x1f2c47840178012 0x6e00b80090052))))))) (q (q (q (q (q (q (w 0x23c200fc027002d 0x9d400c40218012 0x37c058814b0582 0x5e00d801f002e) (w 0x352200cc0310041 0x9a00bc0170012 0x5c32980150032 0x5200bc0091a92)) (q (w 0x1c00b805f0a66 0xb9432988ae800f 0x5c004800700d2 0x4c00386530002) (w 0x3843ba4001802e 0xbe400040079a22 0x34c1e580408013 0x96c00040138002))) (q (q (w 0x4e00988f0802b 0x200bc2770001 0x34c000401983e2 0x7e07b80008037) (w 0x2010c0f90001 0x3cc0004027860a 0xc619380008053 0x201cc3070001)) (q (w 0x24138403b8662 0xfe13c8000807b 0x2021c14f0001 0x2e4400040458e8e) (w 0x12e3038000808f 0x2028c1310001 0x54c000405394e6 0x17e399800080b3)))) (q (q (q (w 0x2030c8910001 0x34fc00040698c16 0x1b632e800080d7 0x2037c0830001) (w 0x61c000407192ba 0x1e6562800080eb 0x203fc1890001 0x1c740004081831e)) (q (w 0x2260a280008107 0x2045cd9f0001 0xcac000405780ae 0x24e6158000811b) (w 0x204cc9a70001 0x6cc000409d8362 0x2860d78000813f 0x2053c7d10001))) (q (q (w 0x86c00040a9837e 0x2b61bb80008157 0x2057c10f0001 0x8f400040b18382) (w 0x2f64ec8000816f 0x205fc0cb0001 0x179400040c7831a 0x32606480008197)) (q (w 0x2067c1cb0001 0xfa400040d1856a 0x356086800081a7 0x2004c00900f9) (w 0x2184000407d83ba 0x136026800081af 0x2015c02b0001 0x87400040d98222))))) (q (q (q (q (w 0x38608e81a28003 0x345a02cc0b700b2 0x18c05740138026 0x2de00a8d1680c7) (w 0x345a072c0a91a2d 0x240c0c540eb8036 0x22c00086c5059e 0x36d4400896b059a)) (q (w 0x71406e80a90ca2 0x2dc0758d170a92 0x29c0e980e08153 0x406b82ce814f) (w 0x36d4400896b059a 0x3ac05480a7038a 0x5c07040019a2e 0x7432880e4814f))) (q (q (w 0x29c01c40a98a92 0x37f4373803b0856 0x2ac00e403b8ca2 0x4c0dd401d8076) (w 0x3ac00080a9003a 0x193400ec92311e2 0x1acc4f280a48077 0xb3c59280a30d12)) (q (w 0x291410584f3091a 0x2c406e8db51002 0xec009801b00b2 0x25aa01dc8f11a2e) (w 0xec04e865502a2 0x14200ec923003a 0x1abc683403b8a92 0xe4362826515ce)))) (q (q (q (w 0x7202cc2cd0182 0x1524028809d80c6 0x23432c40a58026 0x28402f83fb00a2) (w 0x4c00d80a500ae 0x36ca050c01d0092 0x345a04ec0a1013a 0x28604e8549019e)) (q (w 0x2122052c04301a1 0x1c1c36683c3076a 0xc3c50984370e1e 0x354026824101ba) (w 0x6c326807900be 0x20401f80570092 0x284c1df8b28814f 0x17c06a80dd061e))) (q (q (w 0x11421d80a500e2 0x4c05385470c06 0x20402b83fb007e 0x11600e809d0142) (w 0xc3c1e186c70769 0x354026824101ba 0x6c326807900be 0x2b2026c081007e)) (q (w 0x212c02685470286 0x1240098045112e 0x7404e80a1007e 0x4c09f8e2c8027) (w 0x7402480a1007e 0x1d432485b08027 0x6c03f8bd50106 0x4c2a48d170042)))))) (q (q (q (q (q (w 0x98c0338138803b 0x224328840d0162 0x29bc6538217013e 0x152400d80830076) (w 0x76009801d1a2e 0x2da01fc643157d 0x22a022c0130042 0x136c0a0404d859a)) (q (w 0xeec4608a130156 0x1344cc801b0082 0x25b438787050d9a 0x11406382cf0942) (w 0x8e401480dd0022 0x4e40e2801514de 0x1034208801b0162 0xd9a026c013013e))) (q (q (w 0x16631b806b00b2 0xd4436686ff09b5 0x284c0558bf11096 0x225c5278059116a) (w 0xeec0588139009a 0x1140e28041023a 0x8e401480dd0022 0x6c009801514de)) (q (w 0x344c1e6864a809b 0x5c2f18c930b52 0x283a00bc08d0072 0x37fc4ed851f0942) (w 0x5c0558da71b52 0x8e402680510112 0x6c00a802914de 0x7400980c7059e)))) (q (q (q (w 0x9c4614017808a 0x31c005813b0a8e 0x11400b81bb157e 0x5c6d98013003a) (w 0x76058803e802f 0x4e400e80b11b65 0x5c01cc13d008a 0x7409c40178026)) (q (w 0x37c0298db2803b 0x2afa00bc01700c6 0x2e09d80150016 0x2c00ac0151b65) (w 0x82a01fc0450026 0x1934509852d0756 0x10420683bb0822 0x5c68b801b013e))) (q (q (w 0xfc01480dd008a 0xbc02840178026 0x36cc00b80450076 0x4c01c8923002e) (w 0xa2c27281228027 0x141422584e6802f 0xbc39e8016805f 0x4a00ac0150026)) (q (w 0x15245378ca70c9e 0x23c200bc0eb1a2e 0x1402940018002 0x14dc04a8146800b) (w 0x14006840d12e2 0x4c058865715ce 0x23c400d8001027a 0x9c0dd40019a2e))))) (q (q (q (q (w 0x194c00040059186 0x8400a40018026 0x29c2006c0170002 0x151c0024015813e) (w 0x4c00e800b002a 0x3400b8001018e 0xa84009400191e2 0x8a000cd170002)) (q (w 0x2002c0010036 0x2002c005033a 0xe4c06c400b8196 0x1402181a302b6) (w 0x40ce80010016 0x3c0328352801b 0xe4c6918a19011e 0x432a80d901c6))) (q (q (w 0x2c002800d00c2 0x2002c1a10003 0x3524000400b98aa 0x3e2dc87a2801b) (w 0x1944009cd450001 0x3e0078000802b 0x54326800d0016 0x5e2dc8000802b)) (q (w 0x14b200dcd2d0001 0x126c65e84d5004a 0x26ec02a401d89e6 0x19841c1831f090e) (w 0xb24162849f0936 0x1b7c27986390066 0x194c32d865f115e 0x22fc000804f01ce)))) (q (q (q (w 0x228422080a30fc2 0x13cc15c88ae8047 0x11040118cbd09da 0xb3c05185071142) (w 0x4143c3894708d2 0x21544fb89ad0f46 0x16242dc822b044e 0x6c1fd855d0002)) (q (w 0x2a140028015001a 0x35843c340238002 0x9617380b90932 0x941678bc704b9) (w 0x195c43588af09e6 0x1f8447185071142 0x42c486550b72 0x34011801b07f6))) (q (q (w 0x45428005002a 0x201400040158016 0x251c0064015802a 0x544e3800c8037) (w 0x3405780010342 0xdc0004015802a 0x1e72012c0150047 0x24546c48361010e)) (q (w 0x2ec0b1878716a6 0x16e401a88af00fa 0x12432a83370062 0x5409e8001004a) (w 0x21540a48096804b 0x5400680010b72 0x6840128657004a 0x262005c00b0002))))))))) (q (q (q (q (q (q (w 0x103c2ba854b0b26 0x1daa00ac39314ea 0xb2c3c687870186 0x2cc48d40259a9e) (w 0x4f409b800a8063 0xd406681a08067 0x1fd405740378b72 0x5600a800a8073)) (q (w 0x2c00a84c7015d 0x10441dd8de0802b 0x188c1c98a19081e 0x37401080291142) (w 0x35240d088af002a 0x5600580010b72 0x2a01bc001006e 0x16fc08f403b89ee))) (q (q (w 0xce0198014807f 0x225c1f185b91b41 0x4f409c80910b5e 0xa450980dd0332) (w 0xcc00186510042 0x40058037002a 0x54005813d12ce 0x216200ac64f0007)) (q (w 0x216c59c88491006 0xa019c2090eea 0x9403940378ca6 0x191c69489a8804b) (w 0x1714500888101d2 0x409b816d002a 0x82401d82cf0006 0x4da01dc00b006e)))) (q (q (q (w 0x2c01d813b137a 0xee0058cdb0006 0xec0058d3b0005 0xc676800a8077) (w 0x104583803a8083 0x28f44b9403b8016 0x24744704041885a 0xcc01285b90d92)) (q (w 0x841048031059e 0xe40208029000e 0xec01080030002 0xdc00a800d0016) (w 0xc6f480030cae 0x61400040038016 0x782003c00318d2 0x1424064874b0a3a))) (q (q (w 0x4f41078147003e 0x2e00185430a8a 0x15a00ac5c319cd 0xc41e40258b8a) (w 0xaac02e86208053 0x1bd44dd86b70e5e 0x151451a837d1c7a 0x35040d140318946)) (q (w 0x1d2c1e480190246 0x151401680470096 0x160c427402d8006 0x151402580190346) (w 0x16a00cc54500b6 0x2f409d88c3004e 0x9e00185450a52 0x244a015c5b90055))))) (q (q (q (q (w 0x1a404981a30726 0x312019c0030a8a 0x215442888590356 0x1201bc7751016) (w 0xe600680338066 0xe401dca850001 0xe44948a848073 0xe60008003001a)) (q (w 0xb2c05a86cb11cd 0x22fc3f08da11142 0x20142dc807b0f0e 0x463485430026) (w 0xfec02b801b0072 0x45428003001a 0xfec02b800f000a 0x71c0018013001a))) (q (q (w 0x3922007c0030002 0x3c71680010016 0x15c0cc8001006e 0x194c001800d07f6) (w 0x2cda00dc00f1c5a 0x52471680010016 0x400a800f0036 0x40e3801b001e)) (q (w 0x5a421c400b8006 0x36c3d480d307ca 0xe5c16585e91432 0x1e1c6d088af11ca) (w 0x16e4542816b10aa 0x44a3864d0ca6 0xfec02b800b0022 0x3172005c003001a)))) (q (q (q (w 0xe4c3c4828d03b2 0x56001800f9432 0x34000800b150a 0x6e010886e8017) (w 0x2faa005c00b0009 0xc00082d10062 0x1dec69a8d3d010a 0x31a441e8657059e)) (q (w 0x12400180010caa 0x195400540318016 0x40188d2e806f 0x3a018c00119c6) (w 0x2a14007c0030caa 0xc400580398002 0xac0004031800a 0x546a4402b8006))) (q (q (w 0x23c2020c0370002 0x1c5a00dc0310036 0xe742bf803d0d52 0x110c15481a70bf6) (w 0xb442aa86c10e32 0x247404d86a51c7a 0x235c44e86b71376 0x1c243c188d50f4a)) (q (w 0x170c2dc870f0e0a 0x390c00d8a130a56 0x194416788930082 0x1b400080370056) (w 0xfc00580030062 0x2c32b800b0002 0x2c02480310022 0x400781a08023)))))) (q (q (q (q (w 0x401a800d0016 0x2e00586570022 0x12007c5110191 0xcc00680031252) (w 0x17cc1334011801a 0x126c00e83db0876 0x1c146de852d093e 0x1a2448189e50e82)) (q (w 0x17f200dc4f30b12 0x48c03b84c5040e 0x4140bd86f50586 0x27dc6a880090c72) (w 0x6c59282270456 0x16e445088e5117e 0x31a400580010146 0x641cb83fb059e))) (q (q (w 0xc2a2864d0052 0x1ec3268003017e 0x4400180011a8a 0x1a004c0010342) (w 0x400980170f46 0x6840018c690012 0x400180250002 0x3822004c023000f)) (q (w 0xf2c0da868117b6 0x3c037802f079e 0x4f40008509003e 0x1c107800b0012) (w 0x2400081d10006 0xb2003c03b0006 0x36a004c64d0042 0x9a007c0030a8a)))) (q (q (w 0x4600380150052 0xe5c50c8a0901a5 0x24007801902de 0x2c001864d0a8a) (w 0xe0008a85000e 0x400180111509 0x2c0038de9000a 0xc01c800c8007)) (w 0x10342 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h7 h55 h59 h61 h67 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571455 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4030 u120 120),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1082 18),(R u55 (R u7 Z1974 7) 55),Z2991⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R (R Z1287 u73 73) u81 81),(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1473 u31 31) u61 61),Z2345,Z3745⟩,⟨Z818,Z1763,Z2681,Z3933⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z1130,Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z528,(R Z4129 u120 120),Z528,Z528⟩,(R u82 Z1334 82),Z2229,Z3521⟩,⟨Z718,Z1516,Z2380,Z3837⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2767,Z3952⟩⟩,⟨⟨⟨Z293,Z4064,Z293,Z293⟩,Z1191,Z2076,(R u128 Z3214 128)⟩,⟨⟨Z590,(R Z4146 u120 120),Z590,Z590⟩,(R (R Z1393 u95 95) u123 123),Z2259,Z3596⟩,⟨Z779,Z1551,Z2488,Z3874⟩,⟨(R u67 Z963 67),Z1867,(R u63 (R u55 Z2823 55) 63),Z3972⟩⟩,⟨⟨⟨Z396,Z4083,Z396,Z396⟩,(R Z1231 u120 120),(R u34 Z2131 34),Z3321⟩,⟨⟨Z622,(R Z4162 u120 120),Z622,Z622⟩,Z1424,Z2309,Z3649⟩,⟨Z795,(R Z1653 u95 95),(R u55 Z2601 55),Z3913⟩,⟨(R u82 Z1010 82),(R u34 Z1924 34),Z2946,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4034,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1094 18),(R (R Z2006 u71 71) u111 111),Z2997⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,(R u18 Z1303 18),Z2198,Z3462⟩,⟨Z694,(R (R Z1496 u95 95) u125 125),Z2359,Z3760⟩,⟨Z826,(R u67 Z1779 67),Z2700,Z3937⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4051,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u55 (R u7 Z1145 7) 55),Z2042,(R u128 Z3110 128)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R (R Z1364 u31 31) u59 59),Z2235,Z3555⟩,⟨Z723,Z1532,(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨Z926,(R u98 Z1826 98),Z2788,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4069,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1199,Z2093,(R u128 Z3218 128)⟩,⟨⟨Z601,Z4150,Z601,Z601⟩,Z1399,Z2269,Z3616⟩,⟨Z783,(R (R Z1628 u31 31) u64 64),(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨(R u18 Z981 18),Z1886,(R u55 Z2862 55),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4095 u120 120),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1247,(R u98 Z2148 98),Z3328⟩,⟨⟨Z632,Z4166,Z632,Z632⟩,Z1428,(R (R Z2326 u111 111) u125 125),Z3671⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),Z2624,Z3917⟩,⟨Z1025,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨Z159,Z4039,Z159,Z159⟩,(R u82 Z1109 82),Z2011,Z3015⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z702,Z1501,Z2364,Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1790 67),Z2736,Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4056,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R u128 Z3116 128)⟩,⟨⟨(R u67 Z555 67),Z4138,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1370,Z2250,Z3574⟩,⟨Z751,Z1536,(R Z2461 u64 64),Z3859⟩,⟨(R u67 Z949 67),(R u98 Z1837 98),(R Z2805 u120 120),Z3963⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4073,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z612,(R Z4154 u120 120),Z612,Z612⟩,Z1404,Z2276,Z3632⟩,⟨Z787,(R Z1632 u64 64),(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨(R u18 Z986 18),(R (R Z1904 u69 69) u97 97),(R u55 Z2869 55),Z3981⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4104,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1260,(R u98 Z2157 98),Z3341⟩,⟨Z638,Z1437,Z2331,Z3719⟩,⟨Z809,(R u98 Z1736 98),(R Z2643 u119 119),Z3923⟩,⟨Z1058,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4043,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u82 Z1119 82),Z2020,Z3087⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R u82 Z1325 82),Z2223,Z3496⟩,⟨Z711,Z1509,Z2370,Z3816⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3946⟩⟩,⟨⟨⟨Z261,Z4060,Z261,Z261⟩,Z1182,(R Z2063 u120 120),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z561 u73 73),Z4142,(R Z561 u73 73),(R Z561 u73 73)⟩,(R (R Z1389 u95 95) u123 123),Z2255,Z3589⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1542,Z2479,Z3864⟩,⟨(R u67 Z953 67),Z1850,(R u63 (R u55 Z2815 55) 63),Z3967⟩⟩,⟨⟨⟨Z379,Z4077,Z379,Z379⟩,Z1216,(R u34 Z2119 34),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z616,(R Z4158 u120 120),Z616,Z616⟩,Z1412,(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z791,Z1649,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R u98 Z2163 98),Z3412⟩,⟨Z660,Z1447,Z2337,Z3735⟩,⟨Z813,(R u98 Z1742 98),Z2652,Z3928⟩,⟨(R (R Z1074 u69 69) u81 81),Z1955,Z2972,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4031,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1083 18),(R u55 (R u7 Z1977 7) 55),Z2992⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,Z1288,(R (R Z2193 u47 47) u59 59),Z3456⟩,⟨Z671,Z1479,Z2351,Z3756⟩,⟨Z819,(R Z1769 u3 3),Z2682,Z3934⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4048,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u7 Z1135 7),Z2034,(R Z3097 u64 64)⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1337,Z2230,Z3525⟩,⟨Z719,Z1527,Z2435,Z3840⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1811 34),Z2768,Z3954⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4065,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1192,Z2077,(R u128 Z3215 128)⟩,⟨⟨Z593,Z4147,Z593,Z593⟩,Z1394,Z2262,Z3613⟩,⟨Z780,Z1552,Z2511,Z3875⟩,⟨Z970,Z1875,(R u63 (R u55 Z2824 55) 63),Z3974⟩⟩,⟨⟨⟨Z397,Z4085,Z397,Z397⟩,(R Z1234 u120 120),(R u34 Z2135 34),Z3325⟩,⟨⟨Z628,(R Z4163 u120 120),Z628,Z628⟩,Z1425,Z2320,Z3651⟩,⟨Z796,(R u34 (R u1 Z1663 1) 34),(R u55 Z2606 55),(R Z3914 u120 120)⟩,⟨(R u82 Z1011 82),Z1929,Z2947,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4035,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1103 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2998⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,(R u18 Z1305 18),Z2200,Z3463⟩,⟨Z695,(R (R Z1497 u95 95) u125 125),Z2361,Z3762⟩,⟨Z828,Z1780,(R u55 Z2704 55),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4053,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u55 (R u7 Z1148 7) 55),Z2044,Z3113⟩,⟨⟨(R u67 Z546 67),Z4135,(R u67 Z546 67),(R u67 Z546 67)⟩,(R (R Z1366 u31 31) u59 59),Z2240,Z3560⟩,⟨Z724,Z1533,(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z935,(R u98 Z1827 98),Z2789,Z3958⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4070,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1200,Z2096,(R Z3228 u125 125)⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,Z1400,Z2270,Z3618⟩,⟨Z784,(R (R Z1629 u31 31) u64 64),(R (R Z2539 u81 81) u97 97),Z3895⟩,⟨(R u18 Z982 18),Z1892,(R u55 Z2863 55),Z3978⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4097,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1248,(R u98 Z2151 98),Z3333⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨Z806,(R u34 Z1719 34),Z2636,Z3918⟩,⟨Z1046,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4040,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u82 Z1113 82),Z2013,Z3016⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z703,Z1502,Z2365,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1791 67),Z2745,Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4057,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2058 u120 120),Z3117⟩,⟨⟨(R u67 Z556 67),Z4139,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1375,Z2252,Z3575⟩,⟨(R (R Z771 u71 71) u95 95),Z1538,(R u128 Z2475 128),Z3860⟩,⟨Z950,(R u98 Z1839 98),(R u63 (R u55 Z2808 55) 63),Z3964⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4074,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1211,(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z613,Z4155,Z613,Z613⟩,Z1406,Z2283,Z3633⟩,⟨Z788,(R u128 Z1645 128),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z995,Z1905,Z2872,Z3983⟩⟩,⟨⟨⟨Z405,Z4105,Z405,Z405⟩,Z1262,(R u98 Z2158 98),Z3352⟩,⟨Z647,Z1440,Z2332,Z3722⟩,⟨Z810,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨Z1064,(R u98 Z1948 98),Z2965,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4044,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1120 82),Z2021,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,(R u82 Z1328 82),Z2224,Z3498⟩,⟨Z714,Z1510,Z2374,Z3823⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3949⟩⟩,⟨⟨⟨Z262,(R Z4061 u120 120),Z262,Z262⟩,Z1184,Z2064,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,(R (R Z1390 u95 95) u123 123),Z2256,Z3591⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1545,(R u128 Z2480 128),Z3866⟩,⟨(R u67 Z960 67),Z1852,(R u63 (R u55 Z2817 55) 63),Z3969⟩⟩,⟨⟨⟨Z391,Z4078,Z391,Z391⟩,Z1222,(R u34 Z2122 34),Z3317⟩,⟨⟨Z617,Z4159,Z617,Z617⟩,Z1413,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z792,(R u128 Z1650 128),(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1282 u73 73) u81 81),Z2166,Z3434⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1469 u31 31) u61 61),Z2339,Z3737⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3929⟩,⟨Z1076,Z1958,Z2978,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4032,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1087 18),Z1985,Z2994⟩,⟨⟨(R Z484 u2 2),Z4114,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1290 18),(R (R Z2195 u47 47) u59 59),Z3458⟩,⟨Z685,Z1490,Z2356,Z3758⟩,⟨Z820,Z1777,(R Z2696 u120 120),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4049,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u55 Z1136 55),Z2039,(R u128 Z3108 128)⟩,⟨⟨(R u67 Z543 67),Z4131,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1341,Z2231,Z3546⟩,⟨Z720,Z1528,Z2446,Z3841⟩,⟨Z917,(R u34 Z1812 34),Z2776,Z3955⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4067,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1196,Z2080,(R u128 Z3216 128)⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1395,Z2265,Z3614⟩,⟨Z781,Z1606,Z2525,Z3878⟩,⟨(R u18 Z971 18),Z1880,(R u63 (R u55 Z2826 55) 63),Z3975⟩⟩,⟨⟨⟨Z398,Z4091,Z398,Z398⟩,Z1235,(R u34 Z2137 34),Z3326⟩,⟨⟨Z630,(R Z4164 u120 120),Z630,Z630⟩,Z1426,(R (R Z2323 u111 111) u125 125),Z3661⟩,⟨Z797,(R u34 (R u1 Z1666 1) 34),(R u55 Z2613 55),Z3915⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2948,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4036,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1107 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3007⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4119,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1306 18),Z2205,Z3465⟩,⟨Z700,(R (R Z1499 u95 95) u125 125),Z2362,Z3763⟩,⟨Z829,(R u67 Z1781 67),(R u55 Z2712 55),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1156,Z2046,(R u128 Z3114 128)⟩,⟨⟨(R u67 Z547 67),Z4136,(R u67 Z547 67),(R u67 Z547 67)⟩,(R (R Z1367 u31 31) u59 59),Z2241,Z3561⟩,⟨(R u7 Z735 7),Z1534,(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨(R Z940 u3 3),(R u98 Z1828 98),(R Z2800 u120 120),Z3959⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4071,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1202,Z2102,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z607,Z4152,Z607,Z607⟩,Z1401,Z2271,Z3619⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨(R u18 Z983 18),(R (R Z1900 u69 69) u97 97),(R u55 Z2865 55),Z3979⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4099,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1256,(R u98 Z2152 98),Z3337⟩,⟨Z634,Z1430,Z2329,Z3716⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨Z1051,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4041,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1114 82),Z2016,Z3017⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z705,Z1503,Z2367,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1792 67),(R (R Z2747 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4058,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2061 u120 120),(R Z3121 u123 123)⟩,⟨⟨Z557,Z4140,Z557,Z557⟩,Z1381,Z2253,Z3578⟩,⟨(R (R Z773 u95 95) u111 111),Z1540,(R u128 Z2477 128),Z3861⟩,⟨(R u67 Z951 67),(R u98 Z1840 98),(R u63 (R u55 Z2811 55) 63),Z3965⟩⟩,⟨⟨⟨(R u7 (R Z323 u3 3) 7),(R Z4075 u120 120),(R u7 (R Z323 u3 3) 7),(R u7 (R Z323 u3 3) 7)⟩,Z1213,(R (R Z2116 u73 73) u97 97),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z614,Z4156,Z614,Z614⟩,Z1407,(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨Z789,Z1646,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),Z2912,Z3985⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4106,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R u98 Z2160 98),Z3385⟩,⟨Z648,Z1442,Z2333,Z3724⟩,⟨Z811,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3925⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1949 98),Z2966,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4045,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1121 82),Z2025,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z524,Z4127,Z524,Z524⟩,(R u82 Z1329 82),Z2226,Z3505⟩,⟨Z715,Z1513,Z2375,Z3833⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2753,Z3950⟩⟩,⟨⟨⟨Z287,Z4062,Z287,Z287⟩,Z1187,Z2065,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,(R Z1391 u123 123),Z2257,Z3593⟩,⟨Z777,Z1546,(R u128 Z2481 128),Z3868⟩,⟨Z961,Z1854,(R u63 (R u55 Z2820 55) 63),Z3970⟩⟩,⟨⟨⟨Z392,Z4079,Z392,Z392⟩,Z1225,(R u34 Z2125 34),Z3318⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1421,(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨Z793,(R u128 Z1651 128),Z2594,Z3909⟩,⟨(R u82 Z1008 82),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z4110 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1285 u73 73) u81 81),Z2170,Z3437⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1470 u31 31) u61 61),Z2341,Z3739⟩,⟨Z816,Z1746,Z2664,Z3930⟩,⟨(R u18 Z1077 18),(R u55 (R u7 Z1968 7) 55),Z2989,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4033,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3460⟩,⟨Z690,(R (R Z1495 u95 95) u125 125),Z2357,Z3759⟩,⟨Z821,Z1778,(R Z2699 u120 120),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4050,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 (R u7 Z1139 7) 55),Z2041,(R u128 Z3109 128)⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3553⟩,⟨Z721,Z1529,Z2448,Z3847⟩,⟨Z922,(R u34 Z1813 34),Z2787,Z3956⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4068,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1197,Z2091,(R u128 Z3217 128)⟩,⟨⟨Z598,Z4149,Z598,Z598⟩,Z1398,Z2267,Z3615⟩,⟨Z782,Z1617,(R (R Z2537 u81 81) u97 97),Z3879⟩,⟨(R u18 Z972 18),Z1881,(R u55 Z2860 55),Z3976⟩⟩,⟨⟨⟨Z399,Z4093,Z399,Z399⟩,Z1236,(R u98 Z2145 98),Z3327⟩,⟨⟨Z631,Z4165,Z631,Z631⟩,Z1427,(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z804,(R u34 (R u1 Z1668 1) 34),Z2623,Z3916⟩,⟨Z1023,(R u98 Z1936 98),Z2958,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z4038,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u82 Z1108 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3010⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4120 u120 120),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u18 Z1308 18),Z2211,Z3467⟩,⟨Z701,Z1500,Z2363,Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2732,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4055,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2052,(R u128 Z3115 128)⟩,⟨⟨Z548,(R Z4137 u120 120),Z548,Z548⟩,Z1369,Z2242,Z3572⟩,⟨(R (R Z747 u31 31) u47 47),Z1535,(R (R Z2460 u47 47) u64 64),Z3858⟩,⟨Z948,(R u98 Z1836 98),(R Z2801 u120 120),Z3960⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1205,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1403,Z2275,Z3620⟩,⟨Z786,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨(R u18 Z985 18),(R (R Z1903 u69 69) u97 97),(R u55 Z2866 55),Z3980⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4103,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1259,(R u98 Z2154 98),Z3339⟩,⟨Z637,Z1432,Z2330,Z3718⟩,⟨Z808,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨Z1053,(R u98 Z1943 98),(R Z2963 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4042,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1115 82),Z2019,Z3071⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z707,Z1504,Z2368,Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2748 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨Z249,Z4059,Z249,Z249⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2062 u120 120),Z3177⟩,⟨⟨(R u67 Z558 67),Z4141,(R u67 Z558 67),(R u67 Z558 67)⟩,(R Z1388 u95 95),Z2254,Z3579⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1541,(R u128 Z2478 128),Z3863⟩,⟨Z952,(R u98 Z1841 98),(R u63 (R u55 Z2814 55) 63),Z3966⟩⟩,⟨⟨⟨Z353,Z4076,Z353,Z353⟩,Z1214,Z2117,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z615,Z4157,Z615,Z615⟩,Z1411,(R Z2298 u47 47),Z3637⟩,⟨Z790,(R u128 Z1647 128),(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2922,Z3987⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4107,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,(R u98 Z2161 98),Z3399⟩,⟨Z654,Z1446,Z2335,Z3733⟩,⟨Z812,(R u98 Z1740 98),Z2647,Z3926⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1950 98),Z2969,Z4025⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4046 u120 120),Z184,Z184⟩,Z1129,Z2028,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u82 Z1331 82),Z2228,Z3509⟩,⟨Z717,Z1515,Z2376,Z3835⟩,⟨(R u82 Z910 82),(R u34 Z1803 34),Z2755,Z3951⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,Z1190,Z2070,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z588,(R Z4145 u120 120),Z588,Z588⟩,(R (R Z1392 u95 95) u123 123),Z2258,Z3595⟩,⟨Z778,Z1548,(R Z2483 u111 111),Z3873⟩,⟨(R u67 Z962 67),Z1866,(R u63 (R u55 Z2821 55) 63),Z3971⟩⟩,⟨⟨⟨Z395,Z4081,Z395,Z395⟩,(R Z1230 u120 120),(R u34 Z2128 34),Z3319⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,Z1423,Z2307,Z3644⟩,⟨Z794,(R u128 Z1652 128),(R u55 Z2600 55),Z3912⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨Z459,Z4111,Z459,Z459⟩,(R (R Z1286 u73 73) u81 81),Z2174,Z3439⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1471 u31 31) u61 61),Z2343,Z3741⟩,⟨Z817,Z1751,Z2670,Z3931⟩,⟨(R u18 Z1081 18),(R u55 Z1970 55),Z2990,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
