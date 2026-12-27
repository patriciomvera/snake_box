import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2539022 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 133055537627226) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 96218677297294) (lf 47834326425623) (lf 3408193)) (node (lf 1466519) (lf 66524279136309) (lf 1585320401054597152) (lf 3506547)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 68726792233005) (lf 113260167282716)) (node (lf 7046832169) (lf 5436465167) (lf 3293443) (lf 15369420854))) (node (node (node (lf 1812045835) (lf 983141) (lf 1812045835) (lf 1812045835)) (lf 63225878454323) (lf 53332287348809) (lf 3359055)) (node (lf 47830836371463) (lf 1531963) (lf 1941733) (lf 3473789)) (node (lf 53328528793617) (lf 126457663258823) (lf 15906513073) (lf 113260301500446)) (node (lf 90068884478223274941366282) (lf 53331750412305) (lf 3424537) (lf 133053390143546))) (node (node (lf 17043571204103) (lf 3825639475) (lf 1558295504352788506) (lf 3490139)) (node (lf 50031738724379) (lf 35738222026805) (lf 127558852821190) (lf 9664462864)) (node (lf 417827) (lf 15638143177) (lf 134156727894194) (lf 13825064995)) (node (lf 7315267629) (lf 12470512451469814947906) (lf 3227941) (lf 14362001475))) (node (node (lf 113260302041231) (lf 16443220149) (lf 53332555767837) (lf 3211625)) (node (lf 14698373275) (lf 103916332482716) (lf 59930565173323) (lf 14362001432)) (node (lf 30239724199943) (lf 6241787981) (lf 1693419988130267192) (lf 11677728814)) (node (lf 3288719403) (lf 6241853525) (lf 3326259) (lf 13825409102)))) (node (node (node (node (lf 1543626759) (lf 1876064) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 1540279456911376406) (lf 3522881)) (node (lf 1728691) (lf 66524279136297) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 87971601793174) (lf 1745101) (lf 15906480301) (lf 15369207836)) (node (lf 12416524455) (lf 12322785372643846045710) (lf 3514795) (lf 12214796342))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 11289920815357093109794) (lf 66526426882073) (lf 3162451)) (node (lf 12282224791) (lf 1414163272303001642) (lf 57731273482279) (lf 9663873040)) (node (lf 35736342732817) (lf 7047028807) (lf 1712305) (lf 10604027934)) (node (lf 129205167055019) (lf 14027448525) (lf 3375389) (lf 13825065024))) (node (node (lf 43433863553039) (lf 3825639445) (lf 120960977617050) (lf 3375457)) (node (lf 50031738707979) (lf 68723570860085) (lf 127008761233574) (lf 128652524994576)) (node (lf 434217) (lf 120410416455883) (lf 68727597867123) (lf 15435874339)) (node (lf 90673421238059478307651596) (lf 14430150867) (lf 3162407) (lf 15704342595))) (node (node (lf 44533509398543) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3359083)) (node (lf 51131384569877) (lf 1441187618913452080) (lf 13355929156955920744490) (lf 15435874328)) (node (lf 127005338443943) (lf 6241755149) (lf 68727329235005) (lf 128654538260526)) (node (lf 3154468903) (lf 6241820693) (lf 3506487) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 983136) (lf 4764917767) (lf 4764917767)) (lf 97318524526737) (lf 118761685926086) (lf 3227973)) (node (lf 116560313417877) (lf 35737953443865) (lf 133056343867619) (lf 3506553)) (node (lf 1318945) (lf 47834058006599) (lf 876591) (lf 10469965852)) (node (lf 15637815465) (lf 113813078204559) (lf 3178765) (lf 113262180548666))) (node (node (node (lf 24740957921293) (lf 133056611369066) (lf 24740957921293) (lf 24740957921293)) (lf 12550840499) (lf 66526963769369) (lf 3359063)) (node (lf 31338296188951) (lf 103916399648939) (lf 6913024071) (lf 95667175669776)) (node (lf 53328528744465) (lf 7047159881) (lf 63228563054643) (lf 133051511095326)) (node (lf 128655344107691) (lf 14027432081) (lf 3359007) (lf 827456))) (node (node (lf 43432789794823) (lf 7852171285) (lf 53332555817045) (lf 3514795)) (node (lf 102815008792731) (lf 35738221912093) (lf 13282128667113555558440) (lf 10469212184)) (node (lf 1482921) (lf 119860593524939) (lf 68727597867093) (lf 1015843)) (node (lf 15906218155) (lf 133605361377491) (lf 3326251) (lf 117661569302606))) (node (node (lf 114908697059465) (lf 828762948696850582) (lf 121510666338460) (lf 3211631)) (node (lf 121508719763613) (lf 581699) (lf 129207851638955) (lf 1015832)) (node (lf 126455515512999) (lf 15906480331) (lf 1711436585662906428) (lf 102266795671606)) (node (lf 97318524510375) (lf 16443416787) (lf 3391803) (lf 133055269191766)))) (node (node (node (node (lf 40133852274697) (lf 15704342629) (lf 40133852274697) (lf 40133852274697)) (lf 11879686289) (lf 118211594469526) (lf 3162439)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 893029) (lf 3375485)) (node (lf 18144022437905) (lf 127007486189767) (lf 1648375744579616814) (lf 100066161770526)) (node (lf 32438747504683) (lf 113813011087502) (lf 3277077) (lf 12483076154))) (node (node (node (lf 112161729937549) (lf 16241361010) (lf 112161729937549) (lf 112161729937549)) (lf 133603213631667) (lf 1794139) (lf 3539287)) (node (lf 84628054252200188107194376) (lf 103366643826842) (lf 128108608643271) (lf 9664225296)) (node (lf 10805821584) (lf 14564270279) (lf 1666395090623021106) (lf 12214255651)) (node (lf 3020251149) (lf 63227757764691) (lf 3490079) (lf 16241279040))) (node (node (lf 113810124972175) (lf 12685090997) (lf 68725718605909) (lf 3309923)) (node (lf 120409073885339) (lf 68723570745373) (lf 1925227) (lf 12482723864)) (node (lf 1876149) (lf 1679437) (lf 134706483601589) (lf 11677491246)) (node (lf 15906349229) (lf 1744981) (lf 3211569) (lf 15369617486))) (node (node (lf 7674638256168252833928) (lf 101167352037526) (lf 53332555735073) (lf 3482023)) (node (lf 8117414155484147122316) (lf 598083) (lf 129207784521898) (lf 100066027552796)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 3195139) (lf 117659958689846)) (node (lf 792729753094504590) (lf 16443482325) (lf 3522875) (lf 14630559834))))) (node (node (node (node (node (lf 1006706695) (lf 14630715482) (lf 1006706695) (lf 1006706695)) (lf 1450033) (lf 1540279456911474758) (lf 3440961)) (node (lf 1728663) (lf 35737953558569) (lf 12986944727638820388896) (lf 3539315)) (node (lf 1288047087694561294) (lf 1679561) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 3825541129) (lf 5302214727) (lf 3326211) (lf 126456051843126))) (node (node (node (lf 1812062219) (lf 1876088) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 66526963769431) (lf 3457359)) (node (lf 47832447049751) (lf 33539064487963) (lf 2007269) (lf 3506557)) (node (lf 53330676293663) (lf 126458200129735) (lf 1908945) (lf 117658348077086)) (node (lf 102816082665643) (lf 53331750395921) (lf 3490073) (lf 12483231802))) (node (node (lf 43431850270727) (lf 4094074931) (lf 121510733439179) (lf 3539291)) (node (lf 32437673615371) (lf 35738222026797) (lf 127558852821158) (lf 9664503824)) (node (lf 811043) (lf 1663051) (lf 134156727763122) (lf 14362001443)) (node (lf 4094009357) (lf 12470512453668838203458) (lf 3260709) (lf 14630469699))) (node (node (lf 113261375783055) (lf 9002857885867424759956) (lf 68725987057741) (lf 3228009)) (node (lf 981886983952629915) (lf 103915929829532) (lf 7181459531) (lf 14630469656)) (node (lf 56628540137479) (lf 7315529805) (lf 1693419988130136120) (lf 11677769774)) (node (lf 26941189316623) (lf 7852466261) (lf 3359031) (lf 13825441870)))) (node (node (node (node (lf 2617368583) (lf 15435874400) (lf 2617368583) (lf 2617368583)) (lf 35737416605713) (lf 1540278906820018198) (lf 3547567)) (node (lf 945853788618670228) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3408249)) (node (lf 87971601793166) (lf 1876173) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 11342766217) (lf 114912858300615) (lf 3547567) (lf 12214829110))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 66526963769429) (lf 3277139)) (node (lf 14429708439) (lf 1414163272303001626) (lf 7047274567) (lf 85771570872336)) (node (lf 53328528777233) (lf 5973352521) (lf 129757943038128) (lf 15369224222)) (node (lf 102266259734699) (lf 114912858316945) (lf 3391773) (lf 14362001472))) (node (node (lf 25840603750411) (lf 7852204085) (lf 120960977551514) (lf 3408225)) (node (lf 10404224882845128286218) (lf 68723570860077) (lf 1908841) (lf 133050571571216)) (node (lf 434221) (lf 129206509478091) (lf 66528306159701) (lf 15704342563)) (node (lf 11879686315) (lf 133605361361107) (lf 3309863) (lf 16241279043))) (node (node (lf 44533509398537) (lf 1396146674501828630) (lf 121510733455517) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 130307900334283) (lf 15704342552)) (node (lf 127005875314855) (lf 7315496973) (lf 68726792364093) (lf 133052584837166)) (node (lf 3154468879) (lf 7852433429) (lf 3522871) (lf 15369683030)))) (node (node (node (node (lf 4765048839) (lf 1015904) (lf 4765048839) (lf 4765048839)) (lf 11879702701) (lf 118761685926038) (lf 3260741)) (node (lf 1237015) (lf 66524816023593) (lf 133056612303075) (lf 3539321)) (node (lf 18144022470681) (lf 43435608825863) (lf 843855) (lf 10469998620)) (node (lf 15637881001) (lf 114363102478534) (lf 3244303) (lf 117660227125306))) (node (node (node (lf 9887797121271134789642) (lf 15704457322) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 133603213615283) (lf 66526426767385) (lf 3408215)) (node (lf 48929945346057) (lf 103916399583387) (lf 6913024039) (lf 100065222246416)) (node (lf 53330676293657) (lf 5973286921) (lf 1666395641519816786) (lf 10604183582)) (node (lf 1417261) (lf 14027399313) (lf 3408159) (lf 1876032))) (node (node (lf 43433863667727) (lf 12416622771) (lf 53332555817037) (lf 3539297)) (node (lf 120407194837147) (lf 68723839311917) (lf 15638257865) (lf 10603446296)) (node (lf 1876137) (lf 128656686547147) (lf 68727597867061) (lf 100067235512366)) (node (lf 12685025453) (lf 14698602707) (lf 3457325) (lf 119860592590926))) (node (node (lf 97317584773263) (lf 101167352135846) (lf 121510666272924) (lf 3244399)) (node (lf 121508719730829) (lf 614467) (lf 129758144512202) (lf 86871887822876)) (node (lf 126456052383911) (lf 14832771277) (lf 1711436585126035516) (lf 12214337590)) (node (lf 97318524510351) (lf 14832836821) (lf 3440955) (lf 14362280022)))) (node (node (node (node (lf 9740205152083120300038) (lf 15705350250) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653521) (lf 1777753) (lf 3342663)) (node (lf 30238247673863) (lf 12416630964) (lf 958565) (lf 3391869)) (node (lf 35736342749209) (lf 127008023060679) (lf 1941737) (lf 102265185058846)) (node (lf 58827831877675) (lf 1712209) (lf 3326229) (lf 15369453626))) (node (node (node (lf 112161730035853) (lf 1015928) (lf 112161730035853) (lf 112161730035853)) (lf 16308953267) (lf 1558296054712647754) (lf 3359067)) (node (lf 1269787) (lf 103366643761306) (lf 128108608643239) (lf 113259361976336)) (node (lf 10805805200) (lf 15638012103) (lf 134706483716307) (lf 12482723875)) (node (lf 7315234859) (lf 63228026200147) (lf 3522847) (lf 983104))) (node (node (lf 113811198713999) (lf 12416622741) (lf 68725718605901) (lf 3342691)) (node (lf 12550660251) (lf 95509714830349899516968988) (lf 7315742819) (lf 524312)) (node (lf 125356406571176) (lf 5436448843) (lf 134705476960436) (lf 113261375242286)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 3162419) (lf 126457662455886))) (node (node (lf 1237141) (lf 100617260679318) (lf 1585320401323098192) (lf 3359091)) (node (lf 1302559) (lf 630857) (lf 1941613) (lf 102265050841116)) (node (lf 7046766631) (lf 1695823) (lf 3227907) (lf 119858981978166)) (node (lf 96768768688294) (lf 16443416725) (lf 3309885) (lf 15369715802))))) (node (node (node (node (node (lf 1543577607) (lf 14630748250) (lf 1543577607) (lf 1543577607)) (lf 35737416622125) (lf 12617969311018801217558) (lf 3473729)) (node (lf 1466523) (lf 35737953558553) (lf 1859683) (lf 3309941)) (node (lf 1288046537603203086) (lf 1745097) (lf 15906726093) (lf 119857237147676)) (node (lf 7046897705) (lf 5302214671) (lf 3350935) (lf 128655075131446))) (node (node (node (lf 2885804043) (lf 1015909) (lf 2885804043) (lf 2885804043)) (lf 11289668611578937106466) (lf 53332287348761) (lf 3539279)) (node (lf 47832446984199) (lf 33539064422427) (lf 1892455) (lf 3539325)) (node (lf 35736342732825) (lf 1646665) (lf 1908913) (lf 119857371365406)) (node (lf 129204361732267) (lf 53331750363153) (lf 3522841) (lf 12483264570))) (node (node (lf 25840603766799) (lf 7852171315) (lf 121510733373595) (lf 3244381)) (node (lf 50029859659787) (lf 35738222026781) (lf 1044962122311188646) (lf 15369109520)) (node (lf 368675) (lf 58829979607051) (lf 133605831098546) (lf 14630469667)) (node (lf 7315365933) (lf 120410953392339) (lf 3309861) (lf 786499))) (node (node (lf 113261375897743) (lf 1499191) (lf 53332555702301) (lf 3309929)) (node (lf 1286173) (lf 35738222010417) (lf 7181459499) (lf 786456)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 1693419987324829752) (lf 15369355310)) (node (lf 3288719399) (lf 5973385237) (lf 3408183) (lf 119861129461846)))) (node (node (node (node (lf 4764852231) (lf 15704342624) (lf 4764852231) (lf 4764852231)) (lf 35737416572945) (lf 119311441748167) (lf 3178821)) (node (lf 1243039680132513813) (lf 35737953542169) (lf 133606435250403) (lf 3424633)) (node (lf 87971601760398) (lf 125358554317000) (lf 876647) (lf 128653330300956)) (node (lf 15637749927) (lf 114912858300559) (lf 3383707) (lf 12482773050))) (node (node (node (lf 5033517067) (lf 15436021862) (lf 5033517067) (lf 5033517067)) (lf 12282405043) (lf 66526426865689) (lf 3293523)) (node (lf 14429905047) (lf 1414163272302936090) (lf 7047274535) (lf 86871082516496)) (node (lf 53330676293661) (lf 7047094345) (lf 1990771) (lf 126454441230366)) (node (lf 1053944579064430763) (lf 14027448521) (lf 3490077) (lf 14630469696))) (node (node (lf 43432789794827) (lf 4094074901) (lf 120410617757850) (lf 3440993)) (node (lf 10404369013426366930954) (lf 68723570860061) (lf 66527500755017) (lf 9664659472)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 66528306159669) (lf 16241279011)) (node (lf 12684992683) (lf 14698586323) (lf 3244331) (lf 983107))) (node (node (lf 82209907429036952849072140) (lf 1396146674501730326) (lf 121510733389981) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 130307900334251) (lf 16241279000)) (node (lf 127005875364007) (lf 14027432139) (lf 1711436585663037532) (lf 11677925422)) (node (lf 3154436111) (lf 14564368595) (lf 3211577) (lf 126458199326806)))) (node (node (node (node (lf 13745036271623) (lf 15435874405) (lf 13745036271623) (lf 13745036271623)) (lf 11879702697) (lf 972895731106496662) (lf 3293509)) (node (lf 17044108140551) (lf 66524816023577) (lf 827491) (lf 3187075)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 843823) (lf 10603487262)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 3457297) (lf 119859250413626))) (node (node (node (lf 95118293082253) (lf 15704490090) (lf 95118293082253) (lf 95118293082253)) (lf 16308936883) (lf 119311374647496) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 6912794663) (lf 102264245534736)) (node (lf 53330676293649) (lf 7047028745) (lf 1666395641519816754) (lf 10604216350)) (node (lf 3288703019) (lf 941365585509941392) (lf 3440927) (lf 15435874368))) (node (node (lf 81605370723237347941498886) (lf 12685058227) (lf 68725987057755) (lf 3162467)) (node (lf 12550643867) (lf 68723839311901) (lf 15638257833) (lf 11677319192)) (node (lf 1482925) (lf 128657491853515) (lf 112434528969722038816768052) (lf 102266258800686)) (node (lf 15906250925) (lf 16309215443) (lf 3359023) (lf 13825212494))) (node (node (lf 7674638247921714299016) (lf 101167352135830) (lf 121510263619740) (lf 3285391)) (node (lf 8117288054694580748428) (lf 680003) (lf 129758144512170) (lf 10469269532)) (node (lf 126456052433063) (lf 15906611405) (lf 3162371) (lf 12214362166)) (node (lf 97318524477583) (lf 16443449557) (lf 3473723) (lf 14362312790)))) (node (node (node (node (lf 13423149193) (lf 16241279077) (lf 13423149193) (lf 13423149193)) (lf 1466419) (lf 53332287348821) (lf 3162443)) (node (lf 47832447000599) (lf 12416630952) (lf 1876195) (lf 3416479)) (node (lf 53328528793625) (lf 127008023109831) (lf 1941713) (lf 10603724830)) (node (lf 58827831894059) (lf 53331750412365) (lf 3211543) (lf 126456320278586))) (node (node (lf 1171471) (lf 16308986035) (lf 1558296054712647706) (lf 3391835)) (node (lf 32437673631771) (lf 102816283967642) (lf 128108608413863) (lf 117657408552976)) (node (lf 319523) (lf 14564335817) (lf 133605898215603) (lf 524323)) (node (lf 4094042157) (lf 63228026216531) (lf 3178789) (lf 1015872))) (node (node (lf 113811198828687) (lf 16443187381) (lf 68725718605853) (lf 3359079)) (node (lf 14698143899) (lf 103916399665309) (lf 7315742795) (lf 548888)) (node (lf 1368103) (lf 6241755211) (lf 66528305946681) (lf 117659421818926)) (node (lf 1433647) (lf 6241820755) (lf 3277107) (lf 128656685744206))) (node (node (lf 1728661) (lf 1515577) (lf 1585320401323098144) (lf 3391859)) (node (lf 17044242358287) (lf 696393) (lf 68726792478797) (lf 10469507100)) (node (lf 3825606697) (lf 5436465227) (lf 3260675) (lf 12214599734)) (node (lf 96768768688270) (lf 1761367) (lf 3350935) (lf 126458467762266))))) (node (node (node (node (node (lf 2617319431) (lf 827488) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 1540279456911474710) (lf 3506497)) (node (lf 1728667) (lf 66524816023607) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 88521357615255) (lf 1876169) (lf 15906726061) (lf 10469769244)) (node (lf 11879653543) (lf 5302181903) (lf 3449251) (lf 133053121708086))) (node (node (node (lf 5033287691) (lf 1876092) (lf 5033287691) (lf 5033287691)) (lf 11289920813158069854242) (lf 66526426882121) (lf 3244369)) (node (lf 10256777044238889312262) (lf 32439015923739) (lf 7047274595) (lf 3383707)) (node (lf 53328528777241) (lf 5436416071) (lf 15638077617) (lf 10603986974)) (node (lf 129205167038635) (lf 12396576851988690042896) (lf 3244315) (lf 548928))) (node (node (lf 43432789811215) (lf 4094107701) (lf 120960977617098) (lf 3318163)) (node (lf 50031738740763) (lf 68723839311931) (lf 127558852591782) (lf 126453501706256)) (node (lf 368681) (lf 99740291179273090748661770) (lf 2007157) (lf 786467)) (node (lf 7315234829) (lf 133605092925651) (lf 3326245) (lf 15435874371))) (node (node (lf 1187857) (lf 31339772796951) (lf 68725987057693) (lf 3342697)) (node (lf 33537319477275) (lf 11806208974138999439392) (lf 7181262891) (lf 1875992)) (node (lf 100617059377319) (lf 7315628109) (lf 68727329366109) (lf 126455514972206)) (node (lf 3288719375) (lf 7852499029) (lf 3424567) (lf 14362083414)))) (node (node (node (node (lf 2617434119) (lf 16241279072) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 119311441649815) (lf 3195205)) (node (lf 12147990677) (lf 66524816023605) (lf 128658297356515) (lf 3449251)) (node (lf 87421510402190) (lf 1630279) (lf 876623) (lf 133051376877596)) (node (lf 12416589993) (lf 114912858267791) (lf 3211529) (lf 12482797626))) (node (node (node (lf 15944059559947) (lf 15436054630) (lf 15944059559947) (lf 15944059559947)) (lf 133602945179827) (lf 66526963769417) (lf 3342675)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 57731273252903) (lf 9663963152)) (node (lf 35736342700049) (lf 5436416009) (lf 64329148424243) (lf 128653464518686)) (node (lf 128654538801323) (lf 14027448465) (lf 3522845) (lf 786496))) (node (node (lf 25840603750407) (lf 7852236853) (lf 1810525) (lf 3490145)) (node (lf 10671595675) (lf 68723839311925) (lf 66527500754985) (lf 9664692240)) (node (lf 1417385) (lf 129207314800843) (lf 68727329415221) (lf 983075)) (node (lf 11611234445) (lf 16309199059) (lf 3309867) (lf 1015875))) (node (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 121510666338508) (lf 3342701)) (node (lf 103914654638229) (lf 1441187618644951072) (lf 130307900137643) (lf 983064)) (node (lf 100067236446375) (lf 14832738507) (lf 1711436585663037500) (lf 11677958190)) (node (lf 11142049619144025096206) (lf 14832804051) (lf 3359035) (lf 128657222615126)))) (node (node (node (node (lf 22541666230281) (lf 15436914790) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 118761685827734) (lf 3342661)) (node (lf 30238650343447) (lf 94298575369917379513745432) (lf 860261) (lf 3219847)) (node (lf 53328528793629) (lf 118211393167559) (lf 647215) (lf 95668115193886)) (node (lf 1400875) (lf 114363102445710) (lf 3178773) (lf 12483035194))) (node (node (node (lf 94568470151309) (lf 16241328242) (lf 94568470151309) (lf 94568470151309)) (lf 12550856883) (lf 14564360392) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 13208337187768711561254) (lf 9664200720)) (node (lf 88521357631633) (lf 14027399367) (lf 1666395641519685682) (lf 11677319203)) (node (lf 4094009387) (lf 1728595) (lf 3473695) (lf 15704342592))) (node (node (lf 96217938927759) (lf 16443154611) (lf 53332555816989) (lf 3228003)) (node (lf 14698127515) (lf 68723570810909) (lf 1049465172316979368) (lf 12214255640)) (node (lf 1876141) (lf 128657491869899) (lf 112434676543674628493180980) (lf 11677466670)) (node (lf 12684992653) (lf 16309248211) (lf 3522863) (lf 13825253454))) (node (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 53332555800657) (lf 3309935)) (node (lf 8117414157133615939732) (lf 811075) (lf 129758144315562) (lf 95667980976156)) (node (lf 1384489) (lf 15906480269) (lf 3187075) (lf 113261912113206)) (node (lf 96218744414351) (lf 14564368533) (lf 3506491) (lf 14630518874)))) (node (node (node (node (lf 1006739467) (lf 16242221170) (lf 1006739467) (lf 1006739467)) (lf 32439284441139) (lf 66526426882133) (lf 3342667)) (node (lf 30238650327047) (lf 12416614568) (lf 1908965) (lf 3441021)) (node (lf 35736342749201) (lf 117661570236615) (lf 1941681) (lf 10603749406)) (node (lf 58827831861259) (lf 53331750412361) (lf 3375385) (lf 128655343566906))) (node (node (lf 17043571204107) (lf 1482805) (lf 1558296054712582170) (lf 3440987)) (node (lf 50029859676187) (lf 1548349) (lf 127008828350631) (lf 119856431841296)) (node (lf 352291) (lf 15638077641) (lf 134156727894226) (lf 548899)) (node (lf 3288702989) (lf 12470404365078758056002) (lf 3195173) (lf 13825065027))) (node (node (lf 95668115996815) (lf 12685058197) (lf 68725987057749) (lf 3178857)) (node (lf 120409073901723) (lf 103916399599773) (lf 7315742763) (lf 13825064984)) (node (lf 30239724216359) (lf 7315497035) (lf 1693419988130267224) (lf 119858445107246)) (node (lf 26941189349415) (lf 7852433491) (lf 3309875) (lf 133054732320846))) (node (node (lf 1269911) (lf 35737953558581) (lf 1585320401323032608) (lf 3424627)) (node (lf 1288047087694594070) (lf 696397) (lf 68726792478765) (lf 10469531676)) (node (lf 3288670217) (lf 5436465223) (lf 3285391) (lf 12214640694)) (node (lf 96768768655502) (lf 48934106587159) (lf 3375425) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3241ec3d10821 0xcdc1ca483f867a 0x1a9c32e48418732 0x16c635385b08cbb) (w 0x211607f88438bfe 0x17fa423c4310dd1 0x210c17648498d4e 0x213606380fe9097)) (q (w 0xe52427c07f0571 0x18221d5c05b0756 0x214617786098b16 0x211e41688471015) (w 0x16e417785890c0d 0x2156347868c90a7 0x31c3cb48578c06 0x216e24684c090b3))) (q (q (w 0x19322eac6a70ba9 0x217e346885d8d1e 0x218e2b188618902 0x1922432c1230901) (w 0x1a9c34448678b62 0x21ae14a856290d3 0x19242f7c6a70bdd 0x158c42b82ee90db)) (q (w 0x21c60c4827490df 0x1b82434c8690bc5 0xd3c22348738862 0x21de13e827490eb) (w 0x20fa43cc3d1088d 0x21f61cb887b86da 0x9ea43fc2950dd5 0x220611d8545097e)))) (q (q (q (w 0xc8a441c6490901 0x16ea442c3991082 0x222608088878b16 0x65c27a488b818e) (w 0x223e0d48200911b 0x1b92448c23904e9 0x8e415b48938852 0x225e067810a912b)) (q (w 0x42a44cc0a31099 0xae244dc10d00fe 0x1c6a44ec23d01b6 0x112244fc7170352) (w 0x31c08048a181ba 0xe62452c1231147 0x64c139487d90fa 0x1b02453c16b098e))) (q (q (w 0x176a454c123023e 0x89c2de85db8d2a 0x2bc08748ab829a 0x22be1438268915b) (w 0xf1c20983f50a7d 0xcec25e84d69163 0x22d616382e89167 0x40a45bc25d0ab5)) (q (w 0x17fa45cc11d012e 0xbac15488bb8bde 0x1c3245ec123058e 0x22fe3828701069e) (w 0x184243dc3ed10f5 0x11a418086450d0e 0x19160b684c288d3 0x230617688430205))))) (q (q (q (q (w 0x230e34d869d0c95 0x17408548c588fe 0x1d4c02e8776918f 0x232e2c686989193) (w 0x181c466c6510c9d 0x188a468c47f119f 0x161c2f346238cf2 0x11fa2f3c26d0b0f)) (q (w 0x1a7430048d390ce 0x235e17688d58d36 0x192446cc6a70c75 0x23762c485f691b7) (w 0x16cc2f8c69d0be1 0x237646e864091bf 0x238606a80d70f29 0x185a471c8d90d31))) (q (q (w 0x23962e383010b0a 0x1d82473c31d0725 0x178a474c7d500ba 0x21a413645e38d4e) (w 0x23b642b856291d7 0x9b4477c5e30bfd 0x23ce10e82aa91e3 0x9b447ac5890bd1)) (q (w 0x1a3c31a48f78b72 0x102447dc5b511f3 0x23fe353863091fb 0x161c2da49018d12) (w 0x16e447a826e9207 0x175e2c585d6920b 0x1eac3bc82870fe5 0x24260b6827a920f)))) (q (q (q (w 0x242e3bc84230f11 0x23fc324490d8efa 0x244634e869a921f 0x20422dcc5890b71) (w 0x244e3be87af050e 0x5342f686970b7d 0x1624327847e922b 0x245e02e81fc8b13)) (q (w 0x170c114857f0bb9 0x24663f5815a8aff 0x56a48dc60d0601 0x1454268491d904e) (w 0x5342c285c6923f 0xc0412486170b0b 0x127425185408493 0x248646782ec8b8f))) (q (q (w 0x13da491c3d30825 0x17408749258352 0x1bac28886d4924f 0x24ae24684f49253) (w 0x18f2310c6a70c41 0x24be319892d8d3a 0x131a498c48d0a89 0x40a499c16909aa)) (q (w 0x5b4263493591fa 0x24e60b68200926f 0x24ee39685130e41 0x24f6390850f0e5d) (w 0x24fe16382c50e25 0x250637b82d50edd 0x250e38682d51069 0x1d5c4a2c5170f51)))))) (q (q (q (q (q (w 0x25264298102928f 0xa6641089150531 0x24563e885130fd9 0x252e38380bf0fed) (w 0x253624e84a30a7d 0x14261d485090a55 0x253e3ae84230ed9 0x1d844a8c5111019)) (q (w 0x204c22e87f692a7 0x76427b49558e0e 0x1a9c3344957839a 0xa740a8829a8cd3) (w 0xa7610482ee8537 0x17cc33fc68f0cfd 0x256e1b6835492b3 0x17fc4aec6a70cf5))) (q (q (w 0x11341b7835292bf 0x258e02e89618892 0x17924b2c8d505d5 0x9a44b3c67d0d3a) (w 0x19ee465867a92d3 0x1a22241c85f0905 0xe6c1cb48cb8bde 0x142e250850a92d7)) (q (w 0x25b612982590571 0xaaa4b7c9110d15 0x1b824b8c2eb1176 0x1a542ba49738266) (w 0x53400085bd12eb 0x25e6265856092ef 0x158a4bdc54b0ac5 0x1524399497d8862)))) (q (q (q (w 0x19f634e867c92ff 0x158a4c0c95d0d11 0xa54372498390d2 0x20cc14387b6930b) (w 0x25fe4bf8734930f 0x24c4c2950dad 0x14da2bac5770aea 0x21a42b245778a92)) (q (w 0x72c0d8498b84da 0x263e14a86e0931b 0x1bba4c8c3ef08e9 0xab24c9c285050e) (w 0x6743b649959176 0xa1c3ab419d8f46 0x37c22449978ea6 0x266e1d6830c9333))) (q (q (w 0x13ca2c5c58b0bf1 0xa2c4be45f9869e 0x120e218848312fb 0x12424cec093021d) (w 0x17bc34c4491893a 0x2686233856c933f 0x15924d1c28705dd 0x65c10049a590be)) (q (w 0x6a40fe49a782ba 0x26ae14586de9353 0x14e24d6c2870e39 0xf4c22649af8446) (w 0x20c08449b181c2 0x26d607084489367 0x26de0e681d303f9 0xaaa4dcc18703f9))))) (q (q (q (q (w 0xeb41cb49bb8446 0x18a634a8628937b 0x1a5430e49bf8c1a 0x27062a487e28c3b) (w 0x11324e1c0dd1005 0x132c2b249c5869e 0x272626584c4938f 0x1eea4e5c15d04d9)) (q (w 0xc6426049cd8516 0x104c19c8320939f 0x97414f49d18832 0x27561e8844c93a7) (w 0xe62438c87102e1 0x23ac2b049d7863a 0x27661f9830c91d7 0xe4a4edc05d0729))) (q (q (w 0xce420949dd862e 0x27861b7844893bf 0x43a4f1c3490619 0x21ec20b49e581ba) (w 0xa2c13c877290f7 0x88c3b949e784fa 0x27ae0a7829e93d3 0x15244f6c4290ac5)) (q (w 0x27c610e82bc93df 0x9ea4f9c05d0731 0x42404289f590e2 0x1a642b949f78152) (w 0x25d4306458d8b1a 0x25da306c3010002 0x9842ad4975843e 0x27ee11c827a93f3)))) (q (q (q (w 0x5324fec2390579 0x127424748e591ca 0x27fe19c831e891f 0x11ca490c92108f9) (w 0x104a238c4710612 0xfe429f447387a2 0x280e1e584491403 0x1062502c34f0725)) (q (w 0x15fc0a649df93be 0x104c1fa855a8aff 0x71c4724a078a86 0xa3c14983eb06d6) (w 0x3ac07685710ae6 0x17fc2d4869905d6 0xdae433847c838f 0x278422645a981fe))) (q (q (w 0x282604c80fe93c3 0x1242505c2390a89 0x1a742d94a0d897e 0xaac46f8100941f) (w 0x71a508c2c7023e 0x71e08a82d5017e 0xcfe19f8337098d 0x40a509c8df0559)) (q (w 0xbaa50ac26b1206 0x23b41754a1785aa 0x286606f82b891db 0x163621d858d0c75) (w 0x37c22684f10579 0x102448784809437 0x18f6507863c943b 0x283e063843f109a))))))) (q (q (q (q (q (q (w 0x287e12b8261056d 0x404510c8670901 0x289602383a11447 0x226a513c0bd01fd) (w 0x109447e4a29826e 0xd42515ca090132 0x1062516c30d078a 0x115421f4a2f863a)) (q (w 0x26e64dc82009463 0x11f2519c0990dc9 0x28de21e8a3591b6 0xd1c2c185fd0c3d) (w 0x8e43aa4a398002 0x28f602c83969477 0x42a51fc2390a81 0x47436a4a4181a6))) (q (q (w 0x23d647a86369487 0x29163aa82bf0575 0x11f2523c90304d5 0x40a42ec63510ba) (w 0x3fa524c40711f6 0x23f407f4a219442 0x135426148fd8146 0x1202526c16b1497)) (q (w 0x11543b74a4f873e 0x290e521871694a3 0xc02529c4310da9 0x2c436a46178c2e) (w 0x18cc2b1847d0812 0x1a6c34e868b0c96 0x151c3b784550ada 0x295609986d48163)))) (q (q (q (w 0x10a436a4a578eae 0x296e056841294b3 0x8ec2a14a5d87ea 0x25f436a4a5d94ba) (w 0x1a6c34e868b14bf 0x1d4c27d84550ada 0x29863b0876f0a8e 0xbac531c8d50ae5)) (q (w 0x1d543ab82c70266 0x13ec3b78455047a 0x150c3a986d50516 0x2042094a6194c2) (w 0x2974530876c94cb 0x15b252ec7610ebe 0x14741c94a619186 0x1d9a52eca5d0646))) (q (q (w 0x194431b4a678a26 0x29a6289875a8c6f 0x150a52ec76714ba 0x113422383f9010a) (w 0x10041374a5d94ba 0x10ec3a980b1095e 0x179431d823b0abe 0x1a6434e86a70d16)) (q (w 0x13ec22a856d0d36 0x151410e85470686 0x13ac29f876f0eda 0x29643af87670ec2) (w 0x1122058c75d0eda 0x29940588401810a 0x14fc2a283f507f2 0x285a058ca5d09d6))))) (q (q (q (q (w 0x17aa257c6530c12 0xe6c1c945eb8c16 0x12be257847c94b3 0x22ba52ec2cd0555) (w 0x1022535c565095a 0x297c3a94a6d90ba 0x56c26a84c302d6 0x1a6c34e868b0a0e)) (q (w 0x13ec3b284550ada 0x1db42ac85470ec2 0x2c4246853f0ede 0x214501469b8ebe) (w 0x12342a2869b14bf 0xc8420840b18162 0x1ac402c87168643 0x29be19183928d37))) (q (q (w 0x29c623f88670201 0x1d9405885050619 0x151412b855a8163 0x29d62468a738a7e) (w 0x2ec07380f70ded 0xc32073c111057e 0x28c07f4a77879e 0x29ee14a86d494f3)) (q (w 0x155c30a86470d09 0x23e42034a7d8602 0x20c13a4a7f8c9a 0x2a0e0b584c29503) (w 0x1302308c6110601 0x2a1e2658a85863e 0x29da544c2610571 0x2c605887650a0a)))) (q (q (q (w 0x2a2e1cd834314dd 0x192431f847b0876 0x18c431a86a70d1e 0x18d60558a428c63) (w 0x10fa353c5470ae1 0x10dc2094a43818e 0x185630a8300951b 0x1a6a547c85f0abd)) (q (w 0x281a34dc123026a 0x8f404586f7011e 0x1d5405d80bf0126 0x1d9445281010206) (w 0x1c5c0558a8c9523 0x194c30585bb1522 0x1d5c34d8a5308fa 0xea45378395007a))) (q (q (w 0x1db43b2830d0696 0x1d9c534876108aa 0x55450345bb8ede 0x384042807f0356) (w 0xd3405884f713c2 0x16ec3af8765061a 0x26fe4df8300940f 0x29bc5344a918786)) (q (w 0xd342238373140e 0x1d9418685bb0ebe 0x194432045bb8ece 0x18ee424863a8c83) (w 0x11ea424c0a304d5 0x65c1cd82a910da 0x29b2503c4f714de 0x1d4c36a809d0266)))))) (q (q (q (q (q (w 0x1d8422a875d0476 0x150c3b0894f0eae 0x11f425589a494db 0x29b436a82950266) (w 0x1d8422a894f0eae 0x29b63b787670eda 0x15c2549c35109e5 0x1a7c23e8a3101ce)) (q (w 0x39e22a864d0c7e 0x158c54aca7b0ead 0x11ea54bc68f0d1a 0x115432680e71516) (w 0x1d844a78a69152e 0x151c1fd83f90ede 0x1d9c3b685bb14da 0x1d4c4cb8a6a94db))) (q (q (w 0x29942a14a6b8eae 0x29ac1638a3a9517 0x181c34885e905d6 0x4cc23e864f0ca2) (w 0x106c36a8757052a 0x1db42a1821d1516 0x29b43b084550ece 0xe6c34d83948c9f)) (q (w 0x39c23d847d0686 0x158c346868f0c9a 0xc843ab8a53152a 0x151c1fa83fb07f2) (w 0x16ec3b084550c9e 0x193e3b78a6d0eda 0x1594535c85705d5 0xad4503875494db)))) (q (q (q (w 0x11ac27b844d1282 0x1d6c43a834f089e 0x1d844a787570a26 0x16ec0588543043a) (w 0x2506327875f0ece 0x25041fc887514d1 0x193c3af87670b76 0xc8643a83209283)) (q (w 0x2a2a503ca690ecd 0x2504503887507e6 0x281e2dd864f0ebe 0x281c1fa83f90641) (w 0x16ec327875f1282 0xac40e681aa8643 0x253c265855e8b77 0x1512327c76d150a))) (q (q (w 0xe6c240494194be 0xc244a08350940f 0x158c11d89969283 0x253c073868f0d1a) (w 0x1db429f85470a8a 0x1a3618e841081cf 0x25041a7875f01ce 0xfd41fd83f90ede)) (q (w 0x123427983430a7e 0x39e3b083210162 0x29ca4a0c99f0ae1 0xc84246876501ce) (w 0xc8614a88ec81cf 0x7252fc28505dd 0x127c459401d8316 0x22de25188b69167))))) (q (q (q (q (w 0x135a2adc4a30ab5 0xfe44fc44d7893e 0x68609f81a093f3 0x155a268c49709a1) (w 0xbcc1a345578936 0x155624d8554868f 0x89a114c1410451 0x50411242278282)) (q (w 0x140e24c8502844b 0xefa1e1c2f50785 0xbd41e043bf85ea 0x59609e81648783) (w 0x122218ac2f10629 0x50c24344898286 0x50e0a1848a890f 0x22aa245c497123d))) (q (q (w 0x1d3c14c48ab8282 0x247e14a89e68533 0x24f3c2f31471 0x160c00045818b02) (w 0x15e62bc80008b07 0x22bdc57b0001 0x16f40a640018afa 0x16f62df814c8afb)) (q (w 0x5322dfc5c10299 0x17140a645c18b86 0x7262e981c8829b 0xc022e1c60f0601) (w 0x19cc28c43018c26 0x174e33885188b8b 0x16aa28cc6770a31 0x1a3c2d045ab8d3a)))) (q (q (q (w 0x165633c85948b43 0x168a0e4c6790391 0x19442d645a38ca2 0x169630585a48b5b) (w 0x19522d7c60b0b5d 0x1a5430c460b8d2a 0x172634a85c88c1f 0x16f22bcc6970af1)) (q (w 0x1a5c2e145bd8d2e 0x184e34386568b87 0x15ea30cc6870cc5 0x1a1c2df457b8d0e) (w 0x184634386108b7f 0x1702000c6750001 0x19d418045c18cea 0x18b6323862c8603))) (q (q (w 0x18522c0c6470b01 0x17f42cd46158c8e 0x17462fe85d08b37 0x160a2f0c5fd0bc1) (w 0xbdc24445838bfa 0x121e17b84868913 0x12220a1c2f70285 0x12542434489892a)) (q (w 0x50e24a8142890f 0x22ca249c49d0925 0x128c4fc45fd831a 0x19460908a248c8f) (w 0xe4a32ac11d1455 0x30452e4657861e 0x19c64cf856e8cc7 0x2392339c2c505d5)))))))) (q (q (q (q (q (q (q (w 0x27d233ac4cd099e 0x7340d746778106 0x21c33cc2bd0572 0x177e2c085de8d0f) (w 0x1a3e2b18901080d 0x159234ac50d0ecd 0x2fc53c469790aa 0x22ce1f78a008d3b)) (q (w 0x27e62a083f10a89 0xe4a500c1010e2d 0x2842c14a2586aa 0xb4c2c24a2b8206) (w 0x29761db8a2e9473 0x196a534c485150d 0xedc2a14a878b06 0x132c0ae84c69517))) (q (q (w 0x9d254cc30f152b 0x21da54dc23b0152 0x151c29f4a9d843a 0x2a86471843c953f) (w 0x26421e892f080d 0x1a3a551c3bd0852 0x2a842b8468f813a 0x15b2550c2cd0182)) (q (w 0x244421d853309c2 0x235e46b857089c3 0x2a962a4845d05aa 0x1a3a553c09d080d) (w 0x1854332468f8516 0x26408c8a489553 0x29a42af4aab8852 0x18543364a698a66)))) (q (q (q (w 0x2abe0e28aad8a06 0x16f4558c66109a1 0x2a1e54384869567 0x112a55ac4b10a65) (w 0x1fc2244ab7869e 0xd7c4f34ab98826 0x2a8622e8aa09577 0x15ba55ec21d0a69)) (q (w 0xb1c4764abf9222 0x2b0e05d844a9583 0x104a562c0bb14f1 0x117421e4ac7876e) (w 0x22433b4ac9817e 0x2b2e33f863e8cef 0xf02566c12d1241 0xdfc23d43c1937e))) (q (q (w 0x23e43258403159f 0x100a568c63f125a 0xdf41c1847b121e 0x1342568cad10876) (w 0x121429c4ad3830a 0x13cc1a1843a95ab 0x2b5e073848d076e 0xbaa56cc309086d)) (q (w 0x20c2084adb8266 0x7142814add882e 0x140a56fc56d0ae2 0x134c2604ae18cd6) (w 0x294c3b64ae38636 0x134417d8ade95cb 0x91c2c286670cde 0x157c2b181c5030a))))) (q (q (q (q (w 0x244442a856d0ae2 0x2b9e23d864b0c9a 0x295423e8a970c99 0x2b943ab876f0a92) (w 0x130254bc76d14ab 0x294454b4ae98926 0x2bae2468ae2952f 0x143c3b44aed8162)) (q (w 0x1dac1ea80e695df 0x2bac5334af1952e 0x2bbc54b876b15e2 0xc1453a8a6695e3) (w 0x2a5c3b587650162 0x2bc43ae8ad1076e 0x1d9a533caef15ca 0xc0c5498513091a))) (q (q (w 0x1dac21c837b01ce 0x299c5778ad1076e 0x2b9454b8af10eba 0x2a5e24684f294cf) (w 0x131a528ca5114cd 0xf0c2014a678636 0x2c4269885a95a3 0x2bc622f876e95df)) (q (w 0x2bce18283d714e5 0x1da424687650162 0x26fc56840b18a1e 0x39a57ac37f073e) (w 0x2bde3b2830d0796 0x2c454b834d15e6 0x143c3b48765091a 0x2bce06984488163)))) (q (q (q (w 0x2b4e2af8ad30ac5 0x34c34988890e2d 0x19842248ad30176 0x11e420185c3076e) (w 0x1d8c1bf8381073e 0x112223cc44f0eb2 0x2be61db888981ae 0x19845694afb8806)) (q (w 0x2bec18886618b86 0x112257ec7590ec6 0x44438b80d31366 0x1a44466848110ca) (w 0x113c3ab847915fa 0x1524231894f0eba 0x119c37b876d0ed6 0x1d9c3af80b10ede))) (q (q (w 0x1c5a23cca510a26 0x29a443283b715e6 0x1d5c3308325073e 0x23fc33e864d0d12) (w 0x1bdc23c863311f2 0x1dbc23384630a92 0x1d643b180b10ed6 0x253c227876d06f6)) (q (w 0x29443af85130ece 0x9d43a940b195e2 0x24c29b821d04ce 0xefc299426784fa) (w 0x1984344895d08f3 0x29a648d86290a92 0x2bc61e88aeb01cd 0x18545348659090d)))))) (q (q (q (q (q (w 0x14141a684f294d3 0x233452b848095e7 0xec42954afd8d22 0x6ac32881cb0d62) (w 0x2ec06980d90e2e 0x14141a684f70896 0x132c44483c5061a 0xc941cf8afd0abe)) (q (w 0x118c2a486f714d2 0x1d643b1876508ce 0x2bc43b583fd089e 0x144c3b3850f0ed2) (w 0x1db43b7845f0ebe 0x10da058c0b114a2 0x10641fa8a698672 0x2c257ec0ad0a86))) (q (q (w 0x2ae2058c76d14a6 0x244456f4ab987a2 0x1844330866b0d16 0x18643354aff8a92) (w 0x1a2430ccadf15a6 0x100c31988ff1222 0xe7c1ce8aff0772 0x1524287851306fe)) (q (w 0x143c289854915ce 0x1cdc3ac87630ede 0xee6058875d0eda 0x2bd2133c267080d) (w 0xe7c28986611202 0x16143334ae7873a 0x2b4c0e28247030a 0x15b42b8855f0ac6)))) (q (q (q (w 0x18cc47f89110d12 0xf6453a83b70806 0xe7c1bf851315ce 0x1504044853e95cf) (w 0x2b9c57fc54715eb 0x1cdc3ac87630eca 0x1dbc246875d0eda 0x1dac058850f0ed2)) (q (w 0x294428987670772 0x6141928ab295cf 0x158c32781c5048e 0x1d8c2b685710abe) (w 0x193e3b3876d0e6e 0x134c54b834d15ed 0x2a7a577c85b15de 0x2154201864f076e))) (q (q (w 0x192c32688ff1222 0x2b9c3b7847b0c92 0xc3c246875d06f6 0x1d9c287876915de) (w 0x2c41dc876b0a26 0x18621dcca510ebe 0x192c326891110aa 0x295c23e46198a92)) (q (w 0x18661cf839d0c32 0x121c56f82ff08f1 0x16fc316860b0cd6 0x614123814d0afa) (w 0x15b42af8563038a 0x257448888550ae2 0x11ec324864b0c9a 0x1cdc3b185490c32))))) (q (q (q (q (w 0x1da4578876b07fa 0x1d7c28987670a1e 0xee4058876d0ede 0x230c23e40b194a2) (w 0x11f21dcc57105ff 0x39a30cc2eb119e 0x193e3b28a75060a 0x19b630a866d15bd)) (q (w 0x2c239bc9bf08f1 0x592058c76d14a6 0xcec26149bf8b96 0x29fc23e4a518992) (w 0x295e1628acc94a7 0x2b6253fc2610ab5 0x234c07f4a9f8606 0x1d4c145826a91a7))) (q (q (w 0x2b66043844a959b 0x1d8256fc08504e9 0x2ec47940b18162 0x100a573c4490a86) (w 0x11740e34aef876e 0x2bc60448686838f 0xbaa57bc23904e5 0x11ac1864b0184fa)) (q (w 0x17340d0446d88da 0x230c2b945cd8b7e 0x119c166847f1607 0x2c1e0b784c2960b) (w 0x20fa584c50509e5 0x111a41fc3f306e6 0xb1c1754b0b95b2 0x2c3e16382ec961b)))) (q (q (q (w 0x2c4615b80850575 0x2c4e08e80991439 0x2b458ac23704f5 0x2c661a18440962f) (w 0x15c258dc2c71241 0xf5c2a2496592ca 0x2c7e04b80fe963b 0x2b0a590c3730619)) (q (w 0x8e415c4ac3889e 0x2c9610e82689647 0x2c9e0a1860b0af9 0x42a32bc3430cad) (w 0x10ea594c059026e 0x23fc46c84030cae 0x2cae18e84c08caf 0x1ac402c86350219))) (q (q (w 0x44408e81310e2e 0x34c02c810a8c6b 0x4c438b86f70d62 0x1b54088811d024e) (w 0xe4c19c8a6e965b 0x2cc61f68874965f 0x279c30d82fb0629 0x10f4008802b0b06)) (q (w 0x2cce20384030876 0x113405d80dd1401 0xc3c01e8403076e 0x6aa500c393072a) (w 0x2ac38b4b3583a2 0x83c2de85d8966f 0x246c30e8346841f 0x187610685848bb3))))))) (q (q (q (q (q (q (w 0x2ce61fc83f110e9 0x1762553c425154d 0x28a43584b3b8056 0x48c09a86f70e2e) (w 0x112a358c69b025a 0x40c59b4a2988da 0xedc20c8b378126 0x4418a4b3d8876)) (q (w 0x105a008c4070806 0x2cfe346831d0106 0x2cc2599c3bd1665 0x87413a4b3187e6) (w 0xd2c5844b418a6a 0x1dac52a87609613 0x2b6443a4a558eda 0x230c2b84ad9869e))) (q (q (w 0x2d0e0568a2e9187 0xd24186816f078a 0x1d9459f88e70682 0x15242b843c5831a) (w 0x2d1e42f847c968b 0x4025a4c8e10891 0x14bc1354b4b8176 0x2d3e0518102969b)) (q (w 0x1d7a5a8c3bd0cad 0x9044554b2d965a 0x2d4e1a183948483 0x15525aac31701cd) (w 0x27622aac6150d0a 0x35c23a436f86de 0x21d42268303060a 0x2d5e1e8834f01ce)))) (q (q (q (w 0x2d662a389970ac5 0x265c4578a950ac9 0x1d5c10e82390ea6 0x151c53d8562952b) (w 0x150a53dc7570a86 0xf8c2aa4b5b8802 0xf5452d4b5d849e 0x15cc5ae856c94b7)) (q (w 0x2d565aa841096bb 0x2d7e1eb80e10899 0xc345b0c3ed01cd 0x123442d8b090632) (w 0xd2c1c94b638eca 0x266e1d4899a96cb 0x104a4eec3ad13b9 0x1a6c23e4b6787aa))) (q (q (w 0x195c1878649072e 0x1d5c3ae86310806 0x1a6e42886528c63 0x1d7a428c35511cd) (w 0x2d5c5768aeb15ae 0xf4459b8a2e95af 0xe5c01e8ad710a2 0xf1c0734ad7863a)) (q (w 0x2cf2576c765061a 0x21f41c9803d0686 0x1d7c57683050672 0x1d9436a863516ae) (w 0x14343b44b378ec2 0x2b5c3b38b37167b 0x194c324888711b2 0x2a7c36a863508fa))))) (q (q (q (q (w 0x2c43ad8a550ec2 0x2b456646358836 0x123c10e8a2f0126 0xfd42f5853f0a86) (w 0x2bb432986d5078e 0xea41d6847b061a 0x1d843b286350736 0x1db4058875b14aa)) (q (w 0xc2421a46358836 0x13ec2954acd8606 0x2c3c16382030ae6 0x1d5c11e8ad78eaa) (w 0x1d6c21c8a250972 0x1d7a576c76f0162 0x150c3278aed0802 0xfd41f983ed0a7e))) (q (q (w 0xf5c11e8a7a8803 0x2d8c512875715ae 0x100421a84d30672 0x1dbc058875b14aa) (w 0x18243b68635159a 0x215432589110ca6 0x106c3b0847d0c9a 0x2c3c52282ec8803)) (q (w 0x13c429582030eae 0xc141a08a7309d6 0x10fc1db80bb01ce 0x1d941a7875f0cae) (w 0x106c3b780b10eb6 0x2cbc59e834311b2 0x192430484010ece 0x29543b0847d0ca6)))) (q (q (q (w 0x1d7420d80b10eb6 0x1ac43ab44018c6a 0x10d2358c7610c9f 0x1ac42004a4596c2) (w 0xaa2200c0b10eb6 0x1ac6163857309be 0x2bb6358823d0ea9 0x24442a1821d0eae)) (q (w 0xfd41f687690b16 0x10d452286530c96 0x10041cd83ad08f6 0x29543b0841b0c6a) (w 0x10063b780b10eb6 0x1d9c59e83d516a9 0x18d6058875b167e 0x1d942468b0914ed))) (q (q (w 0x18c43af4a4581ce 0x253c5228a6f069e 0x29da318c0e7076e 0x1d9407386310752) (w 0x1d52073c0b10eb6 0x29ec10e8a950d62 0x1dbc3b487570c63 0x2444329858b0bd6)) (q (w 0x11f432688550c96 0x150c13d8b58948b 0x29bc10e8aec94df 0x1d4a53bc7570126) (w 0x1ac445787551416 0x57425f8545043a 0xc3c204875714ee 0x17ac3b78769148a)))))) (q (q (q (q (q (w 0x192447f86530b16 0x193442a864b1222 0x278c5004a4588fa 0xedc32b875f0796) (w 0x192444388ff148a 0x1d6c3b2847d0ca6 0x2c43ad864f0162 0x1a54073894f0eba)) (q (w 0xe624f1c0e70ed2 0x18c43b34a7b8686 0x18c61e787570a1a 0x22bc3588a3b0ea5) (w 0x57425f89f9043a 0x102420183b714ee 0xc343ab8631061e 0x1d94058875b0752))) (q (q (w 0x23fc329858b0bd6 0x193442a864b1222 0x11ec324850d0ece 0x39c3b489e30736) (w 0x39e4a7875d0ede 0x18c624684d3139d 0x28c3aa89fd0ea5 0xaf24e7c1031146)) (q (w 0x2a6c4cb49e3847a 0x1d5416382eb04fa 0x13c44e7871713c6 0x10fc1db80bb14e6) (w 0xd0c1a7875f0cae 0x1d941cb8393007a 0x23643b780b10eb6 0x22dc13a46578eae)))) (q (q (q (w 0x29ba4cbc2390a86 0x2b5c4cb8175047a 0x10242018093076e 0x18c432b830f0676) (w 0x1d6c1d683050ede 0x5d63ab88ff0162 0xc6452283d71449 0x5d43b4850d0ece)) (q (w 0x1824443891110aa 0x194c324864b0c9a 0xc0c4a7875d08fa 0x1d6c31a80e7075a) (w 0x1d84200864f0162 0x1db4058875b14aa 0x23fc46c8b3281cf 0x8920bac47d0c92))) (q (q (w 0x87429c42258bba 0x18c621184808803 0x18d62af839b10c1 0x2b62327c30f12d5) (w 0x11543af8657889e 0x2c43ad876101ce 0xf142a4863490c3 0x2cac26484cb0eda)) (q (w 0x11543af8695063a 0x1da43b7876101ce 0x2b94058875b0eba 0xcb433043c58ec2) (w 0x192434484810abe 0x158c57c82668c6b 0x2ec1e6844884cf 0x134c01e830d0202))))) (q (q (q (q (w 0x19863b284c1072e 0xd24330830f15f5 0x2334240839b1402 0x1bdc22782670d22) (w 0x1d6c22a875f08ce 0x257447f85b10162 0x118c25285490c6a 0x1d643b080e708be)) (q (w 0x124c1e2876d0ec6 0x1a543b5876f10c2 0x253c3b788610ed2 0x218424983c507fa) (w 0x99e3b7876b0ec2 0x1c5c06983d30891 0x113c23386f704ce 0x39c3b784550ebe))) (q (q (w 0x2b043aa43c58ec2 0x1d5c36a8687052a 0x18d44ae8537043a 0x1d8c252876d0a92) (w 0xd3c22483b70eb2 0x1d7c22780d30896 0x99c38b80b10eb6 0x118c23386f70ed6)) (q (w 0x1dbc073845508be 0xd3c59e46618ec2 0x119c37b80d30896 0x39c22a875f089e) (w 0x1a1e058875b0ec2 0x1a1c3b3894f0cc1 0x1dbc1338717078a 0xf5c44442678ec2)))) (q (q (q (w 0x119c37b8267078b 0x1d843b784550ebe 0x28ba133c0e7089e 0x1202330c08700fe) (w 0x183c0084687951e 0x5ba38bc91b0d2b 0x11545964187830e 0x99c058875b0ede)) (q (w 0x101a058c76101ce 0xef420140e7877a 0x1d562a488ec84cf 0x4223adc23d0571) (w 0x24bc20547618152 0xa5443747638876 0x8741394765825e 0x1da604b8a148ecf))) (q (q (w 0xee2430c4670771 0x15b24a7c4670256 0x152446b496b85fe 0x265e09986d691af) (w 0x273e15f82bb0ee1 0xafc49084550f15 0x143c3bb4a018576 0x145c3bb4a3b8f0a)) (q (w 0x295622a8b1a948b 0xa5434dc69b0901 0x1e2421886d694df 0xd941f2824894ef) (w 0x3b4075817d037e 0x9260da82ac837f 0xf961768b0f139d 0x1dea4e7c2090ee5))))))))) (q (q (q (q (q (q (q (q (w 0x2a3e22784550896 0x12ba54ac3d70899 0x18ac1e144af88ce 0x115454887169583) (w 0x15442a4832d08c6 0x158c2b2847d0902 0x181c47f8855119a 0x1c5e17785ff0c06)) (q (w 0x2a4616a84671241 0x273c4cb89890e2d 0x1df43c58789121a 0x14543bb80590d66) (w 0xff43bf87750a2e 0x6a415487708e2f 0x1e1c455892b032e 0x15240be820b09f6))) (q (q (w 0x285c17685730aa6 0x1dfc16a8467129e 0x2b5e0d489e29313 0xb1c2a487710f0e) (w 0x1b5c14a82eb0ac6 0x21544c486f9019e 0x1934304858b1222 0x265c24086530c96)) (q (w 0x1e2c3c4890d0742 0x144c3c287830efa 0x1acc46483fd0a1e 0x1c5e38b875300ae) (w 0x26263c3889d0ee1 0x262238bc7170ee5 0xbac2a482bf058e 0x215436b82950ac6)))) (q (q (q (w 0x1204329864d0c12 0x1dcc4cb87890f16 0x1df402b86b30742 0x19b24c4c7531192) (w 0xd642a48455118a 0xf4c18687870ef6 0x104c18d83c907aa 0x106c217842b082e)) (q (w 0x1e0c1d080ab1312 0x15c28785130d66 0x1dd43c087531192 0x1e2c38b87790efe) (w 0x1dcc3be89970f12 0xb1c15c87708cdb 0x115449088c5857e 0x106c04483d30ef6))) (q (q (w 0x2cfc33089cf145e 0x1e0c02c86b30156 0x19b428b85150eee 0x1df43b9878b132e) (w 0x1e22336c7170ef2 0x182450b8717852a 0x1dcc233847d0ca6 0x262609b86d70df2)) (q (w 0x2c3a4e7c1a90579 0x13e2468c45511a2 0x85c0ff4ae5891a 0x2be6166857295db) (w 0x2bee156819703f9 0x2c6e304871705d5 0x2622596c3af072d 0x4443c587890862))))) (q (q (q (q (w 0x1fc086877d0dae 0x4ea4c4c6b30cda 0x26264c48067019e 0x1ddc597c5130f05) (w 0x19b44c4889a9667 0x2cde15a85429313 0x1dea531ca63161d 0x1df422784551142)) (q (w 0x19b44c4810f0106 0x1dcc4c488c4967b 0x2d562a48788918b 0x1dea485c0ab1215) (w 0x2c6c3294b57869e 0x1e2c59e88c508fa 0x43c040890b0dae 0x19b44c4810b0222))) (q (q (w 0x1e12336c77d0ee6 0x142c29548c58a1e 0x10c414a86189217 0x2c6e28a87829313) (w 0x11f259ec5110f09 0x30c2c14b5994ee 0xa3c16782ea96c3 0xbac125857096c7)) (q (w 0x81c2be424b859e 0x26545874b69840a 0x2d5c5474b6b858e 0x3c0f74b5788aa) (w 0x15f42ba804f0206 0x10fc1698293018a 0x244417682ef0496 0x18242eb888711b2)))) (q (q (q (w 0x175e32986490c96 0x65c2eb81a90ea5 0x1c643bf87390eea 0xb1c3b88a010cda) (w 0x1e2453b892108fa 0xd3c3bd834316ae 0x8f43c345d7932e 0xaf415f85710a92)) (q (w 0x280632589110576 0x13c08180950dad 0x6a43a98b690aea 0x1dd42eb824b1402) (w 0x221c304877f0e72 0x2ec32589110ca6 0x28c40638771018a 0x1dec32488d90686))) (q (q (w 0x1dcc3368719069e 0x16022ebc7890f16 0xa341754a77818a 0x81c0a6428d8582) (w 0x37c2264b57840a 0xaec12a82bc96db 0x2dc63c0815a96df 0x1df25b9c5490a65)) (q (w 0x16125bac78b08aa 0x158c16986670526 0x21545b1857115a6 0x192c32686091222) (w 0x1dcc091847d0ca6 0x1ce42a4866d0e32 0x1e1c192841b0efe 0xce4289878310b6)))))) (q (q (q (q (q (w 0xd0428787850f16 0x1b5a5bbc7890efa 0x85c3b986b30eca 0x145c3a9841b0406) (w 0x1e1c3c587890a92 0x1e0c287878510b6 0x1d961a083390a26 0x119c54780d70df1)) (q (w 0x14ac260877d09d6 0x2ddc5ba877b0eca 0x144c3c287830f16 0xcf419c83410a1e) (w 0x1e0c1e28ae88ecb 0xe4c1a787850a1a 0x1154233877b0df2 0x1ddc19e83390682))) (q (q (w 0x2a3e3c5844f0eca 0xe4a0c3c1f5030d 0x1ddc0c3852b09d6 0xe5c3c184c70982) (w 0xd043b28777067a 0xa943b84ae98672 0x4042748573047a 0x221c33489110a86)) (q (w 0x194c324864b0ab6 0x1e2c285847d02aa 0x1acc27d812107ae 0x16c1a1852b0e32) (w 0x289401e81871192 0x14443a9887d0726 0x121457487850926 0x106c3c084c1098e)))) (q (q (q (w 0xce41a083050606 0x2a3c3b28777067a 0x175c23e4ae98f06 0x16c38c86b30242) (w 0x1e0443e83931192 0xcf419c83050836 0x1e1454787650eee 0x2ba428a87530a1a)) (q (w 0xfb45ad47658efa 0x289651283f307ea 0x61c2958371061a 0x1e0426084c70926) (w 0xe4c28687830eca 0x1e142878777072e 0x10dc1848a24951f 0x185c105861c944b))) (q (q (w 0x118c22f83a507ca 0x40423e88650176 0x182444388cd16c6 0x157c0fb86930d22) (w 0x1e1c24985490992 0x1dcc3be8997144a 0x1dfc39c87750f16 0x1c6401e87650836)) (q (w 0xe5c02d86b31192 0x143c3bb85110ea6 0x1e0c54787890996 0xab21f2c7850a1a) (w 0x2326224861d8176 0x28961fa83ed0a7d 0x2a3e2468af3061a 0x11544cb85d716b1))))) (q (q (q (q (w 0x1dec3c587730efa 0x2ba61f28a050726 0x1dc405d81a91401 0x1c644518a018202) (w 0x1e2428b87530cda 0x115423e8653110e 0x1df43b989970f16 0x290c0d4877096eb)) (q (w 0x2dd401e838503fa 0x115423e864911b2 0x265c3c5866d0e32 0x1d4c10b87730efa) (w 0x9f44b24b778a2e 0xb8449f826308ce 0x2145b887710df2 0x6940d4816901ae))) (q (q (w 0x265c3c581fd03fe 0x118c23e4b798ee6 0x4042d886490c6a 0x2ec2a48b79007a) (w 0x1dec54784490f0e 0x1dd43c0821716ee 0xf943b2841b0efe 0xfcc1ec866d0e32)) (q (w 0x1e0c1f683f507ee 0x1e2428b87530a26 0x1dcc3be89970f16 0x1dea31acae90eee) (w 0x194405d844916ea 0x1df431a86b3008e 0xfcc1f68ae90eee 0x19b438c83e50836)))) (q (q (q (w 0x10da1f2c765086e 0x194231ac3090eca 0x2a3e3bd8719018e 0x1dea574c2c71689) (w 0x106c22383b516ee 0xfb41bd83e5107e 0x1e043b28635061a 0x112401e8b4a96f3)) (q (w 0x194c3bd81fd110e 0x48c4328b7709e2 0x1df41da87730982 0x19b429485230e32) (w 0xf9441f839b0836 0x1d4c289878306f6 0x18d418683ed0a2e 0x18d65bc87810eca))) (q (q (w 0x7f25a5c0990dad 0x6a415d4b79842e 0x249429081fc96f7 0x123451245218352) (w 0x2dfe1d4830c96fb 0x2494329888b0ee1 0x1acc090851d0902 0xf43be839b00b6)) (q (w 0x2e041d7805e9703 0x21925c0c7190732 0x1dcc09084550bae 0xe6c1d786b30f16) (w 0xf9420d877d1702 0x19b438c86350eee 0x1d945988b7e9703 0x18d43bb878107ca))))))) (q (q (q (q (q (q (w 0x18d45c0877a8c6b 0x1e242a4855e8c6b 0x1e1c24984c10996 0x2dfe3c2850d0f06) (w 0x31c52184e7055d 0x2e0610981fc89cf 0x874273823d0ee1 0xfb41fa8b7f0a86)) (q (w 0x1e043b283a9061a 0x21543c584550b16 0x194c32488d90c9a 0x1acc090839b0902) (w 0x1ddc1f2877d075e 0x106c31a87850a1e 0x1c641aa89f289cf 0x14443a9843909ce))) (q (q (w 0x1e1428787770752 0x1302273c3e50c6a 0x1dec5ad84930a46 0xc341fa83ed09ce) (w 0x1d9428787770752 0x18d43c2850d0f06 0xf963c083e5107e 0x139e4dc81730401)) (q (w 0x11ea31ac66d0e31 0x9c4f34b5b88aa 0x5f40e088aa93cf 0xaac2b982eb16ff) (w 0x92c06382c7161e 0x14b45064b8388aa 0x13cc0ff8b83170b 0x148428e85290ee2)))) (q (q (q (w 0x19b438c877f072a 0x194c2c586090bae 0x265c23e864b1222 0x14863c584550ee6) (w 0x148401e88a51401 0x221c3c4866d0e32 0x1dcc4cb847d0ca6 0x1e1a290c78b08aa)) (q (w 0x1de421a826716fa 0x1d4c28a8783063a 0x11f432488ff0a42 0x1e2c3b98455132e) (w 0xf9418787650836 0x1dec59884348a43 0x2bca2ebc7650a42 0xf942eb831d0922))) (q (q (w 0x14843bd8b31061a 0x1aca2ebc7810eca 0xb342a383ab129e 0x1be43b885430ea6) (w 0x38404285150f16 0xf444ea878301ae 0x175c21a834f063a 0x14843bd8b31061a)) (q (w 0xf943b2841b0f02 0x148643586d68757 0x15ba1d5c3ab0ef9 0x263410045d789be) (w 0x1524461494f83fe 0x150c233878716b2 0x2144cb82c70df2 0x1e243c5877301ae))))) (q (q (q (q (w 0xfb44da87710892 0x1e041a4830d07ea 0xd26585877d0eca 0x1d941a483f30869) (w 0x1e142868783063a 0x150a1a4c3e50756 0x22943c38771047a 0x194c324888716a2)) (q (w 0x11541ca847d007a 0x265c1fa83ed06aa 0x10d4566878b0ee6 0x106c33687190efa) (w 0x1e0c18e87790eca 0xf941d587850a1a 0x99a21ac3490ef6 0x14fc324878711fe))) (q (q (w 0x7fc3c584bf16b6 0xfb41cd830f0a52 0xea4186877d07ea 0x1d9420d8781071e) (w 0xc743bc85110ea6 0xeac3c2850d0f06 0xd261a4877b07ca 0x10d21d5c0991269)) (q (w 0x194438c43498692 0x6a415d80bb01a2 0xafc16a87710df2 0x194c30482ed161e) (w 0x1acc1d081350902 0x10d610182170ee6 0x24443bd84550ad9 0x120405d864b0892)))) (q (q (q (w 0x98a461c3a10ca2 0x35c070808505c2 0x130c0b48b710536 0x1dec223844909d6) (w 0x152446186b316ee 0x1c643b987870246 0x19b427d850716fa 0x106c3c584350a56)) (q (w 0x144c3c1850f0f0a 0xd243bb85170ea6 0xfd41fb83f30f12 0x1e043b2830d07da) (w 0x1e1c2a4852084c7 0x143c3c2841b16fa 0xc343c485130f06 0xd243bb87810eca))) (q (q (w 0x1e2c20d886510be 0x18d413187730736 0xb86163875484c7 0x1dcc48f8787023a) (w 0x1b5c33688b10e32 0x6a44ff8771081e 0x10d425e84b903f6 0x1e04186878b04c6)) (q (w 0x1e141f287650836 0x1d4c28987830a1e 0x1e241a487770a2e 0x1dec01e8b7484c7) (w 0x12f425c8af303fe 0x1d4c28987830a56 0x143c3c285050a2e 0x103c21a878a881f)))))) (q (q (q (q (q (w 0x143c3c285170ea6 0x19b42238a8e881f 0xec449286b30ee2 0x1034207883f06da) (w 0x1e041318505159a 0x143c3c283e50836 0xd243bb85170ea6 0x1741cb42638efa)) (q (w 0x11f446d843a8693 0x1104497840287cb 0x13d41b88350881f 0x5ca275c4f9086b) (w 0x8f458e4521831a 0x1d960b481fa8ea7 0x3d407b81d70071 0x20fe05f810081eb))) (q (q (w 0x22c618683f30891 0x2592461c2d50de5 0xeb41c948db85aa 0x132c0ae898a926b) (w 0x1b924cbc4c10992 0x260429949ff812e 0x28061b683b49303 0xce4458c9e11161)) (q (w 0x2792547c4190826 0x265417649e58156 0x2c7612a82e2959b 0xbba5acc2c712c9) (w 0xfbc59048f191e2 0xcdc590c44d0896 0x256e4ad839696eb 0x21ec1cb4b7793e6)))) (q (q (q (w 0x2e0e1e989d090f7 0x9e25c3c3d10a89 0xa144784b8982da 0x13240c6816e91e3) (w 0x133c4bb4b8b8982 0xb1409482ec971b 0x13e459a84f2971f 0x2e460558108966b)) (q (w 0xe525c9c31d0991 0x2e2a5bac39916ea 0x256429b4b95863a 0x2e5e111853692b3) (w 0xd0c5ccc4fb09ed 0x2e7611182689737 0x127424f8b2b102d 0x275c43d8a2e973f))) (q (q (w 0x103443e487b863a 0xc74263440d87da 0xd0419d841693af 0x17fc2f182689743) (w 0x104c18d88b09747 0x2e961e988b18832 0x2e9e1e483f30825 0x43a5d4c209161d)) (q (w 0x13225d5c0dd0106 0x65c5cc4bad8722 0x151c214886a9733 0x2d4e1cd8b5290d7) (w 0x9e45d7c08104e5 0x25be4b7856e9763 0xc8a5d9c0830a85 0x151c4764bb5875a))))) (q (q (q (q (w 0xbc0188976976f 0x13d41b884f88063 0x12402986ac9773 0x1c8402286ba8093) (w 0x28c20340498092 0x2ef616a87069777 0x1ebc38e81210d6d 0x1c8405e8700977f)) (q (w 0x119c23e4bc18f22 0x2f1628384f49787 0x1c725e3c0a31429 0x173a5e4c7a900a6) (w 0x37c15e4bcb8b02 0x2f3e395815a979b 0x56a4b7c96f0ac1 0x2f4e3d98bd18346))) (q (q (w 0x22da5eac7b302b5 0x2a825ebc54113f2 0x158a550c3bd0a92 0x294418f4bd9968e) (w 0x2f7624684c897b7 0xada5efc48d0985 0x21c2a14be184b2 0x63c0c481fa97c7)) (q (w 0x2f9e18784c897cb 0x2fa60d189b70575 0x1c4a5f0c25317c1 0x1e5a5f5c45508ae) (w 0x10c43684bed81b6 0x10c43714bef8e22 0x33c5c84bf19006 0x2fd61ea89d097e7)))) (q (q (q (w 0x27925c8c0db1721 0x6a406f83d312c6 0x2fde2a48bd892c7 0xaf25fcc455146d) (w 0x18c0874bfb8112 0x1c14233880497fb 0x27043ef4bff97d6 0x1d4433a882e9803)) (q (w 0x300e24b85490a9a 0x39a602c0810571 0x6a4275485d90ba 0x301e0d484f889d7) (w 0x2a12604c5471515 0x1274605c307093e 0x26ce4d98960981b 0xae24aacbff12a9))) (q (q (w 0x3842268c0f8112 0x2f8e5f1875a9823 0x2f3a5d1cba305d1 0x2f12609c2150426) (w 0x10c43694c15834a 0x306618483b4982f 0x306e0a781b117c9 0x7f260ec9f90619)) (q (w 0x4cc3694c1f807a 0x308e1d9830c9843 0x1c92612c0d90891 0x49c3694c2788aa) (w 0xce442d4c298de6 0x5a459a4c2b8682 0x107c2138b3a985b 0x2364201843b087a)))))))) (q (q (q (q (q (q (q (w 0x11742b6869911fe 0x21c39280f90de6 0x1c8c394871f07ae 0x151c2ad8261076e) (w 0x1cd4539807d15ea 0x2a5c27d837506ee 0x1cac18483590696 0x1ccc1bd848d09b2)) (q (w 0x135461684c280fb 0x13e40e8823d179e 0x157a1bbc48d152e 0x1bcc26586631196) (w 0x53c0e780f9160e 0x1c6c10e81ab0b76 0x2f3c26a852a839f 0x13bc0e78c151826))) (q (q (w 0x574457871c839f 0x135435284c30bd6 0x2f1427d8bcf0ada 0x115421181cf09ea) (w 0x21438c821d0e4e 0xddc1c5823d0476 0x15641fd87250e6a 0xf3c29f88750a8e)) (q (w 0x1f418688b313f2 0xc7418c87230e66 0x1f6187848d0e56 0x6ac0e7c1691495) (w 0x29ca20fc48d179e 0xc7c45883510612 0x53c0d28b070676 0x8ec0428081083e)))) (q (q (q (w 0x12343958089046a 0x280c186433b80fa 0xa8428b889e883f 0xcee03e87210676) (w 0xc7c18183d71525 0x13bc19d854507aa 0xd4219dc07d091a 0x1cac1828a7307ae)) (q (w 0x123419d8bb900fa 0x204458831e8b77 0x27e403e83cb010a 0xcec5dc85bb061a) (w 0x2ee41a8848d0e56 0xcee03e848d0676 0xf1c29f855906ed 0x9d21bbc48d13f2))) (q (q (w 0xddc53945bb97ae 0xcec246872b07aa 0x1a3a03ec07d063e 0xdde369833b8852) (w 0x10a434782750e31 0xedc04480830da6 0x2bd42a38a73116e 0x1f4182831b0e46)) (q (w 0x1f6246872b0e66 0x1c8a18dc30906a1 0x9d438c83d506ee 0x97453983b70106) (w 0x1ccc2a3855904ae 0xdde246872b15ea 0x1a3e2a089f90ab5 0x227e24683770112))))) (q (q (q (q (w 0x1512459c23b1715 0x2f3c0d288b3113e 0x1234264818d06ee 0x216a1bbc07d10b6) (w 0xddc27a807d0a36 0xd3c1ca407d891a 0x227e1de876286ef 0x2042449c4231125)) (q (w 0x22ce44986ef084a 0x1fcc439c8730fcd 0x109440748cb9166 0x123c2a24a4b8dda) (w 0x65c01e81f8960f 0x2cee03e873083f3 0x7fa5dcc09d0da5 0x21020c6c191031a))) (q (q (w 0x2c7a0c8c30306aa 0x11244aa4b1f8226 0x174430f4c13889e 0x1ab409a87268c3f) (w 0x6a450f48a99152 0x2d2e5a58778985b 0x21ca454c8a9177d 0x6945c048739126)) (q (w 0x29ce4a68a729127 0x15521e0c2f50781 0x109458945558936 0x176617985d89627) (w 0x26ca548c12d1521 0x125c33a49b381ba 0x2efe2a58c028ceb 0x26225f1c23d17c5)))) (q (q (q (w 0x1745bb49898266 0x15ec2c9805496ef 0x164e04b86d880ab 0x2dd2601c44f0891) (w 0x12f42904c2f869e 0x1f8c1d086ce897b 0x30ce1b683509863 0x2ed64ed8bb513e5)) (q (w 0x127418584a11525 0x30de04489d0986b 0x1d8261cc25504e9 0x8ec13d4c3b819e) (w 0x6441914c3d8152 0xc3c1a1840e8323 0x49c37e4c3f872a 0x132c18789369883))) (q (q (w 0x16f42f682969887 0x16f60d584f4852f 0x2d12021c04300dd 0x208c0ad45ed859a) (w 0x2f6e5ed84c8988b 0x2a449380a915bd 0x1fc42a487f495bf 0x31260d48b10988f)) (q (w 0x7fa5a3cb470ac9 0x6940fd4c4b80c2 0x313e1b8850a989b 0x238e56488e30ae1) (w 0xe5a03ac05b00e9 0x2f5a2fec1ff0bfa 0x10a43694ac98472 0x207c2a4882698a3)))))) (q (q (q (q (q (w 0x56a629c15b1046 0x8ac0ad4c55893a 0x1c4422e880298af 0x1c3c22e880098b3) (w 0x31761e8853e98b7 0xbe015802f01d9 0x276262fc07f0579 0x276620984190672)) (q (w 0x318610e82bf056d 0x2722631c42901cd 0x2b413a49c9861e 0x319e0b6827298cb) (w 0x315a634c3b71805 0x31ae13a827902d6 0x15c233dc67b1689 0x1cba604c43d1812))) (q (q (w 0x262a636c73100fa 0x262e1458429013a 0x9aa637c0af1711 0x2f9462a4c718446) (w 0x2a2451f4c7397c2 0x31d657885429513 0x2ec1db8959055d 0x23924acc44b088e)) (q (w 0x206c0ad41838306 0x31de3ec815a91cb 0x31e628a85111051 0x16d263dc0bd0e09) (w 0x31c63d4c7d8cfe 0x5740cb81fa98f7 0x28c04b86e098ff 0x4ac09386a89903)))) (q (q (q (w 0x30406386f29907 0x321e05f86fa990b 0x1b6438d80990f25 0x2d2e6408b4a9913) (w 0x56a640c43108f5 0x205c0ad4c8b9012 0x2a3e1e88a8e991b 0x20f619b833d1079)) (q (w 0x2412647c0a304d9 0x46c37249058146 0x324e1d7852a9923 0x3256142811b05d5) (w 0x68264bc51f09e9 0x326615482ab0052 0x326e11d8bb304e9 0x1eba5d9c0811765))) (q (q (w 0xef45cb4c9d9922 0x145c28887dc972f 0xb5422e88e2993f 0x328611c854291c7) (w 0x2de2651c08914c9 0x5544f54ca580ae 0x329e04680b893d7 0x1f9c3f988cb14dd)) (q (w 0x13bc6494a6f8dc2 0x16c0fe83950bfa 0x150462345fd875e 0x432649c21d0a8e) (w 0x154c5934ca980ba 0x31243c94b278a92 0x1fd4655c2bf058e 0x7045934cad8f56))))) (q (q (q (q (w 0x2b6a657c5710ae6 0x159437086930c12 0x1f9c3f984cf0526 0x1852658ccad0f56) (w 0x5346578cb388be 0xa3c1d183a51222 0x157c47686870d16 0x1af409a820b164e)) (q (w 0x1f0448a84a70bfa 0x1fcc25287430fd2 0x32b43d587f50fce 0x14543ae8cb10406) (w 0xa5456d4caf8fde 0x32be4658cae9963 0x185423185010ae5 0x152459381430cb2))) (q (q (w 0x1f920a1c42f0856 0x13ec22a84f3069e 0x32de2b78571196b 0x1f941a780d70895) (w 0x4d4490844f08aa 0x2a4438185fd0d7a 0x32b43fa87e70f56 0xd3c48a45fd922a)) (q (w 0x1e4c09a8a550fca 0x147c0d486bd09e6 0x232c2fe8c97042e 0x1f9c3f784a5090a) (w 0x17f665787ab0fea 0x1a3a657c2291745 0x2e8c657821d047e 0x28e61678a389747)))) (q (q (q (w 0x1fcc65cccb10dc1 0x14543ae4cbb8fce 0x2f8414f45fd8bfa 0x159442b82e8997b) (w 0x344602810890af 0x151c51f8c46997f 0x1c8c65f87029983 0xafc0888123025a)) (q (w 0x22d43c982e905de 0x17f628685fc997f 0x185a661c973161d 0x2242662c46308be) (w 0x282e5648a0b0106 0x32ca527c42f149d 0x154430a4cb388c6 0x11fc2b9857106c6))) (q (q (w 0x17144b98a4f1966 0xb1c3f387e90f82 0x2d1465a856e998f 0x8bc48c4cb58a92) (w 0x22bc2c2877902ee 0x65c0f48199178a 0x154c2a0821d0552 0xb1c3a187e90a8e)) (q (w 0x1f4465a87f1196e 0x23343f98cc70a2e 0x181c2f185ef1222 0x1fbc24285ff0c02) (w 0x121c309865b0cb2 0x331e16387e70bfa 0x330e3c987e71986 0x241c62385491745))))))) (q (q (q (q (q (q (w 0x5740b6856f0ef2 0x325c0fd87f309f6 0x1fb424281a909ea 0x121c32d85e10fde) (w 0x2e8e66182a10bfa 0x130c0a184cb10ad 0x241c657815d02be 0x1f042a98cc10ef2)) (q (w 0x1fb424287430fd2 0x17f4243865b0bc2 0x1d7466182a10fce 0x32d465b87f31746) (w 0x121428b87d10fe6 0x2e8c3ae87e70fde 0x158a0a1c6011222 0x22ba2f0c7f31196))) (q (q (w 0x15043bc821d02be 0x17842a38c471982 0x17fc2f187f30526 0x32ac3ae860310aa) (w 0x16143f78cc3090a 0x121c32d87e905a6 0x50c16787430bfa 0x161414886e08287)) (q (w 0x32fc17682cf05a6 0x17864b987430fd2 0x121c32d87e70286 0x293c65941438bfa) (w 0x13d427d85c50ae6 0x1fa43e0875d0352 0x184c32c87ef090a 0x17163f985fd090e)))) (q (q (q (w 0x23b42b0842f09a1 0x8145b48b27051e 0x1d0c3f485c5040e 0x17f4243860b0cbe) (w 0x180c42a86011222 0x25cc3f98607119a 0x331c3c981430fce 0xb3c5b4875c8b8b)) (q (w 0x1d0c3f485c5195a 0x17f4243860b0fde 0xb1c65d45c58286 0x241a42bc5c50cbf) (w 0x32b40fd82eb02da 0x2d8c5b4875d0352 0x1e4c3f387f312e6 0x1d0c3f485c510ae))) (q (q (w 0x121c30587ef0fda 0x50e0a182030bfa 0x136c1548c930add 0x17bc163848509ca) (w 0x17fc3f986011222 0x8f42a044e58286 0x136c2b78547188e 0x1fcc3008911090a)) (q (w 0x171627287930286 0xd6452880d9083d 0x10ec30a815d0fca 0xedc32c842f115e) (w 0x12243bc847d043a 0x33042b485410a7e 0x151c62385490aa2 0x12143f587e90f82))))) (q (q (q (q (w 0xb5438185fd0fda 0x303c612435992e6 0x113c22a87e501b2 0x138c26d83590ada) (w 0x244446c85e30fce 0x1fcc30388cd0c02 0x13943c981430bfe 0x171416a8703057e)) (q (w 0xd6432f879286b3 0xd661ac8cba883f 0x354244c2310571 0x68c0e7891909cb) (w 0x1fb424285c59622 0x14443ae45fd8bfa 0xb5438185fd0cbf 0x50c20f8359057e))) (q (q (w 0xd6600781648287 0x1c8a0a1c1430fe9 0xa042c2441f9696 0x50c3d545fd8512) (w 0x215e06c8ab68287 0x273a55bc3b70a65 0x8dc58a8b2780fe 0x1f9442b87029747)) (q (w 0x215e227845508ce 0x2242607c197055d 0xbbc15f827d109e 0x26d2448c23905da) (w 0x5b45d14c9387ae 0xbbc44889069747 0x15c08548918f56 0x1f941e28702995f)))) (q (q (q (w 0x32d6227845508ce 0x5b457b4cb78ae6 0x6c265dc27d120e 0x3543814cc193d6) (w 0x330e15f82d50572 0xc02663c5831989 0x21d431587d1149e 0x118c22f87e5077e)) (q (w 0x15c41db844f08aa 0x1f043f88c470a66 0x1fd43f381430fd2 0x32d42b84cc98fe6) (w 0xaa410e85410a8e 0xb1c3f3892b032e 0x32da665c7f50f56 0xb1c3f38ccb09f6))) (q (q (w 0x10ea665c7f50f56 0x10ac2178ccd8782 0x234452a845506c6 0x13cc1a1834f0fca) (w 0x1fcc3f387e909f6 0x1fd458785ff11b2 0x2bfc2b748d18f56 0xb1c665891511a2)) (q (w 0x180448885ff0bde 0x1f9c4b987f5161e 0x1b82468c52d0f56 0x1fd465a86e19312) (w 0x1eac3f38aff8fe6 0x244430388cd1992 0x2c3c2ff895d0c02 0x1f9c4b987f5058e)))))) (q (q (q (w 0x31c3914ccb8f56 0x2ecc1eb89270fca 0x33343f24ccf8176 0xd8c27b8343069e) (w 0x15ca666c7e909f6 0x10ac2178ccd195a 0x245442b847d08fe 0x1f9c4b987f30fea)) (q (w 0x244446681a90f56 0x17fc300860711b2 0x1f9c4b9848d1122 0x14b466587930f56) (w 0x18044888cb69123 0x13d448382e709f6 0x1fd44488a0b1956 0x6a43d587e712e6))) (q (q (w 0xada173cccb0f26 0x17fc15f895d157a 0x2e8c4838cbf12ca 0x1f9c4b9814310ae) (w 0x332c3c981a90f56 0x1fd43f887f3188e 0x3322448c2e70922 0x244446688af18c2)) (q (w 0x180430385e312ba 0x1de44838cbf0bfe 0x25cc3f9815d02da 0x1e4c0d487ab0fce) (w 0x2af63fa82e71996 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(8,846849518089030855946956030024),(14,13423141001),(23,703177750375228977241928114187),(24,2028404384167864260245419238465542),(33,673463562802440916150167601159),(36,927828394320977935),(42,193138595101796550231355113478),(58,62871780364736984255660168),(62,1094503917570736158),(88,1425454),(115,12618090910408166268950),(122,66498447071048940483936400),(161,14362107990),(166,14905419600110310195234),(178,10847144907794660253702),(186,1282437145588709876344517400990511179273355296),(193,16617053857906804222971016431100248073),(195,100067437764751),(198,128104850071694),(200,70730646931632093518160014),(206,837765196256469035),(208,10994736874783114616842),(223,212523165492200682788326650029407069528578917757329434),(227,560806112327559904653583697038207839625245),(228,128452353101016640017219596),(231,127008761045161),(252,792729752825061391),(263,247603725700719154157431570448),(274,1801471740409708595),(275,1378164161762459699),(276,1378164162030895155),(288,34458075464566542386429992),(292,11584825526706122367002),(293,114859759342597481028821024),(305,14564114486),(307,12618090910408166268998),(326,11806208973589042167833),(331,2028399433919380983149711151349784),(332,36269877760486248263516184),(333,1515702),(334,11806208971939372072977),(368,309521584070535900715809177632),(371,8966176083394763079728),(383,1715924790516842528),(384,14794739153262386675778),(394,12027736546106405347334),(397,119861063303371),(400,36574286084320138514137113),(413,4464634531228745654297),(415,127007620407462),(419,12175328513094859710474),(420,936862535235526815),(428,10847144907794660253719),(437,1292586425544015904),(439,1026942225639629000),(443,1058466322915647630),(469,26599578080260235488075790),(476,37783211944482009621430304),(479,1522266157846528083),(480,34458075595187426402336840),(481,1522279352254496851),(482,133605428519069),(498,29319845736440270149992480),(512,1666430276136091730),(518,8412692696942356586638),(519,27506309415048039130251290),(527,963870386419318807),(538,8670987648019868508330),(564,2028478672963555933725056765018140),(566,1026942225773822109),(568,14832844956),(569,1094495120471548054),(572,916177787583101432530488442964),(577,299616551934913576221182001177),(579,194620672491619),(580,103366643851418),(581,1621353595046060072),(583,15705358563),(584,16242229475),(585,16242262243),(599,37782510927659966457446429),(606,128106460790951),(616,1621353597059530792),(619,128108541313192),(624,69293514628534381390676508779802746962),(626,103366643851421),(627,1035927981598785678),(629,8670987648019868377263),(641,1639370194860736556),(644,1044948926762188973),(645,130307833036972),(652,1819512530419695662),(656,128108541165735),(682,297140974714950986839901093940),(683,13724936101522781667380),(685,16443408564),(698,1751936541212622854),(699,13651153631026661179442),(700,1769950939722104838),(701,1787965338231586822),(702,14315123789751604543522),(703,282280554242613596177798856738),(704,1823994135250550790),(705,1842008533760032774),(706,15089887040847405711394),(707,3449143),(708,1932097572630560800),(709,3547451),(710,37782916774058281973399612),(713,837701420219359255),(714,3481873),(717,3350805),(720,3449113),(721,3514649),(722,3547417),(724,29319845722898681519357974),(725,3416349),(726,3514653),(727,3547421),(728,3383583),(732,3514655),(733,1094498966547349654),(734,8707921672960638042284),(735,14647165183078376472610),(736,14794739135668052885538),(737,14499591248083033849922),(738,571996610354707156645482569814),(739,16309330098),(740,3186983),(742,2150183021712667094620374800023562),(744,3350827),(745,1765469334891249710),(746,3383599),(747,14020088509751536091179),(748,262473514573395310948597170186),(749,3186995),(751,1382641371768242182),(752,1012731674096779702034655354928),(753,3383607),(755,1896046233139855382),(757,3547447),(758,114852565094406981989916701),(759,3383611),(760,3416379),(764,1062978719844098255),(766,123617129618052973334986786),(772,3547457),(773,3187043),(774,247613398103517356855681695750),(775,3187015),(776,14647165200672710262850),(777,3252579),(778,14942313105852063088706),(779,15052993570294320398402),(780,29319845722916825407619104),(782,1414215499172503594),(783,2711851),(784,3383631),(785,3481935),(788,3187027),(790,3318099),(792,12987052816778589241376),(794,12214255646),(795,3514711),(797,2842945),(798,2842911),(800,3514715),(802,1044962122311065775),(803,16443482301),(807,113808983597127),(808,3579064710499651502097),(810,3579060201952221806617),(811,129207314800733),(814,3383655),(815,117659421990998),(816,127008023109787),(817,11585118278274758623261),(820,3383659),(822,12215115830),(824,1418702609883955260),(825,11806208973589243494429),(826,2454431560583041301546289728946210),(827,126457998663854),(828,1053945129088696474),(829,13688047119174080364604),(830,3416435),(831,3449203),(835,36574286156395326617550880),(838,1040450275608510671),(839,133605830852786),(842,963220717485135060304172531784),(843,1896081970556502072),(845,29319698112935438443741216),(846,86441553801710807428620317),(851,1711502556964552764),(856,940929335145896711482962829362),(880,64681995898348245719982140),(907,819690870134980633),(923,503637179181652529255754080857739783372866),(937,133605831172283),(938,309521584070535900715876286496),(941,133603280773274),(944,100616052662426),(945,27808651550416138681237526),(946,1040428282691272873),(947,101167352037427),(948,16926990841650492131713038),(1054,1094495120404390089),(1055,10551947455322220896270),(1056,113813011112078),(1057,2629919),(1058,1445673074652561430),(1059,15435874393),(1060,11437373169657520209951),(1061,1292568831210160160),(1062,10551947470165694996502),(1063,103366643826839),(1064,70730683825120790760251596),(1065,1292568830941724704),(1066,3449209),(1067,581896503633272400235494875222),(1068,837722313356206107),(1069,1094503917638443206),(1070,284755528881373903497283764246),(1071,3088737),(1072,37783211944479808718897181),(1073,36574286124865180886564896),(1074,12986944725439260139551),(1075,2892063),(1076,3088695),(1077,13873054991864581070873),(1078,2892091),(1079,36574286084320138245832736),(1080,8486326530506415726742),(1081,14362288217),(1082,1058466873409683663),(1083,100617260548153),(1084,1094495670428688586),(1085,8523422700980246069390),(1086,8412692695292820635790),(1087,1053908840372248633),(1088,8966158066798841749654),(1089,1855536378696826912),(1090,1035945575932575886),(1091,3547423),(1092,120960977617053),(1093,15975290227836303171598),(1094,129758144512043),(1095,1058448728514674830),(1096,71032767688053059605938224),(1097,129204361732238),(1098,1094478076094898346),(1099,87971601817742),(1100,86441553801713007995387935),(1101,10738720910),(1102,133603280773279),(1103,34760011924705551143452694),(1104,120960977617055),(1105,10551947470165694996494),(1106,86441775180659589822799886),(1107,1040440377856114857),(1108,10604380193),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1112,69823878784448976383066262),(1113,729175),(1114,11806479192865622130736),(1115,16443408569),(1116,10551974489564368805902),(1117,2629947),(1118,309514328670813196232205615135),(1119,7490080713748104462364),(1120,19647258394216945615552526),(1121,5829873757557927419934),(1122,128655074910262),(1123,932341340871843994),(1124,94908794393544593559216170),(1125,1753177),(1126,3514721),(1127,2892097),(1128,73450914529234535154409520),(1129,29319845686869884500394006),(1130,3121473),(1131,309521584070553915114385702944),(1132,3383643),(1133,37783211921949165929889821),(1134,2842939),(1135,2580767),(1136,86322065391674),(1137,37783211917454912755327005),(1138,1053941280395296874),(1139,1040449725382910154),(1140,716150962276384814),(1141,36574286156372784414244886),(1142,36574286084320138514333728),(1143,2629943),(1144,19647073926779507122053142),(1145,1414228693312036890),(1146,2810167),(1147,1292563883072208918),(1148,3449175),(1149,2810143),(1150,26599578080272879938953242),(1151,3383639),(1152,3088727),(1153,2547999),(1154,10588822941716789379103),(1155,117659958689849),(1156,1040432131183337622),(1157,8634121175972521050284),(1158,117659958714422),(1159,2892119),(1160,3416445),(1161,12214599737),(1162,126458200178774),(1163,932341891634380959),(1164,963869287847886934),(1165,14315123807345938333762),(1166,98967590600828),(1167,747680009636225049),(1168,29319845722916825407553568),(1169,120411020517526),(1170,1062978718233223343),(1171,932341340804694166),(1172,15704899608),(1173,1094504467595583658),(1174,3416411),(1175,2842967),(1176,1094503917571162290),(1177,127006881996969),(1178,113813011112134),(1179,1044962120432017583),(1180,1040432130981970062),(1181,126457662914590),(1182,128656686170142),(1183,85766269542459),(1184,1418702609883824188),(1185,1053928081825734717),(1186,13824950319),(1187,13825851456),(1188,19647110820264355939139598),(1189,981870487116439579),(1190,16309330130),(1191,1053944579131490446),(1192,15704260655),(1193,15704899680),(1194,14631010397),(1195,129206173802669),(1196,544759813427198308464242081834),(1197,8634058125027915120782),(1198,3383667),(1199,3039553),(1200,1053962723422486682),(1201,8080642281020750913695),(1202,37783211921949166198521888),(1203,3039543),(1204,1670866251771428902),(1205,37783211994024354570240032),(1206,102816753819802),(1207,37783396497499936803749944),(1208,19647258443769736931311642),(1209,963823652343128097),(1210,16616688732438838669006218255830958086),(1211,247607957051759260403119505414),(1212,1693481561117065272),(1213,13872496542212319518776),(1214,13872496542762679066649),(1215,86869271273502),(1216,1697920838911410258),(1217,1400686012351053880),(1218,66526896463929),(1219,128649974456375),(1220,4464548965583463874585),(1221,4464580488031405129753),(1222,128655344148651),(1223,963836846482661433),(1224,121510196510876),(1225,4362543159),(1226,1445688469694529562),(1227,571996609764109550677930729494),(1228,990912328639144095),(1229,125358554357967),(1230,87421510336535),(1231,3121467),(1232,14020088509751603503133),(1233,11806461178466844147744),(1234,1589837195895308344),(1235,96216797241383),(1236,1058448728581857422),(1237,927808048926761015),(1238,711635265403674654),(1239,13651108582383788974135),(1240,120410953302203),(1241,1053962723153674399),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1246,113812943978638),(1247,14905428604010761609222),(1248,927808051544481870),(1249,87421577265242),(1250,1058466323049865370),(1251,1693481561116835896),(1252,1040455769877454919),(1253,1396207697464320022),(1254,35188197744665),(1255,1058448728716075162),(1256,1035946125889749142),(1257,16443187368),(1258,1094495120404332698),(1259,1044962121573064870),(1260,8412710711340798935190),(1261,936862535503962271),(1262,118211393175753),(1263,118211594494102),(1264,120410617782426),(1265,133603213525146),(1266,120410952949902),(1267,32039412254177977467789318),(1268,819718358395478067),(1269,1515693),(1270,13872496542762007986201),(1271,113643639274792352479641625),(1272,102815746965555),(1273,932356186829086879),(1274,1035928531555958934),(1275,1035928531287408799),(1276,133605831123122),(1277,1094477526070509718),(1278,1094477526070542490),(1279,52780249374743),(1280,941365585442832528),(1281,1094498968963555482),(1282,1058466322915647686),(1283,1585381974309797920),(1284,10551929440923711389721),(1285,133605830910135),(1286,133056142303399),(1287,27808651491856696322809878),(1288,309504657042854804172140847118),(1289,1292566082363932698),(1290,16926990841650492131688462),(1291,11806479192865420607517),(1292,986391685037965471),(1293,71032767710572707816292511),(1294,29319698144468883111936022),(1295,134702725243050),(1296,29319698112917294823981078),(1297,29319698112917294823981070),(1298,133605831155925),(1299,10551803340134145040406),(1300,8412701696994047139994),(1301,8296213655892576140887563882840074),(1302,68916704768358342830153928),(1303,1040449725517127830),(1304,12765709902292852490266),(1305,52782396858391),(1306,1562802403186245664),(1307,29319845736440270149648410),(1308,123617277192009961460531234),(1309,128656686366774),(1310,936862535235395729),(1311,1099011914909311159),(1312,986376289995956366),(1313,12765561280205473407007),(1314,113261911916591),(1315,1292563883072307222),(1316,26599578134303431016497166),(1317,133048558100567),(1318,127008761110697),(1319,12987052816778052313120),(1320,127008761258150),(1321,29319845722928921511723030),(1322,309514329630174497402702397472),(1323,29319845722916825340444701),(1324,113813011087441),(1325,133605160050871),(1326,1040449725315334227),(1327,11806208971389683367961),(1328,1589839395724034140),(1329,309517654212968340240143351840),(1330,118761685926067),(1331,1044962121573015718),(1332,14564360391),(1333,1697892797673570336),(1334,36573843362462369485094944),(1335,7895593817100469534752),(1336,29319845686869884500393998),(1337,133605831114962),(1338,8966176092744169717970),(1339,122407096840658888262115334),(1340,10551929453568162258970),(1341,113812742193227),(1342,2515308503280075497729613917339700),(1343,16443408573),(1344,116010826260658),(1345,1044962122311065769),(1346,8560329705974331457736),(1347,32040297801471359153422342),(1348,73450582312183786861117594),(1349,134156727500883),(1350,968390482211700886),(1351,8966144560948835467414),(1352,4612122915974116933661),(1353,8707921672962785788108),(1354,133605361270938),(1355,1094504467595583690),(1356,127000640020519),(1357,133603012305055),(1358,100615380738099),(1359,1777869),(1360,37783396492986990186684445),(1361,299616249518986732073845473305),(1362,309521584070549411513952895005),(1363,12618009843415447429145),(1364,13318999627365622546498),(1365,36573216146123571549315086),(1366,269902968788159846498022473772),(1367,269902968788159846498022473789),(1368,1765468785135386664),(1369,259998239548003133278107533346),(1370,13651113095330674655303),(1371,1666447868389384290),(1372,1094495670428696791),(1373,32947139645564276338409478),(1374,71032915261988056559435824),(1375,1878069771875745852),(1376,1801502529151467603),(1377,120410079993883),(1378,10552235715936553009183),(1379,118761685434451),(1380,1094498966815842487),(1381,3039579),(1382,19647258443765338347929626),(1383,12986944727638820380743),(1384,846853145309220565352855535686),(1385,113652309244507546731610184),(1386,1666456664415027250),(1387,1094503914618085530),(1388,129207382008015),(1389,11806353092076122865689),(1390,14497276102),(1391,932346290217803935),(1392,1783485382936592428),(1393,127008761372873),(1394,1094503917571096746),(1395,777500098112323837167787278395),(1396,114852565094406981989965883),(1397,1094503917571203273),(1398,96218408689806),(1399,1540347076943732806),(1400,128657021952174),(1401,129207784661197),(1402,16376553698),(1403,1094477526137757862),(1404,14020088505352482938909),(1405,94907170881870340119027738),(1406,8966095019153575829682),(1407,8966081443475185213500),(1408,1441253589946695712),(1409,1589839395187032124),(1410,37782916796570231252451357),(1411,1094503367748239538),(1412,129207784562893),(1413,14765744330),(1414,11806479192865622130720),(1415,11806479192865622065184),(1416,12617998506),(1417,3579060207452397232153),(1418,102816619479190),(1419,118210050842790),(1420,1558357077607989274),(1421,126456051449903),(1422,103915862720668),(1423,10551785325185745502233),(1424,8412701700842472407194),(1425,1094478076094898330),(1426,1396214294534086694),(1427,1058448728716075159),(1428,932332544577454225),(1429,1044962122311327951),(1430,113812742217870),(1431,126456051654710),(1432,1058466323519676623),(1433,126457663111222),(1434,1058470170803519662),(1435,9003105598140983894171),(1436,1103511116020621519),(1437,1058472916629209118),(1438,128655074705455),(1439,127008090284239),(1440,111832427540413526741770338),(1441,1040449725517127863),(1442,14020088512500852293692),(1443,36573843403009611417452576),(1444,8117553796209854595130),(1445,117659958239255),(1446,93696068076206599713513494),(1447,10551929453568162258958),(1448,1022601344229814078840305811543),(1449,113808983597131),(1450,819723859510845494),(1451,122105197422654854925770786),(1452,37783211921949166131413024),(1453,12987070831177367224400),(1454,517249969341432039186687935647780430217282),(1455,133605361270971),(1456,123615100291544634567647238),(1457,11806479223652350337056),(1458,1058460275534569670),(1459,133605160050838),(1460,117269494144196338226946082),(1461,37781330205425513064038426),(1462,986403780672577695),(1463,102816485294234),(1464,819754099772031030),(1465,13651153631026661310546),(1466,8412701699742960402574),(1467,8634058125027579388063),(1468,96218677125262),(1469,1058449279075868826),(1470,1094503917571219669),(1471,282283275875256750932985536561),(1472,96218878656654),(1473,1035948325248549014),(1474,124807925784691),(1475,1094498968963571890),(1476,1040432681274695830),(1477,1040455772025569454),(1478,20106703344301109676547727708534161414),(1479,11806208973588706598929),(1480,118210050654367),(1481,1040455773166624934),(1482,8523413693780991590574),(1483,111829918476942290041921591),(1484,129206173147179),(1485,129204025663563),(1486,11437499272096421175334),(1487,125908511481958),(1488,128107534688406),(1490,8523422703179806228630),(1491,121510465020054),(1492,96718677547955175890878481),(1493,120410684514446),(1494,8523413689382676512911),(1495,101167352037527),(1496,12349530278),(1497,16376553623),(1498,8486466158039661928607),(1499,74051170959814380025741344),(1500,711616573571579927),(1501,12617969311018801094687),(1502,702630267789516861),(1503,569488992394374353920775962668),(1504,7600896314770914394139),(1505,12987070831177165439005),(1506,129207784284330),(1507,26296202859679909463449614),(1508,927828388952268815),(1509,1346612574749278214),(1510,986391134678106271),(1511,810742502202261534),(1512,8412557569709665771688),(1513,6899893027719043416128),(1514,98967590600768),(1515,133605830893746),(1516,36574286124867380446691360),(1517,1040455773099507878),(1518,1094503917571063974),(1519,1094503917638443174),(1520,102816753819818),(1521,134156727582907),(1522,101716571013289),(1523,127008760971335),(1524,842269349196808334),(1525,85768417288283),(1526,87421577068602),(1527,85768417255452),(1528,119853277724761),(1529,118208238706845),(1530,1094501167718318230),(1531,309521584070576447957808644128),(1532,37782510941183411468107802),(1533,116011027480730),(1534,7600842272125008134288),(1535,119857237205085),(1536,1089984367642452046),(1537,120410617364573),(1538,103366643630231),(1539,1058470170803527855),(1540,7708172377343631389729685710012442),(1541,1040457423172321486),(1542,127008962691278),(1543,1414224295198343194),(1544,120410080772283),(1545,115459191160925),(1546,129207784300717),(1547,711635268088307742),(1548,959381633421082768),(1549,1053944579802652841),(1550,8966144564796388343986),(1551,96768768688143),(1552,711622071800832030),(1553,1026937277300441233),(1554,990912328639144093),(1555,8043492053604476100638),(1556,711654509541335070),(1557,1094503917571219657),(1558,1103511113872875695),(1559,8670996655768945770638),(1560,927820696397815889),(1561,119860794867915),(1562,129207985979598),(1563,1035946125621092502),(1564,851281496925184150),(1565,100616052662429),(1566,133602945056927),(1567,4219253764885110406635521900691482),(1568,702614872478982169),(1569,1040432130981437511),(1570,98967590600824),(1571,1089988765688963158),(1572,129205234262191),(1573,7600851288121161269392),(1574,1058442681200779430),(1575,130307833028780),(1576,711635267551420446),(1577,1089970077414260853),(1578,124806650757288),(1579,8412557571359201657000),(1580,981870489063325789),(1581,8929206002164486258781),(1582,1099011914909573335),(1583,102816283967639),(1585,103367622207080622914215958),(1586,118209849516210),(1587,1040432681274720431),(1588,120406858768467),(1589,69823878640316744065187990),(1590,1040418382992457758),(1591,8523364137141049614495),(1592,11437499272096421175318),(1593,8375664084311025746090),(1594,9003105611335123484846),(1595,927840490828922958),(1596,15705358383),(1597,981870484633411611),(1598,3039519),(1599,96768767647783),(1600,12987052816778924785689),(1601,79171347030045),(1602,711654509138894875),(1603,6862891406993494630427),(1604,963872585442344983),(1605,98967590600800),(1606,1035926881885814886),(1607,11437373169657520111647),(1608,52780920479775),(1609,133605428519099),(1610,11806208974138932191257),(1611,129207784317098),(1612,777516413555760094553181634604),(1613,134156727550135),(1614,6442721311),(1615,15705161775),(1616,1099011913835569335),(1617,14497276083),(1618,96218677239953),(1619,46528578015425499835378633176240037896),(1620,932341340871843990),(1621,71032287897021671740547133),(1622,1058463571920994365),(1623,788217906391629969),(1624,11806461196059701379097),(1625,122408351372412926619615298),(1626,8966081458869086429270),(1628,96721961320622768662257724),(1629,73450766901223912515485753),(1630,102816753729704),(1631,792346307286115673470891655216),(1632,128655344214187),(1633,64684431233375687139663933),(1634,123315045737123898500644930),(1635,2535548817784198423396313034997766),(1636,7708231831411107351185989585829920),(1637,1058463565948084272),(1639,4949509646835417085979832470691867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539022,get4 s2539022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c35e83a114dd 0x22443e88abd03f6 0x1eac3f389730922 0xb9c66587930352) (w 0x224655f86008d7b 0x32ac27a82ed09f6 0x6a41738c470d7a 0x1f9c4b98ccb0f26)) (q (w 0xb9e3f987ab0fea 0x123435ec5150fd9 0x1f42537c2e70eba 0x29bc4684abd8a2e) (w 0xb9c35e875c91a3 0xc3411e89f8957f 0x5440b74ba394a2 0x574134821d0d1e))) (q (q (w 0x1fac5848a0b1746 0x17fc2f1877905ce 0x1e4c5058907197e 0x1f9c3d58a6f11a2) (w 0x1d7455e8abf0fea 0x2334664416f85ce 0x1804303895d1222 0x330c4b248d18bfe)) (q (w 0x1f9c3d589730fea 0x215c3f987ab131e 0x140a537c7f50fce 0x11fc2b6866f06c6) (w 0x182446686990bc2 0x1fd4341868112ba 0x1f9c3d5897309b2 0x14d410e8a6e8bc3)))) (q (q (q (w 0x215c46b82d30bc2 0x1e4c4b985170fa2 0x5bc3f88c471996 0x1f9c0a182e70eba) (w 0x5be3f987ab0fea 0xb9e3f7850d0fd9 0x333c15645e182de 0x15cc2a384df0a86)) (q (w 0xb1c3f38cb50ae2 0x1ac2537c7f50f56 0x1f9c5378cb5043a 0x17bc48887ab0fea) (w 0x25cc58785ff0c02 0x1eac0b787ef0fce 0x2daa358c7930fea 0xedc26f84490176))) (q (q (w 0x1154299856f0fca 0x235c4ae8911089e 0x1fc462385ff0c02 0x1f444b986b1161e) (w 0xb1c288850f0eba 0x1eac3f381430f26 0x1fd40b787ef0fe6 0x10ec1eb87e48d63)) (q (w 0x13f426e83c10a86 0x15cc215842f0a8e 0x32d466189210ae2 0x25cc3fa87f30fd2) (w 0x8f429687e70f56 0x17fc30088d91222 0x1eac3f38cbb197e 0x1ac43fa816f0fde))))) (q (q (q (q (w 0x5bc3f7865f0bc2 0x5bc28687ee8783 0x11544da87e48bc3 0x1fd466188d7089e) (w 0x1f9c3d589730fe6 0x14cc29a83b7043a 0x311c3f886b10286 0x2eba1e0c3c10fe6)) (q (w 0x241c358cb8902da 0x1a0c3048cbf04fa 0x1f9c3d587f50782 0x1d9a1e0c5e10fda) (w 0x197a2f0c16d04fa 0x5be0b787ef0782 0x1f9c3fa82c715fd 0x23421e0c7930f56))) (q (q (w 0x32e43fa87ab058e 0x1fd416387f30fde 0x197e3d587e712e6 0x115426f88c90fc9) (w 0x15c42b783b7089e 0x17bc4ae89110a66 0x1f9c0a185ff0c02 0x1fc43fa87ab058e)) (q (w 0x197c65c87f3188e 0x1f9c3fa82c70fe6 0xf063c983c10f56 0x2454246875309d5) (w 0x197c42b86e08cbf 0xf043f987f50fde 0xe9a32fc7e70f56 0x18442c28627041a)))) (q (q (q (w 0x70427e842f0c2e 0x11fc23e85530aa2 0x180448889650ae6 0x32d41758607119a) (w 0x143428787ed1976 0x1d0c3f487c10cbe 0x25cc0b787f30fea 0x13f63f387ab0782)) (q (w 0x2e2c11e83191839 0x1f442468a0b1612 0x145428b87ef0fda 0x197e3f5875d0a22) (w 0x1eac3fa823d1985 0x13f61e0865f09fa 0x13f43f788d11971 0x1fcc3d587e712e6))) (q (q (w 0x14d44b487788cbf 0x794661821d046e 0x1fc43f98c470286 0xf043fa82e509fa) (w 0x1fbc32f8cad0eba 0x1cda0b7c7ab02de 0x10bc22a846312ba 0x1d544b285ff0856)) (q (w 0x1fa43e0898f05d6 0x1f9c3d589730286 0x13f43f887f3188e 0x17143ae41438fea) (w 0x1c0c28685110fda 0x124c0a182bf05aa 0xf0427e816f09b2 0x22f20a1c7ab0fea)))))) (q (q (q (q (q (w 0x2f9465e416f843a 0x13f6278844c8783 0x2b822e2c0c30ae9 0xd2c27b45bf8b7e) (w 0xefc29c465f8a0a 0x14141a684f6877f 0x24444968c088a0b 0x1cde01e81fe8dc3)) (q (w 0x15d23a9c15d115d 0xcac306475d813e 0xd9400f83eb0012 0x3fc23e847f0ae2) (w 0x1a6407680eb0202 0x17bc2d685b9119a 0x2f423382ab0bee 0x1154469401f859a))) (q (q (w 0x17242be40eb818e 0xd9660f88a281db 0x16b62ff85ef1375 0x9a22e4c5f11375) (w 0x121a0afc28902be 0x14d23b3c57d0c16 0x19640a684870a9a 0x13c02585808ef3)) (q (w 0x115406386e08fd7 0x13da42bc0c711e6 0x75427b48c9834a 0xec461148d18396) (w 0x90612082a891af 0x2a0a03bc03500ed 0x96413948f38326 0x59c5d8490784aa)))) (q (q (q (w 0x1c3c2a4871292d3 0x20c428787de92e7 0x29be14386f8931f 0x200a2efc5df0451) (w 0x158a541c83b08aa 0x15a634482eb0ad2 0x14da4d1c2091345 0x7341714abd877a)) (q (w 0x33255fc2b9057a 0x15ca066c57b0b4e 0x9fc5ab861506c6 0xbc417a840a95c3) (w 0x2e8e0ff80b095ff 0x80c01e815d03c6 0x177e0a085de83c7 0x29e25d7c20d05dd))) (q (q (w 0x15c2523c0a3148e 0x1144604c0988aa 0x307e16a8700983b 0x145c41a81a90edd) (w 0x1f449d476f8a1e 0x23fc5dd407d927a 0x311e0ae888e9847 0xc44210839f1439)) (q (w 0x30761048c1c8623 0x15c2630c5170fa9 0x14543ed4cab92aa 0x2fc2d44cad8a2e) (w 0x32d621286da8b53 0x120422a83a10fa5 0x8440fe4cb788fa 0x1c5c36b4cb98346))))) (q (q (q (q (w 0x273436d47179326 0x2d2c5dc49cd9326 0x143c3754bb987fa 0x40a65ec6df1977) (w 0x115c1b54cbf80a6 0x15e42ce436b8d3a 0xc3c13340a7814e 0x16a622b85a88b3b)) (q (w 0x56a34ec94d103d 0xa1c359494d903e 0xbb417582090d9a 0x1b3c22a86be9987) (w 0x332e22a87ac9993 0xbb2613cc270e69 0x17c42ff82ad03c2 0x1cb2666c5b30b62))) (q (q (w 0x3043804c6d98da 0x7ac5b54ccf8fa6 0x31c66688a303ce 0x125c2af4cd1858e) (w 0x28c3bd4cd38936 0xd8c5574cd58fca 0x323a557c56d0ae2 0x86403b4cd791de)) (q (w 0x48c66b82ee80ef 0x16d40f285e699b3 0x336e51c8cc48bcf 0x56a66ec4670e1d) (w 0xafc0ed4cdf84ae 0x338e063877099c3 0x33120cec19d1065 0x141c0ed4ce596c2)))) (q (q (q (w 0x32a01ac035034e 0x1592065c57b0b4e 0x1c420edc2870846 0xa1c3f0457b94de) (w 0xa1c62245a78eee 0xef429c4a6f96e2 0x11543ff4b718446 0x3242c04ce7906a)) (q (w 0x33a622b86fc8193 0xd1606283450881 0x1cd2675c1cb02b5 0x289a676c7a51146) (w 0x45c1b54cef822e 0x48c08e86da86d7 0x30860918c2099e3 0x1b42679c0990ddd))) (q (q (w 0x30a6614811d022e 0x33d636f84310fc1 0x1aa267bc4310f45 0x33d41d086cd0862) (w 0x1aaa67cc47d08fe 0x320e64186d10262 0x33ee37884311075 0x1c4267bccf70db1)) (q (w 0x119c3f14cfd88ce 0x11546184cff8e02 0x33ea680c48108fa 0x20ea681ccf908aa) (w 0x340c6804cfd99fa 0x340e1a78b349a03 0x2132682c5170e41 0x5d2683c0e711f6))))))) (q (q (q (q (q (q (w 0x1d243e3882b08aa 0x22da684c7fd105e 0x2ce42ad4d0b9672 0x20145f88cb69a1b) (w 0x32de67c8d011992 0x2012676cced1009 0x20e267cc7a5018e 0xe843654cdd99ba)) (q (w 0xc7420b4d018fbe 0x104c53484189a1f 0x344628a872c94d3 0x1ba2689c0bf0f29) (w 0x21343824d158a2a 0x145c6844d17944e 0xb742724d198a2a 0x2ee61328bb889cb))) (q (q (w 0x2a22427c081109d 0x86401a4a898456 0x86612c8c38806b 0x31d2556c4991559) (w 0x12642df4c39847a 0x307608f8c1c8b7f 0x25d200fc117003d 0x123429f41418282)) (q (w 0xd616f803492eb 0x12ba2d4c1170b51 0xc1460c44af825a 0x7460e8815a9833) (w 0x1386496867d09c1 0x1ff263acaff0f81 0x1e5a68dc70b0182 0x1c1a3c9c7930846)))) (q (q (q (w 0x41124aa19542 0x20d4286882e844b 0x20c4286882a9a3b 0x202c28987d49a3f) (w 0x348e28987e29a43 0x15cc2b7846712e5 0x15cc2278b0a9a4b 0x204c21187f49a4f)) (q (w 0x34a622a847c8feb 0x34ae3cf850d0f39 0x34b6385850d0e19 0x34be3fe850d0ffd) (w 0x2d1e3d18b470f2d 0x1c1a698c0450d91 0x11543fe41138226 0x34d65f787069a67))) (q (q (w 0xb3469bc0bd0555 0x2b1e20d8ac69a73 0x1f6a2f6c45d0bd9 0x348c4174d3b8a1e) (w 0x31142118c8a9a47 0x113c43a4d3d9232 0x1e8a6a0c3b71a7f 0x5744a74d438f26)) (q (w 0x351e11b8c649a8b 0x1a5a6a4c23b18c9 0x2bf234bc5b50956 0x2bf61ea8a5b0476) (w 0x1c726a5c0ad1245 0x1ada6a6ccf11842 0x4cc36c4d4f8262 0x2a243474d518f1a))))) (q (q (q (q (w 0x21c44fd4a89891e 0x5440b84d538472 0x5c66858d0d04ee 0x27d213bc1370ec1) (w 0x1862685c237015a 0x9f40678bff127e 0x2bc02e8adf021e 0x115417f8c088c33)) (q (w 0x3556044827a9a1b 0x21c611b88711629 0x4ea6abc4310db5 0x35437e4d5980ae) (w 0x356e06d871d022e 0x11226aec2370571 0x113c5294d5f8cee 0x294e226844b076e))) (q (q (w 0x50a6a7cd4f0db5 0x358620d84230826 0x10fc21e83df0bb1 0x176643b88ec87bf) (w 0x6a46b1c2370579 0xe5c3248a069acb 0x103c220830f11b2 0x1eb2207c8850686)) (q (w 0x48c3794a0799d2 0x48c3904ce9825a 0x4cc3684d678f52 0x3546144d69825a) (w 0x2bee2c58afa9ad7 0x195650486970ca9 0x159400480271719 0x2154452884d087e)))) (q (q (q (w 0xb0c160888711b2 0x262432986490c9a 0x1a5e14a80c708fa 0xabc2208531096d) (w 0xe5c0cb8343061e 0x78c1cd81fd072a 0x233417784810406 0x18242c588d90cba)) (q (w 0x159434986890d22 0x169465344b7807a 0x120443186530a9a 0x160c01f801b074e) (w 0x185c313858f0b32 0x133430885c30602 0x213400484b7099e 0x114c14a80c7114a))) (q (q (w 0x357200dc69708a2 0x2a449343a7857e 0x59c12d829e896f 0xf546a4827b0116) (w 0x1eda12dc0ad0476 0x31e405845318a1a 0x184628a875e8b1f 0x1ed2313c50d0e5d)) (q (w 0xa5437145318a62 0x1fb42118d088cbb 0x342c28a85170a22 0x3564087475f8162) (w 0x12c44144b8d8212 0x257427082670a66 0x11f4324864b11fe 0x347c22a8549077a)))))) (q (q (q (q (q (w 0xb9a684c2e71a3a 0x3594684cd090846 0x11545fb4d598ebe 0x35b668e8d1f17ef) (w 0x2aba1d3c3a705d5 0x138423f88190f92 0x347468f84550a92 0x18043038911119a)) (q (w 0x104c1db8531074e 0x35b420d842b085e 0x35646a3827d015a 0x2a221d3c75f1aca) (w 0x138611c82bd0352 0x34343afc515105d 0x2ecc0a185470846 0x13846a98d0b0162))) (q (q (w 0xe9c11c82b9057e 0x184630887fc874f 0x35946974a89874e 0x1ba21d3c3a71512) (w 0x2eba544c6eb0a1a 0x14343754baf8526 0x1e726acc8470862 0x35c60588d6f8a2a)) (q (w 0x8140f082070481 0x162c1638b0f05d6 0x194c40a87b50c12 0x35ce22a847d0a2a) (w 0x35d63ce85130f21 0x34626bbc5130dbd 0xb1c6864d198846 0x35ee41785491af3)))) (q (q (q (w 0x14543da879d1056 0x19dc6b04d7d8162 0x34640a18d7d015a 0x163c26c83a70162) (w 0x1e746b9882e8cef 0x108c05882650a2a 0x19dc1d381430a5a 0x157a33bc67715fa)) (q (w 0x23fc42a82670956 0x115423e86490c9a 0x1e743d087a50a92 0x35e43d44afd8846) (w 0x14ca68cc7e31802 0x1924063895d12fe 0x29626bcc47d146e 0x192422084810686))) (q (q (w 0x228c2d985b1125a 0x309c063840f007a 0xef418784b11af2 0x31c01e840e8963) (w 0x11f422a8c2719da 0x18e447f88870c92 0x346425b84b104ce 0x19dc57e84230a26)) (q (w 0x29661d38143077a 0x108c52c8d7b0f69 0x29661d3814315fa 0x290c2b9835f13cd) (w 0x244442680a11146 0x192c398888711b2 0x11f425b86530c92 0x144c22a82c70fbe))))) (q (q (q (q (w 0x1ee4415874d1072 0x13642118afd14b2 0xe9c33b81431a12 0x129c13e8b4093cf) (w 0x215452cc55f0ac6 0x2d06324864d12ba 0x35e622a854908fa 0x35ee3ce87a10f4a)) (q (w 0x21340048027014d 0x1f3c6768a430d2e 0x15244bf87bd0ea2 0x144c68c84b71682) (w 0x221c05683fd04ca 0x334c32488d90ca6 0x29e23e864d10aa 0x29c3da8ae9105d))) (q (q (w 0x35ec23e864b1222 0x6c37840a7815a 0x6e3e78751104a 0xa541618bbf0ac9) (w 0x110429786f10556 0x1592574c7cf0686 0x15345df85850526 0xb0c10582ec9683)) (q (w 0x1b3c1d286171682 0x2094574839500b6 0x29641cd87cf0ea2 0x21542ff86490902) (w 0x16c42f8892d0cfa 0x31c00d85b30b6a 0x144c68c84b7184e 0x114c22a882f0f7a)))) (q (q (q (w 0x35ec053845108ae 0x262437640a7815a 0x20e4163845514b3 0x2b46bd80a70f72) (w 0x29e1d3867713ce 0x33ec22a854916b1 0x1bb413e84310db6 0x2246328cf70862)) (q (w 0x279c05680a71ac2 0x21ac36c40a7874e 0x2a2c201486b9766 0x2d1c2b184ab0a8e) (w 0x2154435827504fa 0x11f4324864d11fe 0x8ec12d84550286 0x21ae3c6879d0f4a))) (q (q (w 0xf44f3c3431109 0x221c46c88a31486 0x12dc32986490e3a 0x144c22a87a908fa) (w 0x326a545c7b50f7a 0x194c2a386091602 0x1154163847d1a1a 0x1bc414a865495d3)) (q (w 0x1f8c25b8735018e 0x2a2c0a1851315d2 0x19dc05383a710d6 0x1954574882e8cab) (w 0x19dc053886b1516 0x96c0a18423074e 0x7ea053c677014e 0x56a32ac21502ce)))))))) (q (q (q (q (q (q (q (w 0x1d5233bc22d12d2 0x1eb440282c70cba 0x50c21188010f2a 0x2c2435c3a7014e) (w 0x19dc13a4a8b8a2a 0x2b43fd875504fa 0x1e5440282c71002 0x34bc60a8bf10f5a)) (q (w 0x29c248886b0c22 0x12ac2014677874e 0x21542a18565076e 0x17fc301854711fe) (w 0x8ec32e82eb11da 0x50c2118805058e 0x19763ca87fd0f5a 0x19dc32e825b0c21))) (q (q (w 0x1d5a053c3a7014e 0x1ed42988d650a2a 0x1976078813a874f 0x8dc04188770ea9) (w 0xafc1d384491a3e 0x347a1d3c0a71aba 0xe9c22783b90a92 0xe9e68e8d5d057e)) (q (w 0x15241dc844f1abd 0x21ae28a882a8cef 0xafc3af80b10cee 0xe9c6b280b11aba) (w 0x15241dc43a7814e 0x29c6a582e68cef 0x2c061d384230836 0x2c468584230d79)))) (q (q (q (w 0xe9e5808d65074e 0x2c435ec5150f69 0x145c68187da9603 0x2d0605884910a2a) (w 0x163a5a3c2c70ced 0x163e05383a71682 0x106c2118d4b0285 0x13ec227896a9683)) (q (w 0xd3c4b5c4f30896 0x1ed429885130f52 0x1ee46ab87bd0a92 0xa545444b598922) (w 0x347c69582c70eaa 0xe8435a4a899a3a 0x121c4c08ad299db 0xc9465986590cca))) (q (q (w 0x205440b83cd061a 0x15241db8d770f8e 0x300c6ba82c70cee 0xb1c33b8755052a) (w 0x15244b5834f1aea 0x349a192caf309b2 0x112c27d844f05fe 0x144c3ef834f09e6)) (q (w 0xc943d0882b058e 0xbfe5ac8a890922 0x13e40fb80831aa9 0x1f8c1a78b75089a) (w 0xbfc41788270a26 0xbfe5ac84911512 0x163a192c0891501 0x2d0405383a705fe))))) (q (q (q (q (w 0xf5c22442ff814e 0x163e05382ff074f 0x31e43ed834f1529 0xbfc05885150a2e) (w 0xfe445b4827814e 0x25ae11d8a9b0a86 0x260625583870fb5 0x260412d84091229)) (q (w 0x9d403e80930206 0x123c2af88b7069e 0x150c2a2854707f2 0x23fc42a823b12d6) (w 0x194c324864d110e 0x29c226844f08fa 0x20a248ac0a71682 0xf5c48a49819a76))) (q (q (w 0x29c17f858f104e 0xbfe4cd8392814f 0x31922c7c07f0825 0x34bc6b68d0904fa) (w 0x3582413c0a7010a 0x209c48ac07f010e 0x119c37e4827814e 0x24fc4304a818f7a)) (q (w 0x34ac2988d2d0a92 0x38406b8d1f1a3a 0x209e05388271ab2 0x13e420c839103f9) (w 0x13ac03f8087192e 0x2fe2544cd0b0352 0x5d43f64a9b877a 0x1d243e387fd1056)))) (q (q (q (w 0x20125acc5150a2e 0x13ec15f843f1a4a 0x13e427a8b110686 0x24445ac80b10352) (w 0x11f4324864b11b2 0x136405d80d517fe 0xf441f4b598922 0x71c0d481fd0b62)) (q (w 0x2a9439180b10406 0x1fa438180db0a2a 0x1fb43f887430f82 0x10bc3f280d50f56) (w 0x2a245ac87f50846 0x3840538491104e 0x2dfc57c41c7814e 0x29545b18a170cc6))) (q (q (w 0x1ee440e88390e1e 0xef4304858b1222 0x11f451b86530c96 0x2a6c3de474397fe) (w 0x6d445547e58f72 0xbac15582ad0526 0x154c32986090b16 0x343423e86770936)) (q (w 0x1fa652a82c708aa 0x100c01e888b0c71 0xef468c84b1081e 0x20bc41c87350a26) (w 0x1d0c06787e50fd2 0x103e0a180bb15fa 0x1e542a482c70bb1 0x12c63d68801100a)))))) (q (q (q (q (q (w 0x1fc0428265081e 0x1ef2207c0a7038e 0x17663da87b91af2 0x1d0e13287e91af5) (w 0x159422982c3177d 0x17fc34b8cb10ac6 0x16d42d886f110aa 0x1cd413e80e50036)) (q (w 0x2c430c827501c6 0x1f3c41c87a50a2a 0x1d0c412882f0ea2 0xdec04280bb0bb2) (w 0x21c03f840f13a2 0x1fc25880a7038e 0x24540e380a7010a 0xb3433b401b814e))) (q (q (w 0x1ef437e8a8101c7 0x2182207c78d0f72 0x34fc1dc44b185aa 0x1bec289893f0e02) (w 0x22aa258c4b10e16 0xa4c00f858b0492 0x1d3439887a10ca6 0x2f0c54884af0f96)) (q (w 0x25cc2a9854905aa 0xab200fc4b10936 0x113c0cb847d10da 0x1f8c1a7887509f2) (w 0x20bc3d28513127e 0x37406b840f003e 0x2d0424880bb010e 0x99441381c70036)))) (q (q (q (w 0x144c3ee401b814e 0x1cb200fc9810a1a 0x21c2a241c78c4e 0x6c0538249810a) (w 0x35cc3af440f891e 0x14b413286111ae2 0x1fc43880b11ac2 0x12c600d80a7010e)) (q (w 0x14ac27b838d06a1 0x84c28381a503fa 0xc141848c5509ae 0x150c12e88b702ce) (w 0x21c124827504f6 0x29c258808500fe 0x32b21a8c01b081e 0x21c2a180b102e2))) (q (q (w 0x103c053808500fe 0x14aa0b8c3510036 0x141c43183518736 0xc1462a84d70426) (w 0x9f412e88b702ce 0x9d413d8d610a8e 0x1fc04382490a86 0x6c2078171010a)) (q (w 0x4cc354401b814e 0x4443b040a7826a 0x27da0b8c01b1a9a 0x103e00d8d4d0222) (w 0x33c08680571905 0x2de2258c11100fe 0x12c46a645d980b6 0x6e207801b02e2))))) (q (q (q (q (w 0x5c639581230f65 0x6c41685150ed9 0x12c628987e0881f 0x6c416840f096e) (w 0x186628688328c23 0x189e3f085131059 0x2c6234bc5151059 0x1cae3f98885077a)) (q (w 0x1caa3a1cd650c31 0x16e432088a5007a 0x109414c472b818e 0xbac51b81c102fa) (w 0x1154587824b0ae6 0x1ccc0638123058e 0x1cac30386a31076 0x1fcc1de87430f46))) (q (q (w 0x1844399882d04ca 0x200c41b840f0f76 0x2a7415542998036 0x1cae30385f705d6) (w 0x233421e8ac708f9 0xb1c22a872b0c82 0x1d0c3d180c71076 0x48c4168299015a)) (q (w 0x103c3dd86110e66 0x20b4258801b1006 0x232c57442998036 0x138412d87a31076) (w 0x1ccc09188030532 0x103c00d87bb0c22 0xd3c5908a0484b7 0x103e11c88a68533)))) (q (q (q (w 0x7fc100818f17a1 0x13860568b828963 0x26ea308c3d31369 0x2ee420f47438176) (w 0x1db60498a2e883f 0x1aaa094c1290d51 0x2d9a355c125025e 0x4a436847e58156)) (q (w 0x1fa61eb88a08253 0x209e16a854912c9 0x4a241fc2f7150d 0x27343b941298d56) (w 0x218604b86f08d57 0x1b3a436c0c70879 0xb1c4c44871808e 0x24566b387d49117))) (q (q (w 0x1cbc40681230f6d 0x1edc09986ea9303 0x2a1e145899693ef 0x1f84544c2950dbd) (w 0x325404b88449537 0x1b9409786c0953b 0x143c3db40a7814e 0x2a9628987b4825f)) (q (w 0x1f4a097c12f0f51 0x902574c7ff0a1e 0x2a943d44afd8b16 0x1f4c28987fc954b) (w 0x1f8c28788349633 0x215e2f888569683 0x8741544b598b66 0x48c51a8a4296cf))))))) (q (q (q (q (q (q (w 0x2de64fb880c946b 0x1ebc38381150e4d 0x32443934b7f9852 0x20325c1cd4d0f5e) (w 0x15f25dcc7d50a1e 0x353c3d74bbf851e 0xbba648c0a71807 0x230c39a4d098e2e)) (q (w 0x307e60f87e29187 0x34663c8850f0f3d 0x2f42692c5170161 0x2f4615d82b90466) (w 0x5b469dc0ad04f5 0x239628788e49a7f 0x2c8a6acc23d0cf1 0x35443cb4d5f81aa))) (q (q (w 0x359e06a875a9aa3 0x35b617582bf1621 0x1cca309c6130cd5 0x23c2335c8110246) (w 0x25243904d718406 0x30043f04d738f52 0x1f8428788329803 0x17b44cf86629af3)) (q (w 0xaac4cf8b448bdb 0xe141be8a708cc7 0x4041c0847e870b 0x190c46c88870c92) (w 0x25c21c2c385087e 0x2e2413d827d043a 0x264376497182da 0x29c60fe80b0933f)))) (q (q (q (w 0x107e5a5841f0e31 0x102a6bdc1190755 0xb343ce48fb91f6 0x24b421e4d7d8e16) (w 0x14840fd4d7f8b66 0x3fc4268c868a43 0x36060238102990f 0x2c326c1c8cf0901)) (q (w 0x4026c2c8a31086 0x2e3e05e8b8f1086 0x361e41b84310dd9 0x36261ce845308fd) (w 0x25a26c5c0bd0201 0x4cc3764969831e 0xf761ee860c9b1b 0x28ba306c3e90c19))) (q (q (w 0x360c14e4d8f87a6 0x364613e84ae9b07 0x20026c6cd8d0f71 0x36344074d93818e) (w 0x36560d489b89b1b 0x323a6cbcb3f0fe1 0x28126ccc5b50b0e 0x28e219cc33d0672)) (q (w 0x10a43dd433d82f2 0x366e22a843a940b 0x317a6cec0e70f59 0x256c1cc4d9f846e) (w 0x384041896092b7 0x1eec00d87ae9b43 0x1eea6d2c6b11b47 0x8dc13a4da78036))))) (q (q (q (q (w 0x240648089ec9b53 0x24026d5c5490f79 0x139a480cc630a92 0x11543d74dad8352) (w 0x18cc496843a9b5f 0x36ce0b684c89b63 0x2c26dac5250985 0x18f42204db7842a)) (q (w 0x224e449815a8c7b 0x2c26dcc8df14f1 0x2743b94dbb8402 0x6ec1564dbd8db6) (w 0x1c5c3554dbf838a 0x370632280b08d57 0x370e063863d1145 0x1e526e2c3bd0879))) (q (q (w 0x2a72643cd17190e 0x1ebc3be86e51296 0x371e286880c9a2f 0x320e64180a70f5d) (w 0x2a4e279836d1525 0x372604b811b11e1 0x35b254ec11b1539 0xcdc2604dcb8352)) (q (w 0x26436f4a85950a 0x373e2d387a89b9b 0x37462148099080d 0x6824e3c28b138d) (w 0xb41ae83470c3e 0xaac4368441036e 0x1a042c58641055e 0x6de06385390d06)))) (q (q (q (w 0x2c21a3c11b1411 0x187e14e835d9b96 0x7ea429c8530201 0x6045594dd382e6) (w 0xcde19b831e9567 0xe5a3a9c21d0ea5 0x137421f4187830e 0x36c0304dd58ae6)) (q (w 0xb740ad4dd783fa 0x2e641564dd985be 0x185a5ccc2cd15f2 0x273a6edc41d0842) (w 0x10942404ddd8102 0x6f412689769bbf 0xbbc05a817f0006 0x2efa0bfc103016e))) (q (q (w 0xbb4175820b041a 0xe8c1d2891a837b 0x25de08a8672849b 0xbaa0bfc17f05d5) (w 0x23e46e84845908a 0x36c25dfc3bd0b6a 0x1c326d8c267077a 0x1e326e8c83508ba)) (q (w 0x1c426f0c7a3050e 0x2d3a6f1c7bb022a 0x37963c387311b1a 0x20426f3ccf10f5d) (w 0xd9c2df4de9930a 0x2c44e7880c9bd7 0xaa26f6c5150a1a 0x175e2f889110bae)))))) (q (q (q (q (q (w 0x31c26f7c2150ec9 0x2746f8c40911ea 0x31c44778b0c9be7 0x102c1ed83c29beb) (w 0xa1437643db8812 0x37e61c384089bef 0x5326fdc87b0fe1 0x28c6fd4dfd8582)) (q (w 0x1bb26fdc81f0126 0x25826ffc7311172 0x2102578c0e115e2 0x25c4a44841869e) (w 0x1746f24e01850a 0xa1408d87689c07 0x381e427810e9c0b 0x382605188fb169d))) (q (q (w 0x264622589910899 0x7ec705c21302b5 0x379a115c22b0caa 0x23546044de78236) (w 0x36743d548d585da 0x1c9a706c7b91b3b 0x2ef43d74e0f984e 0x5c60b88808977b)) (q (w 0x1cca708c1a909e9 0x362c39a4e1381fe 0x56a70ac7a50e26 0x10220c4c18912da) (w 0x38662128e17813a 0x231c70dc07f0219 0x5ac58a4e1d80ba 0xe641b683969c3f)))) (q (q (q (w 0x21b42978c0886db 0x24b448882ab10db 0x228c06385b30be2 0xc3c5774e2188aa) (w 0x229c47f8ca115df 0x23b463b85ff0a8e 0xafc16f82dd1962 0x4cc11c801b1abe)) (q (w 0x1b7c14a84af0e02 0x1f843ea87d10846 0x3092711c7a90fc6 0x113c22a87d307a2) (w 0x1c046af82bf1312 0x1ea42188295095e 0x1f8c3f08e230dbe 0x6c3774e238faa))) (q (q (w 0x106c52d88ca9c4b 0x32840b589d29c4f 0x1fc043827b04ea 0x30845db4e298472) (w 0x2bdc5d9827d0db6 0x8e40b68909096e 0x282a5dbcb23057e 0x2edc33c8a0b891a)) (q (w 0x2b420c4bb78472 0x1bba715c31d07aa 0x38947138e29176e 0x9746454bb78dca) (w 0x354c650816b13d6 0x1fc043827b04ea 0x14544054d538472 0x2c46a98d591416))))) (q (q (q (q (w 0xafc08d88ec9417 0x2ecc42787270a8e 0x38ac48488cb0152 0x354e40882950472) (w 0xf026acc07f1bd9 0x16ec13a848f0352 0x282c6a9880b1ab2 0xf065db87af0472)) (q (w 0x2ecc64d818904f5 0xafc47685471417 0x38a44fe8b23039a 0x8e42e38431052a) (w 0x8e45054c9b8266 0x73659189fd039a 0x191c6868c931005 0xafc0e68a0b8a8e))) (q (q (w 0x8e42e38e291646 0x326e0998c9b1076 0x34326a9c5110161 0x22c3d680a91a9a) (w 0x191c1f883fb1926 0xafc2a382610ab6 0x1ef47148b23039a 0x171c71588cb1936)) (q (w 0xfc61e08bb70472 0x732505c2bf1415 0x9d20e6cca1010e 0x357c42787111b22) (w 0x73471382391416 0x4cc41d82390b8e 0xf041f88da70036 0x32720e6ce23176e)))) (q (q (q (w 0x108c23e423999e2 0x74625081d08783 0xfc631c88870209 0x2f12505c3b71845) (w 0x33c13b4bb7834e 0x308e08d8e0084ef 0x2e3a2e6c13f0b99 0x125c5594b8f822a)) (q (w 0xf7617a83dc9567 0x2b821efc49b07bd 0x6a45e24ae185ca 0x8244258100978b) (w 0x764285484b808a 0x326e48b80b08a17 0x1c6264ec42317b1 0x81455949ad935a))) (q (q (w 0x356646783c099e3 0x357e38e872705d6 0x323a6c8c8ef115d 0x80c39b41e383c6) (w 0x37b61458bd88e6f 0x1cd2689cc7b1a25 0x238437d487190e2 0x10e422784670896)) (q (w 0x81c12585c091c3 0x30a408986e48b83 0x30a605f83848227 0x22924d2c9a51a51) (w 0x1b7a452c2c716b2 0x3dc5bf4b59812e 0x25c3bd40f78222 0x25f43c54e018dc6))))))))) (q (q (q (q (q (q (q (q (w 0x388e409883b0de2 0x389636c82950f45 0x2c2713c43117b1 0x31c3c84cb99972) (w 0x17da714c7210fa6 0x15122c4c2af0b12 0x1eea716c3d5047a 0x26b4399466b8cd6)) (q (w 0x37866f087709c5f 0x2c32718c3f50ab5 0x9f40b74e33850e 0x1b6a0b7c1971a76) (w 0x11543f14e35812e 0x1bec16a87a49c6f 0x38dc3e94e39927e 0x382e10a8e0a9c6f))) (q (q (w 0x16fa531c2c714c5 0x38ac6d341c5838a 0x74427c4e3b8d56 0x14443db41d189e6) (w 0x2c405589269c7b 0xd5621c83549c7f 0xe641878cb50811 0x11fc32488ff06aa)) (q (w 0x444058805d08aa 0x9b21aac7ab0126 0x1aac2358c251a8a 0xedc05487730276) (w 0x19242f588ff080e 0x1eb465a84810ca6 0xea471f87ab06aa 0x249c049899b075e)))) (q (q (q (w 0x2c402e839b0f66 0x11221aac11109b2 0x2f0a65ac0d308d6 0x1eac2128e19121e) (w 0xd541a4830f13ca 0x1740ee81110f7a 0xd5465a86fc86ab 0x1ebc36d87b701ba)) (q (w 0xc644de4355879a 0xd544f0830d0a62 0x231c4e284b70ee6 0xd5602e87b301ba) (w 0xd561aa805d1755 0x2e2a25bc2651b79 0x28bc18e83b715aa 0x31c42ae87ba937b))) (q (q (w 0xef455e84b7080e 0x19fc2c385f70c6e 0x1e3411182af0be6 0x24c3558c70896f) (w 0x19fc25b87ab137a 0x251c2f987b50b0e 0x9943d682af0a2a 0x12de058878d0446)) (q (w 0x1eec1de85770f79 0x30ea4dec78d0446 0x4ac37e88a90222 0x32a4f2c7af0d6e) (w 0x29401589bd0542 0x383421d843d0ee6 0x23fc46c895d13ca 0x11ec09581210c92))))) (q (q (q (q (w 0x14b41cd83af0d6e 0x5d44a383bd07fa 0x1cf43d787bb0846 0x145428b85110f5a) (w 0x2422015c7a70162 0x88c41c40cb843a 0x4ae15682af058e 0x6560b482150329)) (q (w 0x1cb223dcc5b1071 0x33124dec7830146 0x279623e8481073e 0xaa401481b50b99) (w 0xa543994abd8556 0xcac0df4ad58da6 0x6be0d78894837f 0x2c1a234c36708d1))) (q (q (w 0x2c1e11d83d51c56 0xcea2f6c2230bd9 0x321437d4bab877a 0x316e63d8795017e) (w 0x1ea263dcd7f01fd 0x1bba642c701058a 0x1dea65ac7bb192a 0x31443994ce399c6)) (q (w 0x351614a86fc98a3 0x23e4204837f10c9 0x21962d886490b6a 0xbac23f81bf08f9) (w 0x16ac2ff864905da 0x6fe16285b30b62 0x24222d5cd450da1 0x9226a2c23b00fe)))) (q (q (q (w 0x26544bb4d7f891a 0x28945324995858a 0x2b6a512c3c713f2 0x273637787bb139a) (w 0x1b44372812d0db5 0x9640ec8c8a8da3 0x1df4523872694cb 0xd3c28f84f69917)) (q (w 0x2cc419c830c9c7f 0xf4623878c8673 0x22e4426826d188f 0x1ef2720c8870bd6) (w 0x39043298e439a52 0x379c35587bb0862 0x390636d8773012e 0x31c400580230199))) (q (q (w 0x17ac45c80ff04da 0x2f0c2b18693110e 0x1cf43d387bd0a92 0x33604b8de70862) (w 0x22e41368c71188d 0x311e04b88870bd6 0x390462386530199 0x1b6c35587730f76)) (q (w 0x1a4c6d5897c819b 0x36ae197860c988f 0x2d4136800b0096 0x16942f588b9016e) (w 0x11f41b08c47110e 0x1cf43d387b10902 0x12e04b8de70862 0x17ac45c81ed04d9)))))) (q (q (q (q (q (w 0x2c40258653110e 0x1eec36d8097019a 0x369a025c6ab0ee6 0xab2066c7b310f6) (w 0x38745c149419282 0x311e0888909154a 0x1eac4fa8a2f128d 0x281c21e8773077a)) (q (w 0x33c06d87ad096e 0x1fc46c80bb01ba 0x1ef225bc087010a 0x1eaa4fac6fd059a) (w 0x115421e83bd019a 0x39406b82db0f5a 0x90c111877313ea 0x6ac15782ad0366))) (q (q (w 0x23642f780bb0542 0x3360cb87af00fe 0x1eac5178d0b0095 0x1eb4503843d077a) (w 0x3343c680e101aa 0xf43f58bc90bf6 0x2c425b871d0202 0x16c405d873d0f4e)) (q (w 0x21c03f819711b2 0x369a066c7af0f72 0xabc11187731212 0x2ec06681a90f1a) (w 0x21403f81970bde 0x3532066c7af0f72 0x88c3b98c47096e 0x3346ad878d055e)))) (q (q (q (w 0x65c2f780bb0f5e 0x3363dc808500fe 0x10644e8839109f1 0x14343db82bd0112) (w 0x14b424887b5021e 0x251c5fd8a2e8487 0x12fc27542438486 0x1064705812f03f6)) (q (w 0x1ecc15e80890462 0x90c49382bd186e 0x6a409742438872 0xfb417f42db924e) (w 0x2e54517849309e2 0x1ed44a38b3f063a 0x90c16d80b10a2a 0x2712121c52d0f66))) (q (q (w 0xb6e3d483d701ba 0x2a542218a0314e5 0x2a9424683a7874e 0xb6e16d837b01ba) (w 0x35c25bc9c51549 0x281e2528aa48bf7 0x17ee25283d70bf5 0x29ce25283d7096d)) (q (w 0x19243d783c10f75 0x113c5bf8d8b0b62 0x3843c68a0710ea 0x17ec37e8a7307ae) (w 0x17ee16d871d007a 0x95c0b48c1517a9 0x25d42a28bdb00ca 0x12341eb8d7f138a))))) (q (q (q (q (w 0xb6c1fe85fb0f6a 0x2046bf8a8e80cb 0x1eac3d9848d170e 0xf4425b425780ca) (w 0x12de12b80650f56 0x1ebc3de82cd0771 0x106c43a8b7f089e 0x150c23989d10a8e)) (q (w 0x384042807f0f1a 0xb6c25b80d70dfa 0x95c03287ab07a2 0x95e56b8a8a80cb) (w 0x1b6c3d7897d0f75 0x4142da88550a8e 0x1943d6878d018e 0x1dcc12b871d007a))) (q (q (w 0x2ac04080ad0a86 0xb6e1ea87b50126 0x12de20d8e430f5d 0x2a2a2fdc4130232) (w 0x19242fd86b700b6 0x1ed401e81050b62 0x1eb406383d513a2 0x17ee36d878d00ca)) (q (w 0x22c2a183fb086d 0x17ec04b87730476 0x106418b84130db6 0xfee1ea82db13a2) (w 0xfec38e805d1601 0x95c1ea82db13a2 0x192425b42578f6a 0x1c7445481010b62)))) (q (q (q (w 0x2fd4209805d00b6 0x95c043807f0176 0x2a2c03287ad007a 0x37bc6ec42578f6a) (w 0x2a944a38b7b0352 0x290445442db8f66 0x1eb21fdc1111906 0x213401e80bb185e)) (q (w 0x28c3d98b4f01fe 0x17ee2a48b96896f 0x29065be8c2b0619 0xed45008373088d) (w 0x13da41ec83d07a2 0xd3c59c89c5166e 0x1622500c5310796 0x2ec2278197043a))) (q (q (w 0x21d41fd84f70a86 0x1941a78b39138a 0xe6c500878d0a62 0xaa21e5c3cb0f5e) (w 0x216a1fdc6530b16 0x43a1c5ca970716 0x2ec38e89f90102 0x7f45188a4309e2)) (q (w 0x145432480b111b2 0xd0c22a842316b6 0x1c745c180ea8b13 0x1ebc20c80930156) (w 0x1ebc2c487ab078e 0x1064055805e8b13 0x150a500c3c90732 0x194c2a385eb164a))))))) (q (q (q (q (q (q (w 0x57464081310906 0x11540ff86db1c76 0xf1c3d687730162 0x12441e58da30d7a) (w 0x14a41cd831d071e 0x1ef43dd87af0a3a 0xebc35b87b31336 0x131c12b84908263)) (q (w 0x4c41cc8a0103ee 0xebc3d9899b0a46 0xf2e28e84f309ee 0x1474291838b0d79) (w 0x10e422a802a8717 0x114511402b8f5e 0x1adc3d7871d1152 0x280605d839b01ba))) (q (q (w 0xd5445480cd1105 0x1eac2118a010162 0xd3c59084f70796 0xebc3dd87af0736) (w 0x33628e87b3075a 0x1dcc0ff816d1b4d 0x221c5118a79007a 0x1eec21184810ca6)) (q (w 0x365425b878c9107 0xf40ff81730a62 0x221c6d38773169e 0x1eec21184810ca6) (w 0x174c27f84e882e7 0x13041cc84850686 0x1ea42ba85790afa 0x1041408289061e)))) (q (q (q (w 0x323c50e8d81007e 0x65c3b980a3169e 0x7fc0fe815d02da 0x1ef439e87a70f62) (w 0x194c2f5888703ba 0x108c24086490cd2 0xe3c19b4281894a 0xf45a78773126e)) (q (w 0x194c44383fd0502 0xa061cd84230902 0x1ed428981730f51 0xe6c38e88a90502) (w 0x1eec3d785230a52 0x162470641738d6e 0x43c0498323176a 0x1ed43d7842307fa))) (q (q (w 0x26a43c683550f5a 0x2ec4f38a308503 0xd543d685310502 0x1ef43d9899b075a) (w 0x192446c88ff07fa 0xe6c3dd84230902 0x2a9402e85290f5e 0x1ac44f4878c8503)) (q (w 0x87413e87ad1436 0x14d443183b7077a 0x12343dc85490a66 0x1204324895d025e) (w 0xff454284850846 0x13c44ad43238736 0xcde02e84bf13e6 0x24c3dc8249124d))))) (q (q (q (q (w 0x13041878a1d04ce 0x245c3d681ff066e 0x23fc191835500ba 0xe6c21184810c92) (w 0x5cc60182818502 0x1eec3d785230a52 0x14a414041738f7a 0x1ef43dd87af0a46)) (q (w 0xa04088889a8503 0x2222140c17300ae 0x2e0a191c3cd08da 0xb6c3c643378502) (w 0xc8c3d680c7025e 0x1ee216dc0bb0f66 0x2b5c6b283998096 0x1eb43c6899106a6))) (q (q (w 0xb6c37e80bf017a 0xec43d988d70766 0xa0438e88830176 0x1ebc0b983af066e) (w 0xe620b9c39b0a52 0x204056871d1262 0x242402542818156 0x2904042871d0f72)) (q (w 0x276449188b11142 0x1ebc3d9812f0502 0x12fc48f886285b7 0xa043dc84190a92) (w 0x30cc09784f3152e 0xf2436d8aa505b6 0x1eec3d7851d0736 0x235c0b987ab0f7a)))) (q (q (q (w 0x1ebc6ab83b10f66 0x222454042db8f76 0xa044584337889e 0x1e3416686fd01ae) (w 0x24442b882bf1892 0xf4c19b847f0c96 0x20f43dc8549154a 0x1eec3de812f0f66)) (q (w 0x1dca140c39b0f5e 0x14d410e82231a7e 0x257454b87b90a92 0x11fc3c68649154a) (w 0x2a4c22a8925090a 0x4bc14087ad1866 0xe6c3d787bb0f7a 0x5cc3d5851d05b6))) (q (q (w 0x10441fa8bb28503 0xf1c51281310832 0x3692098c7b31336 0x25f4431877304fa) (w 0x10c4240864d10aa 0x1ee216dc7af0f76 0x1b6c16d85490262 0xa043de87bb0736)) (q (w 0x432098c1730f56 0x300c5c180570156 0x5cc3d581310222 0x5ce1d789468263) (w 0xa063d78d4f0262 0x1ee4066802b0f59 0x1ef428887b70716 0x21ea015c1310162)))))) (q (q (q (q (q (w 0x1edc3da83cb071a 0x2c43d985110a2a 0xb6e05580cd8262 0x332a19bc131128d) (w 0x19241e5847f069e 0x40c28885b10f6e 0xac3d580cd0126 0x1ebc1cd8045066e)) (q (w 0xa0409880b10f7a 0xb6c38e40cd8d6e 0x251c01587ab019a 0xae09881730262) (w 0x1102066caed0161 0x108c2014131818e 0x347c304861e82e7 0x32741e085490ca6))) (q (q (w 0x20b4318880a8503 0x64c62b42db8fda 0xcde24f827904f6 0xd4e58688431099) (w 0x1ff21c5c0450d9d 0x33821ccc72d19a2 0xec617782eb0406 0x358a190c8730641)) (q (w 0x387c24843cb81c2 0x20c03f89c4896f 0xdcc1ba852a8a53 0x273c58e8b7a86eb) (w 0x113c2258bfe8af3 0x174e6b487068b13 0x7fa30fc50f0e01 0x9241d347ed9b6a)))) (q (q (q (w 0x9f4192857a874f 0x4440848b7e907b 0x1c443838c9d1107 0xf5438180830492) (w 0x20f404485410a8e 0x20f61d389550dfa 0x1bf42118e391a19 0x289438187071106)) (q (w 0x20411a87130ab6 0x14fc2a28547047a 0x9241d38705107a 0x16ac38842358e22) (w 0x156e28886f68a7f 0x17ac17781e3169d 0x1a4c0f1c609110e 0x113c5858954907b))) (q (q (w 0xf5444084189107 0x1c0c2a38c9c9103 0x2b45d98c131ad2 0x8ec4848d450106) (w 0x1c1c388801b0a7e 0x1234386855b0dfa 0x1c1c11a87110036 0x22262e986fc8ab7)) (q (w 0x113c4aa8c931c71 0x150c2a38bd911da 0x1c1c3888bef010e 0x247e37e855b0af6) (w 0x65c274c4e90e19 0x111c15b834309e2 0x25542b582bf0cd2 0x2f644768689089e))))) (q (q (q (q (w 0x8d424287110ac6 0x156c2bd87130e0e 0x111e2a185470dfa 0x15ae0f186391775) (w 0x1c1c3828955146d 0x1bcc2b58702924b 0x1be449280df07a2 0x2ec37e855b0af6)) (q (w 0x222448f456b876e 0xd0c27884e8923f 0x233423e85670b12 0x23b42ff86070cd2) (w 0xae40cb82bf05d6 0x8d42428711057a 0x156c2bd87130e0e 0xf5c4aa44e98dfa))) (q (q (w 0x2c3430388cd08fa 0x1c1c69a84e90df6 0x1bf42ad857b0e26 0x2f62274c91f1112) (w 0x150c609854717de 0x1c1c388891f09d2 0x222437e855b0af6 0xbac11e8e3889d3)) (q (w 0x304c23e86530c12 0x222437e855b0af6 0x8d4274853d1ac2 0x13a404287110e0e) (w 0x15a2274c081046b 0x14f631c88ff0c12 0x38e415c856b088d 0x111e27486fd057e)))) (q (q (q (w 0x14f41e884070e05 0x8d4049871312aa 0x23b42a38543076e 0x156c2bd8711088e) (w 0x233423e84e90dfa 0x1c1c22382eb0c0e 0x2fbc37e855b0af6 0x15da11ac7071112)) (q (w 0x17fc1ff844792ba 0x15ec0f144e99bea 0x62458a455b8df2 0x1c246d489eb01b6) (w 0x38e43aa45678152 0x1c3c69a87110e26 0x14fc2e98569846a 0x15da2b3c6fd0ace))) (q (q (w 0x2574224821d076e 0x113c4aa8a1901be 0x2f6415f8e390d12 0x1c4c4b987550ac6) (w 0x8d438787071112 0x159c2bd8d350e22 0xddc38045678dfa 0x156c30881428ad7)) (q (w 0x80c69681ff02da 0x255430482ef1b96 0x2f6471c8693089e 0x1c4c4b987550ac6) (w 0x1c4411a870f0e0e 0x159c37986fd1a6a 0x1c322adc7110b56 0x145c4aa839b0ad6)))))))) (q (q (q (q (q (q (q (w 0x25cc5ec88630a22 0x156c37b853f0e0e 0x14fe69a8711046a 0x25545f588bf1821) (w 0x2f642888517057e 0x1c1c38989730eaa 0x1c4411a870f0ad2 0xe44380455b9a6a)) (q (w 0x2f6428784c90b12 0x124c69681f70176 0x35b408087070e1a 0x1a4c30488871b96) (w 0x25cc3aa85631c72 0x1c4411a870f0e26 0xf42b386f31a6a 0x1bf42ad86f70a7e))) (q (q (w 0x159c5bf87110b56 0x14fe02c887a846b 0x61a2adc8cf1619 0xc745958b930a4e) (w 0x149e04b86ee830f 0xde1ab803706f1 0x10a1abc16d17b5 0x10c44d24015802a)) (q (w 0xc740fb895a8087 0x245c6bc43799726 0xbb4477826e8acf 0x249c0ae81110126) (w 0x15a66bc8201118e 0x20b22b5c05d1af1 0x15a428687891272 0x1ccc10188330ad6)))) (q (q (q (w 0x65c39987bb0ace 0xa9415380bb033a 0x5b4416419d8f46 0x1712152c50d03f6) (w 0x159e08180ff0082 0x2f0a2b4c5111061 0xa2c41b45898846 0x174e52584808b57)) (q (w 0xbf41948ad10fe1 0x2acc1a788e70c52 0x93c418882b0afa 0x158c2b28205040e) (w 0xbbc56d85110a2a 0x193430488ff10aa 0x20743a686530c92 0xa5421c81330ed6))) (q (q (w 0x15a2127c4310f72 0x93c23e844f15b2 0x1ee4099876b075e 0x145c3ef424f8862) (w 0x20dc376876b049e 0xbf622a8838849f 0x15a620d8a4b1b2d 0x2acc19a8551194d)) (q (w 0x10c2b18599142e 0x20dc12585c1052a 0x20743a682051072 0x182425288010ed6) (w 0x192c48886530b4a 0x4cc23e864d10aa 0xa5441b45c18f72 0x18242e082ef0cd3))))) (q (q (q (q (w 0x1ee4099847d0ca6 0x1dac435880105fa 0x1706218883685fb 0x93e12786ed05fa) (w 0x122a17ec6690f71 0x158c2b283e71552 0x2154466847d106e 0xbf414e86030c0e)) (q (w 0x1f2c1d183a50ad2 0x1ee43768133103a 0x1454415824f0d96 0x10c46c142fd8ed6) (w 0x20dc245c133052a 0x1bb43b582fd0cd3 0x1f7c12786cb0f72 0x1b2c1d0866885fb))) (q (q (w 0x155a37bc76b0f72 0x166c342808d095e 0xfa42b186170c2a 0x15a423e80b9106e) (w 0x20743e583a3074a 0x168442a80170292 0xa7430388cd0c06 0x1b2c3ef85151056)) (q (w 0x1bdc17e82910266 0x1ee43b586ed049e 0x1dac12786cb0cd2 0x5e40786ed0f72) (w 0x4ea05ccd0f0fe1 0xbb43dc424f95da 0xbf652c88368523 0xbf21f4c08118bd)))) (q (q (q (w 0x20c03f82dd1826 0x68c4a687b9057e 0x347c0e78c05002e 0x1fc00b83e90926) (w 0xbf40408b2685fb 0x1e1a17ec80f002e 0xa2c13643e99bee 0x15a628987de8aaf)) (q (w 0xc8c1638c1314b1 0x1ee441b83d3101e 0x207c4158ae3061a 0x15a2191caf31072) (w 0xf4c3d08323138a 0x40c39845698fe2 0x87448480930152 0x17fc2d885ef0552))) (q (q (w 0x9f401e819705d6 0x5b435881ff03f6 0x25322cdc0170922 0x5c24981cf0426) (w 0x34e446f8d8a8cd3 0x1bde233847e8d0b 0x19ba148c2030521 0x17460d085030ba2)) (q (w 0x17ac2d5c5ab04d9 0x2002337c47f0ca6 0x207c05d80c1185e 0x2ab40a585548e07) (w 0xe7c1ce83e30862 0x11fc5e185710ae6 0x52e23386490d32 0x682384c4291c2d)))))) (q (q (q (q (q (w 0x1dae1568dbf1796 0xf402e81010e61 0x1ac41f44831802e 0x17fc41582eb04fa) (w 0xb1c15685ef0a26 0x21ae3ef87b9002e 0x22264188dfb01fd 0x5c68f816d07d1)) (q (w 0xfa406b8c2e87d3 0x13742df48bf903e 0x11fc2b9835b0382 0x5f451884550496) (w 0xe6c37b44dd85d6 0xfa445f83770e1e 0xbac0ff84dd1002 0x23342ff86991062))) (q (q (w 0x17dc2f785b90c82 0x2dac1638203055a 0x1d34407886b0f72 0x1fc21f4c839002e) (w 0x9545bd44dd813a 0x1e8237bc7a1139e 0x94c484486b87d2 0x292c5f987f0917f)) (q (w 0x2c343d048cf826e 0x247e6c680171b96 0xa1c3c386b10035 0x5c3dc891f04fa) (w 0x25ce143891e924b 0x9f41418da90f0d 0x5b458a49a585fa 0x27a60b6801a93cf)))) (q (q (q (w 0x12f60ff84bd072d 0x280600b803d1c05 0xdec00b82171a01 0x27cc50684f89437) (w 0x1ee426e88f093e7 0x24e40ae8787030e 0x263c68f805d0402 0x80c6c680170926)) (q (w 0x2c3c31d8a3089bb 0x20043dc8d8d1072 0x8044f98343069e 0x1374101801700ba) (w 0x36341f481970dda 0x23342e0848093e7 0x1ee441c8b0f0c0e 0x1bb44f987df1436))) (q (q (w 0x2dea2e0c2031b1a 0x15e24f9c2dd01a2 0x25344f98a5981b6 0x27ce00b82150426) (w 0x263c539c0db124d 0x27ce00b82fd13e6 0x1bb2542ca551071 0x13764f9898d09ba)) (q (w 0x27144008a850f71 0x170405d82031b1a 0x137626e89f30f42 0x194c3048a5f0f71) (w 0x13743ef8a1b0902 0x1e1c37687f11496 0x363405480830156 0x6466344dd8406))))) (q (q (q (q (w 0x1b4037847f0042 0x181c2ca88cd002a 0x1bb441c8b0f0c0a 0x1cc50d86cb0f72) (w 0x43c08487df007a 0x1f2c3a684dd124e 0x80c6c68017103a 0x27cc3d085c10176)) (q (w 0x662e987f0802b 0x233405b806b0901 0x9b452585e90b46 0x2ac47882850fe2) (w 0x363404980a90f0e 0x1740ff815d0dda 0xfa2010c017002a 0x1e840cb8d8d0176))) (q (q (w 0x1ae00b89170352 0x2ca436580210f71 0x5400b806b124e 0x1c3c38183e88043) (w 0x36340d487a10042 0x5c02e8917032e 0xbf45394021802a 0x2c3441c406b802e)) (q (w 0xa1413685e30bfe 0xfa405d899d0f72 0x5b43c3806b0f42 0x7fc0ae80211a3e) (w 0x5c48b805d032e 0x8637680151b1a 0x11f423f88cf1a01 0x2a9c3f8406b9b1a)))) (q (q (q (w 0x200422483b707a6 0x194c035844f08aa 0x20e401086ed0c72 0x247c41c406b8c12) (w 0x1bb43dc828500d6 0x2532035c021131e 0xb1c129859b11e6 0x69405488391212)) (q (w 0x5b435887b903f6 0x263c00a8d8d002e 0x1ce3ef85131056 0x15c0558d010031) (w 0x2334136815d03fe 0x17fc30380930bc6 0x5c1428673171a 0x1c3c37680151b1a))) (q (q (w 0x84039878700d6 0x16bc01740198f72 0x26c3298a310ed6 0x19bc23f85ef11b2) (w 0x11ec166814b160a 0x37441c870f1002 0x5743658d01019e 0xfa40cb81fb194a)) (q (w 0x1cc3c380190176 0x5c0ee87cb0e9a 0x143c37680151b1a 0x2e3200cc0210fbe) (w 0x15c3b28dd71bb2 0xbf462489a90352 0x144c41580190f42 0x207c01087df131e))))))) (w 0xac015002e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(8,846849518089030855946956030024),(10,133051578204257),(11,16241770610),(13,126456119107681),(14,13423141001),(15,15705358542),(21,1712192),(24,2028404384167864260245419238465542),(26,1058448728380383377),(27,39216972504261784159051219078604882064),(33,309521583664748077784295014425),(36,927828394320977935),(37,8670789433004099371039),(42,193138595101796550231355113478),(50,1094503916765306944),(58,62871780364736984255660168),(59,7674624745370176069774),(62,133604488495134),(83,9664208929),(88,1425454),(92,73148535455338447915335766),(100,122407096840672632358789126),(101,1040432130981806131),(102,91269197053998),(113,2535600816706162261670368614023197),(115,12618090910408166268950),(117,309514329630138465305336471574),(118,10884029392041627942946),(122,66498447071048940483936400),(123,8117414156033902936097),(137,86871887847455),(148,85771571175457),(149,94909605356646480700850202),(151,15705161792),(152,12765556771658043711519),(160,2028404386284037923462673126735878),(161,1753174),(166,14905419600110310195234),(175,11437526291494759424041),(178,10847144907794660253702),(183,35726755085634031725437986752489283615),(184,15369224225),(185,12618117935304398225478),(186,1282437145588709876344517400990511179273355296),(191,239478555724302879372056982676053456799775627191435274),(193,16617053857906804222971016431100248073),(195,8523413693780991590577),(196,8412557572458243481754),(198,128104850071694),(200,70730646931632093518160014),(202,8560329682881969725576),(206,8633913962000344662043),(208,10994736874783114616842),(215,73450877464594764998754476),(219,19109802617489906538005272892369387551),(222,7870367244415686452791706793541649),(223,390660774542806199975480254115423709274138),(226,32947139636549381710479394),(227,128658296782878),(228,128452353101016640017219596),(230,133603213631566),(231,127008761045161),(232,1058470170803470504),(237,113643491624268673533354039),(241,130869429999517199419834399),(252,792729752825061391),(263,247603725700719154157431570448),(268,103916131229846),(274,163425616602537183590800769030),(275,1378164161762459699),(276,1378164162030895155),(277,68915671624574580175487142),(282,1277980),(284,270367),(288,52174511276858908223245567086349860904),(289,4361181109371793424089352090902592),(292,16309305499),(293,114859759342597481028821024),(294,117269494288329120636485649),(295,788221205060747406),(299,8966176092193540923456),(301,1035947773344825441),(305,14564114486),(307,12618090910408166268998),(315,100615985537169),(320,2698703259873012665795882556339212160541655057),(326,11806208973589042167833),(328,11807006175598366654496),(331,2028399433919380983149711151349784),(332,71032804604059206840533146),(333,1515702),(334,11806208971939372072977),(338,6752301060730790019179),(365,12987543773460409483296),(368,309521584070535900715809177632),(371,128658297241686),(382,133053457555570),(383,1026937277166207174),(384,14794739153262386675778),(392,3579060206902842753046),(394,12027736546106405347334),(397,119861063303371),(400,64681995983901793487945753),(401,4908925024214557821813860485349435),(402,14161477815),(411,8597025012095827361942),(412,8670996655769617293516),(413,4464634531228745654297),(414,1012672734756945604285275889698),(415,127007620407462),(418,12765628834200420605963),(419,10551929459065653248025),(420,936862535235526815),(424,129757942775889),(425,309512515282083774287235506198),(426,986402129592967232),(427,8523413693231168676015),(428,10847144907794660253719),(430,96722736381093845670412320),(434,708154901664426648692720926751),(437,29319808829440772280672285),(438,113813212414094),(439,1026942225639629000),(442,127558181560496),(443,1058466322915647630),(444,579425762190550937734506471595),(450,29319845736435318991872026),(453,648586519216644111),(460,4665493998454194643506903682244640),(467,16309305563),(469,26599578080260235488075790),(472,792352958149339777467081490464),(476,37783211944482009621430304),(479,916177787546131378791089078322),(480,12987052816778924843040),(481,1522279352254496851),(482,133605428519069),(485,120409074098346),(493,103375628089504463476801558),(494,247616118444883924500302872582),(495,57491484122092335728539755907505143818),(498,29319845736440270149992480),(500,8928737574471355072538),(504,1544751716363321358),(509,1589803657770450986),(512,1666430276136091730),(518,8412692696942356586638),(519,8966158060200966676649),(527,117659959279639),(538,8670987648019868508330),(547,15237573621365682618418),(564,2211030263823540322784191168659484),(566,1026942225773822109),(568,14832844956),(569,1094495120471548054),(572,916177787583101432530488442964),(577,299616551934913576221182001177),(579,194620672491619),(580,103366643851418),(581,36573585072016539659739153),(583,15705358563),(584,16242229475),(585,16242262243),(599,4612122915974116999197),(600,68915671633582329186009230),(603,8929246551607455588502),(606,70427603770432002836521102),(616,1621353597059530792),(619,128108541313192),(624,1035948325248549047),(626,12550840477),(627,1035927981598785678),(628,3579439765654531617179110517549393493321203744),(629,8670987648019868377263),(638,8670992152169519866010),(641,1639370194860736556),(642,129207314784426),(644,1044948926762188973),(645,130307833036989),(652,1819512530419695662),(656,8597218666330316988586),(659,65974388908055),(660,129207314800791),(664,15705358400),(670,849264650346164774728439889952),(671,69823878766430176404488337),(682,297140974714950986839901093940),(683,11437526291493953937430),(685,13023964301730452537376),(691,7890565457472423925014783756255249),(692,599234011744941124415218663510),(693,1053938530743607416),(698,1751936541212622854),(699,13651153631026661179442),(700,8670811983992618975386),(701,819740898450939932),(702,14315123789751604543522),(703,282280554242613596177798856738),(704,1823994135250550790),(705,1842008533760032774),(706,15089887040847405711394),(707,3449143),(708,106390084357094681826557981),(709,3547451),(710,37782916774058281973399612),(711,118761685926043),(713,837701420219359255),(714,3481873),(717,4908905204176389819969365193744416),(718,12618469225971206258775),(720,3449113),(721,3514649),(722,3547417),(723,927841584031473721),(724,3579078226246335963158),(725,93700679757706033103052822),(726,11843327642267988451354),(728,3383583),(732,3514655),(733,1094498966547349654),(734,8707921672960638042284),(735,32947139636544433371283490),(737,14499591248083033849922),(738,117570471193471488694116358),(739,16309330098),(740,15385102504420222361626),(742,262473513392659557448776220682),(744,32947139636541134836424714),(746,3383599),(747,126035128903319903525101618),(748,113811198918801),(749,3186995),(751,34456821090472030252384262),(752,1040432130981044275),(753,3383607),(755,10588683330128273858582),(757,3547447),(758,37783396492986988307603485),(759,3383611),(760,3416379),(764,1062978719844098255),(765,916113412467674390415538610231),(766,123617129618052973334986786),(772,3547457),(773,3187043),(774,2028471240184721324206693374050310),(775,3187015),(776,120960977658043),(777,2990435),(778,14942313105852063088706),(779,15052993570294320398402),(780,15704457319),(782,1414215499172503594),(783,113260167520284),(784,3383631),(785,3481935),(787,15436726392),(788,3187027),(790,3318099),(792,12987052816778589241376),(794,12214255646),(795,3514711),(797,2842945),(798,1292583126337929242),(800,3514715),(802,1044962122311065775),(803,16443482301),(807,113808983597127),(808,3579064710499651502097),(810,100617059385513),(811,129207314800733),(814,121508719763600),(815,129206509478058),(816,127008023109787),(817,309521584070553912365539541018),(820,8929278100993901731954),(821,10604183585),(822,12215115830),(824,1418702609883955260),(825,11806208973589243494429),(826,2454431560583041301546289728946210),(827,309521584070576447957808676896),(828,1053945129088696474),(829,13688047119174080364604),(830,3416435),(831,3449203),(834,37781108803955435071840270),(835,36574286156395326617550880),(838,1040450275608510671),(839,133605830852786),(842,963220717485135060304172531784),(843,15436021807),(845,29319698112935438443741216),(846,15369650290),(851,1711502556964552764),(853,1491001),(856,127005942538415),(862,15435563055),(872,10469253144),(880,1032515441575152628765896966170),(891,73148682871647458716172346),(900,12618117929805699014681),(907,12214345785),(917,1059731987518848873676346228762),(923,96218407903247),(929,11585253399457786454071),(937,11437787561850562945079),(938,309521584070535900715876286496),(941,133603280773274),(942,117570471175457090184601610),(943,15436054575),(944,100616052662426),(945,27808651550416138681237526),(947,262474119626695491017844785186),(948,16926990841650492131713038),(950,1040449725517127703),(951,102815813828687),(956,549957784193497929607120731413282958934050),(969,963872582959571002),(1010,133605160050847),(1012,133605428519071),(1013,14942159963120948469775),(1014,1040455770481934478),(1018,117656066662489),(1043,309521584070553915114117136413),(1048,86447125258901407012225050),(1054,113944468524912390973947935),(1055,3911169165216524091398),(1056,1058466322848489614),(1057,2629919),(1058,19647258430245742634549270),(1059,15435874393),(1060,11437373169657520209951),(1061,19647258389713345988214801),(1062,10551947470165694996502),(1063,12617998487),(1064,70730683825120790760251596),(1065,19647110820264355939172366),(1066,3449209),(1067,1032515439619671655611281924127),(1068,837722313356206107),(1069,1094503917638443206),(1070,284755528881373903497283764246),(1071,3088737),(1072,68173412163607),(1073,36574286124865180886564896),(1074,710606902247952746125117874198),(1075,2892063),(1076,3088695),(1077,8929061863881095512090),(1078,517286689366230118061172669833153459150879),(1079,36574286084320138245832736),(1080,711647914283884559),(1081,14362288217),(1082,1058466873409683663),(1083,100617260548153),(1084,1094495670428688586),(1085,8523422700980246069390),(1086,8412692695292820635790),(1087,1053908840372248633),(1088,1094501717473943702),(1089,13557268573),(1090,1035945575932575886),(1091,3547423),(1092,5801368379446495413533911875313690),(1093,37783396411922745173434393),(1094,129758144512043),(1095,1058448728514674830),(1096,1445724207648178236),(1097,8670996634326321660046),(1098,1094478076094898346),(1099,87971601817742),(1100,86441553801713007995387935),(1101,10738720910),(1102,133603280773279),(1103,34760011924705551143452694),(1104,120960977617055),(1105,10551947470165694996494),(1106,601676641603635984366515249166),(1107,1040440377856114857),(1108,10604380193),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1112,69823878784448976383066262),(1113,729175),(1114,11806479192865622130736),(1115,16443408569),(1116,10551974489564368805902),(1117,2629947),(1118,309514328670813196232205615135),(1119,8523229028602338467990),(1120,19647258394216945615552526),(1121,711654507394080798),(1122,128655074910262),(1123,932341340871843994),(1124,1062978718233125037),(1125,1753177),(1126,3514721),(1128,129206173704365),(1129,29319845686869884500394006),(1130,309520072249192106574746091552),(1131,125358554357905),(1132,3383643),(1133,37783211921949165929889821),(1134,2842939),(1135,2580767),(1136,66196141946244982651985978),(1137,37783211917454912755327005),(1138,1053941280395296847),(1139,1040449725382910154),(1140,716150962276384814),(1141,36574286156372784414244886),(1142,36574286084320138514333728),(1143,2629943),(1144,19647073926779507122053142),(1145,1040455771153162409),(1146,2810167),(1147,1292563883072208918),(1148,3449175),(1149,1292580927314640918),(1150,26599578080272879938953242),(1151,3383639),(1152,309521584070549423609117614102),(1153,2547999),(1154,10588822941716789379103),(1155,103916131229862),(1156,1040432131183337622),(1157,8634121175972521050284),(1158,117659958714422),(1159,2892119),(1160,3416445),(1161,12214599737),(1162,113260301500449),(1164,963869287847886934),(1165,14315123807345938333762),(1166,98967590600828),(1167,96722994851716648959221816),(1168,29319845722916825407553568),(1169,120411020517526),(1170,96722994851716649429385313),(1171,932341340804694166),(1172,15704899608),(1173,1094504467595583658),(1174,3416411),(1175,2842967),(1176,1094503917571162290),(1177,127006881996969),(1178,113813011112134),(1179,1044962120432017583),(1180,1040432130981970062),(1181,126457662914590),(1182,128656686170142),(1183,85766269542459),(1184,37783211921946417352228890),(1185,1053928081825734717),(1186,13824950319),(1187,13825851456),(1188,19647110820264355939139598),(1189,981870487116439579),(1190,1089970077414260850),(1191,1053944579131490446),(1192,15704260655),(1193,15704899680),(1194,14631010397),(1195,129206173802669),(1196,544759813427198308464242081834),(1197,1053962173465280654),(1198,3383667),(1199,3039553),(1200,1053962723422486682),(1201,8080642281020750913695),(1202,37783211921949166198521888),(1203,3039543),(1204,100617193644201),(1205,1094496219580260511),(1206,102816753819802),(1207,37783396497499936803749944),(1208,4685689757393953241241532473016346),(1209,792354773825262792125524222007),(1210,1099011915513651410),(1211,11806208973589243486237),(1212,1693481561117065272),(1213,13872496542212319518776),(1214,13872496542762679066649),(1215,86869271273502),(1216,128653464518689),(1217,1400686012351053880),(1218,66526896463929),(1219,128649974456375),(1220,4464548965583463874585),(1221,4464580488031405129753),(1223,133056612122738),(1224,986400482137440410),(1225,4362543159),(1226,19647221536763092773609498),(1227,571996609764109550677930729494),(1228,990912328639144095),(1229,125358554357967),(1231,1089933787825168407),(1232,14020088509751603503133),(1233,96718529974000387191210001),(1234,8929066367482266591273),(1235,96216797241383),(1236,1058448728581857422),(1237,927808048926761015),(1238,819742001720664094),(1239,13651108582383788974135),(1240,120410953302203),(1241,1053962723153674399),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1246,8486322015906839584791),(1247,14905428604010761609222),(1248,927808051544481870),(1249,87421577265242),(1250,1058466323049865370),(1251,13873000948669119651865),(1252,1040455769877454919),(1253,1396207697464320022),(1254,1441217857966276663),(1255,1058448728716075162),(1256,1035946125889749142),(1257,16443187368),(1258,1094495120404332698),(1259,1044962121573064870),(1260,8412710711340798935190),(1261,936862535503962271),(1262,118211393175753),(1263,118211594494102),(1264,120410617782426),(1265,133603213525146),(1266,8276094665860160089353458796740640),(1267,1040434330542137494),(1268,824254950284402785),(1269,1515693),(1270,13872496542762007986201),(1271,113643639274792352479641625),(1272,102815746965555),(1274,85766202433595),(1275,128649974784033),(1276,133605831123122),(1277,1094477526070509718),(1278,1094477526070542490),(1279,52780249374743),(1280,86447125258922849435795543),(1281,1094498968963555482),(1282,48934106431513),(1283,13825269824),(1284,10551929440923711389721),(1285,15237960912789815353375),(1286,133056142303399),(1287,27808651491856696322809878),(1288,309504657042854804172140847118),(1289,1292566082363932698),(1290,16926990841650492131688462),(1291,11806479192865420607517),(1292,986391685037965471),(1293,8929021331488140566607),(1294,29319698144468883111936022),(1295,134702725243050),(1296,29319698112917294823981078),(1297,29319698112917294823981070),(1298,133605831139541),(1299,10551803340134145040406),(1300,8412701696994047139994),(1301,8296213655892576140887563882840074),(1302,68916704768358342830153928),(1303,1040449725517127830),(1304,12765709902292852490266),(1305,52782396858391),(1306,240188176272918688670088126495),(1307,29319845736440270149648410),(1308,123617277192009961460531234),(1309,128656686366774),(1310,936862535235395729),(1311,1099011914909311159),(1312,8966176092744169758924),(1313,12765561280205473407007),(1314,113261911916591),(1315,26296202859679909463449626),(1316,26599578134303431016497166),(1317,133048558100567),(1318,127008761110697),(1319,12987052816778052313120),(1320,127008761258150),(1321,542278793642921171429886263318),(1322,309514329630174497402702397472),(1323,29319845722916825340444701),(1324,8670811983992618999964),(1325,133605160050871),(1326,1040449725315334227),(1328,1589839395724034140),(1329,37782916774043986778521632),(1330,1067457027952148576),(1331,1044962121573015718),(1332,118211728785558),(1333,1697892797673570336),(1334,36573843362462369485094944),(1335,6715425585332478287929),(1336,96768432914478),(1338,8966176092744169717970),(1339,122407096840658888262115334),(1340,10551929453568162258970),(1341,113812742193227),(1342,2515308503280075497729613917339700),(1343,16443408573),(1344,85768417288256),(1345,119854821285981),(1347,571996609764109550677863374870),(1348,927808048926826553),(1350,968390482211700886),(1351,8966144560948835467414),(1352,4612122915974116933661),(1356,127000640020519),(1357,113254932684857),(1358,2398346975798534291481),(1359,1777869),(1360,386275075653531635507761176635),(1361,299616249518986732073845473305),(1362,15436726336),(1363,12618009843415447429145),(1365,36573216146123571549315086),(1366,32947139672586426409041964),(1367,63140865388218089759925032312006836290),(1368,1765468785135386664),(1369,31738066224962816346259490),(1370,13651113095330674655303),(1371,1666447868389384290),(1372,1094495670428696791),(1373,32947139645564276338409478),(1374,52174349017582079009859655311515041832),(1375,842272098311438490),(1376,1801502529151467603),(1377,120410079993883),(1378,10552235715936553009183),(1379,118207567044691),(1380,1094498966815842487),(1381,3039579),(1382,19647258443765338347929626),(1383,12986944727638820380743),(1384,846853145309220565352855535686),(1385,113652309244507546731610184),(1386,86865781137438),(1387,1094503914618085530),(1388,129207382008015),(1390,14497276102),(1391,932346290217803935),(1392,284361177655804617240852458975203837999482091549876258),(1393,127008761372873),(1394,1094503917571096746),(1395,777500098112323837167787278395),(1396,128657491869786),(1397,1094503917571203273),(1398,96218408689806),(1399,1540347084392824919),(1400,1053962723153895598),(1401,129207784661197),(1402,16376553698),(1403,1094477526137757862),(1404,14020088505352482938909),(1405,130872714015405558066536474),(1406,71946777714159531832689697108019986472),(1407,188022327369750),(1409,1589839395187032124),(1411,1094503366741582007),(1412,129207784562893),(1413,14765744330),(1414,11806479192865622130720),(1415,11806479192865622065184),(1416,12617998506),(1417,3579060207452397232153),(1418,102816619479190),(1419,118210050842790),(1420,126458468614234),(1421,126456051449903),(1423,10551785325185745502233),(1424,8412701700842472407194),(1425,1094478076094898330),(1428,932332544577454225),(1429,1044962122311327951),(1430,113812742217870),(1431,126456051654710),(1432,1058466323519676623),(1433,126457663111222),(1434,1058470170803519662),(1436,1103511116020621519),(1437,1058472916629209118),(1438,128655074705455),(1439,127008090284239),(1440,15705161852),(1441,1040449725517127863),(1442,14020088512500852293692),(1443,2535600816706162261670369016897568),(1444,8117553796209854595130),(1445,117659958239255),(1446,93696068076206599713513494),(1447,10551929453568162258958),(1448,1022601344229814078840305811543),(1449,113808983597131),(1450,819723859510845494),(1451,122105197422654854925770786),(1452,927784407883046935),(1453,12987070831177367224400),(1454,517249969341432039186687935647780430217282),(1455,133605361270971),(1456,123615100291544634567647238),(1457,11806479223652350337056),(1458,1058460275534569670),(1459,1414228693312036906),(1460,117269494144196338226946082),(1462,986403780672577695),(1463,102816485294234),(1464,111829881506892948957519927),(1465,13651153631026661310546),(1466,8412701699742960402574),(1467,8634058125027579388063),(1468,15704342561),(1469,1058449279075868826),(1470,1094503917571219669),(1471,10604478497),(1472,96218878656654),(1473,1294369),(1474,124807925784691),(1475,1094498968963571890),(1476,1040432681274695830),(1477,1040455772025569454),(1479,19647221500728248306376718),(1480,118210050654367),(1481,1040455773166624934),(1482,8523413693780991590574),(1484,7708093146764150929878369727389722),(1485,129204025663563),(1486,11437499272096421175334),(1487,125908511481958),(1488,128107534688406),(1489,96768164479022),(1490,8523422703179806228630),(1491,121510465020054),(1492,96718677547955175890878481),(1493,36574286205931623916429337),(1494,8523413689382676512911),(1495,11806461178465904492561),(1496,12349530278),(1497,16376553623),(1499,129207784399021),(1500,15705161824),(1501,12617969311018801094687),(1502,85770296361021),(1503,86744892187379471762055193),(1504,7600896314770914394139),(1505,12987070831177165439005),(1506,1058470169796796589),(1507,26296202859679909463449614),(1510,986391134678106271),(1511,810742502202261534),(1512,73450656103665879947215002),(1513,6899893027719043416128),(1514,98967590600768),(1515,133605830893746),(1516,36574286124867380446691360),(1517,1040455773099507878),(1518,1094503917571063974),(1519,1094503917638443174),(1520,102816753819818),(1521,134156727582907),(1522,101716571013289),(1523,127008760971335),(1524,842269349196808334),(1526,87421577068602),(1528,119853277724761),(1529,118208238706845),(1530,1094501167718318230),(1531,309521584070576447408052830240),(1532,37782510941183411468107802),(1534,7600842272125008134288),(1535,119857237205085),(1536,133054732345422),(1539,1058470170803527855),(1540,14020088509750865256508),(1541,1040457423172321486),(1542,127008962691278),(1543,1414224295198343194),(1544,120410080772283),(1545,115459191160925),(1546,129207784300717),(1547,711635268088307742),(1548,117112015798416),(1549,1053944579802652841),(1550,2398346971400487747601),(1551,927827290380312637),(1552,86867928686625),(1553,2398324453952106733582),(1554,990912328639144093),(1555,981871586695684126),(1556,29319845736435318991872029),(1558,1103511113872875695),(1559,8670996655768945770638),(1560,927820696397815889),(1561,119860794867915),(1562,129207985979598),(1564,1099011915446182062),(1565,100616052662429),(1566,133602945056927),(1567,4219253764885110406635521900691482),(1568,702614872478982169),(1569,1040432130981437511),(1570,98967590600824),(1572,129205234262191),(1573,7600851288121161269392),(1574,1058442681200779430),(1575,130307833028780),(1576,86867391995934),(1577,1089970077414260853),(1578,124806650757288),(1579,8412557571359201657000),(1580,981870489063325789),(1581,8043618172539943247899),(1582,1099011914909573335),(1584,13825212463),(1585,103367622207080622914215958),(1586,118209849516210),(1587,1040432681274720431),(1588,120406858768467),(1589,69823878640316744065187990),(1590,711631420401696798),(1591,8523364137141049614495),(1592,11437499272096421175318),(1593,8375664084311025746090),(1594,188030850195478),(1595,927840490828922958),(1596,15705358383),(1597,27808651527870649867649046),(1598,3039519),(1599,96768767647783),(1601,10470162465),(1602,927827290380279867),(1603,86446239720617418101612566),(1604,963872585442344983),(1605,450657930411919904025178538010),(1606,1035926881885814886),(1607,11437373169657520111647),(1608,1179681),(1609,133605428519099),(1610,11806208974138932191257),(1611,129207784317098),(1612,777516413555760094553181634604),(1613,932341891298746414),(1614,36574286124867380379582496),(1615,15705161775),(1616,1099011913835569335),(1617,14497276083),(1620,932341340871843990),(1621,14020507366508322521148),(1622,15436726319),(1623,788217906391629969),(1624,11806461196059701379097),(1625,122408351372412926619615298),(1626,1441217855483207711),(1627,12987489725869653237792),(1628,842268247806033966),(1629,15704121368),(1630,15705161752),(1631,10551893420373096783894),(1632,128655344214187),(1633,96720780832567248749453344),(1634,123315045737123898500644930),(1636,981863890114289680),(1638,86742825904327641916506138),(1639,8043708243427744768027),(1640,37782289463144991374442527),(1641,206716307021912),(1642,8043744286519219970071),(1643,11843201539279130247199),(1644,240186664156269352916145717279),(1645,20771215915288153484462613428554760226),(1646,1089956879381831773),(1647,1103507265045233832),(1649,8043618185727237677083),(1650,170157800778040553344717702170278820536326),(1651,1053962166686457949),(1652,711654509541597217),(1653,1026919682966642856),(1654,6862837367098044964922),(1655,10551974491763392094230),(1656,259998238514953939953316651042),(1657,65976536391703),(1658,113256207949902),(1659,102261091672122),(1660,981886981669904411),(1661,8322293849),(1662,85769960824925),(1663,927827291655610446),(1665,8670987648569691291822),(1666,113260301246494),(1667,284753715345052498618726211606),(1668,1441251940679155744),(1669,1035946124346056878),(1670,37783211944481459865616416),(1672,126454440779806),(1673,8043618171432042995739),(1674,15435423768),(1675,65893172486454442752999455),(1676,128656686399546),(1677,8486484144393913065499),(1678,15705358460),(1679,133056612319346),(1680,15436726368),(1681,15436726396),(1682,1425487),(1683,14020511895396717264956),(1684,12987070831177367224352),(1685,128658297012282),(1686,128658296766492),(1687,128658297274458),(1688,8633724803119682150415),(1689,8486484127351483146333),(1691,11584825526706189361181),(1693,118209782366374),(1694,963869287847886937),(1696,1058466322847604819),(1697,117660227149882),(1698,1094501715326394523),(1699,118210050850999),(1700,133605092688055),(1701,120411020517559),(1704,12482723873),(1705,1425515),(1706,116010759012502),(1708,11843354684208932642848),(1710,103366643867802),(1711,391225625814816265119904038942),(1712,945838393240854617),(1714,1058448729051619482),(1715,133603280773277),(1717,842260002139545633),(1718,11806758473767282212896),(1719,126456319918127),(1720,53497365842395795596451862),(1721,510079051633395754579089604622),(1722,126457663143994),(1723,13825269784),(1724,15705161848),(1725,26599578080259685329543182),(1726,8486340029207381065789),(1727,133606435250331),(1728,10551893412126692392977),(1730,309512515282083774287235506190),(1731,133048558166105),(1732,12986944727088460570656),(1733,10551803340134145040398),(1734,16241279009),(1735,1040451924875927702),(1736,11843354666614263267366),(1737,8929205979070312210459),(1738,1058448728514699406),(1740,10588822942266880737311),(1741,12765709902292852555850),(1742,103371201321300479883870230),(1743,102816619511959),(1744,1053962723153895575),(1747,126456118911040),(1749,16617236411973846406574649498386112518),(1750,8671005645374336917646),(1751,68725718605888),(1752,34760011924706101771714630),(1753,1040455772025577647),(1754,127008761061542),(1755,11879653422),(1756,11621840609843316252698),(1757,93469629595694),(1758,100061397123095),(1759,1414190210337841178),(1760,1044962122311065646),(1761,27506087995559712257204238),(1762,12765664863547799822362),(1763,15704318048),(1764,2398324453952576544793),(1765,96722736381154319414001696),(1766,927789357228875799),(1767,113261912113209),(1768,1053928081825964123),(1769,8486322025807343861928),(1770,940939006552453628518105317402),(1772,1026924631440031901),(1773,123314123386405015691821122),(1774,1058448728514576535),(1775,12986944724889504055321),(1776,102266795671609),(1777,85769960300575),(1778,86447125146319662665621518),(1780,6442983481),(1781,32947139713105627036581922),(1782,299616551934913580619228512281),(1783,127005338452137),(1784,284752808613717738307371589654),(1785,284752808613717738307371589657),(1786,309519768837001462063827255318),(1788,12617969311018599497743),(1790,1000285777286429109445917474850),(1791,86447125038209081211805710),(1792,981884780364947479),(1794,2398324455051618361358),(1795,846779544954421390),(1796,26297162157928485549760526),(1797,125356406612143),(1798,103372086783084842277404694),(1799,119857371389982),(1800,1062978719843836079),(1801,10552249244875833425942),(1802,86445059002895917297958926),(1804,12618009843414642122777),(1805,87971601801358),(1806,113811198836895),(1808,2535585955985303143781221217329166),(1809,206720400851060),(1810,102258943934521),(1811,36574286124867378299011097),(1812,8043708259925788049435),(1813,1094501717474140343),(1814,133605831139515),(1815,100066161795102),(1816,16443449524),(1817,96718677800160054364004384),(1818,35188063330327),(1819,981897974974750798),(1820,102265050898493),(1822,15703998511),(1823,1058466322848293034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0200cca4b1439 0xfc4ad80010872 0x40c5008bbb001a 0x36cc44388ff0f0e) (w 0x1b2c18786530c92 0xebc589848107b2 0x1f2c3a6839b1336 0x124c6c68017103e)) (q (w 0x1cc404c8d1f131e 0x78c31c400d802a 0x1ee435587871c32 0x7fc1cb816d061e) (w 0x543988d8d002e 0x8668f86ed131e 0x36cc26289c70f0d 0xeac2da830f10aa))) (q (q (w 0x8401e81f70206 0x292c04c800d106e 0x124c00a87311b1a 0x3600b8d1f0dda) (w 0x363c3c38093150d 0xde46d9841b106e 0x343f8831d167e 0x263c68f84930dda)) (q (w 0x161c2d5400d802e 0x1cc404b88b90b6a 0x5743c386ed002a 0x7ec0b681fd007a) (w 0x34010cd1f002e 0xe1c1c08018801b 0x31c4008c2f0fbe 0x379401e89a90f42)))) (q (q (q (w 0x5c40f80a314f2 0x3400a87311b1a 0xc8c40040198f0e 0x2b743d08a0d018e) (w 0x3fc01e81ff1352 0x543988d8d0206 0xbe0068017094a 0x7f44d4819710d5)) (q (w 0x5c01e80fd00d7 0x1ce00a87311b1a 0x52e06383d31001 0x52c3d08089139d) (w 0x24c20980730202 0x1cc46c68017005e 0x643f8800d002a 0x1e1c00a8dfe8033))) (q (q (w 0x20e43048924805f 0x36341c084810ca6 0x30bc6c9888880e7 0x20da0a5cd8d103e) (w 0x1e840a587df00e6 0x106c017803d1352 0x5439880170032 0x20da00cc787001a)) (q (w 0x34017c839124a 0x6600c85b10bfe 0x1ce2d885ff005d 0x16c42b4899f0205) (w 0xb1c40085ff0b36 0xfa441c80c7123e 0x1ee400a87311b1a 0x7fc01e86b104fa))))) (q (q (q (q (w 0x7ec0d487a1032e 0x5c006801902da 0x6400d88368033 0x200450085688297) (w 0xa1c2ff8d850b62 0x543988d8d12e6 0xf43d087871072 0x31c1f441e3906e)) (q (w 0x7f461781971002 0x1cc46c68017103e 0x144c3ef800d002a 0x1ee2166c0191056) (w 0x12443d082cd03c6 0x6441585130fbe 0xa020f1c14b001a 0x200414387f108aa))) (q (q (w 0xd3c36588370832 0x16c04487b90722 0xbf44d489cf180e 0x20e40a5878703c6) (w 0x12440068d8d002e 0x6441585130fbe 0x36340398830801b 0x144c3ef800d0176)) (q (w 0x5a00ccd1f1056 0x64035cd8d00d6 0x6600680bb1a3e 0x24243c380731111) (w 0x363400b807f010a 0x1cc400c800d0176 0x292c694414b802a 0x1e8407088011072)))) (q (q (q (w 0x1fc4010819707d2 0x22242d886490cc2 0x1fc04289090f0e 0x3405d8d8d002e) (w 0x52c00a87310032 0xf403981008033 0x2ec00c898f00d6 0x543988d8d001a)) (q (w 0x70c1998182801b 0x1bc23f83e106d2 0x16dc2ca8a2300da 0x6608085b10c92) (w 0x2c3c66d89a50f41 0x20743e5874d1072 0xa4410187b905de 0x85c36583a51b1a))) (q (q (w 0x20da010c00d002e 0x36343dc82ef0526 0x15b2035c00d0406 0x20743e58b5d0aba) (w 0x11f403581c51072 0x641d283a30042 0x17fc324829105de 0x4042d985b11222)) (q (w 0x363440e87cb0e9a 0x136410180150e62 0x8fc10b86cb0f72 0x5c1098215129a) (w 0xddc4004019801a 0x36342408d290736 0x194c304802e8043 0x361c41c87df0042)))))) (q (q (q (q (q (w 0x1b2c00c803d008e 0x543988017042e 0xd3c4684019801a 0x2dec3d080c71002) (w 0x54398801703a6 0x8600c80bb001a 0x200461781f31c7d 0x1cc405d881f018e)) (q (w 0x3400b8019002a 0x5c10a894d0dee 0x8400c80bb001a 0xbe18c89348043) (w 0x11fc199800519c9 0x1654466806f0902 0xb1c30286071182 0x1f2c3a68839161e))) (q (q (w 0x641018d8d103a 0x1b2c02387b91436 0x1cc40068017042e 0x1bdc01087df002a) (w 0x2ec10a8213129a 0x1600680170032 0xafc16e8cdd1241 0x347c33482031b1a)) (q (w 0x6600680050f72 0x61c3f88a4b0912 0x124c00b896d1712 0x3468f8669131e) (w 0x2e2010c2fd000a 0x347c4c7841b1496 0x7d45c9406b800a 0x7cc588407390f6)))) (q (q (q (w 0x5c17e806b0032 0x193c2404019801a 0x16c447c86490812 0x2ec01040b98b6a) (w 0x267c00c80b901fe 0xbf403580730fe2 0x1cc46c68017103e 0x347c4c78493002a)) (q (w 0x120200cc005001a 0x2484466845f049a 0x20e458782c70c0e 0x1f2c3a680b90ace) (w 0x263c1018d8d103a 0x5c10b86cb0f72 0x267c52580190f42 0x1400a8731001a))) (q (q (w 0x230416388388043 0x36344cf8021007a 0x1ee410180150e62 0x5600c87a1001a) (w 0x1fc418e8db3030d 0x124c4c78d1f002a 0x203c00b800d000a 0x360e98c72800b)) (q (w 0x6ec016835f0ba1 0x17fc46c8a63087e 0x2f845ea4015961e 0x8ac6f7821318ce) (w 0x5e0b681fb0f66 0x7ec633800d056d 0x6a400b400d82da 0x1eb41de8dc2802f))))) (q (q (q (q (w 0x24ac08c8529000a 0x7541a186b700c2 0x1c7401e88d10422 0x383406383f08033) (w 0x85c03040218f5a 0x150c2148021138a 0x645ea825d0f76 0x2b438e87ab0db6)) (q (w 0xf403f80a90106 0x5b449c81fb17ca 0x24c63380170f1a 0x13f45ed40199212) (w 0x20c0b68d3b138a 0x1ae484801900fe 0x82039ca050f55 0x1e3403580731262))) (q (q (w 0x5b469d8093002e 0x1b6c054871d0106 0x2132010c03d1212 0x2a8c443844f01ee) (w 0x1eb470680c70c72 0x1eac36d84290e3a 0x1eec4ba806b000a 0x63c0ad825d120e)) (q (w 0x1fc03d802103fe 0x69469d80a90106 0x1e340b687b30032 0x319c4848093002e) (w 0x1ecc116815a802f 0x664b48213002e 0x64c276802b0a55 0x94c0d2815b11e6)))) (q (q (q (w 0x5c00c86b103f6 0x5e3ab816d0f66 0x1d5c3588253053d 0x6600b8493149a) (w 0x33045e98907109d 0x644848c6711e6 0x1d5c0b680170926 0x1c742148d7a8033)) (q (w 0x2b405487ab0db6 0xc3c3dd82170d6e 0x124c0b681fb1b66 0x6449c803d002e) (w 0x94c70540218eae 0x7ec0108b891212 0x1d5c0b687b30032 0x159462184088033))) (q (q (w 0x215447c87bb0852 0x1b6c08c81030b6a 0x319c3d5809304fa 0x1c7411d8b071212) (w 0x6400b875700ba 0x8400b812e8043 0xedc55540218d6e 0x34ec650871d0f56)) (q (w 0x1eec36d894f0152 0x2f54117825d1212 0x7fc0e586b1042a 0x1d5c0b680211272) (w 0x8635b8019002e 0x27ec258807f12d9 0xf43d9894f15ee 0x5b40108019002e))))))) (q (q (q (q (q (q (w 0x85c3ab40218eae 0x16c097406b8042 0x5c010806b03fe 0x150a00bc75702da) (w 0xf44573402193a6 0xfbc2a1406b800a 0x27c4137407387f2 0x2e7463f82a880f7)) (q (w 0x1b7c0678b2881ef 0x386a08cc6d50a2e 0x46608c8caf00ae 0x246a0a5cbdd0009) (w 0x1b420c1c45108a6 0x29c3728c210232 0x77c15441198222 0x120c3c223173a))) (q (q (w 0x290455c4193970e 0x70e6bb86e8834b 0x120e2c5170dbd 0x11c3bb41cb90ae) (w 0x11c3f041d58d66 0x48440841df8d9a 0x78e39986cd0243 0x84637184291005)) (q (w 0x8b6204840b077a 0x12140c4a319bd 0x186441642918a8a 0xd0c62c843e859b) (w 0xbf64018c071076 0x7343dd86ab1ad9 0x24b42ff82fd0922 0xf408085b30b62)))) (q (q (q (w 0xbf2191c73306f6 0x1eec24882ed0c76 0x139c0fe81cd0406 0x2c4415f837b0646) (w 0x35405d8619094a 0x1ccc6f180db01c2 0x204217ec0d501b6 0xc8e1de8c7b08ae)) (q (w 0x151c41d82bf1955 0xc8c00285431622 0x28c53c85b31222 0x198448487f30f12) (w 0x200c6f182fd105a 0x35407087330e22 0x21c03f808501b6 0x2a0c40842fd8176))) (q (q (w 0x17408187328647 0x1aac1364333807a 0x57417685ff0bc6 0xafc0fe82010406) (w 0x1ea1bcc7890f76 0x161c10181fb02ba 0x1ccc2da82fd1182 0xde401e805d0666)) (q (w 0x1ee3dd82bf0f12 0x359410182a51065 0x17439982fd1182 0x36c70942a5807a) (w 0x20cc2d889cf0176 0x315c176850d0bfe 0x24e44db8203105a 0x1eec03d82a503fa))))) (q (q (q (q (w 0xbf415d8823057e 0xa9610a81fa80f7 0x17a42dc81210665 0xaf410e852704de) (w 0x16c366805d0e66 0x1e244dc82fd02ba 0x1fca152c2a502ce 0x378c517807b0146)) (q (w 0x74c16f87331ba6 0x2246228789124e 0xaf45b782370102 0x1ee15282fd1622) (w 0x189a152c3f514fd 0x12ec29542fd80f6 0x35e44ab8e111866 0xaec0e981d903f6))) (q (q (w 0xbf4622837980f6 0xbf45b78def07d3 0x37bc17e43f18352 0x3064295447b8352) (w 0x184044899908ea 0xb7c1a681fb0976 0x255c0e989b703b2 0xaf415d807b188a)) (q (w 0x6a417e83f116de 0x2fa462243f188f6 0x11ee0d48b6f1b2a 0x378c3f98905169d) (w 0x1e2404487331162 0x5740b680570102 0xde45e281fb07e2 0x208c62281d305be)))) (q (q (q (w 0x8745b782bb05fa 0x11ec01e81a9057a 0x74e0d482fd1bde 0x31646f183851021) (w 0x38406a88031076 0x6a403d87e10176 0xbf60e980db0e66 0x2f321bcc1cf1059)) (q (w 0x15aa1f8c9610112 0xbf46bc447b85fa 0x12c64f180048913 0x213a25dcbf50009) (w 0x104420c8543054a 0x242a208c23d07aa 0x123c25c8a7f0612 0x29fc3ad44c58a8a))) (q (q (w 0x8f4124854113f2 0x131629d84c489bb 0x150c1db81211c11 0xc3c03d81a3098a) (w 0x1fcc1bd81cd0f12 0x20ec27d89a08243 0x16cc488852b1022 0x1c446f185470202)) (q (w 0x1d6c6b38be30176 0x137424784b90242 0x48611e86cd0e66 0x48418e848f1c59) (w 0x11ec17e803d071e 0x122403d81f300b6 0x10841d185548243 0xb5423f8571083a)))))) (q (q (q (q (q (w 0x33f448886491786 0x13942d985b10e22 0x20ec0ad8b4f047e 0x24cc3dd88110cd6) (w 0x7343c4850d105a 0xdec39988230f9a 0x1fcc296807b0346 0x20cc01e81210822)) (q (w 0x122402d86cd08f6 0x149c3c4412185fa 0x1ccc67987f3162e 0x122403d81f708f6) (w 0xde628683788823 0x200c1de8be70815 0x285a262cb930fe6 0x9c438887bb0d56))) (q (q (w 0x25b46ec80831076 0x208c0708c11089a 0x23e42ff84c50462 0x1419985b50b62) (w 0x56c286882d175a 0x208c419841106f2 0x68c0fb81210926 0x78c17e848900f6)) (q (w 0x486244847b00b6 0x2d3a0f1cd6108f9 0x192444388ff1bf2 0x375217ec0a30ca6) (w 0x2c2199c92d1222 0x33443c84379939e 0x104628b87e30fa6 0x16fa262c1190db5)))) (q (q (q (w 0xb1c15545278382 0xb7462a453b818e 0x29d42ac89748a8b 0x15a615f8c488ab3) (w 0x13ec2b785490c4d 0x142488e111a46 0x143c41485690d46 0xdec28985170162)) (q (w 0x1e0c45786268ad7 0x5744e789fd043a 0x20a40d4837b03f6 0x145c058850f0a26) (w 0x30b46508dd28b37 0x35404382e302a2 0x20a40d48c490b36 0x145c058850f0a26))) (q (q (w 0x8f46cf88768b37 0x75c6e98b7f0762 0x166c0a781d905be 0x6a42f486071892) (w 0x2c428785131052 0x75e07d856b0a2e 0x85c176811f0d8d 0x2c42b481d70406)) (q (w 0x143c28988290a2e 0x9fc55e41d78c0e 0x28720ecc17d0446 0x219408183870702) (w 0x15a604c84250763 0x122b5c2131899 0x38dc5ec459b9256 0x305c39945ab9802))))) (q (q (q (q (w 0xf461e880048b5f 0x12117c22f0009 0x150400242338466 0x150e2a180048a83) (w 0x12246c48d0009 0x14b4249423d847a 0xf1e1e380048927 0x121e7c3cf0009)) (q (w 0xf5400243d787ae 0x8ee11d800487ab 0x122dbc89d0009 0x14b424845c193aa) (w 0x174650180048923 0x122e9c9fb0009 0x2bac002461994ea 0x193e42d80048c77))) (q (q (w 0x12334c9f90009 0x2bd4002466f95ce 0x1b4652d80048d97 0x1236acb5f0009) (w 0xf1400246ed96fa 0x1bde3ad8004878b 0x12381cbe30009 0x2b24002470f97ae)) (q (w 0x1a3e34780048e63 0x314a3a6cc5d0009 0x28fc00247578a5a 0x1d9644a80048eb7) (w 0x123b5caf70009 0x11cc00247879942 0x1e86547800488e7 0x123d5cc390009)))) (q (q (q (w 0x1b8400247b99766 0x1f2e57280048dc3 0x122ddc5bb0009 0x1f400247df9926) (w 0x1fc64ba800480fb 0x12400c96b0009 0x924002480f9a92 0x20766b380048493)) (q (w 0x1240fc8790009 0x1f94002482b97a2 0x20c62968c008fcb 0x123f4c7e90009) (w 0x24c4002483793fa 0x215e5ef80049073 0x1242dcb230009 0x171c00241cd839a))) (q (q (w 0x21ae71580048b8f 0x12207c40f0009 0x14b409541af835e 0x21de58380048257) (w 0x1243cc8a50009 0x220400248899afe 0x225652080049103 0x12da032c0650009)) (q (w 0x2b5c00244b78a5a 0x22965128004913b 0x12467cd450009 0x30f400243a7874e) (w 0x95e12b800491e7 0x1200cc52d0031 0x1cc00240218042 0x6960d2800480e7)))))))) (q (q (q (q (q (q (q (w 0x1226ec4dd0009 0x14b42d540058ab2 0x1640678c828a5b 0x1566088810d0212) (w 0x204a2d5c05d10f5 0xf444b0490599f6 0x27845d38474922f 0x7ea23ac61101e2)) (q (w 0x30d420c8b851c16 0x2e44493847509d6 0x2dbc15e80891622 0xfa223ac0ab01b6) (w 0x106c41a880d0cee 0x37bc6ec84131826 0x2e440888927003e 0x2c4415f80db16de))) (q (q (w 0x11d41f8881b0156 0x2ac49382bd0112 0x73c00f43e981b6 0x2ac493823102b6) (w 0x124c40d81a301b6 0x4ea1f8c3e90352 0xae423ac08b01de 0x43c02b8b9107e2)) (q (w 0xda1f8c0db0156 0x146c2918dd908e2 0x2b8c26181cf061a 0xf2404482b9003e) (w 0x7dc40d849307e2 0xfa40d181a912c6 0x2ac0878057124e 0xf5423a403781b6)))) (q (q (q (w 0x2e4401b823d0dee 0x36c055810f00ae 0x3bc12f8090806f 0x22e209808b07ee) (w 0x1582048c287104d 0x3be3d485a71062 0x7a121c2430f59 0x124c15e81f70986)) (q (w 0x97e26c83d50112 0x35b21f4c08b0571 0x22bc14385e30bfe 0x5740fb847b0486) (w 0x87411e84930986 0x97c4e8896107d2 0x2e44088892704ca 0x2ac087803709b2))) (q (q (w 0x2154077425f81b6 0xa1c175850f0c06 0xae415f848904ca 0xf4c1ea80890486) (w 0x2e44088892704ca 0xfc626580db0156 0xa1c287852d1771 0x43c209841b08f6)) (q (w 0x99412184d9124e 0x8f41f4424381b6 0x97c1f889610486 0x249c088803709b2) (w 0xde06d80ab1722 0x8f437b83d50115 0x7a045c0ab1722 0x249c33689e71aca))))) (q (q (q (q (w 0xde06d80370156 0x1ecc05585ab025d 0x97e06e8ba48487 0x29a424185490dd9) (w 0x1eec3d784130db6 0x16ac3d487af0742 0x1adc3de8daf0f66 0x1eea1f4c10f00ae)) (q (w 0x11fc324895d0aee 0xf5411187af0742 0x36bc35b83e9076e 0x1e343de810f00ae) (w 0x1ecc2d587a9006e 0x1bf42f687ba87d3 0x1eb41f480cf1112 0x1e343de87b304be))) (q (q (w 0x90e12180ab006e 0x2fca092c1250469 0x43402b8c830222 0x194a1f4c1110156) (w 0x248423e820315f6 0x11c633882a887e3 0x99a047c08f01f1 0x4cc08c40f9921e)) (q (w 0x11d65df8a088233 0x15245a284690add 0x15bc0e0858488d3 0x120e08e863488f7) (w 0x1df2244c0850a85 0x5fa241c6d70906 0x2c320bfc7730d56 0x17b624187730d56)))) (q (q (q (w 0xe5425e8c4f0a55 0x32721cac05b075e 0x12f63d187971bc2 0x18d634985651af1) (w 0x19c60a781a31ba5 0x1ea435bca6b0ac1 0x1ada3d9cdcf0fc2 0xd641344827850e)) (q (w 0x4cc374435984d6 0x49462087ae923f 0x2043d04125898a 0x1e0a492c1930492) (w 0x2492495c7850a1a 0x98c23949318f02 0x25361e8844900fe 0x18243b885ed0f15))) (q (q (w 0x120c3be847d0ca6 0x17b64a6844f0836 0x3fc081802302fd 0x11143d080930dae) (w 0x18243ba87390efe 0x11f432985a5110e 0x106c24187810efa 0x19b438c894d089e)) (q (w 0x123a0bfc5ed0daa 0x24c41e8868d0a52 0x2cba0bfc17f08e6 0x5fc3bb8931091a) (w 0x5fe0bf8777118a 0x199456944459696 0x1dd43bf8cb316aa 0x152419d45ed8f12)))))) (q (q (q (q (q (w 0x1f844188baa8677 0x99a346c5170fa6 0x236447c8649159e 0x3e45ad48c58c7e) (w 0x231421d837d0706 0x259c5b840f9877a 0x19ec2fd437d973a 0x3de11180f68707)) (q (w 0x124a07cc45501f1 0x108c6bc467b911e 0xef455348c59772 0x2c440fb8e069263) (w 0x239463b494d81b6 0xa1c17548e5842a 0x1ef41de833a92c7 0x18244b187ad0db6))) (q (q (w 0x2ddc187822d0c72 0x124c02e87ec92d3 0xbac15f8a188fdb 0x178c31b85ff045a) (w 0x444355826d0bd2 0x43c08582310126 0x1e243dd80db188a 0x5a40ae830f00ba)) (q (w 0x148c1a4422d8fda 0x8b6249822d0982 0x3154291c0db16dd 0x6a44d48d95192e) (w 0x279a116c05d045a 0x258c1aa496b8152 0xafc2f189690bfe 0x5743368e0704da)))) (q (q (q (w 0x387408886ab0fda 0x36c0878ddd0126 0x25ac0a1822d00ba 0xcee19d86e4845b) (w 0x6a43f6c49317b5 0x36c5b78e0a92d3 0x25ae0fd822d181a 0x25aa4b9c54912f1)) (q (w 0x187a4b4c22d12d2 0x187e5a08dd108ba 0x7dc606852302b5 0x148e116896902d2) (w 0x4bc5a088c50ea9 0x4443558d79057e 0x26a40fe82b30216 0x25ae52c812e92d3))) (q (q (w 0x2d1430f8da115d1 0x2d0417686011222 0x80c4b589cf1af2 0xafc16e825512d2) (w 0x36c0858111021e 0x1b9a12ac22d0286 0x1d5c622815b0642 0x23940ff461f97aa)) (q (w 0x95430f8d9502d2 0xafc06d810b0222 0x124c2614255845a 0x6366ca8169031a) (w 0x63462a8c0b02b5 0x2864574418d845a 0x14d4299821d077a 0x158c1988ab28c3f))))) (q (q (q (q (w 0x182434482e901de 0x136c30f868312ba 0x2d042a4812f09fe 0x143c6e787411af2) (w 0x2154462856281df 0x3bc26dc56f0d3e 0x2d042a4850f1b9e 0x136c6bc40ef9af2)) (q (w 0x27bc37544db9682 0x184c28149699af2 0xba430f81c1090e 0x1a4c344860912ba) (w 0x35e42a4836712d2 0x7042138ab28a07 0x215417485630ac2 0x2d14352869f0c12))) (q (q (w 0x1d2c4c384db0a06 0x4bc2a480ef0f0a 0x8fc2528d791682 0x136e4a6888e81df) (w 0x50c11680ef0319 0x1582077c25509b6 0x23fc42a840b1392 0x63617785ff0c06)) (q (w 0xedc1de896115d1 0x124c0888107031a 0x250c2878c1e820f 0x1aac0498106831b) (w 0x634068810f0216 0x35e45a0812f0a92 0x50c4a681ff0406 0x8b412a80ef09b6)))) (q (q (q (w 0x19ec1ab40ef8a46 0x8b429180ef02da 0xe8424040ef8162 0x63671c89f4820f) (w 0x1b9a12acd5912c5 0x384405844db9312 0x143428a881b0a07 0x2e72291c4a1093a)) (q (w 0x12742fc46138bc6 0x130440b45f98942 0x18dc2018523061e 0x187e24f849d0bd2) (w 0x187c135809d0dcd 0x8745ea8a6f1a7a 0x246434e83b70b8e 0x54c0ac81570e9a))) (q (q (w 0x1274251875b0f02 0x206c2fc87d88c3f 0x17e60588d530a2e 0x19ee32285231919) (w 0x54c24f849d0bf2 0x158a373c15902ae 0x34f40b88bcf107a 0x1f64595822d1232)) (q (w 0x206c291850f102e 0x128424f849d1c22 0x187c3ab88230f02 0x54c0ac8bd514de) (w 0x5c62fc81570dce 0x24645e7815d191d 0x2cac11685e30986 0x148c47285ff102e))))))) (q (q (q (q (q (q (w 0x85c362813505de 0x54c5ea849f0406 0x3844404815702b2 0x34f2116c4a1093a) (w 0x4d44318523173e 0xc2c18386c5076a 0x55c0ac815317aa 0xc1e411839b1012)) (q (w 0xc1c1d7850f0fb1 0x127c116852b0eae 0x206c0ac815702a6 0x29bc250849d1c22) (w 0x5640a98bd504ca 0x19ec3c0422d82ae 0x54c24f849d045a 0x36c2116c15902ae))) (q (q (w 0x2e7c1a189191a7a 0x145c40d87d903a2 0x205c260830f1aa6 0x55c0a9849d02b2) (w 0x2c44048455093e 0x24740b887fb0a2a 0x2c40ac815702a6 0x128c24e86cb045a)) (q (w 0x1fec22a84da82e3 0x206c3ec81d1069e 0x202424e850d0a26 0x5640a98bd5058e) (w 0x24740b8879b02ae 0x208c0ac815702a6 0x16f46a9881a83a3 0x12740ab81710942)))) (q (q (q (w 0x171c044869c845b 0x206c44682a8860f 0x2e742f285d70be2 0x29bc18387570446) (w 0x57411686450f02 0x12740e888170986 0x1e6c16384a1093e 0x54c48e8bd502e2)) (q (w 0xbfc0a9c15902ae 0x2134063863c82af 0x5c66e3880a82b3 0x7460588d531a61) (w 0x1e32116c7f51075 0x1c720c6c18d1c72 0x243c202404b8096 0x182458642ff8902))) (q (q (w 0x15942a4822c860f 0x3e43bb430b8ac2 0x1a343be878b0ef6 0xd3458541c5838a) (w 0xc360a9830c876b 0x21f2202c1531459 0x54c30c449d82a6 0x56e0a9815a893f)) (q (w 0x21ea236c15308d9 0x54c59044a182a6 0x13060a98b748947 0x103226dc1531161) (w 0x54c4cd440d82a6 0xdbe0a9836e8a47 0x31aa2dec15313b1 0x54c3d045c782a6))))) (q (q (q (q (w 0x18660a98a288bf3 0x20aa14cc1530531 0x54c449461f82a6 0x19ee0a988d68c7b) (w 0x33aa346c1531bb1 0x54c115469d82a6 0x6260a981888457 0x30ba362c1531c15)) (q (w 0x54c44a46e782a6 0x14fe0a9853e8eb7 0x69219cc1530671 0x54c00241a582a6) (w 0x16ae0a985aa800b 0x249212fc15304bd 0x2742ab415382a6 0x1e061eb89608aaf))) (q (q (w 0x28c4bb8843144d 0x36ac05b479b822a 0x31b23d0c361016a 0x1f660588d530a2a) (w 0x1fee17a82f716e5 0x16aa404c4250db9 0x143c3df45ab8156 0x206e59f87c0902f)) (q (w 0x21c06d8d6b03c5 0x231c38f482380fe 0xafc4b181110246 0x19243d388230dee) (w 0x10ec32188d90c12 0xbd417987c308aa 0x191e32385429047 0x3843ef83d70dee)))) (q (q (q (w 0x1f3c3e687c51046 0x208e40b823d1aa6 0x158c20d84231035 0x15243fd895d0d12) (w 0x1f343e287cf050e 0x1b72415c8170f4e 0x20ac411483d813a 0x18dc41e8afe9047)) (q (w 0xbdc11185390d02 0xa144e5482b85ea 0x18e42f586dd129e 0x136402e883d15fe) (w 0x205c4118d530f4e 0xa8e1518848907b 0x1b741428c95068e 0xd1a43dc7a7068f))) (q (q (w 0x18e430488870bd6 0x20f438f80a315fe 0xd1e411878f0f4e 0x2acc42a85650f99) (w 0x1ae410f820b0b6a 0x16c7028c231172 0x129417c873f007a 0xa1459f841b1aa6)) (q (w 0x1e3c1a387c10dba 0xbe63d388171046 0x2ec05e80f50dfd 0xe6c1d78a210272) (w 0xdb41cb83f307ee 0xc743e282f9093a 0x25c07d8b3f0836 0xd1c3e086dd0236)))))) (q (q (q (q (q (w 0x1e9c40b88230f1e 0x3d42d5871e81eb 0x205c6a983470f82 0x4e608e86dc81eb) (w 0x1b7217cc68d1891 0xa021a3c2c5153a 0x1fc441c8c15039e 0x1e3a140c3d1091a)) (q (w 0x1f0a1b6cdcb161a 0x25743fd82811b36 0xa1c1b685ff11b2 0xbcc3d387cd0f9e) (w 0xa0607a87c905ea 0x2574344897d0db9 0xa0614087c487e7 0x1f3c3d38e330f99))) (q (q (w 0x1ae410b89a90f1e 0x18e401e80470c12 0x1f040518aff1c12 0xbc43e281390502) (w 0x4e607a87c905ea 0x182444385eb10f5 0x1f040518aff0c72 0x2c243ad43f7967e)) (q (w 0x2cc40ab449d891a 0x1f0c18e834f0d1b 0x88c41581b70f82 0xbd417b83f7093a) (w 0x1efc0ee80f50f92 0x37bc17c41398272 0x1f2409c878f0352 0xa043e041b781ea)))) (q (q (q (w 0xbc44d4803d1c12 0xa0607a87c905ea 0xa043c780bd068d 0x1e9c0db86ff022a) (w 0x1fec4af836c822b 0x1f343e7859b050e 0x3d43e481a90a3e 0x1e9c10b86b9023e)) (q (w 0x4e43c74115822a 0xbdc4d74115822a 0x24bc63a411f85ea 0x1f0406380a30882) (w 0x12746818b3f0f86 0xa8408a82f505e6 0x4e607a87c9091a 0x4e40dbc5170f7d))) (q (q (w 0x4c209cc1150eb2 0x206a098c2f505e6 0x197c08283390146 0x88c157819703d6) (w 0x1efc341858b110e 0x1f0c08a87590a2e 0x47c34086410262 0x41607a87c90272)) (q (w 0xfbc236831902ad 0x2f44e2844b0dfe 0x1f0c1a781050176 0x190428b87bf0262) (w 0x1f2409c811f0d02 0x41608a875901ea 0x382437f81170f89 0x239c18c87c108da))))) (q (q (q (q (w 0xf41f7852302ae 0xd3c37389c50896 0x3d43e482f505e2 0xc341fc81a4823f) (w 0x123431d8af30e9a 0x2cfc18e868c8273 0x38408f41a5869e 0x4543ac85170f7e)) (q (w 0x1f12082c1050f1e 0x28c3b187cf08aa 0x1f0c17a82f305e2 0x11541f2411f820a) (w 0x1f3c3e28b830503 0x2cfc20d82f505e6 0x1f0c07d811f0f82 0x4543ac81b7020a))) (q (q (w 0x215c3a98540820b 0x76c2b184cb0a8e 0x18e447f85eb0d12 0x1f1414384230806) (w 0xbd417887a70f9a 0x1f0407a87c9091a 0x1efc24e8b3e822b 0x45401b87590a2e)) (q (w 0x3d43e481050e3e 0x11544c486dc823f 0x1f343e287cf058e 0x12340a987c30f4e) (w 0x47c3c780f50f92 0xfa41b64115822a 0x2cfc3df85170eb2 0x158c20d84230f82)))) (q (q (q (w 0x1a0c4ae86090d12 0x1f3c14387fb0a92 0x4543d387cd0f8a 0x3d43e481050e3e) (w 0x1fec2a483f281eb 0xbd41798d9a820b 0x1f3421886dc822b 0x4cc36e411f8f8a)) (q (w 0x21d44ee846c85f3 0xf921a3c3d1069e 0xd1c3e184550232 0x12bc37f85130f7e) (w 0x1e9c17a82f3023e 0x1f2208fc7cf0f8a 0xfa63e3811f0a1a 0x1c7c04981111951))) (q (q (w 0x1efc647826d06da 0x145428984ad0eb2 0x1a240ed850d0f92 0x18e447f86090bd6) (w 0xfa43e084230806 0x1f143e78287020a 0xbd417887a70f9a 0x303a07ac0f50f8e)) (q (w 0xd3c25184f90176 0xbd41788172820b 0xfa62468b9482e7 0x22241f9c3d71389) (w 0xfe62a387b887ef 0x249c04180811071 0x147e6a987c88947 0x47a31dc8090805))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c3e686dd052a 0x138208fc7a70272 0x47c43b80ad1102 0x1e9a08fc0f50eea) (w 0x243c1e042f985f2 0x1f3439fc1730d1b 0x1fa422782f90e9b 0xbe608f87c10f8a)) (q (w 0x3152283c5071191 0x1d4e28384f90caa 0x108c3d3853d0f9d 0x1dd23adc1730e7e) (w 0x1ac43b1c0f50036 0x1f04091875b04fa 0x1f1417c871f023e 0x202607a87750f4e))) (q (q (w 0x147c28b8ad90f7d 0x1cfc22788090eb2 0x1c7c091811f0f82 0x1f343e287a705f2) (w 0xbe610a81fe823f 0x2934387822f02b5 0x1d6424686b1182a 0x1dd428785170f92)) (q (w 0x5ca387c7bf01ea 0x1f3c3e28115125e 0x1f043e6811f0f86 0x16ea0b9c70f167e) (w 0x8ec34745bb845e 0x1bb424f80830b76 0x5cc07a8775091a 0x6bc12c85c68b77)))) (q (q (q (w 0x8bc0aa8909035a 0x1ac40d781ac8d1f 0x150c1fa88b714fe 0x554117868f0106) (w 0x6b660d829e82ab 0x6b42e980830f0d 0x38c46a9816d0d62 0x5cc07a877502aa)) (q (w 0x1cc20aac5bb0f92 0x4543e2417398e6 0x1e3c45a85ff11b2 0x9f4101821302e6) (w 0x1e9c0b686b103f6 0x47c3e180f50eea 0x1f240aa8d530f9e 0x1d8c3e6411f8b76))) (q (q (w 0xa0208fc7c5023e 0x1f0c0aac7cf0836 0x1f243e381a5167e 0x1743ac8d530a2a) (w 0x1e3a0b9c2f505e6 0x18943e7827d060e 0x1d641c48c6f006e 0x144c28b83a10f8e)) (q (w 0x4dc35c81730f7e 0x22b4084803d0222 0xbcc17880af019e 0x6b607a87750f4e) (w 0x1f3408f87fb0f9d 0x109420186330cfa 0x1f0417a82f10dba 0x32ba0d6c7c5035a))))) (q (q (q (q (w 0x5cc25041af826e 0x1d6428b87bf02e7 0x3d43ba80af1212 0x1f3c233874c8503) (w 0xa043e087a7025a 0x1e9c0d686ff025a 0x27a43e642818f8a 0x4340d687c5049e)) (q (w 0x14543ac80a900ba 0x144c3df80f50eea 0x93c14087c6849f 0xbc431d87c0849f) (w 0x2bc0b9428185ea 0xdb20b9c0f50eea 0x2e24183c7cf04fa 0x143c28b87c90eb2))) (q (q (w 0xa0405781730f7e 0x5ce07a87750f4e 0x21041bb81050f1d 0x2ec22087c301be) (w 0x1d64054805d124e 0x144c28a87c90f7e 0x5cc3e384910a1a 0x18242c586370c82)) (q (w 0x87429c86830d02 0x6b437f812d049e 0x1e9c17a82f705e6 0x1f1408f80f50eea) (w 0x4b61628d36820b 0x1dd43e2801b0f99 0x14a43e1417381ea 0x23e42508280835b)))) (q (q (q (w 0x370c049863f007a 0xbd417981590262 0x1e9c082871f0246 0x1ae2098c1730f8a) (w 0xf40228377075e 0x2712022c1050e3e 0x24c04180ff0176 0x93e017861882b3)) (q (w 0x362c08086ff0176 0xa0431c8887008a 0x4c43e1834f034a 0x1e9c082871f0246) (w 0x1163c781730f8a 0x4c61a684050891 0x622022c045036d 0x357458a832512ae))) (q (q (w 0xd3c07a8775138a 0x11428b87bf01c2 0xbcc0aa8b3e808b 0x41438f812305ea) (w 0x1f0c0b987c50f4e 0x454497828082ab 0x145c3df81550f9e 0x1163e280450f86)) (q (w 0x221c59f8cbf0f7d 0x227c321841b0f82 0xbc422a811507ca 0x48c08f82f505e6) (w 0x1f143d381050e3e 0x1f3c022809302e6 0x11428b87bf035a 0x319a022c1dd0a3e)))))) (q (q (q (q (q (w 0x18cc13e867d0802 0x1f343e082810eb6 0x124c28787bf1726 0x47c17a82f709b2) (w 0x1e9c082871f0246 0x1143ac816d0f8a 0x45607a877502e6 0x5cc07a86b10ee9)) (q (w 0x41438f8123060e 0x1143ac87c50f4e 0x1a0c30481150f92 0xbd417b821d0a72) (w 0x1cdc0814115823e 0x47e304888705de 0x47c31c80ad0501 0x2424633809304fa))) (q (q (w 0x41438f8123022a 0x1dd40b687c50f4e 0x5cc022875901ea 0x32e04980ca808b) (w 0x40207ac0e11ac9 0xbe2082c04d018a 0x151430f411582d2 0x158c2a68ab282ab)) (q (w 0x110c2de41738aca 0x2fa45b7815a835b 0x17020dbc1a91b2a 0xfbc2de4281869e) (w 0x284c07f42f188de 0x204c40e8bbc85e7 0x298469442f5857e 0x114453e42f788aa)))) (q (q (q (w 0x2caa17cc04508a6 0x363a183cb3f0682 0x9dc5fe4341815a 0x127a1a6c0a9019e) (w 0xdb624683d5114a 0xf963d78bf90f59 0x50c1f7c0930941 0x40c2f389488803)) (q (w 0x38e23380e2880b 0x8560a782151215 0x29e401e80bb036d 0x240c07f4441969e) (w 0x2e84533444384d6 0xb7c0d38b1088df 0x21d41b983768943 0x11cc25d848f0672))) (q (q (w 0x21c042807f0326 0xbac0be82408327 0x906304858b05da 0xdce02285670499) (w 0x1342239c8670781 0x260c424451f8cce 0x5b41c8894e8a8b 0xf3418645bb9b66)) (q (w 0xed62368449076a 0xf3667788df0259 0x23a2e0c16d11e5 0x210c5a7408f8432) (w 0xccc2d945e792c6 0x34a412282f88c4b 0x2154324856308fa 0x291c2da85b1064e))))) (q (q (q (q (w 0x28c53c88fd1442 0x91419682f88c67 0x158c2b2847d1a52 0x16d42d888550c92) (w 0x18de07f8a210886 0x1602000c0450001 0x1142c14581808a 0x18ee0228a2a8b07)) (q (w 0x1852180c0450601 0x11448d4615808a 0x185e02286168c7f 0x15d22e1c0450b85) (w 0x1142aa4575808a 0x19f60228a768aab 0x2d820bac04502e9 0x114018468f808a))) (q (q (w 0x19d602286748063 0x32ca35cc0451559 0x11466246dd808a 0x1bfe02287ea8ddb) (w 0x502387c0450eb9 0x1142e24141808a 0x1c7e0228ae08b8b 0x177a39bc045155d)) (q (w 0x11406445df808a 0x1836022860c8193 0x93239fc0451bb5 0x11402a424d808a) (w 0x1d3602289e480ab 0x8920dfc045037d 0x1142b34225808a 0x1d660228cda8acf)))) (q (q (q (w 0x11a20c1c0450305 0x1143d04469808a 0x1d6e10e826a808b 0x151c32985430bd6) (w 0x2d4074847c8ebb 0x16d42d885a10c92 0xa1404b8a9d163e 0x3ec08940e98246)) (q (w 0x16860728d128227 0x22023b1c0fb18b5 0x45c6144775815a 0x15a608e8568822f) (w 0x362a089c1131a2d 0x135c284478f999a 0x28c47d8a7889af 0x1e8623389648a13))) (q (q (w 0x1e9e7178d5f0e65 0x1edc3cf8e331065 0x160a3dfc8350f0a 0xf4422447c1809a) (w 0x25ec2ba863e8f87 0x1f1e4a780b08f8b 0x6ac0a788d109ad 0xc0c1d4865f11ce)) (q (w 0x2d342b1414f8696 0x3546ae434b850e 0xb0c16887a50e26 0x1a6a168c2bf0f7a) (w 0x4d60338c31026a 0xea60b6805b15d9 0xa615480290555 0x11f226bc5ad05d9))))))) (q (q (q (q (q (q (w 0x23fc466840718d2 0x18322d6c5ff0c0e 0x1204197800308a6 0x233405b80b508fa) (w 0x110c01185e90b46 0x25c08e876904d6 0xc06280448047 0x3fc45c847d0902)) (q (w 0x168c2dc88cd016e 0x28da001c097023a 0x8a406284530a5e 0x16642ed85750602) (w 0x1c1f5808d0b2e 0x47405b80b5066a 0x1f142ef4007848a 0x3140058453065a))) (q (q (w 0x3fc45c847d0902 0x167c2d285b10ca6 0x15941368245000e 0xc34885e912fa) (w 0x10c408e80970046 0x1e4d587e08007 0x32440888057112d 0x8e5c18127046a)) (q (w 0x251c0928059112d 0x8c5c181330222 0x1ef2011c4c51922 0x3712022c7350246) (w 0x902046c2ad11ba 0x2ac12f411d8382 0x4ce0ca80b0824f 0x110a0cac4a90a69)))) (q (q (q (w 0x144c6994229812e 0x8a2120ce371a46 0x22fc5c442298516 0x22bc4d382ae848b) (w 0x8a6111822884bf 0xcd64dd88bb12c5 0x414527870f0305 0x1d4441285b9119a)) (q (w 0x37b436c410588aa 0x40a0c1c7a319ee 0x11fc31f83810e1e 0xfae2dc88cd1b12) (w 0x1a441778ab30ac1 0x18fa1f5c3eb0c0e 0x31c3c644a98c1e 0x11545a244c58f5a))) (q (q (w 0xf4c06b89c48a5f 0x97412985428b2f 0x57c3b3853484a7 0x9761ea848882bf) (w 0x122621e8acb0aed 0x7fc100818f0d39 0x11602288128403 0x1522ccc41b167d)) (q (w 0x1764058405582c6 0x167e10b80b082c7 0x4445c18bf30249 0x4de09b8bf28bb3) (w 0x103620b840d0831 0x11dc1cb830f1be1 0xc9c24045db8736 0x118c376873f0812))))) (q (q (q (q (w 0x2d3c005826e8bbf 0x183605185b10bc6 0x377a32fc5491939 0x1d6c2a1469b919a) (w 0x11f43ae8c9c8d3b 0x1d762f5826a8eb7 0x158c3b3c5491069 0x111a3b4c60310aa)) (q (w 0xae41db8689043a 0x152406c8c250ac6 0x20d467389430f7e 0x9943b48963057e) (w 0x111e3db89f7089e 0x1fda3b4c22304dd 0x1c143d688051522 0x1f2610980b08f8b))) (q (q (w 0x2c20d1c1a30161 0x31f42fd47cd97d2 0x39c40147cf9132 0x12e02587ae81cf) (w 0x1fae120888b1a45 0x1eec3f085690e65 0xdfc34d85e88ad3 0x34a234dcdf318e2)) (q (w 0x38dc445455b8ab6 0x35d23fdc7910fc6 0x15a43f947eb8fd6 0x12ac25a898a8ad3) (w 0x94419782f8896b 0x11f46948cd313da 0x192434480b5016e 0x287431c88ff0b4a)))) (q (q (q (w 0x2c205ac09d1c32 0x6dc05842518882 0x55416f861e836f 0x11066e5871a82ab) (w 0x15240ba8ab504cd 0x257447f8455077a 0x1202133cd290c92 0x219417e81030702)) (q (w 0x23e41a584068b4b 0x251a1a5c8550b0e 0x2922208c0b10822 0x18a431f4587876e) (w 0x2e0405847f395a2 0x205e60380b09013 0x76240dc8590fed 0xb0c0de41d985ca))) (q (q (w 0x2842c08575029a 0x18244438baf0206 0x194424080c30ca6 0x1dfc0ea86b30742) (w 0x1e32411c7770e72 0x28c6a187910b4a 0x23e41a580e69057 0x2e72073c8f91b3a)) (q (w 0x20e6265856510d2 0x1e923b4c0a30ed1 0x1e543c88d4301f2 0xb1c39e40f98286) (w 0x108c2a482671a1a 0x21060518d06907b 0x26f4051850d0f09 0x84c3384843838e)))))) (q (q (q (q (q (w 0x110671984408427 0x1922100c2011711 0x2262338c75b1416 0x1d6e22a847388e6) (w 0xf72319c2870c65 0x9b424083270026 0x178c46684091776 0x181c29e84630186)) (q (w 0x38cc12a88450bfe 0x1e22009c287058e 0x1dcc3b8890d1046 0x284436643278286) (w 0x4a411c7a30e66 0x28c2d287d70e82 0x4bc6bc8a3b1a32 0xf0203ec07d118a))) (q (q (w 0x28c22245a59606 0x4e2118012888b 0x2a92076c0ed06b1 0x36645a741d783ae) (w 0x5b4122820090b3 0x29441b6831e8403 0x2196246816d1b66 0x1e2441d82c71375)) (q (w 0x24c4b848698f76 0x1eb408d86e290eb 0x1d8c43a8c868237 0x21ee03082008ec7) (w 0x34ec651841b17b1 0x152422a86b104fa 0x1e5c3d180f90f4a 0xe1207cc16d06f6)))) (q (q (q (w 0x204a43ec8110646 0x14ea440c37b196e 0x16cc2f883530bc2 0x34ec3fa45e1909a) (w 0xabc161821d02e6 0x9f40cb82eb05de 0x293c10b86b103f6 0x178440987511102)) (q (w 0x17c442a85ff0c92 0x21342d985b50b62 0x21f40b68019094a 0x145c05880f9018e) (w 0x214c033820e9103 0x1843a8882502ee 0xb040ad803d04fa 0x8045c482c70586))) (q (q (w 0x22040498971048a 0x641bd80fb0ad6 0x2c407c80c702da 0x339c1c248818a2e) (w 0x31c440888b9772 0x2c4287837b01f2 0x10ac1f540f98a2e 0xb3c16980c5085e)) (q (w 0x11544b2838517b2 0x1dc46f087a50a92 0x1e6439d878d0f46 0x3b2062c4a50f2e) (w 0x17a41778b9d02f2 0xb0c16081050c0e 0x88c14383350886 0x11543a888250f16))))) (q (q (q (q (w 0x4160638517070a 0x1df41f5c2c70669 0x41606381051026 0x1ef4440c4550709) (w 0x21f4082888d8f5e 0x129407c80c5018e 0x1782062c0fb1706 0x3e606382c710ea)) (q (w 0x5c4328d191682 0x20ac0a141058162 0xc36c45e18f2e 0x1e9422a81171057) (w 0x1cec3d187711bc2 0x31408287970f32 0x1e2a08bc37b0a2e 0x18da43ac77d1102))) (q (q (w 0x209467d86f1012e 0x18dc1b687f49103 0x50a31bc8251026 0x223e05187f586da) (w 0x31c44783530c6d 0xdec4454637850e 0x18dc446488b8a1e 0x31c43e88751116)) (q (w 0x145c0628105022e 0x219466040c586f6 0x85c0b686b103f6 0x3ec5c180c4820b) (w 0x2fc414a8754818b 0x1d8a08bc8030dc6 0x16c4488846901ca 0x17fc3008433085a)))) (q (q (q (w 0x45c14a8b0d11da 0x20142a482c70dc6 0x39640187950ff2 0x168434786ed08d1) (w 0xcd419883e11222 0x23b44b28601013e 0x38cc6fa82c7104e 0x1dec14388050a92)) (q (w 0x1e543fc874501ca 0x4c3fa40e59006 0x2014432877b111e 0x200c08d80e50fee) (w 0x1fe43ca87ad15d2 0x145c05880c50e8a 0x38cc3f140c586f6 0x1ea43c887e10eee))) (q (q (w 0xf459681d081cb 0x23e42ce83928237 0x288c2da83430736 0xef406388a31b86) (w 0x10b62c9899683a3 0x108c11182871915 0x30fc1cb459d921a 0x2ebc1618dfc8ec7)) (q (w 0x18242ba8581037a 0x18c43598653007e 0xf43b1839b075e 0x1dfc39c80a103a2) (w 0x16744208d070efa 0x6f61de80c701f6 0xb1c07c83350eed 0x38a43f087e30822)))))))) (q (q (q (q (q (q (w 0x104607d87a90f22 0x1e5c22a8e2517b1 0x15d63d18b3f0836 0x1b647128c891201) (w 0x152407d85750286 0x10443c687a50f46 0x3e40584575818a 0x1eec41d859d99a2)) (q (w 0xebc1c58a228ec7 0x91448e438b8736 0x24cc07c856b015a 0x2d0a056c31d02da) (w 0xf46e187f5876e 0xe2c47383970686 0x31c05680b119a2 0x2b659f841b063a))) (q (q (w 0x2b6056859d1025 0x2b43de87f507c9 0x2b659f841b018e 0x11d436d859d0de1) (w 0x2b606380ad0286 0xe2e3db859d1069 0x50c0ff803d03a1 0x2e4c2928813045a)) (q (w 0x640b680f90c8a 0x124c1c585111aa6 0x10442ba8763015a 0xf420040ad818a) (w 0x16e4451884d1132 0x31c3c488690bee 0x1bc41f586da83a3 0x7fe59f82630452)))) (q (q (q (w 0x6f43b987cf0f79 0x31c0e881ff0286 0x31420880ad0aea 0x203421188fc815b) (w 0x1f8a0dec8330f0a 0x1b7a0e8c7a90b3a 0xb1c0e88777153a 0x1ea43c88e290fc6)) (q (w 0x193a0e8c0c501f6 0x19a4186831909a6 0x7fe2468b090476 0x1006056886b03a1) (w 0x47c049823b1211 0x350c694441182da 0x104432984758f2e 0x354c3d286b104fa))) (q (q (w 0x7fc3c6879f0802 0x2ac22bac0ad03a2 0xe9417c85c30292 0x11f4318845108a6) (w 0x8b440985630aca 0x194c34988251076 0x9f407c84110d9e 0x7741d486b1002e)) (q (w 0xe2a07cc143094a 0x15d420080f91aa6 0x3e605681d103fe 0x1e6420d84af1055) (w 0x1dc46f087970e76 0x5263c687a30f4a 0xbe659f8a9f10a1 0x24c51083531025))))) (q (q (q (q (w 0x148c1e386ab145e 0x127420d82f90736 0x234a1c5c0c7167e 0x11541db839b0eda) (w 0x106c3d783e505f2 0xe2c3de80c7167e 0x2b459f849d0292 0x15fa0a4c0f903a2)) (q (w 0xbbc42481db0302 0x18242f5885505a6 0x194c32682550aa6 0x1e5c23a8455193a) (w 0x1e8c39d87990286 0x1e343d287711bc2 0x1e2a17cc0f9015a 0x166a1c5c83b0c6e))) (q (q (w 0x193c1cb81f70a36 0x73c0ad414b8296 0xc341e3c3cf000a 0x2c2460a814b0632) (w 0xf1c291414b891a 0x52e2468c150296 0x8b440986330f15 0x28c448943c7904a)) (q (w 0x290c19183c71b0a 0xd0c45185b3125a 0x31c1cb8393007a 0xf1e1e3883a87cb) (w 0x1e2419186251131 0xccc3254401818e 0x24343be84551a52 0x28c1a94333818e)))) (q (q (q (w 0x1004199828708a7 0xc3c0de83c7058e 0x1eba0dec0c707ca 0x1dcc3de87bb0eb6) (w 0x50c0dec1bd07cb 0x5240a582f901f2 0x1e12200c0ad03a2 0x3ac48943338666)) (q (w 0xb1c19980a306a6 0x2882199c0c7078e 0x1eec3d780a30846 0x10041cd83330ee6) (w 0x50c17c80c70296 0x3e40e880ad0292 0xf94668838a8297 0xe6c1998e3c8717))) (q (q (w 0x50c17c838b037a 0x2b40a580b10292 0x1fda056c0f903a2 0x20143ca82c7022e) (w 0x18a41e1801081f3 0xe9422f863f0c1e 0x84431883c10746 0x50c40187f90fee)) (q (w 0x104431c865310d6 0xea435886bf04fa 0x1f4c07c8805094a 0x3e40ff87ff1aa6) (w 0x2b43d680c50fa6 0x106c0ae883881f3 0x52659f8b931656 0x37d43aa859919a9)))))) (q (q (q (q (w 0x3143e98805058e 0x3e43bd82870f2a 0x52e05687ad1006 0xe5c1b881f50a55) (w 0x275c1cd885111ce 0x1fdc2658d530902 0x106c24e85650ffe 0x1fda0decb3f063a)) (q (w 0x6f40a18cd50026 0x180c3038855119a 0xa1c0a588051c66 0x1eb440180f90ef6) (w 0x1d143fc87d30f2a 0x2b611c80c5015a 0x16c10b80770729 0x2cfc6a14077875e))) (q (q (w 0x2cfc0a140c58836 0x52e20d842301f3 0x1cfa0dec2010161 0x5bc41d41d18b0a) (w 0x85c0b686b103f6 0xe74231847e82df 0x9140bb891c83eb 0x20941608093041e)) (q (w 0xbac08f82d10ea2 0x15ac13e8b0d05de 0x19c0ee816d0d62 0x35842b141778c12) (w 0x24c3018d5510aa 0x350a100c94905de 0x2d22168c41b1a96 0x113c08f80931aaa)))) (q (q (q (w 0x158c5ec818d0d26 0x1ac413e82d10eaa 0x2c40b687a50a92 0x1e443d187970a2e) (w 0x120208fc0ad0872 0x36042d88649120a 0x1f8c40986cf1862 0x1a3c37642d18126)) (q (w 0x1abc36180ff149e 0x11c2d888cd08fe 0x17fc303838100a2 0xbe61638b0f1182) (w 0x24e403f808309f9 0x14944608645007a 0xb441638c4b0406 0x3ec0b6887b0126))) (q (q (w 0x1964007858085a3 0x14cc153848703de 0x7be22483b70a6e 0x25744888b45089e) (w 0x180405d80c30baa 0x2ea44258c1d0bfe 0x82441887e3058e 0x1243a087e10d76)) (w 0x3ec16880b10a2e 0x47c05684d9094a 0x93 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363152390),(1,164713282907300581937537245383196120678425),(2,1058472920119418994),(3,113254932619319),(6,69823841746828046554751146),(8,846849518089030855946956030024),(9,1393961288191071237026515345867653634431639574),(10,170158797597620390137328398109107162447898),(11,127005874454574),(12,1040432126954569774),(13,126456119107681),(14,13423141001),(15,15705358542),(16,945857638520127602),(17,794657),(20,1414163272303001611),(21,1712192),(23,127007486197961),(24,247603725368623709387250311174),(26,1058448728380383377),(27,118210050777247),(33,309521583664748077784295014425),(34,10604216353),(36,39050758122887865290762930276163387423),(37,1058445978594336832),(42,2089281324446677868804461815783434),(50,1058466318552809536),(53,777500097263769103972054827067),(57,121510330515570),(58,62871780364736984255660168),(59,70729798219253672662245521),(61,932347938948333688),(62,38884097513655848095231757461201018912),(69,968376734893424754),(70,284754017687187867269845041178),(71,66497672402373436857565324),(72,309521584070553915114050027549),(83,9664208929),(86,127008224264223),(88,1425454),(90,164715609056293214608402239853931062886425),(92,710640149700285549333606301718),(98,1040445325859037242),(100,14942272559708702466054),(101,1040432130980995095),(102,91269197053998),(113,309521584070576445756839034909),(114,11806844050964147191840),(115,1042411407431183614644270325782),(116,240186966387719739778397323289),(117,309514329630138465305336471574),(118,421967084667289578646179748031015021772834),(119,69823362131476081516896302),(122,1058466321506164911),(123,6369444191570174390306302847287351),(124,127008090218582),(130,69823066979073350924640370),(131,12986944725439192760337),(137,8043600157037895843871),(138,127005338443918),(139,539779640303476792617165357088),(140,6510092321),(141,8634008580482264195087),(142,589388003217035608222901295356299104829472),(143,4685746705961524082966002974064671),(144,102816082419832),(146,1277985),(147,127008291610783),(148,85771571175457),(149,94904919883651758474739738),(150,11584848044704326213661),(151,15705161792),(152,581898317464849825275187888282),(153,8560329682881566801966),(154,510068776465049429567603081233),(155,118208171581585),(156,1058472920723677298),(160,247605841542286926641138581510),(161,1753174),(164,4685796232328693161147684136353847),(165,1040445321497026649),(166,14905419600110310195234),(167,8670938102376586231982),(169,124259512541298),(170,68613440133636077340803186),(171,116562125734086),(172,86446867058562757462065183),(173,12081004712),(175,276895188119542529707702894009510433681369394770706466),(177,113810863169582),(178,10847144907794660253702),(183,38385819549493181172392164825825239071),(184,15705358432),(185,62476170258210127769589112657001414690),(186,156547503123621811077211596800599508926496),(187,71949232210099042726574724512263438367),(191,986406528108871734),(193,56219330693605102522392608),(195,6369444173129812637842476311650351),(196,842274846687944858),(198,12483526717),(200,70730646931632093518160014),(201,8486488680432690905202),(202,111829918476949987696984103),(206,8633913962000344662043),(208,10994736874783114616842),(209,102815948431406),(210,1058472920723677391),(214,8154447287109207810198),(215,788217356501598353),(219,1058448727105191982),(222,1040432129304018990),(223,47688082829932397421023843468236267546),(225,15436726296),(226,65894058047274018363072559),(227,128658296782878),(228,128452353101016640017219596),(229,1032479775902164654429017956383),(230,102816619053134),(231,127008761045161),(232,2028481147634597968364542093492258),(233,1058448728514576504),(234,7600878292668978028559),(235,15791448868271919063071),(236,52174531574135881825906638357912756270),(237,113643491624268673533354039),(239,927820696128839695),(241,106393220434204796455190560),(247,152224338378764218405879770570517605478549184801151472479470993418),(250,12987070831176561827872),(252,792729752825061391),(255,1058472919918108786),(256,249114276521498285709368750770258438250510),(263,247603725700719154157431570448),(264,119852807954519),(265,1035930730847658157),(266,8634121175972521042089),(268,103916131229846),(274,17531416866987304116371462),(275,1378164161762459699),(276,299616248301339463385859964953),(277,6899906540717217235110),(278,14362312793),(279,100617462112370),(281,102816485367922),(282,1277980),(284,270367),(285,12282388594),(286,12550824050),(288,1035947774887862365),(289,69823398970913880206139424),(290,1040432131384664214),(292,15167873138),(293,114859759342597481028821024),(294,14315123814493300858897),(295,8523382164185217736858),(296,708172733762614003680923615263),(297,115461137539186),(298,299610809352780439751368302624),(299,8671005660764881961024),(301,1035947773344825441),(302,134154848264306),(303,52178486814857015110190098567072727066),(305,14564114486),(307,170161290366645055612344402610657182367776),(315,100615985537169),(320,8670956121173276180594),(326,11806208973589042167833),(328,124258908258418),(331,2028399433919380983149711151349784),(332,8670956116774760267930),(333,1515702),(334,11806208971939372072977),(337,767549120744280908782603853851),(338,16443449533),(358,15705358456),(365,12987543773460409483296),(368,309521584070535900715809177632),(371,128658297241686),(376,995415378846384278),(377,18136064199188913963876374),(378,102811988394045),(379,37783211994024354503131168),(380,196023414988306440553574660794240089710614),(382,106690950599804599530684447),(383,240186967199498103152342990870),(384,1805998431794724936),(387,1040455773166624969),(389,13872915380278011953208),(390,14228750536),(392,3579060206902842753046),(394,12027736546106405347334),(397,119861063303371),(400,64681995983901793487945753),(401,14630715485),(402,14161477815),(403,35561027524193557896337271968697155615),(410,299616248522722925113529073690),(411,8597025012095827361942),(412,1058466323519627468),(413,37783396492989738965942327),(414,1012672734756945604285275889698),(415,127007620407462),(416,1040451924875927735),(418,12765628834200420605963),(419,8670956121173276205170),(420,936862535235526815),(421,1042382087327481035551121268758),(422,927842140230508701),(424,129757942775889),(425,309512515282083774287235506198),(426,986402129592967232),(427,8523413693231168676015),(428,767611684168065468537604784168),(430,96722736381093845670412320),(434,708154901664426648692720926751),(437,29319808829440772280672285),(438,129208120172658),(439,121510599155912),(441,389299645075102643614248539636182877913105),(442,127558181560496),(443,1058466322915647630),(444,1058448728715903022),(446,284755831075917288663650066470),(449,2535600816705977789725482202652727),(450,29319845736435318991872026),(458,70729798219254223424815249),(460,4665493998454194643506903682244640),(467,15168397426),(468,1040445325658415249),(469,26599578080260235488075790),(472,240186967199484584104573526038),(474,1058466322378367130),(476,37783211944482009621430304),(479,916177787546131378791089078322),(480,12987052816778924843040),(481,1522279352254496851),(482,120960977182834),(483,35560540592837951690526592687690473498),(485,120409074098346),(486,29318849468124207614500886),(487,14295916658),(488,120410953375858),(490,14430134386),(491,14698569842),(493,103375628089504463476801558),(494,247616118444883924500302872582),(495,57491484122092335728539755907505143818),(500,71032915266509249380204658),(501,309521584070432314625576140826),(503,1040449725315268631),(504,29079742750146929419105613692732178458),(505,1058466322848104562),(507,1058472920723611762),(508,10134397042),(509,1589803657770450986),(514,160949132097927575430135726094),(518,968387732626915470),(519,8523287577596651708530),(527,117659959279639),(534,38386042693140346179744324555578466335),(538,8670987648019868508330),(544,435600479280990322611738818990461361061918),(545,16926990841650492131721238),(546,8080493622094966546455),(547,4746383463504526401794694638403639),(553,2535526531840143661294372874616863),(564,517249969361716922252418954640481151582236),(566,121510733349021),(567,1040449724912812182),(568,37783211994004011390222378),(569,2454411750218125035474440857845791),(572,916177787583101432530488442964),(573,67964488909673283996701188193312374818),(577,12214255649),(579,194620672491619),(580,309521584070553929409513275418),(581,36573585072016539659739153),(582,129208120270962),(583,15705358563),(584,15436898419),(585,15705333875),(591,1058472920253874290),(592,129205167038621),(593,71032915230462858631528562),(596,1472732059369308232),(599,4612122915974116999197),(600,102815746965618),(602,4464575984432851640345),(603,8375664083211111284851),(605,1035946125620854898),(606,56221765749391227049426976),(608,986402131404865678),(610,981886977643372571),(616,1621353597059530792),(619,284745856294081232413839851546),(621,8523382168583801094294),(622,15168135282),(624,1035948325248549047),(626,12550840477),(627,1035927981598785678),(628,3579439765654531617179110517549393493321203744),(629,8670987648019868377263),(641,1062978719843835950),(642,129207314784426),(643,129206173687981),(644,26297162157928485549760538),(645,130307833036989),(652,1819512530419695662),(655,1837526379173314600),(656,8597218666330316988586),(657,14228791503),(659,32947139636544433706827810),(660,129207314800791),(662,4422075361466498960470792552775712),(663,114852565094406982325723196),(664,15705358400),(669,94905288935630121780789279),(670,849264650346164774728439889952),(671,8523364149783822516369),(672,134155586650226),(673,134154512908402),(674,299616551602849651702133833759),(682,36272091640008665385730100),(683,11437526309087280939033),(684,113810125013025),(685,309514329630174497402702463008),(691,963203790936997240536834424849),(692,7896134291940398866457),(693,129204361732262),(699,13651153631026661179442),(700,8670811983992618975386),(701,819740898450939932),(702,14315123789751604543522),(704,222653386407942),(705,224852409663494),(706,15089887040847405711394),(707,63774084003459423694667790),(708,106390084357094681826557981),(709,3547451),(710,37782916774058281973399612),(711,118761685926043),(713,837701420219359255),(714,3481873),(715,1058466323385409693),(719,11879456814),(720,981886975428763675),(721,3514649),(722,309521583812322030925807845408),(723,927841584031473721),(724,3579078226246335963158),(725,1040449725315539103),(726,794823699591872109683300106262),(727,86867928883230),(728,3383583),(731,103366643671154),(732,3514655),(733,579425762190501391540126408879),(734,995413729243398294),(735,32947139636544433371283490),(736,1040432130981879922),(738,14351832620417824284678),(739,8523238036351483216022),(740,15385102504420222361626),(742,262473513392659557448776220682),(744,1017933926604423282),(745,842273746773524594),(746,3383599),(747,126035128903319903525101618),(748,1761313),(749,281777395940179522902717084389051325669398),(751,67797768039999964398932169738355474454),(752,64685132245642449401413663),(753,3383607),(755,299607786041985620508739362830),(757,3547447),(758,62477407509958680832727770880264437814),(759,3383611),(760,3416379),(764,986406526230118514),(765,916113412467674390415538610231),(766,123617129618052973334986786),(772,3547457),(773,3187043),(774,124824800856404757194203143),(775,3187015),(776,120960977658043),(777,15237528551280588808230),(778,1824012830304206920),(779,1837523629186318408),(780,986399382491603098),(782,1414215499172503594),(783,6936818041063652671602),(784,3383631),(785,3481935),(787,15436726392),(788,3187027),(790,3318099),(792,12987052816778589241376),(794,15939040835254534996024),(797,1012721393541430119660534218762),(798,1058444880223993998),(799,1747451636638908488),(800,3514715),(802,1044962122311065775),(803,995410979054829682),(808,3579064710499651502097),(810,100617059385513),(811,129207314800733),(814,121508719763600),(815,309521584070576447957741535264),(816,127008023109787),(817,309521584070553912365539541018),(820,124259109585010),(821,10604183585),(822,12215115830),(823,777500097263769101223275757627),(824,3936246243149711280171542755869999340584165398),(825,11806208973589243494429),(826,299613227610234533879222730786),(827,309521584070576447957808676896),(828,1053945129088696474),(829,14228791441),(830,14942272545964605792262),(831,3449203),(834,37781108803955435071840270),(835,36574286156395326617550880),(838,12655011423452152913952),(839,15089702383366206349318),(842,963220717485135060304172531784),(843,15436021807),(845,156546007458148055864755836975851614969878),(846,93700753977060328970051606),(851,1711502556964552764),(853,1491001),(856,127005942538415),(859,36574286156377732552261664),(860,4021867635813772754988),(862,15435563055),(866,12081045679),(869,16376414322),(872,118761685704818),(874,120410080764018),(878,14942425704640249831496),(880,1032495794575179479632694444058),(883,1058466322848104590),(886,15053106169082507141192),(891,103366643630194),(895,1823983689890258959),(897,134153036587122),(900,12618117929805699014681),(903,14351814606019314769930),(907,12214345785),(911,34712057819312087065533747433459632737751801389090),(917,1059731987518848873676346228762),(920,1017916332539568242),(923,7707625169460216035147098670899272),(927,15052993577442018517068),(929,11585253399457786454071),(934,1010265462141132823407404638240),(937,8670879542385613070506),(938,309521584070535900715876286496),(939,810742502201925747),(940,2535548817784198423395765091368994),(942,1950089428668399638),(943,15436054575),(944,100616052662426),(946,846779546565165170),(947,1053908841110855786),(948,93695994163116321102151711),(949,842274297670320242),(951,102815813828687),(954,127008022913138),(956,549957784193497929607120731413282958934050),(960,1053962723153625202),(963,1098993770350174322),(967,1318505194875462800580500705722382),(969,963872582959571002),(973,26296534919090934823247901),(976,309520072249075010235386822685),(979,55011954377971918168129566),(981,1099006964489633906),(985,62266394847470969388761120),(988,16375799922),(991,11806970151753713795104),(992,15089792455358753660934),(993,990912328974418034),(994,981870486714253360),(995,1053944578527313966),(996,11879686190),(997,1058472919582457970),(998,842268248410013742),(1004,95668115750942),(1007,120960977428594),(1010,118761685508210),(1012,120960977199218),(1013,569518312129340218169608380441),(1014,8634116675671562698867),(1016,1099007517198532722),(1017,56826809262115181792102282274938617926),(1021,539804123670869737564929531929),(1024,995410978652020850),(1028,95119165472814),(1031,118209849516146),(1035,1058470170803527726),(1037,981886979790856219),(1038,103366643654770),(1039,990912328974811250),(1041,3772919418857566611633827307798542),(1043,36574286156377732552253472),(1045,253190187591095611907319254956259865255964),(1048,113257550340174),(1051,842273747041992818),(1054,20771641890459601515178759533948788768),(1055,3911169165216524091398),(1057,8634112154476527411223),(1058,19647258430245742634549270),(1059,15435874393),(1060,11437373169657520209951),(1061,19647258389713345988214801),(1063,12617998487),(1065,19647110820264355939172366),(1066,3449209),(1067,1058473471284396146),(1068,26296202859673312393682958),(1069,846779546565034098),(1070,284755528881373903497283764246),(1071,3088737),(1072,68173412163607),(1073,36574286124865180886564896),(1074,8671010159419391860850),(1075,2892063),(1076,11585374999400195514394),(1077,1040449725315604594),(1078,517286689366230118061172669833153459150879),(1079,36574286084320138245832736),(1080,711647914283884559),(1081,14362288217),(1083,1053960524197716082),(1084,309519467786282299260091490318),(1087,1053908840372248633),(1088,20605488388507886647882317719226540058),(1089,13557268573),(1090,1035945575932575886),(1091,3547423),(1092,129208119681138),(1096,1445724207648178236),(1101,10738720910),(1102,1058448728514576498),(1104,120960977617055),(1107,1040440377856114857),(1108,10604380193),(1109,34458075451054643992690728),(1110,968374535870169230),(1111,11437526296992653131814),(1113,729175),(1114,11806479192865622130736),(1115,16443408569),(1117,2629947),(1118,309514328670813196232205615135),(1120,19647258394216945615552526),(1121,711654507394080798),(1122,128656685604951),(1123,932341340871843994),(1125,1753177),(1126,3514721),(1127,1040432130981847154),(1128,129206173704365),(1130,309520072249192106574746091552),(1132,3383643),(1133,37783211921949165929889821),(1136,66196141946244982651985978),(1137,37783211917454912755327005),(1140,716150962276384814),(1141,36574286156372784414244886),(1142,36574286084320138514333728),(1143,2629943),(1144,19647073926779507122053142),(1145,100616455315570),(1146,2810167),(1147,1292563883072208918),(1148,3449175),(1150,26599578080272879938953242),(1151,3383639),(1152,309521584070549423609117614102),(1155,103916131229862),(1156,1040432131183337622),(1158,117659958714422),(1160,3416445),(1161,12214599737),(1162,113260301500449),(1163,8634062633025789968498),(1167,1035883995898322977),(1168,29319845722916825407553568),(1169,120411020517526),(1171,932341340804694166),(1172,15704899608),(1173,128658296979510),(1174,3416411),(1176,103367400765086945107173401),(1177,127006881996969),(1178,113813011112134),(1179,1044962120432017583),(1180,1040432130981970062),(1181,126457662914590),(1182,128656686170142),(1183,85766269542459),(1184,37783211921946417352228890),(1186,13824950319),(1188,19647110820264355939139598),(1189,981870487116439579),(1191,1053944579131490446),(1192,15704260655),(1193,15704899680),(1194,14631010397),(1196,544759813427198308464242081834),(1197,1053962173465280654),(1198,3383667),(1200,1053962723422486682),(1201,11806461178467179749408),(1202,37783211921949166198521888),(1203,3039543),(1206,102816753819802),(1207,37783396497499936803749944),(1208,4685689757393953241241532473016346),(1209,13873000950870357991480),(1215,86869271273502),(1216,128653464518689),(1217,1400686012351053880),(1218,66526896463929),(1219,128649974456375),(1220,4464548965583463874585),(1221,4464580488031405129753),(1224,986400482137440410),(1225,4362543159),(1226,19647221536763092773609498),(1233,96718529974000387191210001),(1236,1058448728581857422),(1238,819742001720664094),(1240,120410953302203),(1241,1053962723153674399),(1242,120960977617083),(1243,103915594293390),(1244,96218677321870),(1245,11585073225236054728730),(1247,14905428604010761609222),(1248,927808051544481870),(1249,87421577265242),(1250,1058466323049865370),(1252,1040455769877454919),(1253,1396207697464320022),(1254,1441217857966276663),(1256,1035946125889749142),(1261,936862535503962271),(1262,118211393175753),(1263,118211594494102),(1264,120410617782426),(1269,1515693),(1275,128649974784033),(1279,52780249374743),(1283,13825269824),(1284,10551929440923711389721),(1287,27808651491856696322809878),(1290,16926990841650492131688462),(1295,134702725243050),(1299,10551803340134145040406),(1303,1040449725517127830),(1304,12765709902292852490266),(1305,52782396858391),(1306,240188176272918688670088126495),(1308,123617277192009961460531234),(1309,128656686366774),(1310,936862535235395729),(1313,12765561280205473407007),(1314,113261911916591),(1315,26296202859679909463449626),(1316,26599578134303431016497166),(1318,127008761110697),(1319,12987052816778052313120),(1321,542278793642921171429886263318),(1322,309514329630174497402702397472),(1323,29319845722916825340444701),(1326,1040449725315334227),(1329,37782916774043986778521632),(1330,1067457027952148576),(1332,118211728785558),(1334,36573843362462369485094944),(1336,96768432914478),(1340,10551929453568162258970),(1341,113812742193227),(1343,16443408573),(1344,85768417288256),(1345,119854821285981),(1347,571996609764109550677863374870),(1348,927808048926826553),(1350,968390482211700886),(1356,127000640020519),(1357,113254932684857),(1358,2398346975798534291481),(1360,386275075653531635507761176635),(1362,15436726336),(1369,31738066224962816346259490),(1371,1666447868389384290),(1373,32947139645564276338409478),(1374,52174349017582079009859655311515041832),(1375,842272098311438490),(1377,120410079993883),(1378,10552235715936553009183),(1379,118207567044691),(1382,19647258443765338347929626),(1384,846853145309220565352855535686),(1385,113652309244507546731610184),(1386,86865781137438),(1388,129207382008015),(1391,932346290217803935),(1396,128657491869786),(1398,96218408689806),(1399,1540347084392824919),(1400,1053962723153895598),(1401,129207784661197),(1404,14020088505352482938909),(1406,71946777714159531832689697108019986472),(1412,129207784562893),(1413,14765744330),(1414,11806479192865622130720),(1415,11806479192865622065184),(1416,12617998506),(1418,102816619479190),(1420,126458468614234),(1421,126456051449903),(1428,932332544577454225),(1431,126456051654710),(1433,126457663111222),(1434,1058470170803519662),(1436,1103511116020621519),(1437,1058472916629209118),(1438,128655074705455),(1439,127008090284239),(1440,15705161852),(1442,14020088512500852293692),(1443,2535600816706162261670369016897568),(1447,10551929453568162258958),(1448,1022601344229814078840305811543),(1449,113808983597131),(1450,819723859510845494),(1451,122105197422654854925770786),(1452,927784407883046935),(1457,11806479223652350337056),(1458,1058460275534569670),(1459,1414228693312036906),(1460,117269494144196338226946082),(1462,986403780672577695),(1463,102816485294234),(1464,111829881506892948957519927),(1468,15704342561),(1469,1058449279075868826),(1471,10604478497),(1472,96218878656654),(1473,1294369),(1474,124807925784691),(1477,1040455772025569454),(1479,19647221500728248306376718),(1481,1040455773166624934),(1482,8523413693780991590574),(1484,7708093146764150929878369727389722),(1485,129204025663563),(1486,11437499272096421175334),(1489,96768164479022),(1492,96718677547955175890878481),(1493,36574286205931623916429337),(1495,11806461178465904492561),(1496,12349530278),(1499,129207784399021),(1500,15705161824),(1504,7600896314770914394139),(1507,26296202859679909463449614),(1510,986391134678106271),(1516,36574286124867380446691360),(1517,1040455773099507878),(1526,87421577068602),(1531,309521584070576447408052830240),(1535,119857237205085),(1540,14020088509750865256508),(1544,120410080772283),(1545,115459191160925),(1546,129207784300717),(1548,117112015798416),(1549,1053944579802652841),(1551,927827290380312637),(1553,2398324453952106733582),(1555,981871586695684126),(1560,927820696397815889),(1565,100616052662429),(1572,129205234262191),(1576,86867391995934),(1578,124806650757288),(1584,13825212463),(1585,103367622207080622914215958),(1586,118209849516210),(1587,1040432681274720431),(1591,8523364137141049614495),(1592,11437499272096421175318),(1593,8375664084311025746090),(1596,15705358383),(1602,927827290380279867),(1607,11437373169657520111647),(1608,1179681),(1611,129207784317098),(1612,777516413555760094553181634604),(1613,932341891298746414),(1614,36574286124867380379582496),(1615,15705161775),(1622,15436726319),(1623,788217906391629969),(1624,11806461196059701379097),(1626,1441217855483207711),(1627,12987489725869653237792),(1628,842268247806033966),(1629,15704121368),(1630,15705161752),(1633,96720780832567248749453344),(1636,981863890114289680),(1639,8043708243427744768027),(1640,37782289463144991374442527),(1642,8043744286519219970071),(1643,11843201539279130247199),(1644,240186664156269352916145717279),(1649,8043618185727237677083),(1651,1053962166686457949),(1652,711654509541597217),(1654,6862837367098044964922),(1655,10551974491763392094230),(1656,259998238514953939953316651042),(1657,65976536391703),(1658,113256207949902),(1659,102261091672122),(1660,981886981669904411),(1661,8322293849),(1662,85769960824925),(1663,927827291655610446),(1665,8670987648569691291822),(1666,113260301246494),(1668,1441251940679155744),(1669,1035946124346056878),(1670,37783211944481459865616416),(1672,126454440779806),(1674,15435423768),(1676,128656686399546),(1677,8486484144393913065499),(1678,15705358460),(1680,15436726368),(1681,15436726396),(1682,1425487),(1683,14020511895396717264956),(1684,12987070831177367224352),(1685,128658297012282),(1686,128658296766492),(1687,128658297274458),(1693,118209782366374),(1696,1058466322847604819),(1697,117660227149882),(1699,118210050850999),(1701,120411020517559),(1704,12482723873),(1705,1425515),(1706,116010759012502),(1710,103366643867802),(1712,945838393240854617),(1714,1058448729051619482),(1719,126456319918127),(1720,53497365842395795596451862),(1721,510079051633395754579089604622),(1722,126457663143994),(1724,15705161848),(1726,8486340029207381065789),(1728,10551893412126692392977),(1730,309512515282083774287235506190),(1733,10551803340134145040398),(1735,1040451924875927702),(1736,11843354666614263267366),(1747,126456118911040),(1750,8671005645374336917646),(1753,1040455772025577647),(1754,127008761061542),(1755,11879653422),(1756,11621840609843316252698),(1757,93469629595694),(1758,100061397123095),(1759,1414190210337841178),(1760,1044962122311065646),(1762,12765664863547799822362),(1764,2398324453952576544793),(1766,927789357228875799),(1767,113261912113209),(1775,12986944724889504055321),(1776,102266795671609),(1780,6442983481),(1781,32947139713105627036581922),(1783,127005338452137),(1786,309519768837001462063827255318),(1792,981884780364947479),(1795,846779544954421390),(1796,26297162157928485549760526),(1799,119857371389982),(1802,86445059002895917297958926),(1804,12618009843414642122777),(1806,113811198836895),(1808,2535585955985303143781221217329166),(1809,206720400851060),(1811,36574286124867378299011097),(1815,100066161795102),(1817,96718677800160054364004384),(1818,35188063330327),(1819,981897974974750798),(1822,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20440b785690ddd 0x13c4526416f81f6 0x9146aa8757089a 0x214c10080930176) (w 0x352a100c16d1292 0x2acc0b9830b0836 0xaa2153c2c30582 0x16c42f781030196)) (q (w 0x802065c2eb0bfe 0x204c3a88a4f054e 0x5bc06582c70fc6 0x7ec01e827d032e) (w 0x2bb432986930d62 0x5b40bb82170ad6 0x12408f80ad094a 0x2ec06181ee8093))) (q (q (w 0x16c426c81011182 0xbb42ff895d0baa 0x5de243847882df 0x1a3c32d862f0bbe) (w 0x13c0f582ad01fa 0x15c4227845f02de 0x23fc4ae8911119a 0x17fc30086070bde)) (q (w 0xb1c26c843905da 0x15c45b18dea809f 0x16c448885ff0ade 0x32c436f416f8b66) (w 0x8846f541ef858e 0x2444154856f0ae2 0x7bc2ff86010bde 0x13c103820503c2)))) (q (q (q (w 0x1f5441887e3058e 0x145c3eb87410fc2 0x129408f80490162 0x2382024c0ad09b2) (w 0xc3c23f83890686 0x181c20b8621119a 0x252417780930bfe 0x11fc42f8560823f)) (q (w 0x10bc16787591566 0x1b7433241ef90c6 0x209c4b2820189a2 0x47c105820d03de) (w 0x218c2f0841b085e 0x2b425287a50a92 0x1dc43d1873b0f32 0x1e441d080471bc2))) (q (q (w 0x47e02486b50f2e 0xca110c09f0b01 0x1b40fa85910372 0x1654466870f0552) (w 0x181430380c30bde 0x2c3c41188c10bfe 0x88c1d08b8f058e 0x1e2436681df1076)) (q (w 0x11fa019c0fb0e9e 0x233430b806d06d2 0x10bc215868f0b2a 0x4d404f86050c0e) (w 0xa1c429894905de 0x1d4441286cf1862 0x19640bb406d8f16 0x18540a2862b0c76))))) (q (q (q (q (w 0x126435c83010c2e 0x7d452780c308be 0x23340808b450ade 0x181c2d8895d1222) (w 0x152458785ff0c02 0xbe2036c06d058e 0x75443883eb01fa 0xce07d803300da)) (q (w 0x14642f780290441 0x17fc1118df5058e 0x3943bb8dcf0fc6 0x10e425280330e82) (w 0x1c3c2b34033815a 0x9fc2fb857d0b72 0x1b6106820b03b2 0x5160d085810b9d))) (q (q (w 0x37d445e81a1813e 0x82c41180c300da 0x1b340ef883b0446 0x3ec410874f0f12) (w 0x1de44b3835880db 0x106c49141b98b96 0x6e42c080c30ca2 0x28540a18093013e)) (q (w 0xa1c105820d178e 0x1d4441286cf0446 0x1d520efc4a50f16 0x248c193890d051e) (w 0x8340b78d810126 0x1ce413186b30416 0xb1c02484d9015a 0x6e2153c549023e)))) (q (q (q (w 0xcc409f81b50dba 0x1d544b284970302 0x88c1438827117a 0x77c1638549054e) (w 0xcc03680ad094a 0x77e26c8049023e 0xa1c1f580fd1be9 0x3ec0ef81d510e2)) (q (w 0x12408f803300da 0x30c11040fd89b2 0x1f8c1f58df50a32 0x3f43a087771b9e) (w 0x1364252803300da 0x11a2019c11f0092 0x18041f083311222 0x1d544b2882700db))) (q (q (w 0x15241118e330d0a 0x1df44898047058e 0x20443ea86c11026 0x145c3f04047900e) (w 0x1f8c104804e81fb 0x1f5c3a086bb1062 0x47c02380330a2e 0x1240568439094a)) (q (w 0x196431481768067 0x293c21586150c7e 0x2154466856303ea 0x180c30383fd12ba) (w 0x129417785e10bfe 0x1e443cc80ad0872 0x11e3d185490f2e 0x209c21781810401)))))) (q (q (q (q (q (w 0x13e2a4875512ca 0x23aa08fc6ed08fd 0x83c0c081790b26 0xb3c39d879900ce) (w 0x13c28b87a505a6 0x1e5c3d28549008e 0x1e443d187711bc2 0x12426c84a50f32)) (q (w 0xc4c1c440478066 0x160436e8051073e 0xd0c29c84870cb2 0x113c224844b076e) (w 0xe7c35c418189b2 0x298c23f83e30376 0x7d40c089210ae2 0x257448888cd0552))) (q (q (w 0x2ec06185ef0c42 0x135c2ff86010c0e 0xb1c11184d9161e 0x7040c085728377) (w 0x83c311867f0d32 0x9fc2fa85f30bde 0x88c26c817d03b2 0x60606180bb058e)) (q (w 0x22f46fa81b50341 0x88c26c80c30302 0x121c1df41818376 0x11fc32d862f08be) (w 0x13402883810b06 0x233433f810114f2 0x21a42fb85f30b72 0x208426c84390302)))) (q (q (q (w 0x1e24111883b0e9e 0x5da0c0c7e10a2e 0xc0421186590c56 0x293c22f85ed0dba) (w 0x21544668b4503ea 0x180c303895d1222 0x15243bf85ff0c02 0xe04347811e82ef)) (q (w 0x17b41e0411f80a2 0x24c4918143121a 0xab4527811f0206 0x221c2c588cd10aa) (w 0x15bc35286a30d3e 0x5f410781c1036a 0x5dc5b18b0f161a 0x98c3c582c70a92))) (q (q (w 0x10e4252877f0e72 0x4c430c417789b2 0x214c0fc812a8263 0x11bc23681310176) (w 0x57404981430e26 0x22bc6388849025a 0xbbc2ff85e30bde 0x5ca096c2870446)) (q (w 0x23343448a4f19f6 0x5e45ce85e90bc6 0x129416182c1041e 0x20943a8828700ce) (w 0x6d42c081b88263 0x31c4154800f02f2 0x17fc2f185ef115e 0x1294061813112c6))))) (q (q (q (q (w 0x1d44143822309b2 0x1340a24131904a 0x16e42f881010256 0x5e45ce85e90bca) (w 0xb0c160809f041e 0x4b409883350886 0x19c26c8751104a 0xa1c11180b1042e)) (q (w 0x4ae2c186ec809b 0x4fc04f842f092e 0x1d5441389650186 0x15241f588bd1bea) (w 0xa1c026812d858e 0x60428b81770446 0x1240198067008e 0xf72026c4a5015a))) (q (q (w 0x27c2bb842f08c6 0x25743aa89650186 0x88c16383eb1bea 0x373c41887e30bfe) (w 0x1f5c3a080e50eee 0x19c2528181009a 0x2b40248033008e 0x259405e806c8067)) (q (w 0xfac7198755104e 0x1df448982c70a92 0xcc40388111026 0x2b421c8049008e) (w 0x11e4328d248067 0x4e402385e10ee1 0x127a024c033015a 0x17142e880a10b0e)))) (q (q (q (w 0x11a026c48d0176 0x47c53c40478066 0x17fc30385b1119a 0xb1c1888b0f1182) (w 0x1cfc2aa847a80cf 0xbac0fa817d04fe 0x16c448885ff0c92 0xf6a036c41d0b66)) (q (w 0x1924098c62f11fe 0x1441c3811f0d1e 0xec4036810314f2 0x1e2441d82c700ce) (w 0x19e18888210e9e 0x111403384230761 0x10e409c8143008e 0x11e0248033015a))) (q (q (w 0x1441c3868f0261 0x38cc2f388450bfe 0x21943be8913088a 0x50c16385170162) (w 0x2b421c81391026 0x20443a380490066 0x12a40084047808e 0xf041db832d06c2)) (q (w 0x23343f885650c62 0x151c2a888ff10aa 0x23b42ff86030c0e 0x108c16384a5161a) (w 0x4e43f181431536 0x1f843c887d7015a 0xce01980470faa 0x212c05d805f0dcd))))))) (q (q (q (q (q (q (w 0x11e05880fb0d9a 0x1bbc01e830f0755 0xebc1bb83931196 0x50c1a786b1008e) (w 0x1e8c41d82c7034a 0x355404289c48093 0x1c42028c16d1212 0xf418c8d8b08da)) (q (w 0xebc1bb839315b2 0x16c40ac8051008e 0x12413e8b0d0bfe 0xd3c3d1883b058e) (w 0x11b40c68676808f 0x2b62024cad9089e 0x79c058405f88da 0x6fc0ac810100a2))) (q (q (w 0x2c2c05e844f14ae 0x1d44412805f0e26 0x50c21180490f4a 0x19e1a7802f034a) (w 0x1e3a036c52900a1 0x2f4227894103d6 0x1e5c16387071616 0x1b4058805f0a92)) (q (w 0x11c01780671026 0x11e01980ad069e 0x186405d8db910d1 0x50c05183cd0e22) (w 0x1e2440881a50446 0xd3c01780470f46 0x2b12033c033015a 0x28c1a58a530b6a)))) (q (q (q (w 0x3143b881a50286 0x2ec523406d869e 0x1e2c30c8223050e 0x1e2a098c2c7031a) (w 0x4fe211867704aa 0x50c585844f0262 0xbc023806d034a 0x19c01980ad069e)) (q (w 0x204c0518df480cf 0x244c0d2814300db 0xcc03387970efa 0xd2a023c047015a) (w 0x11c1fb40678146 0x12a019c0ad0066 0xcc07d89450032 0x18fc02688fc808f))) (q (q (w 0x7d422f837f0702 0xc4417e83c10c62 0x251400b8773088a 0x4e43de81430846) (w 0x1ec439e80ad008e 0x1ea43d787bb0f1a 0x108c02440478066 0x69401781430f7a)) (q (w 0x1ebc3dd8049869e 0x13601980ad008e 0x13403288890981 0x2b40198047069e) (w 0x123444485d08067 0x3ec5c18032808f 0x6fc0498a268067 0xb1c05e846712e2))))) (q (q (q (q (w 0x117c0e086b8809b 0x2d142b781f5149e 0x182448888cd161e 0xb1c349868b0d22) (w 0x21fc2b041318a92 0x1914265850f0262 0x175a098c5490926 0x9f43458c67043a)) (q (w 0x1f7467a82e10abe 0x2d0416385490262 0x35e424986450996 0x4c664f80b11a32) (w 0x4ae40c874b0255 0x88c143812d1681 0x2ee468c81311476 0x3ec5c180331af2))) (q (q (w 0x185c215874c825b 0x4ba098c1f5149e 0x522096c033025a 0x4e659f8263050e) (w 0xe943048baf0eb1 0x1a1c3aa8c9d0d26 0x2ec42a4827d0abe 0x5b435a84cb0f4a)) (q (w 0x3146a983a90c8a 0x1cec3d187970f3e 0x2c2a0a2c4930f32 0x134388815988da) (w 0x36cc2dd83191076 0x1d3c40888331aa6 0xd040a181451042 0x2842e2404d8926)))) (q (q (q (w 0x2da40f381010206 0xa54358892882e7 0x56470a417784fa 0x253c349803d110e) (w 0x16ec18c84cb0616 0xd046d9864502da 0x20d20acc49301f6 0x5dc17081591aa6)) (q (w 0xd040a18423028a 0x137c0654159809a 0xb1c2a4803d12de 0x132c409894f04fa) (w 0x254c322816d0d62 0x5140268159101a 0x13624983410286 0x24c3558df51075))) (q (q (w 0x1da2065c7891b1e 0x178c3068581137e 0xbb426b85ff0186 0x13fc0e841458446) (w 0x194c23f857306c6 0xe5436641598d4a 0x5de10181b30416 0x19242ef815908f9)) (q (w 0x16d42d8888711f2 0x16142be820f0ace 0x20cc3a7882102ee 0xa0c41d82c70146) (w 0x5140bbc78904fe 0xb1c3c4874f0506 0x28c41d8df51076 0x14446a980cb0286)))))) (q (q (q (q (q (w 0x1e8c40888330f12 0xcc096804d094a 0xc7421640cb815a 0x323c19e85de828b) (w 0xbbc0a281430146 0x14f430485eb119a 0x158c5ec86930d22 0x37843d285490eaa)) (q (w 0x1cec3cb80c50ee2 0x4b402684930f32 0x51606580ad0066 0x160467780091b15) (w 0x66c0cf85b1029a 0x2f41768acd0bfe 0xf042ed86308013 0x19c5e3864d007a))) (q (q (w 0x1c5a033c2230146 0xcc09680ad009a 0xb84033878a82f3 0x1b43be40678846) (w 0x4e40a1817900ce 0x13424980cb028a 0x2e0c0568033025a 0x144400c404d81f6)) (q (w 0x1aac0a440198f6e 0x1512036c7730f76 0x108c3de85490d56 0x1dcc111806d0286) (w 0x1e3409684930032 0x1343d780330f76 0x1360198d788033 0x306c1eb823b0041)))) (q (q (q (w 0x1b66a980218d62 0x640198833015a 0x2f407486ee8197 0x32d2096cb3f0836) (w 0x113c23e86530c12 0x20ec16383c50836 0x1e8c59f812d0e22 0x2922096c789015a)) (q (w 0x104316873f0786 0x83c0a0814d0b0a 0x67c004846508c2 0x87c0df82830336) (w 0x33bc3cd82f30a22 0x28c05e82c5079a 0x21640bb88c08013 0x131c1cb815d007a))) (q (q (w 0x28c18c84d3075a 0x50641d82c70f12 0x354c0a0846d0789 0x50c00487110a22) (w 0x1d3c4108439025a 0x1e2401988330f46 0x2044065804d015a 0x2600c80fb0cd6)) (q (w 0x1dd2026c0331a31 0x41405840cb8032 0x24dc577866e820b 0x18d41e084cb089e) (w 0x151c2f788ff119a 0x23b42ff86070c12 0x9f45a082c7161a 0x108c64f80b10d62))))) (q (q (q (q (w 0x13400c8033015a 0x2ee400480cb0286 0x32e07d8b830066 0x47c347809f0205) (w 0x40404f87c0823f 0x1d2c098811f108a 0xa1c2878a4f1032 0x23342ff85b1058e)) (q (w 0x265208fce330c0e 0x2f0467f8af909be 0x245a096c0fb0e02 0x47c3ee812d01ae) (w 0x2d0471986011222 0x2d0208fc17f050e 0x13408f814300fa 0x6401980ad01f6))) (q (q (w 0xcc5dc80cb0012 0x26042878914809b 0x13601980fb009a 0x5ca036c06d0f3d) (w 0x24843298553110e 0xb1c21183c10772 0x119c1e2870c80fb 0x1d2c41a807d089e)) (q (w 0x840588d531032 0xd040a1803300da 0x844a9406d815a 0x6401980ad00da) (w 0x3ec5c1804d0012 0x194c26f811c80db 0xb1c1e085a51242 0x119c1e286f88197)))) (q (q (q (w 0x1e2c0a180cb089e 0x1dc43bf8785121a 0xfe45ec40cb82fe 0x28bc33087c3089e) (w 0x47659f83d10836 0x28c21186710781 0x21141e2818c823f 0xf5c224412d8146)) (q (w 0x113c143812d0176 0xa1c08e8143023e 0x1b402680330196 0x32e05680190012) (w 0x158c04985470d39 0x2cfc1e8841b145e 0x5ec2138564823f 0x172c1ed8165062a))) (q (q (w 0x1a3c2c0861b0c5e 0x29e4647800b0186 0x47c0a180a30bce 0x16c42f188ff10aa) (w 0xb1c71985ff0c06 0x1df448985111026 0x32c40687970e8e 0xdec0198439094a)) (q (w 0x64004806d009a 0x1dc4a94009815a 0x3ec4548b7f0222 0x13403680090246) (w 0x144400b40098066 0x2e00480330f6e 0x1360048033025d 0x2c02686ab0239)))))))) (q (q (q (q (q (q (q (w 0x2b400c87bb0f5e 0xeb4236406d8012 0xf437e830f072e 0x23fc0818cef0812) (w 0xf043298649110e 0x2a02065c423089e 0x16c4324847d078a 0x32c22480bb14f2)) (q (w 0x50c21180a307ae 0x1eec3c6801900da 0x2400587730f5e 0x354a00cc0ad009a) (w 0x4445bf88a900ee 0x1edc005804d0032 0x2601980fb0012 0x2e2f185ef04bd))) (q (q (w 0x182400d8b2f01c9 0x2d144b286a5050e 0x348c16386270a92 0x6c69040199aea) (w 0x6ec143804e809b 0x144c40a87490f06 0x178c457404f858e 0x1ecc2ff8223095a)) (q (w 0x13c07287db0eee 0xb1c00c8241009a 0x348c3138d210a92 0x50a027c0091aea) (w 0x65c042808d18ca 0x9f410181fd04b6 0x1b61638b0d161e 0x2364488886d0a75)))) (q (q (q (w 0xb1c2ff86010bde 0xcac1ad83de815b 0x34a423f8c09004e 0x190446686991486) (w 0x1b443485f70bde 0x31c710803d015a 0xdec00488031506 0x9e3d1883b058e)) (q (w 0x1a94138858b16cd 0x113c442857303ee 0x9f458585291a96 0x65c1a782c7161a) (w 0xab4561857280db 0x17fc30085ef1222 0x17bc34c8d268197 0x2c3c036878903b2))) (q (q (w 0x13ec0cb80cb161a 0xd3c19c84f309f2 0xb1c058802715e6 0x20b43d1883b0a2a) (w 0x136400484911042 0x50c6a18266804f 0x24c6b0411d8e76 0x15841db84ad04da)) (q (w 0x17ac46c88550876 0xd7c32986490c9a 0x15b439b86b908fe 0x11545ec842f0856) (w 0x19d41d1820e823f 0x215423f8561099e 0x47c351869f119a 0x11545ec842b0a2a))))) (q (q (q (q (w 0x233439b847e823f 0xbbc30086071222 0xb4c215842f023e 0x37844b28bd9059e) (w 0x1e6422a801b0ee2 0x47e3ce85490e76 0x12f429e8d41080d 0x1dc40a18d430146)) (q (w 0x24437d41239bc2 0x1dc4091859711c2 0x47c3ca834f0036 0x136400487a50a92) (w 0x1bc2091c04f004e 0x33e400d878b0452 0x48c02780270012 0x4c641e8116825b))) (q (q (w 0x6d45b182930b99 0x2b44b2877f004a 0x388446a83eb1282 0xb1c2a480c708aa) (w 0x17fc2568612815b 0x1dec1438e33104e 0x50616385490ffa 0x6c0a08cd10159)) (q (w 0x9c26c8009025a 0xcd2056c123009e 0x165c4e2818d0176 0xa1c033814307a6) (w 0x16944ee814280cf 0x112c4c8844f0c32 0x1a942c582ad0176 0x1e2c5aa82c70ade)))) (q (q (q (w 0x13ec00d819700ce 0x2bcc1a784f309f2 0x12440138123015a 0xd92013c04f0012) (w 0x65c00a88870406 0x15245a289410d4a 0x37a200ac0b1058e 0x133435c4067804e)) (q (w 0x21542b785611b7e 0x180430185ef1222 0x11640338b0d0bfe 0x1fdc40d801508b6) (w 0xb1c408854909b2 0x202c28a87971026 0x244a00ac009004e 0x65c0658b0d00da))) (q (q (w 0x13cc27c833909f6 0x2c400a8af3069e 0x202c4098515058e 0x124402780270f2e) (w 0x2468e80158012 0x2400a82cc804f 0x27c2eb812a809f 0x259430080c30662)) (q (w 0xfac41382e11bea 0x24ac11182871c66 0xb1c02785490036 0x2400a8d2b004e) (w 0x56004801502e2 0x1ef2013c89105d5 0x117c33a404f802a 0xc3c704814280cf)))))) (q (q (q (q (q (w 0x369c49a89dd0ee6 0x1bf41db803d0c32 0x2f44e286e7069e 0x2a943c680bb098a) (w 0x1b600a80090a62 0x15b404f80251575 0x3fc08082af1462 0x221c2c586410d32)) (q (w 0x1154341868112ba 0xb414485cc804b 0xabc5188561005b 0x16d42f8892d10aa) (w 0x65c27340ad8b66 0x15b4352858b055e 0xb451840bd88aa 0x162c46c8b9d055e))) (q (q (w 0xb2432986490bd6 0x115411186630596 0xd8c19586b8805b 0x2f4016847f08fa) (w 0x129c0568101007a 0xeec01285350966 0x198c24482c90596 0x115400d87730446)) (q (w 0x15243c687b10e7a 0x145405885130a1a 0x1a642b640258f6a 0x2564157844f0bde) (w 0x13ec00d87730446 0xd3c27c84f3032e 0x124403680250f5a 0x1eec02785490f1a)))) (q (q (q (w 0x2400a8531154a 0xa00ac0150f5e 0x1e6436c8cf701d2 0xf02012c7a30e76) (w 0x106c368402d8cae 0x20440e5864b1a52 0x13e3d182c71006 0x1b624d84990add)) (q (w 0x20aa056c01b0f2d 0x2b43b8873b0f32 0x1e542d087a30f2e 0x34ac6ba80bb07e6) (w 0x10f45638d28817b 0x16cc2d8892d0c92 0x943cb40cb88aa 0x2b46f080bd0ee2))) (q (q (w 0x9600480150f46 0x3a64b2854704b9 0xd1c140818d11c2 0xb2091c34f0f4a) (w 0x48c0a18a7910ce 0x2f401287950f2e 0x34ac05687711bc2 0x5400487a31aea)) (q (w 0xa1c5978dce804b 0x2f600d8812815b 0x201467c88811025 0x20ec05e878b050e) (w 0x16b205ec009002a 0x6fc08041238176 0x113c0c98813007a 0xa0440f87130176))))) (q (q (q (q (w 0xd3c3a88825068e 0x258c1518a788257 0x17ac00d878b050e 0xb43298609110e) (w 0x347409581431026 0x2441d80bd1a46 0x39205ec025002a 0xb1c00d81cb0c02)) (q (w 0x31c1c28627002a 0x2412080251632 0x4ae0048d21017a 0x72c3c486011399) (w 0x9405e82c7009e 0x1bba027c803002a 0xb1c0e585b31412 0x13c0a18803018e))) (q (q (w 0x9405e80151022 0x31e28a8398809f 0x19545c0825302b5 0x17bc156819707aa) (w 0x2c346c285ff007a 0x1fdc40d880f04fa 0x83a096c2c70036 0x15740348941036a)) (q (w 0x192c5878d2908fe 0x115443c81cb0c02 0x338c3bd877f0e72 0xb1c1498287051e) (w 0x1bb41b9847e80d3 0x1a3c536842f0856 0x40c1368041095a 0x23342ff85e30b62)))) (q (q (q (w 0x1804488806d0c0e 0x9b402a82c7161a 0x17fc2f185b10206 0x29b202ac0c3161a) (w 0x78c6b086ed099a 0x24c04f868f07aa 0x181c466837b00aa 0x1d143fe891100da)) (q (w 0x2c3430081cb0ef6 0xb1c07d80c700d2 0x154700884480ab 0x1a458686010396) (w 0x15607d80c7058e 0x206c3be8a9d0dc9 0xb1c027812d00aa 0x9405e80c70162))) (q (q (w 0x5409580fb0012 0x2614519835280ab 0x149a034c01b0fee 0x29542d28a3506be) (w 0xa3c3bd873908aa 0x108c1638293050e 0x1dec66a8012813f 0x27c2ad87450ff2)) (q (w 0x244c22940138846 0x1a400987f70efa 0x9405e84d9009e 0x4e02a81430012) (w 0x115400d82551255 0x4c1668d2f02e2 0xb1c00480550286 0x3192009c025017a))))))) (q (q (q (q (q (q (w 0x21412e8073116e 0x13e1a78281103e 0x3fc2dc807f0e55 0x59c0ad40558176) (w 0x1a613a8279045e 0x13c0a18cf300a9 0xf4080407387e6 0x33f40df8193013f)) (q (w 0x1d3c41083470e22 0x16142ef40c78176 0x2c3c27d81b50ae6 0x23e42ff864909ee) (w 0xa0c13f81971222 0xbcc2d985b50b62 0x50c0518a79108a 0x2ec0398789018e))) (q (q (w 0x189c408834f07e6 0xb1c410874f059a 0x150c22786a680e7 0x9ac05d821d0f86) (w 0x2742063c3d1108a 0xf440bf80c70126 0x24442ff85e3058e 0x2112063cb0d0c02)) (q (w 0x111421181238246 0x2b458680c70286 0x1cc1638d21009a 0x5401280bd0026) (w 0x1544e240ad8012 0x1b9a063c0930106 0x154081812b807a 0x2c342ff85b11466)))) (q (q (q (w 0x50c063806904fa 0x141c163801b009e 0x113c074404f869e 0xa040bf881f050e) (w 0x2ec5294055869e 0x30c156406981fe 0x22ac2ee81b50002 0x2af403480a1044e)) (q (w 0x1824443858b161e 0x1ce4486802d0ca6 0xa1c14789130efe 0xd3c26c82c70526) (w 0x2d3c05d812a8003 0x2334016877d14f2 0x2c342ff86070b62 0x13c02a81430002))) (q (q (w 0x1cc16381dd015a 0x5401280bd0026 0x53c2de40018012 0x1f41eb85290286) (w 0x1d244058ad9089e 0x2c46568515102a 0x2f400980730002 0x60048015004a)) (q (w 0x50c21188430245 0x24ac0a98e33050e 0x424781710036 0xb1c00480fb00e6) (w 0x540098025017a 0x283a009c7bd0003 0x38d422a80eb16a6 0x11cc0a1402584ae))))) (q (q (q (q (w 0x2a9400d8773004a 0x1ebc3d6878d08aa 0x400487bb0026 0x240008531002a) (w 0x2ce412e88848027 0x148c03286e7069e 0x54552806506ee 0x14c400980090002)) (q (w 0x611c80090002 0x2621f8b9b0ae5 0x1a2009c4770e6d 0x350423e401590ce) (w 0x108c00a40259492 0x200a00ac34f005a 0x13e29a88050a92 0x1966a989f712a5))) (q (q (w 0x155a034c8471a51 0x124459a407382ba 0x2714373805b07ae 0x20fc5b8405b869e) (w 0x155c371407d814a 0x1a603487fc815b 0x2205ec42304cd 0x35f468d82ad032e)) (q (w 0xcea004c7fd0f3a 0x1fdc4098811077a 0x88c5b8804e8187 0x33d4003852c809f) (w 0x38dc1e040078fc2 0x2cfc42340c78fc2 0x1bd40ba40e98836 0x276c05840eb8e0a)))) (q (q (q (w 0x48e145869a81f7 0xa2c2b284ad1739 0x17ac378882f1076 0x4ae32688550ca6) (w 0x4b637889311009 0x20ec3f1809d0245 0x3a446541238de2 0x2e740ca856081d3)) (q (w 0x2c20a0c2230a92 0x6a4058414582ce 0x18e0ee80628293 0x6aa0a7c1fb0161) (w 0x5b4058416583ba 0x15e02b80b082cf 0x2c20b6c1f70161 0x7cc058405d80ba))) (q (q (w 0x5a60b480b082e7 0x2c20bbc1f10161 0x26e40584179936e 0x5f649980b082f7) (w 0x2e2a0bfc4e70161 0x7745ca418183ba 0x65627580b08327 0x2c20cdcc150161)) (q (w 0x2b7c058419f924e 0x6a61a480b08343 0x2c203ac0750161 0x31bc05841ab9272) (w 0x6e663980b0836b 0x2c20ddc1dd0f55 0x77468541bf839e 0x72e0ee8d028383)))))) (q (q (q (q (q (w 0x2c20e7c6550161 0x187c05841d19aca 0x7660ee867883ab 0x2c20efc63d0161) (w 0x32bc05841e38a42 0x7c662480b083d7 0x2c20f9cb7b0161 0x77457841f5918e)) (q (w 0x7e66f780b083ef 0x2c20fdc9a90161 0x8ac05841fd98ce 0x83e1aa80b08403) (w 0x2c210bce1d0161 0xd5c058421f8d8a 0x89e44e80b08443 0x2c2114c8cf0161))) (q (q (w 0x74c058422b8af2 0x3600680b083a7 0x2c2090c1210161 0x1ac4058407b80f6) (w 0x8e62b580b0845f 0x2c207bc0f70161 0x84c058425787e2 0x9761ca80b08427)) (q (w 0x2c2121c2430161 0x7743ec4037806e 0x9ae2d580b084bf 0x2c2138c1dd07d1) (w 0x1d4c05842898946 0x3d607a80b0851f 0x2c208ac1150161 0x36b4058415582aa)))) (q (q (q (w 0xa8e0ee834c8527 0x2c210ac2150161 0x6bc05842a78b82 0xab622080b0835f) (w 0x192122c2450161 0x144058406583ba 0x46e0ee811a80a3 0x2c2010c0210161)) (q (w 0x2c058407780ee 0x2c62ec81428017 0x7762428b710919 0x3e620d842501f1) (w 0xabe3848a990aad 0x532168cbab0da5 0x13ec23840c98192 0xd3c27c84f3032e))) (q (q (w 0x25941c180b085e7 0x1cd416387251c1e 0xbe4179893a85f3 0xb1c111849112fe) (w 0x38bc38e871b0e6a 0xbe6000873304ca 0x233402a802d0285 0x38bc3998b0d0c0e)) (q (w 0x438e871b058e 0x22a406b805a80ab 0x1c74393805519d2 0x262436940558002) (w 0x1ccc39380551c1e 0x1c7438d8735058e 0x99417c893b0002 0x2ec0cf40558002))))) (q (q (q (q (w 0x16e638800b0126 0x389a06bc8cd0059 0x9942a486db0d56 0x13c412442f988aa) (w 0x67c015817f01f6 0x1b6a015c05d0156 0x1aac2b284ad0aae 0x194c32685eb10aa)) (q (w 0xac0a184230782 0x83c3d6845505f2 0x1ed402a82650a2a 0xae55287bd0f5e) (w 0x12042b283a30ce9 0x388c67d86cf0a96 0xb043248689026e 0xcd4005818d0586))) (q (q (w 0x994055819f0176 0x88c3a8805d050e 0x176c1e0400b8f4a 0x1bc4095809d1bbe) (w 0xa1c0058143045a 0x2e41787a500ba 0x24fc4aa841b04ad 0x2ec06780dd0fca)) (q (w 0x3ee02e80ab033e 0x95430380d712a9 0xa1c389893f0ce6 0x17406986e681af) (w 0x201425a80b48257 0x8b406b86f10256 0x20bc00580fb0286 0x15401582870f4a)))) (q (q (q (w 0x1e5406e86e68017 0x47e02e84d9023e 0x67c25780cf0469 0xbe63f280ab0836) (w 0x1e5402184ab0169 0x12bc37d812b0db2 0x47c17c81430f26 0x15401582870f3a)) (q (w 0x30243fe411f8016 0x88c2a4814105e6 0x12b405642f38922 0x76c016855b0ffa) (w 0xbcc17c81430846 0x25744888855119a 0x180430186070bc6 0x47c71982c70bfe))) (q (q (w 0xac14380550016 0x2ec2278b988017 0xd1c140881f0e16 0x1a60a18069069e) (w 0x108c016855b0ff9 0x233428a82f300d2 0x17bc4ae891110aa 0x180430186070bc6)) (q (w 0x35bc71982c70bfe 0xac143800b0ebe 0xf72034cd230017 0x118c2178749001e) (w 0x5045ce80290aee 0x88c00c82e11bea 0x25742f785e3050e 0x1b430188550bfe))))))))) (q (q (q (q (q (q (q (q (w 0xb1c71986011222 0x37405585f8815b 0x47c3f586de823f 0xe8409b86c68283) (w 0x47c120847f0012 0x1f6a004c1410a26 0x18a456884ab06fe 0x118c22f832d0c7e)) (q (w 0xf0431881db0ab6 0x2b400481430846 0x244442a88cd00da 0x181c2f788ff11b2) (w 0xb1c2ff86010c06 0x35d414380691c66 0x2602a802b0016 0x17fc1f388ff0fe5))) (q (q (w 0xa1c4b1825511da 0x1a60cb861c8017 0x2b6055817f033e 0x1a6373806902fd) (w 0x21cc2ab84ad14d9 0x23a405681430dca 0x17bc69085150a26 0x38cc16385ff0bc6)) (q (w 0x243cb880b1026 0x154132802b050e 0x44410b8a068013 0x1543da85150f6a) (w 0xae00481190012 0x494056c0cf03d5 0x14543d78111014e 0x154004802b1016)))) (q (q (q (w 0xbe405d88688013 0x17fc31385ef033e 0x1eec41d82c705d6 0x1e8c0a189930156) (w 0x243dd88110232 0x34a2015c26500aa 0x17403488031166 0x181c31385ef119a)) (q (w 0xb1c40882eb0bfe 0x147427940699076 0x29e02e8377069e 0x464015899300d1) (w 0x1e8c408805504ca 0x20b428a80090f76 0x125429a40098012 0x36f4638402b8936))) (q (q (w 0x17bc3a1819e80ab 0x2c346fa85ff0126 0xc3c53d4069858e 0x40c205843b007a) (w 0x192444388ff11b2 0x13ec2c641198ca6 0x47e27c84f50686 0x18e4142809d0eb9)) (q (w 0x21720a0c12d0de2 0x16464841eb884a 0x83e107871c8503 0x80c15488bb05d1) (w 0xba66dd8ba3032e 0x26b40a582e10e69 0x1c7438d82650e66 0xb82179c0090066))))) (q (q (q (q (w 0x26b417cc7350b5e 0x1c9c38e82650e66 0x326217ec7270046 0x172c2e78359028e) (w 0xbf438d41478b02 0x1e4217ec0090066 0x11541d0879515b2 0x33dc0c18863089e)) (q (w 0x1e8c3cb81370d6a 0x33b20c1c2651bc2 0x2b640698791035e 0x218c22784550f2a) (w 0x60c0a18d43193a 0x9946f087a30f2e 0x6343d086fa8307 0x37843d285490306))) (q (q (w 0x9943cb87a30f1a 0x1a4c2f580548307 0x50c2a484230ac6 0x1aac13282430f7a) (w 0x243d787bb04ca 0x3b202ac2fd0306 0x194c105820d0bd6 0x20943a88cb7026a)) (q (w 0x218a076ccfb0d9e 0x9ac61880ed0a9a 0x3b614384a519f6 0x1a430388cd196d) (w 0x88c09380ed1c66 0xf742bb40ed850e 0x17bc4ae83670052 0x9c4b284330136)))) (q (q (q (w 0xb1c1708df50bfe 0x201c4098e330a92 0x4dc07686e50e8e 0x50204dc2870446) (w 0x108c17081230256 0xb82076c2870446 0x3b44098e3309d2 0xa1c111809b0286)) (q (w 0x4f400781468137 0x17bc5ce8c710052 0x6344b185ff0bc6 0x129426c82870136) (w 0xbf40c182230012 0x2cc377409b80aa 0xf41d0874d00de 0x167c17486cd0b06))) (q (q (w 0xa40ae800f0406 0x16544668b9d01ee 0x181430385e30bde 0x2c346fa87e10bfe) (w 0x20843a7822300d2 0x20444c9883b058e 0xbf40c180550136 0x4440568c90801f)) (q (w 0x3e17e800f024a 0x7740ed815d1391 0x257442a88af0806 0x17fc30185e311fe) (w 0x121c0f2837c80ab 0xbbc1608b690c16 0x13641de805512c6 0x1561438223094a)))))) (q (q (q (q (q (w 0x17ac2c581871169 0x72a037c2c70c12 0x25740af409b890a 0xb2c32986490bd6) (w 0x15246868d290592 0x13640d287bd0f5a 0x88c3d8873d094a 0xd3c069824e815b)) (q (w 0x38c3d686fd0167 0x2b40a187bd107a 0x1ebc28b89450296 0x1eec3c6800f09b2) (w 0x2b600480330e3a 0x113c22a8ad90f29 0x3143d2854917b2 0x1e8c6f087970f22))) (q (q (w 0x1c9c179872081db 0x22ba07bc0090066 0x178c2f782a903d2 0x3943f185ff058e) (w 0x2972072c51704ca 0x17fc4ae85390156 0xebc51e41239346 0x121417081230d9e)) (q (w 0x2cfc18e81390836 0x48e143822304ca 0x35c02a80b31009 0x204c3a88825045a) (w 0x1a0c2bb40558286 0xb846fa806f07fe 0x394091814300aa 0x3dc1118009050e)))) (q (q (q (w 0xfea02ac00f0a2e 0x200c52a8d2903c2 0x1f8459f81a50836 0x1862059c2c70a2e) (w 0x23440b240d381a6 0x264425c850506ea 0x34c58589c30532 0x10e41a781cb005e)) (q (w 0x17bc014807c81a7 0x37d403785ff0d06 0x1f61638223161a 0x16145b4850114c5) (w 0x196432d860b0c2a 0x39638f847e81af 0x18244668699161e 0x13c341868112ba))) (q (q (w 0xa0c13f80d7090e 0x5d420e842100fa 0x50c06988030646 0x20443f0883b0166) (w 0x3dc02a874f1042 0x136413280ed0446 0x145c0568009094a 0x584137404f801e)) (q (w 0x8c3d74055814a 0x14d404d87f680fb 0x152403786830bf6 0xa1c01187d51026) (w 0x1f428b82230162 0x3e027800f1aa2 0x13c00780231021 0x5b421a87ca801f))))) (q (q (q (q (w 0x145ed8083021e 0x22241d3815b0512 0x12340cd81bf06da 0x11c1eb849e800b) (w 0x1fc40448540808f 0x13e2468c9d0a8e 0x1be18683190301 0x1eb422a86ab009d)) (q (w 0xdb40a187af0f7a 0x1154027409b808e 0x50c3cb87a50f2a 0x1fc2027c04706da) (w 0x158c056c547079e 0xdb40a18423050e 0x9a2058c00f0012 0x18242f582ef03ca))) (q (q (w 0x19a410e80b10d26 0xcc59d8005091a 0x2c61438009001e 0x38dc037cb0900dd) (w 0x2c43658547193a 0x11c1b68143091a 0x2cec13280050a2e 0xa1c004800f0066)) (q (w 0xaa40f482688163 0x17fc10e85e30bde 0x1bc1638e330cd2 0x13c05887d51026) (w 0x123428b809b050e 0x3c0198b3b000a 0x2592027c2650012 0xbb204dc2c7015a)))) (q (q (q (w 0x17fc324869901ca 0xaac0cc80c8815b 0x178c2f780550552 0x2b42108d2880ab) (w 0xa0c13f80550c92 0xf64334821d0136 0xb1c28b87e100de 0x1d3c41088111076)) (q (w 0x200c19187a30f76 0x50c2468047009e 0xcc59d800506da 0x11e1328009001e) (w 0x13e0ae84cb10ad 0x156202ac8f504d9 0x1f5403786690102 0x1424680230a2e))) (q (q (w 0x3c02380331676 0x67a004c2650012 0x11540f5400f81ba 0x25fa011c6db1b7a) (w 0x15c64840338002 0x24c4e587c6808f 0x4440048047021a 0x26e02e87c680df)) (q (w 0x29c2058c3190619 0x1f1c0d8815d1ae2 0xb0c55940b38012 0x88c2f1805a8193) (w 0x386202dc05d050e 0x1e5c36c809d00aa 0x71c143806880ab 0x14c468e8001059a))))))) (q (q (q (q (q (q (w 0x2400f8d2b18f2 0x14c4286891e80d3 0x240348b7902e2 0x1be4c9806e80d3) (w 0x118c25584cd0015 0x50c12a81db0846 0x1a4247843902a6 0x1b4301885502e2)) (q (w 0x44471986011222 0x31e400081c7042e 0x34ac16382cd003e 0x34e0048d1d0a62) (w 0xf0420d87e50285 0x34c6978ce71a52 0x23340b880691052 0x85c0888e330c0e))) (q (q (w 0x7c63c8001038e 0xb3469585311a3a 0xc3c0d440d38012 0x118c196800b01af) (w 0x9540ed84230736 0x10e40a9814305b6 0x21540b88069091e 0x1b430388cd0c06)) (q (w 0x44471986011222 0x31e400081c7042e 0x34ac16382cd003e 0x14340048d1d0a62) (w 0x3a4694400b81a6 0x34c286800b1a5e 0x5c47198607119a 0xb340e382170222)))) (q (q (q (w 0x31e42988d1d0002 0x2e004801f1a56 0x50a034ca390a3d 0x83c12187ad0046) (w 0x1ef438e87af0a22 0x2413287b7025e 0x1c22011c0010016 0x1b6429e839b01ae)) (q (w 0x15245ec88630286 0x1c6c28880c504d6 0x1e943d18de10f2e 0x2c132879f1a32) (w 0x1b601180090002 0xf04378809d0bb5 0x16c0a186490c62 0x1cd4135805d050e))) (q (q (w 0x16e4098b411076 0x5740ce89730985 0x21545ce89bb0552 0x17fc30185e30bde) (w 0x124c000800b161a 0x31616382230012 0x38bc143826b1af1 0x40058265018a)) (q (w 0x109c1ee40c58012 0xb842bb802706ce 0x4f40ce8549168a 0x26ec15480290056) (w 0x17bc4ae8911173a 0x17fc30080a50bc6 0x40048b0d1bea 0x50c4c982c70446))))) (q (q (q (q (w 0x2c004805b018a 0xa603680230002 0x20cc4c3814b05c1 0x144464f8951106a) (w 0x24011806d0052 0x85c02240238016 0x2403281111682 0x2dfc03b893c8053)) (q (w 0xae03281111152 0x42c2f280bb0b91 0xb1c015806f008e 0x1946a8807d0052) (w 0x2413280230222 0x1cc3e340238002 0x34a432985eb0db6 0x17412187ad0286))) (q (q (w 0x1c743d7814b041e 0x2409787bd0f76 0x2a014c0010016 0x1160048d1904d6) (w 0xca42ff8b631565 0x1544c588f10bc6 0x2cc0ae81b30aae 0x1140a1809d0f8e)) (q (w 0x378438d805d0db2 0x1cec68c87a50f46 0x2c252800904ca 0x204a022c0290002) (w 0xcbc064405581f6 0x2dc3188963051a 0x178c2d188cd0bfe 0x155c4c588f10bd2)))) (q (q (q (w 0x26a02dc09d050e 0x50c378805b02ba 0x20ec39a814b00aa 0x243a888131682) (w 0x8c000800b094a 0xf1202ac0450052 0x1bcc23e805b889e 0x156c25788cd0e4a)) (q (w 0x24f4586814b0c0e 0x99471787330e4e 0x8c000800b0012 0x1b6014804500aa) (w 0x35e42188cbb19e9 0x151c227806a80df 0x156c476847d15d2 0x181c2f788cd00de))) (q (q (w 0x35e41438e330bfe 0x1ae163826b1772 0x3864049800f0dc5 0xe6c0d4830f0812) (w 0x181c47f88cd0902 0x232c586855b0bfe 0x15403581430d56 0x2c0118029008a)) (q (w 0x1be03682650012 0x232c37282af0ac9 0x180c2f188ff10aa 0x244c4088b0d0bfe) (w 0x1b4035814300de 0x8c014804500aa 0x1be13280090016 0x100c31f837f0d29)))))) (q (q (q (q (q (w 0x19bc31883b7065a 0x151c2f788cd0c6a 0x117c2318ae90936 0x181c304844f0a7a) (w 0x9542ad88ed0bfe 0x35e446282871c66 0x1ac0a1806f1772 0x11402a82c700da)) (q (w 0x8c25280090052 0x16c38640298016 0x156c257847d0ffe 0x261c303814b119a) (w 0x1e7c41a87bf1066 0x144464f89510f6e 0x8c00482650052 0x11c44d400b8016))) (q (q (w 0x2c08880650056 0x26000800904ca 0x1c64399801b0e4d 0x19b2005c0010012) (w 0x2a40de40238012 0x3e054800e8053 0x11540ba80f90dad 0x116054810c8057)) (q (w 0x120c0888b83008e 0x17402240478012 0x1560c8895a808b 0x47a014c05d0051) (w 0x438c405b832e 0x196004866d0012 0xec2cf83af00e9 0x9ec00e89eb0276)))) (q (q (q (w 0x1140d08085019e 0x2a42068317033e 0x4743d2401d80ba 0xee3d187970f2a) (w 0x20444098aa10fed 0xef402d808c808b 0x11400d883b1006 0x2ec067818d12aa)) (q (w 0xec0a180a9033e 0x1364248800b014e 0x2a32022c37b00ca 0x7418b80870612) (w 0x67c02e8045081a 0x76032800b0152 0x255420d825702e1 0x21c0678413031a))) (q (q (w 0x22b429880bb1a56 0x740078055015e 0x76005805d00ca 0x77a022c87700a9) (w 0x21c4798253028a 0x174054819f0342 0x16c007804480b7 0x19400e800b00ba)) (q (w 0x3c2948050801f 0x383c4b2401d80ca 0x7456a8735058e 0x400b871b0066) (w 0x1940148065001e 0x9f435b401d801e 0x1cd4019822f058e 0x124c6e084cb002e))))) (q (q (q (q (w 0x1ccc0078065003a 0x1f1c02e80010e36 0x1940078167003a 0xa602d8b3a803b) (w 0x1c946288d290e4d 0x2c3430388cd0e6a 0x9f400b871b0e6a 0x844358143045e)) (q (w 0x19400e80010052 0x4014809b001e 0x194007801d02ce 0x4688800f808e) (w 0x6c405401d8046 0x3c28a8021905a 0x309c5a3401d803a 0xa659d81a50e6a))) (q (q (w 0x99c33b86570e49 0xa40a18735058e 0x2cec1bd87270296 0x1c6c38a871d09b2) (w 0xa6000801d0e66 0xa4019c5110e5d 0xa65c18001001e 0xc92022c0090cda)) (q (w 0x2f640578a2f04fa 0x1eb413384550286 0x1cf43de80490a92 0x52c01484d906f6) (w 0x12fc6aa4047803a 0xbc06e8299138a 0x3c0e5834f0152 0x23a024c029003a)))) (q (q (q (w 0x4ec4f5829f0072 0x5ac0848b6505e2 0x355419280870a46 0x2bc51783ed0a7e) (w 0xa400e831d167e 0x23fc00840398092 0xe9412685ff0c1e 0x82414a848b05de)) (q (w 0x255413b8cc90de2 0x20140ba83bd08a2 0x3c1bd8751104a 0x12401484d9094a) (w 0x740a580390286 0x4c2008c045008e 0xec0a18011058e 0xdec02484d90072))) (q (q (w 0x1b92008c045008e 0x204c16385490642 0xec00887af008f 0x11402484d90072) (w 0x3a40ba401186f6 0x200c3a788111506 0xe40a180110077 0x1364252837b0092)) (q (w 0x72008c01d008a 0x46022801103fe 0xe60088e3d001d 0x1e7c41a887f05c1) (w 0x3c0a580390a22 0x20ca01cc01d0022 0x3c01c80498a22 0x4400789510022)))))))) (q (q (q (w 0xf5c40087e88073 0xe4022802900a3 0x81c0f08afc808b 0x29542ad8653040a) (w 0x339c41a847d058e 0x2440c879f0ffe 0x1444007814b1c7a 0xe400e8011001e)) (q (w 0x3c4a88049008a 0x30ec092400f8022 0xa400784830222 0x464a2800f8012) (w 0x1c9a00ec00f09c1 0x1ccc007810505f2 0x1c6438e8ad50e36 0x2c28b80090002))) (q (q (w 0x2e00780010e42 0x1c7438d8b0d0e69 0x1c9c2d781068053 0x2b540148607119a) (w 0x1ab400787210e3a 0x65c180010016 0x2e00780091665 0x5e00480170ee5)) (q (w 0xc82014c0cf035d 0x204201cc2c70a92 0x1163cb87af008e 0x189c69180390385) (w 0x740078aa51aea 0x90400c400b8016 0x3c0058aa51a42 0x17))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523870),(1,164713282907300581937537245383196120678425),(2,1058472916696317998),(3,65894057745522947053248544),(4,1523767),(5,126456320385056),(6,69823841746828046554710062),(7,1695930),(8,12482773039),(9,63140865388218089759947553059124158536),(10,4766908537161725260207902129643542),(11,127006075781166),(13,126456119107681),(15,15705358542),(16,15436537958),(17,12483739807),(18,479156623139417778155876111317073861459982),(19,37783211994006760236449824),(20,87421711687726),(21,172873631857371491857840275214266115426703237871583264),(22,871580820129416288927610495008),(23,127007486197961),(24,247603725368623709387250311174),(25,128653464035358),(26,1058448728380383377),(27,118210050646062),(29,4422077837044346116867778889236512),(33,309521583664748077784295014425),(34,963872582556975136),(37,1058445978594336832),(38,126457663119481),(39,1058472913676345383),(40,120408805466226),(42,8634112174271495790734),(43,87420906364974),(46,113810124955694),(47,1058466322848481437),(49,113259362508847),(50,1523894),(51,20771641865699894035115444214281109538),(52,2535561198696006806133832484716578),(61,932347938612379694),(69,968376734893424754),(72,309521584070553915114050027549),(79,1288108110657085466),(86,308306420481840937629328893057121098478408033208909856),(88,1040448076048335047),(90,164715609056293214608402239853931062886425),(92,710640149700285549333606301718),(94,20771641890459601515178759533948583968),(97,981847947128528951),(99,106393515834298360130027552),(101,710642567847198789508945674266),(102,91269197053998),(113,309521584070576445756839034909),(115,1042411407431183614644270325782),(116,13892370521),(117,2430993581946599215423835047471378728346714140),(119,69823362131476081516896302),(122,1058466321506164782),(126,13825409071),(137,8043600157037895843871),(138,127004935569454),(139,539779640303476792617165357088),(140,7160203125073955357503323803738134),(141,8634008580473741369359),(143,581900129045392941349270601788),(144,102813934747694),(146,1277985),(147,127008291610783),(148,85771571175457),(150,103371200915976514024693815),(151,15705161792),(153,8560329682881566801966),(159,3691698164114307475834812584394784),(161,1753174),(164,129205167022126),(166,14905419600110310195234),(167,96768433111086),(170,68613440102104832433602606),(171,116562125734086),(172,39461938150166757315176349699717342854711643226144),(173,12081004712),(177,113810863169582),(179,127005875298350),(180,127004935774254),(182,94019452526638),(183,390664928867130291536367067595805743661088),(184,15705358432),(185,97318255845422),(186,156547503123621811077211596800599508926496),(187,97318256042030),(188,103915459821614),(189,93469830922286),(190,127006881947694),(191,1035927981263011886),(192,1040455772025569327),(196,842274846687944858),(201,8523413693780991590447),(202,8670987648019868377134),(205,129207784284206),(207,932332544376094766),(209,102815948431406),(210,1058472920723677391),(213,1040432130646196270),(214,8154447287109207810198),(218,8523364137141049483310),(219,1058448727105191982),(220,8375664084310824402990),(221,1099006964489142319),(223,127008760995886),(224,1035946124346056751),(226,65894058047274018363072559),(228,128452353101016640017219596),(230,102816619053134),(231,100616723832878),(232,1058448729051447342),(233,1058448727105011758),(234,6936818037214422122542),(235,15791448868271919063071),(236,1053945129088532527),(241,8597218666330316947502),(247,766338323979404698059998567592840815534500389121257914400),(248,129205234262062),(249,1058449279075696686),(250,932333094467485742),(251,1053962723153895471),(252,127005002899502),(253,1058448728581586990),(254,1040432681274720302),(256,6899906540716881657902),(264,119852807954519),(265,1035930730847641646),(266,8634121175972520992814),(268,103916131229846),(271,12081045550),(272,8523413693231168675886),(274,17531416866987304116371462),(275,1058448727104962606),(276,1040432129639333934),(277,8670811982342277775406),(278,14362312793),(279,127005942538286),(281,102816485367922),(282,1277980),(284,129204227457070),(285,12282388594),(286,12550824050),(290,1040432131384459310),(292,15167873138),(293,114859759342597481028821024),(296,708172733762614003680923615263),(298,299610809352780439751368302624),(299,23595764546721376950962168625197482010),(301,1035947773344825441),(302,70729798219254223223267374),(303,86869069389854),(305,14564114486),(312,71032915266509249379713071),(315,100615985537169),(320,113810124955681),(327,8670879542385613029422),(328,124258908258418),(329,8671005645374336647214),(331,2028399433919380983149711151349784),(333,1515702),(334,11806208971939372072977),(337,927842139223859247),(338,16443449533),(339,1040432129907769390),(342,435600478936107654096075691201383096385566),(358,15705358456),(360,391225626700386098492039684126),(371,128658297241686),(378,102811988394045),(379,37783211994024354503131168),(383,240186967199498103152342990870),(387,1040455773166624969),(397,119861063303371),(401,14630715485),(411,8597025012095827361942),(415,127007620407462),(418,12765628834200420605963),(421,1042382087327481035551121268758),(424,129757942775889),(430,96722736381093845670412320),(437,29319808829440772280672285),(439,121510599155912),(444,1058448728715903022),(474,1058466322378367130),(476,37783211944482009621430304),(480,12987052816778924843040),(483,35560540592837951690526592687690473498),(485,120409074098346),(490,14430134386),(491,14698569842),(503,1040449725315268631),(514,160949132097927575430135726094),(519,8523287577596651708530),(527,117659959279639),(547,4746383463504526401794694638403639),(577,12214255649),(579,194620672491619),(582,129208120270962),(583,15705358563),(584,15436898419),(585,15705333875),(592,129205167038621),(599,4612122915974116999197),(600,102815746965618),(603,8375664083211111284851),(605,1035946125620854898),(621,8523382168583801094294),(622,15168135282),(626,12550840477),(641,1062978719843835950),(644,26297162157928485549760538),(645,130307833036989),(660,129207314800791),(663,114852565094406982325723196),(664,15705358400),(673,134154512908402),(683,11437526309087280939033),(699,13651153631026661179442),(701,819740898450939932),(704,222653386407942),(708,106390084357094681826557981),(711,118761685926043),(719,11879456814),(722,309521583812322030925807845408),(723,927841584031473721),(724,3579078226246335963158),(728,3383583),(731,103366643671154),(732,3514655),(735,32947139636544433371283490),(739,8523238036351483216022),(745,842273746773524594),(748,1761313),(753,3383607),(755,299607786041985620508739362830),(757,3547447),(766,123617129618052973334986786),(772,3547457),(776,120960977658043),(787,15436726392),(803,995410979054829682),(814,121508719763600),(815,309521584070576447957741535264),(816,127008023109787),(820,124259109585010),(822,12215115830),(827,309521584070576447957808676896),(829,14228791441),(830,14942272545964605792262),(838,12655011423452152913952),(843,15436021807),(853,1491001),(862,15435563055),(874,120410080764018),(880,1032495794575179479632694444058),(883,1058466322848104590),(891,103366643630194),(895,1823983689890258959),(897,134153036587122),(920,1017916332539568242),(938,309521584070535900715876286496),(944,100616052662426),(946,846779546565165170),(947,1053908841110855786),(949,842274297670320242),(951,102815813828687),(960,1053962723153625202),(963,1098993770350174322),(979,55011954377971918168129566),(988,16375799922),(994,981870486714253360),(996,11879686190),(998,842268248410013742),(1007,120960977428594),(1014,8634116675671562698867),(1021,539804123670869737564929531929),(1028,95119165472814),(1035,1058470170803527726),(1038,103366643654770),(1048,113257550340174),(1051,842273747041992818),(1058,19647258430245742634549270),(1063,12617998487),(1066,3449209),(1068,26296202859673312393682958),(1069,846779546565034098),(1072,68173412163607),(1079,36574286084320138245832736),(1089,13557268573),(1091,3547423),(1092,129208119681138),(1104,120960977617055),(1107,1040440377856114857),(1108,10604380193),(1115,16443408569),(1121,711654507394080798),(1122,128656685604951),(1125,1753177),(1126,3514721),(1130,309520072249192106574746091552),(1132,3383643),(1133,37783211921949165929889821),(1137,37783211917454912755327005),(1143,2629943),(1144,19647073926779507122053142),(1147,1292563883072208918),(1148,3449175),(1151,3383639),(1152,309521584070549423609117614102),(1155,103916131229862),(1158,117659958714422),(1160,3416445),(1161,12214599737),(1173,128658296979510),(1174,3416411),(1181,126457662914590),(1182,128656686170142),(1184,37783211921946417352228890),(1186,13824950319),(1189,981870487116439579),(1192,15704260655),(1194,14631010397),(1197,1053962173465280654),(1198,3383667),(1200,1053962723422486682),(1201,11806461178467179749408),(1202,37783211921949166198521888),(1206,102816753819802),(1215,86869271273502),(1217,1400686012351053880),(1219,128649974456375),(1225,4362543159),(1240,120410953302203),(1241,1053962723153674399),(1242,120960977617083),(1248,927808051544481870),(1263,118211594494102),(1264,120410617782426),(1279,52780249374743),(1295,134702725243050),(1303,1040449725517127830),(1309,128656686366774),(1314,113261911916591),(1318,127008761110697),(1330,1067457027952148576),(1332,118211728785558),(1336,96768432914478),(1340,10551929453568162258970),(1343,16443408573),(1344,85768417288256),(1347,571996609764109550677863374870),(1348,927808048926826553),(1362,15436726336),(1371,1666447868389384290),(1375,842272098311438490),(1385,113652309244507546731610184),(1386,86865781137438),(1388,129207382008015),(1396,128657491869786),(1412,129207784562893),(1416,12617998506),(1418,102816619479190),(1421,126456051449903),(1428,932332544577454225),(1433,126457663111222),(1438,128655074705455),(1439,127008090284239),(1440,15705161852),(1442,14020088512500852293692),(1447,10551929453568162258958),(1448,1022601344229814078840305811543),(1450,819723859510845494),(1451,122105197422654854925770786),(1452,927784407883046935),(1462,986403780672577695),(1463,102816485294234),(1471,10604478497),(1473,1294369),(1474,124807925784691),(1481,1040455773166624934),(1489,96768164479022),(1492,96718677547955175890878481),(1493,36574286205931623916429337),(1499,129207784399021),(1500,15705161824),(1510,986391134678106271),(1516,36574286124867380446691360),(1517,1040455773099507878),(1526,87421577068602),(1531,309521584070576447408052830240),(1535,119857237205085),(1544,120410080772283),(1545,115459191160925),(1548,117112015798416),(1551,927827290380312637),(1553,2398324453952106733582),(1555,981871586695684126),(1565,100616052662429),(1578,124806650757288),(1584,13825212463),(1585,103367622207080622914215958),(1586,118209849516210),(1596,15705358383),(1602,927827290380279867),(1611,129207784317098),(1613,932341891298746414),(1614,36574286124867380379582496),(1615,15705161775),(1622,15436726319),(1628,842268247806033966),(1630,15705161752),(1633,96720780832567248749453344),(1636,981863890114289680),(1639,8043708243427744768027),(1643,11843201539279130247199),(1644,240186664156269352916145717279),(1656,259998238514953939953316651042),(1658,113256207949902),(1662,85769960824925),(1663,927827291655610446),(1666,113260301246494),(1668,1441251940679155744),(1670,37783211944481459865616416),(1672,126454440779806),(1674,15435423768),(1678,15705358460),(1680,15436726368),(1684,12987070831177367224352),(1686,128658296766492),(1687,128658297274458),(1693,118209782366374),(1699,118210050850999),(1706,116010759012502),(1710,103366643867802),(1721,510079051633395754579089604622),(1724,15705161848),(1736,11843354666614263267366),(1754,127008761061542),(1755,11879653422),(1757,93469629595694),(1762,12765664863547799822362),(1764,2398324453952576544793),(1766,927789357228875799),(1767,113261912113209),(1792,981884780364947479),(1795,846779544954421390),(1796,26297162157928485549760526),(1799,119857371389982),(1804,12618009843414642122777),(1815,100066161795102),(1819,981897974974750798),(1822,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539022 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x315422684f1039d 0x3741228d550442 0x3c11c80a9024e 0xa7a00cc1670002) (w 0x88405781b5048a 0x6400ec493149a 0x2c000800f0046 0x115c06082568033)) (q (w 0x1b5c37c8431058a 0x1dc43be87890ef6 0x15c01480cd02ce 0x5e00b80010012) (w 0x306419f8a69063d 0x135452684ed0a56 0x56c10f81cf02fa 0x8e405482451aaa))) (q (q (w 0x740b38001001e 0x3c00c80170046 0x1e4200bc00b0002 0x38a00cc00f0a2e) (w 0x3c28b87e319ea 0x11407e80170032 0x5c0078235024e 0x4032800b04ee)) (q (w 0x3c0048a448017 0x2d141518cfe8033 0xb1c5d486011222 0x1e443f087e30d76) (w 0x400780110a2e 0x318400b800b0032 0x2352005c017001e 0x38dc642894103c2)))) (q (q (q (w 0x20c43f187d3199e 0x3c00885170f22 0x19413b800b002e 0x5c0078c610002) (w 0xb1c10488d48033 0x20c43f187d30d76 0x3c4a285170f22 0x318400c800b002e)) (q (w 0x1b6a005c00f002e 0x120a00bc7ad18c6 0x44400080091876 0x189a004c00b024a) (w 0x2e0078065009a 0x1eec3d785890f79 0x2402880648033 0xa9c000401d8002))) (q (q (w 0x603280090016 0x1f8436f87fb0fa9 0x4008800f0a2e 0x261508001803a) (w 0x2e000834f0da9 0x41a788170922 0xaf40448960801f 0x8c400040118002)) (q (w 0x8e1198000803b 0x2014c2dd0001 0x5240004039834e 0x11e11e8000808b) (w 0x2024c0e10001 0x37c000404d81b2 0x16e15a800080a3 0x2032c0d10001))))) (q (q (q (q (w 0x354000406b81b6 0x1be15b800080db 0x2039c2bb0001 0xaf400040758572) (w 0x1f60d1800080ef 0x2042c2370001 0xb7c000408d8562 0x26e1598000811f)) (q (w 0x204ec5d30001 0x26d400040a5943e 0x2ce2588000814f 0x205bcb110001) (w 0x245f640c1962a 0x3260ca8000818b 0x2066c7030001 0x25b400040cf8f9a))) (q (q (w 0x34e398800081a3 0x206ac84f0001 0x1dac00040d78eca 0x36e608800081b3) (w 0x206ec7870001 0x6e400040df8b8e 0x38e0dd800081c3 0x2072c4e50001)) (q (w 0x1dbc00040ed8fbe 0x3e665c800081ef 0x201ac0350001 0x351c00040fb8382) (w 0x4160e8800081fb 0x2083cd5d0001 0x754000410d903a 0x47655f8000821f)))) (q (q (q (w 0x2091c1d90001 0x7c4000412b906e 0x4d60f980008263 0x209bc3790001) (w 0x216c00041398a06 0x4f60fb80008277 0x20a0c35d0001 0x2db400041458c22)) (q (w 0x5260e68000828f 0x20a5c1fb0001 0x62400041538402 0x586703800082bf) (w 0x20b2cbb70001 0xcdc0004183881e 0x62625b8000830f 0x20c6c2270001))) (q (q (w 0x2411241918796 0x6661158000832b 0x20cec1d30001 0x3400041a189ba) (w 0x68e5b78000801b 0x2090c1210001 0x2f34000407b80f6 0x6a61098000834f)) (q (w 0x20d7c6f70001 0xdc000408b8116 0x3be0778000806f 0x207ac0f50001) (w 0x26c4000415582aa 0x6ce14980008363 0x20dac1b70001 0x94400041b785ea)))))) (q (q (q (q (q (w 0x6ee25080008373 0xa0dec5b70001 0x75c00040038012 0x260bd815a8003) (w 0xb9a067c1a3019e 0x2594211844f028a 0x347414385490eaa 0x1144958531059a)) (q (w 0x1140b88075057e 0x119c14388da82f7 0x347469685310a92 0x1340b8892b059a) (w 0x5ee022817b009b 0x123c0bd83d70521 0xa1c32f417b808a 0x113c49582cd1a3a))) (q (q (w 0x5c40a18089014e 0x29c4f081ad0a62 0x16c040808901b6 0x11c022817b011a) (w 0x12403b408d82f6 0x3cc078807882f7 0x11ac0cc407985c6 0x53c0c580790cf6)) (q (w 0x22410f815b014e 0x6d409a81a300c2 0x2340d4817b0092 0x29e438e400f801e) (w 0x182444382ed0ee6 0x29e023817a80f3 0x27840f1838d0429 0x87c0ad8009089a)))) (q (q (q (w 0x440d180770112 0x26046804d0352 0x3e04680a7001e 0x3a026c59f04b9) (w 0x6c0b8400f9706 0x29e07a808d859a 0x27c0d9400f801e 0xf40da409f8196)) (q (w 0x32e07f81030176 0x15b42b0846300cd 0xb4c167891110aa 0x50401386010c06) (w 0x20143d68549050e 0x9e3bd87450ffa 0x2ec20a83910369 0xd0c21d843f076e))) (q (q (w 0x16c443080ca80cf 0x1ef414381410bfe 0x32c049806681e7 0x1a640a1888711b2) (w 0x15b420d84230d4a 0x19e2a4845505ee 0x9c03380f30f15 0x124427a84f909f6)) (q (w 0x32a013c04500f6 0x5042ff85b11c02 0x19e3bd87ad050e 0x3cc04fc07f013d) (w 0x11405980bb00f6 0x34a41e387bc81e7 0x108c0dc85b10c92 0x2cc05d80f30286))))) (q (q (q (q (w 0x11403d802700ce 0x2ec04f40f3801e 0x5fa04fc0450166 0x194c4438101007a) (w 0x115404f81430782 0x2ec03380f30f16 0x1ec00780270166 0x18241564027808a)) (q (w 0x15b43528e2f0e3a 0x124427a897f09f6 0x1cd438c804500f6 0x106c2c7814280cf) (w 0x10f469483c1076e 0x17fc30388d9119a 0x2ec717871d055a 0x309c39a80670166))) (q (q (w 0x1ec01387190e4a 0x32a013c00f008a 0x5042ff85b113fe 0x1c9c3be89130f5e) (w 0x58c4544027804e 0x322013c045004e 0x24c25d40678922 0x5042ff85b10196)) (q (w 0x27e3138aa5050e 0x16e43248001018d 0x27c0a181b90b62 0x9c49d8b3300ce) (w 0x60138d21001e 0x45bf806d0319 0x6007802700ce 0x10c4375850d01d1)))) (q (q (q (w 0x14c41438bd9004f 0x34bc68e854908aa 0x24ac0078001059a 0x9c166409f8002) (w 0x258c15f810c804f 0x12bc3298d2d0c12 0x9c1438d2f1a52 0x3c1668d1d0a62)) (q (w 0x4495809f0002 0x134454800102e2 0x400f80010352 0x32400d807a8003) (w 0xef43f34027808a 0x204c4aa8c65023e 0x1bc15f81cf14ca 0x4082808500da))) (q (q (w 0x1fdc2488139008a 0x3c2488027001e 0xc6c147406f8002 0x9d406e8259116e) (w 0x35c1bd807f010e 0x1bc0a4823b0256 0x3e000800f008a 0x23200dc01b0599)) (q (w 0x14e2000c001001e 0xd1421d819509c6 0x257448880a10496 0x192c08c860911b2) (w 0x3e1de86530c92 0x228408480f10331 0x4dc09a80890102 0x24037c0510336))))))) (q (q (q (q (q (q (w 0x26ca004c0010922 0x1bc004811103ea 0x26000849100a2 0x1140338c971935) (w 0x17402a40678922 0x19c00f8055806e 0xa42004c0010012 0x123c0cf8083008e)) (q (w 0x40048051031a 0x24028818d003e 0x1ac0c640678002 0x154004c0090002) (w 0x2400f800100ce 0x6a00fc0a70013 0xdec0a48491004e 0x3140da81708037))) (q (q (w 0x96a00dc05d0036 0x7c00d8d2100d6 0x1c72000c0090002 0x5c3dd40099186) (w 0x3b41eb8646802f 0x6c41b781448037 0x162200fcb3f060e 0x1ef437e87af0c92)) (q (w 0x9e5a785e70b62 0xe4401388830f4d 0x2e8c264803d0242 0x2a04211867680ab) (w 0x335a033c7bd0f5e 0x1be0338963050e 0xa0c44381590171 0x2360518859169e)))) (q (q (q (w 0x1a8204fccd705d5 0x13fc10585730392 0x27c1418031029a 0x234020803f0b02) (w 0x20ec4198cfd0d9a 0x20843a788110f76 0x108c257403180de 0x1c7471787330e6a)) (q (w 0x5740b680310e4e 0x1340cb823500aa 0x6fc0ad80e5047e 0xafc03e80450926) (w 0x1df423386768063 0x1e243c586f9121a 0x40bb8db4807f 0x394018803e8083))) (q (q (w 0x11424981bf02b6 0xc60a182bf00fa 0x114249801f0082 0x5b44ad40418002) (w 0x136022831d1726 0x4fc143894b1089 0x156051895500ce 0x1c441de80bf0a11)) (q (w 0x256c18780551006 0xfc01887a702e6 0x6fc0ad80e512aa 0x1340a182bf00fa) (w 0x1d402080450926 0x8443e240318002 0x56c00e80308083 0x124c03e8001037e))))) (q (q (q (q (w 0x5740374031808a 0xfc2498bdb1af2 0x56c01482bf127a 0x1f40228493037e) (w 0x44b083d30286 0x2d02037c0450062 0x35e451d812f0122 0xa4046c23512aa)) (q (w 0x6fc0ad807500de 0x402284930062 0x14bc5a0403180fa 0x18044888bb915d2) (w 0x35e451d812f12c6 0x6fc00e815a80df 0xc403e80010926 0x3940ad401d808a))) (q (q (w 0x124c00e8b7f037e 0x76000804500fa 0x50c03385e70f4d 0x10645bf8c13007e) (w 0x6ec11c819b097e 0x22404082bf02b6 0x4dc09a81a3007a 0x40fc819d036a)) (q (w 0x15401f4031803a 0x11744b240558286 0x1c9439a897f0de6 0x1da048c71d1c5e) (w 0x9c3d3409f803a 0x23c0a1844f007e 0x56c01e801f0892 0x33c03d82bf0112)))) (q (q (q (w 0x7e400880730346 0x28bc046401f8926 0x204047809100aa 0xafc044815b0242) (w 0x7e403981a3019e 0x1154007401f803e 0x50c486877d1a52 0x7c04f400f8e72)) (q (w 0x2e0c018801d0002 0x2cfc1528542803b 0x1a34203401f87aa 0xedc20f80e90226) (w 0x55413089550a86 0xafc0d0807d02b6 0x11542d240318286 0x38243c5877b0efa))) (q (q (w 0x13ec53f8543076e 0xe3c10a852b0612 0x36dc0be803d061e 0x1294018811509aa) (w 0x7c0a182bf008a 0x3a41b540318036 0x204408a8155046a 0xc409087891006)) (q (w 0x7c0a181a1094a 0x383c3d340318036 0x7c0a1801b0062 0x740d78047057e) (w 0x1143c0801b8002 0xf542a1401f803a 0x1c4099403184c2 0xc24285829b0a56)))))) (q (q (q (q (q (w 0x1841ea854314fe 0x56c08a84d51b6e 0x1d403e80010062 0x2ee2018c045003a) (w 0x4bc51d8d7904aa 0x142c295407192aa 0xc7c181833f013f 0x5a426a8db702fa)) (q (w 0x50c038802902b6 0x1d415f801f0062 0x6c03e80450002 0x6e00e80471706) (w 0x2ca00fcd9112c5 0x12400dc01d0036 0x24b46e28210803b 0x28c2d985b501ce))) (q (q (w 0x3c3b9403194f2 0xc43c2878b0ef6 0x1e9a007c14312aa 0x1b44aa800f0012) (w 0x2ec000804d0286 0x7402284930036 0x307c16a80f68013 0x1bc036812f046a)) (q (w 0x2400e80450036 0x3e0368b7e8013 0x258a004c01b0012 0x192400c83c1036e) (w 0xc653c85b10bfe 0x24343be82d51a19 0x1363c5877b0ee6 0x20ec40182d50dc1)))) (q (q (q (w 0x29e401885b30f76 0x38bc46d87348063 0x151c02680310e3a 0x33411a89550286) (w 0x2ec08680490cc2 0x2400d805b0136 0xa1c257405b8002 0x4bc5a08bb9118a)) (q (w 0x432037ca3b1af2 0x1c6004801b0136 0x277c20983f5086d 0x26c03f8087019a) (w 0x8d203ac0090036 0x1d40a1807100de 0x2dfa02dc04500b6 0x26c004805b021a))) (q (q (w 0x21c20c40098036 0x1984000405b80fe 0x15602a809080e3 0x1b40988075857e) (w 0x6c03d804900e2 0x167c03040718012 0x16c5c28dbb029e 0x154090405b8192)) (q (w 0x1b4098814b057e 0x24038801d00b6 0x25546e240558036 0xafc03c40418082) (w 0x80c02080b70c86 0x1b402d814300aa 0x6c038801d0176 0x1d405b40418012))))) (q (q (q (q (w 0x1984036807b0092 0x15600d80010012 0x15400e806d0119 0x6c007801b0082) (w 0x1064448000803b 0x1e9c01885470099 0x50c11a89550a86 0x19840368087057e)) (q (w 0x2ec0248047016e 0x6c004801d0002 0x50c013804c8063 0x150c20c893d0a8e) (w 0x21c11a82bf097e 0x484124804700fe 0x29c403680b7007a 0x40208049029e))) (q (q (w 0xc400d8009003a 0x2940438542804f 0x9c3e4815b0046 0x2400e800103f2) (w 0x2600d800f0036 0xc7c1828a7f0f71 0x4ec068815b0306 0x5241bd80d9013a)) (q (w 0x59c11d8d3b00fa 0x61c48380d4801f 0x124c52684c302b6 0x240b3804500fa) (w 0x3846da401b8002 0x53c0a987c903fa 0x400481670036 0x34114800e8037)))) (q (q (q (w 0x6c11d822f01a6 0x1ca004c0010012 0x67a006c05d02f2 0x1ac004400f8106) (w 0x7602b80f88037 0xafc10e801f00cd 0x2dc09b81bb0cda 0x1f240a7815d0286)) (q (w 0x7e01b80ef00fa 0x2ba42a48bab1979 0x7c0088a3b1682 0x2024090800d0286) (w 0x4601b80ef00fa 0x23c09b8129025d 0x44408480730102 0x6c00e800d0022))) (q (q (w 0xdc00080ef00fa 0x27c0de400d8012 0x17418f8303067e 0x45426a8db702fa) (w 0xdc03e815b02d2 0x24000800d000a 0x4403580b28023 0x1ba008c00d0012)) (q (w 0x8c1308543001e 0x5440878029046a 0x1400880370286 0x1ac0048001001a) (w 0x1743f640058012 0x1f400d81ab020a 0x59c004803701de 0x141538001000a)))))))) (q (q (q (q (q (q (q (w 0x1ba2000c0010012 0x23dc08140059846 0xcc40344009812e 0x1a244b185610ac6) (w 0x1ba2006c2870bfe 0x7b4002400f9b92 0x1ed43968001001e 0x1ba41428008800b)) (q (w 0x1400081e503ce 0x428a87b50e5a 0x165c180011636 0x3422004c5490019) (w 0x7b40f3826d11de 0x2914000400d9326 0x464a28000801f 0x35cc2d882070011))) (q (q (w 0x2d643a087d70206 0x145c3f185a70fc2 0x1425280010022 0x2ada004c0011a0a) (w 0x106c32c8413090e 0x9b42b186ff0126 0x180c2f1895d10aa 0x1ea46e782ef0bfe)) (q (w 0x1f843a084d9094a 0xa2c4c1401180a6 0x1b7c00dc5570852 0x7b40f380110286) (w 0x1402988310fc2 0x468280010012 0x12a004c001193e 0xa006c001001a)))) (q (q (q (w 0x20ec14280970b52 0x1bc43de88051026 0xe20d8751104a 0x38043728bf70ddd) (w 0x12c4c98405012e 0x69459f841b0006 0xe00280090002 0x1ef4116834b1075)) (q (w 0x6600c86fc8023 0xb54210841d0159 0x1d3c410802519fa 0x101414389130af6) (w 0xbc02f80110032 0x16d40518001069e 0x50c5a785b10c92 0x5c4c984048023))) (q (q (w 0x2d3c2da88f90022 0x400181430146 0x32001c0050012 0xf4004800507de) (w 0x1ebc05e87ba8023 0x3200bc73d0f5a 0xc00881430146 0x360c2855e8007)) (q (w 0x14443db89870809 0x1edc4c38cd88023 0x14440f681e712a2 0x64c0a180a30022) (w 0x2400180010926 0xbec5694003800a 0x6142fe85bf0cce 0x15b42af824705b2))))) (q (q (q (q (w 0x244442a867717b2 0x1bcc325864d08ce 0x1ccc02f8423005a 0xbc391872712fe) (w 0x24252834f034a 0x1439a87290e2a 0x2f62008c4d90006 0x106c4bf87331c5e)) (q (w 0x1459f87271c1e 0x2600880030012 0x1c8c4bf82d10e65 0xc00887250012) (w 0xe00080030066 0x3414b4009801e 0xb6416b8855193a 0x264326846705aa))) (q (q (w 0x5401686f9007e 0x1e245aa890d00be 0x1dfc39c834f005e 0x98c59f81430f16) (w 0xac3bd400d8efa 0x1ce4252877d001a 0x2cfc0a1837b0f16 0x2459e84d904c6)) (q (w 0x400280030e32 0x5ac01c815a8007 0x9d413d807701a2 0x15dc1db84da800b) (w 0x2004c005043a 0x12fc0b2400d8a2e 0x9f420b80df04f2 0xb3c1dc89650836)))) (q (q (q (w 0x10ac009400f8a9e 0xb942b181ef085e 0x16d40b7891110aa 0x79c08140118b66) (w 0x4e10282070022 0x215400accf50ac5 0x1f843d482ef0c06 0x1f844e087a91512)) (q (w 0x129400080130033 0x27043d487410fae 0x136400687e30fc2 0x5600a87e08027) (w 0x37c5a2803519fd 0x1a6400a827d05ca 0x2704004895d0d12 0x82435d87e30fc2))) (q (q (w 0x1b7a004c7a90002 0x3c5ab867d012a 0x50c0048e370fa6 0x1d043eb80bb1b9a) (w 0x1ea400080930fc6 0x240f381008013 0x410282070022 0x1ea43a087d7094a)) (q (w 0x13643f187e11382 0xc00680130032 0x343ea8001193e 0x2004c001195a) (w 0x48a004c0091a0a 0x2006c001010a 0x34414f400f81f6 0x21445380fd0cc2)))))) (q (q (q (q (q (w 0x3c0048003063a 0x57c13a400f8006 0xe402485290182 0xea008c0850322) (w 0x4288851506f6 0x2400780110286 0x5c3de40138006 0x63c1a882fe802b)) (q (w 0x9cc276830f0126 0x135452688a70182 0x1dc047815b02d6 0x2554036810701ca) (w 0x8b440983bd02ea 0x2140a18751100a 0x15246868116802f 0x41c03682348033))) (q (q (w 0x108c00c82bf05aa 0x9f448086e48033 0x5ac06082730126 0x394083808f02b6) (w 0xef4471870700da 0x5c2a480190fee 0x4c0a18015010a 0x144428a837b0022)) (q (w 0x24001800f0002 0xc00085150042 0x5e024800c8027 0x5c3ff80bd12a1) (w 0x20cc3a587ef106a 0x4288800f0026 0x3e001800906f6 0x106c7078ad517b1)))) (q (q (q (w 0x1c9c3998b3f034a 0x2f400887248027 0x25fc39380130e46 0x1c541bd87330e6a) (w 0x1364001800f0e3a 0x3c0008d110012 0x2e0c000800f0066 0x2610d852a8007)) (q (w 0x492007c0630215 0x232c0e2401180ca 0x86408e40138286 0x21408380a90546) (w 0x42200bc0030002 0x2b6406d80590cba 0x663738529069e 0x1a00ec0a90005))) (q (q (w 0x12003c777024e 0xc00380af010a 0x6a002c00300d6 0x20c436f886f03ca) (w 0x1f4421187770b4e 0x32b464f87e1000a 0x1f5400b80010a2e 0x1e0008517128a)) (q (w 0x1f4c380845702e9 0x108c003805100ca 0x1f543f080050fa2 0xc6568c9f0e82) (w 0x428b85110a2a 0x55c2788076800b 0xc7451783c90112 0x2f62003c0010326))))) (q (q (q (q (w 0xa1c2a4845501d2 0x1ed4405882d105e 0x2ac00387fd0f06 0x428a80030032) (w 0x64c63c4007800a 0x1400080070926 0xafc08b8804800f 0x1641d7816116a2)) (q (w 0x201200bc47d0c92 0x330c16a875102ea 0x3ac3298609002e 0x545ff80e908fa) (w 0x4b43c540178286 0x21bc2ff854911fe 0xc8c6648209053a 0x1b342ab86a88037))) (q (q (w 0x342414e81e50d66 0x11f432986090bd6 0x2ca446586ab0036 0x145c00a8515002e) (w 0x1df200ac1430a22 0x400180150186 0xc00c8143000a 0x327200ac007000a)) (q (w 0x20cc21184470ece 0x544a88785130e 0x428880070286 0x293412d880a800f) (w 0x86401c815b0312 0x214083801900ee 0x428a8003003a 0x1c0068007000a)))) (q (q (q (w 0x140358002800b 0x134c004815a800b 0x13bc1da80e50766 0x69c09281470072) (w 0x400780810106 0xc00281110212 0x17640098000800f 0x4443b08007000a)) (q (w 0x46568003000a 0x1c09e8012800f 0x1d8400080050bb2 0x4400180050222) (w 0x42a003c0050006 0x2600881110502 0xe0018005000e 0x1592002cc9f0001))) (q (q (w 0x17ac344826d009e 0xc3c70c863911fe 0x1e212848d150e 0x36001848d0341) (w 0x160028001195a 0x23c2007ce3d0001 0x4620281e703da 0x5240008271001d)) (q (w 0x3e002800306f6 0x14443db80070f5d 0x1aac000800f0286 0x5243b980970f76) (w 0x1b6c001800506f6 0x1e00086bd0e3a 0x2c2005c0030015 0x402381810cd2))))))) (q (q (q (q (w 0x2c24001837b0292 0x46c04b8404801f 0x9c418e86eb0f0a 0x1444001837b0292) (w 0x443c240138002 0x3a00ac5110dd6 0x4c20f8015091a 0xdec0a486ab0002)) (q (w 0x97c0018007000a 0x42007c0030002 0x14543c186e9012e 0x3c00386ab0002) (w 0xc002837b0292 0xc12f8000800f 0x38a003cb83000e 0x1b24104886f0a8e))) (q (q (w 0x12bc38680651652 0x20cc41a80e912a2 0x1aac00685110f6e 0xdec0a48001094a) (w 0x360038003000a 0x2007c0010d7a 0x1ac04540118d2e 0x3422009c0070006)) (q (w 0xca42a9860919e2 0x34a405a8c9d0ca6 0x20bc3fe84550086 0x10a400180010e92) (w 0x50c00085151016 0x3c00880130016 0xdec0a4800d0d56 0x468a8003000a)))) (q (w 0x524003866d001a 0x31e4001800506f6 0x1c0048001001a 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h73 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539022 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4130,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1181 u95 95) u119 119),Z2185,Z3615⟩,⟨(R u73 (R u65 Z446 65) 73),Z1398,(R (R Z2460 u47 47) u64 64),Z3840⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2773,Z3949⟩,⟨(R u18 Z983 18),(R u55 Z1968 55),Z3325,Z4043⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4149 u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1242,Z2228,Z3680⟩,⟨Z530,Z1447,(R u98 (R u82 Z2586 82) 98),Z3877⟩,⟨Z786,(R (R Z1795 u67 67) u97 97),(R u120 Z2901 120),Z3969⟩,⟨Z1046,Z2020,Z3434,Z4062⟩⟩,⟨⟨Z305,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨Z628,Z1501,(R (R Z2641 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z3993⟩,⟨(R u18 Z1089 18),(R Z2088 u9 9),Z3491,Z4081⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1332 82),Z2342,Z3794⟩,⟨(R u73 Z663 73),(R (R Z1550 u96 96) u126 126),Z2706,(R Z3929 u76 76)⟩,⟨Z934,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u55 Z1133 55),(R u34 Z2128 34),Z3561,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4134 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨(R u73 (R u65 Z452 65) 73),Z1403,Z2512,Z3858⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),(R u120 Z2795 120),Z3954⟩,⟨(R u82 Z998 82),(R Z1980 u47 47),Z3337,(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1260 u9 9),Z2233,Z3697⟩,⟨(R u73 Z550 73),(R (R Z1469 u31 31) u61 61),Z2598,(R Z3895 u76 76)⟩,⟨Z791,(R u34 Z1802 34),(R u128 (R u120 Z2905 120) 128),Z3973⟩,⟨Z1064,(R u120 Z2040 120),Z3451,(R Z4067 u96 96)⟩⟩,⟨⟨Z310,(R u18 Z1302 18),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z638,Z1507,(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨(R u18 Z891 18),Z1880,Z2966,Z4005⟩,⟨Z1100,(R u73 Z2094 73),Z3498,Z4093⟩⟩,⟨⟨Z363,(R (R Z1363 u31 31) u59 59),Z2351,Z3801⟩,⟨Z690,(R (R Z1628 u31 31) u64 64),(R Z2725 u61 61),(R Z3934 u76 76)⟩,⟨Z950,(R u34 Z1923 34),Z3196,Z4029⟩,⟨(R u55 Z1142 55),(R u34 Z2135 34),Z3578,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4139 u112 112) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨(R (R Z511 u66 66) u76 76),Z1411,(R (R Z2538 u81 81) u97 97),Z3863⟩,⟨Z777,Z1751,(R u63 (R u55 Z2821 55) 63),(R Z3959 u124 124)⟩,⟨(R u82 Z1009 82),Z1997,Z3372,Z4053⟩⟩,⟨⟨⟨Z261,Z4159,Z261,Z261⟩,(R u73 Z1267 73),Z2242,Z3716⟩,⟨Z571,Z1478,(R u55 Z2606 55),Z3900⟩,⟨Z795,(R u34 Z1813 34),Z2932,Z3978⟩,⟨(R (R Z1074 u69 69) u81 81),(R u120 Z2053 120),Z3460,(R Z4071 u96 96)⟩⟩,⟨⟨Z318,(R u18 Z1308 18),Z2330,Z3763⟩,⟨Z647,Z1514,(R Z2670 u56 56),(R Z3918 u76 76)⟩,⟨(R u82 Z907 82),(R (R Z1900 u69 69) u97 97),Z2977,(R Z4015 u126 126)⟩,⟨(R u82 Z1109 82),Z2102,Z3525,Z4103⟩⟩,⟨⟨Z386,(R Z1388 u95 95),(R (R Z2378 u112 112) u126 126),Z3820⟩,⟨Z713,(R u34 (R u1 Z1663 1) 34),Z2745,(R (R Z3939 u76 76) u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),Z4034⟩,⟨Z1156,(R u98 Z2151 98),Z3591,Z4121⟩⟩⟩,⟨⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R u120 Z1224 120),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z519,Z1418,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z782,Z1778,(R (R u55 Z2829 55) u56 56),Z3964⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),Z3417,Z4057⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4166 u126 126),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1274,Z2276,Z3724⟩,⟨Z591,(R (R Z1496 u95 95) u125 125),Z2623,Z3904⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R u18 Z1082 18),Z2067,Z3465,(R Z4076 u96 96)⟩⟩,⟨⟨Z335,(R u82 Z1325 82),Z2335,Z3773⟩,⟨Z654,Z1520,Z2700,(R Z3924 u76 76)⟩,⟨(R u82 Z914 82),Z1905,Z3001,Z4020⟩,⟨(R u82 Z1120 82),Z2117,Z3546,Z4107⟩⟩,⟨⟨Z405,(R (R Z1392 u95 95) u123 123),Z2450,Z3830⟩,⟨Z722,(R u34 Z1714 34),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u18 Z971 18),Z1955,Z3319,Z4039⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),Z3596,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4131 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨(R u73 (R u65 Z447 65) 73),Z1399,(R Z2461 u64 64),Z3841⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),(R Z2776 u56 56),Z3950⟩,⟨(R u18 Z984 18),(R u55 Z1970 55),Z3327,Z4044⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4150 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2229,Z3684⟩,⟨Z531,Z1453,(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨Z787,(R (R Z1796 u67 67) u97 97),(R u128 (R u120 Z2902 120) 128),Z3970⟩,⟨Z1051,Z2026,Z3437,(R Z4063 u124 124)⟩⟩,⟨⟨Z307,(R u18 Z1293 18),Z2307,Z3741⟩,⟨Z632,Z1502,(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u18 Z1093 18),(R Z2089 u9 9),Z3493,Z4083⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1337,Z2343,Z3795⟩,⟨(R Z668 u69 69),(R (R Z1552 u96 96) u126 126),(R u55 Z2712 55),(R Z3930 u76 76)⟩,⟨Z937,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),Z4026⟩,⟨Z1135,(R u34 Z2131 34),Z3572,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4135 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1196,(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨(R u73 Z455 73),Z1404,Z2513,Z3859⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1740 98),(R Z2804 u126 126),Z3955⟩,⟨(R u82 Z999 82),Z1985,Z3339,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,Z2235,Z3703⟩,⟨(R u73 Z551 73),(R (R Z1470 u31 31) u61 61),(R u55 Z2600 55),Z3896⟩,⟨Z792,(R u34 Z1810 34),(R u120 (R Z2908 u119 119) 120),Z3974⟩,⟨(R (R Z1070 u69 69) u81 81),Z2041,Z3452,(R Z4068 u96 96)⟩⟩,⟨⟨Z314,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨(R Z639 u9 9),Z1509,Z2647,Z3915⟩,⟨(R u18 Z894 18),Z1881,Z2968,Z4007⟩,⟨(R u82 Z1103 82),Z2096,Z3505,Z4097⟩⟩,⟨⟨Z372,(R (R Z1364 u31 31) u59 59),Z2362,Z3813⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2732,(R Z3935 u76 76)⟩,⟨Z952,(R u34 Z1924 34),Z3197,Z4031⟩,⟨(R u55 Z1145 55),(R u34 Z2137 34),Z3579,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4140 u112 112) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1212 120),(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z512,Z1412,(R (R Z2539 u81 81) u97 97),Z3864⟩,⟨Z778,Z1753,(R u63 (R u55 Z2823 55) 63),(R Z3960 u126 126)⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3385,Z4054⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4160 u124 124),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1268,Z2243,Z3718⟩,⟨Z574,Z1481,(R u55 Z2607 55),Z3901⟩,⟨Z796,(R u34 Z1814 34),(R (R Z2933 u59 59) u61 61),(R Z3979 u124 124)⟩,⟨Z1076,(R u120 Z2056 120),Z3462,(R Z4072 u96 96)⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2331,Z3764⟩,⟨Z648,Z1515,(R u120 Z2679 120),(R Z3919 u76 76)⟩,⟨(R u82 Z909 82),(R (R Z1901 u69 69) u97 97),Z2978,Z4017⟩,⟨(R u82 Z1113 82),(R u73 Z2103 73),Z3531,Z4104⟩⟩,⟨⟨Z387,(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3821⟩,⟨Z717,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),(R Z4035 u96 96)⟩,⟨Z1158,(R u98 Z2154 98),Z3593,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4144,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u120 Z1227 120),Z2223,Z3651⟩,⟨Z520,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z783,Z1780,(R u128 (R u120 Z2896 120) 128),Z3965⟩,⟨Z1032,Z2011,Z3420,Z4058⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4167 u124 124) u126 126),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u73 Z1277 73),(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2624,Z3906⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u98 Z1828 98),Z2946,Z3985⟩,⟨(R u18 Z1083 18),Z2070,Z3467,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z336,(R u82 Z1328 82),Z2337,Z3774⟩,⟨(R u73 Z656 73),Z1526,(R u55 Z2701 55),(R (R Z3925 u76 76) u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1906 34),(R (R Z3017 u124 124) u126 126),Z4022⟩,⟨Z1126,(R u34 Z2119 34),Z3553,Z4108⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1393 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨Z724,(R u34 Z1719 34),Z2753,Z3945⟩,⟨(R u18 Z974 18),Z1958,Z3321,Z4040⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3603,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z4132 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1184,(R Z2192 u47 47),Z3617⟩,⟨(R u73 (R u65 Z449 65) 73),Z1400,Z2488,Z3848⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),(R u120 Z2782 120),Z3951⟩,⟨(R u18 Z985 18),(R u55 Z1974 55),Z3328,Z4045⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4151 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1256 u9 9),Z2230,Z3688⟩,⟨Z532,Z1455,Z2594,Z3879⟩,⟨Z789,Z1799,(R u128 (R u120 Z2903 120) 128),Z3971⟩,⟨Z1053,Z2029,Z3439,(R Z4064 u126 126)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),Z2311,Z3745⟩,⟨Z633,Z1503,(R Z2643 u119 119),Z3911⟩,⟨(R u18 Z886 18),Z1872,(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u18 Z1094 18),Z2091,Z3495,(R Z4085 u112 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1341,Z2344,Z3799⟩,⟨Z671,Z1617,(R u55 Z2713 55),(R (R Z3931 u76 76) u112 112)⟩,⟨Z940,(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),Z4027⟩,⟨(R u55 Z1136 55),(R u34 Z2132 34),Z3574,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4136 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1199,Z2198,Z3632⟩,⟨(R (R Z484 u2 2) u9 9),Z1406,Z2525,Z3860⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2817 55) 63),Z3956⟩,⟨(R u82 Z1000 82),Z1988,Z3341,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4156 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u73 Z1264 73),Z2239,Z3704⟩,⟨(R u73 Z554 73),(R (R Z1471 u31 31) u61 61),(R u55 Z2601 55),Z3897⟩,⟨Z793,(R u34 Z1811 34),Z2912,Z3975⟩,⟨(R Z1071 u81 81),(R u120 Z2043 120),Z3456,(R Z4069 u96 96)⟩⟩,⟨⟨Z315,(R u18 Z1305 18),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R Z643 u9 9),Z1510,Z2655,(R Z3916 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z2969,Z4011⟩,⟨(R u82 Z1107 82),(R u73 Z2097 73),Z3521,(R Z4099 u124 124)⟩⟩,⟨⟨Z377,(R (R Z1366 u31 31) u59 59),Z2364,Z3816⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),Z2733,(R Z3937 u76 76)⟩,⟨Z961,(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64),(R Z4032 u124 124)⟩,⟨(R u55 Z1148 55),(R u98 Z2145 98),Z3582,Z4118⟩⟩⟩,⟨⟨⟨⟨Z146,Z4141,Z146,Z146⟩,(R u120 Z1215 120),(R Z2220 u123 123),Z3639⟩,⟨Z517,Z1413,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z780,Z1769,(R u63 (R u55 Z2824 55) 63),Z3961⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),Z3395,Z4055⟩⟩,⟨⟨⟨Z287,(R Z4161 u126 126),Z287,Z287⟩,(R u73 Z1271 73),(R (R Z2270 u112 112) u124 124),Z3719⟩,⟨Z588,Z1490,(R u55 Z2613 55),Z3902⟩,⟨Z797,(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),(R Z3980 u126 126)⟩,⟨(R u18 Z1077 18),(R Z2059 u112 112),Z3463,(R Z4073 u96 96)⟩⟩,⟨⟨Z323,(R u82 Z1319 82),Z2332,Z3765⟩,⟨(R u73 Z650 73),Z1516,(R u120 Z2680 120),(R Z3922 u76 76)⟩,⟨(R u82 Z910 82),(R (R Z1903 u69 69) u97 97),Z2989,Z4018⟩,⟨(R u82 Z1115 82),(R u73 Z2106 73),Z3536,(R Z4105 u112 112)⟩⟩,⟨⟨Z402,(R (R Z1390 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3823⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1948 98),Z3317,Z4036⟩,⟨Z1161,(R u98 Z2157 98),Z3594,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4147,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1235,Z2224,Z3661⟩,⟨Z522,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z784,Z1789,(R u128 (R u120 Z2899 120) 128),(R Z3966 u96 96)⟩,⟨Z1038,Z2013,Z3424,Z4059⟩⟩,⟨⟨Z300,(R u73 Z1280 73),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2630,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2958,(R Z3987 u96 96)⟩,⟨(R u18 Z1087 18),Z2076,Z3488,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z346,(R u82 Z1329 82),Z2339,Z3784⟩,⟨(R u73 Z657 73),Z1532,(R u55 Z2703 55),(R Z3926 u76 76)⟩,⟨Z917,(R u34 Z1910 34),Z3087,Z4023⟩,⟨Z1129,(R u34 Z2122 34),Z3559,Z4109⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1394,(R (R Z2458 u47 47) u64 64),Z3835⟩,⟨Z735,(R u34 Z1720 34),Z2761,(R Z3946 u96 96)⟩,⟨(R u18 Z981 18),(R u55 Z1961 55),Z3323,(R Z4041 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2170,Z3613,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4133 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨(R u73 (R u65 Z450 65) 73),Z1401,Z2511,Z3854⟩,⟨Z751,(R u98 Z1737 98),(R u120 Z2783 120),(R Z3952 u112 112)⟩,⟨(R u82 Z997 82),(R u55 Z1977 55),Z3333,Z4047⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4152 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1259 u9 9),Z2231,Z3691⟩,⟨(R Z536 u9 9),Z1464,(R u55 Z2595 55),Z3881⟩,⟨Z790,(R u34 Z1800 34),(R u120 Z2904 120),(R Z3972 u112 112)⟩,⟨Z1058,(R Z2034 u56 56),Z3445,(R Z4065 u96 96)⟩⟩,⟨⟨Z309,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z634,Z1504,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R u18 Z890 18),Z1875,Z2965,(R Z3999 u112 112)⟩,⟨(R u18 Z1095 18),Z2093,Z3496,Z4091⟩⟩,⟨⟨Z353,Z1344,Z2345,Z3800⟩,⟨Z674,(R Z1627 u31 31),(R u55 Z2716 55),(R Z3933 u76 76)⟩,⟨Z948,(R u34 Z1922 34),Z3194,Z4028⟩,⟨(R u55 Z1139 55),(R u34 Z2134 34),Z3575,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4138 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u56 56),Z2205,Z3633⟩,⟨(R u73 Z491 73),Z1407,(R (R Z2537 u81 81) u97 97),Z3861⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,(R u63 (R u55 Z2820 55) 63),Z3958⟩,⟨(R u82 Z1007 82),Z1991,Z3352,Z4051⟩⟩,⟨⟨⟨Z249,(R Z4157 u126 126),Z249,Z249⟩,Z1265,Z2240,Z3706⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),Z2604,Z3898⟩,⟨Z794,(R u34 Z1812 34),Z2922,Z3976⟩,⟨(R (R Z1072 u69 69) u81 81),(R u120 Z2047 120),Z3458,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z317,(R u18 Z1306 18),Z2329,Z3762⟩,⟨(R u73 Z645 73),Z1513,Z2656,(R Z3917 u126 126)⟩,⟨(R u82 Z906 82),Z1892,Z2972,(R Z4013 u124 124)⟩,⟨(R u82 Z1108 82),(R u73 Z2100 73),Z3524,(R Z4101 u126 126)⟩⟩,⟨⟨Z378,(R (R Z1367 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3817⟩,⟨Z709,(R (R Z1631 u31 31) u64 64),Z2736,(R (R Z3938 u76 76) u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),(R Z4033 u126 126)⟩,⟨(R Z1150 u31 31),(R u98 Z2148 98),Z3589,Z4119⟩⟩⟩,⟨⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u120 Z1218 120),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z518,Z1415,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z781,Z1777,(R u63 (R u55 Z2826 55) 63),Z3963⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3412,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4165 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u73 Z1273 73),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3722⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),(R Z2618 u59 59),(R Z3903 u96 96)⟩,⟨Z805,(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u18 Z1081 18),Z2064,Z3464,(R Z4074 u96 96)⟩⟩,⟨⟨Z334,(R u82 Z1323 82),Z2333,Z3769⟩,⟨(R u73 Z651 73),Z1519,(R Z2697 u124 124),(R Z3923 u76 76)⟩,⟨(R u82 Z912 82),(R (R Z1904 u69 69) u97 97),Z2990,(R Z4019 u96 96)⟩,⟨(R u82 Z1119 82),(R u73 Z2109 73),Z3543,Z4106⟩⟩,⟨⟨Z403,(R Z1391 u123 123),Z2446,Z3824⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨Z970,(R u98 Z1950 98),Z3318,Z4038⟩,⟨Z1167,(R u98 Z2158 98),Z3595,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4148,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1236,Z2226,Z3670⟩,⟨Z529,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨Z785,(R (R Z1794 u67 67) u97 97),(R u128 (R u120 Z2900 120) 128),Z3967⟩,⟨Z1043,Z2016,Z3432,Z4060⟩⟩,⟨⟨Z302,Z1288,(R (R Z2300 u47 47) u61 61),Z3737⟩,⟨Z622,Z1500,Z2636,Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z3989⟩,⟨(R u18 Z1088 18),(R Z2086 u9 9),Z3489,Z4079⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1331 82),Z2341,Z3793⟩,⟨Z660,Z1534,(R u55 Z2704 55),(R Z3928 u76 76)⟩,⟨Z922,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4024⟩,⟨Z1130,(R u34 Z2125 34),Z3560,Z4111⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1395,(R (R Z2459 u47 47) u64 64),Z3837⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1723 34),Z2762,Z3947⟩,⟨(R u18 Z982 18),(R u55 Z1964 55),Z3324,Z4042⟩,⟨(R (R Z1180 u95 95) u119 119),Z2174,Z3614,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
