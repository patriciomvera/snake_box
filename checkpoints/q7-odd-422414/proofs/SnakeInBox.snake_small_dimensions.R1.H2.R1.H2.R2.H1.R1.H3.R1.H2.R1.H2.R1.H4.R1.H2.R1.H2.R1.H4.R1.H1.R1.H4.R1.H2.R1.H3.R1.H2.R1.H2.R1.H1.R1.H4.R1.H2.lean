import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 139103053652125) (lf 548888)) (node (lf 117108525670547) (lf 1581243) (lf 9298226494919463764140) (lf 102266258800686)) (node (lf 18144022470673) (lf 129207314768011) (lf 1711436585126035516) (lf 15034171482)) (node (lf 129204227498123) (lf 16443416725) (lf 3359063) (lf 129204227498123))) (node (node (lf 11208351879) (lf 12282388631) (lf 2007269) (lf 117658213859356)) (node (lf 963857191810515078) (lf 1441187618913386528) (lf 132506990739632) (lf 117659958689846)) (node (lf 319523) (lf 1843405) (lf 3514795) (lf 16913268860)) (node (lf 12684992653) (lf 48934106603545) (lf 3244397) (lf 12684992653))) (node (node (lf 11476885643) (lf 1116998273120780468) (lf 136904835915945) (lf 117658348077086)) (node (lf 120407194837147) (lf 1876181) (lf 112434528969722038816768052) (lf 15369453626)) (node (lf 1876141) (lf 1080987069563076752) (lf 3211559) (lf 133056611369066)) (node (lf 1450033) (lf 1558295504352788506) (lf 3539321) (lf 1450033))) (node (node (lf 11745222791) (lf 35738222026781) (lf 1062978719843958954) (lf 1335363)) (node (lf 103914654638235) (lf 7047028745) (lf 66528305946681) (lf 136352327729216)) (node (lf 3825541159) (lf 1089988771796639890) (lf 3350935) (lf 3825541159)) (node (lf 1466419) (lf 12839492372788570325020) (lf 105562780467216) (lf 1466419)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 1859683) (lf 1875992)) (node (lf 47830836387863) (lf 1532087) (lf 925743) (lf 119858445107246)) (node (lf 35736342749201) (lf 7315628109) (lf 139104597410012) (lf 128657491050586)) (node (lf 6862972516324592599178) (lf 1540279456911474710) (lf 3539287) (lf 6862972516324592599178))) (node (node (lf 13356032135) (lf 35737953558581) (lf 128108608643271) (lf 126454307012636)) (node (lf 48932092911641) (lf 106115557171377) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 1368227) (lf 1974473) (lf 3522841) (lf 16107044965)) (node (lf 26941189349415) (lf 123709622509781) (lf 3285391) (lf 26941189349415))) (node (node (lf 918828891648401546) (lf 1414163272303001626) (lf 8855486620552901755048) (lf 126454441230366)) (node (lf 120407194820755) (lf 14430052551) (lf 136905641320629) (lf 133053390143546)) (node (lf 30239724216359) (lf 102158438020455122562727954) (lf 3326251) (lf 136355548954736)) (node (lf 62126769446953) (lf 120960977617098) (lf 3391869) (lf 62126769446953))) (node (node (lf 1543675923) (lf 68723570860061) (lf 1941613) (lf 1835043)) (node (lf 8117414157133615890572) (lf 1777865) (lf 136905641238745) (lf 1835075)) (node (lf 7046832169) (lf 5973385299) (lf 3506497) (lf 7046832169)) (node (lf 133603213615283) (lf 123709890977949) (lf 126453501706256) (lf 133603213615283)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 1089997568963535010) (lf 16241279000)) (node (lf 30238650327047) (lf 1499295) (lf 1648379043383132206) (lf 128654538260526)) (node (lf 35736342700049) (lf 15906480331) (lf 1139544861982818492) (lf 138553095848026)) (node (lf 7315234859) (lf 119311441748119) (lf 3539291) (lf 7315234859))) (node (node (lf 2885902347) (lf 66524279136281) (lf 127558852821158) (lf 136349911810076)) (node (lf 32437673631771) (lf 680003) (lf 133605898215603) (lf 136351656640566)) (node (lf 368681) (lf 1974417) (lf 3440927) (lf 16912449637)) (node (lf 3154468903) (lf 136903762043081) (lf 3424627) (lf 3154468903))) (node (node (lf 25840603766799) (lf 12685107355) (lf 7315742795) (lf 136350046027806)) (node (lf 6862900449933387776138) (lf 15503909063) (lf 139104933028053) (lf 119859653066816)) (node (lf 127005338443943) (lf 133605361361107) (lf 3424567) (lf 127005338443943)) (node (lf 132503030849709) (lf 120410617757850) (lf 3383707) (lf 132503030849709))) (node (node (lf 10403111059) (lf 139100906021037) (lf 132507057873101) (lf 15704342563)) (node (lf 1288047087694561294) (lf 12175328511995280900106) (lf 136905574121656) (lf 119861129461846)) (node (lf 12416589993) (lf 14564368595) (lf 3293509) (lf 12416589993)) (node (lf 133603213598867) (lf 121510733389981) (lf 136349106503696) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 12416639155) (lf 958565) (lf 95667980976156)) (node (lf 118209782145171) (lf 35738222010417) (lf 7584161841) (lf 138550143057966)) (node (lf 123705863938193) (lf 15906611405) (lf 3293443) (lf 15705309290)) (node (lf 12684992683) (lf 972895731106496662) (lf 3514795) (lf 12684992683))) (node (node (lf 13624254603) (lf 136901614297257) (lf 136905372803303) (lf 100066161770526)) (node (lf 50029859659795) (lf 1745097) (lf 133605831098546) (lf 117660227125306)) (node (lf 1417385) (lf 16175079625) (lf 3195173) (lf 133056342933606)) (node (lf 11745452199) (lf 1117012018962530504) (lf 3252619) (lf 11745452199))) (node (node (lf 11745239183) (lf 12550758555) (lf 130307900137643) (lf 12214255651)) (node (lf 1286173) (lf 1035945575462789254) (lf 9150688575524852891828) (lf 126456722931776)) (node (lf 127005338427527) (lf 120410953375891) (lf 3391803) (lf 127005338427527)) (node (lf 132504104607913) (lf 68725718605901) (lf 10939924496) (lf 132504104607913))) (node (node (lf 14161240211) (lf 139100905971869) (lf 130307900154029) (lf 16241680498)) (node (lf 10671579287) (lf 129206375243915) (lf 2072701) (lf 128657222615126)) (node (lf 58827831894059) (lf 14832836821) (lf 3260747) (lf 58827831894059)) (node (lf 4094074901) (lf 139103322218701) (lf 11677319192) (lf 4094074901))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 8265136760400524181660) (lf 14362001432)) (node (lf 1237015) (lf 1581239) (lf 9298240007367613317292) (lf 105564793733166)) (node (lf 35736342749213) (lf 1053962173263995018) (lf 139104664527037) (lf 14630559834)) (node (lf 129205167055019) (lf 1761367) (lf 3408215) (lf 129205167055019))) (node (node (lf 13355835527) (lf 12282290327) (lf 1892455) (lf 119857237147676)) (node (lf 963870386419851410) (lf 1441187618644951072) (lf 1990771) (lf 119858981978166)) (node (lf 352291) (lf 1974477) (lf 3547567) (lf 15436914790)) (node (lf 15906349229) (lf 66526426882121) (lf 3309933) (lf 15906349229))) (node (node (lf 13624369291) (lf 1116998273120780456) (lf 136905372803273) (lf 119857371365406)) (node (lf 120407060603027) (lf 125358554317000) (lf 112434676557187076642734132) (lf 126456320278586)) (node (lf 1876149) (lf 1728595) (lf 3309863) (lf 136355146301546)) (node (lf 35737416622097) (lf 121510733439179) (lf 3187075) (lf 35737416622097))) (node (node (lf 11745353871) (lf 68723839311931) (lf 129758144315562) (lf 14362001443)) (node (lf 8117288054694580748428) (lf 1646791) (lf 1693419988130267192) (lf 138551351017536)) (node (lf 7046766631) (lf 1089990970819895442) (lf 3375425) (lf 7046766631)) (node (lf 63225878470707) (lf 123709890978005) (lf 117657408552976) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 15435874328)) (node (lf 47832447000599) (lf 1532079) (lf 876647) (lf 15033810990)) (node (lf 18143888220177) (lf 12249124504285601153036) (lf 139104597409980) (lf 131956025983066)) (node (lf 3288703019) (lf 1540279456911376406) (lf 3359067) (lf 3288703019))) (node (node (lf 9740205152083120300038) (lf 35737953558569) (lf 128108608413863) (lf 128653330300956)) (node (lf 84628054252200188107210772) (lf 869298094524989600) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 1400995) (lf 1646737) (lf 3391773) (lf 16108003440)) (node (lf 3288719403) (lf 136903762043093) (lf 3309935) (lf 3288719403))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 9150634525732254580904) (lf 128653464518686)) (node (lf 120407194820747) (lf 15503794375) (lf 139104664576213) (lf 136351925076026)) (node (lf 30239724199943) (lf 120410953392339) (lf 3277107) (lf 138554572243056)) (node (lf 62126769446929) (lf 990912328639266970) (lf 3416479) (lf 62126769446929))) (node (node (lf 1812111379) (lf 68723839311901) (lf 68727060930667) (lf 1835171)) (node (lf 1302559) (lf 1908937) (lf 136905641238713) (lf 15435874371)) (node (lf 11879653543) (lf 7852433491) (lf 3522881) (lf 11879653543)) (node (lf 133602810945683) (lf 139103053766869) (lf 128652524994576) (lf 133602810945683)))) (node (node (node (lf 1006706695) (lf 1396146674501828630) (lf 1089999767986790562) (lf 16643981336)) (node (lf 47830836371463) (lf 1433759) (lf 1974385) (lf 131953073193006)) (node (lf 123705863954589) (lf 1810637) (lf 3162371) (lf 1835109)) (node (lf 4094042157) (lf 118211661586583) (lf 3244381) (lf 4094042157))) (node (node (lf 5033517067) (lf 66524816023577) (lf 127558852591782) (lf 138548935098396)) (node (lf 50029859676187) (lf 811075) (lf 134156727894226) (lf 138550679928886)) (node (lf 10773348927599370633250) (lf 16175079629) (lf 3490079) (lf 16913309820)) (node (lf 3154468879) (lf 136904298930389) (lf 3506547) (lf 3154468879))) (node (node (lf 9731956875) (lf 103916399648939) (lf 7315742763) (lf 138549069316126)) (node (lf 8043618172539944263826) (lf 14430036103) (lf 139104933028021) (lf 15033958464)) (node (lf 127005875314855) (lf 120410819158163) (lf 3506487) (lf 127005875314855)) (node (lf 132503030849705) (lf 1810525) (lf 9663873040) (lf 132503030849705))) (node (node (lf 12013723795) (lf 139100906021021) (lf 132507057873069) (lf 15704809578)) (node (lf 1288046537603203086) (lf 14698520779) (lf 136905573990584) (lf 15034138710)) (node (lf 15637815465) (lf 14832804051) (lf 3342661) (lf 15637815465)) (node (lf 6863008549520194945170) (lf 139103053766813) (lf 138548129792016) (lf 6863008549520194945170)))) (node (node (node (lf 4764917767) (lf 12416639143) (lf 1876195) (lf 100066027552796)) (node (lf 118208171532423) (lf 11806208974138999439392) (lf 16175177961) (lf 102266795671606)) (node (lf 123708011454621) (lf 1663175) (lf 3326211) (lf 16107962480)) (node (lf 15906218155) (lf 118761685827734) (lf 3162467) (lf 15906218155))) (node (node (lf 10403045515) (lf 136902151184565) (lf 132506789404873) (lf 102265185058846)) (node (lf 32437673615371) (lf 1876169) (lf 2007157) (lf 119859250413626)) (node (lf 1482921) (lf 15101141137) (lf 3227941) (lf 136354877866086)) (node (lf 11745452175) (lf 1794139) (lf 3375481) (lf 11745452175))) (node (node (lf 10671480971) (lf 1548349) (lf 129207851638955) (lf 12215148598)) (node (lf 51131384569877) (lf 1646665) (lf 9298262528114529304756) (lf 128655746220096)) (node (lf 127005875298439) (lf 133605092909203) (lf 3440955) (lf 127005875298439)) (node (lf 132504104607889) (lf 51133398229021) (lf 95667175669776) (lf 132504104607889))) (node (node (lf 14161436819) (lf 139100905906333) (lf 139104396091597) (lf 16644333688)) (node (lf 10671546511) (lf 15772377291) (lf 68727329235005) (lf 131955757547606)) (node (lf 90068884478223274941366282) (lf 16443449557) (lf 3342667) (lf 90068884478223274941366282)) (node (lf 7852236853) (lf 123709890863261) (lf 12214255640) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 12416622741) (lf 9298167940976408625308) (lf 14630469656)) (node (lf 17044108140563) (lf 1581231) (lf 925803) (lf 11677491246)) (node (lf 18144022437905) (lf 6241755211) (lf 139104664395965) (lf 15369715802)) (node (lf 129204361715851) (lf 48934106587159) (lf 3424599) (lf 129204361715851))) (node (node (lf 11208417415) (lf 828762948696850582) (lf 6913024071) (lf 15033663516)) (node (lf 963870385950048390) (lf 12953559201) (lf 64329148424243) (lf 15033876534)) (node (lf 417827) (lf 1679505) (lf 3211529) (lf 15704342629)) (node (lf 15906218125) (lf 48934106505241) (lf 3342701) (lf 15906218125))) (node (node (lf 13624500363) (lf 1531963) (lf 136905372803241) (lf 15033679902)) (node (lf 120407060603019) (lf 1630279) (lf 139104933028083) (lf 128655343566906)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 3244331) (lf 138554169589866)) (node (lf 62126769446959) (lf 121510733439131) (lf 3219847) (lf 62126769446959))) (node (node (lf 6420178585566483398790) (lf 33539064438813) (lf 1062978719843958954) (lf 14362632278)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1693419988130136120) (lf 14362001475)) (node (lf 3825606697) (lf 1089990970954113170) (lf 3408193) (lf 3825606697)) (node (lf 92487031319405306755432466) (lf 123709890977997) (lf 119856431841296) (lf 92487031319405306755432466)))) (node (node (node (lf 1335443) (lf 1499191) (lf 133606435250403) (lf 15704342552)) (node (lf 30238650327059) (lf 1532063) (lf 876591) (lf 15369355310)) (node (lf 35736342732825) (lf 1679563) (lf 139104597278908) (lf 133055537627226)) (node (lf 4094009387) (lf 1540278906820018198) (lf 3391835) (lf 4094009387))) (node (node (lf 2885787659) (lf 35737953558553) (lf 127008828350631) (lf 131951865233436)) (node (lf 84628054252200188107210760) (lf 581699) (lf 1666395090623021106) (lf 131953610063926)) (node (lf 1466531) (lf 1974497) (lf 3359007) (lf 16242221170)) (node (lf 3288719399) (lf 123709622509769) (lf 3359091) (lf 3288719399))) (node (node (lf 17043571204107) (lf 1414162721943142426) (lf 9150666052578913616040) (lf 131951999451166)) (node (lf 120409073868947) (lf 127008023060679) (lf 139104664576181) (lf 138550948364346)) (node (lf 56628540203047) (lf 133605092925651) (lf 3359031) (lf 138554706460786)) (node (lf 106114751783085) (lf 120960977617050) (lf 3441021) (lf 106114751783085))) (node (node (lf 3422724115) (lf 103916399665309) (lf 110016382146554406048989228) (lf 1876131)) (node (lf 1288047087694594070) (lf 15638143177) (lf 136904835801273) (lf 15704342595)) (node (lf 12416524455) (lf 6241853525) (lf 3547567) (lf 12416524455)) (node (lf 133603213631667) (lf 121510733455517) (lf 131951059927056) (lf 133603213631667)))) (node (node (node (lf 1543626759) (lf 1396146674501730326) (lf 827491) (lf 16912449560)) (node (lf 47832447049751) (lf 864793395251757214) (lf 7584194665) (lf 133052584837166)) (node (lf 123705863954577) (lf 1941709) (lf 3187075) (lf 1876192)) (node (lf 7315365933) (lf 118761685926086) (lf 3277149) (lf 7315365933))) (node (node (lf 9597722763) (lf 136901614297269) (lf 127008761233574) (lf 10940039198)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 134156727894194) (lf 105565599039546)) (node (lf 1417379) (lf 15101173905) (lf 3522847) (lf 128658296356966)) (node (lf 3154436111) (lf 136904298930377) (lf 3539315) (lf 3154436111))) (node (node (lf 9731956871) (lf 12550824107) (lf 7181459531) (lf 11677319203)) (node (lf 8043618172539944263818) (lf 15503777927) (lf 139104664330421) (lf 12885729344)) (node (lf 127004935774343) (lf 133604958691475) (lf 3522871) (lf 127004935774343)) (node (lf 132504104607919) (lf 68725718605909) (lf 85771570872336) (lf 132504104607919))) (node (node (lf 14161207443) (lf 139101174472885) (lf 139104127639757) (lf 16107044899)) (node (lf 10805829787) (lf 15772262603) (lf 136904768684216) (lf 15369683030)) (node (lf 15637881001) (lf 16443416787) (lf 3211591) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 139103322218709) (lf 10469212184) (lf 8929061900174174208146)))) (node (node (node (lf 4765048839) (lf 12416639127) (lf 1908965) (lf 102265050841116)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 16175177905) (lf 105565330604086)) (node (lf 864779649745649808) (lf 1630351) (lf 3350935) (lf 16242180210)) (node (lf 12685025453) (lf 118211594469526) (lf 3228003) (lf 12685025453))) (node (node (lf 11476787339) (lf 136902151184553) (lf 132506789404841) (lf 105563719991326)) (node (lf 50029859659787) (lf 1745101) (lf 68727597867123) (lf 15033909306)) (node (lf 1876137) (lf 16174882961) (lf 3260709) (lf 138553901154406)) (node (lf 11745419407) (lf 1558296054712647706) (lf 3424633) (lf 11745419407))) (node (node (lf 11745222795) (lf 35738222026805) (lf 129758144512202) (lf 12482723875)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 9298276040562678857908) (lf 131954281152576)) (node (lf 6715398561535624495238) (lf 133605361344659) (lf 3506491) (lf 6715398561535624495238)) (node (lf 7084346957107568115856) (lf 68725718605853) (lf 100065222246416) (lf 7084346957107568115856))) (node (node (lf 1220629) (lf 7084401006900703232156) (lf 139104396091565) (lf 16912449571)) (node (lf 1318945) (lf 14698504331) (lf 1711436585663037500) (lf 133055269191766)) (node (lf 129204361732267) (lf 14564368533) (lf 3375437) (lf 129204361732267)) (node (lf 12416622771) (lf 139103322218653) (lf 12482723864) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 16443187381) (lf 123709823844512) (lf 1835032)) (node (lf 30238650343447) (lf 1581215) (lf 925799) (lf 117659421818926)) (node (lf 35736342749209) (lf 7315497035) (lf 139104127525053) (lf 126458467762266)) (node (lf 129205167022219) (lf 1540279456911474758) (lf 3490135) (lf 129205167022219))) (node (node (lf 13355901063) (lf 1515577) (lf 6913024039) (lf 15369207836)) (node (lf 963870386419851398) (lf 12953526433) (lf 1666395641519816786) (lf 15369420854)) (node (lf 811043) (lf 1843401) (lf 3277077) (lf 15705350250)) (node (lf 1433647) (lf 66526426882073) (lf 3244399) (lf 1433647))) (node (node (lf 42333143965709) (lf 1414163272303001642) (lf 132506789159081) (lf 15369224222)) (node (lf 120409073885339) (lf 12027736542807803314182) (lf 136905641320661) (lf 131953878499386)) (node (lf 1368103) (lf 63228026183699) (lf 3309867) (lf 133057014022256)) (node (lf 62125695688721) (lf 120410684874907) (lf 3375485) (lf 62125695688721))) (node (node (lf 1204243) (lf 68723570860077) (lf 129207784521898) (lf 14631067738)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 1693419987324829752) (lf 14630469699)) (node (lf 3288670217) (lf 1744981) (lf 3440961) (lf 3288670217)) (node (lf 133602945179827) (lf 139103322218715) (lf 15033565200) (lf 133602945179827)))) (node (node (node (lf 89070240874630) (lf 11437233557518980268054) (lf 1053968771944571042) (lf 16107044888)) (node (lf 47830836371475) (lf 1499311) (lf 843823) (lf 126455514972206)) (node (lf 35736342732817) (lf 14832738507) (lf 139104060407996) (lf 136354072559706)) (node (lf 3020251149) (lf 119311441748167) (lf 3490139) (lf 3020251149))) (node (node (lf 5033287691) (lf 66524816023607) (lf 127558852821190) (lf 133051376877596)) (node (lf 1269787) (lf 614467) (lf 134706483585203) (lf 133053121708086)) (node (lf 1859747) (lf 1843345) (lf 3408159) (lf 16644874360)) (node (lf 3288719375) (lf 136904298930391) (lf 3391859) (lf 3288719375))) (node (node (lf 17043571204103) (lf 12685107379) (lf 1925227) (lf 133051511095326)) (node (lf 120409073868939) (lf 127007083520135) (lf 134706483601589) (lf 117660629778496)) (node (lf 88859811084653856798556166) (lf 118211795902611) (lf 3408183) (lf 138555109113976)) (node (lf 97318524526737) (lf 120960977551514) (lf 3539325) (lf 97318524526737))) (node (node (lf 12013707411) (lf 139100906021045) (lf 139104396091627) (lf 15436374118)) (node (lf 1288047087694594062) (lf 1663051) (lf 136905574121688) (lf 16107044931)) (node (lf 15637749927) (lf 7852433429) (lf 3227973) (lf 15637749927)) (node (lf 133602945163411) (lf 139103053766861) (lf 133050571571216) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 1396146124410372118) (lf 893029) (lf 86871887822876)) (node (lf 118208171532435) (lf 1581121) (lf 7584194609) (lf 136351119769646)) (node (lf 123708011454623) (lf 1679501) (lf 3195139) (lf 15436873830)) (node (lf 11879686315) (lf 118761685926038) (lf 3318163) (lf 11879686315))) (node (node (lf 10403029131) (lf 136902151184567) (lf 1908841) (lf 95668115193886)) (node (lf 32437673615379) (lf 1679561) (lf 134156727763122) (lf 12482797626)) (node (lf 1482915) (lf 16174915729) (lf 3178789) (lf 131956831289446)) (node (lf 11879702699) (lf 1008925627905638600) (lf 3342709) (lf 11879702699))) (node (node (lf 10671497359) (lf 12550824091) (lf 130307900334283) (lf 11678277678)) (node (lf 8043618172539877081226) (lf 127008023044231) (lf 9298276040563618513076) (lf 15369502784)) (node (lf 127005875364007) (lf 133605361377491) (lf 3359035) (lf 127005875364007)) (node (lf 132504104607917) (lf 51133398294557) (lf 86871082516496) (lf 132504104607917))) (node (node (lf 12013756563) (lf 139101174472877) (lf 139104127639725) (lf 16107462768)) (node (lf 10805829783) (lf 129207314784459) (lf 1121530463204868280) (lf 126458199326806)) (node (lf 1400875) (lf 14295916693) (lf 3342663) (lf 1400875)) (node (lf 7852204085) (lf 123709890928797) (lf 10603446296) (lf 7852204085)))) (node (node (node (lf 10134610055) (lf 12282388647) (lf 1941733) (lf 105563585773596)) (node (lf 819742003734659206) (lf 1441187618913452064) (lf 16175145137) (lf 12214362166)) (node (lf 1008911880453079184) (lf 13557612686) (lf 3449251) (lf 16644833400)) (node (lf 15906250925) (lf 1777753) (lf 3309923) (lf 15906250925))) (node (node (lf 13624270987) (lf 864792845495992488) (lf 136904835915977) (lf 10603749406)) (node (lf 50031738740763) (lf 1876173) (lf 68727329415221) (lf 12483076154)) (node (lf 1482925) (lf 16175079569) (lf 3326245) (lf 131957099724906)) (node (lf 792729753094504590) (lf 1558296054712582170) (lf 3449251) (lf 792729753094504590))) (node (node (lf 10671480967) (lf 35738222026797) (lf 129758144512170) (lf 12886237248)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 2039929) (lf 133053792796736)) (node (lf 8486322021408760414342) (lf 981902380739747986) (lf 3522875) (lf 8486322021408760414342)) (node (lf 8855301943827363070096) (lf 12839352759550854397980) (lf 102264245534736) (lf 8855301943827363070096))) (node (node (lf 10182981059645553156114) (lf 9298023808194401697964) (lf 8855504637150434525356) (lf 100067235512366)) (node (lf 18144022470681) (lf 15772246155) (lf 1711436585662906428) (lf 138552827412566)) (node (lf 129205167038635) (lf 16443482325) (lf 3342675) (lf 129205167038635)) (node (lf 12685058227) (lf 139103053717661) (lf 12885426200) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0a3a8c3570729 0x17820e3c1c70396 0x71e0e385db038a 0xb0a3a9c2330c1d) (w 0xb8c18f475585d2 0x1cdc244868e8eaf 0x121c24786928d1f 0x1744296468f8d1e)) (q (w 0x3b43acc5630a5b 0x1d762e885628eb7 0x3b23afc7590541 0xf40324761817e) (w 0x15ae291856a8ec7 0x14cc15185210ad1 0x16f62df85bc8ad3 0x2fc35e47658ace))) (q (q (w 0x1da6206842e8ecf 0x155a3b5c5d10b75 0x7bc00745578ba2 0x1dae3b5854c8edb) (w 0x11323b7c2fb0791 0xc343aa477182de 0xc9419582c28ee7 0x14d629185348eeb)) (q (w 0x1d823bbc3a70c0d 0x9843164779812a 0x121424587368ef7 0x1dfe05f80ee8efb) (w 0x179a3c0c773063d 0x7c400747838212 0x8bc1084785825a 0x1e26131829c8f0f)))) (q (q (q (w 0x1e2e17182e90735 0x142a3c6c1fd03e5 0x158a3c7c1990336 0x1e4e12387918aae) (w 0x101c3cac3710ee5 0x15ba3cbc3cf079a 0x1e6615a85930b72 0x12da3cdc1570861)) (q (w 0x11bc22e479d898a 0xa843ac80f08f3f 0x1e8e14286368f43 0x147c2a847a5850e) (w 0x15922a8c2150a3f 0xa843d3c5c90b96 0x162e2e8858a8f53 0x15623d5c5210ab9))) (q (q (w 0x1eb629785598b96 0x3a3d5c7ab0b1d 0x162c2e346678cce 0x1ec61f987208f5f) (w 0x3a32fc65f001d 0xc9c161466b8cd6 0x101c1fc83f50f67 0x1ece1f287b28f6b)) (q (w 0x1ede1fc83f50585 0x34e06a800901a5 0x3a06ac3210585 0x1532336c2c30cda) (w 0x1d94272454d8ba2 0x1eee2a685628f73 0x78412447bd842a 0x1f0629085528f7f))))) (q (q (q (q (w 0x14223e1c533042a 0x16123e2c41f0842 0x1f1e29885858b7e 0x17442c047c98716) (w 0x14c23e6c5bb0f97 0x1f0410b47cf8a3e 0x196c00747d18a66 0x1f4e1f782c28cb7)) (q (w 0x14ca2e4c5cb0b91 0x1d742c045218a42 0x1b4c117871e8a67 0x19940a245818d4a) (w 0x108428546658dea 0x147429f475d883e 0x1314279451d8266 0x1f562ac854e8a7f))) (q (q (w 0x12d23ebc2170492 0x103422f47d9898a 0x1f7619c87b68fb7 0x160c3efc5cb0b19) (w 0x1d2a3f1c3bd0fc3 0x1d2a3f2c73d0872 0x131427747e7865a 0x54421e84328fd3)) (q (w 0x1fb617e83c88fd7 0x1fbe32684850c95 0x18ce13182610c65 0x1fc636182610c51) (w 0x18be31782610d91 0x1fce30c826b0d31 0x3a3fac56901e1 0x2cc38047f78cae)))) (q (q (q (w 0x11e423047f98c4a 0xe5a3fdc2f502fa 0xbac22547fd869e 0x121c39f444b8942) (w 0x108427847ff8916 0x12343494801883a 0x121434848038e7e 0x1c62348c8030912)) (q (w 0x20163458803891a 0x201e0cc81a308c5 0x202620f83150905 0x202e15c82bd0681) (w 0x906121813b0481 0x16c2121c1c30545 0x156e2ad85b18b7e 0xc7c2dfc30d0605))) (q (q (w 0x16b62e885ac901b 0x1e9c14f45d18ac6 0x153a407c4ff0f4f 0x204e2d788118b96) (w 0x922240c41f0901 0x170c28948158f22 0x205e09980010a6e 0x16ba40cc4bd0ca1)) (q (w 0x8bc36d45af8b96 0x2064329481b8e86 0x207611686029033 0x144e28a85130001) (w 0x12aa28ac2e305b1 0x145418f481f897a 0x8b411786128a2b 0x208e3c8824a9043)))))) (q (q (q (q (q (w 0x5e636581790d2d 0xb0a412c2310bed 0x148c2af48278652 0x4bc20d84108a47) (w 0x157e2ab85c68823 0x119a414c2fb063d 0xa8a415c03d007e 0x11bc22f482d845e)) (q (w 0x12ec12d850c905f 0x20ce23785089063 0x12b241ac22f0c79 0xfac3e9483783c6) (w 0x136241cc3c90fa7 0x1eec109483b86f6 0x20fe25d850c907b 0x14223eac7d5048d))) (q (q (w 0x922420c50f0412 0xdd41b0484383c6 0x211e24e847e908b 0x1eca424c37f0a1d) (w 0x18c3fb47b387c6 0xbec1e8484b80be 0x213e268850c909b 0x214634981c30bd9)) (q (w 0x2142429c1a7038a 0x11ac2804851838e 0x215611886e088d7 0xe5c16483a90585) (w 0xb241cd4857873a 0xd5c1e84859875a 0x2176168831e90b7 0xf2242fc3e50585)))) (q (q (q (w 0x474203486187ca 0x2196134861e90c7 0x1e2c1cb83790585 0x21a6172839690cf) (w 0x77a435c30f0799 0x1e541cd41df827e 0x21b61bd82c28f2b 0x21be1d483ad0585)) (q (w 0xf32438c2d30739 0xb0a439c2c306f2 0xb941614875876a 0x2046408858c90ef) (w 0x136a43cc3730585 0x21ee27784f5040e 0x101a43ec3e310bd 0x5d422440f781ee))) (q (q (w 0x3da224c4ef09e6 0x574218487f86e2 0x35619380d49103 0x21ea441c3390585) (w 0x101a442c4ef0842 0x96c287488785d2 0x222e1bd85089113 0x223633f822d0bf1)) (q (w 0x292207c41b081d 0xd5c1cb488f80ea 0xfbc17b83ce9123 0x22561bf84b29127) (w 0x143244bc351079a 0x5d4279489987ce 0x21a41ce489b89de 0x22763e3838890d3))))) (q (q (q (q (w 0x3b2435c86b07a1 0x10b4208489f8112 0x228e2e5852e9143 0x84a452c7ad01dd) (w 0xd140f183bd1022 0xbac17184329023 0x22a620684b2914f 0x3c2455c7ad0495)) (q (w 0x512456c2130f9e 0x226c28482030346 0x9ac14f48af89e6 0x1ee63dc829e9163) (w 0x1aca459c1d90941 0x228c2c648b584c6 0x21d61d988748b1b 0x1182441c3331105))) (q (q (w 0xba43b982c3062a 0x228e05880ec88c3 0x22de2e981010be9 0x15ea45cc2d10739) (w 0x4178851b0ac2 0xbd423a845c9177 0x514239844c917b 0x161a45fc4cf098e)) (q (w 0x84a3e0c2130f82 0x230607687cf8f9e 0x230e1c487c701e1 0x10c23e4c7c901d9) (w 0x231e0a988c5887a 0x17e22b9c5730569 0x55446248c9874e 0x10c2462c1450906)))) (q (q (q (w 0x4e445f842f0052 0x12cc26784cb118a 0x1a3a462c2bd081a 0x233634588cb865a) (w 0x1a02467c49b09dd 0x17e2468c68304c6 0x161a469c67f0462 0x61c3c245878b32)) (q (w 0x7cc004818891ab 0x236617f800e91af 0x155246dc28d0c6d 0x9c1cb45558ada) (w 0x7c18f48dd872a 0x1e9414688d091bf 0xcb434548d18c6e 0x238e134824891c3))) (q (q (w 0x10c40ae82ff0ed9 0x4e40cd88bf08ce 0x2384241476d881a 0x1a3446282bd0eda) (w 0x12cc26584b90cae 0x13d23b6c8cd081a 0x11c434748bf8472 0x2316346876d0586)) (q (w 0x235a472c3af0891 0x10c4014815311aa 0x51426e8441085e 0x12cc25c84670402) (w 0x11d423c88c5081a 0x195c3b682c30622 0x254076476d8d1a 0x235e18a82c2918b))))))) (q (q (q (q (q (q (w 0x16141c448e7869a 0x10c40b684f491d3 0x11e40a248eb8882 0x13cc1ba84c90586) (w 0x10c2476c40d11d6 0x12d2477c44102a6 0x1432478c4c903ce 0xb0c1b88373115e)) (q (w 0x235a457c475098a 0x23ce3b6868d06ea 0x8fa47ac68d11ad 0x23b409f82a70432) (w 0xdcc241840711d6 0x1ec1af82bd06e2 0x10341dd88f3096a 0x239c4668657115e))) (q (q (w 0x22be346876d0d16 0xf3c02082590311 0xc4418c847908ce 0x22bc34483510586) (w 0x10343b6868d0cae 0x15bc15a4259919a 0x10c401488d88adf 0x66c2268467085e)) (q (w 0xb5421a48af8272 0x10bc3b8843491b3 0x5dc3c982a08ee3 0xc6c1978467038e) (w 0xa9407e86810d06 0x1434203825b049e 0x22bc25a848303c2 0xd541b8837506e6)))) (q (q (q (w 0x1db432b88f5057a 0x1a3420687710d16 0x96612c88cd0d26 0x9623b6c43909dd) (w 0x1314284425991c2 0x218617b88608f27 0x12da457c4bb09fd 0xefa470c4c903ce)) (q (w 0x15c415a48e7817e 0x15c617b83c8856b 0x12cc25c820109b9 0x163e2cc858e91db) (w 0x1a022ccc0cf07a1 0x25410948db91b6 0x2cc05a88da91e7 0x23d61f5850891b7))) (q (q (w 0x132c47bc3f50a11 0x23ee04a867e91f3 0x142247ec3e30edd 0x113444048ff8f6e) (w 0x3c0c481ef0272 0x131c3b882d50f0a 0xcb402284b90966 0xb0a32bc68d0cae)) (q (w 0x11743468657061a 0x96446687db081a 0x220616883948caf 0x1a2a466c55f09fd) (w 0x3fc44f46578cae 0x103e097840e9203 0x5720fac12d03e9 0x108426c415d8252))))) (q (q (q (q (w 0x136e21084da89b3 0x622209c12f0825 0x4a40af41898256 0x135e21084d682bf) (w 0x13720f9c12d03e5 0x107c23f44dd8842 0x113620e844c88ff 0x1e32241c41f0905)) (q (w 0xa5c428478d825a 0x212e02d884a90a3 0x5ea41dc4211075 0xabc178417b8246) (w 0x130e20c84c285e3 0x792260c4190981 0x105c2364125824a 0xd26158834883cb))) (q (q (w 0xb1a0a7c121029d 0x49c20542c7855a 0x102e20f8846824f 0x2236c2af1175) (w 0x146c00045198a32 0x628b80008a37 0x4ca28bc5370265 0x14ec09945378a72)) (q (w 0x4ce29e81328a73 0x1242185c57d0615 0x16ac248453b8b4e 0x14ae2e5852a8923) (w 0x166a294c56d0a51 0x1714000453d8b86 0x14de2e285368003 0x14e22b6c5b90b39)))) (q (q (q (w 0x16e42b745398b72 0x15e62d485788adf 0x1462099c5a90265 0x165c15a45198b2e) (w 0x15262b08548856b 0x3a28dc5610a35 0x4dc00741298252 0x4be097800e826f)) (q (w 0x3a095c12b001d 0x4d4007412d825a 0x1586330800e826b 0x3a2bec635001d) (w 0x19e400745978cde 0x167633b800e8b37 0x3a2d3c67b001d 0x176400745a98ce6))) (q (q (w 0x1e0038144801f 0x512005c00b0289 0xacc093400d801a 0x106c2094127882a) (w 0x102e18a840a828b 0x13cc0ad82550f19 0xcb416a8771086a 0xdc41ba812b096a)) (q (w 0x104e02282c306aa 0x104a20ac15b03e5 0x1a3432b87db061a 0x232c12c840d08ba) (w 0x104e2ac824884b3 0x4b22d5c0b511c5 0x227a2dcc00b000e 0x44c2fc8637017e)))))) (q (q (q (q (q (w 0x98414f45c381fa 0xd7c03d84b48b8b 0x18dc148867e8b97 0xe24044808b0bb3) (w 0x195e2c680ee8c6b 0xe22330c2630491 0x254337c4e50f9a 0x14ba339c67f11a6)) (q (w 0xdcc44a44138826 0x12d41ba84b88cef 0x19ee19686908cf3 0x68c23f425984b2) (w 0x23dc44ac50d108f 0x14043d783be9177 0x238e13483dd016a 0x1d7a47bc4c70ed9))) (q (q (w 0xa2434085c304c6 0x3400387f68b87 0x2cc44f475f8016 0x3f408d85f90c32) (w 0x14c41d388e89207 0x1e9414188fa91d3 0x98c063868091f7 0x2416458829f0c32)) (q (w 0x23da483c2890d01 0x172427f49098766 0x1ebe3d783bc9217 0x2241de87e10711) (w 0xef2486c345074e 0x171c27f490f91b6 0xef4340858b04d2 0x1a1a488c8db0502)))) (q (q (q (w 0x24561a289139102 0x245448749119222 0x1fcc27f85c70b16 0x1a641e989110d06) (w 0xdcc1fb83790c32 0x1a5c25e83e30d12 0xfd434c82590d2a 0x232e465868d0586)) (q (w 0x18dc2fc83a70ce5 0x242c297490f822e 0x40434080ed04d2 0x19ba485c7a50502) (w 0x240c341466f8116 0x171c27f826b11a2 0xef42c8858b0a6a 0x1122481c8db068a))) (q (q (w 0x1a34161837f06f2 0x204434049119196 0x19fc04588db0502 0x89c1e982370bf2) (w 0xa7424b85009023 0x16442c5856b0b8e 0x1a0c3f988db077a 0x1a641e983451022)) (q (w 0x13cc48982270c32 0xdcc1fa83791222 0xf8c34483f706fe 0x96434a868d0586) (w 0x204619686931196 0x227c465c58d0779 0x45c31b85f90166 0x1ebc27f491181fa))))) (q (q (q (q (w 0xef23d7c269016a 0x244e27f85ab094a 0x19ca48ac759053d 0x24341d380bf120e) (w 0x186408986370bf2 0xd1440884071206 0x19ce12c8695097a 0x2241c485330545)) (q (w 0x17e431b83a70466 0x46c08981c70d06 0x101c299c0fd0232 0x1a6433983dd0c32) (w 0xd1434986971022 0x2432339c2590d2a 0x45431b85f90166 0x98448388d2822b))) (q (q (w 0x16442b582a10546 0x24441de8683038e 0x186407e811511b6 0x1a5434983450a66) (w 0x15a4462411584b2 0x71c33f88d30c6e 0xa04144828d0d06 0x20fc487490381fa)) (q (w 0x11b241fc283054a 0x3bc0478093009a 0x78c2ec49079146 0x162c12483c1120e) (w 0xa842b1852d0aae 0x20fc34181c704c2 0x176c46d89030d02 0x186408a83db065e)))) (q (q (q (w 0x195420380fd0a66 0xd1422786931022 0x1a5c33982590d2a 0x1024234845c822b) (w 0x19ce0f188c08bb3 0x19fc4698681010e 0x1e9414182810bf2 0x1ea427f483f81fa)) (q (w 0x1ea625e83dd04d6 0x18da469c8810d1d 0xe6c04180f701da 0x158c296868f05a2) (w 0xdd4286825b0542 0x71c3d4869911a6 0x1a4c46d883f0d06 0x3de197840701fa))) (q (q (w 0x1a643d4c2730a19 0x129c3b084bd0d02 0x1dc41cd84090106 0x2204168834306ea) (w 0x158c29685ad0d1e 0x17e431b82330546 0x46c0898683038e 0x3f419780f70c32)) (q (w 0x204434682c3080e 0x1a4c12c86950d2e 0x120a07bc1150d0e 0x20fe23381158336) (w 0xc6c20888d388ba 0x101a46dc3951102 0x3dc34849039022 0x23a604488e881ef)))))))) (q (q (q (q (q (q (q (w 0x1f02483c0210251 0xe24118890d83c6 0xa0447d867f0d02 0xa8a47dc39f0506) (w 0xcbc2ed81c70222 0x12f427285c10ad6 0x18d2487c6830466 0x71c14e85630f96)) (q (w 0x1a64286825b065e 0x23ec3418233121e 0xdec1cf86931022 0xea434383450bf2) (w 0x96434a868d0586 0x19ba07bc0f70d2e 0x12ec25346358462 0xcb407b466f8812))) (q (q (w 0xa7c41884e481ef 0x16243e5856b0b76 0x79415a85a291f7 0x243e17d83ce8b47) (w 0x172425385d909f9 0xbec2b185650b5a 0x12f413586910542 0x1c43fb44a781fa)) (q (w 0xf34021839711ba 0xb0c2ecc34b0792 0x1a42488c8110d1a 0xbec34849178ede) (w 0x14d444f80af079e 0x246604483890b12 0xe1c23f82c51051 0x226428488fb0346)))) (q (q (q (w 0x71c11984a70d32 0x18dc08b884b0d06 0x14cc30c85f91232 0x245c1a1837506a6) (w 0x244434388c9065e 0x1a34161840701fa 0x1a4c12c86951022 0x129e07b86890d2e)) (q (w 0x129610984a509c9 0x227a253c32d094d 0xcb448b4533820a 0x3dc34484a706e2) (w 0x3de408868d0586 0x1eba183c30708d9 0xecc48144a787ba 0x1a5e34682c301ee))) (q (q (w 0x78c2b185570b55 0x1a0433f888d053e 0xa4446886190d06 0x3ac0898117051a) (w 0x80c3af411781fa 0x13cc284850d08ee 0x1a0634684d11136 0x2cc25d80871215)) (q (w 0x1864279867f07ba 0x46c15382830bf2 0x1341a383068f5f 0xef41df8501009e) (w 0x14b42c585c901de 0x2cc15085630aca 0x195430c87f307ba 0x236c34343078d32))))) (q (q (q (q (w 0xd1e34a8343068a 0xb7428d8577058d 0x227c1c683890172 0x13c026852d0f96) (w 0x22415187f50ac6 0x18642e1888c8c33 0x17e407e86550d0a 0x39c05780ec8b87)) (q (w 0xc2b180490a5a 0x27c151813f04da 0x874113823f052a 0xe6c44d84f30106) (w 0xb441ba8377069e 0x121c2e1868711b6 0x1a4c0e383070d1e 0x45c31b87af0d06))) (q (q (w 0xcbc2ed844f0d32 0x1a041a3869501fa 0x1a2434883b3065a 0x204419682590d2e) (w 0x45e34682c301ee 0x134410ec8950a11 0x9b605783ce84b3 0x158c29685330bf1)) (q (w 0xa9c31b8683120a 0x13cc05780f5044e 0x1a041ba83cf0d32 0x1a1c07e88fd05f6) (w 0xecc19785db0bb2 0xd1e2688508860f 0x1a5c19683070d21 0x1a341618811022e)))) (q (q (q (w 0xbec46940f781ee 0x89c25d84f2822f 0xf7405a8912860f 0x2cc1ee83bc8b87) (w 0x176e10484d88bb3 0x143a30cc0230739 0x11722edc5090bb6 0x1a343af4655861a)) (q (w 0xffc20082c28d03 0x12b2349c50f0d13 0xde444546978812 0xd8a3afc5db0d33) (w 0x1ebe1cd839500ea 0x10ba2d0c5a103c9 0xbac25047f38876 0x212e20688ec9023))) (q (q (w 0x12ca445c40d08b9 0x12d2446c4cb069a 0x23260f38895899a 0x1172468c301079d) (w 0x10c2469c47105ee 0x143a173c43505ce 0xb5c1cd425184a2 0x240e0f0821291b7)) (q (w 0x241626681e90969 0x242e1e7807906c1 0xaf41f282f710c2 0x12dc05787be9223) (w 0x2241c547bf879a 0xae417187ae9227 0x24661a184aa922f 0x246e29787df0bb1)))))) (q (q (q (q (q (w 0xb0a48ec47b0bb5 0x4521f6c3f107da 0x45622e84670632 0xfc629c854502f5) (w 0x14222a2c02902b9 0x1514217491f88f6 0x13d410d85458862 0x117210dc43111d6)) (q (w 0xeac161492188e2 0x10fc21749238762 0x249e04e88da924b 0x1db4494c37f10f5) (w 0xc4c3aa492b8872 0x24be495892d86f2 0x21ee15c844310f5 0x98c27f8307053d))) (q (q (w 0x24c6058824a860f 0x143a485c90b0791 0xa7a403c477100e 0x30c1e6493384c6) (w 0x24de13182a0926b 0x13c249cc4390435 0x94249dc4d3046a 0x143a128c89308ea)) (q (w 0x110445f489384f6 0x12840b884f4927b 0x77249fc46f088a 0xaf407b4941832e) (w 0x23ac2a240f78572 0x86e206821a9287 0x14324a2c7d30f25 0x95c0f949478346)))) (q (q (q (w 0x25260fe80770432 0xeda4a5c08701d9 0xc4c161494d86e2 0x9b61e9826c929f) (w 0x1e4a4a8c47d0a15 0x1f4c4a9c2c308f6 0x172c259495586a2 0x255e001809e8b97)) (q (w 0x10ba2e1c2690b85 0xdc43b7495985a2 0x2576496850892b7 0xb0a4afc2f31215) (w 0x66c0c4496185ea 0xae4268844892c7 0x15402987f68893 0x259626882c28fef))) (q (q (w 0x259e1bf83750edd 0x257a12cc2590585 0x259c4674969857a 0x1f4c1a382c292d7) (w 0x25b61f683ce868f 0xe241c3801b058d 0xb0c23a85da8037 0x256e1bc895a92df)) (q (w 0x13fa490c2f51241 0xae42014971897a 0x25d604a80f092e7 0x12ca4bbc02102b9) (w 0x3341e84979898e 0xc8c413497b86ba 0x86e21c821a904f 0x11bc17486990585))))) (q (q (q (q (w 0x25fe0ff81f292fb 0x21e2459c43d1165 0xb5418f4879861e 0x260e0ad88d89303) (w 0x10ca49ac35d1269 0xd8a4c2c15b05aa 0x1d4440498786e2 0x10ca4c4c2d10736)) (q (w 0x1c445c498b82d6 0xbfc0c4498d80f2 0x1dc24c7c45d08be 0x16ca4c8c42f05da) (w 0xaf448e49938b0e 0x24961658924923b 0x14342848315108d 0x110411c84f0908f))) (q (q (w 0x265e1a28388932b 0x1ee21c3c345070d 0xd1446147b9897a 0x1eac12549998112) (w 0x257e1f2895e9337 0x26761ab82c90729 0x3524b7c7b712dd 0x1a2e345868d01ee)) (q (w 0x13ba346c37b09e1 0x22b24cfc509125a 0x133428649a1810e 0x269619088749347) (w 0x136a4d3c23d09e9 0xef24d4c4f106f6 0x10343b849ab816a 0x9403a81288ee3)))) (q (q (q (w 0x26be169839a935b 0x26c635883a70bf5 0x119a4d9c2330d61 0xc9418149b5881a) (w 0xdc43c049b7863e 0x21c643882d30736 0x146e05b80bb0a35 0x26e61318823126d)) (q (w 0xfee1fd83f70585 0x12ca4ddc3ff109d 0x18e24dec37b06e2 0x2242fd49bf8526) (w 0x8cc142869c9383 0xcb435249c389ca 0x271e149867e938b 0x27264e286ad0912))) (q (q (w 0x19fa4e5c40d1379 0x196c35680610912 0xb0c01d80790646 0xbec3b783cf0f02) (w 0x1a9c49682e912b6 0x273e06a86a4939b 0x22743b049d18d4e 0x1abc34d889d868a)) (q (w 0x1aa433f89cb0516 0x121c24481050112 0x1ab42ee86a10bf6 0xe7c196832f0752) (w 0x1a8c4e889d38d4a 0x27264e48639139a 0x12144e6c9c50d59 0xc7a4e4c9c90d56))))))) (q (q (q (q (q (q (w 0xdc43f649d180ba 0x24b417483230586 0x103423049d58d4e 0x6144ad876f06c2) (w 0x121435486ab05a2 0x24b44ea86ad090e 0x118600489c90d4e 0x118a4eac37106bd)) (q (w 0x276616189d7862a 0x276414989d30c71 0x1ab424286ab030a 0x118435182e90d4e) (w 0x7fc2864461938a 0x272418d846093a7 0x18e4143869c88c3 0x19fc24489cc93b3))) (q (q (w 0x1f8a230c46113b7 0x273a3f1c387068a 0x270a4e7c6a7057a 0x21d435885fb097a) (w 0xe1c3e585bb0d4a 0xb141cf895b0d46 0xb0c34c86b31392 0x276c35382e9139e)) (q (w 0x11b24e1c6af0b77 0x19c1ec8093005e 0x1f8c1e080ed01de 0xb5405780fd0cb6) (w 0x68c35480e701d2 0x1ab42418487034a 0x13e42ec861b138a 0xde422784610cb2)))) (q (q (q (w 0x162429a834506fa 0x1a8c1c385830fbe 0xba44e782c312b6 0xb14357839f0d4e) (w 0xbe35089c31392 0xbc42bc859507c1 0xf0412583050066 0x9cc34d80bf0fc6)) (q (w 0x1624291834501b2 0x1acc1c385830fbe 0x24042fd406784b6 0x1434033861b0166) (w 0x162429a802f0d66 0xb141cf86a1070e 0xde41b3844f1392 0xb0c4ad86a306f6))) (q (q (w 0x1abc35382e9139e 0xbc43786a4805f 0x271a017c6a7139e 0x272416886a9091e) (w 0x24e01789be80cf 0x12f435288750d61 0x98c2dd846909fa 0xa34143869b0d3a)) (q (w 0x1224356897d0d66 0x160c2e480930cfe 0x18e403386a1070e 0xb141cf86af005e) (w 0xb0c4ad86a31392 0xbe35382e9139e 0x21bc35089130bf5 0x2724162839f0d4e))))) (q (q (q (q (w 0x9242ae85870d4a 0x1a6c0f08263017e 0xa2c25b86390d3a 0xdc41bd8293050a) (w 0x1acc35382e90586 0x123c356867f12fa 0xbc4e586a9090e 0x273c161895b0d46)) (q (w 0x2282017c2e90d4e 0xcb435640678946 0xbc049c6ab090a 0x9ce1bc885e805f) (w 0xf22017c02f0d49 0x14321b3c3cf00f2 0x544218446184f2 0x165613187b88af3))) (q (q (w 0x143a1dcc8870771 0x57a2ddc19d033e 0x103441f47b982de 0xbb416147e39116) (w 0x7a426484b4907f 0x221e00480a490bf 0x38c07281a10091 0x228605980ee8343)) (q (w 0xf2a480c7d30799 0xbf418f892d0076 0x24a649484ee9227 0x4e40ce815f037d) (w 0x26b41cd49bf84fa 0x74422549c3872a 0x208c15049c78272 0x27263de82a29047)))) (q (q (q (w 0x19aa4c3c9870735 0x1cc09649cf8136 0xf3c1b9894e93bb 0x8040f9494f87a2) (w 0x278625c84b313bf 0x12e24f1c3570971 0x27961ab84b30402 0xd5c4f281f30971)) (q (w 0x21ae435887293cb 0x572439c22d1391 0x2726217843502de 0x279e130810f0541) (w 0x70c38d83310bcd 0xa3435e49e9838a 0xe5c434886a93d7 0x119c4b1845c90d7))) (q (q (w 0x27b6168843492c7 0x27be18f82e3129d 0x27224f8c2cd0585 0x156c25549f385a2) (w 0x27de0f184aa93eb 0x27e6177846908c5 0xd02400c8010e5d 0x78c10849fb8626)) (q (w 0x10744ac872293fb 0x1e5445c49ff8836 0x1e023cac2d110ba 0x91a500c371071e) (w 0x8c21a41a98352 0xb341cd4a038042 0x221e0018886940b 0x16641b08373079d)))))) (q (q (q (q (q (w 0x281e1b983608b33 0x10c20a6c14d0e2d 0x5b43464a098872 0x1a3621885451286) (w 0x16e2505c3f701a9 0x107412a845f08ee 0x226c277878d03fa 0x248c2e54a0d89e6)) (q (w 0x119c286841f0786 0x12d412a824f08be 0x13c2507c4c50966 0x7cc3c68143107e) (w 0x1ec5068a0f107f 0x283626284b50966 0x7fc232825303e5 0x11d4284850b061e))) (q (q (w 0x11dc138850a84a7 0x1e340fe841d0b72 0xc3e279889b09de 0x94c18789bd1419) (w 0x131425a84b300f6 0x119c20f877284a7 0x1ec41f825508be 0xc3e4de84b50966)) (q (w 0x119622f831108cd 0xc3e18783150ca9 0xe220a6c14d0d49 0x2c43164655812a) (w 0x1fd241fc6c70c9a 0x11cc22f4a0d810e 0x1e34140823e941f 0xc3c44d84f303fa)))) (q (q (q (w 0x7f625a84b300f6 0xd8a187c0951159 0x15f2456c3c506e6 0x3432380070016) (w 0x3432f4a118c8e 0x284e36b80070016 0x120625083150901 0x10c250ac40d0869)) (q (w 0xdcc1af4a17881a 0x136642484d89433 0x271a424c9470a11 0x11dc22f494788fa) (w 0x135a50ec17d1437 0x11bc25044d789b2 0xd3e1a782c289b3 0x142c286831908fd))) (q (q (w 0xe5c46e809e88ff 0xcd419d82c2943f 0x1edc3e984029443 0x288e1bf86890626) (w 0x18da512c17d141d 0x28a61478a278912 0x10ba515c1710941 0x143a223c44705c6)) (q (w 0x1282511c50b1446 0xcb43224a2d8872 0x28c602180d0945f 0x28ce269826f0a15) (w 0x18f251ac48b0c95 0x13444134a378502 0x192251dc89b1473 0x5140b684310916))))) (q (q (q (q (w 0x111449f84f50c96 0x13ba51ec89b098a 0x1edc2864a3f89a6 0x134c32382030c8a) (w 0x11bc2854a418886 0x28fc52084f29487 0x28f651e8a1109a6 0x192427488331469)) (q (w 0x28f4323892d0872 0x1a644418644946b 0x191251fc49d0c8e 0x28fc250847b10ea) (w 0x28d651a8a3d0c8e 0xb0a51ec4d30a11 0xbb42264a3f867a 0x1932276c4ed02ea))) (q (q (w 0xb943b44a299452 0xc544454a4185da 0x244b14a4585ea 0x291e0a9815103e6) (w 0x1f8a524c4410861 0x12243264a4b945e 0x18dc525846f149b 0xbfc4458467030a)) (q (w 0x292e20683550afa 0x284421e8a470861 0x119c3f1819b11aa 0x185a46ac40d1116) (w 0x238c0d281a301ce 0x238e32984690906 0x133c265831b11a9 0xb0c33c8a4b0966)))) (q (q (q (w 0x191c16a82cb148a 0xe9c31a48d5881a 0x7f2522c5f70c6b 0xb0a523c4b503ce) (w 0x1f8a525c4710876 0x1334525844d056e 0x79c25a86790992 0x60444589c91422)) (q (w 0x191c0018045030a 0x1da4206843502de 0x5642be4a4f91aa 0x12cc25a818900f6) (w 0x62242fc4c910be 0x1ec0f4857d02b2 0x622528c4b3096a 0x1932529c1570512))) (q (q (w 0x18dc3238489104e 0x293c09f8a51099e 0x295620688d5086a 0x15f41ad8a450c81) (w 0x294c31c8a5502b2 0x133c26688ed0686 0x217c52886510976 0x103421a8647027e)) (q (w 0x15f2267ca4f11aa 0x7bc4e44415882a 0x105621a8415000a 0x18dc42fca2f1499) (w 0x5bc2678a1102fa 0x23543b4840d086a 0x56417f857c899f 0x11bc32684890c6e))))))))) (q (q (q (q (q (q (q (q (w 0x117c23388d5086a 0x7ca2bec40d099e 0x55e09f81570516 0xae426e84b5144e) (w 0x1da421a816f089a 0x120c09f864d11aa 0x133c22f857d08ca 0x131c0fe4637881a)) (q (w 0x23543b4843f0586 0x191c20684cf08ca 0x105402188e2944f 0x190c51381ed0c76) (w 0x12cc0ab835106ee 0xb0c26386770cf2 0x120c09f8637087e 0x235421a87690c8e))) (q (q (w 0x119c177846508be 0x28bc2be840d099e 0x28440f5867882af 0x5bc3238a0f1496) (w 0x117c46a8769086a 0x7b60ab840d099e 0x105615c84c70ee1 0x1054476843f0585)) (q (w 0x7ac2598a1108ee 0x10d40b7864700f6 0x119422f88d50ed2 0x7b40ab840d099e) (w 0x284423b84dc82af 0x4fc2668482882b 0x19e4161843f082a 0x11940f68157096a)))) (q (q (q (w 0x10d40b784cf08be 0x191c20688d50ed2 0x7b6111839a82af 0x88e36583a70bf9) (w 0x1c7a20ac2eb0899 0xe9c37044cf8eee 0x18de26786f28afb 0x12cc039822113bd)) (q (w 0x19e44de834d072e 0x23560ab864e8eef 0x12b2471c08b0bed 0x23b61a289971326) (w 0x252a4c9c4450901 0x15242bd494b81fe 0xa24148863a8af7 0x1e0e3c1864493bf))) (q (q (w 0x1aa2513c4750a1d 0x12243564a45891e 0x29461f48796949f 0x1a82529c3a901a9) (w 0x123435549c19382 0x135626a82c294ab 0x4fc40483150a1a 0x143418a886c94af)) (q (w 0x21b6174892d1446 0x102a139c3ad04e5 0x1e445643ad833e 0x1fde02c87f68817) (w 0x23d23c1c7830da5 0x342dc48ad8996 0x23d60a089468b73 0x21ea4a3c2e9122d))))) (q (q (q (q (w 0x107c525487b8576 0x112616084489497 0x295a4c9c1391325 0x140534a57883e) (w 0xec448b40a38146 0x245e0a089c6814f 0x12d2128c3ef04a1 0x186226ec67909ba)) (q (w 0x140684619803e 0xbec4f749c78006 0xa421587b894b3 0x107420f84a08053) (w 0x82610484f08857 0x120a3dcc26912e1 0x143252dc45f08ca 0x342d34a5d84fa))) (q (q (w 0x169e39780070016 0x1cbe00182ff0a29 0x297e38089970de5 0x2542530c3a70bed) (w 0x282531c47d09ae 0x340974a65804e 0x299e20d80070016 0x136a534c00d0251)) (q (w 0x1844c044db86ea 0x29ae1ab88dc9303 0x282536c2ff08cd 0x135c2854a6f875e) (w 0xe9e1d3899694e3 0x29ce268837909e5 0x117a53ac2330bed 0x192253bca5b033e)))) (q (q (q (w 0x55c3254a79890e 0x84a53ec64f14f7 0x8e45334a7f83c6 0x1a3443b4a81846a) (w 0x932346c4391286 0xf24057834313ea 0x1c2d44943879e 0x27d6393800d0016)) (q (w 0x2a0e00680070255 0x2a1627885030941 0x137c400886d09e9 0xb0c23d8a22950f) (w 0x29cc1614a8989a2 0x2a24285850d08f6 0x137c4008a870886 0x123c24687348887))) (q (q (w 0x2a1e058862294e7 0x1a02544c4390a89 0x27d42468681850a 0x1c533812b105e) (w 0x137c400800d0016 0x2006221827504ee 0x13c22d8c5b10a61 0x2fc5434a8b898a)) (q (w 0x7642228a84950f 0x101a221c4431002 0x11f434048018f6e 0x1234221823d0476) (w 0x8ec237847d13ea 0x165a542c443047a 0x123c3914a8d891e 0x8ec5468007151f)))))) (q (q (q (q (q (w 0x2a548c443047a 0x8ec11e8a91151e 0xaa42504a8f8886 0x2a14547800d083a) (w 0x142c221823b047a 0x2a14547800d0842 0x2a24221823d0476 0x8f45338237034e)) (q (w 0x8ec34084430476 0x254211bc443047a 0x75c22184a109d6 0x8de542823704ee) (w 0xaa604a80870c05 0x2c00680070cd5 0x39401b80488887 0x2fc30b44eb81d2))) (q (q (w 0x2cc30e4681816a 0x270615489c0950b 0x110a547c1050bcd 0x1c2cb44438e2a) (w 0x2a46391800b001a 0x852435c35710d5 0x2c44a54a93812a 0x2a5e4ee8396952b)) (q (w 0x231250dc17f1435 0x7141504a998eb2 0x2a6e0838606838b 0x2a761168107053d) (w 0x91c124803102f5 0x2a86242871a953f 0x2a6c3694aa38e32 0x70c02887f4954b)))) (q (q (q (w 0x27de1a289f6954f 0x2aa6210841d09dd 0x71e42981c70db9 0x1922429c00903e5) (w 0xe5a555c60b020e 0x266c1df4aad80e6 0x1a844e086729337 0x2fc02880ee955f)) (q (w 0x2ace02886409563 0x53a46cc15911b1 0x27f400c8a9f0262 0x155c2a68a7f03c6) (w 0x2a7e4e086408263 0x1f6a55ac1070c05 0xbec1b34ab782fa 0x2aee09f84dc9573))) (q (q (w 0x180a55ec16b0a89 0x155c55fc563153a 0x2b0e05d85129583 0x2b1620684870ded) (w 0x243a560c2631581 0x2fc37883e9015e 0x5dc1318ac10496 0x2b1e21c84f0921f)) (q (w 0x1034524c1511491 0x14e629c85a09593 0x243c56089310c41 0x1a8437c817704c6) (w 0x1bea2d0c6410d9e 0x1684379490f865a 0x24c6174894c8b43 0x25363798485121d))))) (q (q (q (q (w 0x1bca2d0c6b90b42 0x2aec52d4acb865a 0x13e456586fb158a 0x121c56586fa9577) (w 0xbd42314ac58dee 0x19e449282c29597 0x2aec562840d08ca 0x92255dc6f90dea)) (q (w 0xbec37880bf1582 0x78c131841108ce 0x151c0984ac18dfa 0x23401885190a86) (w 0x29fc12382490032 0x78c2a685570422 0x98c33186e5157e 0x1be456084230dfa))) (q (q (w 0x11c417b84628033 0x1b3c40e80188263 0x69c55d86410d42 0x101c1fb8a208033) (w 0x16844a6801887ef 0x19e41af40198d72 0xa4c00c44718972 0x151e48488828033)) (q (w 0x3ca2d0c2bd12bd 0x207612586638f5a 0x2a7200cc2850031 0x180c4e0822d107a) (w 0x98c00c81e10d42 0x6632086b90d9e 0x6fa048c0910a25 0x12c0a3851382ee)))) (q (q (q (w 0x155c078820f048e 0x83e2b1852d0a9a 0x6614282930031 0x121c37c8a170ded) (w 0x5cc0b586fb090a 0x9ec332490983a6 0x10f426c494d84f2 0x143c408868892bf)) (q (w 0x11dc55b4abb88fa 0x121424386f90dee 0x2ade37a8abb0df6 0x1bdc0a8840d05cd) (w 0x2afe40887d29577 0x1bec26c848b0df1 0x5440b786f7090e 0x92c025851289b3))) (q (q (w 0x144e2ab852d01de 0x1be424588a70ded 0x1bd423d846f0586 0x2aec51382c28def) (w 0x1bec24284870df2 0x133433284d90dee 0x1bd4286850f0996 0x25344d186648def)) (q (w 0xf341a880d48df3 0x242437c46f58dea 0x1bfc37983fd0b76 0x1bde55b86f68b77) (w 0x1d8405786f50de1 0x1bcc2b1852d0a26 0x96c4a68a9d09b2 0x1bfc35086b90dee))))))) (q (q (q (q (q (q (w 0x16ec4e086030032 0x1bca26cc0190c82 0x1b3c26c851387fa 0x101a26cc0190dfe) (w 0x14b44a546f590da 0x158c54e46f98162 0x188430182610df2 0x1ae426c86cf0c82)) (q (w 0xdac26144d98d42 0x78c26c86fc86d7 0xa6a261c6a10d72 0x19044e081c1107a) (w 0xa6e3508603045a 0x2704116820f1539 0x190414d86030d42 0x2c42098a94841f))) (q (q (w 0xf3425d89188537 0x2fc2d786f11132 0x29fc557854f015e 0x16ec209c6fd0de6) (w 0x8b432089c10dfe 0x188412d86a10c06 0x1366367820f04c2 0x188412d86f70dfd)) (q (w 0x1364367820f04c2 0x104c35c80190986 0x2704116820f04b6 0x1bfc35086b90c06) (w 0x130c32086cf0032 0x1884130829a841f 0x130c10786030a26 0x6437f86a10d72)))) (q (q (q (w 0x190455a86410d9e 0xecc20340198d9e 0x12ec419420f9106 0x104e262850c8537) (w 0x210a00cc2930031 0x27ea261c5630aae 0xa1400c44d98eae 0x1da4490868c8033)) (q (w 0x12244874513881a 0x6437986870b77 0x2bc1a1884c8033 0x1a3605b8ac28c43) (w 0xb0a046c08d0121 0xdac256409188f6 0x14f42db81270952 0x94a1b5c5170a3a))) (q (q (w 0x1f4c2864253881a 0x1ae624486868a7b 0x143237bc07b03e5 0x1044f746f98996) (w 0x258c37fc4671056 0x67c231482b85f6 0xcdc51f4197832e 0x641478686833f)) (q (w 0x104c1768688907b 0x213a176c53f1516 0x134c23f484f8d12 0xcf619e869288ff) (w 0x16ee41e85bb0de5 0x1cd2349c875080d 0x12aa379c77d0ffe 0x1d640774735868a))))) (q (q (q (q (w 0xab4158838c907b 0x19340ab8a78855b 0x1f3c46241578fde 0x1443d047cf812a) (w 0x11e623c84629213 0x12be25784b103f9 0x12c60d1819d1459 0x1c2a484c1c31211)) (q (w 0xd142ec490f890a 0x246622084328bb3 0x253641089b30bf5 0x215641088550bfd) (w 0x238e1c189c111c5 0x144a0bfc17f141d 0x2c54145138872 0x26ce23a8aca9347))) (q (q (w 0x110a4b0c96108b9 0xb1a137c27104de 0x11bc32545758aea 0x27ee244848d0c9a) (w 0x283e2f8822f0bb9 0x289e150829f0386 0x1c2a444c3d31111 0x93253cc62d0166)) (q (w 0xa82541c2170362 0x15642b1824b0356 0x19220d5c52f0a5a 0x6cc4dc4a7d94fa) (w 0x2fc0d5877f035e 0x10e427a49b984c6 0x1bc404a86a2952b 0x14c40d685508de3)))) (q (q (q (w 0x1a3c20686908aa3 0x2ade05f869a955f 0x1d0a55dc4d109e5 0x11bc519417982f2) (w 0x1c006859c9467 0xd142564ac18016 0x68c2404ac383c6 0x1ec3c64ac58942)) (q (w 0xb0c23a896080f7 0x258626484f08f1b 0x11c2565c27714c5 0x17aa566c5b9001a) (w 0x2ac6362864b1562 0x9d613b827514cd 0x1892567c5b908e1 0x2ac43844ad18202))) (q (q (w 0x11ae2e3846a9563 0x14c42ac851f1505 0x299c5674ad38a5e 0x1c3334acf801a) (w 0x22ca333c00d0016 0x1cac56048b388de 0x199e38286669583 0x2b564da819b1115)) (q (w 0x2b5e057804b13dd 0x2b2a56cc5b90fb1 0x11bc4c74acb827e 0x1b3405f871095b7) (w 0x179405f85de95bb 0x2b7e07880ed00a2 0x2562570c0c50795 0x10742174ae3882a)))))) (q (q (q (q (q (w 0x22041ba87ae95cb 0xb441cd4ae785a2 0x2bae0c3846695d3 0x29a6005800714d1) (w 0x1202576c2d10f01 0x76609c81d9087a 0x188e45187610c45 0x71a577c12b08cd)) (q (w 0x83447141c7834e 0x2b2e11b8aca91c7 0x22ea225c42b0895 0x4fc53148bb87ea) (w 0x168e20b85a294c7 0x242229cc4170a71 0x42455349098212 0x22ee26588ba954f))) (q (q (w 0x186630c8023130d 0x17520cdc19b1345 0x22dc2fb4987820a 0x193407f862c916f) (w 0x1dce3b9890a95e3 0x261e45b80ff130d 0x1c1a156c2ad0dc9 0x1912579c629016a)) (q (w 0x1b0a568c5e715a2 0x17aa57ac6c50916 0x2bc43074af780a2 0x2be607f862495e3) (w 0x25644f6816f15c5 0x2bee1ab83c895c7 0x2bf613480b10491 0x175a3dcc3dd0f71)))) (q (q (q (w 0x261c45b86170216 0x1b1c24386c2916f 0x1c6c2438716930f 0x2c06243873a95ff) (w 0x2c0e3408a870c85 0x183a580cb010e91 0x4ac52d4b058112 0x2c1e243860a94b7)) (q (w 0x1a3a584c37f096d 0x4541b34b0b851e 0x3144b64b0d85f6 0x29b653686f2961f) (w 0xf32588c34d096d 0x122c2d44b1387e6 0x29cc3454b158b2e 0x1b0a58cc28f162f))) (q (q (w 0x123c39e4b1b891e 0x2c7e246860c963b 0x2b6c417819914c5 0x4b441784dc9643) (w 0x2c8e097812b026e 0x245a592c28f0d15 0x123c3454b2788e6 0x20bc0cc8ada9653)) (q (w 0x2afe2838abe95b7 0x274a595c48f0db1 0xa4c34549d38402 0x2cbe08f84ea965b) (w 0x2cc6021803b0a29 0x2cce03b80790971 0x297259ac3710585 0xbec4a74a5d9092))))) (q (q (q (q (w 0x258c16a8410966f 0x2ce600182fb1052 0x472070c0e11131 0x1430c4899865e) (w 0xadc23a88fe8c33 0x2c462658b109677 0x2cf60f7835b0971 0x166600480cf0b31)) (q (w 0xd3e42c834f10ad 0x27b242bcae51321 0xb444c489c3025e 0x26260f6843290b3) (w 0xebc43783150ebd 0x262617589889323 0x2202572c34b01a9 0x1e9c27e4b3f869a))) (q (q (w 0x156e2ad88428f4f 0x18325a0c2f310dd 0xbf42cc4b43810e 0x2d1600f809e8b33) (w 0x35254fc8e3153d 0x22ee19683211176 0x18225a3c10f0ba5 0x4442ea4b49821a)) (q (w 0x2d1c2fa4b4b821a 0x17b4088860e968f 0x4bc09a8a5a969b 0x234606588d094b7) (w 0x264a3a8c9f10ea1 0x2a2421c843102d6 0x27c6181831e9327 0x2d3e39182930a89)))) (q (q (q (w 0x1b1a5a8c72b0585 0xc5422e4b53851a 0x2d1e5a58b4696ab 0x205631988150539) (w 0xe6a42ac8550d39 0x1752011c023003e 0xef25a5c1090206 0x1d842c68b57817e)) (q (w 0x181c547864496b3 0x17fc07f863c951f 0x41c2fa4b5b8c3e 0x2a74043875a96bb) (w 0x181c08885e68eb7 0x2d8608385d296bf 0x72c2f44b638212 0x13bc21484b296cb))) (q (q (w 0x2d760818b5c96cf 0x1d2a5b4c1b70d15 0x15125b5c73d090e 0x2db620d813d083a) (w 0x1b4c31281030c89 0x278403984b896df 0x2a6c3224b71872e 0x1f0c0764a9b8da6)) (q (w 0x2dd6237881096e7 0x25ca5bbc3130805 0x228a4b9c339056e 0x1b4a5bcc261122a) (w 0x1dec36e4b5f96be 0x2dee4a682a28ef7 0x2df636284850d8d 0x2d742fb810d0c2d)))))))) (q (q (q (q (q (q (q (w 0x2ab450f4b5b96b6 0x2ab61b98b08943f 0x10d248cc1511231 0x183a0acc2d702b2) (w 0x2d243134b09810e 0x185c08785d69693 0x2dfe2378a2296bb 0x299c56c4b818eba)) (q (w 0x2d2e5a58b5c95b3 0x157e3dc855f0b55 0x14223dcc2870c9d 0x11144d34b5d919e) (w 0x4ec222823d1352 0x1f144a9423d846e 0x270454f863892a7 0x172c2648acc934f))) (q (q (w 0x266e05a899a9353 0x26aa3e3c7c70719 0x1d8454249c18f56 0x2acc2f14a8581da) (w 0x14c4918858953f 0x1862559c85d064a 0x6fc3454619803e 0x8e0118858959b)) (q (w 0x1db454a820709b5 0x2e0e103823e89b7 0x279a0e2c1c51649 0x1ff25c2c0b1107a) (w 0x2744d747fd8132 0x6960d280e6935f 0x2825c3c0b101dd 0x22e25c4c0030012)))) (q (q (q (w 0x13443b6435986b2 0x2e362398a2c9717 0x214055806b01d9 0xa14244869480d7) (w 0x21638e833f0e8e 0x2142f781050f71 0xff437a40858c22 0x1ee624487468deb)) (q (w 0x4442f7871d067e 0x2cb404286df0c22 0x1b7c30881070c9e 0x1842cd4085810a) (w 0x2e4608285fe971f 0x1f3a2bec57d0bfd 0x2e560f18b938162 0xe1a5cbc1e30f9d))) (q (q (w 0xd141e043878b0e 0x13cc101850c9733 0x156c4fb4b9b89a6 0x16362c683c08ab7) (w 0xf825cec1e30d8d 0x23121f0c3a50f32 0x240d047998f5a 0x9f60f9807704fa)) (q (w 0x6460ca81910495 0x1ab20cac94d10a9 0x78c10b4855851e 0xff40898406973f) (w 0xce619c88009743 0x224a400c4d1119d 0x24fc0a2489388fa 0x233e22287e911d6))))) (q (q (q (q (w 0x1db45c58421104d 0x268c4178b14927f 0x299c006800b000e 0x2e8e1a283bc9717) (w 0x11b25d2c293162d 0x13402380690916 0x37c06e88e7002a 0x1fe435e8a851142)) (q (w 0x1c5c31286450bce 0x14ac334826f0e02 0x158c2b2852d0b16 0x96c3c186d3053e) (w 0xc8c1948aa9068e 0x5649f8331065a 0x1a624d850309dd 0x1a400a827b0885))) (q (q (w 0x2aec4134015865a 0xcb400a82270e2a 0x1af42e28624802b 0x200441340698da6) (w 0x376194875d1446 0x9be194884f104d 0x28ea00ac01501b9 0x13ca00ac015027a)) (q (w 0x140e26983478406 0x98438c8a330d79 0x181c3fc875b0916 0x1b4c38b86250d4a) (w 0x9bc29e84f3046a 0x50c2698a350a06 0x1e0c1948015027e 0x5649f8331065a)))) (q (q (q (w 0x2d74137c4211471 0x5600a83d30a07 0x13de2228a2b09ed 0xcb438a83471715) (w 0xd1e283850509ee 0x14fa3fcc48b0e31 0x4fc28384f7047e 0x13de1488505068e)) (q (w 0x13dc208882f1749 0x140c06e83470332 0x21ca06ec93f002a 0x1d6a1a3c087020e) (w 0x15ec0bd44f7820e 0xcc18282f185e2 0x9245ab83c1031a 0x16cc291858f049a))) (q (q (w 0xce05f84ad0b6a 0x252a0c6c107113d 0xa2c34545038166 0x2ad414686408a0b) (w 0x15ee14085ba8a0f 0x16ec2bd85070d9d 0x82610182088a0f 0x13d211dc23b12c1)) (q (w 0x622bdc4ef1706 0x8b43fa475b8502 0x141c30189a71003 0x180e54f86410d42) (w 0x1ae223fc13f08fd 0x62350c0190516 0xa3430146b98516 0x1a1c2f181c30032)))))) (q (q (q (q (q (w 0xcc43ad86cf0d72 0x24200cc6a10df6 0x5c41b884a105d2 0x111454587e9096e) (w 0xd744834091898a 0x5c64a783d1114e 0x19425b837f0ee9 0x272409780c900ee)) (q (w 0xc7c5b68171078a 0xdfc12b84b6888b 0x229c1f682c3138e 0xf14222805f0042) (w 0x2db4189831f02e2 0x253c1948aae8043 0x84001803b1392 0x129a010c31f16da))) (q (q (w 0x7e440b4171897a 0x2ac0b380130326 0x3c405682a300d6 0x1ae143864c8027) (w 0xf320b3c25b1039 0xa7a0fcc3c91462 0x41c30740138026 0x26404e859c84af)) (q (w 0x1b2c11786b48133 0x193c0428974813b 0x2fc36343c58d5e 0x11f422544458e16) (w 0x246c281444b8272 0x140e3d68afc894f 0x178e045890d0715 0x24ca301c97d01b9)))) (q (q (q (w 0xd02343ca7f0f76 0xcbc38e46a185d2 0xe341b483488d73 0x122434543498716) (w 0x1842367c28506d3 0x1ee43454611845a 0xcb438e475b8526 0x1ee23adc75b102f)) (q (w 0x117a3dcc68b102e 0x1c720ccc50f0332 0x18bc131874d07fa 0x1e5437e462f8d92) (w 0x1dfc3bc80830096 0x193c042872d0ec2 0x24b4011474d8eb6 0x2076168885d13a2))) (q (q (w 0x1bf44628ad70789 0x1d3438682fb103a 0x1ce4296828f0d5e 0x121c2b186950e82) (w 0x18bc1508489090a 0x1d6c32780850e5a 0x1f1c07643c58d92 0xc7c0578343058a)) (q (w 0x1d02317c3cf0792 0x18bc396c2fb090a 0x21414786af012a 0xf141b4875b0c9e) (w 0x166c39683668c5f 0x122434a805d00c2 0x2e3a2cdc3c50c5e 0xb441b3885d13a2))))) (q (q (q (q (w 0x1a543a0873905f6 0x1bf42448485090e 0xa8a1e2c3c50b36 0x1d3429685630c22) (w 0x1a5439c828f0d5e 0x1b240428489090e 0x17ba042c3c50e1a 0x21604281cb0d72)) (q (w 0x119a1e2c48d0d15 0x1d1a2cdc2ff030a 0x1d1a042c085102e 0xa143458489065a) (w 0x21638e80850dbe 0x209c3e989671065 0x20f415045ef8652 0x18be17d86fe8c23))) (q (q (w 0x283234ac2fb0ead 0x2dd45bf46af845a 0x8b408389a08d73 0x134443b84f48d93) (w 0x1f1c4ba44f189e2 0x46434946df812a 0x275a349c3fb066a 0xdd41b146fd861a)) (q (w 0xece1d98aba86c7 0x1c6a37fca6f09e5 0xbfc0a2470d8912 0x117a38ec9ed10ba) (w 0x5042a341838306 0x8d42648ac68a8f 0xba444183b68e5b 0x10ac5638a9506f6)))) (q (q (q (w 0x1d060018b308e73 0x228a3a3c30d063d 0xfbc4b445038a06 0xdec4c887728e9b) (w 0x8b4306475b880e 0x66e20f819a8ee7 0x187c31e81010bc1 0x131425941019696)) (q (w 0x37611b80dc902f 0x2cea1f7c3ef1239 0x41c357481d857e 0x20f6215892c8d5f) (w 0x288a427caa91251 0x48c1f848778eba 0x22860818b8487e3 0x9f2301c2370c05))) (q (q (w 0x4f4048427d83fe 0x1440e186108123 0x239e47d83888c23 0x270a41ac8350c71) (w 0x280c168800315da 0x235a483c9f313da 0x46c20348d78eae 0x246e05a8624921b)) (q (w 0x2d9a48ec34516b1 0x2be43034929898e 0xef632b83bc927f 0x35c069803701d1) (w 0x34e4298188806f 0x7c61ad81f10971 0x1d2204ec09d0d35 0x195e35686dd045e))))))) (q (q (q (q (q (q (w 0x1e4e20981a30f25 0x13da429c22f1265 0x2586369894b84c6 0x18cc30e826b0d99) (w 0x1b3626684608c67 0xf4201bc03701c9 0x2ca2072c3cf140e 0x66c23349918526)) (q (w 0xbf4587419b88ba 0x275e24686da9343 0x78c1e087ab0499 0x121c36c4a07868a) (w 0xa4c3474a0d8dba 0x13d643a84f49447 0x23ae20688eb0335 0x12e2264c4c9148d))) (q (q (w 0xf344ee8071025e 0xd5c46e8301072e 0x13240cd4a2b95f6 0x1e403b879c9463) (w 0x274c59a84b69467 0x19e433649d3899a 0x16e40038a67001a 0xfc2003c9d30016)) (q (w 0x92412380310316 0xc62478648801b 0x18f430b8b5b1161 0x24b445f8a1087e3) (w 0x55c39684390a8e 0x1224592466d8c8e 0x17242e189de8e5b 0x158c2b285570b16)))) (q (q (q (w 0x24bc3268b5b038a 0x21f4321866d0c9e 0x185c141863d04d6 0x191c3db865307f6) (w 0x17dc11983f0838b 0xcfc32645c38c7a 0xa7414f84991696 0x15ac2e1449989c6)) (q (w 0x18f413589710b9e 0x194432986170506 0x194453a863c8b87 0x18ea336c283038a) (w 0x114422982891336 0xfc42b285c90a02 0x170c3278a7b0cda 0xa0c31e826b038a))) (q (q (w 0x194c43e864307a6 0x191c1fd86170f6e 0xfc61968156838b 0x2202228c37301a9) (w 0x1eac42145c3875e 0x19b613486811356 0x18ea45fc28b06d1 0x190445f83450cda)) (q (w 0x157a2e1c6170b86 0x22fc31d455f83c6 0x11442e186510abe 0x185c43e864307a6) (w 0xfc4327863907f6 0x191c3db8653038a 0x9ae1358a3688a3 0x28da228c4510c99))))) (q (q (q (q (w 0x157c31d88190932 0xfec30b81c50c72 0x173c2b5887d0c86 0x193c4b885cd0b7a) (w 0xfc4497865107a6 0x191c3db865308a2 0x194441286388933 0x170c13584988b87)) (q (w 0x24bc328855f0c76 0x18e41f8864f08a2 0x194c43e8643038a 0x191c1fd86170f6e) (w 0x9ae243864c838b 0xcb40e283f18c92 0x11461bf8882838b 0x1c8a24cc48716c9))) (q (q (w 0xfd43db8b51090e 0x2bd22afc32707f2 0xcb42af45c38516 0x189c07f86088abf) (w 0xbac4b284148b9b 0x1d0a320c1410272 0x193e36d86ab105a 0x19b62dd82890031)) (q (w 0x1872412c1030545 0x1eda059c0b30d02 0x189c3db461d8dae 0x2cc35d462787fa) (w 0x232c07640b3950e 0x20b621f87b68d03 0x27da465c4c51135 0x16bc2ac88431062)))) (q (q (q (w 0x181411686d09063 0x1dc03780e292cb 0x2adc351406f83ea 0x257e0e9895e92e3) (w 0x266e32681030c59 0x21ea4d5ca610ca1 0x11dc0cc487b8946 0x11de18a8a2c8333)) (q (w 0x13ca4e9c2bd104d 0xd444ad84b71292 0xca4413894f098e 0x80c56c494985f6) (w 0x104c29f88cb1552 0x277e2068b329197 0xb3452089c305cd 0x26f454b42cd881a))) (q (q (w 0x1be24e1c34d0cf2 0x1d7443646f987fe 0x21b608686248ebb 0x284635287cf0c89) (w 0x92a3aac95b0ea9 0xcb436948cd919a 0x232e3c988ca946b 0x2824516816b1511)) (q (w 0xcbc19681c682d7 0x17b4084864c946f 0x2e442f04a398dba 0xbfc4e84a3b96c6) (w 0x298642c82d1148f 0xb0a53ac4bd13ed 0x1dba520c9cb1482 0x29641a889c707da)))))) (q (q (q (q (q (w 0x2fc1e04a7b8572 0x122451a86dc950b 0xa0c147868b150f 0x282c4d28406952f) (w 0x17b4028864c953f 0x11140c6860e9553 0x10e44c2418d8c9a 0x260c1478aae956b)) (q (w 0x2243fa4ab7956a 0x19343078a39044e 0x21143aa848909e6 0x1454b85bb12d2) (w 0x18434581c70096 0x1dbc1418055156a 0x17c59b89c707da 0x10fc14482d51052))) (q (q (w 0x2adc0a28985083a 0x4fc03749699306 0x1bf418b82250312 0xebc16184ed023e) (w 0x1dbc4b4834b11b6 0x18400f89c707da 0x2cdc144805500be 0xc55b81451052)) (q (w 0x260c16a815b0506 0x261420e8ab5087e 0x1f9412d89ba80ab 0x22844dc86110c5a) (w 0x19342f684451552 0x214424486c70e16 0x122451c406f8d16 0x354147868b00de)))) (q (q (q (w 0x10742118283065e 0xa241488a97130a 0x1a2a02acab500aa 0x13b6147806f8e1a) (w 0x1d8202acab500aa 0x2c2a3f2c9330eb2 0x1c1a4b4c32d00aa 0x2c744ddc6491372)) (q (w 0x28e624789ba938f 0x1a2c55ac48f0e2d 0x25a455dc28f156f 0x1c4426405580aa) (w 0xba44c4496980ea 0x2174168803b166e 0x4ec0ef498985f6 0x2b5e144863283bf))) (q (q (w 0x158c1c285ad103d 0x15c3ca4ad98d0e 0x27241c989e080af 0x17ac0e586da95eb) (w 0x29a45338a0895f3 0x2af655e8430961f 0x93224fc49f12b1 0x944384b3182ee)) (q (w 0x21c64f689f312ee 0x2cfa4bbc7470585 0x25da59ac827125a 0xd344bbc2d113fe) (w 0x10a45b849ff9102 0x1cc1ce4b37872a 0x2cee25984b70852 0xe5459b842903e1))))) (q (q (q (q (w 0x11c259bcb3b09d2 0x12143a14b3b83ce 0x1ee41458084967f 0x2bf43d68b86810b) (w 0x7942a485a48f73 0xb4023845302f6 0x5ee06f8501031e 0x63c016804705e1)) (q (w 0x1f7c06f824b077e 0xc7a016c52b0ab2 0x37e17d82d300c2 0xca0b9c1731315) (w 0xa3c341418f868a 0x12c413f41e58506 0x2d605a861e84ff 0x3520f2c48903c9))) (q (q (w 0xf12169c3a90c12 0x20b43f442f1851e 0x298434545499196 0x121c244860d0c16) (w 0x12242fc45a5890a 0xcb430782930bf3 0x2d6c1fe84068c13 0x78c019468381fa)) (q (w 0xd0c2fd84090c0a 0x2374493815901be 0x1694306860b0d16 0xb4c24284870912) (w 0x18242fb832d0c1e 0x562304c5fd010a 0x1834305868b081a 0x121424384890b4a)))) (q (q (q (w 0xb4c196860f0c12 0x183c14585f882b3 0x2120acc159065a 0x6a44fe42d3942a) (w 0x278c04241a983c6 0x17e62fc860e8b4b 0x1826307808b0d59 0x2123f4c08702b1)) (q (w 0x204443b44b98972 0x20c6418852e905b 0x3ca46ec281131d 0x25405f8ac30b62) (w 0x1e763ce8084924f 0x1b72154c7e90551 0x262e36d87e9890a 0x1b724f1c08b0c0d))) (q (q (w 0x129c316418d831a 0x1d2c307870b0d5a 0xc5c27544a78c9a 0x3a6102820301d2) (w 0x17da102cb610bad 0x42610281110212 0x32102c0bf0cc1 0x360b281e30452)) (q (w 0x59617e83ed15c1 0x194a18bc7db0109 0xd5c04244eb84d2 0x7d625181f486af) (w 0x2120f3c1e70109 0x7ac04241e983d2 0x1336266808483d7 0x21225ac4b50109)))))))))) (q (q (q (q (q (q (w 0x12dc04244b38966 0x10362068084896f 0x5122ebc7850109 0x131404241458946) (w 0x132e2658084898b 0x2121a6c34d0109 0xd54042435186a2 0xd86251836086ab)) (q (w 0x2121b2c4a306c9 0xd6c042435d86ba 0x131e263808486b7 0x2120f7c1ef0109) (w 0x128c422466190b6 0x104625184108f0b 0x22123edc4a31075 0x225c042483b8946))) (q (q (w 0x216e4708084908b 0x212442c8f90109 0x128c2ed484b9096 0x1ebe25187ae8bb7) (w 0x21244bc8f70109 0x1da4042488d911a 0x19de33b80848ed3 0x21233cc6790109)) (q (w 0x128c49548ad915a 0x86e10d808491c3 0x212445c88b0109 0x128c48547bf8f7e) (w 0x23e6251894691ef 0x212485c9550109 0x25ec04245cb8b96 0x244625189109257)))) (q (q (q (w 0x1d7a4a3c4a312dd 0x1dc4042475f8946 0x25564de80848ee3 0x29a4b7c99d0109) (w 0x272c04240a78946 0x24d649a808492f7 0x2124cec9e50109 0x1f8c04241fd83fa)) (q (w 0x213e251884e8fc7 0x102a26bc4a309ad 0x1f64042440b8946 0x137626e80848fb3) (w 0x298a4deca6b0109 0x1ddc04249cb8946 0x225644a80848eef 0x2124f2c4a314e1))) (q (q (w 0x27840424a159516 0x25164a2808493c3 0x212435c86b0109 0x104c0424905920a) (w 0x14fe29f80848827 0x212176c2ed0109 0x23c404248c99192 0x11c6238808491e3)) (q (w 0x212129c2530109 0x128c2d045138a26 0x26d64da80848b43 0x212530cac90109) (w 0x2abc042415782ae 0x29ae56a808494c7 0x2b9a454c8a90109 0x128c5654a718946))))) (q (q (q (q (w 0x2abe59e80849517 0x2c82564cb110109 0x128c1f74acb8946 0x1866251861887df) (w 0x2ce256acb230109 0x128c2cc4ae18946 0x2b9e59980848b33 0x21257dcafb0109)) (q (w 0x12bc04247518ea2 0x8f6251823c895f 0x21226dc4a309b5 0x26a40424acf959e) (w 0x205e40b80849353 0x2124a9c9530109 0x285c04240918122 0x8ee11d8084942f))) (q (q (w 0x212010c0210109 0x151c04248bb9176 0x1d36251874c8a8f 0x1c723adc4a30eb5) (w 0x128c1b1471d8946 0x24a6494808486c7 0x3924bcc9790109 0x1e4c04240e58946)) (q (w 0x28ce51980848f27 0x212515ca2b0109 0x1b3404248eb91d6 0x132626480848d9b) (w 0x2124a4c9490109 0x1c04241f183e2 0x28c65188084800f 0x212588cb350109)))) (q (q (q (w 0xb3404246f98df2 0x128e251892e859b 0x212497cb3b0109 0x290404249df93be) (w 0x2bd657a80849483 0x2124ffc9ff0109 0x270c04248cb9196 0x224644880849387)) (q (w 0x21253dca7b0109 0x2ab40424b21966e 0x2162a48084955b 0x1b1a2a4ca0f0bc1) (w 0x27042d54a0f8ef6 0x270611685fc8b57 0x2c8e2b1854d14fd 0x143c286847b09a9))) (q (q (w 0x1e1c38744d58286 0x243e48787089667 0x2cd635584850d59 0x23a23e8c7d101e5) (w 0x251a44fc89f068a 0x23a615e82b7075e 0x251e1e4837111ed 0x30608980c114a1)) (q (w 0x186c08680ff13b1 0x1dc25b40ff8bf6 0x41408889d8821b 0x101c1fd833b0bba) (w 0x17ec07f80fd0d4e 0xfda07fc6a5005e 0xfde353802f0232 0x17ee5058a531219)))))) (q (q (q (q (w 0x282a4eccaa70a09 0x2ba44d34a518d4e 0x29644b84a538106 0x2cde057804b0516) (w 0x14b452980ed0fea 0x1a2c5bd86a90ac6 0x18e424481cb090e 0x65408986ad166a)) (q (w 0x2434203832d0d3a 0xfdc2ee80ff0d4e 0x101a528ca51005e 0x44c3538b399416) (w 0x121c3564b3b805e 0x2d2e1968b3d8d52 0x294c0788b3701d9 0x2cec31c80ff0d4e))) (q (q (w 0x19fc59a8b4b005e 0x14b419686ad0912 0x24dc24b84fc966f 0xecc45a449784c6) (w 0xa8c14582270d36 0x1a7452881cb0542 0x2ce42ee80d50236 0x19fc59b856307ee)) (q (w 0xbc19686ad0912 0x2a7a1fbc0ff0d4e 0x22b4413467f8236 0x112a456c14108fa) (w 0x24b406e48b5833a 0x37259bc141153f 0x674274c4a109d2 0x2cdc424847d0a1e)))) (q (q (q (w 0x2cdc45a89ca966f 0x6a414e48b5915a 0x15ac3458179045e 0x78c29182470aaa) (w 0xcb41498b6e82f3 0x210c3cc80189677 0x24040fc80af131a 0x2cec1498a2f041a)) (q (w 0x21242ed83750f33 0x96c54581410fa6 0x11f4408827b04e2 0x2cdc4e588b5033a) (w 0x12ec27145db915a 0x2afc11788491203 0x5e41e285c10e86 0x9c412d81410bb6))) (w 0x67423e84a1086e 0x5e64568b371396 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,5132014196880713635240889820708978),(5,1026919682631073931),(6,427413762655321143917864083924467887513646),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(10,9335174030109896605854),(12,14362787926),(13,103375185313602399407587400),(16,571995099381963135538676744306),(17,1040450275607961738),(20,128106460790951),(22,567608602161276513951392656056229189337105),(23,14564114486),(24,126454440779806),(25,2332739577330310856679650824142879),(27,4462669911486872350414054800654482),(42,16711606407),(43,8523422700977024843921),(51,124807925784691),(52,96722330575308749361578016),(53,131954348261406),(55,16107962542),(61,950361788373188787),(66,76473745609630876006285426),(70,117570471175457090184601610),(72,9335174030107346280562),(73,128657961435190),(76,8855405529915917942896),(78,9150449853955188408377),(81,117659959279767),(83,1121516168412733555),(89,8043618172539943247899),(90,7084252335878412132379),(96,1026944424796741789),(105,56221766037669437796352171),(106,15302664404),(110,139104932995288),(111,1058466323385147527),(112,76473561115163589048770715),(114,8080637785666051260531),(116,66497746189357978435690640),(123,123709353738286),(127,12214255649),(128,864778000343892001),(132,86871082803233),(134,1098993768202395762),(138,9298240006267967611082),(139,9298240006267967594700),(146,11289920815357093109778),(147,194620672491619),(148,91819019944070),(149,94018043199622),(150,98416089710726),(151,124804368777350),(152,1085496717511073962),(153,14794739135668052885538),(154,95117554827398),(155,99515601338502),(162,15705333875),(166,1035951071811723303),(167,10847144907794660253702),(171,131951999467550),(172,15101255704),(174,819750800968704134),(175,1035927981128999046),(178,8412701701392093651083),(179,57123921881760154756759566),(181,75264524664630714949877934),(184,37783396492986989851140125),(185,127006882013353),(188,626470506293096810433315561527),(189,4237528169261099874800303179665015762296455185),(191,1085496717980688557),(193,1062978719843836079),(196,837765199746654346),(198,708174246064059604523786567767),(199,2332739577330310879197648960995359),(200,1414190210337841178),(202,136352328237113),(203,129206173704365),(204,1139539913509404845),(205,1058470170803470504),(207,132506453704849),(208,544755278406032920444406988938),(210,71636972226331059042861204),(212,6369444173129812637842476311650351),(213,86742825904327641916506138),(226,1013431425616298014),(227,1080969473349263407),(236,9298244509318174482601),(239,1080969475833340048),(242,12281847872),(243,100617462112370),(244,102816485367922),(245,99517816004722),(246,972895730301067431),(247,100617327632498),(248,1017931725836279922),(249,837769598330101906),(250,837768498751094899),(252,66499000698567076326113426),(254,9187577556224219463794),(258,94905288935630121780789279),(260,136904768463029),(263,9187564041576979857568),(269,75264524660127114651353202),(270,9335151511563212128460),(273,1116994968142667834),(283,139104932995265),(285,1121523863517569138),(286,1121528811319795827),(288,136352328261814),(289,11806208971939372072977),(296,1139539913039519931),(297,9335174026812368273522),(299,1080925487582421023),(300,626472924366164552817562976456),(309,131951999377438),(310,120410079993883),(311,139104933028081),(313,8412728729038447386839),(314,1139535513248047272),(318,299482382099009004660265329923766229303440),(319,623997044324473749823011897524),(333,1139543212648267893),(340,123698749366295),(342,188030850195478),(346,14942313105852063088706),(355,1468229558448218118),(358,8671010164368401842290),(361,1058472919313989746),(371,127008761258150),(374,76473745596098084139671666),(376,1499243),(387,7708108006276379231926934898696224),(389,15200603556079129411596),(391,26296202859679909463449614),(395,1062978720179241074),(412,9335137994166656237728),(414,76473450484243692306800785),(419,2398324453952576544793),(420,846853145309220564801958363154),(422,118211795902578),(423,8412728725738905321619),(424,120410819158130),(426,117112149532786),(427,120410953375858),(428,1040451924875460755),(429,118211661160562),(430,120410684416114),(432,963886882650996851),(433,1103501769634365555),(434,981902380672106611),(435,120960977551507),(436,1425521),(437,4125806661722910743014263376384913609589063714),(451,15827824379233628250182),(467,103367622207080622914215958),(470,15906717873),(473,1139547610023633080),(476,74961702841851407526166688),(478,27808651527870649867649038),(482,1425515),(496,20605062405910310313730373769880633369),(502,1026942225773822109),(503,9335169526510470668403),(504,131956831666206),(507,123707273224246),(509,1026944424931295389),(517,121510196109427),(518,129208120270962),(519,15705358563),(520,15436898419),(521,1139547609687883890),(522,136355549880488),(533,16175112368),(545,123157383315624),(546,8855419042361449373723),(547,1085494518957547689),(548,9335174029561080512725),(549,9335169526511208628397),(550,1117024664621220008),(552,1103514415159582941),(560,1139544860908757149),(562,129207784546474),(565,15200680128819680215100),(566,32039338462675541940060166),(568,8338910223695174844530),(571,1121528813870227632),(572,1058458625931321514),(575,9335174029561348718773),(576,9298244509318241452204),(577,1135039063399170220),(584,1819515829223211054),(587,940931148534666677368243314720),(588,1035907086716248113),(591,1085494518957662385),(593,76171514199764864455123059),(594,7626953570371634206016490371997718),(595,623994323392608694441075408978),(599,9187537010630480781426),(600,1121528813870096557),(601,134155586912370),(602,134155586650226),(603,134154512908402),(604,124258908258418),(608,13724918087124272185396),(609,11843327642267988451354),(610,139104933027954),(611,136905641074802),(612,1121525514999603314),(613,139104664330354),(614,139104664068210),(615,136354474958935),(618,9335137989766931775669),(619,9150688572223633391731),(620,8855446083206707806350),(621,76171514199764863649734771),(622,9298276030114096889970),(628,9335174032310597943472),(629,9297870615429802868765),(630,16107962551),(632,76473745614134474224230584),(634,9187523509180333392056),(635,2398346975798534291481),(641,37781108803955435071840278),(642,1531950),(643,14362001441),(649,616566986015761329821492559986),(650,1035945575596540038),(651,14315123789751604543522),(652,14942159955973048975366),(653,123615100291544634567647238),(654,15089887040847405711394),(655,3449143),(656,3514655),(657,3547451),(660,3547417),(661,3416349),(662,3383583),(665,10551929440373620023313),(666,3547423),(667,14499591230488700059682),(668,277331515939561726010775109666),(669,1783487032204247086),(670,9335151504965135564988),(671,1139547609419415666),(674,8560329705972183711912),(675,9187564043226246914162),(676,9150449851753615007760),(678,3383607),(680,10588683330128273858582),(682,3547447),(683,3383611),(684,3416379),(685,287236849089221411937397956634),(687,139103657795805),(688,80273610948675),(692,1292568830941724704),(693,3547457),(694,3252579),(695,14647165200672710262850),(696,1058466873409683661),(697,15052993570294320398402),(698,1765467133854670854),(700,1044962122311000233),(701,9187523502581048852648),(702,1116998266677551168),(704,1117015865776586809),(706,3449175),(707,3514711),(709,3383643),(710,1292583126337929242),(711,3514715),(714,309521584070535900715809177632),(715,1035908187906162790),(716,986405978688807027),(717,129207784300683),(718,1080944184179867760),(720,1013430327044579443),(721,277331515939597768003812868140),(722,1017933926738837618),(723,1116991675178483832),(724,1053922586415644778),(725,37782326473739374294351901),(726,3383667),(727,3416435),(728,3039519),(732,1026919683100868776),(733,14362820694),(734,3449209),(735,128657491845258),(737,128658296922170),(738,11806208973589243494429),(740,3416445),(741,9003029041347177382002),(742,125904550633503),(744,3039553),(747,842271545871089778),(748,104576695600647841765384221),(753,284752808613717738307371589657),(759,1139543212648333531),(764,16107552792),(765,1026944424528584861),(769,9335174030111171969228),(772,1080963973643952151),(776,19647258389713345988214801),(780,981902925864427635),(782,9335065932722649694272),(784,129207313784859),(785,86446239585456102966550550),(787,1139534415615557660),(791,1058471271926030475),(793,1135009371148263485),(794,4464634531228745654297),(795,136354475982937),(800,9335156015162772258989),(807,792356587177400500631468638240),(810,12617969311018801094687),(811,9150666030035837517881),(813,819735405792378934),(815,864771402066083904),(816,986406529451376754),(817,1418650926796947470),(818,963869287847886934),(819,981883686357368922),(821,123155101335686),(822,1753174),(823,1666466567536140370),(825,284744042757759830836367278102),(827,124259646742642),(828,124259109585010),(829,15705317550),(831,1121521666641895581),(832,27808651527870649867649046),(833,9335065929973333475361),(835,309519768837001462063827255318),(836,1139536064882999453),(837,1425454),(838,117570471193471488694116358),(839,16108011694),(840,16108044462),(841,9187505493130878361745),(842,129207314751630),(843,1666456664415027250),(844,139104060383445),(848,1080987070435524752),(855,2398324453952106733582),(860,9335137998015148032176),(868,2398324455051618361358),(870,1139531664151781490),(871,1581169),(879,26297162157928485549760526),(888,8043744286519219970071),(889,16108044518),(890,9335079445719749492893),(891,950361788171845811),(892,1139527816330846322),(894,15772262570),(895,616567892340979451651708567686),(902,16107962415),(910,8523364127242693206131),(918,1499249),(919,1058472370631721099),(922,13651113095329869389874),(924,9187564043225508806832),(928,126458199761035),(931,13758939278),(934,1139531116610953331),(936,571997215002210520882378014834),(937,1080930438539124793),(938,1058471271456252108),(939,13557637262),(940,2629919),(941,626471714997582543624598716531),(942,16980320444),(943,9335169523761758806131),(944,10551947470165694996502),(945,6420237140058287759494),(946,3088705),(947,1008908577219534875),(948,1058473471284658290),(949,3088695),(950,1121530463808970968),(951,129207382008018),(952,614090803705735665615608791154),(953,1053900591283511351),(954,15302557841),(955,1017931727581429874),(956,86441553801713007995387935),(957,8855301932278463569979),(958,16108011627),(959,10551947470165694996494),(960,1026940026280788110),(961,1008911880251637793),(962,1103499570611110003),(963,11437526296992653131814),(964,11806479192865622130736),(965,14430052502),(966,9335110972568959090888),(967,139104596893867),(968,2629947),(969,1139547609687761010),(970,1040456872677785742),(971,8412728728488691105946),(972,12706331410999587084975704635560239131022125436196702881538103),(973,1044962122311065775),(974,1139547609016713330),(975,1139543212648317130),(976,19647258394216945615552526),(977,106113475657758),(978,12952387614),(979,37783211994006760236449824),(980,1139544860908806301),(981,2842939),(982,2580767),(983,8043753311868605218931),(984,1008927827263987836),(985,125359426871515),(986,1139536065151565984),(987,1139536065151606984),(988,37781108803955435071840270),(989,2629943),(990,1445686270402805782),(991,777500097263769101223275757627),(992,1544765462205054998),(993,1292563883072208918),(994,16980418780),(995,1292580927314640918),(996,26599578080260235488083990),(997,3383639),(998,3088727),(999,26296202859679909463449626),(1000,16624574865262352122691598),(1001,1139536064883155144),(1002,1400652473420890154),(1003,18136064257745605194104854),(1004,1139547610090455154),(1005,1117027412326383731),(1006,1139543212178546909),(1007,3416411),(1008,2842967),(1009,76171182131349938308202610),(1010,309512515282083774287235506198),(1011,138553565610096),(1012,131954281111616),(1013,1085494517078286505),(1014,120960977617035),(1015,131957100101662),(1016,8486340029205837258813),(1017,1085494518957547718),(1018,19647110820264355939139598),(1019,80274080784430),(1020,15705309287),(1021,1058470171004756141),(1022,972895731307700371),(1023,16108044391),(1024,160948829608150700196339302414),(1025,15705309231),(1026,15705309358),(1027,1139539913106604205),(1028,138554573168812),(1029,131956429463696),(1030,1053962172860842122),(1031,37783211921949166198521888),(1032,132506990485680),(1033,3039543),(1034,623968930305139101836910133274),(1035,1139547610090717298),(1036,9298275992726473170974),(1037,9150639008432972570679),(1038,1139544861915750605),(1039,13651153631026661179442),(1040,136343804387383),(1041,19647258443765338347929626),(1042,11806208971939439173661),(1043,16175104212),(1044,129207314727054),(1045,8670996659618042036398),(1046,1139543212715114672),(1047,1139543212648317098),(1048,5821678020403071053908916688052250),(1049,1139544862318485724),(1050,7084369466306188484638),(1051,13651108582383788974135),(1052,9335079442422691348680),(1053,9298280537014675341427),(1054,132505983983792),(1055,8855274911783164182555),(1056,139104060407989),(1057,11585073225236054728730),(1058,1017933926604423282),(1059,1139544862251368668),(1060,139104597278893),(1061,623996741871657937073956601970),(1062,129207314825370),(1063,9298280537015010918515),(1064,1080959577744744497),(1065,96718677800160054364004384),(1066,131953140301878),(1067,9150666051479267909830),(1068,1040450275607920774),(1069,1121511768218574962),(1070,127008023068814),(1071,10603585566),(1072,1058469622188753101),(1073,68010194893598406512705680),(1074,7084252354570109820987),(1075,8412710711340798935190),(1076,118211594494102),(1077,8412701704137785655410),(1078,1008892082800304153),(1079,1026944424662982860),(1080,69823878815974171895775400),(1081,19647073926779507122053142),(1082,1121521666642092236),(1083,139104060244156),(1084,1026942225236975816),(1085,9298280541962477576307),(1086,1026944424931451080),(1087,8302025742199469367447),(1088,127008090284242),(1089,132506453811412),(1090,1139540463198052466),(1091,117659959222411),(1092,139104059367485),(1093,1062978720179503218),(1094,1139534964968824946),(1095,963886330949066886),(1096,986407080079573106),(1097,1139543211641249949),(1098,1139534962686836850),(1099,9187564043225643262066),(1100,1013415480080449692),(1101,136905573990569),(1102,284753715345052498618726211606),(1103,299616249482075199291347124249),(1104,19647221500728248306376718),(1105,10551803340134145040406),(1106,1418651476888338446),(1107,15503794342),(1108,1099007517198532722),(1109,1292566082363932698),(1110,1139543211574141042),(1111,1711502556964552764),(1112,11806479192865420607517),(1113,9335137998015349399721),(1114,1139543212312715437),(1115,86871888756769),(1116,127008023134358),(1117,1139539363887849586),(1118,139103993348301),(1119,1532017),(1120,16926990841650492131721238),(1121,26599578134303431016497166),(1122,10551929453568162258970),(1123,1085494518957400233),(1124,1139534962821079154),(1125,1139547609688113266),(1126,37783211921946417352228890),(1127,9335174030110903435433),(1128,1058466873409265803),(1129,1085496717980950733),(1130,1058472916629209118),(1131,1067478470241108110),(1132,127008761045127),(1133,1040450275608019079),(1134,8707921672961107804332),(1135,111063963197575),(1136,623997044324473769616368926835),(1137,86867257516055),(1138,616567892894588977933727752392),(1139,42041297796418856933272514776873041942),(1140,626468692683033505402126442611),(1141,75264303281175584350568562),(1142,34760233285634986286137366),(1143,1121523315976364201),(1144,1121520564311597170),(1145,11437373169657520209951),(1146,9335169526511208620205),(1147,8117553798412569755763),(1148,119861197480051),(1149,849303339624973870246088081440),(1150,1058469622188777682),(1151,9335151509363786260680),(1152,1693488158186733624),(1153,1396214294534086678),(1154,1139534963089514610),(1155,69823878815974173909106862),(1156,2398346971400487747601),(1157,626472924403031014418811519090),(1158,1013430876934512797),(1159,131957100593242),(1160,8670983144970533838963),(1161,8412701705241055772811),(1162,1292568831210225696),(1163,9150670557827942441133),(1164,1121523314097250473),(1165,1008892084545347611),(1166,284754017687187866718277197846),(1167,1139544862318362829),(1168,132506923581645),(1169,1121521666105204940),(1170,136904701657289),(1171,284755831075917288663582760974),(1172,75264155639667351533183090),(1173,986399381619105906),(1174,15302631641),(1175,68312352552513623454531698),(1176,123159866687699),(1177,11806479192865622130720),(1178,990912325082046578),(1179,11806479192865622065184),(1180,9187564043226314375342),(1181,1139547610493149365),(1182,1121523315305275561),(1183,123155771564063),(1184,7084346957107501006992),(1185,544759813427198308464242081834),(1186,76473745632148873740353650),(1187,8117553800061971415155),(1188,9187564045425471873138),(1189,37781330205429360616488985),(1190,136351656190009),(1191,1026941125121343642),(1192,1139544862318100653),(1193,76473745654662473360932978),(1194,124259378307186),(1195,819742003734659211),(1196,127558852821207),(1197,129207314882773),(1198,1139544861982884057),(1199,9335137998015349252265),(1200,554655170651143626399246663705),(1201,8670987639222433071242),(1202,981890277923299383),(1203,134705946779861),(1204,129207314342035),(1205,75264524669136513131020501),(1206,8412701696994047139994),(1207,986407080079990898),(1208,8043618185727237677083),(1209,1085489020862537884),(1210,10551929453568162258958),(1211,8523364152535352983654),(1212,1121520566325100658),(1213,1058472920589443186),(1214,9335137998015148269772),(1215,851282596369686674),(1216,127007150432391),(1217,127008761110663),(1218,127558852468871),(1219,131956831895610),(1220,71032915325062643820454027),(1221,131957100380224),(1222,127008022683795),(1223,8707921672960638042284),(1224,1302631),(1225,623997044324487282064853745838),(1226,1121530463137489065),(1227,12618090910408166268950),(1228,284753715345052483775252078606),(1229,8855148809891133005857),(1230,68312389450507019835555954),(1231,9335174031760506552548),(1232,1026941124986773643),(1233,1026919682631098536),(1234,136904500322521),(1235,117659959279639),(1236,5050884560279532621497785340199026),(1237,1116979574979878942),(1238,116009685147786),(1239,118761685704839),(1240,1116992769119412278),(1241,139103993176234),(1242,1058472919582457970),(1243,8634058120076220022922),(1244,37782289463144991374442527),(1245,4665493998454194643506903682244640),(1246,986407080079450226),(1247,313091682872998208164800610350533086134406),(1248,837705268711596087),(1249,8338896712343852466290),(1250,16174727222),(1251,5111736738430579021288643240517664),(1252,8523413684433464967302),(1253,9335169526508390031475),(1254,12214730806),(1255,8265109706363072823434),(1256,111063963394187),(1257,16175104205),(1258,981904030141407378),(1259,128655745876015),(1260,6899375048331557519377),(1261,12215238710),(1262,98416425255046),(1263,1058472916428152946),(1264,8338874179505261527154),(1265,123151141232663),(1266,9335169523759611019379),(1267,11806208973588706598929),(1268,123149664788527),(1269,15033688122),(1270,127008761372838),(1271,1026941125120966798),(1272,8634058123378311676042),(1273,8523413693779313803398),(1274,1053941280395296874),(1275,111829918476942290041921591),(1276,129204025663563),(1277,1139541008456212510),(1278,11437499272096421175334),(1279,69823436044568557943406694),(1280,1026940026482221198),(1281,127008760782983),(1282,1040450275608436886),(1283,284753715308100463677694885914),(1284,1121528813870399654),(1285,125359426871453),(1286,131956831944768),(1287,8855301948774091194429),(1288,554652149554205800031737610266),(1289,864790096045736000),(1290,1139547610493157490),(1291,1058473471284396146),(1292,995415378779332754),(1293,1139539913509134509),(1294,1139539913509036205),(1295,7969961829223347151006),(1296,125359426797713),(1297,16108011679),(1298,1085496717980590253),(1299,792356585258722879859044245536),(1300,131953677549598),(1301,8670960626972531286130),(1302,1121528814205984944),(1303,16174530590),(1304,9187537018878160076914),(1305,1139547605325471858),(1306,16174809152),(1307,123707943428143),(1308,569518310358178036727345963040),(1309,105562780213279),(1310,1139547610761887925),(1311,1085492868750606481),(1312,8671010171516301705330),(1313,1139544862318485692),(1314,126456051449903),(1315,129205905252491),(1316,1121523315976298665),(1317,8892398125847945208020),(1318,131951998918686),(1319,131953609588783),(1320,1117016414861107254),(1321,1040450273393491991),(1322,128655074705455),(1323,8855504629451973951669),(1324,1058471271455735950),(1325,9298240006262598221958),(1326,76473561092630749182853276),(1327,103371422700298190545682454),(1328,9187537021625127215218),(1329,131956630470770),(1330,963879732268687506),(1331,124806650757288),(1332,1026919682631073959),(1333,1058472919582482546),(1334,1080990369574109323),(1335,75263934283211826116313222),(1336,9039945047492867580019),(1337,15705358383),(1338,916113412467674390415538610231),(1339,9298240006267967250602),(1340,8855419025868774957083),(1341,4766930823712604457665707277082738),(1342,711631420401696798),(1343,11437499272096421175318),(1344,1121521114201645228),(1345,777520038599202472565867233302),(1346,12765556771658043711519),(1347,12885426223),(1348,75264524642109965081100456),(1349,1139543209829310579),(1350,1035908187906162735),(1351,123155906691105),(1352,1035926881885814886),(1353,11437373169657520111647),(1354,1121528813870317752),(1355,1499200),(1356,11843201538727830872090),(1357,123158188507169),(1358,11806208974138932191257),(1359,1139547611097497821),(1360,16107962475),(1361,16108044512),(1362,123158187483167),(1363,2398328957001978265617),(1364,8855148803294063091727),(1365,1035914782559445025),(1366,121510330515570),(1367,1017931725567844466),(1368,5801348568476083368658189708288032),(1369,75264155693711646035943558),(1370,15436873775),(1371,15436873902),(1372,129207382007955),(1373,15436873911),(1374,8560329705972183736494),(1375,76473450448211049077776560),(1376,1080962878159519856),(1377,111829881506892948957519927),(1378,9298244509318241558704),(1379,1121530463808970936),(1380,1139528917520367730),(1381,626472622171607639805522198643),(1382,792727004046802990),(1383,68916815462319288170643570),(1384,1008893188419747873),(1385,86742604520875811462660118),(1386,74962293205176722878677106),(1387,1135007721880821821),(1388,3579439765654531617179110517549393493321203744),(1389,76473450479738993235148974),(1390,9298140900131283918875),(1391,708167595791243854139286085654),(1392,71032472414028946530689139),(1393,1117024664487215319),(1394,1026944424797200595),(1395,124255217016946),(1396,127008090284182),(1397,1058470170803527819),(1398,8523422702080295075982),(1399,8670987639219748421766),(1400,1080950782457413665),(1401,8486484144393913065499),(1402,38386042735230309766337391595998986354),(1403,8633724803119682150415),(1404,8633940996796946661425),(1405,990912328974811250),(1406,11585118260681968443421),(1407,16108011744),(1408,136355549855864),(1409,981871590654828571),(1410,1080925489058799639),(1411,15435964440),(1412,1080925486911315991),(1413,16108011703),(1414,9298240006267967594643),(1415,75264524642111064458494120),(1416,8892371100401084850290),(1417,1139531116342124698),(1418,1053968766440915078),(1419,15705358510),(1420,15705358519),(1421,126456319918127),(1422,138553901154351),(1423,15703859224),(1424,616564568016476080483823935602),(1425,11843327641718031310870),(1426,1499182),(1427,9150670557278186627245),(1428,1425511),(1429,126456722620463),(1430,1302574),(1431,37222846517228019213326998165016182928),(1432,1414224295198343194),(1433,767597785800937653287935950886),(1434,131957100298294),(1435,139104932995245),(1436,1026944424595423389),(1438,131956831862838),(1439,136355146301553),(1440,8412728727938801524939),(1441,1053900590612209687),(1442,819742003734659215),(1443,85771571175457),(1444,125904550895649),(1446,1080943082922844193),(1447,70126147164347833727049830),(1449,131952066560058),(1450,129207784546506),(1452,27808651527885493341773846),(1453,105563720744993),(1455,123158188392481),(1460,11879669806),(1461,138554573111420),(1462,127008962429102),(1463,1008911880251736097),(1465,16926990787607296603275286),(1466,1139543212648112304),(1467,1008927827197329564),(1468,19647221536757595215470614),(1469,11807033199941621514272),(1470,131957100331066),(1471,9335137998015148130492),(1472,1139543212648104124),(1475,10551803340134145040398),(1476,117658348609675),(1478,9187564045425672847533),(1481,215419400557778545337688121373),(1482,284752505349182113926925770781),(1483,284752505349182113926925770778),(1484,12765664862997775466522),(1485,1139547609688113333),(1486,8855274888140710928435),(1487,11437499272096353927190),(1488,1139534415279677597),(1489,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21241ba87990d15 0x1b6c55f82c3091a 0xfbc545814102f2 0x204413d827104b6) (w 0x272c0ce847d116a 0x1af20bcc8ad166e 0x9c40bc83ef865a 0x17bc4568b371396)) (q (w 0xcc45af41798282 0x50419c8a8b0b83 0x9ec4e5433981fa 0x21240a0892c8bb7) (w 0xce609f83390fb6 0x1e6609f827113c9 0x209a3edc48f0bd1 0x142c26588118282))) (q (q (w 0x20b245ac33908fa 0x220a0ebc47d03ae 0x20b623e8141110a 0xce445a82770b82) (w 0x189e31385108673 0x83a45ac2370b81 0xce2107c0fd0fba 0x50419c820f116a)) (q (w 0x28b40e88a88841f 0x2a7c44943398272 0xb8c3f948b58282 0x176e45a85da8fe7) (w 0x9ec2ed86f91021 0x75e13b81d684f7 0x1b0c50d8a730a09 0x1a2c51285c284ef)))) (q (q (q (w 0x9de2088277091e 0x245c274895d01b9 0x504247868b03a2 0x1a6441344e988fa) (w 0x1714117873b01ba 0x98442185570ac6 0x13a457986290db2 0x9ec107847d0282)) (q (w 0x9de13b817903ae 0x1b42274c58100d1 0x25cc28740b5816a 0xce4258814516fe) (w 0x1af22e1c47d0282 0x138c25d85090fba 0x1ad414f85670b7a 0x128421b86cb013a))) (q (q (w 0x204648d87008bb7 0x1a42b185571086 0x176c3ee820d0b02 0x1e644e5825b033a) (w 0x9dc0bc827b0b86 0x50423e820f03ae 0x1d9414f4069841a 0x156c380476589c6)) (q (w 0x1cd40d88b328ab7 0x15342ab85ad048e 0xa4c3458a270ac6 0x642ad8b03016a) (w 0x12ec1968a710662 0x78c034875f1092 0x1e6412d819d0bb6 0x83413b85c31396))))) (q (q (q (q (w 0x83c0bc847d0282 0x1d92034c1d704f6 0x20f406e40b5845e 0x2d436942778f26) (w 0x11f425084370e3e 0x1e4a2adc1d7041e 0x1a40a0855b153e 0x142c1bf8b768ab7)) (q (w 0x674287827b02f2 0x1af22adc47d0ab6 0xa4c1e2427184e2 0x204450885c38e32) (w 0xc5c58880190b02 0xdcc25b81e10896 0x1e3c0a083130806 0x9ec0bc8271033a))) (q (q (w 0x12ec4a8847d0a12 0x83c0eb80690ab6 0x25440ce8277041a 0x20b4034855b0976) (w 0x1144285406980d2 0x1a412d81410a1e 0x142c1bf8b7708fa 0x9ec034825b0a1e)) (q (w 0x1912034c47d02f2 0xffc51f4179927e 0x1c540bc8a8f0802 0x75e52687a2833b) (w 0x2a6c107c6cf0e35 0x9c607583fd033a 0x24fc13bc33b116d 0x173449f87b701d6)))) (q (q (q (w 0xa1c0ce427184e2 0x12243d2419d87fa 0x1ae138819d00d6 0x109c36c843f0861) (w 0x1b5c47682c30812 0x25940ca80a9028e 0x83453f8217045a 0x249438b40a983c6)) (q (w 0x2b0c1c68409084a 0x1c5438082c3068a 0x161c2d78a5f0c6e 0x278c05485530a9e) (w 0xa4407f40a98a0e 0x100430386bd0152 0x1ac54d83ff07e6 0xa3454d40a987fa))) (q (q (w 0x1ae1fe80a900d6 0xb0a054c097139d 0x1004035871511f2 0x1ae1fe83ff07e6) (w 0x676303886d0da5 0x1874085833b0bc1 0x1ac0ce861f0bfe 0x6745a48a2084f7)) (q (w 0x6741fa827b168e 0xcee143827b80d6 0x9c419d82770389 0xa1c322406b80d6) (w 0x1ae13d827100d6 0x1694573807310d5 0xbc4de41c5933a 0x1c4017889084e3)))))) (q (q (q (q (q (w 0xf3402182710cb6 0x1a92138c35715f6 0x9c4353896f10fa 0x204c5614271805e) (w 0x81c587427793fa 0x74c0e88a950eda 0x81e117829e83a3 0x183c13dc4850c19)) (q (w 0x1b8a1fac22d0677 0xc1a200c63310ca 0x1f12183c56b0b8e 0x189c399442787ce) (w 0xaec12d826304c2 0x1caa15dc41f0842 0x1146243844b865a 0x5040a1813d1522))) (q (q (w 0x10ac19f81dc8ab7 0x1caa2e3c141027a 0x1e6c34585c70912 0x156e20e841b0ab6) (w 0x2fc3eb81e30b95 0x106c0c186c10576 0x1c1420f82c10842 0x50c0a08665012a)) (q (w 0x12142254183827a 0x284c4ac81830e4e 0x1a9c0a08143027a 0x107421881470ab6) (w 0x11443918b6d0836 0x11445a741838ab6 0x4f42ad841b083a 0x1c9a0c1c1830c8e)))) (q (q (q (w 0x106c3958485022e 0x60c213832d057e 0x121439541838e2a 0x106c14288dc8577) (w 0x1c9c0c1841f0282 0x123c54842bb8576 0x10ac0ea868b0a8a 0x4f420d81430576)) (q (w 0x60c141841d0282 0xe243e684e6827b 0x50e09e80d48283 0x60e322832d1451) (w 0x2a320eac13d104d 0xc7c02987f710b2 0xaee1c889af00ea 0xafe09e88270d1d))) (q (q (w 0xafc160c9b50d21 0xa3c1c889af0ec6 0xafe09e88270576 0x1ebc34789890d21) (w 0x209c1478065057e 0x4f415d8391135e 0x1e844198ad6857f 0xd0407188050da6)) (q (w 0x1d221a0c283023e 0x1fd411382330dfe 0xd040ac832d0dba 0x1a2c14180830912) (w 0xdd41b9803b006a 0xafc15c82bd06ee 0x1d41c889af0576 0x60e025818313a2))))) (q (q (q (q (w 0xd0607e80e30201 0x71c19689e90da5 0xd434583410306 0xaec14189d10076) (w 0x60e15f837306ee 0x60c15fc28f00c9 0xc7c15d8391135e 0xaee05f858c8307)) (q (w 0x123c53982ff0b2d 0x1c7445389fe8683 0xd0442c81ed0846 0x1d41c889af0306) (w 0xaee15d87608683 0x2c9220dc7f90e2d 0xfc15f43418682 0x60c1c889af0682))) (q (q (w 0x60e24486c6807f 0xfc197833109d9 0x7c4148b18807f 0x28601f80750142) (w 0x1b0c4dd88331639 0x1a2c2478a730d1e 0x286454b8289051e 0x28403a835f06ea)) (q (w 0xb4c4f840a1807e 0xafe1af8365057a 0x51445383510585 0x7c21a88290e8e) (w 0x7c15f8341827a 0x1d40508435025e 0x422050c9ad007e 0x2a5c0508a9b065e)))) (q (q (q (w 0x10c07140a18506 0xaec35e40398072 0x9840d540438e02 0xf1436d86c50c56) (w 0xfc5c480a0857f 0x1a2c1e28af6807f 0x29641e285a88143 0xfc1c98a64883b)) (q (w 0x18cc35a403f80ea 0x121c38344018802 0x108615d841f8e16 0x1dd2051c03f0145) (w 0x109e09e80a3069a 0x209c01282d30d1d 0xfc04f834d0726 0x10ae09e80a300ea))) (q (q (w 0xa2c0ab8421130d 0xc7c41382ef0856 0x2a3c012801f05a6 0x20c1a68427013e) (w 0xe4c01f80750686 0x1a1a210c13d0146 0x194c2fb863b045a 0xa14021863d0c72)) (q (w 0x2a3c1a180830516 0x1d41b1883305de 0xbbc041804286c7 0x19141c9801f063e) (w 0x1d401f809f151e 0x2002213c3430146 0x181c36980510386 0x109c14086a50bce))))))) (q (q (q (q (q (q (w 0x202c1b1868b0c8a 0x27c547801f063e 0xdcc03a803f0106 0xe441c984210f5e) (w 0xa2c34741c38146 0x1c6c45f804286c7 0xcc41a186450106 0x7c18f82ef0386)) (q (w 0xe4c03a803f013e 0x1eac1e040438146 0x1af412d80bf1086 0x1c6c49f88bf006e) (w 0xc7c17786450e02 0x3fc04f801f0662 0x1d41a1804301fa 0x1ebc1b98377007e))) (q (q (w 0x28c1c883930842 0x291c03740378386 0x4ac09784668087 0xbec00f88270086) (w 0x1d401b834b1052 0xde09e80a30726 0x10e4d689ed0de5 0x209c01b8357028a)) (q (w 0x70e09e80a30696 0x209c0e189d10d21 0xdc051834b0726 0xa2c35b41c3827a) (w 0x70c17e80428843 0x28c1ab8037028a 0x4f4051834b104e 0x70e00f880c8087)))) (q (q (q (w 0x26b401188a712ed 0x255a011c3910846 0x27a213c03f00ea 0xaf403a830311be) (w 0x10c1c883930f5e 0x255c01f80370146 0x2c52215c03f00ea 0x10c1c980750386)) (q (w 0xd342138023006e 0x2b92011c0a30856 0xc844f84037827a 0xfc03a8b45006e) (w 0x10e01180a30726 0x1d400f803f013d 0xfc43dd8a9c803f 0x96c4c38a0d14fe))) (q (q (w 0x29dc52e850d14a2 0xa140df819503be 0x2394208828b02b2 0x1f5453f41c3827a) (w 0x39c12d898703c6 0xa1408e819514a2 0x5dc0be8049080e 0xcb419788e50386)) (q (w 0xdd41bb832710f2 0x4f414580d5069a 0x8fc27984148093 0xa140df81df02e6) (w 0x12421989ed08b6 0xc7c414828b01ae 0xdd4196832f0e8e 0x1b72024c13d01aa))))) (q (q (q (q (w 0x122432685ed154e 0xcbc11382a701af 0x65406b40e7865a 0x129a06bc32d065e) (w 0x13cc06b890d0912 0xcb4203850901ce 0x1a2c34789ed08ae 0xcb443c83750092)) (q (w 0x20a418f832701aa 0x20c4d68043003e 0xe4401f80750686 0x4f401180a30726) (w 0x7e03a803f12ae 0x4f406a837310fe 0xfe148801e8047 0x494390846913c9))) (q (q (w 0x98445880db0616 0x15cc03f802b008e 0x82c293854b0a4a 0x1b409985370a3a) (w 0xb8403e836f03c2 0x5a412d819303f6 0x81c05680ab0426 0x15ac294855516f6)) (q (w 0x5042c487cb0976 0x90438f83890c6a 0x19a41a18083099e 0x1b4c11687130dd2) (w 0x29400886a50c0e 0x872008c0750706 0xf0c17d837101ba 0xae1b283610e9a)))) (q (q (q (w 0x10e0ea837101b9 0xaa023c3c31431 0xbec10e402b8f0a 0x232c28489d50622) (w 0x1c84021802b098a 0xae03a80470046 0x27aa021c4891659 0x1c6c0ea83510d0e)) (q (w 0x1a9400f80830086 0xae015803f0046 0xb4c024c293156d 0xd941af82bd0606) (w 0x9401380110056 0x1d41c180a5110e 0x1b4c11682ef003e 0x8c303803f0d4a))) (q (q (w 0x106c14989c88023 0x1c6c0ea834d028a 0x2a417f8719090a 0x4400c809b0726) (w 0xa1c01f8023003e 0xe4c4474011803e 0x295a015c03f004e 0x25fc09d85450936)) (q (w 0x61433c8aeb03e6 0x26d4206888b0256 0x3ec18f406d8572 0x4600f80110056) (w 0x11c2015c991003d 0x3ec20e812f06ca 0xac2cb89f301f2 0x277400f8293007e)))))) (q (q (q (q (q (w 0xae09e8075025e 0x10d41b2840d0605 0x26c4d680750682 0x17c0138747063e) (w 0x1a3a013c01f0056 0xa4c1438b5f0662 0x9c00f80110046 0x21e41bb8038804f)) (q (w 0x2d7c0ce832b0eea 0x221c1c9831f050e 0x4407e803f0046 0x4f400f802700b6) (w 0x7e09e82c28023 0x1eda011c13d0f69 0x4f43cb4027827a 0xe609e87d28057))) (q (q (w 0x220a03ac13d10dd 0x4f43c0407d827a 0x26e09e887480ff 0x2a051c13d1095) (w 0x4f447f400b827a 0x2a609e88e0814b 0x962055c13d1245 0x4f44be40ad827a)) (q (w 0x35e09e892c81ab 0xfb206dc13d1215 0x4f44cf40e7827a 0x3ee09e877081f3) (w 0x1a22092c13d1349 0x4f44894133827a 0x5a609e87948283 0x27ba0c9c13d129d)))) (q (q (q (w 0x4f42dc41c3827a 0x82e09e883883f7 0x2882109c13d1401 0x4f43d94259827a) (w 0xb0e09e8866854f 0xbb2170c13d1289 0x4f419e42ed827a 0xc2e09e85128607)) (q (w 0x268a188c13d1415 0x4f4576433d827a 0xd8609e896c8683 0x2d021a7c13d069d) (w 0x4f43a84365827a 0xe0e09e887c86df 0x67a1c8c13d07f5 0x4f429e419f827a))) (q (q (w 0xf0e09e8ab28727 0x1bd21f6c13d159d 0x4f44d443fb827a 0x109e09e8774883b) (w 0x18ba215c13d0bdd 0x4f4301444b827a 0x115e09e878c88a3 0x29a222dc13d0d25)) (q (w 0x4f445d44a7827a 0x13c609e84f08a27 0x1d6a292c13d120d 0x4f446b4527827a) (w 0x13d609e84f48a7b 0x274a2a5c13d1341 0x4f44a4455b827a 0x163609e8a588ae7))))) (q (q (q (q (w 0x2c42003c13d000d 0x4f42514597827a 0x16a609e8a408947 0x1ae22dcc13d10e1) (w 0x4f458745c7827a 0x15e09e80568b97 0x29ea2e6c13d1055 0x4f43aa45db827a)) (q (w 0x21609e80848bdf 0x23a20b2c13d02c9 0x4f40604603827a 0x17ee09e85fa8183) (w 0x19fa30ec13d1671 0x4f40e24627827a 0x9ce09e8272838b 0x228a09ec13d03a1))) (q (q (w 0x2545bc41d18eb2 0x35c06e41038206 0x1c6420984850e36 0xa1448c823e81bb) (w 0x104e38c82e5078a 0x244198811f04f9 0x247c4a9844306fa 0xa1438d80d70962)) (q (w 0x1c641e284850b86 0x13bc20984c509de 0x2461018245098a 0x1c6404884391541) (w 0x1ec25a409181ba 0x914048840f0966 0x123c53e407b898a 0xab2048c68b078a)))) (q (q (q (w 0x2ba206ec6e5012a 0xf12122c8810022 0x2ac122427d850a 0x18022e1c3230827) (w 0xab637282ad0116 0x18fa300c32d0dd1 0x96c2e3462f8526 0xa8c10386338382)) (q (w 0xa6c05a4635845e 0x2dd421b825b0266 0x2d623784a10b8e 0xa6e15882b3106d) (w 0xace20689210b51 0x2a12250c95b03a9 0x752157c2b1055e 0x912158c3cf06e6))) (q (q (w 0xc6c4da43738942 0x91419180d48943 0xabe157862e8c6f 0x18be23380af1661) (w 0xb4a323c4371201 0x10342e6465b82aa 0x19fe1d782448ccb 0x103412289550a49)) (q (w 0x1bbc24486848a4b 0x121c37546858c02 0x2132344c6010dde 0x372349c9df06ba) (w 0x1b9c45c82af0fc2 0xaba039c84d00e6 0x37437385830fbe 0x376342835b06ba)))))))) (q (q (q (q (q (q (q (w 0x18fc06e80730971 0x23642b089df0526 0x1a1414d840d0b36 0x121437685b30d12) (w 0x1a1421086010dde 0x1cc2c382ac80e7 0x376190807480e7 0x1a2403982450dd2)) (q (w 0x3b4057884c80e7 0x91201fc083007e 0xea403f429b81ae 0x1a1203fc2d1048a) (w 0x1ce039869f051e 0x11cc0a184c70829 0x80412a81fb062e 0x5bc25984b913c2))) (q (q (w 0x56c20680050ed2 0xcb407d420185a6 0x103415c8679095e 0x7c19980fa855b) (w 0x804156835f059a 0xb4c0ad8003000a 0x131c186801e8403 0x8040fe843f1462)) (q (w 0x56c3b4816f081a 0xbac00f420185a6 0xa2c0dc877708ca 0x10344e4876905a6) (w 0xd544bc42af8402 0x50c1968415059b 0xd7a175c16f0252 0xbac00489e1055a)))) (q (q (q (w 0x27243b482d30516 0xab61578201081a 0xb4c206821f0971 0x103410f8678855f) (w 0xd7a10fc2ad05a6 0x16a4157821f03da 0xab4169840d08ca 0xadc3f141ed8012)) (q (w 0x232433c8a4b089a 0x222c0cd81e711e2 0x5bc20681ed008a 0x79e15682d30ed2) (w 0x8043b4840d05d5 0x7a0f3c1e705a6 0x12840f341ed85c6 0x91c15086b48403))) (q (q (w 0x14bc29685590ac6 0x87c244818c843f 0x61414880f7146e 0x96c152812b00da) (w 0x132c454850d06aa 0x7c013866d01fa 0xb5416582d10046 0x11640bb81e104aa)) (q (w 0x11d42d4846f0402 0x19e40f6406d83ce 0x79c206847500da 0x1b4442814280db) (w 0x79c18d888a80db 0xaf419687e281ef 0x80407b845900da 0x3dc18a801e83cf))))) (q (q (q (q (w 0x1f43f1421f83ce 0x3dc22c806d056e 0x1b610f81e70402 0x1b8a03ec43f0af5) (w 0x155c36e86db08d6 0x3b207bc249102a 0x15a407741e7922a 0x45c17d8b548403)) (q (w 0xf3c1b380d0822f 0x87e1ad886881a3 0x1ab212ac2fb0cc1 0x22ac07642a59612) (w 0x1784082863c855b 0xeda084c1090bfe 0x2fc15642af898e 0xbae20684dc85c7))) (q (q (w 0xd5c515886100e9 0x4460888242862f 0x2812121c6470969 0x222a199c01f0b52) (w 0x2234199847505ea 0x25ec1a043a9881a 0xd0620688db1406 0x241ad89c30145)) (q (w 0x214c36343b7881a 0x1d2c36e86ad0e92 0x11661a683968843 0x222a199c5a90666) (w 0xedc0958045062a 0x103419984650682 0x23bc478800a808b 0x1324475400b881a)))) (q (q (q (w 0x2c4e489e1071e 0xbe40c28181030e 0xccc23283410012 0x2e1d48045081a) (w 0x6e40ae813901a5 0x2c8425c8a1703d6 0x4ac1ad81f1155e 0x11941a080450016)) (q (w 0x2e1d4840d0666 0x5a2022c1a70d1d 0x2a4c10a80190106 0x6bc15185630a9a) (w 0x1fd2069c04b036a 0xa940aec0f10aa2 0xa5c32b86ad01a6 0xbb43a540d3808a))) (q (q (w 0x61616b82d28303 0xe5402980750d41 0x940c24187863e 0x16fc42e40258682) (w 0x6e61688856830b 0x13da0f8c3590de5 0xa1414bc6dd141e 0x2bc30782a58c9a)) (q (w 0x1ab406680c30192 0x6bc0d9882285db 0x2bc0d58b8705f3 0x283c31686c70c9a) (w 0x32436e899b019a 0x2292199c68b0186 0x5dc29e824d0096 0x2bc41f5846708ba)))))) (q (q (q (q (q (w 0x1bcc58682fb0ede 0x19340618079015e 0x33436381e30192 0xd062088b0b0d5a) (w 0x14bc29585c902f5 0x1bec04a88c5055a 0x1d2c2f6821f04d2 0x2bc1f3832f0706)) (q (w 0x334363864d00e2 0x123c58586ad0c5a 0x1e43b783d30e6e 0x30c1a08af10de6) (w 0xa1436e417b8192 0x5ee0bd871a843f 0x1d2436e8a0f040d 0x30c0668a33050a))) (q (q (w 0x92a156c28f0d5a 0x1d2c13484fd08a6 0x15642e48563055a 0x1ab4462852f0a5a) (w 0x12dc14786fb0976 0x277c39f869103e2 0x1e403b8071015e 0x33436380c90c9a)) (q (w 0x1de0bd80c30c5a 0x231203cc28f05d9 0x1bec0f1809515a6 0xccc14183590d5a) (w 0x1c405780790d16 0x33436380c90c9a 0x30c578807702f6 0x22bc25b40718192)))) (q (q (q (w 0x140c29781e10b92 0x1de13480951146 0xd7403882a70799 0x32614386dc80f3) (w 0x298a03cc0790e35 0xd1c307417b851e 0xd4c0a1871a83e3 0x1c4348884d04d3)) (q (w 0xbb614586c6855b 0x1a1a199c2930559 0xd061168087020e 0x1b1c03c86dd0c1e) (w 0x2c4c3a583330c9a 0xab4142807104d2 0x183c41f82a480f3 0x2154156833300f2))) (q (q (w 0x2134348828b055a 0x1712038c07104d2 0x1b434740799646 0x25c00542698d22) (w 0x1a44036871a854b 0x1c414982ad8d1e 0x8b43e089968667 0x1b1c36e839f03c6)) (q (w 0x44c14682870c3a 0x8b408843598d5a 0xa4430483588223 0x183c19980710e16) (w 0x1c6a1acc6fb0e36 0x8b403c43a9865e 0x1ab42f6810b0192 0x183c148860916a6))))) (q (q (q (q (w 0xd641d4862d0df6 0xd0c34b40c98666 0xd6634788b913e6 0xa1c2b581110db9) (w 0xd6402b85b50bda 0x78c149868b0d1e 0xa44356828d0d8e 0x1419980c9012e)) (q (w 0x1d644ba40578c1e 0xfec3a54097840e 0x111427b825b04c6 0x1a42064c60f0d8e) (w 0x4461b1806d0516 0x44413480c9043d 0x32602b864d00e2 0x12da088c28504d1))) (q (q (w 0x7bc0a1835506f6 0x32630e80c90d5a 0x98c10fc6111649 0x1e4a199c0570c9a) (w 0x1114199874b07fa 0x8e41448ac10d8e 0x15c3268071046a 0x17b408d86dd01fa)) (q (w 0x13da11ac0c90232 0x1ea4286844504b6 0x1b7430783fd098a 0x11144a542398236) (w 0x1d2c14583338d8e 0xaa4553868b0472 0x193403882350d5a 0x46c36e860f00ae)))) (q (q (q (w 0x89c06481190bda 0x21440288200846b 0x111411cc28f0d16 0x89c11a82410512) (w 0x3f402b864d00e2 0x4642f6811b0dba 0x8cc11c42358192 0x11142f6860f0e92)) (q (w 0x8ce03880570c9a 0x87c12d82630301 0x1c436384450466 0x1b7407e80570c9a) (w 0x32408c85ed0236 0x27620c0c289046a 0x46c36e860f045a 0x1ab415481190bda))) (q (q (w 0x15c32680c90302 0x8ce37c8142843f 0xccc27b874b04b6 0x604356821f088a) (w 0x32408d860f0dba 0x32602b864d00e2 0x2c920c0c2570c99 0x1c2c363821f9372)) (q (w 0x1c402b82358c9a 0x8e614482830dba 0x1a2c4288aa90401 0x19403f42418c9a) (w 0x2402b8005051e 0xe841f043559616 0xaec2c283050712 0x634044853116b2))))))) (q (q (q (q (q (q (w 0x19343858729068a 0x636039860f0d8e 0x63437d832f06a9 0x32406c805700e2) (w 0x95c11c82890506 0x15c32682830dba 0x63606e861c81b3 0x50c05780810341)) (q (w 0x162429a85330642 0xc44203839f132e 0x242f6818d0df6 0x183c06480710e16) (w 0x1ab402b864d0552 0x19ca040c32f01b2 0x17b20c6c6c7088a 0x8b40c6811913b2))) (q (q (w 0x3f4307811b0dba 0x36435682a90102 0x1c402b864d0192 0x14d429480128103) (w 0x26642c4804d0ad6 0x1242009c073132e 0xbb2064c455084a 0x1940d380c9124e)) (q (w 0xad4197831f0096 0xf6c17782c505ba 0x2e644cb838d07ae 0x2400283451746) (w 0x1f7c316870b0e52 0x3b429885850a5e 0x1934038808114f2 0x210a064c07300ae)))) (q (q (q (w 0xa2c36382850ef6 0x15c326808114f2 0x3b4297855900e2 0x1934038808114f2) (w 0xcd403240d980ae 0x1a3c122807f00ea 0x1406486fb01b2 0x20457880570012)) (q (w 0x15c32682a900ae 0x1d2c4cd82348193 0x1c402b82830dba 0x20406486ad0512) (w 0x1934582868081b3 0xd1414186dd1336 0x15c582864c8237 0xe7c44c84068343))) (q (q (w 0x3b42988585132e 0x1c2c08d83d30342 0x266c038864d14f2 0x32435682830dba) (w 0x1bca08dc0570102 0x1d430181450372 0x46c37d80d9075e 0x2641fc834e8343)) (q (w 0x1ab408d86fb0012 0x96204cc0d90192 0x32435681a10ffa 0x101a06cc11b0df6) (w 0x15c0d0811d0132 0x32435682830102 0x2540f3409981b2 0x1ab4145829681b3))))) (q (q (q (q (w 0x183c53c8269051e 0x264038864d0222 0x362040c0570102 0x36636e86ad0cae) (w 0x1462088c0810e35 0x1cc2b7411b80e6 0x68603982b4823b 0x146a000c0730001)) (q (w 0x1cc2d141b980e6 0x236039808c846b 0x1172039c0730d19 0x27a11cc69114c6) (w 0x1742ce409f8012 0x2ce07580b2852f 0x4a074c13f01d1 0x7d41124013820a))) (q (q (w 0x5d620a813b02ea 0xa3c347815b130a 0x1c2c144807100aa 0x6ac17c80ee856b) (w 0x2bc062899b141e 0xa44072868b0c9a 0x1b1c14186dd051e 0xad42ce82fd0512)) (q (w 0x17b215ac70b00e2 0x19345078611084e 0x1a2c05782830dba 0xa0c5ad8489051e) (w 0xa241488351018a 0xd440ea828f0d16 0xbb60d58b868577 0x18a217cc0b104c2)))) (q (q (q (w 0xbe458d4305891e 0x2d6c5958091060a 0xd440ea42f98d16 0x1b72182c2fd07a2) (w 0xbf40e1431183ca 0x1a443f1868e869f 0xc141f9834f00ba 0xd5615b82fd079e)) (q (w 0xf402e82c105f1 0xd3c14482830096 0xa4417e830506aa 0xa3c18c82388583) (w 0xd4418282c1003e 0xb0617e83cf07a2 0xb0401d82fd0ead 0x2418981f885f3))) (q (q (w 0x31414482bb0522 0x88416143058582 0x19dc556840f0e5e 0xbe401d8305003e) (w 0xaec00480c503f2 0x88614882890582 0xc4c00f817b0ced 0x2406281f905f2)) (q (w 0xb0415d82910512 0x17ac30886da82f7 0xcc424681f98c96 0x26d4147868b02f6) (w 0xbe410584010442 0x10406282bb16b6 0xa2414882c1015e 0x1b120bdc28305fa)))))) (q (q (q (q (q (w 0x1c62110c28f078a 0x50215dc2f1065a 0xb4412281d506e2 0x179c30886448283) (w 0xcb434582c18da6 0x31414784010202 0x5042cc80e5015e 0xaec22582910822)) (q (w 0xa0c17e80090662 0x32c526410182f6 0x184424485ec8283 0xad20a0c141015e) (w 0x1a440d5885d007e 0x1b1c326848f0e6e 0x5ec17e83bb0912 0x32c01d80af0202))) (q (q (w 0xa0c200828f0d16 0x2d6c14181010622 0x17b201fc2830196 0x1b74363862d1142) (w 0x1a2c0e38a4d0912 0x12c029805b00ba 0xfc1a782830202 0xadc1648186807f)) (q (w 0x152a0b2c2fd02ca 0x3940b280110f16 0x3140bd82fd0012 0xfe1448101007e) (w 0xf3c008878b0071 0xbf400480e507a2 0xe52080c03f02f6 0x102c01c82c905d2)))) (q (q (q (w 0x61e24486dc82cb 0x109c43b825b0282 0x2d6c3ab853d03aa 0xbf40b283c90696) (w 0xfc148817b0506 0x40401d80c50d16 0x5961e281f88283 0x173410e833116b6)) (q (w 0x7fc1018225085a 0xa0c2868a5d04b6 0x314057868b0522 0xc7c47b83750e9a) (w 0xfc1e480110e82 0xbf40bd82890282 0xe20a0c1010076 0x40401d81410eae))) (q (q (w 0xfe147803f05fa 0x14f442089bf0a1d 0x1d5c10580390696 0x10414280c50516) (w 0xc17e885d007e 0xcb420d410180ba 0x10442258a6d0283 0x17417e885d0082)) (q (w 0x120c24e81be82f7 0x7cc09d813f02be 0x103c2028463155a 0x2bec0e283830626) (w 0x104062810102f6 0xa2c3ab80090006 0xfc02e82fd10ba 0x40602e82fd0386))))) (q (q (q (q (w 0x57e5be8b971669 0x50c1e4837110c5 0x1743ab832f0706 0x314065828505fa) (w 0x13cc113815e82f7 0x57e00c878506e2 0x2df459a81e301ed 0xa411381bf0382)) (q (w 0x35c1bf884f09e6 0x240af87ed07a6 0x3142008041015e 0x35c4944029819e) (w 0x1fba07bc3510fda 0xa606580f70052 0x57e04a87c71189 0xf241a187ef166a))) (q (q (w 0x1d5c014801f0626 0xfc00c89d1058a 0xc02e81010a2a 0x32c5ad80af05fa) (w 0x136a014c285018a 0x3dc25183c9128e 0x14544e8802903aa 0xbf4001805d0202)) (q (w 0x36c4a380148053 0xc543a682e081b7 0x82c01c80db015a 0xbf402e87570052) (w 0xa614280cb0202 0x269c26787c90c89 0xbf44e882c5015b 0x32c1428b5b015e)))) (q (q (q (w 0x64014817b018a 0x1c62014c03f0202 0xcbc05640db890a 0x120c01c8a5d03be) (w 0x259c24e819709de 0xc5429e81bf0bde 0x118c4da842900ce 0xa145ad80290896)) (q (w 0x644e882c50eae 0x2bc17e805d0a2a 0x32c06780c50082 0xa6080803f0006) (w 0x19e3f780951669 0x70a056c4850c55 0xa617e805d0052 0x18ac0f180a10f71))) (q (q (w 0x1d1435586c50c96 0x14c547405d878a 0xee207bc34f00b6 0x38c486862706ee) (w 0xbf41f481090796 0xd3c02d803500a6 0x14c45b80f701fa 0x22da01ac34f00b6)) (q (w 0xdc1e540e387d2 0xbf401a80f701c6 0xd61a7805b00a6 0x1a2c208844b14e5) (w 0xa6c17e86610052 0x2c5a01bc2fd079e 0x1b7c52a40538052 0x1a2c0298021058a))))))))) (q (q (q (q (q (q (q (q (w 0xd41a7804b0052 0x24072803f0032 0xf441e78343006e 0x16c014809105fa) (w 0xdc00480e5069e 0xac41e8402185fa 0xf44da868f05fa 0xdc00480e50042)) (q (w 0x8617e8029069e 0x179c0a680510fa1 0x4fc40483310122 0xb0c0f081f30106) (w 0xd5c47e83eb155a 0x14f418a827115f6 0x112c231872f0822 0x1a2c01f82fd0012))) (q (q (w 0xec02080af0052 0x29cc01080cb019e 0x5e201ac0290d16 0xde01080cb018a) (w 0x31401b832f116d 0x13aa01bc0210196 0x16d4291884313f6 0xd0c47e8644807b)) (q (w 0x102429e803d095a 0x78c325844b08c6 0x2bc014868b091a 0xbf401f86390082) (w 0x18ec06286170076 0x24401080cf0196 0xf601080cb0052 0xa429e81d50471)))) (q (q (q (w 0x14e010803b05fa 0x1aac3a280770c55 0x1234362405b891a 0x1fb41e9805b00ef) (w 0x1a2c02983510416 0x1d5c06780c50052 0xfc01d885d0032 0xbf44da803d006e)) (q (w 0x14e01a80210082 0xd0c0af83c50d55 0x1d5c05780290416 0xf401b831f058a) (w 0xbf401a885d0032 0x16e010803f0076 0x16c348833100b9 0x32c06780c50052))) (q (q (w 0xfc0108053006e 0x1c840f1850280b7 0x82c47e86250d7a 0x2bc04a815f0686) (w 0xb143ab80cf018a 0x14c01e8037063e 0x14f401f885d0032 0xbf402d804108c6)) (q (w 0x8601a80210076 0x276a01ac32d149d 0x8601f80290042 0xa634585cd14e5) (w 0x4bc0108ab915dd 0x129201bc3670042 0x60436e403b845e 0xfe26182a0807b))))) (q (q (q (q (w 0x10611680870319 0x14e04181690b75 0x1b1c0f1818d0f9e 0x104307405b888a) (w 0x176026808c8083 0x1b72046c2fb006d 0x10344f040438086 0x33e533819a818b)) (q (w 0x1ab2071c6630499 0x21c46040f7973a 0x181c09fc2310203 0x78c09f414d83c6) (w 0x210c3c8820682f3 0x9e409984d482f7 0x1b4405f86b48303 0x73c0e68782831b))) (q (q (w 0x70e0ac8606832f 0x1a2c24483310e35 0x73e1978285039b 0x2a3a0efc40d0a89) (w 0xa1c0e788b70bf6 0x4361ad810c839f 0x7e6097812d09b9 0x2d1c2f0810b0c3d)) (q (w 0x80e19781088217 0x8760e7820b9536 0x73c5af82930399 0x8c615e8142839b) (w 0x1d430e4239839a 0x1d4085815880eb 0x73411c80fd039e 0x167203ac1cd065e)))) (q (q (q (w 0x1d410e410b8192 0xd3426384b680eb 0x73602c868a82b3 0x7e20e7c2c9003d) (w 0x84c1ce4137826e 0xb544db41f98736 0x240c25b40038006 0x143412d82068427)) (q (w 0x8761478a52840f 0x8e63bc85b114e9 0xa2e0af84250065 0x1c3a0d0c1a10b3d) (w 0x63444f4293932e 0xec1c442b18da2 0xee2de851f0b0a 0x3215ac7670e01))) (q (q (w 0xa4a006ca7f0532 0x1a0201dc5850076 0x3449b429387a6 0x362b585550a46) (w 0x10dc273876b13f9 0xade04a8b9e8533 0x227215dc0710b39 0x122c3a142c3812a)) (q (w 0x42ba42e18e76 0x1a8c2ec861a8003 0xfdc30d42f987ee 0x5c6131817102f6) (w 0x1d12056c0ad0c59 0x290a17ec74b090a 0x5ea13cc4cd04f2 0x4ec0ee430584c2)))))) (q (q (q (q (q (w 0x171c521830309ae 0x210a0eec46f1396 0x1b84358874f04c6 0x5ee131817a8607) (w 0x78c188c2a91181 0x1a740bc85fe8627 0xc7e19f8a3a8633 0x20c04a800b0b75)) (q (w 0xd563f28720869f 0x6aa1acc2a90fc9 0x2fc3bf83bd1112 0xdfc19284028357) (w 0x774521850f0baa 0x144411825b04c2 0x11bc0d581af0366 0x17fa0d5c0bf0d16))) (q (q (w 0x1af40d586e10562 0xa3c31b85bb068a 0x28619880a08563 0xac41adc28f1009) (w 0xafe15f8ab08563 0xea158c32d0561 0x18d404a85670446 0x16ec35a86cb0d36)) (q (w 0xcc0f186a48077 0x69c29d856d024e 0xd1422784930846 0x88c0d586d28447) (w 0x16ec01d832d068a 0x210201dc2b10c6e 0x1a424d84a7107a 0x27b44ac802f087a)))) (q (q (q (w 0x6ae0a28245093e 0x1a940f1822f1421 0xd8e05f80eb0447 0x16ec196871f0da6) (w 0xac401d83ef0356 0x6ae10f87208077 0x1b4a158c3310bc1 0x1d120d5c32d0356)) (q (w 0xbc41bac6db043e 0xec0d583ee85e3 0x14e02580528357 0x14843bf87610ef2) (w 0x2fc35883030aba 0x18540bd85fe8607 0xdde122802f02f2 0x1acc0f1822f0f9d))) (q (q (w 0xd1405f836302e2 0x1a7411c86e282e3 0xc0c1bb85bb02e2 0xec0d583ef017e) (w 0x224c3668a668077 0x6ae56d8b8082e3 0x75211cc40d0fe6 0x68c34c430387fe)) (q (w 0xc8c0ea875d000e 0x68e19481aa800f 0xafa0d5c28f0471 0x2fc0758133091a) (w 0x96c0b242398d16 0x75426582390a1a 0x1a2c05f83290662 0x6ac07583ef051e))))) (q (q (q (q (w 0x1fac00341658076 0x914168859705d2 0x2b540f58894800f 0x28942cd88d907da) (w 0x6ae003840d12be 0x14b40f5c56309d1 0x8e62dd86a50ef2 0xb8c15fc0950d49)) (q (w 0x1fac18e81bf02ee 0xfb412d83ad02a2 0x60444986f90a12 0x75426582390606) (w 0x16ec1f7832d0652 0x3ac14a81ab000e 0x33a003c03b02ca 0x2417f892f14d6))) (q (q (w 0x10ec3b440cf881a 0x7bc33c801f0596 0x16a412280cf15aa 0x103446389831242) (w 0xbc401d8221019f 0x33e01d8007019e 0x65445c808306a9 0x28d419681d5069a)) (q (w 0x33c003803b07de 0x2cc20081e68077 0x2542c087e482a3 0x1b4c39081658d4a) (w 0xec2dd83ef065a 0x1c02003c0cf000e 0x1e003803b865a 0x25641cf81470531)))) (q (q (q (w 0x28ea067c24513da 0x1e00381818662 0x1c0d5c0410d59 0x88608c83fa837f) (w 0x8e6003872d0d8d 0x3ac14787530481 0x1c2764241817e 0xbc6396870a8533)) (q (w 0x1cb419782410e91 0xbc400382990472 0x6fe0df8239800e 0x14d43bf805d0ec1) (w 0x78c28b836b0b6a 0x2304029820080bb 0x97402e822b0f9e 0x108c0e5803f04be))) (q (q (w 0x16ea01fc1e3017e 0x1d840418169057e 0x8042b1804b0a5a 0x16042f381cb0546) (w 0x19ca029c6bd017e 0x9140b4802f0106 0x17411185ba80bb 0x1c7c0298059129a)) (q (w 0x122434586bd017e 0x1c0411c80eb037e 0x78c0ca831080a7 0x17636586b1017e) (w 0x206ec0dd0489 0x2e41c6801d0746 0x2545498655017a 0x3742dd8345118a))))))) (q (q (q (q (q (q (w 0x158c296854d0f96 0x197421181cb0546 0x2f419785de817b 0x6fc02e869b013a) (w 0x11b204ec23900a6 0x1d845cc83db011e 0x1594296858b005a 0x279c027804d0ac6)) (q (w 0x186c2dd82611142 0x19641fb81cb01ba 0x2fc02e822f0a92 0xba02ec4850912) (w 0x11b205ec2450626 0x162c0168b9907b6 0x1342b18565011e 0x228441281e7009e))) (q (q (w 0x177430d81cb04c2 0x2e5c05f865907ee 0x121402e80bd0b76 0x27419780bf0912) (w 0xb60298239037e 0x3742a686f114fd 0x1c2c0e582a30ac6 0xcbc2f2405d8d46)) (q (w 0x1c3c351822f00ba 0x8e4029802d0d76 0x3ac01e402d800e 0x14e552802c807b) (w 0xb402ec0eb0405 0x79418c402d80a6 0x1b7410586b5031a 0x1c075802d0dc2)))) (q (q (q (w 0xa641478268805b 0x612029c007005a 0x1640018169013e 0xb403686bc8007) (w 0x23e003871a80b3 0x253204ec02d00da 0xc9400f409f80a6 0x72c17386790be2)) (q (w 0x2304151814703c2 0x14b42b1809f16e6 0x1034358834f0ec2 0x16405f802d00a6) (w 0x16f4121409d813a 0x51c29881e1142e 0xd3c5b987790f9e 0x16ec05f840d0d4a))) (q (q (w 0x16404e8ae3013e 0xb4003806d081a 0x1c5be405980a6 0x8bc59a409d80b2) (w 0x16406d808e813f 0x1860308296811f 0x36413185130e95 0x1a2c030807f0b76)) (q (w 0xb4003811101a6 0x27405f805900a6 0xc57c40bd811e 0x1224100868b090a) (w 0x3ac03f894d0096 0x2be41514003817e 0x1d1412d85630442 0x1f940f3852d015a))))) (q (q (q (q (w 0x2543bc8103090a 0xc2dd809f166a 0x2fc04780bd167e 0x14c0038059013a) (w 0x243c03687008007 0xe01680070006 0xc016806d0da5 0x16624286da80a7)) (q (w 0x1c00186dd00a6 0x3ac0368a9a8007 0x95a016c003005a 0x1c083802d04f6) (w 0xb402c40038006 0xe00380030dba 0x192003c1790c1d 0x2bc2c680e5000a))) (q (q (w 0xbec07585f10c22 0xa3c198868b0042 0x10ac3a7826306e6 0x6cc176402d8d96) (w 0x34405883d3119a 0x1af413180eb0c4a 0xcc41604053897a 0x1a2c0298361015e)) (q (w 0x1c8435e8263051e 0x3ac01683290856 0x13b4001802105f6 0x1c8404a8686805b) (w 0xdcc21585bb00a7 0xc35e86a50b02 0x12240694059805a 0x1a1c3d8862480ff)))) (q (q (q (w 0xa6c2dd80951726 0x12243458981006e 0x1c6c352858103c6 0xbec01680590d7a) (w 0x1a4c095402d8006 0x10344da85cd11b2 0xc17d8021005a 0x11c051402d8da6)) (q (w 0x11e20683e3022a 0x21141a889df0189 0x259c0704059881a 0x8c0a183cf01a2) (w 0x8e01082fb07ce 0x4455c832d02e9 0xdc0ad89850ede 0x1a2c03f82fb054e))) (q (q (w 0xb54196898101f6 0xbec1538037064e 0x1b72047c003005a 0x197c196898106d2) (w 0xbec01082a706ce 0xb6001802d011e 0x17e2047c0eb1536 0x41c17d80371302)) (q (w 0x3ac5ad83e9063e 0x276001802d011e 0xbec01b898106d1 0x2d6c1f4831f0dba) (w 0xc016808f01d6 0x8bc067402d813a 0x752047c245005e 0x2760618b1306a6)))))) (q (q (q (q (q (w 0x160204fc3310be1 0x81a05ec02d06b6 0x27458985630f0a 0x1894057854d07e6) (w 0x78c5ca8a1111e6 0x2f404780eb0d4a 0xd6c35e808f0b76 0xb40a2871f0006)) (q (w 0xb41ad894c813b 0x2f402986a4817b 0x1af404785bb013a 0xb41ad81450e3e) (w 0x1d0c242874880a7 0x1c6424282ba811f 0x514029869111b2 0x2a6c0018021005a))) (q (q (w 0x184a029c6d301d6 0x5c204ec26109ee 0x2f61f982950fd6 0xd22067c2d50fd5) (w 0x4bc2d240d9858e 0xfcc49a87ed025a 0xb5c05e40db86ae 0xd6a05ec1c501b6)) (q (w 0x20c0e840db805a 0x2f445c84e90c4a 0x14c00180eb06ae 0x110a05ec6bd01b6) (w 0x24d4366866b019e 0x16ec081862507e6 0x3ac4568295017a 0x1af4001802100a6)))) (q (q (q (w 0x2f606d85810d4a 0x139404184bb0425 0x9141ab839f1172 0x58c1d184e6819f) (w 0x150c1a4814f058e 0x6e408d85770afe 0x2a4c00b80bb016e 0x16ec04a8097118a)) (q (w 0x15343e585bd019e 0x214c2b185670a5a 0x2f4246872104c6 0x1af433486a50b02) (w 0xb41dd84230e32 0xc029871f01b6 0x2ee0168b3480a7 0x14e01680531545))) (q (q (w 0x2a8407583310f05 0x1b4c01680530e32 0xf94139836e80a7 0x149c42340bd87c6) (w 0x14a067c3e7065a 0xa3c34880db865a 0x36c5be40e1805a 0x2be432740fb805a)) (q (w 0x153424281190ac6 0x2e5453f810b015a 0x23c348822f11b2 0x16ec07d8b35012a) (w 0x51406780db15c6 0xb407080030042 0xb428940cf80a6 0x2bea067c053019e))))) (q (q (q (q (w 0x38405d410386ca 0x8bc59f40bb81b6 0x1a1c17e41118cae 0x2ec04a80fb0222) (w 0x51406d8ae30b76 0x36e01680cf01c2 0x2f612280bd0205 0x79c5be80b10159)) (q (w 0xe8c16340ad8802 0x6e432a838d0aee 0xf3409080170686 0x15343e580af1526) (w 0x98c2b181e7012e 0x2df404782fd10a6 0x25408880ad07d2 0xcb405d80bd0b76))) (q (q (w 0xc21180cf01b6 0xe0708053005a 0x1b6c029832d0fd1 0x14c02e8003005a) (w 0x10441478aca8007 0x7aa02ec6a500a7 0x23e059824d0aae 0x20c1a1831b0731)) (q (w 0x14842c780ed0782 0x281c12685bb0aba 0xbbc4178177017e 0x10443cf892101aa) (w 0x6dc05a40bb83c6 0x78c04780bb0e1e 0xbec35e805300ba 0x2b2c417879f02ee)))) (q (q (q (w 0xc20d80030822 0x1cc381851680a7 0xc57f405d817e 0x1402029c05300e7) (w 0x155c2e4824b04da 0x1a92047c5630aca 0x1c7c15a817b051e 0x1a2c35e80530e42)) (q (w 0x2ee0018717091e 0x23c499828f0b01 0x1174233846902ee 0x98c34580bb05f6) (w 0x1af438b8721091e 0x106c02980030822 0x23e19680538006 0x8a05dc0031602))) (q (q (w 0xa3c0d540238bde 0x104445e80230d1e 0x2cf2067c0eb0de6 0x261c05f81791616) (w 0x36c58380ce81b7 0x3ac45e8023083e 0x23c5b586f30822 0x14e05d80530006)) (q (w 0x14e2046c3e90119 0xa3c59e40bb8cea 0x33e3478b01045e 0x164c05f80b107bd) (w 0xb7c11a811d0322 0x155c2de84e3092a 0x158c2b384170612 0x24cc40787a706da)))))))) (q (q (q (q (q (q (w 0x98c3be80cf0b2a 0x23c58084bd130e 0x2832029c00300a6 0xc029808f946a) (w 0x103c44681d480a7 0x35422c801e8163 0x2c40fc83230592 0x8e1908022819f)) (q (w 0x35620c841709f9 0x12ec18b83d309fd 0x7842d284b7081e 0xd5c2ac85c90492) (w 0x3861f7898681b7 0x12ec08640fb8006 0x12c0674103901e 0x132c41940cf8106))) (q (q (w 0x74c5ba81d50266 0x1ac2086c2790b4e 0x10ac38780bf013a 0xa3c593810d0c62) (w 0x2c04170848f0d16 0x2c2a04ec73b0e9e 0x654086cabb065a 0x74c33341118006)) (q (w 0x2cc4b88279016a 0x33c07740b3817e 0x18cc15140b581da 0x2d42968563053e) (w 0x43405881110166 0xc47a805301f6 0x1a9454c86348163 0x14c07d810d0166)))) (q (q (q (w 0x2c42dd800311ea 0x3ac14a80030836 0x2c61968003021a 0x2ce3bd84870fe1) (w 0x7e456489b3039d 0x92c02581e102ee 0x14b42ab80ef0492 0xa7c0f385630106)) (q (w 0x96c11980b28107 0x20e37980830167 0x16ec04a80b303cd 0x2fc11780730106) (w 0x434058841f167a 0xc02980fb013a 0x121c3f3872080e7 0xc03980838e7a))) (q (q (w 0xc215814080e7 0x8c57f409d80e6 0xc075809d0de6 0x1ce001808300e6) (w 0xad435284f70385 0x28e43458263051e 0x3ac00180fb00e6 0xa3c0b287008107)) (q (w 0x3ec0398a390d16 0x20c2dd80eb0006 0xd6204ec32d0107 0x20c1478b3d045e) (w 0x1a2c04e841f1602 0x3ec00180eb1472 0x12c2c6408380e6 0x8bc1e98102813b))))) (q (q (q (q (w 0x37c1388afb15aa 0x2c617d802104aa 0x25d404ec0af0139 0x158c29686a5118a) (w 0x2c42dd85811266 0x20c38f8263051e 0x2c602980fb00e6 0x17a40c980af0c21)) (q (w 0x123c17d83310652 0x20c13180b10d16 0x106c00180fb00e6 0x2bfc058c32d0006) (w 0x2bc06d40b38006 0x27446240b584aa 0x14b405a85bb012e 0x2cf442985630aca))) (q (q (w 0x1bcc58080b3051e 0x98c04180b10d1e 0x14c00180fb00e6 0xc5068a3500a7) (w 0x1ce552805380a6 0x1402041c0eb1555 0x1ca04bc3bf13f2 0x14e02980eb0406)) (q (w 0x11bc07c84d1033d 0x8ac0e482a280e7 0x2c61d8887a813b 0x172059c4850ce1) (w 0x554253405d84ce 0x9141d58976819f 0xb6c00f40db8846 0xbcc1a183510036)))) (q (q (q (w 0x6e41e783cd0aee 0xa14332401b815e 0x93431084ac81df 0x1a2c2e681b10812) (w 0x24c153876e81f7 0x14c42c283890686 0x294c4d8861b1146 0xa0c01786a514a2)) (q (w 0xa14402409381d6 0x40c142867a8207 0x18941328536821b 0x2bc06185411086) (w 0xd0c00e83d1029e 0x156404a88c30716 0x58409085850a5e 0x25d4298851f056e))) (q (q (w 0x7638981e3061e 0xd0c204862f07a1 0x30e17d84ab0952 0x1c7c33584e10039) (w 0x78c18781f70042 0x260401b80c3054e 0x147c15b80fb034e 0x14bc29885590b5e)) (q (w 0xbec0f1842312ea 0x18942ac8afc803b 0xe4073852f0e42 0x2bc01b88c5054e) (w 0x20a42c6869505aa 0x43417d801d0096 0x762dd809303c6 0x7600e80ef0219)))))) (q (q (q (q (w 0x342049c27d0d89 0x244415385ef121a 0x3ac04982fb0d7a 0x3bc36240938042) (w 0x7600e809304fa 0x25640b782850b71 0xa0c00e814513da 0x30e37e85ee8127)) (q (w 0x26041b980dd00dd 0x64c4c680c30256 0x8404982fb05d2 0x40a037c01d048a) (w 0x1bc0e280bd081a 0x77a00ec283003a 0x1d22037c43b088e 0x277425c4007800e))) (q (q (w 0xcc42f240118022 0x2f60d9824c8127 0x1ab422280070d8d 0x1a2c244801d0506) (w 0x30e14189c4800f 0x78c05f813f163d 0x1a2c36287430e12 0x13ec39040ef878a)) (q (w 0x16bc196884313ee 0x1de45ac852f0ab2 0x25401d80bf068a 0x12a42d88ade8077) (w 0x142c2e384bb03b6 0x22cc565840904ea 0x1a2c04a803b08de 0x1c06181e301de)))) (q (q (q (w 0x53438f403b803a 0xec2dd80dd056a 0xfbc00e80070186 0x12241564007800e) (w 0x1b4355403b8d16 0xcb440240c38d4a 0x3be00e80070076 0x156428f81e11505)) (q (w 0x7c29785310cf2 0x1af449087610652 0x1b41a78701056a 0xec06180ef081a) (w 0xa0c34583c5000e 0x342003c285003a 0x1a4417d82a70c4e 0x3ac10782850042))) (w 0x1d800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30830265051093924579459078),(1,1117019714067316767),(3,9150625498189214777375),(5,1058472920454709362),(6,589389831027239135962893374267281216110614),(7,657604719695413264),(8,1017896538175750258),(9,1282428976984032725543442498211747406125645841),(10,9335174030109896605854),(12,14362787926),(13,3813726913821555814923711497695755853889757190),(14,72544072559034238043947039),(15,14228750536),(16,1794187),(17,9335110970919221674142),(18,1058472920454586482),(19,139103322218696),(20,1035952173807517870),(21,1013430877135569050),(22,9150643533478849101855),(23,14564114486),(24,126454440779806),(25,2332739577330310856679650824142879),(26,123707272380463),(27,1058466873409618054),(28,139103053766856),(29,131956026490994),(30,1080969471201648671),(31,11601224276475768768470177866736542921750614166983051638464529),(32,4868318102952823195203302232162335),(33,131954281537600),(34,16108011567),(35,343045836792535510081774765780566616981618),(36,15436873887),(41,136352328269855),(42,16711606407),(43,131952066846832),(44,71032915284526946693070962),(45,326709458124505064582457886336363513774111),(46,36223998337385932362728991461736669190),(48,1080960127635415152),(51,8855491097759551512599),(52,139104395567159),(53,139103052914721),(54,1058472921126355058),(55,596758131850869338048124272754),(56,131956093378672),(57,9335174030111172001937),(58,1761313),(59,128655343173679),(60,284745856257174233466464870422),(61,626472924144758564294723780667),(62,75264155639660753255317672),(63,74962256072953258880270367),(64,131956496031856),(65,1035883993750577183),(66,9335174024612942643314),(70,1058469622188318854),(71,15436611648),(72,95668115750942),(73,132505781616656),(75,7708172374925484602595248007774234),(76,1080987615492989040),(77,136904298930380),(78,11806425149669825126432),(79,136355616063504),(80,1085496164733935631),(81,76171477279255118197964914),(82,1139544861982859464),(83,1121516168412733555),(84,76171514199764863985320051),(85,136903762043084),(86,343044507442738791097651472728267088453654),(88,9298280541962410467443),(89,15704399907),(90,69290776216066026246931066897635442747),(93,594245072801799372982586802216),(94,11584821018158558298127),(96,123709756268701),(98,71032915243979706371031154),(100,8855450546118566215735),(103,1040430481513177223),(104,66499000662538279307149450),(105,614090801749844775826272550943),(106,208915598712892),(107,1810649),(108,465562444443013542663857479683499828068358),(109,1121523315238305934),(110,15503990999),(111,1058466323385147527),(112,15436562490),(113,17833500702891379806879758),(114,8080637785666051260531),(115,121510733349021),(116,8117400657879807271056),(123,8855274924974552252467),(124,1139547611298889960),(127,12214255649),(128,16926990841650492131721241),(132,105563720646689),(133,72543850833281343355224119),(139,1135039063265132763),(146,16711950553),(147,194620672491619),(148,91819019944070),(149,94018043199622),(151,124804368777350),(152,1085496717511073962),(154,95117554827398),(155,9298275986130812846194),(158,9187564043225642967215),(160,16175153382),(161,1843412),(162,15705333875),(168,41875103907943641952497364479131246614),(171,131951999467550),(172,1121514519010885746),(174,160949132097927575430135726094),(175,26297162157928485549760538),(179,57123921881760154756759566),(181,75264524664630714949877934),(185,127006882013353),(191,1085496717980688557),(192,132504036319263),(193,131953878057007),(195,131954280759343),(196,837765199746654346),(198,8043645209524696244251),(199,2332739577330310879197648960995359),(202,136352328237113),(203,8264938578374802260001),(204,1139539913509404845),(205,1058470170803470504),(206,123158188490785),(208,1598832848935682120),(209,9335137998015013798062),(210,71636972226331059042861204),(212,6369444173129812637842476311650351),(220,15089702383366206349318),(225,1761304),(227,1080969473349263407),(230,9731956782),(234,1974484),(235,131954348638238),(236,9298244509318174482601),(238,5132063720829809632165550032658547),(239,71032952232041246404968562),(244,102816485367922),(246,14228750535),(247,100617327632498),(248,72539681540314476992315423),(249,837769598330101906),(250,837768498751094899),(253,98968060395688),(254,9187577556224219463794),(257,123707944321057),(258,94905288935630121780789279),(260,136904768463029),(263,16107962561),(269,75264524660127114651353202),(270,1040450272923729943),(271,55312968343251016309014559),(280,1843405),(283,139104932995265),(285,1121523863517569138),(286,1121528811319795827),(290,15503917271),(296,1139539913039519931),(297,9335174026812368273522),(300,15101231249),(309,131951999377438),(311,139104933028081),(315,284755831075917288663650066470),(317,15704399896),(319,623997044324473749823011897524),(325,10505725098022843752266862011004689251791003705370),(329,66796509210442440751923222),(338,8671010164365583343730),(339,15101305051),(340,123698749366295),(343,75264672184532411711291506),(344,132504036573200),(345,1085496718316478578),(346,1008926175780921371),(347,93695994163116321102151711),(353,284753715345052498620269723679),(358,1121520566324584562),(361,1058472919313989746),(369,27505276271257128777539606),(371,127008761258150),(373,76171477279255116050219122),(380,7018270861774328734662755027959839),(382,138554573144188),(386,299616248522718419313334919194),(387,8783303496237146274366720655712288),(389,75264524660127112369651826),(409,4868318102953192130084776423186457),(412,75264524664630714949877933),(413,16108044312),(414,98967590625448),(416,37783174906860529969782809),(419,2398324453952576544793),(422,118211795902578),(424,120410819158130),(430,120410684416114),(432,986399382491603098),(437,4125806661722910743014263376384913609589063714),(442,5111746634093797832068130436022303),(451,15827824379233628250182),(456,123709890822301),(457,1139544860841803964),(467,103367622207080622914215958),(473,1139547610023633080),(481,9187518998432336453766),(482,1425515),(504,131956831666206),(506,1080992557791911991),(507,123707273224246),(512,1135012671697158205),(518,129208120270962),(519,15705358563),(520,15436898419),(521,136904701567180),(522,136355549880488),(525,15705358560),(526,616562451916671906465533198450),(527,131956832157786),(528,6490995069910590485377454237941792),(533,139104396075227),(545,123157383315624),(546,8855419042361449373723),(548,9335174029561080512725),(550,1117024664621220008),(552,1139547611097555148),(555,1139539913509339336),(557,1121520015696437393),(560,1139544860908757149),(562,129207784546474),(568,8338910223695174844530),(571,1121528813870227632),(572,1058458625931321514),(575,9335174029561348718773),(576,9298244509318241452204),(577,1135039063399170220),(587,940931148534666677368243314720),(588,1035907086716248113),(593,9298280541963484373107),(595,98967590600871),(600,1121528813870096557),(603,134154512908402),(608,13724918087124272185396),(610,139104933027954),(611,136905641074802),(620,8855446083206707806350),(621,76171514199764863649734771),(632,9335174025161289031864),(634,1121523865665241272),(635,2398346975798534291481),(641,37781108803955435071840278),(642,1531950),(643,14362001441),(649,139103926231154),(654,15089887040847405711394),(655,3449143),(656,3514655),(657,3547451),(658,8671010164367127068786),(662,3383583),(671,1139547609419415666),(674,8560329705972183711912),(675,9187564043226246914162),(678,3383607),(682,3547447),(683,3383611),(684,3416379),(685,1974477),(687,139103657795805),(693,3547457),(696,1058466873409683661),(697,1121528814138777714),(700,1044962122311000233),(701,9187523502581048852648),(702,1116998266677551168),(704,1117015865776586809),(706,3449175),(707,3514711),(709,3383643),(710,129207314366606),(714,309521584070535900715809177632),(717,129207784300683),(718,1080944184179867760),(720,1013430327044579443),(725,37782326473739374294351901),(726,3383667),(727,3416435),(733,14362820694),(736,132506185105441),(737,136905372786903),(740,3416445),(741,9187564043223227007144),(742,1058470171944370350),(744,3039553),(747,842271545871089778),(749,581898015011903361951812608114),(753,284752808613717738307371589657),(759,129207314882764),(772,1080963973643952151),(780,981902925864427635),(782,123709554950301),(785,86446239585456102966550550),(787,136904298733725),(794,792358098593123057195991621664),(795,1139543212648358103),(800,9335156015162772258989),(813,8671010155020405497970),(823,1666466567536140370),(828,124259109585010),(831,136904701649111),(833,9335065929973333475361),(835,309519768837001462063827255318),(837,1425454),(839,16108011694),(840,16108044462),(842,129207314751630),(855,2398324453952106733582),(868,2398324455051618361358),(889,16108044518),(891,950361788171845811),(894,15772262570),(902,16107962415),(924,9187564043225508806832),(931,13758939278),(944,10551947470165694996502),(945,6420237140058287759494),(948,1058473471284658290),(950,1121530463808970968),(951,129207382008018),(953,1053900591283511351),(956,86441553801713007995387935),(961,1008911880251637793),(963,11437526296992653131814),(964,11806479192865622130736),(969,1139547609687761010),(974,1139547609016713330),(976,19647258394216945615552526),(982,2580767),(989,2629943),(990,1445686270402805782),(991,777500097263769101223275757627),(993,1292563883072208918),(997,3383639),(999,26296202859679909463449626),(1000,16624574865262352122691598),(1003,18136064257745605194104854),(1004,1139547610090455154),(1005,126453501255696),(1007,3416411),(1010,309512515282083774287235506198),(1015,131957100101662),(1021,1058470171004756141),(1023,16108044391),(1025,15705309231),(1026,15705309358),(1027,1139539913106604205),(1028,138554573168812),(1032,1008926173767884827),(1035,1139547610090717298),(1036,9298275992726473170974),(1037,9150639008432972570679),(1038,1139544861915750605),(1039,13651153631026661179442),(1040,136343804387383),(1044,129207314727054),(1048,5821678020403071053908916688052250),(1050,7084369466306188484638),(1053,9298280537014675341427),(1056,139104060407989),(1058,1017933926604423282),(1060,139104597278893),(1063,9298280537015010918515),(1065,96718677800160054364004384),(1069,1121511768218574962),(1071,10603585566),(1081,19647073926779507122053142),(1085,9298280541962477576307),(1098,1139534962686836850),(1099,9187564043225643262066),(1101,136905573990569),(1107,15503794342),(1118,139103993348301),(1121,26599578134303431016497166),(1122,10551929453568162258970),(1125,1139547609688113266),(1127,9335174030110903435433),(1128,1058466873409265803),(1129,1085496717980950733),(1130,1058472916629209118),(1132,127008761045127),(1137,86867257516055),(1139,42041297796418856933272514776873041942),(1143,1121523315976364201),(1145,11437373169657520209951),(1147,8117553798412569755763),(1149,849303339624973870246088081440),(1154,1139534963089514610),(1156,2398346971400487747601),(1159,131957100593242),(1166,284754017687187866718277197846),(1168,132506923581645),(1170,136904701657289),(1173,986399381619105906),(1176,123159866687699),(1179,11806479192865622065184),(1180,9187564043226314375342),(1181,1139547610493149365),(1182,1121523315305275561),(1184,7084346957107501006992),(1185,544759813427198308464242081834),(1194,124259378307186),(1200,554655170651143626399246663705),(1201,8670987639222433071242),(1202,981890277923299383),(1204,129207314342035),(1205,75264524669136513131020501),(1210,10551929453568162258958),(1216,127007150432391),(1219,131956831895610),(1221,131957100380224),(1223,8707921672960638042284),(1225,623997044324487282064853745838),(1226,1121530463137489065),(1227,12618090910408166268950),(1235,117659959279639),(1237,1116979574979878942),(1241,139103993176234),(1244,37782289463144991374442527),(1248,837705268711596087),(1250,16174727222),(1251,5111736738430579021288643240517664),(1252,8523413684433464967302),(1254,12214730806),(1259,128655745876015),(1274,1053941280395296874),(1275,111829918476942290041921591),(1278,11437499272096421175334),(1281,127008760782983),(1283,284753715308100463677694885914),(1284,1121528813870399654),(1286,131956831944768),(1290,1139547610493157490),(1293,1139539913509134509),(1294,1139539913509036205),(1295,7969961829223347151006),(1297,16108011679),(1302,1121528814205984944),(1303,16174530590),(1308,569518310358178036727345963040),(1310,1139547610761887925),(1313,1139544862318485692),(1314,126456051449903),(1316,1121523315976298665),(1318,131951998918686),(1319,131953609588783),(1322,128655074705455),(1325,9298240006262598221958),(1326,76473561092630749182853276),(1328,9187537021625127215218),(1329,131956630470770),(1331,124806650757288),(1335,75263934283211826116313222),(1337,15705358383),(1338,916113412467674390415538610231),(1343,11437499272096421175318),(1344,1121521114201645228),(1347,12885426223),(1348,75264524642109965081100456),(1351,123155906691105),(1354,1121528813870317752),(1357,123158188507169),(1358,11806208974138932191257),(1361,16108044512),(1363,2398328957001978265617),(1365,1035914782559445025),(1370,15436873775),(1372,129207382007955),(1374,8560329705972183736494),(1376,1080962878159519856),(1377,111829881506892948957519927),(1378,9298244509318241558704),(1379,1121530463808970936),(1380,1139528917520367730),(1382,792727004046802990),(1384,1008893188419747873),(1388,3579439765654531617179110517549393493321203744),(1390,9298140900131283918875),(1391,708167595791243854139286085654),(1392,71032472414028946530689139),(1397,1058470170803527819),(1402,38386042735230309766337391595998986354),(1404,8633940996796946661425),(1407,16108011744),(1409,981871590654828571),(1422,138553901154351),(1423,15703859224),(1426,1499182),(1428,1425511),(1429,126456722620463),(1430,1302574),(1431,37222846517228019213326998165016182928),(1434,131957100298294),(1438,131956831862838),(1441,1053900590612209687),(1446,1080943082922844193),(1453,105563720744993),(1455,123158188392481),(1460,11879669806),(1461,138554573111420),(1463,1008911880251736097),(1470,131957100331066),(1472,1139543212648104124),(1478,9187564045425672847533),(1485,1139547609688113333),(1488,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x30e16e81a1024d 0x1d2c077c3b30285 0x2543e78503044e 0x37431385bb0c5a) (w 0x1ab422286c701ee 0x1c141868b0912 0x76142820f003a 0x128c2f784db0edd)) (q (w 0xa144c940f78ab6 0x3ee11b8283028a 0x12fc126805d048d 0x6c40a581490e22) (w 0xadc56184a90242 0x16bc28f86a503c6 0x2b7c29785310ab2 0x3ac14185bb134e))) (q (q (w 0x170c35e8331046e 0x3dc34585450812 0xa0c07d8285065a 0x7411e8439046e) (w 0x1734348401d800e 0x7401d828514c6 0x151c4fa405d850a 0xf14185871903b2)) (q (w 0x10e411d82370506 0x1c02e801d050a 0x17b4082860e800f 0x1c244871b065e) (w 0xf742d5401d8d16 0x1c2c316874b068a 0x39c1958a8e80bb 0x76142801c81f7)))) (q (q (q (w 0x2bc02881b10fa1 0xd842f384bd1286 0x2b4438f872101ce 0xca421580f70662) (w 0x141c04a80eb05f6 0xa0c07f81e300ea 0x7400388050d16 0x156405e80f281cf)) (q (w 0x2f62a9854f0a42 0x6c40da81670555 0x2f453f82b7044e 0x1d4283809501fa) (w 0xad414180ff03c6 0x1c00e868b03b6 0x3ac54740e781ce 0x1af414280e7000e))) (q (q (w 0x6c40da80e281cf 0x3ae196801c81c7 0x103403740e781ce 0x164469801e80df) (w 0x1bc15a80f3881a 0xa0c00e80e7100a 0x2f407182168207 0x7c33c81e10206)) (q (w 0x141c07f80951242 0x1bc206868b00ea 0x39c00e8007100a 0x3ac35e82850506) (w 0x1c142868e800f 0x7c2ed82d8803b 0x2ca2037c6951052 0x1e0038717050a))))) (q (q (q (q (w 0x1e003832d0039 0xc04072401d83ae 0x72004c0090196 0x29c06d401d850e) (w 0x32e46c859c817b 0x38e3ec86f7102d 0xa9c17d802101a1 0x3960be868a81a3)) (q (w 0x1d8a032c1a700c9 0x69c0c440e7834e 0x40e0d3829481d7 0x1a2a082c1bb0d15) (w 0x18c345410d837a 0x4460d3869080c7 0x86a08ac7fb0d15 0x69c2a24119834e))) (q (q (w 0x4760d389388237 0x2722090c1a712c5 0x69c5444127834e 0x4ce0d3898e825b) (w 0x173209fca610d15 0x69c5704149834e 0x5360d381a28297 0x25020a7ca490d15)) (q (w 0x2874345415b834e 0x58e2cd868a82c3 0x5aa0b2c5790d15 0x69c57a4167834e) (w 0x5ae0d38abc82d3 0x1a2a06fc0df0d15 0x2364345413d827a 0x2460d3809082e3)))) (q (q (q (w 0xa20bac1a70a49 0x65c3454029834e 0x5ee0d381de82f3 0xea0bec21d0d15) (w 0x184345403b834e 0x6160d381dc80c3 0x1a2a050c1a70141 0x260434540cb8196)) (q (w 0x64603a85068313 0x19120c9c81913ed 0x1032003c287000e 0x1f5a0cbc4091586) (w 0xcb4003419f828e 0x14c3224007803a 0x1c506401d800e 0x126024801c8343))) (q (q (w 0x19320d1c32d04d5 0x68c02441a7865a 0x2cb400380530c92 0x68c19680448347) (w 0x41423340498092 0x7c05382fb0d2a 0x104445e80ab0892 0x68e0038102814f)) (q (w 0x20c20d5cb2d0c75 0xfc420f8779017e 0x261c57f855f0046 0x29c596820d0032) (w 0xcd408440238092 0x2cb4053c6830136 0x2bfc02480070046 0x26c2af88ca8047)))))) (q (q (q (q (q (w 0x12401184c5103a 0x1cf2011c04515fe 0x1042ac8487040a 0x78c01180ed0a5e) (w 0xfc4154841f017e 0x2bfc2088023022e 0x10659689870342 0x2bfc0d0c0070405)) (q (w 0x1872020cb2d0082 0x102089c113024a 0xc840374041808a 0x1e842b2804b016a) (w 0x50a037c2630542 0x204030812f0bb6 0x45c154806f0932 0x261c57f832f0042))) (q (q (w 0x1040ab8007141a 0x2ea037c02316d6 0x16dc26084fd092e 0xf641ea818b0a3a) (w 0x158c04b80d5126e 0x48c0bb87df0b92 0x14bc296822b0452 0xaa43b087e505c6)) (q (w 0x98c037841f017e 0x261c506815716d6 0x12426f844f000e 0x40c57f80410046) (w 0x8e511820d000e 0x80a020c0071535 0x8c57f8045165a 0x22f42284023800e)))) (q (q (q (w 0x21ec4b5801e80df 0x1bc17d85ef08ba 0x25a41cb40818822 0x37c1a584670256) (w 0x40204bc02105f6 0x2b7430a80b5845a 0x2ee00386e30ca6 0x1b4a06ac3410c0d)) (q (w 0x191406a80df800e 0x2ac00f80970176 0x1af40f1806f0162 0x104402480230646) (w 0x2b741a2828a812f 0x78c329873d0e22 0x2ee1a086048163 0x3563bc87ad0409))) (q (q (w 0x35430240bb8176 0x19140f180ba8203 0x6404080b10da6 0x8340038323012e) (w 0x8c208806f089e 0x1b62040c6bd0092 0x2042478029138e 0x104403780070d7a)) (q (w 0x2ad459680490046 0xad44b086068053 0x15cc39086bd0c8a 0xc8c2288007165a) (w 0x2ad402480230052 0x1c2e080228053 0x25448e40298052 0x1b62024c63d0da2))))) (q (q (q (q (w 0x2c74040c48f1472 0x8c1968028812f 0xa612d8a428047 0x22e116808b0d0d) (w 0x2c614f87bb11e5 0x191205dc0950a05 0x2cb40038023005a 0x48c06e80228247)) (q (w 0xbec0c4808c824b 0x26ac4d388e6811b 0x4ae328801907fa 0x194c0c985d110a5) (w 0x23432183450256 0x236328820d0032 0x34458183050c2d 0x20d431d863d011a))) (q (q (w 0x1c011802d0ca2 0x23610681250246 0x232091c2a7006d 0x3ec55c408d965a) (w 0x1c54d808c81f7 0x2cb404680070406 0x49656c8594811b 0x232095c1830119)) (q (w 0x2320abc007030e 0x12243a4418b8e1a 0x23ec1d3870a8327 0xe7c060860f0c12) (w 0x1e2060c3fd1742 0x834060862d0c12 0x108203cc489045e 0x6403c874b024a)))) (q (q (q (w 0x834117848901ba 0x8c016808d149a 0x62c09581e3000e 0x1e6046819302ae) (w 0x1e22060c32f1699 0x15ac2aa85230352 0x10240a4412584c6 0x62c24480c08257)) (q (w 0x1e60ab8079011a 0x30603c832d01bd 0x6c425d8029048d 0x155c2d687870952) (w 0x78c31a85630a9a 0x3040a684090e3e 0xa604680790d7a 0x9141cf85950e41))) (q (q (w 0x16d440f4157845e 0x16543438125070a 0x8bc0ab80190e42 0x2340f18023041a) (w 0x17e02f814a82af 0x1af401481570e3d 0xa603c832d0182 0x93412d81851021)) (q (w 0x9dc0d681b1053a 0x1604215870103c6 0x65c2da856b0a46 0x1024369842b0e02) (w 0x1af40c8808d029a 0x8c00380790052 0x4ac38040c1841a 0x4942da8a750952))))))) (q (q (q (q (q (q (w 0x6441178721097a 0x1af406086d303c6 0x1c7c0038029011a 0x2352014c079065a) (w 0x8c003802d165a 0xa940b440798052 0x9620680250016 0xae409d844d02f5)) (q (w 0x314238835f03e6 0x103424480570292 0x1c01688d5004a 0x1e4206814d011b) (w 0x1e610680230052 0x2354106808d1659 0x1c011802d0052 0x4ec0f982ea811b))) (q (q (w 0x28c21d835d0236 0x2cb4206805901e6 0x306003802d11aa 0x155c12381b10421) (w 0x19e42b181e10a9a 0x1c840ea826310a6 0x103406f822f0d7a 0x1c01688d5165a)) (q (w 0x1e40118029011a 0x10543b440c58e3e 0x7c17382cf02aa 0x2344090813705ee) (w 0x304051835d008e 0x94062806d00b2 0xb446a8079165a 0x834011840d000e)))) (q (q (q (w 0x1c2e040258052 0x2360468025018b 0x234409083c70055 0x304051835d008e) (w 0x2cb4046806d00b2 0x9407e807500f2 0xb401488d5081a 0x96011820d000e)) (q (w 0x7a014c09d06d5 0x434219402b8596 0xe421f82cb0d2a 0x40c17d8189006e) (w 0x1c10680250046 0xad405a8606805b 0x1af40f180070da6 0xb6322802d008f))) (q (q (w 0x122402b805f0b39 0x5b427840098012 0x15e2208431085e 0xb6016870d1659) (w 0x10e4237826f01f1 0xb60118025005a 0x134c0ce806b08c1 0x17e45e805680b3)) (q (w 0x17c221806b0331 0xb4011802500b2 0x245964059800e 0x1c01680751536) (w 0x17e01986448013 0x1c041a28489165a 0x78c02c84090012 0x64422786bd0e36))))) (q (q (q (q (w 0x1cc5af4009805a 0x1c01680090872 0x10d2004c023004a 0xb6253819b0636) (w 0x13bc02cc43f004d 0x15c01684d31736 0x53c19e402d8136 0xfe423281331082)) (q (w 0x46a016c02d08ea 0x4e40b0819900b2 0x11d404d4057805a 0x7a02ccb9b1082) (w 0x226c0b684d1114e 0x1ae220809b09ea 0xfe4013809b00f9 0x22039ca6700b2))) (q (q (w 0x8c4011802500d6 0x9402b80730012 0x24003820d0046 0x2124320857a80af) (w 0x26c0348139000e 0x834012800900ae 0x1ac193802680d7 0xc34403406b8012)) (q (w 0x2402b806b07f2 0x15e13182468013 0x9407b8009022d 0x118a035c0230012) (w 0x1ce01082fb01d6 0x213a03ac0fb16dd 0x41401b88290852 0xbec2f784630312)))) (q (q (q (w 0x94004806b0906 0x2424180730046 0x136c05483c880d7 0x2407b806a80f3) (w 0x1362035c023004a 0xc940c48037020a 0x8c03582f708c6 0x202403980091012)) (q (w 0xe3c0b940738012 0x2da40ad857111ee 0x11dc19b84a300f2 0xaf417b80730262) (w 0x8c012800700d6 0x63c388406b8012 0x35438040738ca6 0x113c36980730c8a))) (q (q (w 0x10240f1820d0032 0x281c05f864480f3 0x117c204805e80fb 0x1c041a2807d02ee) (w 0x1af459681e3089e 0x83400c806b05de 0x18f4291805680bf 0xd140cb80330b6a)) (q (w 0x78c59680730e02 0x118c20481770d7a 0x104c00c805f08ba 0x94227820d000e) (w 0x24241806b0046 0x2f408286fc80af 0x1e4404845c80bf 0x94011800700be)))))) (q (q (q (q (q (w 0x1ac02b86bd05ea 0xc945af8b2d0012 0x193202bc057000e 0x1b743a5870b1372) (w 0x1c0c1805f8912 0x15e386805680d7 0x1c84369808b0c0d 0x1c2e186bd0032)) (q (w 0x9402b8009041a 0x1c02b85c10046 0x140400685ce80af 0x1c843228263012a) (w 0xf4c06f86bd0e26 0x104c59680370032 0x118c23c818908d2 0x8c227820d05f6))) (q (q (w 0x15c0728009004a 0x2cb40238644801b 0x1c02006c70d001a 0x24dc2b185ad1586) (w 0x102435e80df0e42 0x170c19c81c10032 0x3407b8473171a 0x240118025041a)) (q (w 0x1d409a400d80ae 0xbec0108189165a 0x8c00380f70e1a 0x3402b8009004a) (w 0xad40cf8acc808f 0x5e432281cd012a 0x3940c880070f06 0x1c841318b2d0d7a)))) (q (q (q (w 0x2406f86bd03c6 0x11e023800d00ae 0x1c02385c10e19 0x40c0c4400d801a) (w 0xf3c203803701ea 0x168417d809b054e 0x1ad2023c67f000e 0x202bc0071382)) (q (w 0x1f2c076838d0172 0x5c02685630a5a 0xd1c1d286af0546 0x177c2fe81cb0026) (w 0x25402b815108b6 0x1afc32e83270846 0xd1400480070d6a 0x19fc00c80470d76))) (q (q (w 0x8340118025001a 0x57a000c6c70356 0xcc1ea83d90186 0x1241a282c3031a) (w 0x1b5437186d10c7a 0x24211844f000e 0x34023867f0032 0x78c1068023004a)) (q (w 0xfc19785f28027 0x1cc43a587110ca6 0x2426f844f0cfa 0x8c012800d008e) (w 0x5e0008013041a 0x5c04581010bed 0x11c33f80190026 0x8340118025001a))))) (q (q (q (q (w 0x6596800103c6 0x1c02f40138306 0x9400680470012 0x4c000820d0046) (w 0x44c244805c802f 0x400981e3002e 0x11c33f80190012 0x8340118025001a)) (q (w 0x18b408785ec8003 0x2cb40898489065e 0x1c00081a10086 0x341968025001a) (w 0x107408a801e8003 0x296c008800b059a 0x45c09f817102c6 0x94c386840d124a))) (q (q (w 0x41068023004a 0x2408b806c8013 0x8c012840d04a6 0x7b2004c001041a) (w 0x7f43b48921098e 0x420680090872 0x61068023004a 0x1c4c540098de6)) (q (w 0x2cb43f7400b8002 0x400480070006 0x1fbc364833a8007 0x249406d804b00c6) (w 0x158c014400d828a 0x153412e825f0b5e 0x78c47980b10a9e 0x121439286710ee6)))) (q (q (q (w 0x6426f84f90846 0x2df40f18003001a 0x1fbc10680090016 0x2cb438d80118002) (w 0x16c11380ee8027 0x32408580610042 0x5140b887ef0022 0x4c00080090006)) (q (w 0x29c5514011965a 0x2cb400387ef00a6 0x32a008c0010022 0x243c13d802100e2) (w 0x341a0801901aa 0x51410687ef00a6 0x78c00882fd0012 0x1c000898b16fa))) (q (q (w 0x80c5514009965a 0x24596800d800e 0x2600081110002 0x1f6407181ff08fd) (w 0x460048001041a 0x4e16887470825 0x2a8a00bc00116f9 0xd440a1401f8002)) (q (w 0x26c18a80a48047 0x13142078085076a 0x2400080030022 0xe9406c4011803e) (w 0x6e400d85770afe 0x2dc027890f0f96 0x13dc3d087e50ac6 0x2be42f5822d153a)))))))) (q (q (q (q (q (q (q (w 0x1ffc24280b30c1a 0xf3200dc2fd04c6 0xccc27b80af0046 0xcbc1c8801b0c1e) (w 0xbf41318327000e 0x1bcc33f801900ce 0x4400187ef041a 0x2400b801f0016)) (q (w 0xfd405640098002 0x19fc00c80670012 0x83400387ef0de6 0x4008800b003e) (w 0x40888b2d0006 0x4445968001001a 0x2619680038002 0xc1968b2d0039))) (q (q (w 0x36246864a8017 0xcb400580011005 0x2ac39c400b8006 0x5ac23d88cf02da) (w 0x10e42188167025a 0x27f41138ac68023 0x10c42e5814709a6 0x10e40348145029e)) (q (w 0x6e000841a802f 0x178c2a983870c09 0x2ac00c86bd002e 0xe4c06b8a3d08f6) (w 0x2b1c1cf82e5044e 0x172c26982090eda 0x442178165058a 0x1a4000820d028a)))) (q (q (q (w 0x5e001800b0872 0x5c50a807b0d79 0x4106801b0872 0x26004800b0006) (w 0x5e00180010281 0x28b42408ac50349 0x1db409e883b0702 0x23141c580af073e)) (q (w 0xadc2a985210b0e 0xb145048147012a 0x191421c8145085e 0x128c2e180190d7a) (w 0xc00480170016 0x17d200dc20d0002 0x1c8404586450176 0x2400d86bd03c6))) (q (q (w 0xc00585c30032 0x6e06f820d002e 0x7609781291411 0x9fc11f8139165d) (w 0x24001820d01d2 0x1c08f800b002e 0x1efc3118644803f 0xa7c2b1852d0aae)) (q (w 0x89c00f84010d7a 0xdf41b88ac711c6 0x75444b84c706f2 0x6406f801b0646) (w 0x83400385c30662 0x5c001800b0012 0x3140014009965a 0xcb400088030012))))) (q (q (q (q (w 0x2c9459e80018006 0x2e6c0be82928007 0x2e00086a48013 0x2c9407f4017964a) (w 0x297426881428037 0x1a6c58180270012 0x18e4029802f064e 0x1b43518345000e)) (q (w 0x3742dd83f701a2 0x2600080170006 0xf742c8858b060d 0xbc00486b305f2) (w 0x344029806d0d46 0x1a6c003869d0c72 0x3742dd83f70c36 0x2cb400080170006))) (q (q (w 0x6c5928001166a 0xcb400540038002 0x114001cb250006 0xc0008a4e8013) (w 0xc24481a6802f 0x14c322800700a6 0x1224001401b800e 0x5e1488016803f)) (q (w 0x8e00582910035 0x401180350005 0xa000c01b0522 0xcac032401b8346) (w 0xbec01b80390d2a 0xf0c07340238042 0x104c05e82f51366 0x7c38d40238046)))) (q (q (q (w 0x24f45378224804b 0xb45408ac102a6 0x16740fa82ff100e 0x9c02c801f0132) (w 0x24193801b00aa 0x48a00fc0250002 0x400d805505f6 0xc00f806a804f)) (q (w 0x9c0368025004e 0x2a6c004c0250012 0x2600481a1000e 0x7ec29f80d70f25) (w 0x26543ce885b0432 0x24088401f898a 0x2c7400140098006 0x4208800900de))) (q (q (w 0x1c0a480e10102 0xc53984110006 0x9e2ad8450804b 0x11f4258826f0a21) (w 0x51450488ef094e 0x5449d80d7004e 0x1dc00140298872 0xa407b8802805b)) (q (w 0x6c0048003004a 0x24a017c0070002 0x98c30280891212 0x1af43698721043e) (w 0x9401485c30b76 0x400d80090006 0x1c22012c02f000e 0xa6016848d06ea)))))) (q (q (q (q (q (w 0xb600080270011 0xb4207895503a9 0x240008007002a 0x242b98000805b) (w 0xbc04b80e0805f 0x940168003000e 0xb45398002805b 0xbe1598118805b)) (q (w 0xd7425b84c703a9 0x154010801d03de 0x54498801e803b 0x7400380290b86) (w 0xc012802f0036 0x19140048001005a 0x104000c009065a 0x5c000c0010342))) (q (q (w 0x2a541578ac68007 0x4148800a800f 0x419680028003 0x2001c2810003) (w 0x175c000400983d2 0x5606680008017 0x200bc0c70001 0x1414000401b8512)) (q (w 0x7e1468000803b 0x2012c24f0001 0x24ac000402984a2 0xce4828000805b) (w 0x201acaeb0001 0x5fc00040379436 0xe6022801c8003 0x3c201fc6af0c15)))) (q (q (q (w 0x182a020c0870f86 0x20c36c4043868e 0x10c0da803e808b 0xc36c8649003a) (w 0x182c1168040807f 0xfc00e81ad035e 0x123c00186d90c92 0xfe00e8a45003a)) (q (w 0xc400e848f0089 0xc601f8003003a 0x8b435781ad0429 0xd1c306403f810e) (w 0x12340da81af0db6 0x72020c003003a 0x2d0c0ae40438222 0xc24686db1036))) (q (q (w 0x7402080430022 0x7400681450062 0x72006c01d14aa 0x217c00e40118912) (w 0x8c01486188083 0x4e00e80130826 0x8e00181870039 0xfc3074029804e)) (q (w 0x14c428f8489007f 0x10e00c801d12ea 0x12240da81af03e1 0x4c01380290086) (w 0x104018800d003a 0x37400186d28027 0x7431b807f0062 0x4c0208031001a))))) (q (q (q (q (w 0x230c02882b08053 0x10ac36883450afa 0x34001801d0046 0xa400c80950026) (w 0x1fc00e40238082 0x10e01180410026 0x158c31a832d0e3d 0x18d2022c9750a5a)) (q (w 0x6d404f822f0f7a 0x8c021804500a2 0x4c0148019012a 0x36006801d0082) (w 0x2732009c0110d59 0x71a006c00d0022 0x104c30786af064a 0xfa008c6dd003a))) (q (q (w 0x644ba85310a3e 0x122436e80d30022 0x7c436e4011803a 0x7424481b5035e) (w 0x4600180310022 0x20840ae80870385 0x7406e85c30da6 0x1db2011c0310022)) (q (w 0x265c1cf811d0cde 0x25940ae4029868a 0x7407b80290da2 0x161429785af012a) (w 0x572014c9750a62 0x7419686d30b02 0x8c00c8029012a 0x36018800d0022)))) (q (q (q (w 0x1b4c1a383310ba5 0x1440da81af065a 0x36008801d001a 0xb541988015001d) (w 0x3e01088290b1a 0x72006c0030019 0x4419680159006 0x293400e400d801a)) (q (w 0x28ba00cc00d0023 0x4c006c019001a 0x3600d800d138a 0x32009c2ff0069) (w 0x122401e40199536 0x8e001800d003a 0xc01181810019 0xcfc08440118022))) (q (q (w 0xc00680190022 0x211412c400d803e 0x10345ad8109002e 0x49a008c00d00da) (w 0x115c16582e7019e 0x103444a8679006e 0x5e006801b003a 0x2c0fd82d50cb5)) (q (w 0x5c0198013006e 0xe400bc00d081a 0x2e040128ac88033 0x8e006832903aa) (w 0x191455383310fb5 0xcb40ca89a71656 0x5c00c8023004e 0x7200bc01b003a))))))) (q (q (q (q (w 0x5c00a401993ae 0x5600b800d0a26 0x44400bc40d022d 0x8e0068015003a) (w 0x34011803b0039 0x123419885ea8047 0x170c0038227154e 0x3400e802f0652)) (q (w 0x269c00c832d0122 0x74011802f0b86 0xe4003c00d0036 0x8e003808e8033) (w 0xd340ac83ab143d 0x64006801b03aa 0x6bc0da88728033 0x182c116802582ba))) (q (q (w 0x74048801d091e 0x2914006801b134e 0x7400380230032 0x2a1c00e40078036) (w 0xb450181368033 0x103400b82fb001e 0xaa007c021001a 0x7400581270cf2)) (q (w 0x7ea005c00d0036 0x1da4169800902de 0x2c00282d508e2 0x572000c0011242) (w 0x183435580a1010e 0x1234006801b02ea 0x943554005803a 0x2004c48d0c1a)))) (q (q (q (w 0x24206800f0026 0x34c00289a7154e 0x65400a801d0912 0x3400c801b000e) (w 0x6006801d0122 0x1aa430580870049 0x640ca801d091e 0x10400d80070002)) (q (w 0x7400889d68003 0x7459580011536 0x740088b1e800b 0x400281071536) (w 0x1c2478aaa800f 0x2440028001003a 0xc00f800d003a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h76 h95 h97 h103 h104
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),Z2375,(R Z3926 u76 76)⟩,⟨Z492,(R u127 (R u95 Z1583 95) 127),Z2804,Z4018⟩,⟨Z779,Z1898,(R (R Z3201 u61 61) u64 64),(R Z4124 u48 48)⟩,⟨Z1059,(R u98 Z2163 98),Z3716,Z1059⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1379 95),(R u98 (R u82 Z2587 82) 98),Z3950⟩,⟨(R Z560 u76 76),(R (R Z1630 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z4039⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R u103 Z2039 103) 104),Z3337,(R Z4140 u48 48)⟩,⟨(R u82 Z1119 82),Z2227,Z3813,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1443 u76 76),Z2682,Z3970⟩,⟨Z648,(R u98 Z1742 98),Z2989,Z4058⟩,⟨(R u82 Z912 82),(R u104 Z2063 104),Z3500,Z4159⟩,⟨Z1182,(R (R Z2302 u47 47) u61 61),Z3864,Z1182⟩⟩,⟨⟨(R u103 Z345 103),Z1503,(R Z2749 u119 119),Z3991⟩,⟨Z700,(R u34 Z1815 34),Z3087,Z4077⟩,⟨(R u18 Z972 18),(R Z2114 u97 97),Z3613,(R u18 Z972 18)⟩,⟨Z1235,(R Z2355 u48 48),Z3903,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),Z2488,(R Z3933 u76 76)⟩,⟨Z519,(R u127 (R u95 Z1592 95) 127),(R u63 (R u55 Z2815 55) 63),Z4024⟩,⟨Z785,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),Z4128⟩,⟨Z1070,(R (R Z2193 u47 47) u59 59),Z3724,Z1070⟩⟩,⟨⟨(R u65 Z130 65),Z1395,Z2623,Z3955⟩,⟨Z584,Z1643,(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u103 Z2043 103) 104),Z3439,Z4145⟩,⟨Z1130,Z2250,Z3823,Z1130⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1470 u31 31) u61 61),Z2696,Z3975⟩,⟨Z657,(R u103 Z1777 103),Z2995,Z4062⟩,⟨Z922,Z2089,Z3525,Z4163⟩,⟨Z1200,(R (R Z2323 u111 111) u125 125),Z3874,Z1200⟩⟩,⟨⟨(R u1 Z408 1),Z1510,Z2753,(R Z3999 u48 48)⟩,⟨Z723,(R u104 (R u98 Z1836 98) 104),Z3111,(R Z4085 u48 48)⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),Z3618,(R u18 Z983 18)⟩,⟨Z1268,Z2359,Z3912,Z1268⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),(R Z2538 u97 97),(R Z3937 u76 76)⟩,⟨Z529,(R u127 (R u95 Z1598 95) 127),(R u55 (R Z2829 u39 39) 55),Z4029⟩,⟨Z794,(R u98 Z1937 98),(R Z3229 u128 128),Z4132⟩,⟨(R u18 Z1083 18),Z2200,Z3741,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨Z621,(R u34 (R u1 Z1668 1) 34),Z2958,Z4048⟩,⟨(R u18 Z890 18),(R u104 (R u103 Z2047 103) 104),Z3463,Z4151⟩,⟨(R u55 Z1142 55),Z2257,Z3837,(R u55 Z1142 55)⟩⟩,⟨⟨Z308,(R u95 Z1476 95),(R u55 Z2703 55),Z3979⟩,⟨Z665,(R u103 Z1789 103),Z3003,Z4069⟩,⟨Z950,Z2096,Z3575,Z950⟩,⟨Z1212,(R (R Z2328 u111 111) u125 125),Z3881,Z1212⟩⟩,⟨⟨(R u65 Z443 65),Z1535,Z2782,Z4007⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1875 u39 39),(R (R Z3119 u123 123) u128 128),Z4114⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3639,(R u82 Z1007 82)⟩,⟨Z1280,Z2364,Z3916,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1368 95),(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨Z554,Z1617,(R u55 Z2866 55),Z4033⟩,⟨Z818,(R u98 Z1948 98),Z3325,(R Z4136 u48 48)⟩,⟨(R u82 Z1107 82),(R Z2220 u123 123),Z3763,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1429,Z2678,Z3964⟩,⟨Z631,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4054⟩,⟨(R u82 Z906 82),(R u104 Z2054 104),Z3489,Z4155⟩,⟨(R u95 Z1166 95),(R Z2273 u76 76),Z3854,(R u95 Z1166 95)⟩⟩,⟨⟨(R u103 Z336 103),(R u95 Z1487 95),Z2736,Z3983⟩,⟨Z671,(R Z1796 u97 97),Z3015,Z4073⟩,⟨Z962,Z2103,Z3591,Z962⟩,⟨Z1226,Z2337,Z3899,Z1226⟩⟩,⟨⟨(R u65 Z450 65),Z1545,Z2789,Z4012⟩,⟨(R u95 Z762 95),Z1888,Z3177,Z4119⟩,⟨Z1038,(R u98 Z2154 98),Z3666,Z1038⟩,⟨(R u18 Z1305 18),Z2369,(R Z3922 u76 76),(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),Z2377,(R Z3929 u76 76)⟩,⟨Z512,(R u127 (R u95 Z1586 95) 127),Z2805,Z4019⟩,⟨Z780,(R Z1903 u97 97),Z3221,Z4125⟩,⟨Z1064,Z2170,Z3718,Z1064⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1384 95),Z2594,Z3951⟩,⟨(R Z561 u76 76),(R (R Z1631 u31 31) u64 64),Z2912,Z4040⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u103 Z2040 103) 104),Z3339,Z4142⟩,⟨(R u82 Z1120 82),Z2231,Z3816,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1445 u76 76),Z2690,Z3971⟩,⟨Z651,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2991,Z4059⟩,⟨(R u82 Z914 82),Z2064,Z3505,Z4160⟩,⟨Z1190,Z2307,Z3866,Z1190⟩⟩,⟨⟨(R u103 Z346 103),Z1504,(R (R Z2750 u119 119) u125 125),Z3995⟩,⟨Z719,(R u104 (R u98 Z1826 98) 104),(R (R Z3093 u59 59) u64 64),Z4078⟩,⟨(R u18 Z974 18),(R Z2115 u97 97),Z3614,(R u18 Z974 18)⟩,⟨Z1248,Z2356,Z3907,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1337,Z2511,(R Z3934 u76 76)⟩,⟨Z522,(R u127 (R u95 Z1594 95) 127),(R u63 (R u55 Z2817 55) 63),(R Z4025 u48 48)⟩,⟨Z788,(R Z1929 u40 40),(R (R Z3225 u125 125) u128 128),Z4129⟩,⟨(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),Z3733,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1399,Z2630,Z3956⟩,⟨Z588,(R Z1658 u128 128),(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 (R u103 Z2044 103) 104),Z3452,Z4146⟩,⟨(R u55 Z1133 55),Z2252,Z3824,(R u55 Z1133 55)⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),Z2697,Z3976⟩,⟨Z659,(R u103 Z1778 103),Z2997,Z4063⟩,⟨Z934,Z2091,Z3559,Z4164⟩,⟨Z1202,(R Z2324 u111 111),Z3875,Z1202⟩⟩,⟨⟨(R u1 Z411 1),Z1516,Z2755,(R Z4000 u48 48)⟩,⟨Z724,(R u104 (R u98 Z1837 98) 104),Z3112,Z4091⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3619,(R u82 Z997 82)⟩,⟨Z1271,Z2361,Z3913,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1364 u31 31) u59 59),(R Z2539 u97 97),(R Z3938 u76 76)⟩,⟨Z530,(R u127 (R u95 Z1599 95) 127),Z2859,Z4030⟩,⟨Z807,(R u104 (R u98 Z1942 98) 104),Z3317,(R Z4133 u48 48)⟩,⟨(R u18 Z1087 18),Z2211,Z3745,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1413,(R (R Z2645 u119 119) u123 123),Z3960⟩,⟨Z622,(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 Z2051 104),Z3465,Z4152⟩,⟨(R u55 Z1145 55),Z2261,Z3840,(R u55 Z1145 55)⟩⟩,⟨⟨(R u103 Z330 103),Z1478,(R u55 Z2704 55),Z3980⟩,⟨Z667,(R u103 Z1790 103),Z3004,(R Z4070 u48 48)⟩,⟨Z952,Z2097,Z3578,Z952⟩,⟨Z1215,Z2329,(R Z3895 u76 76),Z1215⟩⟩,⟨⟨(R u65 Z446 65),Z1536,Z2783,Z4008⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1880 103),(R (R Z3120 u123 123) u128 128),(R Z4115 u48 48)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3641,(R u82 Z1009 82)⟩,⟨Z1282,Z2365,Z3917,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u95 Z1372 95),(R u98 (R u82 Z2577 82) 98),Z3944⟩,⟨Z556,(R Z1627 u31 31),(R u104 Z2897 104),Z4034⟩,⟨Z819,(R u104 (R u103 Z1985 103) 104),Z3327,(R Z4137 u48 48)⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3765,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1433,Z2679,Z3965⟩,⟨Z632,(R u98 Z1737 98),Z2965,Z4055⟩,⟨(R u82 Z907 82),(R u104 Z2055 104),Z3491,Z4156⟩,⟨(R u95 Z1169 95),Z2276,Z3858,(R u95 Z1169 95)⟩⟩,⟨⟨(R u103 Z341 103),Z1500,Z2745,Z3984⟩,⟨Z690,Z1799,Z3016,Z4074⟩,⟨Z963,Z2106,Z3593,Z963⟩,⟨Z1228,Z2338,Z3900,Z1228⟩⟩,⟨⟨(R u65 Z452 65),Z1546,Z2793,Z4014⟩,⟨(R u95 Z767 95),(R u103 Z1892 103),Z3196,Z4120⟩,⟨Z1046,(R u98 Z2157 98),Z3670,Z1046⟩,⟨(R u18 Z1306 18),Z2370,(R Z3923 u76 76),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),Z2381,(R Z3930 u76 76)⟩,⟨Z513,(R u127 (R u95 Z1588 95) 127),(R u63 (R u55 Z2808 55) 63),Z4020⟩,⟨Z782,(R u34 Z1910 34),Z3222,Z4126⟩,⟨Z1065,Z2174,Z3719,Z1065⟩⟩,⟨⟨(R u65 Z128 65),(R Z1391 u123 123),(R u55 Z2606 55),(R Z3952 u48 48)⟩,⟨(R Z562 u76 76),(R u95 Z1635 95),Z2922,(R Z4041 u48 48)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 (R u103 Z2041 103) 104),Z3352,Z4143⟩,⟨(R u82 Z1121 82),Z2232,Z3817,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2691,(R Z3972 u48 48)⟩,⟨Z653,Z1746,Z2992,Z4060⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,Z3521,Z4161⟩,⟨Z1191,Z2309,Z3868,Z1191⟩⟩,⟨⟨Z347,Z1508,(R Z2751 u125 125),Z3996⟩,⟨Z720,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4081⟩,⟨(R u18 Z981 18),(R Z2116 u97 97),Z3615,(R u18 Z981 18)⟩,⟨Z1260,Z2357,Z3908,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2525,(R Z3935 u76 76)⟩,⟨Z524,(R u127 (R u95 Z1595 95) 127),(R u63 (R u55 Z2821 55) 63),Z4027⟩,⟨Z789,(R u104 (R u98 Z1932 98) 104),(R (R Z3226 u125 125) u128 128),Z4130⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),Z3735,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1400,Z2636,Z3957⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),Z4046⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u103 Z2045 103) 104),Z3460,Z4148⟩,⟨(R u55 Z1136 55),Z2254,Z3833,(R u55 Z1136 55)⟩⟩,⟨⟨Z302,(R (R Z1473 u31 31) u61 61),Z2699,Z3977⟩,⟨Z663,Z1780,Z2998,Z4064⟩,⟨Z935,Z2093,Z3572,Z4166⟩,⟨Z1210,(R (R Z2325 u111 111) u125 125),Z3876,Z1210⟩⟩,⟨⟨(R u1 Z414 1),Z1532,Z2776,Z4004⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),Z3117,Z4093⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),Z3620,(R u82 Z998 82)⟩,⟨Z1274,Z2362,Z3914,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3939 u76 76)⟩,⟨Z531,(R u95 Z1600 95),(R u55 Z2860 55),Z4031⟩,⟨Z812,(R u104 (R u98 Z1943 98) 104),Z3318,(R Z4134 u48 48)⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3746,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1424,(R (R Z2646 u119 119) u123 123),Z3962⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4050⟩,⟨(R u82 Z902 82),(R u104 Z2052 104),Z3467,Z4153⟩,⟨(R u55 Z1148 55),Z2266,Z3841,(R u55 Z1148 55)⟩⟩,⟨⟨(R u103 Z333 103),(R u95 Z1484 95),(R u55 Z2712 55),Z3981⟩,⟨Z668,(R u103 Z1791 103),Z3010,Z4071⟩,⟨Z953,Z2100,Z3579,Z953⟩,⟨Z1217,Z2335,Z3896,Z1217⟩⟩,⟨⟨(R u65 Z447 65),Z1539,Z2787,Z4009⟩,⟨(R u95 Z753 95),(R u103 Z1881 103),(R (R Z3122 u123 123) u128 128),Z4117⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3644,(R u82 Z1011 82)⟩,⟨Z1286,Z2367,(R Z3918 u76 76),Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1373 95),(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),(R u104 Z2901 104),Z4035⟩,⟨(R Z824 u76 76),(R u104 (R u103 Z1991 103) 104),Z3328,(R Z4138 u48 48)⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3769,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1438,Z2680,Z3966⟩,⟨Z633,(R u98 Z1739 98),Z2966,(R Z4056 u48 48)⟩,⟨(R u82 Z909 82),(R u104 Z2056 104),Z3493,Z4157⟩,⟨(R u95 Z1172 95),(R (R Z2299 u47 47) u61 61),Z3860,(R u95 Z1172 95)⟩⟩,⟨⟨(R u103 Z342 103),Z1501,(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨Z694,(R u34 Z1801 34),Z3017,Z4075⟩,⟨Z964,Z2109,Z3595,Z964⟩,⟨Z1229,Z2339,Z3901,Z1229⟩⟩,⟨⟨Z459,Z1547,Z2794,Z4015⟩,⟨Z777,(R u103 Z1893 103),(R (R Z3199 u61 61) u64 64),Z4121⟩,⟨Z1053,(R u98 Z2158 98),Z3671,Z1053⟩,⟨(R u82 Z1316 82),Z2371,(R Z3924 u76 76),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R (R Z2484 u111 111) u128 128),(R (R Z3931 u48 48) u76 76)⟩,⟨Z518,(R u127 (R u95 Z1589 95) 127),(R u63 (R u55 Z2811 55) 63),Z4023⟩,⟨Z783,(R u34 Z1911 34),Z3223,Z4127⟩,⟨Z1069,(R (R Z2191 u47 47) u59 59),Z3722,Z1069⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R u55 Z2607 55),Z3954⟩,⟨(R Z563 u76 76),(R u95 Z1638 95),(R (R Z2933 u59 59) u61 61),Z4043⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u103 Z2042 103) 104),Z3417,Z4144⟩,⟨Z1129,Z2233,Z3821,Z1129⟩⟩,⟨⟨Z262,(R (R Z1469 u31 31) u61 61),Z2692,Z3974⟩,⟨Z654,(R Z1769 u39 39),Z2994,Z4061⟩,⟨Z917,Z2083,Z3524,Z4162⟩,⟨Z1192,Z2320,Z3873,Z1192⟩⟩,⟨⟨Z406,Z1509,(R (R Z2752 u119 119) u125 125),Z3998⟩,⟨Z722,(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4083⟩,⟨(R u18 Z982 18),Z2117,Z3616,(R u18 Z982 18)⟩,⟨Z1265,Z2358,(R Z3909 u48 48),Z1265⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1362 u31 31),(R Z2537 u97 97),(R Z3936 u76 76)⟩,⟨Z525,(R u127 (R u95 Z1597 95) 127),(R u63 (R u55 Z2824 55) 63),Z4028⟩,⟨Z791,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z4131⟩,⟨(R u18 Z1082 18),Z2198,Z3739,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1401,(R (R Z2641 u119 119) u123 123),Z3958⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2948,Z4047⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u103 Z2046 103) 104),Z3462,Z4150⟩,⟨(R u55 Z1139 55),Z2255,Z3835,(R u55 Z1139 55)⟩⟩,⟨⟨Z305,(R u95 Z1474 95),Z2700,Z3978⟩,⟨Z664,Z1782,Z3001,Z4068⟩,⟨Z940,Z2094,Z3574,Z4167⟩,⟨Z1211,(R (R Z2326 u111 111) u125 125),Z3879,Z1211⟩⟩,⟨⟨(R u65 Z440 65),Z1533,Z2781,Z4006⟩,⟨(R (R Z748 u31 31) u47 47),Z1852,(R (R Z3118 u123 123) u128 128),Z4095⟩,⟨(R u82 Z1000 82),(R u34 Z2137 34),Z3635,(R u82 Z1000 82)⟩,⟨Z1277,Z2363,Z3915,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨Z551,Z1606,(R u55 Z2863 55),Z4032⟩,⟨Z813,(R u104 (R u98 Z1944 98) 104),Z3319,(R Z4135 u48 48)⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3756,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1427,Z2647,Z3963⟩,⟨Z630,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨(R u82 Z903 82),(R u104 Z2053 104),Z3488,Z4154⟩,⟨(R u95 Z1157 95),(R Z2271 u76 76),Z3849,(R u95 Z1157 95)⟩⟩,⟨⟨(R u103 Z335 103),(R u95 Z1485 95),Z2732,Z3982⟩,⟨Z670,Z1792,Z3013,Z4072⟩,⟨Z961,Z2102,Z3589,Z961⟩,⟨Z1223,Z2336,Z3897,Z1223⟩⟩,⟨⟨(R u65 Z449 65),Z1541,Z2788,Z4010⟩,⟨(R u95 Z756 95),Z1886,(R Z3123 u128 128),Z4118⟩,⟨Z1023,(R u98 Z2152 98),Z3651,Z1023⟩,⟨(R u18 Z1303 18),Z2368,(R Z3919 u76 76),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1378 95),(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨(R Z559 u76 76),(R (R Z1629 u31 31) u64 64),(R u104 Z2904 104),Z4036⟩,⟨(R Z828 u76 76),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3333,(R Z4139 u48 48)⟩,⟨(R u82 Z1115 82),Z2223,Z3773,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1441 u76 76),Z2681,Z3967⟩,⟨Z634,(R u98 Z1740 98),Z2972,Z4057⟩,⟨(R u82 Z910 82),(R u104 Z2057 104),Z3496,Z4158⟩,⟨(R Z1178 u119 119),(R (R Z2300 u47 47) u61 61),Z3861,(R Z1178 u119 119)⟩⟩,⟨⟨(R u103 Z344 103),Z1502,(R (R Z2748 u119 119) u125 125),Z3988⟩,⟨Z695,(R u34 Z1813 34),Z3071,Z4076⟩,⟨Z967,(R Z2112 u97 97),Z3596,Z967⟩,⟨Z1234,(R Z2351 u48 48),Z3902,Z1234⟩⟩,⟨⟨(R Z484 u2 2),Z1548,Z2802,Z4017⟩,⟨Z778,(R u103 Z1894 103),(R (R Z3200 u61 61) u64 64),Z4123⟩,⟨Z1058,(R u98 Z2160 98),Z3706,Z1058⟩,⟨(R u82 Z1319 82),Z2374,(R Z3925 u76 76),(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
