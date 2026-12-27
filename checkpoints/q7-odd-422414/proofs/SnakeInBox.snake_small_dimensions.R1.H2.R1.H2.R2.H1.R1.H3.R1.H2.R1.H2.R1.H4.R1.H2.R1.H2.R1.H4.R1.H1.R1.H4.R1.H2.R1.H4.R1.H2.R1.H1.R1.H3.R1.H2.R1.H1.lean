import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2546779 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102266795671606) (lf 155655) (lf 155655)) (lf 58827831894059) (lf 8781650092016033906830) (lf 62129722499121)) (node (node (lf 87420906365067) (lf 138554706460786) (lf 87420906365067) (lf 87420906365067)) (lf 106114751783057) (lf 1540278906820018198) (lf 1024059)) (node (lf 118209782145159) (lf 35737953558569) (lf 139103322218653) (lf 3440961)) (node (lf 53328528793617) (lf 118211393151111) (lf 136905372803303) (lf 3277179))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 132506252353743) (lf 7852679251)) (node (lf 6420178585566483398790) (lf 32439284441139) (lf 123709622509781) (lf 3162371)) (node (lf 102814874558611) (lf 4094124083) (lf 53332555800609) (lf 3342667)) (node (lf 864779649745649808) (lf 13490512009) (lf 7315742763) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 1728595) (lf 2007157)) (node (lf 7674638256168252850312) (lf 1089971177462849682) (lf 14832787611) (lf 3244315)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 1013431976446263456) (lf 3375457)) (node (lf 10847144912192706764806) (lf 13893197963) (lf 1062978719843958954) (lf 1982578))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 35737416622121) (lf 5973385237) (lf 1693419988130267224)) (node (lf 116558702747794) (lf 1396146674501828646) (lf 53332555702301) (lf 3326247)) (node (lf 88521357615247) (lf 1679561) (lf 131407277777095) (lf 3375473)) (node (lf 3825541159) (lf 14027432077) (lf 139104127393965) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 53331750412305) (lf 1657386792259289136)) (node (lf 96216999387271) (lf 132504104607917) (lf 122610110881943) (lf 1702428836518248506)) (node (lf 963870385950048390) (lf 66524816023593) (lf 1843423) (lf 3547567)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 136904835915945) (lf 1179664))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 123709085556881) (lf 7718330419)) (node (lf 7600842271574581174406) (lf 63225610002451) (lf 136903762043081) (lf 3285391)) (node (lf 12550643867) (lf 3959840795) (lf 1585320401054597152) (lf 3490127)) (node (lf 1008911880453062800) (lf 14564270217) (lf 131407546245323) (lf 1277980))) (node (node (node (lf 9597722763) (lf 136353267253326) (lf 9597722763) (lf 9597722763)) (lf 131403519221927) (lf 14430150867) (lf 136905641320629)) (node (lf 3422740499) (lf 7852171315) (lf 14966939803) (lf 3440927)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 133606435250403) (lf 3514795)) (node (lf 100616656707719) (lf 1679437) (lf 62129722712141) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 131956831289446) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 16443416787) (lf 136905641238745)) (node (lf 47830836371475) (lf 101717107957927) (lf 15101305037) (lf 3506479)) (node (lf 122606352326799) (lf 1630279) (lf 127008828350631) (lf 3539313)) (node (lf 11879653543) (lf 1695823) (lf 16175194347) (lf 123155906297886)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 62128917192721) (lf 132507057660081)) (node (lf 113811198713999) (lf 132503030800529) (lf 999917878962176150) (lf 139104664527069)) (node (lf 32437673631771) (lf 136902151184567) (lf 1827031) (lf 3293509)) (node (lf 123705863954589) (lf 7047028807) (lf 136904835670185) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 132505178546321) (lf 134706483716275)) (node (lf 97317584773263) (lf 133602945179827) (lf 1117015867454570708) (lf 3449251)) (node (lf 10671579275) (lf 12550815914) (lf 123710025179345) (lf 3342675)) (node (lf 1482925) (lf 1486246156249423882) (lf 130307900137643) (lf 1523770))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 14430134419) (lf 139104933028021)) (node (lf 10134659219) (lf 7852236853) (lf 122060556353690) (lf 3178789)) (node (lf 1302559) (lf 1441187618644951072) (lf 1892455) (lf 3359079)) (node (lf 127005875364007) (lf 7315529805) (lf 132507057873101) (lf 117658213859356))) (node (node (node (lf 25840603766799) (lf 131957099724906) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 14564368533) (lf 136905574121688)) (node (lf 47832447049751) (lf 828762948696850582) (lf 14832803997) (lf 3309875)) (node (lf 999887088878043278) (lf 12027736550504451858438) (lf 8781695141208057757862) (lf 3375481)) (node (lf 12416589993) (lf 1504245711217672206) (lf 16040943847) (lf 133051511095326)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430763) (lf 114912858316945) (lf 1085498367650955440)) (node (lf 96217938911367) (lf 8855301943827497320592) (lf 53332287348821) (lf 16980476124)) (node (lf 87421711769747) (lf 864792845495992488) (lf 14967038111) (lf 3293511)) (node (lf 106113677893777) (lf 5973286921) (lf 1117024664621220008) (lf 117657408552976))) (node (node (node (lf 109960827576454) (lf 136352327729216) (lf 109960827576454) (lf 109960827576454)) (lf 1433647) (lf 8855378520966094717072) (lf 134156727894194)) (node (lf 6493974569610265067656) (lf 133603213631667) (lf 14967087315) (lf 3211529)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 123709890896033) (lf 3490135)) (node (lf 56628540203047) (lf 15772262603) (lf 129207851638955) (lf 1835104))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 1071952929991475342) (lf 6241820755) (lf 1135041812513849524)) (node (lf 14161207443) (lf 16443187381) (lf 1810525) (lf 3309861)) (node (lf 1288047087694594062) (lf 12953452704) (lf 1612345848116068390) (lf 3539303)) (node (lf 1035927981531660455) (lf 14832738507) (lf 130307900154029) (lf 131951865233436))) (node (node (node (lf 43433863536651) (lf 133057014022256) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849709) (lf 48934106488855) (lf 136904768684216)) (node (lf 118209782145171) (lf 100617260679318) (lf 139103322218709) (lf 3506487)) (node (lf 18144022470673) (lf 127008023060679) (lf 1908841) (lf 3506553)) (node (lf 15637749897) (lf 8191291231262545068174) (lf 16040911023) (lf 105564793733166))))) (node (node (node (node (node (lf 141838208024582) (lf 105565330604086) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 1712209) (lf 1657386792527921232)) (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607919) (lf 122610110882003) (lf 942187)) (node (lf 819742003734659206) (lf 66524816023607) (lf 139103053717661) (lf 3473729)) (node (lf 53330676293663) (lf 127008023044231) (lf 132506789404873) (lf 3342715))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 123709085573265) (lf 7852679219)) (node (lf 7600770206283894702214) (lf 63225610018867) (lf 136903762043093) (lf 3187075)) (node (lf 10537361555) (lf 4094124075) (lf 1585320401323098192) (lf 3359055)) (node (lf 1008894837821505680) (lf 14564335817) (lf 7181459531) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 47834460741651) (lf 13724936101522781667380)) (node (lf 7674638256168252833928) (lf 1089973376486105234) (lf 14832722075) (lf 3391773)) (node (lf 121506840682651) (lf 35738221912093) (lf 1013430876934635680) (lf 3440993)) (node (lf 100617059377319) (lf 129206509461643) (lf 1071985919098699946) (lf 2031736))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 7852499029) (lf 1693419988130267192)) (node (lf 116560313360530) (lf 1396146674501828630) (lf 68725987057693) (lf 3359023)) (node (lf 122606352326811) (lf 1745097) (lf 131407277777063) (lf 3457393)) (node (lf 2751782921) (lf 15906611405) (lf 1080994218401956012) (lf 105563719991326)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 129205167038635) (lf 62127843434513) (lf 132507192107185)) (node (lf 113809185431687) (lf 132503030833297) (lf 119311441649815) (lf 2072701)) (node (lf 963870386419851398) (lf 106115288719541) (lf 15101321431) (lf 3178821)) (node (lf 53330676293649) (lf 1035945575462789254) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 113262583201856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 132505178579089) (lf 7718199347)) (node (lf 1187857) (lf 11289920815357093109778) (lf 136904298930389) (lf 3293443)) (node (lf 102815008776339) (lf 3959775259) (lf 123710025212121) (lf 3539279)) (node (lf 160532187676712) (lf 15638012041) (lf 131407546245291) (lf 1294366))) (node (node (node (lf 10403029131) (lf 138552290541646) (lf 10403029131) (lf 10403029131)) (lf 96218744414351) (lf 133605092925651) (lf 139104664576213)) (node (lf 5570224147) (lf 4094107701) (lf 14161633435) (lf 3473695)) (node (lf 990879889489084564) (lf 35737953509409) (lf 15705358563) (lf 3539297)) (node (lf 127005875314855) (lf 5436448843) (lf 62129722712109) (lf 102265050841116))) (node (node (node (lf 918828892453732493) (lf 133056342933606) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416605713) (lf 14295916693) (lf 136905641238713)) (node (lf 47832446984211) (lf 101717107957911) (lf 16980386013) (lf 3522863)) (node (lf 87421577519247) (lf 56630687948871) (lf 131407143297191) (lf 3309941)) (node (lf 12416524455) (lf 1504246261309063238) (lf 16175194343) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 101553901283135817486237712) (lf 1085498367919587536)) (node (lf 96217938911371) (lf 132504104607889) (lf 999917878962077846) (lf 139104597410012)) (node (lf 32437673615379) (lf 136901614297257) (lf 1827023) (lf 3342661)) (node (lf 106113677910161) (lf 5973352521) (lf 1117024664621465768) (lf 102264245534736))) (node (node (node (lf 110510650499207) (lf 128655746220096) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 132506252353681) (lf 134706483585203)) (node (lf 97317584773261) (lf 102816485367955) (lf 1117012018962530504) (lf 3482023)) (node (lf 12550660251) (lf 12550815898) (lf 123710025179297) (lf 3359063)) (node (lf 12081004712) (lf 13893214411) (lf 131407411962059) (lf 1572928))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 1071953480082866342) (lf 133605092909203) (lf 139104664330421)) (node (lf 10403094675) (lf 12416622771) (lf 122060556288154) (lf 3195173)) (node (lf 18144022454287) (lf 106115288670369) (lf 57731273252903) (lf 3424615)) (node (lf 127005338427527) (lf 5436448781) (lf 132507057873069) (lf 123155772080156))) (node (node (node (lf 43432789811215) (lf 133056611369066) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 16443482325) (lf 136905574121656)) (node (lf 47832446984199) (lf 101167352135846) (lf 16980353229) (lf 3359031)) (node (lf 999887088878010510) (lf 118211393167559) (lf 1044962122311188646) (lf 3424633)) (node (lf 15637815465) (lf 131405666967755) (lf 16040943823) (lf 136350046027806)))) (node (node (node (node (lf 4765048839) (lf 117660227125306) (lf 4765048839) (lf 4765048839)) (lf 1053937981860438154) (lf 123709085573321) (lf 1085497268139327664)) (node (lf 113810124955783) (lf 8855301943827497287824) (lf 66526426882133) (lf 139104597410012)) (node (lf 87421711769739) (lf 1116994424628740264) (lf 14966972575) (lf 3342663)) (node (lf 123705863938193) (lf 14027399367) (lf 1925227) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 138551351017536) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 8855446076609906966672) (lf 134156727763122)) (node (lf 7674566190327676371080) (lf 133602945163411) (lf 14967087307) (lf 3326221)) (node (lf 1286173) (lf 35738222026805) (lf 1013431976714764496) (lf 3539287)) (node (lf 56628003266567) (lf 13758980235) (lf 1071986469458690250) (lf 1884262))) (node (node (node (lf 13624500363) (lf 126458870415456) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 7852433491) (lf 1135043461982617780)) (node (lf 12013756563) (lf 16443154581) (lf 68725987057749) (lf 3326245)) (node (lf 1288047087694561294) (lf 106115221553312) (lf 1612345298024710182) (lf 3211625)) (node (lf 1035923583082487942) (lf 15906480331) (lf 139104396091597) (lf 136349911810076))) (node (node (node (lf 25840603750407) (lf 136355548954736) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783081) (lf 1540279456911474758) (lf 1121530463204868280)) (node (lf 100615985488007) (lf 1515577) (lf 123709890928797) (lf 3522871)) (node (lf 35736342749213) (lf 118210990497927) (lf 66528037642343) (lf 3539321)) (node (lf 8560118009301034123400) (lf 8781587041621250719886) (lf 16040714415) (lf 113261375242286))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 62127843434573) (lf 1657386792527921200)) (node (lf 113809185431691) (lf 132503030849681) (lf 119311441748167) (lf 942139)) (node (lf 963857191810515078) (lf 66524279136297) (lf 139103053652125) (lf 3506497)) (node (lf 35736342732817) (lf 1035945575865450695) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 132505178595473) (lf 64329148424243)) (node (lf 7600842263877932630150) (lf 32439284424723) (lf 123709622509769) (lf 3195139)) (node (lf 102814874558603) (lf 4094124059) (lf 1585320401323098144) (lf 3440975)) (node (lf 1008911880453079196) (lf 15638077641) (lf 7181459499) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 63227757748243) (lf 139104933028083)) (node (lf 1204243) (lf 3825639475) (lf 14967005387) (lf 3359007)) (node (lf 121506840682645) (lf 68723839311901) (lf 1859683) (lf 3473761)) (node (lf 96218610196615) (lf 15772246155) (lf 1941613) (lf 2064508))) (node (node (node (lf 918820095555379338) (lf 138553498501216) (lf 918820095555379338) (lf 918820095555379338)) (lf 35737416622097) (lf 14564368595) (lf 1693419988130136120)) (node (lf 1237015) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3440943)) (node (lf 88521357582479) (lf 1745101) (lf 131407143526599) (lf 3482023)) (node (lf 3825606697) (lf 14832738445) (lf 1135037413930401964) (lf 113260301500446)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 62128917192781) (lf 132507191877809)) (node (lf 96217938927759) (lf 106114751733905) (lf 118211661586583) (lf 8389566557)) (node (lf 1269787) (lf 136901614297269) (lf 15101321423) (lf 3195205)) (node (lf 88521357631633) (lf 1035945575865442438) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 132506252353737) (lf 63228563054643)) (node (lf 82209907429036952849072140) (lf 102816619602099) (lf 136904298930377) (lf 3326211)) (node (lf 10671579283) (lf 102816351084699) (lf 123710025212113) (lf 3211601)) (node (lf 1417385) (lf 8560262142083443769480) (lf 130307900334283) (lf 1425454))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 131403384971431) (lf 16309199059) (lf 139104664576181)) (node (lf 3422773267) (lf 3825639445) (lf 122060556353738) (lf 3490079)) (node (lf 990879889489084556) (lf 1441187618913452064) (lf 16242229475) (lf 3260771)) (node (lf 127004935774343) (lf 7315497035) (lf 13429788191944845393964) (lf 105563585773596))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 14832836821) (lf 136905641107641)) (node (lf 30238650327047) (lf 101717107859607) (lf 15101304989) (lf 3162419)) (node (lf 8191075032088930599054) (lf 47834057990151) (lf 1071984270166999238) (lf 3342709)) (node (lf 11342766217) (lf 1504246261309063182) (lf 16175194319) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 123709085573325) (lf 1085498367919587504)) (node (lf 113810124955787) (lf 7084346957107568115856) (lf 999917328870719638) (lf 16980541676)) (node (lf 32437673615371) (lf 136902151184565) (lf 1826975) (lf 3162439)) (node (lf 123705863954577) (lf 7047094345) (lf 1080992019110232232) (lf 105562780467216))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 8855446076609906966728) (lf 133605898215603)) (node (lf 97317584773257) (lf 133603213615283) (lf 1117015867454570696) (lf 3514795)) (node (lf 12550627475) (lf 12550750362) (lf 123709890961617) (lf 3424599)) (node (lf 1368103) (lf 129206509478091) (lf 131407411962027) (lf 1687630))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 1071953480082866318) (lf 16309182611) (lf 1135043461982863540)) (node (lf 10403111059) (lf 12148170901) (lf 120960373571738) (lf 3227941)) (node (lf 17044242358287) (lf 12953518256) (lf 1612345848116297798) (lf 3457383)) (node (lf 127005875298439) (lf 7315628109) (lf 139104127639757) (lf 126454307012636))) (node (node (node (lf 43433863553039) (lf 136355146301546) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 14832803989) (lf 136905573990584)) (node (lf 100615985488019) (lf 101167352135830) (lf 14832738461) (lf 3424567)) (node (lf 999886538786652302) (lf 127007486189767) (lf 1071984270166769830) (lf 3449251)) (node (lf 12416524425) (lf 131405532684431) (lf 16040943791) (lf 138549069316126)))) (node (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 1053944578930204810) (lf 132505178595529) (lf 1990771)) (node (lf 113811198697607) (lf 8855301943827363070096) (lf 66526963769431) (lf 1958111)) (node (lf 102815008792731) (lf 1116998273120764072) (lf 1843297) (lf 3162443)) (node (lf 123708011454621) (lf 14564270279) (lf 7315742819) (lf 126453501706256))) (node (node (node (lf 1812045835) (lf 117661569302606) (lf 1812045835) (lf 1812045835)) (lf 1360113478899417126) (lf 8855446076609906933904) (lf 1099011914909499570)) (node (lf 7674638247921714299016) (lf 133603213598867) (lf 14967087259) (lf 3490065)) (node (lf 51129237069837) (lf 35738222026797) (lf 1013431976714764448) (lf 3244381)) (node (lf 10846928735012546469894) (lf 129206375243915) (lf 1071986469458690218) (lf 1917034))) (node (node (node (lf 7453250302387237781643) (lf 128657893703776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622125) (lf 6241853525) (lf 2039929)) (node (lf 14161240211) (lf 1098979476296319124) (lf 53332555767837) (lf 3162407)) (node (lf 1288046537603203086) (lf 696397) (lf 131407277777123) (lf 3244397)) (node (lf 1035927981128999046) (lf 14832771277) (lf 139104396091565) (lf 138548935098396))) (node (node (node (lf 43433863536647) (lf 138554572243056) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 1540279456911474710) (lf 1024115)) (node (lf 118208171532423) (lf 35737953558581) (lf 139103322218701) (lf 3350935)) (node (lf 53328528793629) (lf 127007083520135) (lf 66528037642281) (lf 3187075)) (node (lf 1400875) (lf 8781650092566125297806) (lf 8855513644349823500462) (lf 123156980039726))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 62128917192783) (lf 1657386792527724592)) (node (lf 87420906365063) (lf 106114751766673) (lf 119311441748119) (lf 876603)) (node (lf 963870386419851410) (lf 66524816023605) (lf 9298167940976408625308) (lf 3522881)) (node (lf 53328528777233) (lf 963883583378350214) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 132506252353741) (lf 7718330451)) (node (lf 7600842271574581174410) (lf 63225878470707) (lf 136904298930391) (lf 3227907)) (node (lf 10537361547) (lf 3959840811) (lf 1585320401323032608) (lf 3457359)) (node (lf 8265006124671624773776) (lf 15638143177) (lf 131407546245347) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 131403519221931) (lf 1522279351851835410) (lf 136905641320661)) (node (lf 1812127763) (lf 4094074931) (lf 14967005339) (lf 3408159)) (node (lf 720662262378037388) (lf 1581121) (lf 194621209395299) (lf 3490145)) (node (lf 127005338443943) (lf 1053955576194228362) (lf 68727060930667) (lf 86871887822876))) (node (node (node (lf 918828891648401546) (lf 128658296356966) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 14832804051) (lf 1693419987324829752)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 15101305045) (lf 3457327)) (node (lf 122606352326807) (lf 14228750536) (lf 131407143526567) (lf 3506545)) (node (lf 7046832169) (lf 15906480269) (lf 1135039063399170220) (lf 117658348077086)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 62128917192777) (lf 132507057856689)) (node (lf 113810124972175) (lf 132504104607913) (lf 999917878962176198) (lf 8389369917)) (node (lf 17044376608779) (lf 106115288719529) (lf 15101321375) (lf 3227973)) (node (lf 106113677910173) (lf 1646665) (lf 132506789159081) (lf 95667175669776))) (node (node (node (lf 1188989886728839174) (lf 123158187999296) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15906218155) (lf 123709085524113) (lf 134706483716307)) (node (lf 82209907429036952849072136) (lf 100617462112403) (lf 1008925627905638600) (lf 3350935)) (node (lf 102815008776331) (lf 102816283967642) (lf 123710025212065) (lf 3162451)) (node (lf 1482921) (lf 1663051) (lf 130307900334251) (lf 1490998))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 131403384971407) (lf 16309215443) (lf 139104933028053)) (node (lf 5570453523) (lf 7852204085) (lf 999920077649821850) (lf 3522847)) (node (lf 990878240020267148) (lf 1441187618913386528) (lf 16242262243) (lf 3342691)) (node (lf 100617059360903) (lf 6241787981) (lf 139104396091627) (lf 113260167282716))) (node (node (node (lf 17043571204107) (lf 138553901154406) (lf 17043571204107) (lf 17043571204107)) (lf 35737416572945) (lf 16443449557) (lf 136904835801273)) (node (lf 47830836371463) (lf 100617327796375) (lf 16980353237) (lf 3277107)) (node (lf 999887088878043286) (lf 12027736546106405347334) (lf 1071984270166999206) (lf 3252619)) (node (lf 15637749927) (lf 1504246261309030414) (lf 16175194287) (lf 131951999451166)))) (node (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 837765199746654346) (lf 132505178595533) (lf 1085498367919390896)) (node (lf 113811198697611) (lf 8855234388183685070992) (lf 1777753) (lf 16980541660)) (node (lf 10404224881745549475850) (lf 136902151184553) (lf 14967038159) (lf 3211591)) (node (lf 123708011454623) (lf 7047159881) (lf 1117020816129196200) (lf 113259361976336))) (node (node (node (lf 92368641532038) (lf 133053792796736) (lf 92368641532038) (lf 92368641532038)) (lf 1062946280693907596) (lf 8265082710607389065360) (lf 134156727894226)) (node (lf 114910844690577) (lf 102816619585683) (lf 1117015867454554312) (lf 3547567)) (node (lf 12550627467) (lf 102816283967642) (lf 123709890961569) (lf 3473751)) (node (lf 30239724216359) (lf 113813212455051) (lf 131407411765419) (lf 1753174))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 1071953480082833550) (lf 1089988771796639890) (lf 1117027414004367540)) (node (lf 12013723795) (lf 16443154611) (lf 122059885199514) (lf 3260709)) (node (lf 1288047087694594070) (lf 12953518240) (lf 1612345848116297766) (lf 3506535)) (node (lf 819750800968704134) (lf 14027432139) (lf 139104127639725) (lf 128653330300956))) (node (node (node (lf 25840603750411) (lf 138554169589866) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 1761367) (lf 1121530463204868280)) (node (lf 118208171532435) (lf 101167352037526) (lf 16980353181) (lf 3473719)) (node (lf 1318945) (lf 113812943986823) (lf 1071983720075411622) (lf 3473785)) (node (lf 15637881001) (lf 8781650092566125297862) (lf 16040911055) (lf 100067235512366)))) (node (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 1053944579064422538) (lf 114912858284177) (lf 7852679267)) (node (lf 113811198828687) (lf 1466419) (lf 66526426882121) (lf 1949918)) (node (lf 10671595675) (lf 1531963) (lf 53332555800657) (lf 3195211)) (node (lf 123708011454609) (lf 15638012103) (lf 7315742795) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 8855446076609772716176) (lf 133605831098546)) (node (lf 7674638256168252850316) (lf 837769598330101906) (lf 14832787659) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 1013431976714698912) (lf 3318163)) (node (lf 10847144907794660253702) (lf 15772278987) (lf 1071986469458493610) (lf 1966192))) (node (node (node (lf 9887797121271134789642) (lf 131956428636256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695688749) (lf 7852466261) (lf 66527500640313)) (node (lf 14161436819) (lf 1499191) (lf 68725987057741) (lf 3211559)) (node (lf 88521357615255) (lf 178126521466952) (lf 128108608643271) (lf 3285391)) (node (lf 3288670247) (lf 15906513101) (lf 132507057627309) (lf 100066161770526))) (node (node (node (lf 43433863667727) (lf 136355683172466) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 1540279456911376406) (lf 1024107)) (node (lf 118209782210711) (lf 66524279136309) (lf 123709890863261) (lf 3375425)) (node (lf 35736342749201) (lf 127008023109831) (lf 13282160193960348811304) (lf 3219847)) (node (lf 32438747488267) (lf 8781650092566125265038) (lf 1974385) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22163cd82690ff9 0x1fe613482730ff1 0x1fe43c782670f29 0x1fe620383ea8f1f) (w 0xff2443c3a306cd 0x1822444c4010736 0x1c411f488b8f1e 0x223e3c38750911b)) (q (w 0x1bfc362c7870d89 0x1b92449c1571123 0x15ec43148958eea 0x15ec3dd489790b6) (w 0x226e3c386fe9133 0xcca44ec0530141 0x10641fe489f81aa 0x198c35987769143))) (q (q (w 0x1adc38347778eaa 0xd4435a87048e0f 0x1dd43b948a38d9a 0x198c453c701114b) (w 0xe8c25b48a986a2 0x22b62a4856c9157 0x1d0a457c7870dc5 0x14a43b9c7730eea)) (q (w 0x15ec33048b18cca 0x35c00f800a9167 0x22de3628740916b 0x223c3b848b982b6) (w 0x15ec45985551177 0x22fe3598754917b 0x230617c81eb05e9 0x1332371c89b0dc5)))) (q (q (q (w 0x1ddc2ab489b877e 0x230e1eb88868eef 0x1e1c3b048c587fe 0x106420f8366918f) (w 0x232e1b085989193 0x1b3a466c7410a51 0x1dbc3ae46cf8d6e 0x17360d585cd0daa)) (q (w 0x1d9c35ec7490d79 0x1d7610882588dab 0xcd2467c1b90479 0x22bc3b048d183fa) (w 0x2356133835091a7 0x235e37387650d95 0x95412c81e903b9 0x2316462840091b3))) (q (q (w 0x1e6a445c57b1115 0x182246dc18302fe 0x1d841a885290cbe 0x2a46ec6ff0e82) (w 0x6540b948df857a 0x1bb63be86ec91c3 0xb82471c0ff02e9 0xb6432d48e58606)) (q (w 0xe6c1d1849291cf 0x1d46463875091d3 0x23ae12a80550b7d 0xafa476c8d702b1) (w 0x8bc34a48ef85a6 0x20bc275883a91e3 0x23d62e7861291e7 0x23de3e783bf0fad))))) (q (q (q (q (w 0x14f429f84651185 0x23e628484d309a2 0x16ea47dc6450c75 0x22440ad48fd8b9e) (w 0x2a480c34f11ff 0xcd415b8903841e 0x27c0b849058666 0x24263a48746920f)) (q (w 0x1d94393490b8e0a 0x1d96147835a8e4f 0x1ba4394c7490e51 0x243e35886f4921b) (w 0x1c4a488c8b70a4d 0x106c1b349138d5e 0x150427e84f9122b 0xdfc1fb49178a7a))) (q (q (w 0x245627489149233 0x246e27e84f906cd 0x247634c823306b1 0x247e27983b309a5) (w 0x1b9a490c44f091d 0x1c0c12086e78d66 0x249604a800a9247 0x2a493c41506cd)) (q (w 0x1e1c37949298262 0x24ae45386648de7 0x1be2496c6f30dfd 0x1b34172892f8d6a) (w 0x1cd63ba87349263 0x24d623f89338d92 0x1b22399c7870e65 0x1adc3b44937921e)))) (q (q (q (w 0x24bc17349398c12 0x1adc375492f8d9a 0x24ee13a83588d6f 0xd9a49ec1d105f1) (w 0x1274409493f89e6 0x1d02403c809100e 0x1ad436649418e66 0x1b360f781b28d6b)) (q (w 0x2024417830310c5 0x251613a81b29287 0x1b5c15586a90ddd 0x1b5e385835e8d53) (w 0x1abe0d586af0db5 0xb361af82cd0e26 0x5c236dc3c109a5 0x191433a46ef8126))) (q (q (w 0x251e09b83348e17 0xcc24a2c27b1289 0x1b324a4c3550456 0x1b3633a86790c92) (w 0xcc2369c6d30355 0x1d024a5c33300ae 0xd3a4a6c241115e 0x4cc0ba494f9216)) (q (w 0x254e108825292a3 0x4bc4aac09302e9 0x256610885be92af 0x256e04f851b02e9) (w 0x2a4aec5fb0d3d 0xa0c1aa495f81b6 0x258e15c87c092c3 0x2a4b2c6450c71)))))) (q (q (q (q (q (w 0x15242de4967856e 0x25ae286869e92d3 0x2a4b6c12d02dd 0x1e1c391496f825a) (w 0xfbc4b8c7410f0f 0xd9c213853a92e7 0x19e4327858b1236 0x1d4c2ac49758cea)) (q (w 0x25e6322867092ef 0xfbc4bdc7270d95 0x1ac6358897692fb 0x1ff44bbc94506b1) (w 0x1bd644a86f48ffb 0x6cc44ac28906b1 0x25fe1ab830f0616 0xffc1fb80550141))) (q (q (w 0x260e1e084cc9303 0x26160e885f90ae9 0x1f524c3c1d104b1 0x15624c4c81f067e) (w 0x228c0ad498b8af6 0x263e1078254931b 0x264612088d702b5 0x185c30a83a50b2d)) (q (w 0x265615683309327 0x265e1d183a70c31 0x18244ccc6b30ec5 0x26761ef85e69337) (w 0x267e0d681b10635 0xb024d0c26506a1 0x268e198833501b6 0xf1a469c8d30c09)))) (q (q (q (w 0x269626884d707b2 0xadc19949a7813e 0x26ae0f581d89353 0x10024d6c09b0015) (w 0x26c49249af8702 0x26c607b800a924b 0xb4c19949b381fa 0x26de11581b2936b)) (q (w 0x96410281f10365 0x1bd412149b984ae 0x1b443be86a09377 0x1eb24dec1ab0006) (w 0x1b8c1a749bf813e 0x1a8400149c1847e 0xe6c1c546a18d46 0x3ec07a800a8d47))) (q (q (w 0x271601383fe9387 0x1a8e20086a307f9 0x96412b822b0439 0x272618187c2938f) (w 0xd9a4e5c13309a1 0x35400549cd883a 0x27460dc855a939f 0x170a4e9c6b30ded)) (q (w 0x10024eac05700b2 0xe9421b49d7877e 0x170a4ecc6150c2e 0x16f24edc05300aa) (w 0x231c39149dd8b9e 0x1d8c35987028e47 0x1d8e32086968d67 0x1f8a463c5cf0d25))))) (q (q (q (q (w 0x7a40ed49df8606 0x278e04c800a93c3 0x133449fc4ef127d 0x234e469823e93cb) (w 0x279e09a845109ad 0x9c00549e98016 0x27b606c816e93d7 0xb8a4f7c46f0cad)) (q (w 0x27ce1a689f1925a 0x13424fac4c10669 0x7a412a49f7826a 0x1d564e9875493f3) (w 0xd524e9c46908ad 0xb5c16049fb861e 0x184630885e293fb 0x184a4ffc5c50d31))) (q (q (w 0x4cc19c4a018b06 0x28160dc82e09407 0x1cba503c4730d31 0x1904332472f8efa) (w 0x282e2ee81b29413 0x245238ec77d0e39 0x9943d0491589ce 0x8e41338a0d8ffe)) (q (w 0x28363c78a0c941f 0x18e2508c7330ec1 0xe741c44a138cb6 0x285e24a8491142b) (w 0x124a50cc0dd0015 0x135a50dc4a506e6 0x171c3034a1d889e 0x1d4e3ba87528b8f)))) (q (q (q (w 0x10023bac2c305e9 0x246250fc5f706fe 0x13a41b349198bee 0x9401484949443) (w 0x289623683669447 0x289e1ee88e90922 0x165a514c54f0ad9 0x28ae309861703e6)) (q (w 0x28b623783a906cd 0x28be25084a506cd 0xd9a518c3810929 0x6b418e4a33895a) (w 0x19e416c8658946b 0x139c5104a378ce2 0xa6c0d682989473 0x19d40fb85948533))) (q (q (w 0x7cc33c429b8ce2 0x28f610982589477 0xfda493c41b124d 0x1baa210c5ed0842) (w 0x7ac0ed46eb9272 0xbe451fc2f51273 0x6c414b83589483 0x23bc1ab4a43835e)) (q (w 0x17e42fa854a948b 0xa8415289bc948f 0x292652386388543 0xd641ab81f10635) (w 0x10b621683669497 0x18e2526c08102e1 0xae417c4a4f8a8a 0x15041ee853c94a3))))))) (q (q (q (q (q (q (w 0xd841b284b314a7 0x295e217836694ab 0x296629f88c30a79 0x152a52dc2b90671) (w 0x14f252ec5e90bd6 0x1a4a52fc53f0746 0x6e43dd4a6188de 0xd601a836694c7)) (q (w 0xe1a532c0d90211 0x253c2924a67873a 0x29a62088528929f 0x6ca3b3c7490ecd) (w 0x113c2484a6b83d6 0x13cc1dc84d294db 0x29c6239863694df 0x2a539c44d09a2))) (q (q (w 0x29de0288a758042 0x29e62f983bf07ed 0x19d253dc4eb0d2d 0x124253ec67103ee) (w 0xd4253fc495073a 0x1c43c84a81925a 0x1aa40d547f78fee 0x188e16486230d53)) (q (w 0x2a0e1ee83e50179 0x11f24b4c5f112d1 0x2a1e0ab8a859266 0x2a2607c81010015) (w 0x1342545c8b70a49 0x18fa546c4d707b2 0xc2c4a24a8f8572 0x2a4e15782f49523)))) (q (q (q (w 0x2a560cf84290a7d 0x2a5e1d2839b0ae9 0x13442668059078d 0xb8c49b815a9533) (w 0x2a761a2834c9537 0x2a7e16b86330cad 0x10e2495c92b0699 0xd8c29d853d0336)) (q (w 0x4cc1994aa186ca 0x135c2dc83389547 0x14342104aa58266 0x2a9e2c086188843) (w 0x11fc554c9410a51 0x296634e8a589557 0x10b2519c4ab1465 0x16c1e3442d884e))) (q (q (w 0x2abe16b8330955b 0x564558c8b70a51 0x1e240bc87a89567 0x145c1bf8494956b) (w 0x27e64fc8258956f 0x1441fe4ab98bf6 0x17542dd4abb80b2 0x1d1e3b38746957b)) (q (w 0xfaa3b3c11f02e1 0xb8a55fc52912e2 0xc5c0d94ac1926e 0x2ac655881569587) (w 0x55a562c4070c05 0x2b1e0788935926a 0x85a564c21514b5 0xbec4954acb845e))))) (q (q (q (q (w 0x1c4e389835e959b 0x170a567c30f0365 0x1ce2568c5e7045e 0x85446f47398e92) (w 0x1d2c3838a9c8e93 0x2b560bb817095a7 0x124237dc7090df5 0xfda56bc48f004e)) (q (w 0x100256cc3fd0046 0x28c65188381003e 0x2b6e30187470a45 0x123a018c0310179) (w 0xe2a56ecad70712 0x181a56fc3f715b2 0xe2c1fd4ae1880e 0xa6a571c69d0a2e))) (q (q (w 0x129c29d4ae5894e 0xbd401281da95cf 0x12cc29d4ae985e6 0x180c508847a95d7) (w 0x190a508c40706d6 0x3c40ab42cf859e 0xf8c1ef853a95db 0x2bc6234829a95df)) (q (w 0x1552579c3130365 0x7c417b4af58af6 0x1d0c39a847c95ef 0x2bee18782f295f3) (w 0x19e257ec0d905e9 0x2bfe2c4856f03d6 0x15ba580c2d30365 0xac431c4b038396)))) (q (q (q (w 0x1c3c1af4b058c92 0x15bc01483868e1f 0x16043384b078ada 0x2c2e32286929613) (w 0x2c361dc84e90999 0x18ea587c1ef0b29 0xec2588c6490562 0x25042914b138086)) (q (w 0x1c441af4b1588fe 0x18fc16b865a8e23 0x244c370465b8c6e 0x1dcc33046e186be) (w 0x2c5e2c681b29227 0x2c661f689710a4d 0x135a58dc46d0999 0x3c41714b1d826e))) (q (q (w 0x2c862f48a2a963f 0x1492591c4ef0d25 0x229c1a64ad395a6 0x13e43494b258cce) (w 0xa240d94b278c96 0xa4414581b29653 0x2cb6273889a9657 0x1a4a597c0d702dd)) (q (w 0xf5c5754b319236 0x2cce1b587f895d7 0x123a59ac0d70015 0x16043094b3786fe) (w 0x2cee03981589673 0x2cf617a802505e5 0x25f6039897d02b1 0x247a59fc3110ce9)))))) (q (q (q (q (q (w 0x144450e491f8a26 0x246628b8918943b 0x2b9a506c3471419 0x144c4c14ae78a16) (w 0x286e2858a1a9307 0x226a51ec0931479 0x143448b489b8a26 0x2d0628c8174922f)) (q (w 0xa550c4fb1541 0x1ab400146ab8d56 0x1a9635280028d5b 0x6aa001c6a70005) (w 0x1b640d546a78da2 0xd7e386835e8357 0x1a22368c7810d11 0x1e1436146898f06))) (q (q (w 0x1afe38486be8d87 0x1b7236cc77d0e29 0x1dfc38f46dd8efa 0x1a963bf86a48e13) (w 0xd7a369c77f0da5 0x1dbc001435f8efe 0x1c363b7870e8007 0x1c62387c75f0e99)) (q (w 0x1cfc35547158e7e 0x1c4639f87108d57 0x1ab235dc6fd0d75 0x11a454f46ad8dfa) (w 0x18461ef86108dfb 0x1c4238cc5f51479 0x38a38fc49f0936 0x7c08442d585aa)))) (q (q (q (w 0x1d3602b821a8e7f 0x1d7e00380d91481 0x181a3b7c0dd0665 0x6ca3bec34f0d66) (w 0x1aac378477f851e 0x1e061dd84d28de3 0x6aa3c1c3b315bd 0x176c515471f8e3e)) (q (w 0x28f62338a708f0b 0x29c631c84690c7d 0x1a7a54fc97b02b1 0x8cc2f24b438bd6) (w 0x2a5a2c6130c32 0x7540054b47825e 0x2d2e356874e9693 0x10a45a6c19b0a7d))) (q (q (w 0x14c10d4b4f89fe 0xd44453866696a3 0x184c12d8579114f 0x2a7c1f64b538c2e) (w 0x293e14f8a4e953f 0x2d5615d80f505e9 0xbca5abc3830015 0xae41994b5983d2)) (q (w 0x2d7618a8ac296b7 0x2d7e301872307d5 0x16ea5b0c2870365 0x11a434b4b638b8a) (w 0x2d9e11785e696cb 0xd525b4cad10b75 0x3942494b6b85f6 0x21c040800a96db))))) (q (q (q (q (w 0x1d8e3b1866496df 0x2dce3998b718ee2 0x2dd6369875b0afd 0x5ca5bbc3bf09a5) (w 0x2b5c4e74b79810e 0x2b640054b7b8922 0x1a7a5bec4cb1576 0x2e062868b7f8be6)) (q (w 0x13425c1c64f0d2d 0x193c3494b85821a 0x11041d784cc970f 0x2da61df8b689713) (w 0x18225c5c10d15d9 0xa5a5c6c3510d66 0x37c3af4b8f861e 0x2e4601184948ebf))) (q (q (w 0x11ea5c9c189129d 0x541b84b959282 0x140c282836686e3 0x2e661b284b6972f) (w 0x15b2530c46d14c1 0xde42f58b9b8b06 0x2e7e1498358973b 0x2e861cf839b0c25)) (q (w 0x2e8e30b83a50c29 0xdc61f6837107d5 0x16ea456c5f11159 0xb3c3334ba58a92) (w 0x192c2258636859f 0xb3e1678660974f 0x1ab25d4c64d0c71 0xfbc1f580430022)))) (q (q (q (w 0x11fc06584469757 0x2eac3984bad88f6 0x11ec23f80cb088e 0x111e1ed83c68197) (w 0x2a5d7c2b10365 0x48c0054bb181b2 0x1c3439e84e49767 0x17441dc85ba89cb)) (q (w 0xfbc58983ea8e1b 0x23d62f488f48e7b 0x11bc589c39d096d 0x2ed607c863b092a) (w 0x4dc5dbc3c509a5 0x2eee16b81b29773 0x2ef62bb839f0add 0x2efe34b86330665))) (q (q (w 0x86a57ccaf90a49 0x4a41994bc180b6 0x2e4e19f8b929787 0x2e625e2c3830925) (w 0x2e842474b9986c2 0x2f264888156978f 0x2f2e1d183a711e9 0x2f1e2f485cf178e)) (q (w 0x8545e6c1250669 0x134c06e8456979f 0x13a41dc8b0d17a3 0xbd25e9c50906ca) (w 0xdac23d4bd581b6 0x1dbe06f876e97af 0x170c2dd820b0bcd 0x2f6e105833497b3)))))))) (q (q (q (q (q (q (q (w 0x134a5eec37b0015 0x2406e8bdf878e 0xbca5f0ca9908ae 0x2ab419c4be38572) (w 0x2f9607e800a955b 0x13c627a84f106cd 0x16ec2e183e316cd 0x1cf438e86d696cf)) (q (w 0x2f9e1bd84928e3b 0x75a5f4c31106a9 0x176c3494beb8052 0x15bc5f5856c97db) (w 0xbdc16982c297d7 0x3ec0ea8bef85f2 0x2fce2f8869e97e3 0x111622280e90901))) (q (q (w 0xd9a5fac58b06cd 0x148a251c4a90946 0x2c1a24cc4db0932 0x2bb226dc56d073a) (w 0x1a7a583c441170a 0xf744434b858bd2 0x1744309488788da 0x2fde32c86748ba3)) (q (w 0x13425e8cbd10999 0xc343394bf98246 0xee455e4bfb8ca2 0x2ff62eb8698957b) (w 0x2a5ffc6510d2d 0x175434c4c01826a 0x30162d589a29807 0x28da603c5f10a99)))) (q (q (q (w 0x1c8251bc363074a 0xebc5b14c098d5a 0x26a64d4800a96c7 0xcca605c30d0ce9) (w 0x1440054c0d855a 0x30461898678981f 0x7c433c4c138b12 0x17a42c68615182b)) (q (w 0x19440d94c178b9e 0xa5611582949833 0x6ca60dc42d11e9 0x307e0e58c1d855a) (w 0x302a2e8c42d0ba1 0x115431f4c0b8c92 0xf8c1ed84cc9843 0x30962798b0a9847))) (q (q (w 0x128a613c361095d 0x30a622785111846 0x18ea615c3dd06cd 0x3092616c649056a) (w 0xec2612c4a31852 0xd742218c299812 0x32c23d80430022 0x1e1c39987f907de)) (q (w 0x101c2918b150e82 0x30be2ee86948ff3 0x40a618c2b915d1 0x6340b84c33800a) (w 0x7cc2ca408f811e 0x30de232889a986b 0xa6a61cc3b317a1 0x2a61dc3630c9e))))) (q (q (q (q (w 0x1a5261ec08b010a 0x11a444d4c3f8bae 0x2e0c1b34c4188e6 0x310e1d286709707) (w 0x2e1e49f8b8706cd 0x181a33bc2fb0ced 0x641b74c458e8e 0xd9a00cc47d08f6)) (q (w 0x11b461b4c479806 0x312637e869a986f 0x226c26980dd16f9 0x14925bec3bf0be6) (w 0x9c435747738ee6 0x3c40ad4c4b84da 0x313e09b800a989b 0x6641ab4c51826a))) (q (q (w 0x3156188835698a7 0x2b221ecc3d91449 0x3e42484c57826e 0x191c31b4c5988a6) (w 0x115409a84d698b7 0xed61da88a098bb 0x124220bc4171399 0x29841b348a188a6)) (q (w 0x5c24e6c5cf1796 0x1daa62fc40100b2 0x1d1c2944c618e22 0x14a2632c60318c7) (w 0x11545fc4c67893a 0x37406a8ab697f3 0x244e4898528956f 0xd9a634c5db0d31)))) (q (q (q (w 0x6b42f14c6b87be 0x31be1b285e298db 0x104453487470c11 0x31ce46f833298e3) (w 0x123a63ac0f502dd 0x311a63bc44f06e6 0x194433a4c479236 0x1a4c443867098f3)) (q (w 0x14fc256891a98f7 0x193434b4c7d8a82 0x3206144877e98ff 0x115a641c5dd16b9) (w 0x10545194c8581be 0x1a4c3348612990f 0x8cc34a4c898bb6 0x323623786589917))) (q (q (w 0x31145344c8f8ce6 0xa345b04c918822 0x32560128bb09927 0x84412b81d30a95) (w 0x187c2ce8546992f 0xf4c23082cc8b3b 0x50409f81e5044e 0xefc22a84d6827f)) (q (w 0x7962718ad28283 0x170a113c2110671 0x85419c42cd8a92 0x1186340880087a7) (w 0x962371c6e3047d 0x13ec1b345b98b72 0x4cc26b4ad389fe 0x326e09483349933)))))) (q (q (q (q (q (w 0x327623784650c6d 0xcd264fc08904ad 0x152464e4ca18422 0x2ae40ee82589947) (w 0x329e0148258994b 0x1332510c46d1441 0x28ca654c4d301ba 0x12ca655c4ab0ba2)) (q (w 0xad41984cad94be 0x32c623784b2995f 0x12d2659c97107d9 0xb3a258c4b106c6) (w 0x108c29f42cf98c2 0x31861438358896b 0x229a65ac2bd0665 0x1562453c2670af6))) (q (q (w 0x2b4245dc6671176 0xd9a568cba50a92 0x192431c4ba5874e 0x71c1294cb7856a) (w 0xcd406d83309973 0x247c1ba83669977 0xfac1e68602997b 0x1d843ab8729080a)) (q (w 0xae44304cbf911e 0x3306340867d103a 0x1342661c1870f8d 0x10741fb4cc5927e) (w 0x33262e28606998f 0x264a665c7510aad 0x902666c1ad04f2 0xf5c21b46eb8dd6)))) (q (q (q (w 0xd9c23684d0999f 0x3dc096817499a3 0x134c2338c2a99a7 0xb5c15f4c2b89ae) (w 0x6ca66ac63f0c6e 0x15c4e34cd7845e 0x25b607b896c99b3 0x18fa66dc44f0c7d)) (q (w 0x3376227863705ae 0x18fa111c2231379 0x33762278cdd057e 0x334266fc20f0669) (w 0x74417b4cd1951a 0x317e04a8c5e99c3 0x15b42bb81ef03ad 0x2d2e5a5854683af))) (q (q (w 0xd3a671cb7f10b9 0x1e6a672c33f030a 0x7c41ab44198832 0x2b2c2dd4ce7852e) (w 0x3dc0b74acb8b86 0x33ae1bf857699d3 0x10041fe839b1855 0x33be098817099db)) (q (w 0xd9a678c4f70299 0x7ac3ba4cf386f2 0x33d65f781db035e 0x1a5267bc2690f25) (w 0xa241aa4cf985ae 0xe9c1cf849299f7 0x1bfc37982e099fb 0x2c6e2d98b1a99ff))))) (q (q (q (q (w 0x125424880231429 0x134c1f185c0942b 0x845f74d018772 0x14c10f4d0399ea) (w 0x8401185769a0b 0x12441bc8cd09a0f 0xde42494cd1892a 0x342e13389c09a13)) (q (w 0x5d2686c91f06cd 0x134a687c12d01b2 0x422688c11f09ee 0x134a689c0050012) (w 0x345658e845708ce 0x19044594d178782 0x346e11985e29a33 0xbdc17980fb1669))) (q (q (w 0x347e23384569a3b 0x1a7a690c54f0aed 0x6e442d4d238bda 0xd9c2268cc49a4b) (w 0x13bc5b28cc49a4f 0x13ec4934d2986c6 0x178434c4d2b8a82 0x34be1cf838a9a5b)) (q (w 0x184a698c39d0715 0x2e943394d338b16 0x175434a4ba591de 0x16a4262869e9a6b) (w 0x27d64fa86969a6f 0x16ac34f84b90d2d 0x19cc477869513ea 0x37c69a8367074e)))) (q (q (q (w 0x327432286390c6e 0x34d661f81b293eb 0x27d433a8a7d05a6 0x170a4fac6450c72) (w 0x25f269cc5bd07b6 0x99c469497d8816 0x20ac508883091a7 0x234e469882d105e)) (q (w 0x284603a807f0f19 0x28443f280710f2d 0x120c28484ae9423 0xe9c31b8c9d0d3e) (w 0x2a0e54184d29a77 0x342a69ec06d1422 0x21943e9882f068a 0x34fe1b583ee9a17))) (q (q (w 0x1804416882b1062 0x1adc3c3823f04ce 0x342c292874b0e82 0xf9446980c302ee) (w 0x134c26c84e909ea 0x15e424b8441143a 0x16540fc81f31a7a 0x18dc64e83a706ce)) (q (w 0x104420387968c03 0xe1401548d38c12 0x18226a0c4a7020e 0x20fc3cd8d438816) (w 0x22bc3b088d31a82 0x1804053878f047e 0x2c3c2bc863901be 0x7e40f987ad1a7a))))))) (q (q (q (q (q (q (w 0x32741d383670b2a 0x287442946018c6e 0x243c17380f11a8b 0x21a40dc82430dca) (w 0x34f4300880f0fde 0xd9c31c829f0f5a 0x16540f981f9193a 0xdac6a24601874e)) (q (w 0x1b9637287530ab2 0x90c506806d1505 0x21a40dc86e5047a 0x1b96422880f106a) (w 0x3f426984e9095d 0x342a506c3a706ce 0x234c26984e909ea 0x1e3c11f88af0ec2))) (q (q (w 0x7e41b385790dca 0x1b41d3859503e6 0x5bc0bb8175010e 0x18043d68c9d141a) (w 0xee469d869d0be6 0x854196874906aa 0x19bc4fa81fd0422 0xafc0f98c9d06ce)) (q (w 0x37c1d38595035e 0x319227ac6390c6e 0x34944044601880e 0x101c65985288dcb) (w 0x34e434e8d008e93 0x234e64e83a706ce 0xd1413380f11201 0x21943e9882f109a)))) (q (q (q (w 0x240642f87e91012 0x6e413380f11321 0x2014420882b107a 0x2a1a506c6010fca) (w 0x203c3f7885301e2 0x2f40368901141a 0x3c423e41a7834e 0x1b2439a87b7141b)) (q (w 0x1b43d787ab02b2 0x1eb40d38a839a82 0x170400585c507ce 0x13045dc81330252) (w 0x11044fa83b9089e 0x37c0d782bf092e 0x17d434e86390c6e 0x69e0868d390be6))) (q (q (w 0x3196260853f095d 0xd540d38d390d3a 0x7cc27a88d30cde 0xd9c2ca8b0f03f2) (w 0x15e41d38637193a 0x1e520d3c637089e 0x32ce41787e30302 0x69c0bb844f18c9)) (q (w 0x13d469c88d30d3a 0x18dc64e83a706ce 0xee427484d2834f 0x7d454144f58a12) (w 0x2c2e085d90366 0x434196813302ee 0xee427a853f1772 0x17d44d58a331442))))) (q (q (q (q (w 0x12b45c085090d3e 0x23bc16984970882 0x18e406f81a70ce6 0xcd227ac637089e) (w 0x1314265869f0b6e 0x1ed2469c0df11de 0x28143d64a8396fe 0x126426f871c940b)) (q (w 0x202440a84070ff2 0x1c9c3a08a05101e 0x1cec39b87330df6 0x1edc24b836b08f6) (w 0x1a742fa87bb1506 0x12bc1c788d317b2 0x166c22784f5184e 0x110414f89f50c3a))) (q (q (w 0x19cc47782fb193a 0x18e431b80df034e 0xb4c5ed8ac2834f 0x1fbc08887d88933) (w 0x138c29244df9046 0x14246138ad089eb 0x2fcc2f88483098a 0x120e64e863713ea)) (q (w 0x144c2dd83df0869 0x18dc34e8531098a 0xe8c257471d8746 0xafc0d8821691a7) (w 0x134c2e08057065a 0x14d451988c307be 0x18dc06f844f11a6 0x1a7c2fa8c9d0c72)))) (q (q (q (w 0x69e24181a70e3a 0x16444cb81f10ce5 0x32dc10581b306ce 0x1c342628ba50b86) (w 0x32740d38b850bd2 0x69e31c863701be 0x120e2f485d30b79 0xd9a262c4110f11)) (q (w 0x236c6594535889a 0x214a38ec1770186 0x2664302880f189a 0xd4437f87030d8a) (w 0x265e0788a9a91a7 0x170c2de8d370c6d 0xb4c0d988ef0416 0x37c0d38a7d0cea))) (q (q (w 0x18da502c6390c6e 0x132c19a4ac3889e 0x2b4610582350b82 0xc625d2c40707d9) (w 0x23bc16984cb0932 0x265c3f7449981be 0x99c4154bd9901e 0x180c3028407184f)) (q (w 0x1f8c54e87c68c07 0x1c1c36781590fea 0x180e5ec86030ed2 0x1c743f181890f8d) (w 0x1f9c13388d2953b 0x2a743018853105a 0x1fa438e89008c07 0x265c3f446038c06)))))) (q (q (q (q (q (w 0x214a38ec809109a 0xdac3f348d397b2 0x1b3c3c3815907de 0x101c56287690ec2) (w 0x5dc541871d11a6 0xbec30183590f76 0x2f450846038f5a 0x14ec3d6860300da)) (q (w 0x43426081330252 0x17042e28233066a 0xe945618ad10932 0x17cc2f8829b0756) (w 0x120c502869d0bea 0xb4c2bc81b30416 0x19d453e867111de 0x37c14f89f5034e))) (q (q (w 0x1c920d3c6390c6e 0xdac59983ab8d62 0x20ac03f87e28933 0x11ec31385548c07) (w 0x189e1b58733111e 0x1ac612a8a7704a5 0x234e19a871d9976 0x240634a84730cad)) (q (w 0x239a502c2050365 0x94a53bc63914e2 0x24c4f14a9d8bde 0x1dce3b9866493c7) (w 0xe1a568c0df09ad 0xdac4164bd9977a 0x15242b74c659062 0x7c40f582529a03)))) (q (q (q (w 0x175c4808bfc9a17 0x349644785569203 0x14a266cccd904b1 0x281c32b497192e2) (w 0xf8c2f785e2940f 0x23c434b86950436 0x1bf426086969a6f 0x34f606d82f89a77)) (q (w 0x1774666c5ef1999 0x35162eb85bc9a83 0xcc26a3c2050669 0x7ac1284d4985a6) (w 0x281c32a4d4b83e2 0x102420888448cab 0x353618581b2940f 0x18622cbccfd0b2d))) (q (q (w 0x17e450b4cfd885a 0x35462e786149a9f 0x285a6a9c11919d1 0x4ac6744d5588a6) (w 0x2640ba4ce98a32 0x356628c8d5781fa 0x2c22889a719a5 0x83c28c81331ab2)) (q (w 0x73c17c49a78422 0x14644d881749ab3 0x357609983349ab7 0xcca6afc5f10ae9) (w 0x2940ba4d618582 0x26d46b04d63966a 0x35361878d4c9ac3 0x5c46b2c0530669))))) (q (q (q (q (w 0x22d41994d67825e 0x191434a48b582e2 0x35ae0f889b69ad3 0x1a26b6c36b1009) (w 0xf8605c80c107c2 0x178a45acd671169 0x1a541088d6f87c6 0xb646a48d718d2e)) (q (w 0x29ae4da8a6a9ae7 0x170a3aec5f50eb9 0x342c0d94d758422 0x14544f689a49aef) (w 0x84468549ed8012 0x35ee18b835a9af3 0x35be34a8d6f0d2d 0x40a6b9cd7306ad))) (q (q (w 0x327a6bec49115ae 0x2241284d7f838a 0x360e13e81c51b03 0x95a214c42914ad) (w 0x1a746c2c01f004a 0xbdc1798b351b0f 0x362e13c81b29b13 0x1a043f6820b0fc1)) (q (w 0xe9c5874d8d8cfe 0x364633986751b1f 0x11bc1b18b0f0cf1 0x134a6c9cd910cb2) (w 0xba6cac3c5024e 0x10f2007c399001e 0xcca017c43b06c2 0x10ee16b8aaf00ae)))) (q (q (q (w 0x1a74117823304a5 0x365e2038526887b 0xd9a6ccc57b0c09 0x173c34c4d9b94e2) (w 0x28062f58a009b3b 0x18526cfc93f0d31 0x2a626d0c5810bd6 0x16409c4da38a12)) (q (w 0x369e32886949b4b 0x14ea6d4c31706a9 0x1a7467e4dab885a 0x246c34b4dad9b56) (w 0x36c62e786949b5f 0x13426d9c43106cd 0xe9c2cc4db58252 0x22b2337c66f03ee))) (q (q (w 0x2a6dbc3a7073a 0x24341204db9878a 0x36ee26c8698921b 0x1a7a6dec3bf07f9) (w 0x1a043fa4dbf8bee 0x1a741fd4dc18fc2 0x17b430c43f987f2 0x664026806887f7)) (q (w 0xd841d080c1017a 0x370e18886788743 0x1f0c6e2c49d0f71 0x3726187835a9b8f) (w 0x34f607a8d3d18e9 0x18cc6e5c0df0585 0x26646a14dcd85ae 0xd8c1b284389b9f))))))))) (q (q (q (q (q (q (q (q (w 0x374e6e387b69ba3 0x261a6eac2d705e5 0xe7c56e49878bf2 0x9d41aa4dd7891e) (w 0x376e02982529bb3 0xbdc17980d70585 0x377e0e181b29bbb 0x23aa6f0c5f50d3d)) (q (w 0x376c12b48eb8426 0x19e1f380669bb7 0x378e0f981ef04ad 0x379624b86791ba5) (w 0xccc19a820f1669 0x37a62fc869e9bcf 0x236c3c6818b0fd1 0x37ae27688f891b7))) (q (q (w 0x37b629f84a1124d 0x14a26f7ca2f0a81 0x47c6784df1880e 0x28862528a209be7) (w 0x2482308c2330c21 0x17a438649218a22 0x25662fa89588e1b 0x238a59cc5eb1671)) (q (w 0x145c50f48e38a32 0x236e46d8cb2943f 0x3a659c5151a21 0x145c59b400f83c6) (w 0x2c8e3258b2283c7 0x1d9a047c51b011d 0x146466947678a2a 0x25b628c896c966f)))) (q (q (q (w 0x2dfa669c5151a1d 0x17e465c4d0f8a26 0x34462f48d509973 0x3562675c5f719d5) (w 0x14545524d518202 0x28c628b8a30954b 0x317a63bc51718ed 0x1a746a74c5f8a36)) (q (w 0x24060d889009a9f 0x2fc2475c5f511d5 0x144c5be4bf1800e 0x32ae2f48caa96fb) (w 0x35ca652c5fb1949 0x4b44f64d598362 0x1e0e1b0878293db 0x325a2e8c5e90ba1))) (q (q (w 0x144c6764c97948e 0x29c00280a899db 0x41c003810a814f 0x41e2848b0c8153) (w 0x2cb2085c51314f1 0x17ec6a74a798a1a 0x2cb62f98b68961b 0x1e0a5b4c4f31805)) (q (w 0x144466847838a26 0x334611785e29807 0xfba6a7c1930151 0x35ce1b5840900ea) (w 0x1f726fac99f06a9 0x284a6fbc86502fa 0x7c5c84a1394e2 0x1400381389723))))) (q (q (q (q (w 0x37ee26c84d09bf3 0xd526fec3bf19d9 0x10243d34dff8616 0x10243e74e019096) (w 0x37fc0d94e038f16 0x2cfe5198b3e9c0b 0x2a4a703c36b0ab1 0x1a0442c4a9381ea)) (q (w 0xb0c00381da9c13 0x212c1b5886e9c17 0x383e00f82f69c1b 0x31d2579c30d15e5) (w 0x7446c841198232 0x3d415d82f89c23 0x384670882f69c27 0x166270ac0570d61))) (q (q (w 0x41270bc56f177a 0x67c3c64e19800a 0x15ec4414e1b8fd2 0x2f5463a4e1d90de) (w 0x303c0b94e1f81ea 0x28942a04c0f82de 0x1a7a710ca550a7e 0x24fc3c04e238a2a)) (q (w 0x37640d947819a4e 0x119c21c853a9c4b 0x2df2713c36306ca 0x16c10b4e298806) (w 0xd5a10bc5bd0b76 0x73c0054e2b831e 0x102c41f4e2d9a3a 0x2344704e2f8f36)))) (q (q (q (w 0x38c604b800a91c3 0x38ce2fd809d1389 0x38d633982d705e9 0x179e2de8d390bcd) (w 0x38de433857b10e9 0x2f525eccbd90aed 0xf0c3514bd581ea 0x18d426b4e39800a)) (q (w 0xf940354e3b8a9e 0x124202ec05d099e 0x81c54e406b88d2 0x38f628484d287cb) (w 0x2a71fc3e700d1 0xa245f441218242 0x390e3a683329c83 0x1a62722c1b1132a))) (q (q (w 0xa3c4fd4e4789d6 0x392e2d786149c93 0x29da726c50b0d3d 0x177434c4e4f8572) (w 0x284c0e5854a9ca3 0x3956288869e9ca7 0x395e2ee8655185d 0x2f8a72cc22f0661)) (q (w 0x8da72dcc3103d2 0xba4198406580ca 0x1b540574e5d84a2 0x397e4ca81b28dab) (w 0x1962730caaf0365 0x102c4234e6388d2 0x9141aa4e658f46 0x9ec1aa4e67932a)))))) (q (q (q (q (q (w 0x198a735c3171cd3 0x2b441994e6d8af6 0x17ec4b54ad1826a 0x8442fa88d29cdf) (w 0x39ce28984d69ce3 0x134a73ac44f15ad 0xf1458e4e778252 0x39e64cc85c6963b)) (q (w 0x170273dc2ad065d 0x30722e0c5bf180e 0xcc2603c287051a 0x9c17b4e7d8572) (w 0x2f8c01282f49cff 0x307417a4e818572 0x6ca741c0250392 0x129c0824e859292))) (q (q (w 0x3a2616c86389d0f 0x289232ac6550d29 0x28962488495073a 0x3a2e1058e7d1201) (w 0x35bc32a8c6f0cad 0x178a746c2d918df 0x11b433a4e8f9846 0x847074e918c9e)) (q (w 0xe941d186789c1f 0xae415686589d27 0x3a5e0e782589d2b 0x170a73dc1251cf5) (w 0x383c0054e998bea 0x31bc11986549d37 0x179c11985bc9d3b 0x3a7e134878c8bcf)))) (q (q (q (w 0xbca750c0f905e9 0x11046fd4ea383a2 0xbd460f82f69bf7 0x3a960e58bd8983f) (w 0x2a3a753c4890209 0x15ec2ab4ea9890e 0x323e6478dc29d57 0x40417b4ead8b1a)) (q (w 0x3ac61b587e49d5f 0x19e2065c36b0195 0x25aa759c673191a 0x35246bb496b8bee) (w 0x19642348ad69aef 0x16ac10d4659991a 0x287275ac22f0bf2 0x1eb275bc05700b6))) (q (q (w 0x1dbc31d4eb9948e 0x3af61028cba9d77 0x3afe42081b91009 0xbca760c28f06a9) (w 0x1a0c4124ec3855e 0x1eba762c7bd0d0e 0x183c3394ec781e2 0x3b0460c83550d2a)) (q (w 0x19ca760c3550512 0x1a1c3de4ec98c8a 0x3b02766c7b11d97 0x162c6d74c839906) (w 0x14b434f4daf8cd6 0x18342a0452d8c26 0x186a306c69d06a6 0x14b430683590a72))))) (q (q (q (q (w 0x36bc34a866d0d32 0xd4c2a1452d9d82 0x193c348842d1b5a 0x14b42ed8a330ce2) (w 0x14b67608daf1d82 0x3b022a1c5e913b9 0x19ac617460d96ba 0xa24760861513bb)) (q (w 0x1eb25aecc830c1a 0x2d765ae8dad8bde 0x24fa6d7c9970f5d 0x14b40d18ecf8862) (w 0x1a54335861b112a 0x18341448c831d82 0x37c4d24ed189ee 0x4cc10483331ac2))) (q (q (w 0x1a742f68ed11aba 0x1a5433586151a22 0x35a41448ec10622 0x192768cc830c1a) (w 0x1d44234065843e 0x20943d182010486 0x1a0c410421f90e6 0x1b9c10f8ed38d0a)) (q (w 0x87e0dc82e50dee 0x207c76ac68510d5 0x5d407287af043e 0x87a76bc049043f) (w 0x8e476b82371a0a 0x18542f685eb0d3a 0x64c0c780650262 0xd6430d83dd0472)))) (q (q (q (w 0x3c43db40658512 0x341627b81a2843f 0x186c1ac80651d9e 0xbec34a866b1a22) (w 0xa242968ec10622 0x2d74641860d1ad2 0x19664186991da2 0x1eba0c3c1870f11)) (q (w 0x1c43c4452d843e 0x2d760dc89908c1b 0x320e40981b910d9 0x1342760c42507f5) (w 0x14442278a8d144a 0xe7c1d389209d9f 0xe6c1d189209da3 0x2c1e08dd69daf))) (q (q (w 0x248431d855f01ae 0xf642398a3d1cea 0x3b3c50e8ed106ce 0x113c28884d1151a) (w 0x365c03f88b8947b 0x3b6e2fd8aba9db3 0xdac76ec07f07e1 0x3b8607882e49dbf)) (q (w 0x90411e80410445 0x3b960c983589dc7 0x187e331861f0aad 0x23942ab8641149d) (w 0x229448787530cc6 0x3b9e15a8ba8949f 0x39f26a2c20b1a89 0x1d542ab4ee98416))))))) (q (q (q (q (q (q (w 0x3bae00f816e8eab 0xb9a776c267069d 0xc441794eef854a 0x3bce44f800a9de3) (w 0xbcc17a80250876 0x20fa21dc2d705b2 0x1fc4c84ef580fe 0x994038898c9def)) (q (w 0x283c3c788349df3 0x307473382f2941f 0xd546ec827b0366 0x3bf614083589df7) (w 0x3bfe19882e904a5 0x1242780c2091cf9 0x16d410d4f0381ae 0x6c451a4f05948e))) (q (q (w 0x17cc2898dbc946b 0x3c1e0e8843c9b7b 0x95a55ccab90f59 0x1c40ac4f09838a) (w 0x143c0cb81709e17 0x22d645a816e9e1b 0x702787c3c50b85 0x3c4611e823f0026)) (q (w 0x3c4e2b78de31c2d 0x36f25bbc12916ed 0x1b747884f1580da 0x6e42ab46dd8d4e) (w 0x2f3e5e7800a9e23 0x27da78bc215128d 0x2340b84f1988aa 0xaec57e863e9e37)))) (q (q (q (w 0x263e041898e95fb 0x1f4278ecd0717b1 0x1b6c0054f1f89c6 0x3c8608d8a4c8db7) (w 0xff256cc3bf15b1 0x19ca791c0850782 0x4443e84f258b02 0x14f427d84288fa3)) (q (w 0x144c34f4f278a82 0x28ac1cf86129e53 0x3cae1398d429457 0x1a7a796c1b505cd) (w 0x10543c14f2f8bde 0xd942748c38882b 0xc5433a47838a12 0xb4c4b04c398c92))) (q (q (w 0x34462c28d109e63 0x181c29385c51b75 0x1c0c38289991212 0x3cce5d1893e9b77) (w 0x3cd6362832902ad 0x134279bc9270a75 0x1a1c4284f398a12 0x3cf632286969e77)) (q (w 0x28ca760c2931d81 0xc541ab4f3f89d2 0xb8a7a1c1b31e83 0x13fc5194f4585f6) (w 0x27d27a3c53f0a82 0x2a5c5004f498a92 0x96c1204f4b8bd6 0x3d3e32586969e9b))))) (q (q (q (q (w 0x3d462e785e90c2d 0x12d25a6c4331699 0x246c29e4f53833e 0x357c2a785729eab) (w 0x3d5e46b823e9abf 0x33b27acc5d51465 0x276e2e189db00ae 0x3d6e11582330b7d)) (q (w 0x185c30c85df17e9 0x2fd62158db28bbf 0xb5c6c94db38bbe 0xb6434a4f5d9b22) (w 0x36266ed8d889ebf 0x30d27b0c70d170d 0x30d63858ec9074e 0x19442ca83a70ce9))) (q (q (w 0x7dc5814bfb97f6 0x3d8e1588ba89607 0x10c45004f658a92 0x199c22f86429ecf) (w 0x10c430c445f8cc6 0x163c1b34f698b06 0x308615d8c209ed7 0x2ce27b6c1c31bb9)) (q (w 0x39417b4f6f885a 0x2f427b8c15b036a 0x2ba27b9c64f0b52 0x3dd618885810506) (w 0xaaa7bbc3030f91 0x102446646f18de2 0x19e033814e919b 0x2f3245cc8b90a51)))) (q (q (q (w 0x10244244f79841e 0x3dee2928527093a 0xe00186c1022d 0x56c08bc8d70485) (w 0xcd246bc1fd0d83 0x95c3d64f7d845e 0x33606686f09eff 0xc04378c26f06a1)) (q (w 0x3c45608aec9f03 0x19fc33e88729583 0x3e0e1b589d090e7 0x3e163198635034d) (w 0x3e1e1b385910cf1 0x3cb27c4c09d04b1 0x1e927c5c6c9121e 0x3dee7bd8525093a))) (q (q (w 0x380e3ed8e0318cd 0x138c4418e0118cd 0x1e82700cf7b1c06 0x281e5038797080e) (w 0x380e1aa822b0669 0x1494208849d10f5 0x19fc42e4f7b8a4e 0x3e3e33f88149f1b)) (q (w 0x12ba7c8c4731d29 0x19cc2368f93874e 0xa4430c446d8cea 0x9dc12a4f958b1a) (w 0x1d244384f97840a 0x27243d74f999086 0x3e764e487b29f37 0x120a7cfc52d0f55)))))) (q (q (q (q (q (w 0x1fc0ad4fa18416 0x349669287409f47 0xc2418383430355 0x3e9613388d5069e) (w 0x3e9e43d85cf10e9 0x1a527d4c2c90199 0x1a0c423443b8876 0x390c1984fab9086)) (q (w 0x3eb625e83329c87 0x1d44e04faf8d32 0xc0c3c84fb184ca 0x16c410d4fb38f4a) (w 0x1bf47be84d500b6 0x4a434b83330d32 0x111a7dacc9b09ee 0x2b82223c05b0b62))) (q (q (w 0x1d43ca4ae184ce 0x3df432a4fb79056 0x3ee619981b30572 0x3eee43c868310e1) (w 0x365a7dec1ad1f71 0x2b127dfcae10e8e 0x23523a3cd970e8e 0x1a62562cd971216)) (q (w 0x1c4a799c69d1e66 0x149a270c4e109ba 0x243469f4fc189b2 0x72c6ee490d8372) (w 0x6d417d82f69f87 0x19e27e2c24106a2 0x39640d94fc78b02 0x3f261a186a69cb3)))) (q (q (q (w 0x1a36347868d1255 0x2ba2347ce810015 0x82c2de4fcb983a 0xcca7e6c69d1efa) (w 0x1a044114fcf983a 0x1a144234fd190fa 0x2b8e0288ae29fa7 0x37727eac5051a59)) (q (w 0x3f5e33c870b03de 0x30725ddcbbb0d2d 0x3327ecc6171efa 0x26ec1734fdb858e) (w 0x1a742a48ea49377 0x3f7674a86749d4b 0x3f7e28985150fc9 0x1fc278ec69d1e39))) (q (q (w 0x35cc4364fe18d06 0x3f960958b489fc7 0x32a7f3cb490a95 0x381a7f4c7870e66) (w 0x19fc4384e078372 0x12743334feb90fa 0xad41994fed8606 0x3dde7bb87da9fdf)) (q (w 0x3fc640283031091 0x1f3a7f9c4f70d31 0x116423d4ff58312 0x18243b087331fd2) (w 0x1274203857b0ff2 0x31ec47a47f986d6 0xd9a63dc5810b9e 0x30ec7c34ff78b22))))) (q (q (q (q (w 0x3fee14f82e69ff3 0xcc27fec6490ce5 0x18c43394ffb9ff6 0x40060be87cc9fff) (w 0x400e3f28d3f0fd5 0x21423bfc77f18dd 0x2132428c8550d06 0x1a0c43b50058a22)) (q (w 0x40260be87cea00f 0x1e7a805c11102b1 0x1e4a806c8671ae6 0x1a1c807c81f1ae6) (w 0x1a1c421500da01a 0x39b441350119032 0x21d2809c81f1046 0x1f8280ac8270d0e))) (q (q (w 0x1e2a80bc7ed0d0e 0x35ba80cc17d0302 0x39647d7501b8362 0x56480187e69cb3) (w 0x1d2c3a086cf0f0e 0x56474f87eea007 0x3a7e35b86cf0482 0x407641386811105)) (q (w 0x20a280fc6811041 0x1fd2810c6870cfe 0x1a1c4064df79bee 0x80443850239002) (w 0x19fc3fa50259046 0xebc26a50278fda 0x6bc0d88296a053 0x40b67e08698a057)))) (q (q (q (w 0x330e80c8cc30f19 0x406640c807f0fc1 0xbda2e3c5c70fe9 0x33dc411502f83d2) (w 0x32041568e4299ef 0x1e5a640c3550512 0x1fc2818c84504d2 0x1a0444050338d0a)) (q (w 0x19f441250358d0a 0x1f4a412d0351052 0x1f4440d417982f2 0x2cf462883328fa3) (w 0x207434088649053 0x6c43268d6ea06b 0x40e62368696a06f 0x60c3d9503b8ca2))) (q (q (w 0x2eee7288bbaa07b 0x1e2281fc1830f55 0x37725b0c18116c2 0x41060e585891d92) (w 0xa34143903b0365 0x40ee5f483570346 0x1eac0bec17d0f51 0xd5414981a2a087)) (q (w 0x444559504586ae 0x1ed43d8807f080e 0x20a2559c7a90f7e 0x2acc823c355180e) (w 0x374c82283570346 0xdac43450498a3a 0x147481d9048a097 0xa242ee8f32a077)))))))) (q (q (q (q (q (q (q (w 0x1f0a799cab30366 0x385c7d586011132 0x2ff42a785c51f76 0x307415c86991776) (w 0x3ee472c84bd05d2 0x14746e9869d1e66 0x40ec1858311061e 0x3f843f64bbb8a22)) (q (w 0x3ee611d85589e67 0x2eee8218bbb0f55 0x22c27ddc2690c0d 0x24740d94fe1940e) (w 0x1a5c3208fe10332 0x282c28e8dd30f86 0x31827f0c4f70d32 0xa244ec503b8332))) (q (q (w 0x1a747ea903b0bba 0xc3c2888fe093b3 0x2eec17d830b0622 0x1b3c7b882409fab) (w 0x281c8164f718d6e 0x276628e89d90466 0x149c3da84090f11 0x19346408ec49fc3)) (q (w 0x3f8426c86971b3a 0x276411c82970366 0xd541ab81990e96 0x1a6466487be93b3) (w 0xa3c503852709b2 0x3dc43a5876913b2 0xd540cc825b1422 0x27665dd8fd506ae)))) (q (q (q (w 0xd64185830f16c1 0x27645ddc17706ae 0xc3463c49d98f56 0x144c4ec87b29903) (w 0x33261438ee493b3 0x40ba7b8ca070a51 0xc3c1ab835502ce 0x61e0c387a89fab)) (q (w 0x6ca4ecc51513b1 0x144441e4fe1a076 0x412634087b0a05f 0x14446e9504d8f8a) (w 0x3c7c42c504f8a3a 0x138c3d44f1f8a22 0x138c42550518f8a 0x2d843d550538f9e))) (q (q (w 0x10242888798a0ab 0x1a143e0502fa05e 0x1ed282cc7b120af 0x144c503505b80fe) (w 0x4a47e7505d8a52 0x4a4701505f8512 0x8e40d1905f052e 0xd5c82690470a3a)) (q (w 0x1a747ec505f86aa 0x380409483331652 0xc44185905d205e 0x4142594c5290806) (w 0x413c2928b291fc2 0x417c188830b209a 0x380c7e74b298a26 0xd5c82381a30252))))) (q (q (q (q (w 0x1e6478587e69c03 0x380628e8e008fcf 0x1f14785c67f0f79 0x5627f0cbdb1fb3) (w 0x363473e502fa0b6 0x40bc3fa867d0fe2 0x1b3c0d98fe1021a 0x2ca43a58e010616)) (q (w 0x2342594c513209a 0x1d2c35b823f0252 0x2844503904f0a52 0x68c5f18c8f0a26) (w 0xa3414781e903e6 0xc3c1ab835504b6 0x413428e8b29035e 0xc2c187905491a3))) (q (q (w 0x23440bb835706b2 0xa340cc8d7a91a3 0x363620387be9653 0x3f862938e018f6a) (w 0x40be3c481810f55 0x23423b2c30f0ec9 0x3f8c42b48d18a2a 0x11d40714fe38f4a)) (q (w 0x3b620a3c147029a 0x23443d9414d81ca 0x408480f48d193b2 0x284450388b893b3) (w 0x32742c884aea03f 0x2d6a823cec90e16 0xbd4082905181aa 0x3cf282ac2b91d02)))) (q (q (q (w 0x208a82ec64508da 0x68a82fc8710d0e 0xd5414382331fe6 0x6c472b506186ae) (w 0x17a42e782169caf 0x2d0c72b854d20c7 0x419e00f8a50a0cb 0x21ce43990071101)) (q (w 0x4112440cc0715d1 0x39146ce83570286 0x307419981b30616 0x2d9a803c0651cae) (w 0x18d626984d70c6a 0x21de81089d910ed 0x276640f868710cd 0x13dc747ce8f0d31))) (q (q (w 0x35bc1468dcd0346 0x41160d6835706aa 0x36d41998d291909 0x285a642c12909ee) (w 0x34a617b84950052 0x13640ab88b71fc1 0x18fa7f0c4cd021a 0x3ffa834cef10ace)) (q (w 0x1584490455d8aba 0x15ac24a45619b86 0xbbc24585728ad7 0x157456185610cd2) (w 0x135a2aec44f20d2 0x3e46dc85619fc2 0x2fcc69480e50202 0x3ffe1878fe1889e)))))) (q (q (q (q (q (w 0x53a2b4c5690929 0x394c57d406180c2 0x3ffc82a4e53835e 0x2e145bf8bf31862) (w 0x152a618cee91a9a 0x29441888e4f0ace 0x323a7ffc2b905ea 0x21e271ac3111c6a)) (q (w 0x1d22834c87d0cfa 0xa467a506b80fe 0x124c5f7c75f17de 0x3f0a67ac4970922) (w 0x39047e54fc3835e 0x2e14439506d8622 0x1fc20388b8a0df 0x41c6429883d1173))) (q (q (w 0xd52722c2ad1c89 0x41d67429073980e 0x1d2c35b8f4d06a9 0x3d365088a070a52) (w 0xe0c5e2866f0ae5 0xadc17482090016 0x2fda337c333066a 0x323c2ca8363074e)) (q (w 0x2f161888ae9055a 0x2fde18781af1d59 0x170a756c37f0925 0x3cec40d5077842a) (w 0x186c4748d9e9e77 0x3d8c0d985dd0512 0x17ac032859714ba 0x392480345978d3e)))) (q (q (q (w 0x41742ae82f691d3 0x12da2aecec90ac6 0x12541ce8565174e 0x3f842fe50078922) (w 0x8e48388fe18d3e 0x41c6072834711a2 0x336c83090450365 0x322c6b7504596fe)) (q (w 0x3d8c8228f3a9917 0x14748388b7f0a96 0x1a62822c34711a2 0x2c4c24a50718b4e) (w 0x19146c84b138922 0x41ee49f8bfca0f3 0x124424a81b3073a 0x7a41aa507d889e))) (q (q (w 0x42061798ae920ff 0x374c841c44f1a51 0x421624b851d0e16 0xc44187907d1ba5) (w 0x8e42fe90850616 0x206a83ec69f0a3a 0x11a454c50858d0a 0x1a5c34c86570bc2)) (q (w 0x4216842885488d3 0x76c57480070585 0x19d43288ddd03de 0x1ac32b50879b86) (w 0xc3c347406b93de 0x3d8c54781b30ebe 0x15c2fe8ee90b6a 0x1a3e73e82b90666))))) (q (q (q (q (w 0x1a5a844c4c10d31 0x1a62845c06b144a 0x423e19a908d8286 0x30740d1822b0466) (w 0x301c0da8f4ca123 0x22027a6c2f505ee 0x39480f8881851a 0x3d3611c83551e9a)) (q (w 0xbd417b81e91839 0x41d4848501f86aa 0x31545f4831115d2 0x121c5cb8db4a0eb) (w 0x7cc0d18dc30952 0x36fc28e9075051a 0x2fa462a8b7f1c8a 0xc442ae869e972f))) (q (q (w 0x42465fb906ca0eb 0x424e774854b1c9d 0x101c29486270e81 0xccc11790888c4f) (w 0x422615c8e7d151e 0x299e013848b14cd 0x1f9a84ac233052d 0x16046e147d18fa2)) (q (w 0x425e8158be88fcf 0x182284ccd931bb9 0x426e2bd841104d2 0x377284ec02903b5) (w 0x3b2a705cae91c16 0x1e2284fc7b1170a 0xd54629825b111a 0xd1c468909ea143)))) (q (q (q (w 0x16a46e684cca13f 0x1a5c34c81e915f6 0x418427b87bd052e 0x147411c869f0d0e) (w 0x427c3d8834711a2 0x428e8268c5306aa 0x1a1c27b8bfd0f79 0xc2c18781b30f62)) (q (w 0x411a851d04d2146 0x2dfc822854b08ee 0x3644559859505ee 0x191483a8497074e) (w 0x234428e8ec90e16 0x1eac0be904d068e 0x374a822d09f2146 0x2fcc5bf8ab31fc2))) (q (q (w 0xd1c468851d0472 0x427c85187ab02fa 0x415c3d88ecb208a 0x13640a64fe18f62) (w 0x1ed4559869920fa 0x23445f98b7f0bae 0x428c3d5817d068e 0xc3c0d9909f0f7e)) (q (w 0x3b2c8268fe10616 0x5f63d890570f62 0x25c6806849d12e1 0x3a12559c26918e1) (w 0x2fcc7854fe19c8a 0x40363e2834711a2 0x41542a58ea90d99 0x2f8c618894905ea))))))) (q (q (q (q (q (q (w 0x1f02754c3110572 0x403475490458cfa 0x234411c87c50f86 0x3f82754c17d068e) (w 0x2f8c0e582b917e6 0x411e78081b29fc3 0x3aa40bb8c550f85 0x252472981b29d53)) (q (w 0x411461882b91c8a 0x5f41a388d10472 0x415e75487c50cba 0x41147278c310a95) (w 0xd1c4688239201a 0x1f14754865d02fa 0x31840d94c31a0ae 0xd5c185830f1d53))) (q (q (w 0x2eee5dd8c30a01b 0x2c72618d0470015 0x41164398bb91a3e 0x2162476c8ed047d) (w 0x2ea474250478cfa 0xae45f18e5b0ace 0x423a82bc3550d3e 0x23a414b90950456)) (q (w 0xd5c0d1835520ae 0x415e34187bc91d3 0x1f041a388d117e6 0x3d345cb8c84a0eb) (w 0x8e46e1901f092e 0xd5c0bb834711a2 0xa5cbc17d1776 0x56c0dd8045018e)))) (q (q (q (w 0x1b3c12090a102b2 0x1f0c84d87690d6e 0x1efc83a87bb172e 0x7a40f9828f17c6) (w 0x4ec03888e9035a 0x147411c81a30f12 0x96c18f834711a2 0x2eec1ab817706aa)) (q (w 0x33ec7e5400382fa 0x1fc68787b48277 0x39140fe810d11da 0x301c0d983310666) (w 0x5dc0018287051a 0x8e41aa835704b6 0x9a4476400382fa 0xccc0fe87bf021a))) (q (q (w 0xae473e908914ba 0x1f020ddc0710d3e 0x6040dd88e98d06 0x3a2c3de834711a2) (w 0xc3c18581b30622 0x6ee0018bbb02fa 0x13643da814d14a1 0x1efc34c8dbf0ace)) (q (w 0x422452e822f0a96 0x410c474869f1cfa 0x1ef40dd87892076 0xc4418781b31d16) (w 0x23445dd80030616 0xe3d5817d068e 0x21da0a6c0ff2105 0x403c40c417d970a))))) (q (q (q (q (w 0x425c64741bb9036 0x2eee0408cee972f 0x33be00581d51a39 0x2a7a6c0fb16f1) (w 0x3f2e7a681191e42 0x3272807c1311d9d 0x113c73a8b131636 0x29455b800a9637)) (q (w 0x76c69e4ab780a2 0x4b463a4c9d800e 0x32746818172a0eb 0x179430d507d81fe) (w 0x1b3425783611d26 0x39047788e5b0b1a 0x29c407f831120da 0x391452e8fff1426))) (q (q (w 0xae434f8b43170a 0x1e9403a88488bcb 0x420e04a8174a0db 0x39d211ac2351c7d) (w 0x8e45074e3f8a22 0xb362f882cc941f 0x3da24ebc51313ad 0x14347a94e758bd6)) (q (w 0xed62f983b49ea7 0x395a7b4c5fb1f11 0x6347904f8980ca 0x2eee28a8bba9e43) (w 0x38e2847c0d7113d 0x291c6bb4e398be6 0x3dd62c68f749aef 0x3ef26c4c69d1b11)))) (q (q (q (w 0x2d8481e4fbd8362 0x2fde0328bf696c3 0x1a5a822c0092089 0xe6c1d0509f89f2) (w 0x389e2328e268743 0x3f5a75dc2bd1d75 0x5fc77c4fd78626 0x410618990409df3)) (q (w 0xcd2647c311191d 0x146483e50a18986 0x428e0c78766a0fb 0x23824ebc5f313ad) (w 0x411441248e18a1e 0x427e325909ea08b 0x3f5a51bc3a3146d 0x6bc8204fd7835e))) (q (q (w 0x399e1858e66a083 0x7926d9c28b1b65 0x411400541e58312 0x3f8e7f18848a14b) (w 0x3452853c40907d9 0x179483750a980aa 0xd1c4688003209a 0xcca2f2c2390a3a)) (q (w 0x42ae15c82f502be 0x3ba4199815f1ffd 0xae48558d4d0d3e 0x234482688732157) (w 0x4292856c003068e 0x234485580fb01ea 0x42be001904d068e 0x5d470790450149)))))) (q (q (q (q (q (w 0x42ac0c98b7f215e 0x8e4001834711a2 0x23448558873209a 0x42ae001904d068e) (w 0x115c233836517bd 0x4cc85550af934a 0x3072855c003209a 0x42b4099833317b6)) (q (w 0xc82690ab061e 0x7c854800aa157 0x4cc0b8816f18ea 0x2344001904d2156) (w 0x396c1ad50a9868e 0x234411c90a91fc2 0x3f86855904d068e 0x353473e822b06b1))) (q (q (w 0x42ac7f090a9215b 0x35940054fe1a09a 0x3fc17a82b71c1e 0x17f2854c13311c6) (w 0xadc337800b0136 0x1a7c1998b5100a6 0x19be47180ff066a 0x42ae09982390a9e)) (q (w 0x42ac0d9813317b5 0x2344854830f0616 0x17948268003068e 0x3f9419945e59fc2) (w 0x35341888f012126 0x179415c8a5105ea 0xc8268fe101fe 0x3c062d5869e8bcb)))) (q (q (q (w 0x8ac156877f0caa 0xd1c46883350666 0x8cc3bf4fe18bca 0x407a7f2ce450caa) (w 0x3f840af8fe51d16 0x17941aa80030472 0x347402d84d69fc3 0x7a40f9867313a6)) (q (w 0xccc70181b3056e 0x40ac0998355066a 0x8e41aa8fe100ca 0x64c2f2834711a2) (w 0x335c6ae4d1d8006 0xc3c18583110caa 0x34762f280031a3a 0xc3c1858e8b0365))) (q (q (w 0xd5c1ac8c551fca 0x34762f282391a3a 0x1e4a7f0d02b1d39 0x31c27f2c8231922) (w 0x424e1348c718af6 0x208c40f88270f26 0x21fc84d886aa153 0x1a144cc87a310f2)) (q (w 0x42ae292887f8e8a 0xefc503887f0a51 0x42a485584d909a6 0x234411c906517e6) (w 0x3b1443fc5e5068e 0x374c0c981771a3a 0x3b12855c51d0006 0x6bc3ba50b19a3a))))) (q (q (q (q (w 0x42cc14b8354a167 0x64c68e8239025a 0x240400190ab02be 0x6ca855c5e52162) (w 0xc3c18590b11202 0x2332855c5e52156 0x23360dd88190f0e 0x42ac832d0651d89)) (q (w 0x17941a388d10472 0x24046a683571a3a 0x37fa855c5e52162 0x35cc42350b3a056) (w 0x421434287a310d6 0x14a43a087870376 0x2dfc8438a07092e 0x8e40c990b117e6))) (q (q (w 0x3474001834711a2 0x179485580650622 0x6ee8558c5502ee 0x219a68ec2b91545) (w 0x40543cf88712126 0x5dc842d0a90d0e 0x374c0dd8d1d0326 0x429a843c51d0006)) (q (w 0x424e3c9881900ea 0x1e7c42180751f31 0x1741d790930d0e 0x3cec23e800b0882) (w 0x14a43a087870e66 0x3940b2815f01f6 0x72c6df82f7140e 0x8e40d68219210e)))) (q (q (q (w 0x34740c9818f02ee 0x14746e9834711a2 0x1760dd800316aa 0xdc7ccc3690759) (w 0x4c43c0857907de 0x33bc5598075000a 0x2d543c988231032 0x1d043c3851d005e)) (q (w 0x1e02853ca070a52 0xfbc01681311f32 0x1d40578cef0af2 0x21c4421825b1566) (w 0x429c34383550f3e 0x1d2c3a086bf0f0e 0x36fc503802f0a52 0x5dc5aa805d210e))) (q (q (w 0xd1c4688d1d0326 0x374c25885e50376 0x4212016c51d0006 0x3f9202ec51d1ba6) (w 0x1e063c9882304d2 0x1a1c3cf8fbb10e1 0x190434a85c50f02 0x1d144cc90151162)) (q (w 0x1746df8a070a52 0x64c0bb802d05f6 0x6ec1a388d11a3a 0x14740018dd30bca) (w 0x1764668792805b 0x1e7c421840912e1 0x17434390151e76 0x64c0bb8b431a46)))))))))) (q (q (q (q (q (q (w 0x6ec1a388d11a3a 0xb428e80031ba6 0xdac7dc87f8805b 0x1e743cb857b1a7e) (w 0x17650387990f42 0x26643fcd09b0f75 0x2112466c5290e8a 0x23344b8c8691ae6)) (q (w 0x233629487410f0e 0x2d56429909b109d 0x26647f1805d119a 0x1d043a28787111e) (w 0x2dfc5c28a070a52 0x374c016859b17e6 0x64c0bb861d0a3a 0xc0dd834711a2))) (q (q (w 0xb4188905c805b 0xb62f281bb0a3a 0x359c466c22b0435 0x4214677ce7d06b2) (w 0x234400181bb005a 0x424a6b3c239068e 0x1e0641087810b3e 0x7fc1d887090dbd)) (q (w 0x8fc1e6836d0382 0x1d41f683ef0482 0x9a42be8c910383 0x1e7c43888431566) (w 0x405479d87810d0e 0x1d2c3a086b70f0e 0x15446df8a070a52 0xb467782df1ace)))) (q (q (q (w 0xd1c46880030376 0xa346e441ff8472 0xf36185835686db 0x37ca384ce2b030d) (w 0x61c1ac82970462 0x374c0ff8709061e 0xc2f2802d0a3a 0x1d940d941ff8472)) (q (w 0xf340ff8765912a 0xdb40d941ff805a 0xc0ff836d9992 0x7020ffc02d079a) (w 0x2acc64888410afa 0x2d544b882692136 0x223c4cc8fe300ba 0x1d043a286b70f0e))) (q (q (w 0x281c85485290e96 0x22943328fe280bb 0x148c3a087430f0e 0x2ff461f84d90c82) (w 0xbec1878359052e 0xb7c503805d0e12 0x2dfc347859b0c3a 0x2e146e98bf30d3e)) (q (w 0x179401681bb03fe 0x14741a388d10006 0xf34001836d0472 0x157461a405d805a) (w 0x174188806506b6 0x14740dd869f005a 0xb62f2834711a2 0xf8c33784c11449))))) (q (q (q (q (w 0x19542a7869706aa 0x42cc07f806b1fc2 0xb476281931a3a 0xd1c46880030bca) (w 0x113c589405d8472 0x152c0e0cba70377 0x17428e800301fe 0x1794016834711a2)) (q (w 0x7fc227900683ff 0x1a7c28e800301fe 0xb41a388d100ba 0x2b3c80f405d8bca) (w 0x1dd22bece8b03ff 0x6cc43f830f17aa 0x64c859857d02ee 0x240411c800301fe))) (q (q (w 0x33d42f2802d00ba 0xd1c4688bf30afa 0x3fc0c990b300ba 0x8e42f2802d0006) (w 0x113c58d8a168afb 0x2fcc34f857d0cdf 0x234428e805d16fe 0xc01680ff068e)) (q (w 0x6b42cb8e5680bb 0x7fe5c28e4503fe 0x2b3c17a8dcb1a51 0xbd43058cf88afb) (w 0x3e242be830b1bfe 0x7040ff869f1a46 0x1745c2851d0a96 0x1794016800301fe)))) (q (q (q (w 0x2d0c11c834711a2 0x1761a388d100ba 0x3fc80f81331c05 0x12541fa869e8383) (w 0x36c06f88e31ac6 0x70416180070012 0x42cc07f831105ea 0x41e20ffc19300ca)) (q (w 0xbdc0ff869f0aba 0x8e402e831100ca 0x17941a388d10a3a 0x176001802d01fe) (w 0xd641198b6f171d 0xf3432a8ce906ae 0x340c1878e1e83ff 0x157607f817320fa))) (q (q (w 0x15745f8836d156d 0x5bc0b983cd03fe 0x387c74d41ff81fe 0x3fc0b7817300a2) (w 0x15762278b9086db 0x5bc0b980510016 0x401c64e457d81fe 0x7fc34f857d08a6)) (q (w 0x7fe1b6830f01fe 0xdb418783cd0365 0xdb418881ff112a 0xc2f2802d00ba) (w 0xd1c11c851d11a2 0x1760cb87b8805b 0x1c8c69f41ff805a 0x216c44b80750c12)))))) (q (q (q (q (q (w 0x2dfc5f9883f1c5e 0x8e4442868710ba 0xb43dc436d8f36 0x182e33e87c48b2f) (w 0xda408547098f82 0x1e0675887ea8eeb 0x20867748d4d20a9 0x19fc34087bd0f62)) (q (w 0x19fc3cf487f8f8a 0x9a44b8c7a7112b 0xccc0fe810d11da 0x3fac4b58a111cfa) (w 0xae45098a5d0a96 0x2ade11c88771c8a 0x1a7c55b88212099 0x1c242cb819f0f56))) (q (q (w 0x1eaa410c17703fe 0x1dfc4fd4ab783fe 0x195419a8cd7045e 0x2a641f9869e8eff) (w 0x274c577853b099a 0x13ac09a8a7b13de 0x8e4722877f0caa 0xfce76288210b2e)) (q (w 0x37424fdc36913ad 0x27bc32b853b1882 0x42cc32bc4eb14f6 0x20841f98239170a) (w 0x1e4a1f9c597033e 0x1ec258dc7a30d0a 0x8bc7234b558d0a 0x39f419980570436)))) (q (q (q (w 0xaec6d24b6f8572 0x2e3e31f84d1099a 0x2f5611c8b6f1d99 0x1ed4088836b12f9) (w 0x1e243dd87b10f7e 0x9a46e74bf18f52 0x213c41e86cb0af6 0x215c3cc87d110a6)) (q (w 0x2fcc5c0868f17e2 0x6740cf8bd5170a 0x2adc1f9869f0b2e 0x20840ff81770472) (w 0x10e47c8853a83ff 0x2f4c6878a33167e 0x7bc2c88ef110e6 0x8e48488b97178a))) (q (q (w 0x165c0ff819f0622 0x2fcc43943f3904a 0x1f9a1f9c3f30f33 0x386480f47d19956) (w 0xccc701821b056e 0x346c34c4821866a 0x17f441ec4eb0f06 0x1a6255bc3550472)) (q (w 0x2adc2758a7b1ee6 0x165c1f980650d3e 0x1a6255bc1ff0622 0x2f844e98b979846) (w 0x23b40fe8cbb09d6 0x434508864f1e66 0x20844b5825b1916 0xc440bb823906aa))))) (q (q (w 0x1942cb8197033e 0xfcc0ff8ab717e6 0xfce55b8bf31d8a 0x21fa410c31120a9) (w 0x21fe1f98597032e 0x14dc3498f591d99 0x208443f870b0c8a 0x65c0ff831107e6)) (w 0x9a43cf41ff8b2e 0x38821f9c201204a 0x1eaa410ca550872 0x87f956a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,869295344000442415),(7,145141507874825),(12,846849518089030855946956030024),(22,106115153797167),(23,1080987069898670224),(24,62870636635062723996123271),(26,954875282531164297),(46,106113677910112),(48,8117346601489736564875),(50,139104932995265),(51,586850075887736166076705276042),(53,74962440810696296556298390),(71,932332544577454225),(83,927837191354318991),(84,117659959279767),(101,6937411062853300203674309803769935),(102,34456525915544701768908806),(131,129207717478605),(133,129206576603334),(139,1292558934397468686),(140,8191178615430451536019),(144,842259452384067718),(157,596756619291466620428480790696),(159,386576056749472643801173466243810168381466),(160,8966176087794957631635),(163,6641548528797816602764),(166,601708380518645410687492743327),(188,8264843959342521901073),(190,138554640154810),(195,85771571437601),(211,9187577560622870315190),(213,222104838832168),(221,74962366942655208425685142),(224,7932969249239876427935),(235,71939609680754869359984774),(241,1040450275608510671),(242,4612122915974116999197),(255,8191318245162452525103),(267,71939794188743396533059756),(271,117651435413527),(273,18438037404183536125165574),(275,1058448728716075162),(282,130302598029450),(330,7084346957107501006992),(332,1080969475564880016),(333,9187577558973267247304),(336,17833685210871661313736710),(358,1094503917571096746),(359,7626493056676983223126425174900808),(362,116560246251666),(431,216059672625224),(438,5030592245943910275366760963596335),(440,827042477460455760500823244872),(464,497712046973484638866670493838),(469,1508763056686546982),(474,8670969627573977489550),(486,106115154485408),(489,1058448728715903115),(492,121510599155912),(496,435806883542358030672054009992),(498,8892389086209204658342),(505,594281947880267333963476230187),(508,936862535504150670),(509,1085495067505451184),(522,8781686130709462900941),(523,132505379938511),(524,8265082711157211136016),(528,1085491219147604166),(532,123709286916241),(534,132506252378321),(541,1139540460647669941),(542,1067475718978773158),(546,12618090908207934595091),(547,130305953980587),(559,931043344219167655751412285492),(560,102266796220470),(564,5132063721132004328706643062063277),(566,9187577550176570228920),(577,1085496717980573866),(588,279805884750272098667825020966),(593,136903762043084),(600,136354476007638),(602,8302034753246746378385),(610,79172421296209),(621,71939646596776410427867342),(623,8855274911783164182555),(624,1837521980522823709),(626,4575211411229903487004),(632,14832697501),(634,12987070831177165439005),(662,117659958239255),(666,133604824416456),(673,1139543212648317098),(686,1094496769671291015),(688,4868328013730050108696248717664278),(692,69823841904471627846181014),(693,72241841117653475872006294),(702,73450434864331985341636754),(715,123158255820847),(718,194621410746467),(732,71939757259213806973010062),(736,1090000867967975594),(739,911200037070355696843114283038),(742,37480722275684918531293224),(744,8892389116998885998797),(751,75264524673627467636146349),(754,1135013221251162159),(755,76171182144862937689759914),(768,34156139369260888915304480),(769,7600923336362504347663),(773,2064499),(774,79167991570447),(776,130307833077937),(783,931039112868091513011654033446),(785,4316799350066922192914),(787,2332756910304692370853152015638560),(794,5111768931523644527173116307595418),(810,1139547061408858292),(811,5132063721132225748185072585310352),(812,76171366630310925731004551),(813,9298276039463033012434),(823,41210997086672451072756371199694061718),(827,1121530463204868153),(836,1837536825339363386),(838,37783396393906147640672288),(839,42041764586515112497630545053251723438),(848,213856219643910),(849,589328980125787104889837568134),(850,216055242899462),(851,213308745809960),(852,34456525915544702910005266),(853,222652312666118),(854,224851335921670),(855,224853617901608),(856,8781442908838840983698),(857,3023169),(858,3514655),(859,3547439),(861,3350797),(862,3514641),(863,3547409),(864,14206428078128464511811598),(865,3416349),(866,3383583),(870,9187573042176412975271),(871,3547423),(872,1801508028320399418),(873,216057524879400),(874,111526358554691710335696904),(875,213310893555784),(876,3187015),(877,8191345274454851862662),(878,6125540256393235927987932551790632),(880,162183602864200),(881,1445681871819456526),(882,8486511180284925698087),(883,3481903),(885,34155991687194967395319822),(886,3186995),(887,8191142586633432547467),(888,11806208971938969419793),(889,3383607),(890,2548015),(893,3547447),(894,136355885244595),(899,3547457),(900,2064626),(901,1139547611231617208),(902,132506923581645),(903,3285347),(904,222656742391880),(905,224306009833544),(906,3318087),(908,1058442130840871051),(910,8781492448984833540251),(911,36573289955642605348159528),(913,3023183),(915,3481935),(916,3514703),(919,3187027),(921,3383639),(922,3449175),(924,3514711),(926,100957481266335730660638790),(927,963870385950048399),(931,34156139369260889183739936),(932,34155733468823776722681870),(934,1053937981860438171),(936,3023207),(937,3449191),(938,1400676665629884454),(942,1058448728514674830),(943,1035943925054292115),(945,13873091075089707499576),(946,1085473625350766752),(947,87971601817742),(951,14161502355),(953,36574286124867380446691360),(954,129206576603207),(955,36574286156398625823326246),(958,34156139261156903793066016),(959,5132063721132004198084110382956698),(960,8486430102296889712670),(961,1089994819244777677),(962,626472622171621152804904214728),(963,3383631),(967,864786795631353905),(972,138554707337438),(1000,616566986015765835073273209015),(1011,9187564043225643098295),(1019,6715398548333900587023),(1020,111229661451817474295455761),(1022,8265010638716746334254),(1027,9150593984536427307062),(1040,5030631860934739919246071394730128),(1042,16913416378),(1044,102816686727346),(1054,626470808745980225566837170353),(1064,133056612188246),(1081,16913416426),(1083,16913350842),(1087,86871888756769),(1088,569510755641982378827278827665),(1090,8264925050529462878257),(1091,14832836817),(1092,8781650092016033931406),(1093,911181903773496907051444265040),(1094,11142049619144025038865),(1095,3383655),(1096,2629919),(1097,1445673074652561430),(1098,128652525150224),(1099,9150621011627119288416),(1100,126451958292585),(1101,129207381934287),(1102,6420237140058287759494),(1103,102816283811987),(1104,8966117537701803770003),(1105,1292568830941724704),(1106,3449209),(1107,299615645461891771489036132384),(1108,36574286156377732283760672),(1109,1117015867454554321),(1110,1094503917638443206),(1111,3383599),(1112,36574286124865180886564896),(1113,13872496542763753201752),(1114,999901932352168090),(1115,2892063),(1116,279803768576604364068803043350),(1117,36573843430029008950460454),(1118,36574286196931022469922886),(1119,3481959),(1120,100617260703894),(1121,119311240405195),(1122,71939277598836844201033870),(1123,1139544862318485724),(1124,116562259992721),(1125,1117024664621260968),(1126,1053939631262097546),(1127,11142297321521979711530),(1128,1004403328727646255),(1129,1071959527463968938),(1130,11806425149669892284448),(1131,51683312953622706023219214),(1132,71939572589095693147291782),(1133,1008911880251637793),(1134,1020099166546597742856454406176),(1135,1094477525801844870),(1136,1013406134097330321),(1137,968374535870169230),(1138,11437526296992653131814),(1139,1135043461982617785),(1140,1982571),(1141,1062978716488294539),(1142,14508844018487257410519054),(1143,837771247731761298),(1144,139104596893867),(1145,995401079087431744),(1146,1139543212648366288),(1147,914316493377355804),(1148,123709823385754),(1149,1139547611231568050),(1150,9335137999664885547210),(1151,1445673074652528654),(1152,1139547061408850093),(1153,842269349062525062),(1154,842273747377537158),(1155,8191286710067912761498),(1156,3514721),(1157,2892097),(1158,255041945181199821217651351566),(1159,3449143),(1160,1292586425543950368),(1161,36574286156395326617550880),(1162,123709890896079),(1163,1139534415280070816),(1164,1040449725382910154),(1165,139103322218696),(1166,1139531664957218976),(1167,139102114128026),(1168,133605160050886),(1169,1445681871819423758),(1170,113810124980367),(1171,123709286916303),(1172,87421577478278),(1173,36574286084320138514333728),(1174,2629943),(1175,1292563332980850710),(1176,1292563883072208918),(1177,2810143),(1178,26599578080260235488083990),(1179,2547999),(1180,1035929630799093894),(1181,106114617548960),(1182,1040432131183337622),(1183,16980353224),(1184,2892119),(1185,9150593972441799458873),(1186,106114953126063),(1187,12550750347),(1188,869297544769192109),(1189,12550815883),(1190,1589797059895279630),(1191,29319845722916825407553568),(1192,999901932284985486),(1193,8781708627814328426662),(1194,8191142586083341156491),(1195,8191196638075298168971),(1196,1062978718233223343),(1197,932341340804694166),(1198,14899863727),(1199,98416693690502),(1200,132504104665263),(1201,102816619585650),(1202,1139547611231699122),(1203,842273747645841542),(1204,1094504467595583658),(1205,15503990991),(1206,118208238706835),(1207,87421577412742),(1208,138554169753616),(1209,1589814654229069838),(1210,76473745654665222811222200),(1211,106114953109664),(1212,1139547611231748312),(1213,2744607),(1214,34155069304946488477171729),(1215,132504104657056),(1216,4827763193918320733557128191672454),(1217,120960373612683),(1218,1044962120432017583),(1219,1040432130981970062),(1220,8486340029205837258813),(1221,13208413754460270542886),(1222,19647110820264355939139598),(1223,8781492448984833335435),(1224,14508844000472858901004302),(1225,74962293218737005958398120),(1226,102816619602090),(1227,26296202859679909463449614),(1228,3481969),(1229,1914091971019407408),(1230,1135039063399211180),(1231,136351858475181),(1232,11806208971939372072977),(1233,1089973926376145066),(1234,8634076141075893010570),(1235,968376735967305887),(1236,842273745968119942),(1237,1035929631336022183),(1238,932332543839166602),(1239,71939277589826895831220359),(1240,968361341193633926),(1241,118208171532426),(1242,102816753819802),(1243,98967926169768),(1244,71937986182618902122774670),(1245,16624574905800796888285198),(1246,1918659564040838266886),(1247,113810124955694),(1248,19647258394225192691040270),(1249,100615985488010),(1250,71939277558301695017074823),(1251,71939720181062681064751242),(1252,136343804387383),(1253,999920077649698975),(1254,1139543212648243404),(1255,85222285721734),(1256,13208332681418425950255),(1257,1103514963975757970),(1258,1071985919098314891),(1259,129206509420686),(1260,128658297012326),(1261,8781708649256885764235),(1262,9335174030111037399213),(1263,7084261359569871495198),(1264,1035925232752582790),(1265,96217938935951),(1266,1139532765609935048),(1267,999917328333758611),(1268,8191322753710150467718),(1269,109411541598346),(1270,1053955573241077907),(1271,1117027414004408500),(1272,1445686270402904086),(1273,19647258430258388293386262),(1274,9335174031210683580598),(1275,999920077649698963),(1276,1071952929991499918),(1277,129206508961863),(1278,1103514961828012178),(1279,16980344941),(1280,1085497268072218825),(1281,102816283967647),(1282,842272098110234792),(1283,1080977169931051089),(1284,1693488158186602552),(1285,1139543212782157992),(1286,12617969311018801094687),(1287,1080969473349263407),(1288,927828394320977935),(1289,9298276039463032750258),(1290,69521425950599287017750671),(1291,69521425950599287017750662),(1292,116008879734918),(1293,1013428127551529110),(1294,133605092835482),(1295,1040449725315760270),(1296,123709890961623),(1297,999917328870465671),(1298,8191349782456284315798),(1299,8191349782456284356758),(1300,8929296117045168758982),(1301,74962293218737005958660295),(1302,134704738697353),(1303,123709622509772),(1304,8781618568468245332103),(1305,136904298930380),(1306,136352328261805),(1307,1135044011537080521),(1308,15101305032),(1309,1121515066820534441),(1310,133606300901530),(1311,69519986937908557633470598),(1312,8486326530506415587462),(1313,8855306449626147848336),(1314,7121280982050149761170),(1315,16040878255),(1316,1099011915781652655),(1317,1116998822675251360),(1318,8191075032088930558091),(1319,8539496118570289373311757392994342),(1320,1094477526070509718),(1321,1013431976446238880),(1322,9150598492536249622688),(1323,1013426478418329745),(1324,8818557098109831831712),(1325,1094477526070542490),(1326,16175194339),(1327,1013431976714641568),(1328,139104060383445),(1329,126447528566823),(1330,963886330949066886),(1331,119310837670039),(1332,12987016787981636993041),(1333,842274846687944858),(1334,1094496769738989718),(1335,1139539913240846490),(1336,133605831123122),(1337,1094498969164882074),(1338,91819019985034),(1339,9298276039463032791218),(1340,1058469621786099919),(1341,16980541665),(1342,136905573990569),(1343,999917328870744214),(1344,1400655221998616608),(1345,15772401742),(1346,1292581477406097430),(1347,26599578134303431016529942),(1348,118209782145162),(1349,1292586425544015904),(1350,122059885224090),(1351,1094498968359362743),(1352,869296445190447279),(1353,828762948898119827),(1354,8302034753246612430993),(1355,1071983718934585510),(1356,8634076146573720010956),(1357,16926990841650492131688462),(1358,1085464278964977830),(1359,24181431311140196295327758),(1360,72543851211628798608523421),(1361,12550815903),(1362,8670992147220174094495),(1363,9187564047074940551344),(1364,1544788004408262688),(1365,29319698144468883111936022),(1366,70729761424860112020193434),(1367,134702725243050),(1368,29319698112917294823981078),(1369,34155991763778151293124625),(1372,932338592696614958),(1373,8781650092566124912779),(1374,1139541563380875469),(1375,29319698112943136233275424),(1376,26296202859679909463449626),(1377,134156727894231),(1378,279803768724178326555694850080),(1379,26599578080272879938953242),(1380,8966176068551893532811),(1381,71939757254709658328088714),(1382,55917283791708376690819104),(1383,869296445190471852),(1384,122059348205715),(1385,123709890822301),(1386,999886538786586657),(1387,999917878962176135),(1388,8781708647057929658503),(1389,34156139369260889183813712),(1390,69521425955105635693084872),(1391,589328980125787105439929417928),(1392,111225344855148633803726895),(1393,4665506392969185958954791938908294),(1394,75264635363109005894017224),(1395,1121520017039089872),(1396,8486331036855090659496),(1397,5030594721826793206153856572547272),(1398,10551929453568162258970),(1399,1067476821644869837),(1400,75264487744112722557165768),(1401,136901614297260),(1402,13208413754460270772294),(1403,824256049930616982),(1404,29319845722928921511723030),(1405,869295345343209638),(1406,1094498966614499475),(1407,9187550532427432263849),(1408,101716839465128),(1409,8781690634856899731625),(1410,1121529913046130869),(1411,708168805971185380394702995487),(1412,1121530463808970968),(1413,1139547611231781084),(1414,8818512056613516525702),(1415,1080992019110232231),(1416,1121529911972389045),(1417,74961665957369359715942550),(1418,29319845722928921377816598),(1419,1121528814004240556),(1420,29319845686895725909377038),(1421,133053390389264),(1422,1058467972317143179),(1423,11437373169657520209951),(1424,74962293209729256948105416),(1425,139104530301141),(1426,36573843362462369485094944),(1427,1139544312227045589),(1428,1121502421430018193),(1429,132503232192657),(1430,9298240006267967496396),(1431,8191160601031942029459),(1432,1139544861982859464),(1433,100949475365906288218857546),(1434,98416425255046),(1435,118208171499662),(1436,1121528814205984976),(1437,10551893412126692425745),(1438,101167352135815),(1439,9187577550725185020087),(1440,968361341395058830),(1441,16175128798),(1442,76171219038350535755956428),(1443,842260551895761030),(1444,1040432130444902538),(1445,4206335084793312657414),(1446,8892344075504718160017),(1447,1013431975707648145),(1448,1053937981860438159),(1449,4888650045273050160963861810184224),(1450,1523827),(1451,1040449724778430602),(1452,828762948696940713),(1453,133603213631642),(1454,255032272593907155633241767950),(1455,34156139369251542462447686),(1456,6641625096034969722911),(1457,1071985919097937995),(1458,139102986608851),(1459,76171182144862937690120394),(1460,16980467917),(1461,12953452601),(1462,999917878962077719),(1463,76473524262211138555928750),(1464,15201256648396795215928),(1465,12655605966224877092920),(1466,33853797224871843798024232),(1467,8670969634720937631901),(1468,8191075032088662122631),(1469,8191327264458147061898),(1470,129207381917903),(1471,15772401871),(1472,15772426447),(1473,1139547609688015048),(1474,16175161566),(1475,1139547610761756872),(1476,122060555313227),(1477,10552235715936553009183),(1478,34155991687204313848217632),(1479,4929185149688613406765976476958876),(1480,999917328870269063),(1481,29319845722916825340444701),(1482,1589819052812550214),(1483,1139532766281089229),(1484,136354476007629),(1485,8892402627248079315142),(1486,1085494518957662409),(1487,132504104468625),(1488,1085498367919333575),(1489,1085498367919333552),(1490,12322934001327489499150),(1491,1139544311555875029),(1492,1139544311555596466),(1493,123624987840968476690931730),(1494,103375628089503363965288518),(1495,1094475326778867880),(1496,116008611299462),(1497,86322065784966),(1498,41210997049530320405625330495590383763),(1499,1058467972987961483),(1500,1058467972988231819),(1501,87971601719435),(1502,1071983720075436198),(1503,9335146996966924705946),(1504,1053953924913266859),(1505,12550815901),(1506,41875732786451682312077987517155360936),(1507,76473450479736795956920521),(1508,29319845686869884500394006),(1509,1139543212648243401),(1510,102815746990219),(1511,1058448727306551430),(1512,8929224051753341321418),(1513,1090000317541171405),(1515,12618036865563303231567),(1516,71939609680763667063554182),(1517,129205167038618),(1518,968384434159108234),(1519,70730351792729715171868810),(1520,599233709365916787164931801292),(1521,1094477526137757862),(1522,968361341193699466),(1523,8191327264457543041159),(1524,136902151168176),(1525,71939646596776408078729384),(1526,1139544862318362829),(1527,599232500034174211926862971030),(1529,15772475614),(1530,132505379938449),(1531,9187568552321285021865),(1532,1094496770006950035),(1533,626472924366146514227314466984),(1534,139103993299117),(1535,139104932823221),(1536,102814740201606),(1537,1040449725516693654),(1538,73148830697834615089316020),(1539,7121285486199533084817),(1540,181970382438406),(1541,1121529912375042229),(1542,102816619602074),(1543,8191075032088662130822),(1544,1121523865061089449),(1545,1121523315305275561),(1546,1121523865061040297),(1547,9335174030111171870889),(1548,1139547611365474472),(1549,9335137998015416770772),(1550,842273747646120104),(1551,8523238036351483216022),(1552,133605830877331),(1553,130307027779789),(1554,1139547611231625431),(1555,7600923311624432263215),(1556,3911052058430999183366),(1557,999914029798981786),(1558,1121529911972421813),(1559,139104597450925),(1560,73449143448129988866490502),(1561,819742003734659211),(1562,76473745663680668939780273),(1563,129207180632271),(1564,1121529912375124149),(1565,9335174029561080512725),(1566,113809252556943),(1567,139104597401773),(1568,134705946730703),(1569,1121530462131069129),(1570,1589832798117167152),(1571,1139539913442230472),(1572,9335169523761758757043),(1573,1842034374364004401),(1574,10551929453568162258958),(1575,102814740267142),(1576,12550627462),(1577,106115221397649),(1578,136902151168160),(1579,1094503914618151051),(1580,8966117537701804040339),(1581,1121529913046376658),(1582,1094496768799236243),(1583,8781582533071002132619),(1584,106114483224721),(1585,1661881594719895584),(1586,8486466149785069477952),(1587,12987052816778589241376),(1588,139104395952333),(1589,130306356682952),(1590,1080994218401956009),(1591,76473708765688922161709228),(1592,299615645461932316529529192465),(1593,1094477524124123270),(1594,8191178615430451511443),(1595,1094493471136932041),(1596,1139547609419415733),(1597,9335174031760842121447),(1598,9335174021314206367904),(1599,139104530170037),(1600,1139547609419407541),(1601,9150620988537844391975),(1602,9335142494467010289821),(1603,1121520016837714127),(1604,626472924403076050965243756749),(1605,1139544862251368625),(1606,1135041812513890484),(1607,76171514204269011489185972),(1609,106114953126033),(1610,116009685147786),(1611,68613440138143526198296711),(1612,999914579554689183),(1613,12550750365),(1614,569519520206555588055367147667),(1615,8781442908838572466311),(1616,129205167055002),(1617,1094503917571219669),(1618,69520872399639044158505094),(1619,8781546491630270398599),(1620,122060556288147),(1622,614086269754247219197479911584),(1623,133603213615274),(1624,1117027412326662344),(1625,139101778206877),(1626,133603213394067),(1627,1121529913046163637),(1628,1040428282691272873),(1629,12550750355),(1630,9335092949373081411738),(1631,13245271208861257801798),(1632,1008906933858443360),(1633,711654512695975969),(1634,1139532765609918618),(1635,72846562281873423809978566),(1636,106114483216529),(1637,1661885444017373222),(1638,9150670557827942441133),(1639,8265082710607321956496),(1640,1080994218401956011),(1641,116009148244110),(1642,8966135548799832473746),(1643,130304208887976),(1644,71939720181062681064857742),(1645,133605831139506),(1646,8966135551548611543186),(1647,102816082509963),(1648,1040432681274695830),(1649,1008928376214077536),(1650,11806208973588706598929),(1651,72542670417323005469524112),(1652,968376734960574611),(1653,1040455773166624934),(1654,1071970524324905102),(1656,1139498677192310924),(1657,1040449725651321031),(1659,8855274904080005603375),(1661,132504104665261),(1662,8892402627797768110256),(1663,1445686270402904102),(1664,8966189605742343676070),(1666,9335061429120404799632),(1667,1071983720074961031),(1668,8523395679932774949014),(1669,1071958427885191337),(1670,1139527267850453146),(1671,1925327),(1672,9335137998015349260457),(1673,117659959222411),(1674,599230082293228958457462407307),(1675,599230082293251476455599259787),(1676,13873054991866326212696),(1679,1089992620221554834),(1680,8929296117045101379750),(1681,16175055055),(1682,1589827849979445286),(1683,9335146998065966678170),(1684,569519521387309359251695526038),(1685,68010268703105896915665053),(1686,139102986543277),(1687,1049465171377447046),(1688,1035947225669755014),(1689,9187564047075276095689),(1690,1139544861915381928),(1691,9335151511013455913098),(1692,1071985919098724522),(1693,1139547059328016539),(1694,8191178618729053544595),(1695,12322888959833724805134),(1696,9335169526511208620205),(1697,13577312602188029493265),(1698,9335124487216131694765),(1699,102816082665626),(1700,102816753819818),(1701,833262149740863630),(1702,106115288719532),(1703,7896075758342134489233),(1704,968374537145409671),(1705,8191322730618527391891),(1706,601708380518645410685210747014),(1707,8191322738864864575623),(1708,76473413397078220452782240),(1709,7932816108707785031814),(1710,12550750367),(1711,1089998668676251814),(1712,8929066406522781909138),(1713,4503205017412707021638867528794246),(1714,102814673133707),(1716,139104933011692),(1717,101716906614955),(1718,7600878270131204579382),(1719,1139544862251368620),(1720,76473561182699992212930731),(1721,100949106403997718168330257),(1722,8781708649256550097071),(1723,8375664084311025746090),(1724,8781708627814932406441),(1725,1121502421899878560),(1726,67103352950441142543171730),(1727,8781442908838773792903),(1728,6494042137350181625991),(1729,788223404620783751),(1730,1071953480082710663),(1731,1004399485672153223),(1732,8228076619823022727334),(1733,1085466478122492072),(1734,131947905556559),(1735,1080992019110371495),(1736,9187577558973266985127),(1737,623997044361407791257462669479),(1738,1058467972987986059),(1739,12987016787981905813536),(1740,13577348635934797389872),(1741,1094498967956816050),(1742,139104396075228),(1743,16980476104),(1744,1121528814205984944),(1745,8634089657372602122444),(1746,7490215850328657715346),(1747,139104932954293),(1748,136902151110825),(1749,8892344075504718643412),(1750,16175194158),(1751,55009334778163521982291982),(1752,139104597450987),(1753,9187564047073665196177),(1754,999920077649698973),(1755,1094503917571219657),(1756,129206240559238),(1757,97025631585535377879203872),(1758,129206576603278),(1759,15503966415),(1760,138550948642846),(1761,1121523865061171383),(1762,123153423212631),(1763,136354474958935),(1766,134704335896755),(1768,1080981022584717456),(1769,136354475982937),(1770,1103483076057931942),(1771,70428415494743934782554318),(1772,106115221545133),(1773,1071953480082833547),(1774,8929061902373466046630),(1775,824257699600760999),(1776,15772401839),(1777,1071984816164249742),(1778,1044958273215070297),(1779,842269347921715334),(1780,15503966383),(1781,123705796829338),(1782,68010268698602847581364384),(1783,8302034750498034778272),(1784,12987016787981637378080),(1786,1116998822675218605),(1787,9298167906338033598497),(1788,837756402579759239),(1789,122056126210131),(1790,1071985917823238286),(1791,106115154485424),(1792,131955220553809),(1793,869297544769151130),(1794,869295345209016488),(1795,108202698242195238399959087),(1796,138552827101243),(1797,599232499111769452597506064552),(1798,9298194954321929101383),(1799,101167351849095),(1800,75264635363083714307678358),(1801,1094475325906346131),(1802,8781442908837834277003),(1803,74962256325246109491724454),(1805,7121168378859754864656),(1806,9298276032309361516649),(1807,8191183131674529751187),(1808,74961702850856957110714528),(1809,1949855),(1810,869295895233290408),(1811,72543851211627149206864016),(1812,129207381909585),(1813,106115221414045),(1814,6789226074074862731402),(1815,8265069165717538734161),(1816,932341339932188806),(1817,8191291231260732743815),(1818,76171514204269011489185942),(1819,9150639029324163661929),(1820,71032878404550149320851595),(1821,8634098665670831399066),(1822,123709823729818),(1823,133605160050823),(1824,1121528811319910573),(1825,1053945129088696492),(1826,1053945129424298158),(1827,16980476129),(1828,132504104657065),(1829,72846562340433964538658987),(1830,15973753047),(1831,76171477315281164759933111),(1832,139104395952301),(1833,623996742166819333808791634089),(1834,1949911),(1835,1139547061408899245),(1836,9335056906830354989224),(1837,73450729886136926427553966),(1838,56524108186546687029100686),(1839,842273747176341672),(1840,1103484724587085992),(1841,1135041812513841332),(1842,8929151952371149840465),(1843,7121285486199667286183),(1844,106115221545129),(1845,136902151102633),(1846,13872496542763753201720),(1847,15101190319),(1848,129205167063215),(1849,115462614106266),(1850,1085494517279621265),(1851,999920077112828061),(1852,15680295474736128458800),(1853,6899906541816393212043),(1854,133603213631658),(1855,896317493198766215),(1856,1094477526137757831),(1857,6899911046515666509959),(1858,7121285486749356015784),(1859,75263934283211826116313222),(1860,1094498966681591986),(1862,626472622319213125292392915116),(1863,76473413581745049245991084),(1864,1139547609755197624),(1865,136903225057464),(1866,9298262511619103187123),(1867,8781474434036232470663),(1868,1058470170803429546),(1870,76473708765688922161709233),(1871,8782877617357913024862267493269518),(1872,968375087236792467),(1873,1040432681274720431),(1874,4929207435329514336233676187443334),(1875,8228225224865152647302),(1876,869293695404605585),(1877,13208413754460270772262),(1878,8523395679932774998166),(1879,968375087236694151),(1881,9298280542513306992820),(1882,1076490618572988554),(1883,133605092581515),(1884,16040878126),(1885,134156727574675),(1886,102816082665619),(1887,8486430115490425069607),(1888,1085495067438227601),(1889,828762948898177171),(1890,16242262202),(1891,100061396852759),(1892,1139547611231748280),(1893,1916987),(1894,1917114),(1895,133605092442262),(1896,133606300901577),(1897,15704998003),(1898,133056342835259),(1899,133605092892873),(1900,279803768724178316658479456278),(1901,8191291231260732776587),(1902,12322780866295170981919),(1903,100949106358957323512569887),(1904,11437373169657520111647),(1905,6125438744705404038538038238920710),(1906,106114684543121),(1907,1139544311555645621),(1908,1094503914618151085),(1909,8191075032088930541703),(1910,11806425149670160719904),(1911,11437247068317056942099),(1912,1121502422369714342),(1913,842270996987723910),(1914,8265069139324829949967),(1915,23878056036510077672480790),(1916,2398328957001978265617),(1917,869297544769233071),(1918,106114617442449),(1919,71937986182620551457398954),(1920,130307900293291),(1921,8191327264458147258515),(1922,1076485117055426698),(1923,8744797145060078903469),(1924,8781442908838773768327),(1925,1917053),(1926,1013416029702013070),(1927,1071985919098437771),(1928,13208337187768711438383),(1929,614090803816416128956676489358),(1930,129206576603151),(1931,15772115083),(1932,1094496770007195795),(1933,8191142586633432547473),(1934,69823805015486530030190735),(1935,9298163401634934923350),(1936,999886538987937931),(1937,8781650092566124830859),(1938,1121530463808970936),(1939,8302034751044568981649),(1940,1949903),(1941,13577312602188029632529),(1942,1396207697397170198),(1943,16175055023),(1944,1085473625216540847),(1945,133056611729438),(1946,15237276345301798739990),(1947,8302034753247350784207),(1948,123709823795354),(1950,139104933011676),(1951,136904298963161),(1952,136902151151776),(1953,1121502421631434912),(1954,1396217593001820182),(1955,9187491980683265704093),(1956,9335174031210683621558),(1957,1085497268072161446),(1958,8191178615430451437703),(1959,139104530170069),(1960,1139543212648169648),(1961,1013430876330533009),(1962,9335065933273479315616),(1963,1292559484488859662),(1965,1071985917487882413),(1966,623997044361407791257462661287),(1967,139104060121269),(1968,76473745654671270997672136),(1969,1139544311555612853),(1970,9335147005214604058805),(1971,1085497268072161425),(1972,932341341542989959),(1973,1085495617529675945),(1974,73146875104243433854066857),(1975,9187564045975429062868),(1976,106394327491063442544721952),(1977,42041886293353041827052630464945422550),(1978,75264524651099022461124785),(1979,9150404801458388541468),(1980,102816082534539),(1981,871584749912597875665628561425),(1982,130304678666394),(1983,1071953479478657070),(1984,11806208971389213605905),(1985,108202661326189092844003375),(1986,9187573052623585460403),(1987,9187451442788792991913),(1988,1139543762806513837),(1989,1292624905967648790),(1990,128657893859424),(1991,138550679789622),(1992,9298262516566905512115),(1993,1049461873044013268),(1994,9187564047073396727953),(1995,8781492448434943303822),(1997,136351656190009),(1998,136352327213111),(1999,117659959279639),(2000,1085496717980688557),(2001,10551893420373096783894),(2002,1000352270272777440785355505693),(2003,9335169524304802873450),(2004,35365286342613526883942406),(2005,133056612122702),(2006,122610379088050),(2007,1139540463063621810),(2008,23878683284360327426474001),(2009,9150404794861318774800),(2010,1139547057717362845),(2011,7600923328665922953231),(2014,9335169496821240537242),(2015,279807093454708262015361998880),(2016,1585388571379499040),(2017,8929264565456276480169),(2018,6491118844266153468700924303376398),(2019,1121528813870317752),(2020,14314966168712985772061),(2021,8191178615430451536017),(2022,8670987650767372263578),(2023,842273747176325274),(2024,138554572750960),(2025,133054732025915),(2026,1004408832058007711),(2027,9335174016363987919017),(2028,2064618),(2029,34456636623030741790441478),(2030,623997043402050974995499638963),(2031,14965915678),(2035,8634098644228005576842),(2036,1022572930636008767783925579855),(2037,138554573144176),(2038,113643491624268673533354039),(2039,133603213615258),(2040,9150512902143969075257),(2041,16980476061),(2042,7600761173241754034209),(2043,1121524414548639913),(2044,626472924366146531820909822121),(2045,11437823592292419944470),(2046,1121529913448792245),(2047,623995230861970862932915314838),(2048,7084252339176946802719),(2049,7160260107192243054133586220498958),(2050,123160268374102),(2052,7600761173241753772063),(2053,10551803340134145040398),(2054,106115154313361),(2055,1094492917622554763),(2056,128656686399566),(2057,931005871798895159290219675704),(2058,136355146842232),(2059,128655343992862),(2060,7600896314764337471503),(2061,1139544862251368629),(2062,138555109621880),(2063,7121285486749557293206),(2064,16912957547),(2065,128655344189494),(2067,138554169868318),(2068,120960373178443),(2069,1080963428250927248),(2070,12987647368346131365920),(2071,86871083065377),(2072,8855364976073895190575),(2073,133051510644766),(2074,138553499009120),(2075,1139544312495554741),(2076,9335174031759701098680),(2077,106114483200145),(2078,105559626096671),(2079,86867928686625),(2080,9335174024610325127337),(2081,86871888371745),(2082,1135040161904246923),(2083,138552827338838),(2084,1523837),(2085,8855473044873370263623),(2086,2064570),(2087,136354407915609),(2088,1094477526070386835),(2089,9298086840441269624910),(2091,1917043),(2092,1982650),(2093,113252852031503),(2095,131957100331120),(2096,9335061413728785637534),(2097,76473450479738993033724076),(2098,76473708765689471112265902),(2099,8965959893569615552647),(2100,138554707411056),(2101,279803768576604378913216659487),(2102,9150512881256066572303),(2103,138554707419358),(2104,1139542113136697564),(2105,7121285486749557350545),(2106,999899733328912531),(2107,8781708649256550097035),(2108,76473745663680668939780263),(2109,139103993135277),(2111,106115221495975),(2112,8486371569801828384942),(2113,8191286701271417012363),(2116,9335147000263848943789),(2117,5132063721131561575318178948874390),(2118,1139540458902626459),(2119,12550594707),(2122,8855504605810728960144),(2123,75264487577461392254812304),(2124,5111783787408652625982233968566452),(2125,111225640025575111036100625),(2126,1035937327380496551),(2127,139104530211029),(2128,121509659500714),(2129,106113543676046),(2130,9298249006319590850694),(2132,41210936217145906895905963693830430752),(2134,8965986917367678427296),(2135,599233709365889761165228261514),(2137,8855306450726129352848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546779,get4 s2546779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230e29f88c317a1 0x2ad60d781f3191d 0x2ade43086851039 0x397a5eac1ff06ad) (w 0x195474e85d719ae 0x14f44f7869697e3 0xd645f88ab709d6 0xf340168bd5061e)) (q (w 0xf343b281ff0e12 0x2f560ff8c5503fe 0x323e73e822b1a99 0x4132648c40b1a7d) (w 0x7fc1ac8357191e 0x1a1c40e4c8f97aa 0xc3c1ab4cab90ba 0x26dc1ac4cef83fe))) (q (q (w 0xdb267ac3cd1cfa 0x217c40e81b3050e 0x13ac48e436d909a 0xd641b681b3109b) (w 0x2f541e68cef19ea 0xdb60ff8c8f005a 0x24763d2906d1921 0xdb25eac4eb0a7d)) (q (w 0x7fe0ff83cd0eca 0x1eb21b6c27b0f59 0x7fc1b647658bf2 0x94c1088824991f) (w 0x32463d681c30bea 0x254e0e185f512a5 0x323c43981ff1921 0x2c04481a2991f)))) (q (q (q (w 0x397419a81370252 0x32461028ebd1aba 0x2072677c2111cbd 0x209240dc81b093a) (w 0x33d61aa827519de 0x33d41a98e711049 0x21cc0ff87ad191e 0xd645488356991f)) (q (w 0x2a460ff8c8f0f5a 0x330c3cd81790fd1 0x323e0ff87ac82f3 0x393c5098e6717c5) (w 0x1a7c15c87ad148e 0x33d64a287ac9987 0x216267ccde110ed 0x1eb2681c865093a))) (q (q (w 0x7fc6618d1b99f2 0x19f443e4a919522 0x347633e88829987 0xae42a58e451425) (w 0x21a4134879c9acf 0x3a8462b800a9b93 0x359c7748d4d1d02 0x353654887090572)) (q (w 0x2db26b3c2ad1bbd 0x26545094b6d86d2 0x1a7c15c8be3049a 0x37842a588731c9e) (w 0x7a47054d4d9a9a 0x165c3d64dcb9bba 0x372e8158dca9b9f 0x1fbc26f8b3b0f41))))) (q (q (q (q (w 0x41c5178adc89bf 0x35348244df3889e 0x65c0cf84de9a9b 0x6bc7b644df82ee) (w 0x6cc1468e2e9c33 0x35366a687c49cbf 0xc3c7e147998f32 0x40407c8c309d17)) (q (w 0x17e47ff8e531c8a 0x30c65f9869f0572 0x21da729c44f0999 0x35343cc8bf31862) (w 0x3e3443247999522 0x30c6343879e9523 0x422a6a6c30f1c31 0x335c19882eb1a76))) (q (q (w 0x3a740d683550bc2 0x39143bf8c6f0caa 0x195c5e781a29c33 0x40407c88812166) (w 0x24041a981c1203e 0x7063cc8c8f1c32 0x195e1aa8dff159d 0x323c70c89010382)) (q (w 0xc3c5f841c18f32 0x7041ac83cd06ae 0x422410d41c18f32 0x15c5bf854b1103) (w 0xae473e868f0666 0x7063cc81c10d3e 0x395c0d9830b0275 0x15c440413b9c92)))) (q (q (q (w 0xae473e854b0666 0x1e640e0813b170a 0x3a7412389948277 0x335c0b08e5c8383) (w 0x37fc18786550efe 0x57c178468f86aa 0x3a7460e83331cce 0x1a3c1a9827504f6)) (q (w 0xa0464281a28d1f 0x1a3e3cc813b0d1e 0x20f42758b9717c1 0xbc406a89d30d1e) (w 0x30741998e670ca6 0x9d413d8e9d1916 0xbc63cc813b06a6 0x17ec64884eb08d1))) (q (q (w 0x37fc18781b30d3e 0x4ec3cc82f106aa 0x33bc13d895285e3 0x34ec50a44699202) (w 0x335c1988e5d05d6 0x37fc18786550efe 0x1a7c2fd81c106aa 0xf3474e41c188d2)) (q (w 0x11a40e082f106b2 0x38120e0c7990276 0xbc672482831a82 0x9341028afb0365) (w 0xae473e854b1752 0xbc40e08de10d3e 0x3b1409dc7990276 0x372c0cf8ab68383)))))) (q (q (q (q (q (w 0x195c3d6802d06a6 0x1e6409d81c11202 0xf34567835685e3 0x1e640e0890105e2) (w 0xbc62758b8e8383 0x6ea1a9cb5915d1 0x152c5d380ff032e 0xbc622782f08377)) (q (w 0x6ec655819d0a96 0x4ec3d681ff005a 0x266a0ddc7990382 0x56c83086cb1cbe) (w 0x1fc2278d2901ca 0x217c41f87e9112e 0x11a612d81ff005a 0x67453d863105e1))) (q (q (w 0xd4c158814d08d2 0x2dfc0bb879906aa 0x4ec3d681ff0376 0x394337414d8382) (w 0x198c3bd86cf02b6 0x225c03f8c3f0c82 0x218c41f87e90366 0x41c4178446990be)) (q (w 0x11a40ce865789d6 0xbec185830f00ba 0xb40dd8b7f029a 0x1a7c09d87ad03fe) (w 0x1760bb87990382 0x14fa0a6cc9d0af9 0x245c49384a51236 0x152c2fe8cab174e)))) (q (q (q (w 0x4ec3d681ff005a 0x1e6402e81c10d3e 0x11a602e83568377 0x195e3d6865703fd) (w 0x1a6429f84292129 0x192c3dc86570a02 0x1a7c01683591a6a 0xc3c0a681bb079a)) (q (w 0x7fc0e0805d08d2 0x1763cc813b0f5a 0x3b320a6cfd31031 0x40cc3f041bb9bc2) (w 0x11a634288228383 0x21ec429849d10bd 0xdac2038aaa8caf 0x1dfe40e88190d1f))) (q (q (w 0x1a1c421868f10b9 0x206c413468f8efe 0x17409d81ba8eff 0xb3e45282ce80bb) (w 0x32aa26fc19d09bd 0x1eb4016805d170a 0xbc4832483d8276 0x2e142a58197033a)) (q (w 0x1eb402e879903fe 0x1744bf883d0276 0x3a7202ec05d1e5e 0xf341ac8357215a) (w 0x2dbc70c8c8e8277 0x373c3cc805d17e6 0x1745f98ec4907b 0x2a2424a4881907a))))) (q (q (q (q (w 0x1344266856500b2 0xbc622784eb05e2 0x1eb40ff88810d3e 0x1740cb819d107a) (w 0x34f241ecdcf0f32 0x3fc2be84530ad6 0x1eb40ff869f05e2 0x1745f9883d0276)) (q (w 0x7fe3cc88811b9e 0x14fc1ac86110d31 0x373c41e81ff0a02 0x37a43cc805d17e6) (w 0x17602e8b4300ba 0x7fe22783c50ac1 0x2ed2178c3c51439 0x15ae2298c590576))) (q (q (w 0x1f8a2bec4071a7d 0x76a308d03d207e 0x4d419941ed83da 0x1e6641290a5056e) (w 0x284c5f1824d155d 0xae45238a491c9e 0x152c6068a12907b 0x2942440c2b91592)) (q (w 0x22024a9c2b9147e 0x41440058105025e 0x1e6434f883d12a6 0x17ec3da4799a09a) (w 0x387c49c8d3c907b 0x61a4bfc00b1273 0x266e08c8173011a 0x290251fc2150669)))) (q (q (q (w 0x21ca524c2b701f2 0x1e64524800b1e2e 0x2202544c8731bc2 0x2a242b5800b026e) (w 0x1eaa440c7990a3a 0xf1407280ff0ac2 0x15ac5bf800b0cde 0x147443b8e55089e)) (q (w 0x15ae4408799104a 0x184449c80ff181d 0x1e6402e856b02ee 0x32a22b5c88119f2) (w 0x21471c466f877e 0x220602e87b28f33 0x123449f841f07f1 0x2141e08e7309a6))) (q (q (w 0xcd41048fce9513 0x15ec5598788956f 0x345c3da4afb8f76 0x1edc00487c10c4e) (w 0x3fc5ad87bb0af6 0x5d40408afa8c4f 0x56a313c7ad0c4e 0x1fc46e8b598d8a)) (q (w 0x1ed25b7c267080e 0x1eac544cb6f1512 0x240828afb01ca 0x2e3e2e2869a96df) (w 0x1f0419a821520ad 0x1eb43138b6f12a6 0x31444d488810ad6 0x23740388b588c4f))))))) (q (q (q (q (q (q (w 0x2a2413384c50f12 0x374c07f84c58f56 0x2a2609b80e50a3a 0x34325accd6502e9) (w 0x1e1c46e4b6f86e6 0x1ed4203807f07de 0x2d643d5844916de 0x124c1b4849104ce)) (q (w 0x4dc24b851d1ba6 0x374c524800b1512 0x1eb42b5851d0c4e 0x47445a46279102) (w 0x5dc0c486110f52 0x189e440805d0c4e 0x3e9429284630e21 0x229437f87411166))) (q (q (w 0x1b24362840d081e 0x1efa46ec1571562 0x319455546278c4e 0x20cc71c882b080e) (w 0x2acc3ca80810d0e 0x1eb441888170af6 0x2a2607f87b701ca 0x2e4c76684d9176d)) (q (w 0x3c8413387b10f52 0x3fc6e98a8915f6 0x189c3d6851d00ba 0x1ecc07284c49513) (w 0x15ac02e8a89020a 0x1e2a262c0090f5a 0x134c26c84f71726 0x1e2e3c987970782)))) (q (q (q (w 0x134c22084d915f1 0x26241a74a8989ae 0x1c1c4cc888b1062 0x1364293874b0e8a) (w 0x1e3c5038cb309a6 0x5d4040809500aa 0x318c304478f80ba 0xf0c2f983fc9117)) (q (w 0x4448014af9810a 0x20ac29287cd080e 0x1e6426c84f70c06 0x20dc1e28ecf09a6) (w 0x1e5434386851066 0x20da3ccc7e31566 0x12743db8ecf0d0a 0x20c440b857b0f32))) (q (q (w 0x14945ca87b68f33 0x110426c8369143a 0x39cc26983f91d8a 0x1f361e0808515f2) (w 0x136427b8b930f9d 0x1a1c42183c509a6 0x101c3c587cd1032 0x99c559888b0806)) (q (w 0x113c5f7478b8af6 0x1edc3e6c4910926 0x1eb43c58497093a 0x13dc4c4894e8f17) (w 0x41ac420483789b2 0x134c1d783c1129f 0x3b5257cc267106e 0x12743db8491089e))))) (q (q (q (q (w 0x207c3f58af9092e 0x13143c787990f16 0x189c3d6856b00ba 0x18445268788898b) (w 0x13140bb87b30316 0x31d430844c580ba 0x2a3c7c1770f17 0x125c24e87b718b2)) (q (w 0x5047664799a0b2 0x50600587b520b2 0x2be61df85f31595 0x50257dc54d1d8a) (w 0x15ec133888b080e 0x189c3dd87990f5a 0x2a0a0c881098a 0x13140a081770f16))) (q (q (w 0x40043f1414180ba 0x1eac46e87a8898b 0x36f43cf478b81ca 0x1e6685487970d0e) (w 0xbdc4f081ed0179 0x100c203878b0f32 0x229c559888b05f6 0x12c133810d0af6)) (q (w 0x1ecc02881270262 0x50402e87ad0c4e 0x56403f88408097 0x1bfc22786c51c72) (w 0x1a141a784cd10d6 0x27643f58989106e 0x99c086804b103e 0x144093813100b2)))) (q (q (q (w 0x15ac3d686270f66 0x2792025c14100ba 0x3b340ff844f18ee 0x1f3407287ab20b2) (w 0x12c24b849d0f6e 0x189c0a080590262 0x12443db404b8ad6 0x22f20f6c497093a)) (q (w 0x15142a586410eea 0x7fe57d863f0c76 0xd3c26e82cf0e01 0x1f3c342833f1726) (w 0x36c06e81ff1032 0x25bc5d9857b0272 0x100c203840d081e 0x99c345857b1116))) (q (q (w 0x1fac1d7894e83ff 0x3740968ca91136 0x7fc00589d9106e 0x7b20ffc7ad04ce) (w 0x12c0ff89cf1432 0x15ac31381410f66 0x46c3d4404b80ba 0x7fc09387c683ff)) (q (w 0x2c09187c683ff 0x6240c181ff12fe 0x5043d9804b02ee 0x20ca025c7bf00ba) (w 0x50640b86871bc2 0x9b42ab859d1b31 0x1a9c36f874f037a 0x1a943568309060e)))))) (q (q (q (q (q (w 0x229445986670d42 0x1d143a1888f1332 0x3c3a0dec57b0e82 0x337c0dd41ff8426) (w 0x3b6c42042cf8096 0x1002206c403080e 0x112c31d459d8bf6 0x50609b81408c4f)) (q (w 0x1d3e2fd85f50d1d 0x6f429484072021 0x1d3c80b80ef01d2 0x8e428e85fb0bea) (w 0x6f413b8f708e9f 0x3d8c07780e90366 0x152c80b8ec50d1e 0x6f611c851d05be))) (q (q (w 0x17142a28ccb0c09 0x70c0de85bf1d32 0x964351825b036a 0xb7c3db874f0d62) (w 0x3942b041bd8af6 0x405c762844f161a 0x16434f85fb0bea 0xb3c02581370262)) (q (w 0x1edc24e81bc8ac3 0x1740a081310ac2 0x14402c803b0012 0x12c167813700ae) (w 0x96c3be41418ad6 0x49c35885c51312 0x276420685f50b7e 0x15c09b81411062)))) (q (q (q (w 0x17400482cf00b2 0xadc19c41418096 0x23a43de41bd8422 0x152c6108ec4859f) (w 0x2c6c2088ada881b 0x16ec26c80910b8a 0x17d41df8ca90d46 0x2d8c55f45618a9a)) (q (w 0x534203836b0c02 0x5362fa854d0ac2 0x2c4d48de10819 0x1dda2b0c1410096) (w 0x19040da82fb0a8a 0x18ec17c82f50c7e 0x3b140a687b68ad7 0x5346878a16829b))) (q (q (w 0x7b42bd856b1d8a 0xbd43208acc829b 0x48c43589890c76 0x534418881f0d0a) (w 0x35406e813503da 0x5042b0800b01b6 0x1f1a091c04b00ba 0x50626281890306)) (q (w 0x18420a6c4f709a1 0x7b600581770dde 0x1740f6805d0f1d 0x1ea20f6c1230096) (w 0x13163d9811b0312 0x3544cd45618c22 0x15862b081770016 0x174025812303da))))) (q (q (q (q (w 0x1efc091805d0c22 0x13dc3ed404b8f86 0x6f60de800a8247 0xd9a0f6c3090de1) (w 0x173c515456b8f0a 0x9fc0e182528d1f 0x174c66646b18bde 0x16c0048d148ba7)) (q (w 0x1a5a378cd5d1352 0x3194415474f85ae 0x12c5c282ce8eeb 0x21ac34188668eef) (w 0x1e2e5ad8ecc8f0b 0x163e2c780350759 0xfda3c5c78b0eed 0x2e143c5478f882e))) (q (q (w 0x37431f478b8096 0x313c3c5479981b6 0x110426c84cc8f9b 0x1cd43a0847b0a4a) (w 0x1fc0ac86c90d8a 0x43402c8131202e 0x2764808836b0016 0x12743c5804b0bda)) (q (w 0x1f343d687b70d3e 0x113c5478ecc8f9b 0x1ddc2a587990f9a 0x1dde0258f2f0f16) (w 0x1dde3bb8b850095 0x406403f86811095 0x62c3c4478b9b82 0x5dc3d98a4d0f9b)))) (q (q (q (w 0x18440bb8c750016 0x25fa3e7c77700ba 0x18440bb805d098a 0x13163bb805d0f9e) (w 0x1743e785610c21 0x238a262c4c50eee 0x15863788d5d00a6 0x10962f684251e45)) (q (w 0x28ca3bbc19102e5 0x247c5c147cf8766 0x220619f87a8906f 0x2cc246ec129029d) (w 0x420a474c3610baa 0x83c19c494f8262 0x189e325862692df 0x25fe00481371a29))) (q (q (w 0x1eb24cdc3bb0999 0x28dc21c49a984aa 0xeec09b84d29433 0xe261cf83889457) (w 0x248e46a82671245 0x2a624fbc45113ed 0xf14266499b9336 0xf7c34c4a379532)) (q (w 0x10a40d04a4d945e 0x2b3622489269567 0x28ba56dc2110f59 0x96c7bf4afb8766) (w 0x2c6e84f8926961b 0x1e2245ac1331169 0x3f45bc4185830a 0x2d662508c469663)))))))) (q (q (q (q (q (q (q (w 0x2d8e1b2844d1531 0x22825b7cce90015 0x6143d448a181ee 0x2de66898174830b) (w 0x14ea5d9c23100d1 0x33cc4904bb5897e 0x11cc0f18ae4976f 0x32925e7c4a708ce)) (q (w 0xe6c2474bef841e 0x30361eb83c697e3 0x2d0607e809b1681 0x200a607c3df0b75) (w 0x2d744014c639f3a 0x31d63f186031062 0x3216011801f0925 0x1e9a647c2670f7d))) (q (q (w 0x40bc3dc4c9180e6 0x21740c18832993b 0x32ce30887b89953 0x20fc415818b0f2d) (w 0x332e65487ec8317 0x1ee2666c2790f59 0x163460847cd8f9a 0x33a60bf878899bf)) (q (w 0x157e338855f0c6d 0x35ea677c19d1e8d 0x15b251dc3171476 0x17d43d64cf38bf2) (w 0x34566a887ac9a1b 0x1eb268bc17b0f51 0x39ac0d94d359bc2 0x35060018d349a7b)))) (q (q (q (w 0x1fa26b2c42f0a81 0x50441787d302f6 0x381649881569b97 0x2e8a70cc2851ce9) (w 0x15aa70fc5cf0bd2 0x101c3f74e498bd2 0xc1c3534e4f8fca 0x2f9e0808be69cbb)) (q (w 0x124a72fc7cd0f65 0xa2430d4bdd97ba 0x35960cf8d649ccf 0xd4273acff51055) (w 0x3a763d98e9b9f36 0x148a733c5dd1ccd 0xa346bd4ea19b1a 0x1ecc68b87aa9d63))) (q (q (w 0x1f740bd883a9a2f 0x1e740dc879082f7 0x281615a8a048fbb 0x31ca75ecf031af9) (w 0x28141994ed59ef2 0x74c64f4a05866a 0x3de40908ed4993f 0x3b560f982528243)) (q (w 0x293a76dc25b11a5 0x1fc3d54a4f8606 0x21a40dc880e9e07 0x24c64988fa29e1f) (w 0x3c8e21781950a81 0x3cee03982731319 0x20fa76dcedb06a1 0x15146924e759cea))))) (q (q (q (q (w 0x35bc6458df49a4b 0x290e5218a4a9eb3 0x30d27b1c5cf1b3d 0x28d47404f6d83e2) (w 0x2d6c02b8e7c9ee3 0x3dfe4488eec9ef3 0x28ca74bc01f1d2d 0x26e43d64c899912)) (q (w 0x3e9639c847e9f33 0x39fa7dcc36b0f75 0x6e44dd4e7f8052 0x24ce49984809f77) (w 0x1edc6d7cdaf0f55 0x3f3e4bd815a9f87 0x19d20eec02103b9 0x3f3c69f4fd38a66))) (q (q (w 0x211c4358e6500e6 0x1fc43d1885510f2 0x2156039815a8fe3 0xc62435cb6d07dd) (w 0x7c467e4b6d85b2 0xb64032864f0632 0x106c5e7892699fb 0x39960728854979f)) (q (w 0x37561868dd50ce9 0x94c5ec82070a9d 0x3f3e2fc8277193e 0x6d43678e6505ed) (w 0x1fc6a186eb0ed2 0x224644881589ccb 0xd9a7f0c08507fd 0x18c0d24fe387b6)))) (q (q (q (w 0x25ec5d24063817a 0x3f964848524974b 0x56a6ddcdbb06a1 0x3fd60388f579eae) (w 0x3ffe00280090209 0x88a800c1e10479 0x31c022801703c2 0x56c0ac8241047e)) (q (w 0x78616586cf0d6e 0x1ab2111c5eb154d 0x8fc0638017008a 0x22bc7d181590482) (w 0x302356c07f0d8a 0x193c584406380c6 0x2ce41198222954f 0x3ab628b8eac8447))) (q (q (w 0xd3a36ed0010db9 0x786383835103c2 0x3f1638386b71f89 0xf4a800cdc300b9) (w 0x2470a43d3825e 0x1b2445287629c2b 0x53c23882d48ec7 0x2419a8333009a)) (q (w 0x194c34942d5824a 0x101c4b9852888e3 0x26645c78ae08ca7 0x25ce20385290e8a) (w 0x3b825c7c3451dd9 0x42a801c6c9121e 0x2232803c3a3073a 0x4cc269488d84d2)))))) (q (q (q (q (q (w 0x38c67b48e30a033 0xbd415b80d50671 0x3a5c0824f69856e 0x409606c89a49d2f) (w 0x12cc577502f826a 0x414618982f4a067 0x14e482ac4c307f1 0x4186499815ca0bb)) (q (w 0x7c433c8e93095d 0x419634e858d0c2a 0x1a74036807f1f31 0xa9c0888ac09f33) (w 0x19c467e8678a0d7 0x322267ec58d1822 0x1a7467e852b0a62 0x17442c28e488a57))) (q (q (w 0x17461b08365084e 0x21b260dcf6b1835 0x14c460a4c8986d6 0x1a742c686130c2a) (w 0x30566a489a28a63 0xfee2c681f107f5 0x55a67ec66b0d29 0xe9c3394e499f3e)) (q (w 0x86c02d897e9ed7 0x318e7cd8c6292ff 0x14fa5f0c4eb17c1 0x2a1a838c1950852) (w 0x308c2698441021a 0x33cc3d6507d87b6 0x6547918f5499e7 0x19ae3358ddc9e47)))) (q (q (q (w 0x3d5628081910a79 0x2c246ebcdd70ce1 0x421e4f189c6a10b 0x33141d7810d153d) (w 0x25fc10c5089899a 0x12045c483f08433 0x1b2436587350e4e 0x3d824bfcc4d01e2)) (q (w 0x305c2a74b898b9e 0x16344bc85eb15fe 0x3dbe5538f6e9ec3 0x29452080db02e9) (w 0x422e07a8009000e 0x268438289092059 0x20fc0c582790ff6 0x3dbc6d084030f2e))) (q (q (w 0x6cc2ee82231b66 0x3d842f58aa71056 0x3f1c17d8b090ca2 0x105c11181b28317) (w 0x2a9c7b086510316 0xfec60c418b9612 0x184c33c86710bba 0x163450542238bda)) (q (w 0x2c5c11143fb8446 0x247c5718aba8ff7 0x26863278367076e 0x2c4d089dd0ce9) (w 0x17b4111858b0ff6 0x35a433586949343 0x17b430b89e11976 0x15342a18ec48cd7))))) (q (q (q (q (w 0x185c3fd822b1ad2 0x19ac4d185ed07f6 0x9e411582231342 0x17b43fd8d690c2e) (w 0x268c762466b87f6 0x185c115854d0a86 0xfec2f687fb1ad2 0x277667e8b3c9343)) (q (w 0x1a64505c4bd0d3d 0x26844ee82c3066a 0x8ac6b4866b000e 0x17b41fd86170ff6) (w 0x24fc34b42c38446 0x162c161865107f7 0xfea0c5c18b0446 0x88e20b864f083a))) (q (q (w 0xb0e430868310b9 0x1a7a0c5c2230315 0x20ba111c5ed0a36 0x1ed2335c1870f9a) (w 0x143c791418b8316 0x218628687b48ff7 0x20aa4d0c19f06b5 0x9cc30349dd9fe2)) (q (w 0x3c746f1856e954f 0x95a55dc69d1c2e 0x4032571c69d128a 0xc3c7344b09833e) (w 0x2cf61df8e72962f 0x18662c285eb0c31 0x2d4610d8b5116f1 0x234a5bccda70365)))) (q (q (q (w 0x3ff260cc20504ea 0x8c1c34cfd862a 0x378e2fb8f289b43 0x2db63388b6d0cf1) (w 0x3e5c76d806d11fd 0x168444648ff840a 0x1b8a739c6071cd3 0x1b8e13388d500fe)) (q (w 0x77612a81dd04a5 0x149a76dc0df0581 0x35a460a4f1d8822 0x1aa2791c22b0466) (w 0x1dec383834d058e 0x9c413686230cc6 0x17541dc895884db 0x1a5c327892692b3))) (q (q (w 0x297c1b34f298a76 0x3d4c0cf8a9516c6 0x6c43288d6e9ea7 0x38c671882589ec3) (w 0x19527b7caaf0d29 0x79c5ba4ffd9ebe 0x15c41cd8da096eb 0x16140e3861904ae)) (q (w 0x15e445446198bde 0x22a630b861304b6 0x32367928c8d1f8d 0x2dde278851316ed) (w 0x35244da85cf0e99 0x267c67d474d9ebe 0x4036260863a9b43 0x40b60d782b5140a))))))) (q (q (q (q (q (q (w 0x424619984c10c7d 0xad40d885e91c85 0x15241cd8d9aa127 0x115453a439b915a) (w 0x22b661584d7152e 0x28431d84731191 0x1304005812d01b6 0x17dc1fb8401115a)) (q (w 0x2d0c21f48ad8a26 0x22c0108915152e 0xfdc1ee8401115a 0x405a21fc5f70a26) (w 0x22b637486b5189a 0x90412183f319ed 0xfcc64e88ac87e7 0x107454b81b50672))) (q (q (w 0x30ac71d87ad0f6e 0x75c48a82cd143a 0x25404280510f5e 0xfdc21f800500a6) (w 0x144c2fb840100da 0x116c3108bac83af 0xb0219cc73108f6 0xd5a1f9c451089e)) (q (w 0x1c821fbc3591ad6 0xd74221873d1756 0x1e1c3998fe908f6 0xdac29487410d0e) (w 0x9ac1378e5c86bb 0xf62135c34f069a 0x9be1fe83ff073a 0x1cc3ff85fb1089)))) (q (q (q (w 0x67c3f787a100e2 0x12945ac443f832e 0x134437e83328887 0x1342398c4eb0d2e) (w 0xd323ffc4cd1b4a 0xc0c40b48ad9126 0x40f44174a75904e 0x2eae58f87e896b3)) (q (w 0x68a11ec2670479 0x33de34884f714f6 0x32e26cdc5ab1a6d 0xc2c77d4cb984fe) (w 0x9d41028efe9b4b 0x165271dc69d1bb2 0xc8c4674e5d874e 0x3bfe38386b7069e))) (q (q (w 0x3a6219dc33b0355 0x231a852c3c30426 0x107420b893f1882 0x23b419289c0883b) (w 0xcac448834ea14f 0x224603f90a70646 0x304061804900d1 0x2fe0d280be8183)) (q (w 0x276a448c2671121 0xc8c7bf49db877e 0x3dfe13390a702b2 0x2409a876f1349) (w 0x42a65958f508edf 0x2222550caa10869 0x297a855c3bf0be6 0x26d41fb50ad8322))))) (q (q (q (q (w 0x47419a818f1c56 0x365c0f0874a823b 0xd620c7c07f04ce 0x13e429c842919ce) (w 0x1a5c55789a289f3 0xc0c54088e48a73 0xd5c16983f69503 0x4340fe88ec99cf)) (q (w 0xec2858c3330662 0x99c85843b1880a 0x42c66228526880b 0x187a859c0711321) (w 0x313230fc7590ef6 0x170285ac0f11266 0x42de11a80690772 0x28605080510669))) (q (q (w 0xd546ec822b180e 0xbac00f82ad0366 0x301c44e80a0a173 0x330443240a19b52) (w 0x28485c489d8bca 0x28685c8e6b003e 0x3306028801f1bcd 0x16541b183a71fb9)) (q (w 0x3f7615682b91d66 0xab43588d8b1539 0x35d62fa8d74953b 0x362e15c875d059d) (w 0xbac4b38e0f05de 0x13dc094814aa173 0x23720a5c0bb1766 0x52c0d280b309ee)))) (q (q (q (w 0xb414c40b3851a 0x1eb416787b911ea 0xd8470781fb0166 0x692059c3a71d26) (w 0xcd434c80bb0286 0x18c4db82330462 0x68a031c2ad20e6 0xd541ab9095211a)) (q (w 0xa6205dc0651c06 0x3cca0a5c2331a66 0x7f42898a111eae 0x24d214cc4bd066a) (w 0x1e144288fab06d6 0x3df408685131e66 0x177c50782990d32 0x327405d87ad0296))) (q (q (w 0x2cc0d98d4500c6 0xe9c6af8eb30a9a 0xbbc07282b9092e 0x740808e0f01f6) (w 0x3a4c85c869d004e 0x259c1b180e305d6 0x1fc2059c2ad056e 0x18c64e851320ae)) (q (w 0x161c0d9854d1a8a 0x19e474a85910b16 0x39415c80b30cea 0x740808e0f01f6) (w 0xd8c1758e930d3a 0x18e28482ad12ce 0x32746598c0706b5 0x25cc3df40b382ee)))))) (q (q (q (q (q (w 0xd9c61d864f092e 0x23443e28abd127e 0x1f145c4869d0f72 0x1f043d6867d059e) (w 0x142405980632172 0x259c2a682eb01f6 0x144c3da40bb8572 0x11b205dc0bb0297)) (q (w 0x41ec38442999f22 0x357c2c4854f0366 0x1a7403180bb0aee 0x9c17782ad0572) (w 0x17c4439406392ce 0x115c23286748177 0x281c30445df9cc6 0x42dc4cc80b9141e))) (q (q (w 0x21cc83486cb16fe 0x7cc0d287ab02ae 0xb405d8fdd035a 0x2cc00e8e0f01ca) (w 0x3acc2bc869f01f6 0x1344196810d1b6a 0xae415b82ad0bbe 0xbac4b381010532)) (q (w 0x18c15c906f00c6 0x274c2d486928173 0x135a05dc4d109a6 0x3a4422b83350b6e) (w 0x130c2e040bb8176 0x177e23686910533 0x177c34c8f730d2d 0x2e416780bb065a)))) (q (q (q (w 0xbac15b82b90d3e 0x1ee44b380630202 0x2e46c587ac8173 0xbac4b38e0f05de) (w 0x2f4116821a8173 0x8b615c88728177 0x177e48b8c8718f9 0x1e164938c871875)) (q (w 0x13ac29d87831465 0x2e0a3c1c5fd0f0a 0x161c0d9891b1a5a 0x2e5a3c2cd5f0b12) (w 0x13f61b2845709fa 0x13f45198c3b17c1 0x1a7c3c287831cde 0xab415b82b9045a))) (q (q (w 0x18c013810105de 0x14ea27ec9670172 0x30ec1b38e9309d6 0x2fcc3848bd31466) (w 0x18c08082b909fa 0x13f64b382eb0172 0x18c27e8b850459 0x28cc48d8c688f07)) (q (w 0x13f43c18975095a 0x18e17580630172 0x6b405cc137156d 0x3d5c0fe894689fb) (w 0x10b42958c7c8f07 0x10b6032817711b6 0x1c43cf86830f45 0x96c148842d0f06))))) (q (q (q (q (w 0x176c215861a885b 0x7ec1d48a2d0072 0x9fc21687ac8073 0x337c339846f0072) (w 0xae427e81b30b1a 0x1417780e5055a 0xe63d582eb00c6 0x15341de89cd1f8d)) (q (w 0x8542a185cf0b82 0xbac03182b90072 0x7ee25181048073 0x6cc104848310e5) (w 0x32342a68eb30b1a 0xbac15c82ad0072 0x14544e5403980c6 0x4bc28a86f08413))) (q (q (w 0xae401c83bd81fe 0xef201cc063000a 0xef603180050572 0x18c00281371209) (w 0x7cc7ee442b8f5a 0x3acc660898704a2 0xbbc17582ad0572 0x10b6031820f0072)) (q (w 0x17f216ac50505a9 0x1a6433485d51abe 0x3a9c34f84f30d2e 0x120e00281fb14ce) (w 0x1a7c27ec5110209 0x17840d98c130bfa 0x18c00282ad056e 0xe421583bd0472)))) (q (q (q (w 0x141466889468a0b 0xef421582390906 0xadc17780630072 0x3fdc0d945058572) (w 0x1a642828bfd0baa 0x120c33a864f0cf2 0xef42158239055a 0xadc17780630072)) (q (w 0x18a282c2eb0572 0x164449f452b928e 0x1414295832d156e 0xadc15c84830cf2) (w 0x8e4175806305de 0x21cc01c842b077a 0x10ae0318f170572 0x120e43e82671075))) (q (q (w 0x19d2282cc271089 0x25ec76e452b9d0e 0x38bc42f46699f46 0x3e4429e4683940e) (w 0x14ae286852b1d0e 0xcb402681471a2d 0xef403182ad056e 0x136175817706ae)) (q (w 0x4946e5850d0bbd 0x14aa092c177066a 0x18c00282eb056e 0x494059842b077a) (w 0xef40318357009a 0x1360bb82eb0856 0x33ac50f83c30a9d 0xd540f98fdd020a))))))))) (q (q (q (q (q (q (q (q (w 0xe400282b91d66 0x18c1de80a10856 0xadc15682eb05de 0x26dc5e681a28143) (w 0x68a059c35706aa 0x7cc6e181fb05aa 0xd5c1aa80050166 0x3a1c2758f288167)) (q (w 0xd5460380b30a1a 0x1415682b70142 0xbac21583bd00c6 0xe7c82a8ab68143) (w 0x19e449f8e930b22 0x49628b81048167 0x4dc36d4147800a 0xbac0a380b3000a))) (q (q (w 0xadc03183bd0856 0xb56245838a8167 0xb541fc83df1b3d 0x2cc0fd8361076e) (w 0x10ac00281471b7e 0x2ce15b8063077a 0x4945bf87831e65 0x21404b87ad141e)) (q (w 0xadc15c80b300da 0xe4031800501ca 0xef4050804d0856 0x10ac5bf822c8073) (w 0xef421581250072 0xe615b8063000a 0x136189858d1d65 0x13417b8c1f1eb9)))) (q (q (q (w 0xab415c81b30626 0x58c701404d8072 0x1eb42f287b880c7 0xc3dc40b39c76) (w 0x49671d87ad0007 0x24047de81630275 0x18c62a413b9f12 0x2cc092813b0622)) (q (w 0x3ed40d140638572 0x407c60380a10167 0x3f54187835706aa 0x18c15681b3162e) (w 0x3bec3d640a1913a 0x18c1568acf0142 0x2866d28dde80c7 0x854092d08f0015))) (q (q (w 0x2840d989951c8a 0x51e03188288277 0xc3c1858e3b0365 0xfdc0b1800283f7) (w 0x18c18583330662 0x51c0fd87ad028e 0x15342de8ec48007 0xb5c1798ea3048a)) (q (w 0x1a743268f5f1bfe 0x1a7472a40638d2a 0xbec3208772828f 0x5dc4bb41639c4a) (w 0x18c0a38dd302c6 0x2c5c34a869909b2 0x12e431b40638006 0x70c1878d88828f))))) (q (q (q (q (w 0x7ee0d9816384f6 0x59c6ff828119ed 0x1d3c03183cd05ee 0x42c2116c30b05e6) (w 0x1a4403342d5940e 0x68c06a80d105ba 0x2c1578a9305ea 0x34681b8ec480cf)) (q (w 0x6cc18589610baa 0xabe0318003162e 0x2754027814f0345 0x193416d854d1d32) (w 0xbd40b3869d0d2e 0xb740a281a2809f 0xbd40b3804f0d22 0x136485282d4809f))) (q (q (w 0x13c158874f0a9a 0x96c0bb82af0bc6 0x2584122806703a2 0x37fc140822d039e) (w 0x2c5c0d983cd0616 0x21e20a2c0630b8a 0x34402782b10d0a 0x91403381451046)) (q (w 0xa0411681cf03a2 0xf341858dff12c2 0xc0318b170366 0x1a440718060809f) (w 0x3854762863914e2 0x175c2a581b10012 0x8bc12a81690346 0x18649d869d04ea)))) (q (q (q (w 0x5a403085130145 0x1a7413a822f04aa 0x103400540619276 0x73c12a80610106) (w 0x3c1c2eb822f05d2 0x13c6ec8275087a 0x1f0c001869d00c6 0x1f042a28a12809f)) (q (w 0x223c1b586850ab6 0x6c43dd85250e82 0x18e0bb893a80c3 0x19e129820710ed) (w 0x1843da40d18d3a 0x3440da8dd905d2 0x144c0318275093a 0x3824001804f0f86))) (q (q (w 0xc3d8804f0a22 0x1840e8806680c3 0xc02782750d3a 0x13541b283c680c3) (w 0xbe431d80d511ce 0x281a033c4550576 0x1d0c29484030c2e 0x26142bc8667114a)) (q (w 0x362417d80890046 0x3f3a068c1d10d3a 0x2c051851100ce 0x376c78384d901a2) (w 0xd640b482071b12 0x2b8c13a869d04a6 0x18c28981b103a2 0x14d426a4067a09e)))))) (q (q (q (q (q (w 0x23ac02a83ad0bb2 0x28c01780371c2a 0x1efa017c5150d3a 0x363445840378e92) (w 0x18ec320835505f6 0x414c00582bb08aa 0x12c4017903b0106 0x153426c8063209e)) (q (w 0xe340b185d30b26 0x152c1038253039e 0x19c28882750d3a 0xbe02787c300c2) (w 0x19e001804f10ed 0x7fc12981cf0145 0x9d434e8067040e 0xda033c02f0a2a))) (q (q (w 0xbc24e85c3075e 0x18c0308f1f20a6 0x40ec036804f0f86 0x81c12981d10ba6) (w 0x1ff2017c2750d3a 0x1d64367815902ee 0xdac80240378362 0x217c08880371316)) (q (w 0x1fa441f87d310b6 0x174c017881d10c6 0x81c12981b503a2 0x9d411c80030d3a) (w 0x19c046903b00da 0x1a7443b820704aa 0x144c001804f04ea 0xbc13a8be8805f)))) (q (q (q (w 0x13c412402f8f72 0x3cc416b82b11c22 0xc2c3dc800305ea 0x186340886e806f) (w 0x31c43d34063903e 0x31c2033cd0310fa 0x1a0441187930efe 0x1f0c288806300ce)) (q (w 0x96c3dc8003009e 0x3e4a027c2810506 0x302c67e8511089a 0x19e00188251622) (w 0x320432884892071 0xdc185804f00ce 0x13e185835502ee 0x15dc2d786951049))) (q (q (w 0x3a5c7078027138e 0x3b0c00181051ffe 0x59c75182b105ae 0x13c0e8869d006e) (w 0xc2c1ab85110616 0xdc01781fa806f 0x7a47b68ddc805f 0x13e0178dce806f)) (q (w 0x3d1a033ca111321 0x28e27d819b0852 0x14f429f84ab14ad 0xfba051cb4f0146) (w 0x192479240d18816 0x221c1fc40e3861a 0x5160e887ac820b 0x53e737802f0d3d))))) (q (q (q (q (w 0x58e19890a10e9d 0x359a0a7c5fb029d 0x59e17b82f51bb2 0x427434c8e0f20b9) (w 0x36fc19a8bc513c2 0xc441aa81ad18aa 0x53e0a787b482d3 0x7ee20083d707fd)) (q (w 0x32ac0cb840d1d0d 0x2ba41ad81ef2002 0xc442f985f713c2 0x943d6802d00ba) (w 0x26443f4422d85de 0x1a7a122c85f110a 0x1a1c671422d845a 0xb462a819f103a))) (q (q (w 0x191464542af80ba 0x37745bf887705ab 0x1741888be92056 0x8b63d6822d055e) (w 0xc447628dbf20f1 0xb6e0ce8c54855f 0xc4411682af05ed 0x8b65bf805d10ee)) (q (w 0x212c32288e9167d 0x210c3428681108e 0x20fc02e88190d0e 0x53c3d6822d005a) (w 0x65c03387e4829f 0x8b61438be880cf 0x5dc41f903100cd 0xabe0cb8e8680cf)))) (q (q (q (w 0x6ca174c30f20fd 0xbae1888dd91ec2 0x30e467e8d8f1de1 0x402c3d442ef8562) (w 0xc3e12086e90d6a 0x53e3da8d23029d 0x13a048c09107fd 0x53e0a7838d90c2)) (q (w 0xc7228bf306a5 0xab66ff82ad0616 0x378402e8e6b05d5 0xb0a175c14f0006) (w 0x20fc6df85f31cb6 0x174016831117d2 0x1eb40a780030d3e 0x2ad47ee42c385d6))) (q (q (w 0xc445f490811cb6 0xc5bf8f8c85d7 0x20fc3d6802d10ca 0x53c16187ad005a) (w 0x28605082f28617 0xc441858dd9009a 0x53c00182c300ba 0x59c01c80a08587)) (q (w 0x174050c3111bb2 0x59e1618861029e 0xc2e161886100b9 0x3bc41dbc03905ed) (w 0x158c71a43bd8622 0x1ed21e1c3111eba 0xd54119822b02d2 0x59c4308039203e))))))) (q (q (q (q (q (q (w 0xc2c1de82c30622 0x2dfc7214169829e 0x252417a80e500ce 0x1eb4430851d02d2) (w 0x31540cf831102ce 0xc2c1de81b50586 0x227c1574067829e 0x3a044a482f50d9a)) (q (w 0x31541de80670572 0x53c161830b0622 0x212c33f884280cf 0x1942f685e902cf) (w 0x14cc001416980ce 0xc4436681690d3e 0x19c72083bd18aa 0x2fdc09d4169829e))) (q (q (w 0x13474182f502d2 0xc4403283bd1c82 0xe3402e8067029e 0x1a7c2f687b480cf) (w 0x53e220847a8277 0xdfc22980f90929 0xa40138a5081f3 0xabe010906682d3)) (q (w 0x254a161d03d0f71 0x2d6c3cc8a470ace 0xae4003908f05f2 0x159c541854a8617) (w 0xdfe15c82f90d3e 0xe363c48071204d 0x1da43f785c70fd9 0x283c1c68e9f11da)))) (q (q (q (w 0x100c4648927193a 0x132c099869907f2 0x2a3c538810d0982 0x7f415781690572) (w 0x3ba466b85fd1cfa 0x1a7c0ea81b31cfa 0xbe40f581b516b6 0xae417a863905b2)) (q (w 0x4ec0338c4f0f5a 0xdfc5ad869f0616 0xdfc0e78c5086ff 0xdfe15c82f916b6) (w 0x1b2c41a8e791065 0x345c3d58157131a 0x20ec4c687f4881b 0x2324507838d081a))) (q (q (w 0xabc26583f90806 0x29c408680e502d2 0x345c2a58a8f0572 0x103641e869e871b) (w 0x284c2d590910d31 0x6b41898e431e0a 0x39f47bc82b9035e 0xc747828e888857)) (q (w 0x4a41c6443d946a 0x3a0417d80fb0bee 0x3ba41178d690f6a 0x10ac21e830d0366) (w 0x494740840d0f5a 0xdfc5ad8f791cfa 0x19c15c813b0d3e 0xdfe10582ce8277))))) (q (q (q (q (w 0xa1c466828d1cc1 0x2bb21c6c2931916 0x6c44d1440d8ec6 0xc0c24e840c8857) (w 0x10f624e88b2881b 0x1226668842b0bc5 0x2352255c07f0809 0x127429244fb99fe)) (q (w 0x14d603f81e08a57 0x5d2179c3b705e5 0x112466243b78136 0xdac4bf458d86c6) (w 0x26407d81748b27 0x128c5f345bd8266 0xc4c17945c786ce 0x293446145d38392))) (q (q (w 0x176629e8bd508de 0x13f22efc5ed0f1d 0x49227ec4d30a2a 0x3a0417a81259ef2) (w 0x39f416745e5859e 0x17428480028db7 0x19fc3e246f18622 0x183c46585e28e93)) (q (w 0x40b464b89850d36 0x2ea4186821b0a96 0x17940d781b10c9a 0xb3c1578169000a) (w 0x183e12389b882d3 0x9cc79d8dbb0fd1 0x2fc3d987890816 0xd841ef84b30a76)))) (q (q (q (w 0x1a6468b82350bc6 0x17426081290f7e 0x2a3c53885ef0276 0x183c64b82571b0e) (w 0xbb407282fb0436 0xb3c15780050bca 0x4047ec816901f6 0x1bc451a40bf8db6)) (q (w 0x35a205fc5e5017e 0x5a405f85d319ae 0x2d6c36d82cf1fb2 0x2fe1678125059e) (w 0x130473e8cd70d31 0x4d47f38a8f1dce 0x29440f58b5b026e 0x3f642f282cf017e))) (q (q (w 0x205c3438832817f 0x2fe05f8ecc82d3 0x336c22785690a95 0xbb62c3893e855f) (w 0x1e4a2b4cfe11301 0x1a1c3eb45e59862 0x3184721460f8f96 0x22d40bc8dcb1dfa)) (q (w 0x1b6e0bb8bd51786 0x372c77e838d06b1 0xccc09b813302f2 0x1bc65e1838d82ee) (w 0x1bc236dc6db1d99 0x192c63546f18a12 0x13ac52f8a7b0d32 0x5dc1678bc3071a)))))) (q (q (q (q (q (w 0x3f6476686f10db6 0x20ec0c18864871b 0x41d236dcca90cfe 0x17d40ff46f18a2a) (w 0x1096289842483ff 0x22823bfc5111ca5 0x191431b47838a32 0x62e032818a8c6f)) (q (w 0x241a3c2c5152031 0x17c4680478f8a36 0x1f2e2f790928f47 0x29223f6c51113ed) (w 0x17b466347f1800e 0x20a62798c688ffb 0x327a41ec513129d 0x146c84148478bf2))) (q (q (w 0x218628a88b490a3 0x42b2439c50917a9 0x145464c48798a1e 0xede28d83b6910b) (w 0x28da44ec9831335 0x24817489f9306 0x1cc628487309143 0x41c245ac0071271)) (q (w 0x142c6f748c38a1e 0x1d360d8874c9197 0x15a2468c5f313b5 0x4bc2b04569800a) (w 0x163e1b1858e8ac3 0x1862298c53120c9 0xd8c550461984fe 0x23762858df291b7)))) (q (q (q (w 0x10320c7c183031d 0xf8c83e440d8306 0xc3e43f830e91cf 0x952474c93f2111) (w 0x3d52475c2110bea 0x197426249058a1e 0x1636288858c898b 0x2fea483c17f1e75)) (q (w 0x14542b04917861a 0x10c6218858e8ac3 0x3d4a1b2c36511b5 0xe0c2a5458f8a12) (w 0x14442278cdb092a 0x2bb40ab87b701ca 0x282246dc38d059e 0x113c71f863b092e))) (q (q (w 0x253e7c7880c9273 0x2c7c33280131f51 0x3c224b0c03f1dc2 0x220a4bac5fb013a) (w 0x3b324bbc8750cfe 0x2dcc23e497b9546 0x260637d8b1e92ff 0x260e199900d0d2d)) (q (w 0x390a3b9c49d0ee5 0xd5425e8de9133e 0x152c3228333017e 0x26167ec82cf1306) (w 0x30024cac9451199 0x1a7c57185750046 0x3ad472181eb03ee 0x261434c822f19ae))))) (q (q (q (q (w 0x15c2a5899506aa 0x260c32683310666 0xaa011cfd9059e 0xd840fa83850152) (w 0x93c0e285e306aa 0x390c2f785fb128a 0x1a7c1178cd71d6a 0x1e6426386990016)) (q (w 0x2fc011863f2122 0xcc4199805712f6 0x3f6423b89830c9a 0xcda011cecd059e) (w 0x35a426083e319a2 0x25e42a585810d2e 0x3f6416789650c8a 0x71624b87c31d9a))) (q (q (w 0x25724b7c13712dd 0x434199495d8a26 0x26560788a87130b 0xe3405f87f31026) (w 0x7142208ecd12f6 0x266e4bd87aa838b 0x191434b84c10665 0x7141678fd91d9a)) (q (w 0x1a742fb8a98838b 0x3f6447d87c29373 0x23120e2c2cf038a 0x3c6454c800b0042) (w 0x861ce8361113a 0xcc40d681c70435 0x15d40108e591296 0x18fc2a58fd91372)))) (q (q (q (w 0xe741d38361059e 0x1b42fb826e8043 0x99c0c781e11092 0x37a429287ad0e96) (w 0x28047d7886310f6 0x8426c869109d6 0x193447d838d0746 0x18fc2a58fd90c96)) (q (w 0x56a137c497059e 0x31b47d743a3974a 0x2ab426a494b9cb2 0x13ac3b987e89373) (w 0x2bac26649cb89b2 0x27566d1850906c2 0x192c1b3869d172d 0x276e167863b1fb2))) (q (q (w 0x6cc2c2827f0c29 0x2ac24f0c5db1ca2 0x278441a8407130a 0x277c3ef49f7893a) (w 0x281e05f8c6293bf 0x28260e2865d0046 0x1eb43bd86cf1f45 0x3c424e89f70cca)) (q (w 0x2dd24fbc803105e 0x19941a68397058e 0x99c45286ff0cc6 0x265c36486c504ba) (w 0x3c403f8fa3131a 0x3142bc826c9427 0x2c4c689970aea 0x95c423806d070e)))))))) (q (q (q (q (q (q (w 0x23fc0d981c704fa 0x127432b89070f36 0xfa432e831f08ee 0x1b3c5c540c581e2) (w 0x9b63bd81c78666 0x25bc4f080c50cca 0x154430e8a130f5a 0xe1e2ed8b52818b)) (q (w 0x22c42018407101e 0x27dc06288071012 0x393a062c65d08ee 0x12744588403070e) (w 0x282406287e30fd2 0xe3405f836713b6 0x27542a586410046 0x18ec326864b0c7e))) (q (q (w 0x3b340e2865d07d2 0xb3c7ec847712f6 0x1e3470c8e42818b 0x22c472784091ca2) (w 0x3f641c687e9093a 0xfa40e28ecd12f6 0x39642188790870f 0x2bb459d80211296)) (q (w 0x4341c680bf0ec6 0x4dc09a800b06fa 0xd8454c83871372 0x193432589d5018a) (w 0x152c7ec8ecd07d2 0x11dc31d86410c7e 0x37140e2865d059e 0x197431d864b13aa)))) (q (q (q (w 0xfa47ec8477038a 0x8c05f8c63059e 0x2dd2062c1c50cba 0x14d40c7830704ba) (w 0x229462686611006 0x1fc3a587430d9e 0x250c4ef849d0a56 0x284c417418f8cba)) (q (w 0x63c4e587731012 0x3eb41c78de90f5a 0x31426c893f09d6 0x190431f854b0aa2) (w 0xe3405f82cf0c76 0x3b34011897b1fb2 0xccc76640c5838a 0x97606284c1031f))) (q (q (w 0xd3411282d10e3d 0x6dc03f898d1426 0x3e8c36286ff1262 0x258462641b781e2) (w 0x1b3c37d877106fb 0x11f4543873b0e66 0x10c64c28aec870f 0xf240db86e1037d)) (q (w 0x6c1b581df06ce 0x1bfc770848106a2 0x1b24362890f0e6a 0x127c24d80f10862) (w 0x8c1c687b3132a 0x113422081c51d9a 0x2fc3d782cf018a 0x6de05f87ae8037))))) (q (q (q (q (w 0x38f455d88970cad 0xf1c08681b509a6 0x25bc5768ee10cc6 0x1eb436786fb0ee2) (w 0x120403f873b0e66 0x3b3423b838d216a 0x31422083e90cba 0x3c400d836104ba)) (q (w 0xf1e0e2849d036e 0x195c44b8a1319e5 0x127432e8477105e 0x24c43d643c98af2) (w 0x126e2b98de9036a 0x31943ce890710d1 0x142429d842f0936 0x3c423b85790792))) (q (q (w 0xf261b58369092e 0xf1c1e4826d0cc5 0xb3c34b86410c5e 0x3b340118fd9071a) (w 0x6c12e80c5038a 0x14246d5426d836e 0x15b43178696878f 0xdac42d85eb0b06)) (q (w 0x71c39d43c986d2 0x9b41e383c90902 0x11047668fd9071a 0x97416780c5089a) (w 0x125c0db80f10036 0x3c41c381c5093a 0xe34167861d036e 0x11040e28ecd063e)))) (q (q (q (w 0x318c4bd87ab018a 0x71432e8023017e 0x31658d853a8037 0xdba0dbc0230f65) (w 0x33c24041c78aa6 0x117c15580cf838e 0x1a9c38a876d0dda 0xd0c0ef81ab0d5e)) (q (w 0x1bfc1a68351058e 0x1b1400688a50e6a 0x381400587d30d92 0x4dc0948aed1582) (w 0x250c078818f021a 0x187405f80c5100e 0x11dc7ec868b071a 0x6c32e831f0046))) (q (q (w 0x127c24e8497036e 0x3b342898f19038a 0x71e00d87b5059e 0x14244bf8763160d) (w 0xb1c495425d81e2 0x18ec01f8641019a 0x11046268b1f002a 0x25fc3b186f308fe)) (q (w 0x18742068b7116e6 0xc7c7ec838d059e 0x20fc07881c51d9a 0x2fc4028ff104ba) (w 0x71432e8fd9071a 0x9760e381b70036 0x18ea136cd190c71 0x3f64167864b089a)))))) (q (q (q (q (q (w 0x13440868e4886df 0x14b423e43878a26 0x2dcc3b183870882 0x71c12e8c6308ee) (w 0x25ec7ec838d017e 0x71e0e2865d0046 0x152c405826d101d 0x2fc16785f70bda)) (q (w 0x6d411e880e84bb 0x23343d685750c2a 0x37a41ba857903fa 0x1a442a58661066e) (w 0x130c31d863f0c82 0x3b3416784bf0782 0x1adc289893f036e 0x1d0c452825d0e96))) (q (q (w 0xe3426c88090a56 0x3f640e384eb100e 0x6c40284770cba 0x3f2211ec1c5017e) (w 0x7b4350826b0682 0x1e4407780e9021e 0x1b461e815b02b2 0x8f4289888918ba)) (q (w 0x1c1c36788a504ba 0x24fc295874b0e86 0x201440388090f92 0x11dc1c680bf059e) (w 0x6c0e2865d1d9a 0x13dc27584d9036e 0xdf2087cfd9038e 0x2a1c39d86cf0df6)))) (q (q (q (w 0x190431d8441141a 0xe34167861d0cca 0xc0c0788ecd063e 0x8f60e281b7021e) (w 0x11fc01f80151fb5 0xd346268aed163e 0x1c1c36786fb0e66 0x187411e877b0ee2)) (q (w 0x3b3418f838d059e 0x6dc087830301e2 0x4c0664015838a 0x3b8458f8341007e) (w 0x1bec1a68c4d15da 0x10c2009c7070d9e 0x8f60878ecd071a 0x117c1558001019d))) (q (q (w 0x1a9c38a876d0dda 0xb1c1a181ab0d5e 0x2c7c1a6835103be 0x1b1448786ff1dc2) (w 0x8f418180f10d92 0x1f4c009873b0ef6 0x187400a849d093e 0xc7c345838d059e)) (q (w 0x13dc275801b1d9a 0x43c1818fd9038e 0x2392000c1c5036e 0xb242a9834d125a) (w 0x2eb432180190682 0x1b64397876b0882 0x1b5c38884e50c76 0xf3c23183950c82))))) (q (q (q (q (w 0x14ac29486670cca 0x187439d874b0ef6 0x3f64345838d059e 0x277c3f187df0036) (w 0x2fc4bd80230002 0x104a009c1c5093a 0x312c357872d1f02 0x13741e784e106be)) (q (w 0x17b45a1856a802b 0x541c7840f0fde 0x197429585290806 0x239200ac49d0fca) (w 0x6407585530c46 0xce4220839108fa 0x1904357863b0e36 0x2294333866503ce))) (q (q (w 0x543a087430e66 0xc7c7ec82cf0682 0x3f7c3ef836f1d9a 0x89437d849d0036) (w 0x4c383834d06a2 0x71400089df0fc6 0xe3405f897b0046 0xe7461e88c48027)) (q (w 0x5620a83670342 0x17b43d688a70fdd 0x25ac3f580150bf6 0x249c78c849710e6) (w 0x4c3f484eb018a 0x1f947ef8bc30f8e 0xdbc00087e313be 0xe3405f82cf0036)))) (q (q (q (w 0x8c4bd84771fb2 0x18ea000c1c51d9a 0x1994009c641089e 0x43db8771002b) (w 0x152c66d4019859e 0x8ec0df85510037 0x1b4c35486df05c2 0xb3c00087b70c3a)) (q (w 0x1edc00d82ce8047 0xabc12b401b8002 0x1eb400d85f90a22 0x3b4036802304c2) (w 0x55c0ac80e501ce 0x96c00c86c50de6 0xd341a883410686 0xb3c00087b7071a))) (w 0x1c0445280148033 0xb3c00087b70032 0x2b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932439),(1,1008928925031030967),(7,145141507874825),(9,133605092638837),(10,318533873215294075315841733771318115147802),(16,4746628606463824525971933210509490),(22,106115153797167),(23,1008928925030998191),(24,62870636635062723996123271),(26,954875282531164297),(27,42041886280970012701146392644845707433),(28,1121499123834839191),(37,74962256289212361784475745),(38,9298280512273448853676),(39,123160269168823),(46,136354341593271),(48,138553900974139),(49,138553901662310),(50,139104932995265),(51,12953509966),(53,74962440810696296556298390),(71,932332544577454225),(72,71939277558301698171461777),(80,1121502422638190767),(81,9187491980680044454033),(83,927837191354318991),(84,117659959279767),(89,626472621544202139928303485072),(92,102816619495563),(93,4746598883509989897574609851596936),(95,15704973490),(96,515044718053547161499015979144),(98,76473524221677094857015503),(101,6937411062853300203674309803769935),(102,34456525915544701768908806),(104,12322933991431280402446),(113,9187573055923462529205),(124,73450766937268104845516947),(130,8154438275511772299406),(131,129207717478605),(133,129206576603334),(139,1292558934397468686),(140,8191178615430451536019),(142,106115422740637),(144,1094477525533565062),(145,1139547059998621724),(146,1094477526070386822),(157,1094496767792570446),(159,386576056749472643801173466243810168381466),(160,864778000343506977),(162,127005875298350),(163,1099011914909606109),(165,1826894),(166,1139532765609566362),(167,1540347076943732806),(177,1139522318705795242),(179,138554170261582),(180,128655746875456),(188,1008893188419747873),(189,9298023790048297885727),(190,138554640154810),(194,85771571175457),(195,85771571437601),(197,1139547611097399374),(199,15704932506),(211,9187577560622870315190),(221,14899691695),(222,71031291808897980798419078),(224,133053390503966),(235,601708682713170795202264613038),(238,71939572589096243238879400),(240,130868618266211813188427790),(241,1040450275608510671),(242,4612122915974116999197),(246,11806461178465904492561),(253,8781650092016235233422),(255,129207784300683),(260,120960373448863),(267,71939794188743396533059756),(268,73148646162828337838653611),(271,117651435413527),(273,16174932127),(275,1058448728716075162),(278,1121502422369673361),(282,130302598029450),(290,326708294157513406181957256344753058005006),(309,117277610963797497126060049),(311,40712353992089756170376490841924968479),(330,7084346957107501006992),(332,8929287110394931134619),(333,9187577558973267247304),(336,17833685210871661313736710),(342,8265010642566581231790),(353,123158187483167),(358,1094503917571096746),(359,1982698),(362,9335174031211019190449),(365,1121520015226888349),(372,106115154387111),(373,623997044287575758625586995374),(374,1139547610560651485),(375,75264598469620856327168181),(376,1094503916496961675),(377,1121499123901980838),(389,1094506113641406611),(391,3205006998192727403755405433888782),(413,14905261979072161218600),(425,8486331036855090684078),(430,18943588268311194510422012578471608343),(431,216059672625224),(434,72543740504141109051113629),(438,106114751733806),(440,827042477460455760500823244872),(447,133053457735851),(452,1049465170840576134),(454,15704932385),(461,73450914556265487023046834),(464,497712046973484638866670493838),(465,279803768244540444497489870862),(469,1508763056686546982),(472,99740549559793661296336906),(474,8670969627573977489550),(475,932332544376094855),(478,1121502422638190758),(481,41875732786451682644119378644635541654),(486,106115154485408),(489,1058448728715944075),(492,121510599155912),(496,435806883542358030672054009992),(498,8892389086209204658342),(505,968389930576674995),(507,106114953076896),(508,936862535504150670),(509,16980541640),(514,463043376060961994285355622414),(522,8781686130709462900941),(523,132505379938511),(524,8265082711157211136016),(526,1139543212648177871),(528,1085491219147604166),(530,132505043869835),(532,123709286916241),(533,1089973926376087722),(534,76171513956544093009338519),(541,1139540460647669941),(542,113643491678320666228826199),(543,72544367733961013483929615),(545,1139539913442271447),(546,12618090908207934595091),(547,130305953980587),(560,102266796220470),(564,131953878524016),(566,9187577550176570228920),(568,1139540462862508213),(577,9298239982621621100591),(580,73148867591322213893497014),(588,279805884750272098667825020966),(593,136903762043084),(597,463043376061025054576750100511),(600,136354476007638),(602,8302034753246746378385),(610,8486502173637977514081),(621,71939646596776410427867342),(623,708174246322318525155548987471),(632,14832697501),(634,12987070831177165439005),(636,626470203729609540448304873644),(637,279794095989347741577211330592),(638,8117477204229461524614),(642,8855365002462174257199),(661,12987052816778924843040),(662,117659958239255),(664,616566986052618781477324857513),(666,130869134851607621483626527),(668,9335142493365686681770),(673,1139543212648317098),(686,1094496769671291015),(687,75264635376620353927921863),(688,8929066405421726654598),(692,589326561757607511420547874955),(702,100949475365906288218857486),(710,139102651064474),(711,8966171585845470437521),(713,4503239656761006345797381390589966),(715,123158255820847),(718,8191286724913870004366),(732,71939757259213806973010062),(734,8191196642474418495623),(736,1090000867967975594),(739,75263823593769874975285383),(742,37480722275684918531293224),(744,76473708761182573151494313),(745,1121499123834757255),(748,76473598085216232762212512),(751,8892330559207405863110),(754,128655343878160),(755,76171182144862937689759914),(768,34156139369260888915304480),(769,7600923336362504347663),(773,2064499),(774,79167991570447),(775,128655343976476),(776,105563720261665),(780,72846304045474638944657577),(783,130568453148416927244681254),(787,1139544310817661106),(794,5111768931523644527173116307595418),(795,1139547611231699154),(809,34155733468823776454246414),(810,1139547061408858292),(812,76171366630310925731004551),(813,9298276039463033012434),(820,23879015370789649801011222),(821,1008911880117420065),(823,1058467972988395667),(827,1121530463204868153),(833,1080987069696835665),(836,1837536825339363386),(838,37783396393906147640672288),(839,626472622171621155555159703751),(848,213856219643910),(849,589328980125787104889837568134),(850,216055242899462),(853,222652312666118),(854,124836680667673518697349151),(856,1085468127255675049),(857,3023169),(858,3514655),(859,3547439),(861,3350797),(862,3514641),(863,3547409),(864,14206428078128464511811598),(865,3416349),(866,3383583),(870,9187573042176412975271),(871,3547423),(872,1801508028320399418),(873,216057524879400),(874,111526358554691710335696904),(877,9298212978620606193695),(878,6125540257300004097690147737665578),(881,279798327561762288056119066655),(882,8486511180284925698087),(883,3481903),(885,34155991687194967395319822),(887,8191142586633432547467),(888,100616052662419),(889,3383607),(890,2548015),(893,3547447),(894,136355885244595),(899,3547457),(900,2064626),(901,1139547611231617208),(902,132506923581645),(903,3285347),(905,224306009833544),(908,1058442130840871051),(910,8781492448984833540251),(913,3023183),(915,3481935),(916,3514703),(920,1139547060267606170),(921,3383639),(922,3449175),(924,3514711),(926,100957481266335730660638790),(927,963870385950048399),(931,34156139369260889183739936),(932,2064491),(934,9335137971623983227054),(935,139102986346675),(936,3023207),(937,3449191),(938,1400676665629884454),(942,1058448728514674830),(943,1035943925054292115),(945,10589570629969407311928),(946,16040910894),(947,87971601817742),(951,1053964372421337235),(953,36574286124867380379582496),(954,8486466157489234174016),(955,8302034719708286206094),(958,34156139261156903793066016),(959,133605428486346),(960,8486430102296889712670),(961,1094493471136538771),(962,120959836577951),(963,3383631),(965,9298086856938037305359),(967,932341340871843994),(972,133605830647955),(977,1094503917638443174),(997,1094507216642728117),(998,123154966519841),(999,1121520016837697739),(1000,616566986015765835073273209015),(1006,8486322008206566809616),(1011,9187564043225643098295),(1014,120960708993171),(1016,8486470650642897944723),(1019,6715398548333900587023),(1020,111229661451817474295455761),(1021,1139534415279677585),(1022,8892330556458291241158),(1023,67103500501862538332569746),(1027,9150593984536427307062),(1037,8265105217604838694970),(1040,5030631860934739919246071394730128),(1042,16913416378),(1044,16980517069),(1051,9335174018564420599962),(1054,113810125013131),(1062,1139534413736288416),(1064,932332544376094859),(1066,10551893412126692392977),(1072,12550668447),(1077,827011049595584393299989028878),(1081,139103322112160),(1083,16913350842),(1084,1013430875927601309),(1087,86871888756769),(1088,85766269542459),(1090,115462278439071),(1091,14832836817),(1092,8781650092016033931406),(1093,34155991763778153507848224),(1094,11142342353119804121105),(1095,3383655),(1096,34155069282443334821085215),(1097,1445673074652561430),(1098,128652525150224),(1099,9150621011627119288416),(1100,126451958292585),(1101,129207381934287),(1102,1053964373361049739),(1103,999920077649838219),(1104,8634076138875594662035),(1105,1292568830941724704),(1106,3449209),(1108,4888650045273050160979254972973088),(1109,1117015867454554321),(1110,19647258430245742634549270),(1111,3383599),(1112,36574286124865180886564896),(1113,13872496542763753201752),(1114,69521425806464304645660819),(1115,2892063),(1116,279803768576604364068803043350),(1117,36573843430029008950460454),(1118,36574286196931022469922886),(1119,3481959),(1120,100617260703894),(1121,1013430876665798801),(1123,1139544862318485724),(1124,116562259992721),(1125,1013428127618662560),(1126,1053939631262097546),(1127,11142297321521979711530),(1128,129207784562827),(1129,1071959527463968938),(1130,11806425149669892284448),(1131,51683312953622706023219214),(1132,71939572589095693147291782),(1133,86446829980387436459712538),(1134,73450914547254989636092104),(1135,1094477525801844870),(1136,1013406134097330321),(1137,968374535870169230),(1138,11437526296992653131814),(1139,586850681567820297040409387030),(1140,5131999338577299913829628325912590),(1141,1058448728581857422),(1142,14508844018487257410519054),(1143,837771247731761298),(1144,139104596893867),(1145,995401079087431744),(1146,1139543212648366288),(1147,914316493377355804),(1148,123709823385754),(1149,1139547611231568050),(1150,9335137999664885547210),(1152,1139547061408850093),(1153,842269349062525062),(1154,1139534415279677597),(1155,34155069282441684479819793),(1156,3514721),(1157,2892097),(1158,255041945181199821217651351566),(1159,3449143),(1160,1292586425543950368),(1161,36574286156395326617550880),(1162,123709890896079),(1163,76473745650164369345388712),(1164,1040449725382910154),(1165,139103322218696),(1166,55500299371676765250809424672625123375),(1167,139102114128026),(1168,133605160050886),(1169,34154552733070276633559054),(1170,113810124980367),(1171,123709286916303),(1172,87421577478278),(1173,36574286084320138514333728),(1175,1292563332980850710),(1177,1292580927314640918),(1178,26599578080260235488083990),(1179,2547999),(1180,113647993129766750744682552),(1181,106114617548960),(1182,1040432131183337622),(1183,16980353224),(1184,2892119),(1185,9150593972441799458873),(1186,106114953126063),(1187,12550750347),(1188,869297544769192109),(1190,1589797059895279630),(1191,138554170064950),(1192,999901932284985486),(1193,73450729886136376067539078),(1194,8191142586083341156491),(1195,8191196638075298168971),(1196,1139539912099848367),(1197,932341340804694166),(1198,1695919),(1199,98416693690502),(1201,102816619585650),(1202,1139547611231699122),(1203,842273747645841542),(1204,1094504467595583658),(1206,118208238706835),(1207,102816284008587),(1208,138554169753616),(1209,42041784819369028507202486142413168672),(1210,932341891634372743),(1211,138555110015096),(1212,1139547611231748312),(1214,34155069304946488477171729),(1216,15975272211790069907487),(1217,1139544862452310194),(1219,1040432130981970062),(1220,8486340029205837258813),(1221,13208413754460270542886),(1222,19647110820264355939139598),(1223,8781492448984833335435),(1224,14508844000472858901004302),(1225,74962293218737005958398120),(1228,3481969),(1229,15704932382),(1230,1135039063399211180),(1231,136351858475181),(1232,1013416031379914897),(1233,1089973926376145066),(1234,8634076141075893010570),(1235,968376735967305887),(1236,1071953479747092526),(1237,1035929631336022183),(1238,932332543839166602),(1239,71939277589826895831220359),(1240,968361341193633926),(1241,118208171532426),(1242,102816753819802),(1243,98967926169768),(1245,16624574905800796888285198),(1246,1918659564040838266886),(1247,113810124955694),(1248,19647258394225192691040270),(1249,100615985488010),(1250,71939277558301695017074823),(1251,71939720181062681064751242),(1252,136343804387383),(1254,1139543212648243404),(1255,85222285721734),(1256,13208332681418425950255),(1257,1103514963975757970),(1258,614088989948021814905978634446),(1259,129206509420686),(1260,128658297012326),(1262,9150512907648506642489),(1263,7084369466306188484638),(1265,96217938935951),(1266,1139532765609935048),(1267,999917328333758611),(1268,8191322753710150467718),(1269,109411541598346),(1270,1053955573241077907),(1271,1117027414004408500),(1272,1445686270402904086),(1273,19647258430258388293386262),(1274,9335174031210683580598),(1276,1071952929991499918),(1277,129206508961863),(1278,1103514961828012178),(1279,16980344941),(1280,1085497268072218825),(1281,102816283967647),(1282,1094477525533655194),(1283,1117021363334692921),(1285,15973720219),(1286,12617969311018801094687),(1287,1080969473349263407),(1288,927828394320977935),(1290,69521425950599287017750671),(1291,69521425950599287017750662),(1292,623997044361407779714067169424),(1293,1013428127551529110),(1294,133605092835482),(1295,1040449725315760270),(1296,123709890961623),(1297,999917328870465671),(1298,8191349782456284315798),(1299,8191349782456284356758),(1300,8929296117045168758982),(1301,999920077314154635),(1302,134704738697353),(1303,123709622509772),(1304,8781618568468245332103),(1305,136904298930380),(1306,136352328261805),(1308,15101305032),(1309,1121515067424448672),(1310,133606300901530),(1311,129205166882955),(1312,8486326530506415587462),(1313,74962256122557184735445136),(1314,7121280982050149761170),(1315,16040878255),(1317,1116998822675251360),(1319,1042418959786412277015595376678),(1321,1013431976446238880),(1322,9150598492536249622688),(1324,8818557098109831831712),(1325,1094477526070542490),(1326,16175194339),(1327,1013431976714641568),(1328,139104060383445),(1329,126447528566823),(1330,963886330949066886),(1331,119310837670039),(1332,12987016787981636993041),(1333,842274846687944858),(1334,1094496769738989718),(1335,1139539913240846490),(1337,1094498969164882074),(1338,9150449853946866901047),(1339,9298276039463032791218),(1340,1058469621786099919),(1341,16980541665),(1342,136905573990569),(1343,999917328870744214),(1344,36572404367797585294180384),(1345,15772401742),(1346,1292581477406097430),(1347,26599578134303431016529942),(1348,549706433878633453079281008662),(1349,1292586425544015904),(1350,122059885224090),(1352,138554170409056),(1354,8302034753246612430993),(1355,1071983718934585510),(1356,8634076146573720010956),(1357,16926990841650492131688462),(1358,72844680538322124993282214),(1359,24181431311140196295327758),(1361,12550815903),(1362,8670992147220174094495),(1363,13577312604387119996945),(1364,1544788004408262688),(1365,29319698144468883111936022),(1367,134702725243050),(1369,68009899714168029969629340),(1372,932338592696614958),(1373,5030631862748276263157399928823974),(1374,1139541563380875469),(1375,29319698112943136233275424),(1376,26296202859679909463449626),(1377,134156727894231),(1378,279803768724178326555694850080),(1379,26599578080272879938953242),(1380,8966176068551893532811),(1381,71939757254709658328088714),(1382,1013428127820030159),(1384,122059348205715),(1385,123709890822301),(1386,999886538786586657),(1387,999917878962176135),(1388,8781708647057929658503),(1389,129205167022126),(1390,69521425955105635693084872),(1391,589328980125787105439929417928),(1392,111225344855148633803726895),(1394,75264635363109005894017224),(1395,1121520017039089872),(1396,8486331036855090659496),(1398,10551929453568162258970),(1399,1067476821644869837),(1400,75264487744112722557165768),(1401,136901614297260),(1402,13208413754460270772294),(1403,824256049930616982),(1404,8670987641971212140682),(1405,1013429227600077003),(1406,1094498966614499475),(1407,9187550532427432263849),(1408,101716839465128),(1409,8781690634856899731625),(1410,1121529913046130869),(1412,123708011634833),(1413,1139547611231781084),(1414,1071947980309143598),(1415,1080992019110232231),(1417,74961665957369359715942550),(1418,29319845722928921377816598),(1420,29319845686895725909377038),(1421,1139544311488717007),(1422,1058467972317143179),(1423,11437373169657520209951),(1424,74962293209729256948105416),(1425,139104530301141),(1426,36573843362462369485094944),(1427,1139544312227045589),(1428,1121502421430018193),(1429,132503232192657),(1430,9298240006267967496396),(1431,8191160601031942029459),(1432,8191322730618527293575),(1433,100949475365906288218857546),(1434,98416425255046),(1435,118208171499662),(1436,1121528814205984976),(1438,129206710821018),(1440,968387730009702535),(1441,16175128798),(1442,76171219038350535755956428),(1443,842260551895761030),(1444,1040432130444902538),(1445,4206335084793312657414),(1446,8892344075504718160017),(1447,1013431975707648145),(1448,4746633557316180335992107775025306),(1449,4888650045273050160963861810184224),(1450,1523827),(1451,1040449724778430602),(1452,1008911873942495263),(1453,133603213631642),(1454,255032272593907155633241767950),(1455,34156139369251542462447686),(1456,6641625096034969722911),(1457,8966171584196203159758),(1458,139102986608851),(1459,76171182144862937690120394),(1460,16980467917),(1461,12953452601),(1462,9187523502581048852648),(1463,7932942212797027139718),(1464,15201256648396795215928),(1467,1058459725308846237),(1468,1139547610761494696),(1469,8191327264458147061898),(1470,129207381917903),(1471,15772401871),(1472,15772426447),(1474,16175161566),(1475,1139547610761756872),(1478,34155991687204313848217632),(1479,96718677764131256539545629),(1480,999917328870269063),(1481,29319845722916825340444701),(1482,1589819052812550214),(1483,1139532766281089229),(1484,136354476007629),(1485,8892402627248079315142),(1486,1085494518957662409),(1487,132504104468625),(1488,1085498367919333575),(1489,1085498367919333552),(1491,1139544311555875029),(1493,767590530032437710360200798258),(1495,1094475326778867880),(1496,116008611299462),(1498,8302034751047991951563),(1499,8966158070098450612428),(1500,1058467972988231819),(1501,87971601719435),(1502,1071983720075436198),(1503,9335146996966924705946),(1504,1053953924913266859),(1505,12550815901),(1507,76473450479736795956920521),(1508,29319845686869884500394006),(1509,1139543212648243401),(1511,75264487721597473333584079),(1512,8929224051753341321418),(1513,1090000317541171405),(1515,12618036865563303231567),(1516,71939609680763667063554182),(1517,129205167038618),(1518,67103352950436192593264778),(1519,70730351792729715171868810),(1521,1094477526137757862),(1522,968361341193699466),(1523,8191327264457543311495),(1524,136902151168176),(1525,71939646596776408078729384),(1526,1139544862318362829),(1527,569514986882342018429739950214),(1528,8191327264458147504329),(1529,15772475614),(1530,132505379938449),(1532,1094496770006950035),(1534,139103993299117),(1535,139104932823221),(1536,102814740201606),(1537,1040449725516693654),(1538,73148830697834615089316020),(1540,181970382438406),(1541,1121529912375042229),(1542,1053957225595887754),(1543,8781708649257020006602),(1544,1121523865061089449),(1546,1089973926577488042),(1547,9335174030111171870889),(1548,1071962826737049773),(1549,76473450479738445022986409),(1550,842273747646120104),(1551,8523238036351483216022),(1552,133605830877331),(1553,130307027779789),(1554,1139547611231625431),(1556,3911052058430999183366),(1557,999914029798981786),(1558,1121529911972421813),(1559,139104597450925),(1561,819742003734659211),(1562,76473745663680668939780273),(1563,129207180632271),(1564,1121529912375124149),(1565,9335174029561080512725),(1567,139104597401773),(1568,134705946730703),(1569,1121530462131069129),(1570,1589832798117167152),(1571,1139539913442230472),(1572,9335169523761758757043),(1573,1842034374364004401),(1574,10551929453568162258958),(1576,12550627462),(1577,106115221397649),(1578,136902151168160),(1579,1094503914618151051),(1580,8966117537701804040339),(1581,1121529913046376658),(1582,1094496768799236243),(1583,8781582533071002132619),(1584,106114483224721),(1585,136352328237113),(1587,12987052816778589241376),(1589,130306356682952),(1591,76473708765688922161709228),(1593,1094477524124123270),(1594,38219483530618670629929661365341126678),(1595,1094493471136932041),(1596,1139547609419415733),(1597,9335174031760842121447),(1599,139104530170037),(1601,9150620988537844391975),(1602,999917878961627271),(1603,1121520016837714127),(1604,9150620954450769600583),(1607,131945757810735),(1608,9297807599670978142223),(1609,106114953126033),(1610,116009685147786),(1613,12550750365),(1614,123155906691105),(1616,129205167055002),(1617,1094503917571219669),(1618,69520872399639044158505094),(1619,8781546491630270398599),(1621,128657894359136),(1622,614086269754247219197479911584),(1623,133603213615274),(1624,1117027412326662344),(1625,123158188507169),(1626,133603213394067),(1627,1121529913046163637),(1628,1085494515534741673),(1629,12550750355),(1630,9335092949373081411738),(1631,13245271208861257801798),(1633,138554572169328),(1634,1139532765609918618),(1636,106114483216529),(1637,8634085138376321482785),(1638,132503030833198),(1639,8265082710607321956496),(1640,1080994218401956011),(1641,116009148244110),(1642,8966135548799832473746),(1643,130304208887976),(1644,71939720181062681064857742),(1645,133605831139506),(1646,8966135551548611543186),(1648,1040432681274695830),(1650,11806208973588706598929),(1651,106114885968032),(1652,79169199546399),(1654,1071970524324905102),(1655,9187491980683265974429),(1656,1139498677192310924),(1658,106114953125934),(1660,138553364791471),(1661,132504104665261),(1665,9298167937122211668057),(1666,9335061429120404799632),(1667,1071983720074961031),(1668,8523395679932774949014),(1669,1071958427885191337),(1670,16040943662),(1671,1925327),(1672,9335137998015349260457),(1673,117659959222411),(1674,968374537145081902),(1675,105563720744993),(1677,138553364791342),(1678,138555109081203),(1679,1089992620221554834),(1680,8929296117045101379750),(1682,1589895470011703334),(1683,9335146998065966678170),(1684,569519521387309359251695526038),(1685,68010268703105896915665053),(1687,1049465171377447046),(1688,1035947225669755014),(1690,15772401710),(1691,9335151511013455913098),(1692,1071985919098724522),(1693,1139547059328016539),(1694,1121502422168363180),(1695,12322888959833724805134),(1696,8670969619875919806561),(1697,13577312602188029493265),(1699,102816082665626),(1700,102816753819818),(1701,833262149740863630),(1702,8929093428670369226921),(1703,7896075758342134489233),(1704,968374537145409671),(1705,8191322730618527391891),(1706,601708380518645410685210747014),(1707,8191322738864864575623),(1708,76473413397078220452782240),(1709,7932816108707785031814),(1710,12550750367),(1712,8929066406522781909138),(1713,4503205017412707021638867528794246),(1714,8302034751047320739985),(1716,139104933011692),(1717,101716906614955),(1718,7600878270131204579382),(1719,1139544862251368620),(1720,76473561182699992212930731),(1721,100949106403997718168330257),(1722,1058470170803527855),(1723,8375664084311025746090),(1724,8781708627814932406441),(1725,1121502421899878560),(1726,67103352950441142543171730),(1727,8781442908838773792903),(1728,6494042137350181625991),(1729,788223404620783751),(1730,1071953480082710663),(1736,9187577558973266985127),(1737,623997044361407791257462669479),(1738,1058467972987986059),(1739,12987016787981905813536),(1740,13577348635934797389872),(1741,9335151511013657239690),(1742,139104396075228),(1743,16980476104),(1744,1117025211692531885),(1747,139104932954293),(1748,136902151110825),(1749,8892344075504718643412),(1750,16175194158),(1751,55011954355436876929957902),(1752,139104597450987),(1753,9187564047073665196177),(1755,1094503917571219657),(1756,129206240559238),(1758,129206576603278),(1759,15503966415),(1760,138550948642846),(1761,1121523865061171383),(1763,136354474958935),(1764,8855473062466562695215),(1766,134704335896755),(1767,123158255820974),(1768,1080981022584717456),(1769,136354475982937),(1770,1121515066753458342),(1771,616567892525618061064776859854),(1772,106115221545133),(1774,8929061902373466046630),(1775,824257699600760999),(1776,15772401839),(1777,1892559),(1778,1044958273215070297),(1779,842269347921715334),(1780,15503966383),(1781,123705796829338),(1782,68010268698602847581364384),(1784,12987016787981637378080),(1786,1116998822675218605),(1787,9298167906338033598497),(1788,837756402579759239),(1789,122056126210131),(1790,1071985917823238286),(1792,131955220553809),(1794,16926990787607296603275286),(1795,108202698242195238399959087),(1797,599232499111769452597506064552),(1798,9298194954321929101383),(1801,1094475325906346131),(1803,74962256325246109491724454),(1805,7121168378859754864656),(1806,9298276032309361516649),(1807,1139543212648112304),(1808,74961702850856957110714528),(1809,1949855),(1811,72543851211627149206864016),(1812,129207381909585),(1813,106115221414045),(1814,6789226074074862731402),(1816,8781582520427289559186),(1817,8191291231260732743815),(1819,9150639029324163661929),(1820,71032878404550149320851595),(1822,123709823729818),(1823,133605160050823),(1825,1053945129088696492),(1827,16980476129),(1829,72846562340433964538658987),(1830,15973753047),(1831,8855364983771751915550),(1832,139104395952301),(1834,1949911),(1835,1139547061408899245),(1838,1080992019110371496),(1839,123158188392481),(1842,250478230436384089981877696714356117725201),(1843,9335137996364538454189),(1844,91278068836016347458822161),(1846,13872496542763753201720),(1847,15101190319),(1848,129205167063215),(1849,7464674484083645453358037196857361),(1850,8265069192108703334433),(1851,999920077112828061),(1853,6899906541816393212043),(1854,133603213631658),(1855,109413756493959),(1856,1094477526137757831),(1857,6899911046515666509959),(1858,7121285486749356015784),(1861,8929264569304701395113),(1862,626472622319213125292392915116),(1863,76473413581745049245991084),(1866,9298262511619103187123),(1869,11807033199941621514272),(1870,11807033205447031390240),(1872,12987588745134581940303),(1873,1040432681274720431),(1874,4929207435329514336233676187443334),(1876,869293695404605585),(1877,13208413754460270772262),(1878,1040450275608486038),(1879,968375087236694151),(1880,1121502421430042769),(1883,133605092581515),(1884,16040878126),(1885,134156727574675),(1886,67103352950441142543343774),(1887,8486430115490425069607),(1888,1085495067438227601),(1891,100061396852759),(1892,1139547611231748280),(1893,1916987),(1894,1917114),(1895,133605092442262),(1896,133606300901577),(1897,15704998003),(1898,8781699614017601216678),(1899,133605092892873),(1900,279803768724178316658479456278),(1901,1089987120515678387),(1902,12322780866295170981919),(1903,100949106358957323512569887),(1904,11437373169657520111647),(1905,6125438744705404038538038238920710),(1906,106114684543121),(1907,1139544311555645621),(1908,1094503914618151085),(1909,8191075032088930541703),(1910,11806425149670160719904),(1911,11437247068317056942099),(1912,1121502422369714342),(1913,842270996987723910),(1914,8265069139324829949967),(1915,23878056036510077672480790),(1916,2398328957001978265617),(1918,106114617442449),(1919,1072087206259336866963938205728),(1920,130307900293291),(1921,86866720579599),(1925,1917053),(1926,1013416029702013070),(1927,8855473083357954695207),(1928,13208337187768711438383),(1929,614090803816416128956676489358),(1930,129206576603151),(1931,15772115083),(1932,1094496770007195795),(1933,8191142586633432547473),(1934,12987016787981905428497),(1936,999886538987937931),(1937,76473745411448850015985837),(1939,8302034751044568981649),(1941,13577312602188029632529),(1942,1396207697397170198),(1943,16175055023),(1946,15237276345301798739990),(1947,8302034753247350784207),(1948,123709823795354),(1950,139104933011676),(1951,136904298963161),(1952,136902151151776),(1953,1121502421631434912),(1954,1396217593001820182),(1956,9335174031210683621558),(1957,1085497268072161446),(1958,8191178615430451437703),(1959,139104530170069),(1960,1139543212648169648),(1963,14508844018487257410486286),(1964,76473708774696121416556726),(1965,1071985917487882413),(1966,623997044361407791257462661287),(1967,139104060121269),(1968,1139547611030438069),(1969,139104396075208),(1970,9335147005214604058805),(1971,1085497268072161425),(1972,842274297670353043),(1973,1121530462198112440),(1974,76473745663680668939722921),(1975,1139540460647653546),(1976,74962366798520776748540039),(1978,75264524651099022461124785),(1979,9150404801458388541468),(1980,133603213631627),(1981,871584749912597875665628561425),(1983,279794096099992167325771186190),(1985,108202661326189092844003375),(1986,9187573052623585460403),(1987,9187451442788792991913),(1988,1139543762806513837),(1989,1292624905967648790),(1994,9187564047073396727953),(1995,8781492448434943303822),(1996,552177781629452632989154664463),(1997,136351656190009),(1998,136352327213111),(1999,117659959279639),(2000,1085496717980688557),(2001,10551893420373096783894),(2002,1932092624492609558),(2003,9335169524304802873450),(2007,1139540463063621810),(2008,23878683284360327426474001),(2009,9150404794861318774800),(2010,1139547057717362845),(2011,7600923328665922953231),(2012,126449676312647),(2013,31131869222130632009891854),(2015,279807093454708262015361998880),(2016,1585388571379499040),(2017,64684246675825021929390094),(2018,1072111387911702669827462397966),(2021,8191178615430451536017),(2022,8670987650767372263578),(2024,138554572750960),(2025,9187577550726460014753),(2027,9335174016363987919017),(2028,2064618),(2033,130306356633800),(2034,1932097572630626336),(2036,1022572930636008767783925579855),(2037,138554573144176),(2038,113643491624268673533354039),(2039,133603213615258),(2041,16980476061),(2042,14508844018487257410486289),(2044,626472924366146531820909822121),(2045,11437823592292419944470),(2046,1139547061408858297),(2047,117658348609675),(2049,10588822942266880737311),(2051,129207180583113),(2052,7600761173241753772063),(2053,10551803340134145040398),(2055,1094492917622554763),(2056,128656686399566),(2057,931005871798895159290219675704),(2058,136355146842232),(2059,128655343992862),(2061,1139544862251368629),(2062,138555109621880),(2064,16912957547),(2065,128655344189494),(2066,70730351729650729529532554),(2067,138554169868318),(2068,120960373178443),(2069,1080963428250927248),(2072,8855364976073895190575),(2073,614089896642395533077114364104),(2074,138553499009120),(2075,1139544312495554741),(2077,106114483200145),(2079,86867928686625),(2080,9335174024610325127337),(2081,86871888371745),(2082,1135040161904246923),(2083,138552827338838),(2084,1523837),(2085,8855473044873370263623),(2086,2064570),(2088,1121496924475957398),(2091,1917043),(2092,1982650),(2093,113252852031503),(2095,131957100331120),(2096,26297162157915291007500302),(2097,76473450479738993033724076),(2101,284752505349182113926925770781),(2102,9150512881256066572303),(2107,8781708649256550097035),(2114,616567892931446430686386995406),(2115,589330187723265483283583090826),(2117,569519521055146351141120532624),(2119,12550594707),(2120,1094498969097560242),(2122,8855504605810728960144),(2123,75264487577461392254812304),(2124,5111783787408652625982233968566452),(2125,111225640025575111036100625),(2127,139104530211029),(2128,121509659500714),(2129,106113543676046),(2131,160950038534037874867708354574),(2132,9335137998013805789329),(2133,1058467972115931278),(2135,599233709365889761165228261514),(2137,14508844000472858901004305),(2138,26297162157928485549760526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c0728c511d9d 0x4c495401991b6 0x43db838d067e 0x4d45ab4013859e) (w 0x3947678495026e 0x19943bd86cf02ae 0x336c31d854b0c82 0x544008511089e)) (q (w 0x43db838d0026 0x273a009c2cf017e 0x2edc66289e50776 0x2484248854b06f2) (w 0x14442278cdb1c7e 0x43db8fd90c4e 0x4c24b8015859e 0xd1c32e8a068027))) (q (q (w 0x12540968b568037 0x113c288900f1d9e 0x6c009899a8047 0x33e44389188027) (w 0x2a8c098814d0c1d 0x8c07e80f70016 0x14642278cdb0a96 0xb3c00087b71fb2)) (q (w 0x2fe444e800a8047 0x405c30788db09ee 0x113c2888fd92046 0xb3c05f80010f6e) (w 0x1f1c00c87c881db 0x1dec36780ed1786 0x18ec24b86410cca 0x1edc1c6844f002a)))) (q (q (q (w 0x6c16780bf0002 0x2522009c0130046 0x37a47218019933e 0x1edc66d854b0a22) (w 0x6e16780bf0002 0x1b244528c631271 0x4dc09a800b11b6 0x1edc55183330fc6)) (q (w 0x6c40182cf0002 0x4e00980bf0cba 0x1dfc0108fe30d31 0x18ec32680150c4e) (w 0xb3c00087b7089e 0x4c76640219fb2 0x9bc49f80208027 0x18ec00a8aa30fe6))) (q (q (w 0x23ec80a801b1072 0x3f6400087b7089e 0xff2009c013059e 0x63a00ac88918d6) (w 0x14f2009c013021a 0x13c02e401b833a 0x8e7dc847a8043 0x86010850900b9)) (q (w 0x1ec202ec0730f11 0xc4401b40bfa016 0x1eb201bc1af0042 0x3b2474540ed8386) (w 0xdc01083110b12 0xd6c1e681b3006f 0x63e64887f4821f 0x43e0108311021d))))) (q (q (q (q (w 0x2d6c28483c30d3d 0xbcc072810d05ea 0xc4426f815b02b2 0x1e8403981770042) (w 0x65c3f78067033e 0xd5484a8d688357 0x6b46ec822d1bba 0x841de83110362)) (q (w 0x299c2fc8d20836f 0x6bc63c89170562 0xbdc778806707d2 0x820dfc0210622) (w 0x41c51941c598aa 0x71e3398dcd10ee 0xba4778835503e6 0x2ba20efc0210622))) (q (q (w 0x8e40ef8595038e 0x346c01084ad0622 0x39920e3c1c50a66 0x1eb43d382690816) (w 0xc440338cf90d02 0x65c0bb8dc10042 0xc4433c8579033e 0x14240e381c50042)) (q (w 0x2fca0e3cfd10f62 0x79e43b81df8a12 0x67c3c441c7838e 0x3a547424225838a) (w 0x19cc6e1846f212e 0xc4417981d10396 0x350c0d5422d8042 0x1ba445786b50ec2)))) (q (q (q (w 0x15e411281b50482 0x7443d68a11045a 0x8418881c705e6 0xfa40e28197033e) (w 0x2fa401041ab80ce 0x71412d81aa838b 0x8405082ea8357 0x382a050c1ab038e)) (q (w 0xdc48b81b31bb2 0x6ae0108311186a 0x19440d982331c8d 0x6ac1798d9103d2) (w 0x840508311038a 0x1a7c2b18678838f 0x425434c852f0a6e 0x31540f481d1033e))) (q (q (w 0x284010831105e6 0x35a40e04225838e 0x1ec4508830f212a 0xb6c1f48197033e) (w 0x28401b825b0042 0xd5c03382250f5a 0x7060108311036a 0x7040db8b09052d)) (q (w 0x6de0508225006e 0x19440df8fd317e5 0x37640e8810f0366 0xc441128037036e) (w 0x2fa40e380a10042 0xb5416740378042 0x840d5804f17e6 0x251a050c1c5006e)))))) (q (q (q (q (q (w 0x1a7c12482ad136e 0xbcc0f480370006 0x28401081c50622 0x26dc65d81d50016) (w 0xc34f8249055a 0xc4417981e9006e 0x43e05081c50042 0x1a6408782990bf9)) (q (w 0x6cc19a8e7d0466 0x1a7c12482ad136e 0x284179800303d2 0xc4403383e9038a) (w 0x373a050c0370042 0x3974339410f806e 0x42646a682d71baa 0xbc6f480a10622))) (q (q (w 0xef4778810f006e 0x25145f441ab8042 0xbc6f481ab05de 0x6ae010810f006e) (w 0x2c010831115f9 0x37a42a581ab039e 0xb3c0878037005e 0x43c01b802f1bc2)) (q (w 0x2840168d1a805f 0x28401b90350a2a 0x13c6a09034821f 0x43c050803710ee) (w 0x9140728952821f 0x425c0168a111b26 0xdc03383e90f5a 0x6d401780050142)))) (q (q (q (w 0x84188810f05e6 0x6cc73d81a2836f 0x6dc1078dd90386 0xbcc01b8c55005e) (w 0x6de0108311021e 0x255c107842d065d 0xdc00180210142 0x17f20dfc02f025e)) (q (w 0x425c6c9869f1592 0xc0db812f037e 0x19c1f4810f05e6 0x28401b80210622) (w 0x315c2fe41b7805e 0x76c0d78d930d3e 0x14050806707d2 0xc18882f3005e))) (q (q (w 0x7120dfc021006e 0x6dc0df81c18502 0x6de0e081b6837f 0x6dc3d6802d2069) (w 0x6de0508037037e 0x840db817718a9 0x1a7c1e182f4836f 0xc440338ef701ca)) (q (w 0xc62a8177036a 0xdc05081d10f5a 0x6ac0e28f7904b6 0x43c0178021036e) (w 0x3de400285608007 0x1fa2017c10f005e 0x1eb4016802f0006 0xdc0db81ab03a2))))) (q (q (q (q (w 0x38c5338a288007 0xd4c7ba85eb0fce 0xc4403383e905ea 0xa2414781b30042) (w 0xa3c5d7402d8006 0x34fa017c0030512 0x1eb201bc36b0756 0xc02785971e5e)) (q (w 0x3dd43e8802c809f 0x13c010831106a6 0x2092016c0030506 0xa24016802f009a) (w 0x2fa4001802100ca 0x863d980038042 0x1ee2016c6470abd 0x35ec308402fa086))) (q (q (w 0x772026c7b902ee 0x174c0d9404f840e 0x2860f48af680cf 0xb9c17282c50199) (w 0x38e44c8662819b 0x2002087c9df0fe5 0xc0c43d41ab94ea 0x1eca0dbc80f106a)) (q (w 0x1a746bf41bf991e 0x3bd43f441c184fa 0x7160f0872a8387 0x71e3f7807f1089) (w 0x1eb20edc30313e5 0x1bcc5b841dd8bf6 0x135a0f4c8e50606 0x170a103c4d31a3e)))) (q (q (q (w 0x3e92112c5bb19ae 0x2112116c6f906d2 0x3c43f5423ba096 0x1a14408423d9016) (w 0x273476642499002 0x162c1b0905912f2 0x986230881484bb 0x5f2136c25d02f9)) (q (w 0x23ea0bec26d127e 0x99c3d6426d9602 0x1efc3d986051bc2 0xdac2aa888f0ec2) (w 0x1f540c4874684df 0x9bc434883110b6 0xc343da89f50a8a 0x1edc08581b31872))) (q (q (w 0x3b442c383a5073e 0x25e43858a7d0af2 0x1ee2137d0590c8a 0x8c39987411d42) (w 0x6bc13684410f6a 0x13ac0be84d920b2 0x27d42d3869e852f 0x11b414b81b30626)) (q (w 0x36dc25490070f6e 0x13642eb826f092e 0x24fc82c864502fa 0x35a476684eb0b8a) (w 0x5f682684f720b2 0x9be41a84071055 0x9b214bc5d71ad1 0xa66322870b14fa))))))) (q (q (q (q (q (q (w 0x1ee45628b930fb1 0x1eb43da87b3141e 0x8d42d780c31a16 0x1340d280091ad2) (w 0xc5c57988ef1eda 0xea423682fb04da 0xa5c14c8497110e 0x144434e84d90a92)) (q (w 0x13ac32281470f62 0x97428a851309ee 0x5f425c88fb127e 0x1368268ecd20b2) (w 0x5f62a48aff0449 0x8d63248b05034d 0x9763c986810f4d 0xf1424889cf09a1))) (q (q (w 0x14443bf844f15ae 0x89611a822484db 0x41640268f3d2099 0x28346b6823c809b) (w 0x11ec3c0847d08f6 0x37c44a08bd6846b 0x36643a88af4847b 0x4fe1c9813e852f)) (q (w 0xc1407980eb1379 0x127471f87b681e7 0x4a46f54299892e 0xab612783348557) (w 0x108c214843306c9 0xabe5a788cb145e 0x114c07c854b0c7d 0x1eba07cc5110576)))) (q (q (q (w 0x9a448642c58006 0x35a43e042c980ea 0xb6e214878885ab 0xd614680350181) (w 0x292a060c64514f9 0x2c9c60d42e98006 0x72c17942eb8b9e 0xbbe19680128397)) (q (w 0xc3e2758bfd059d 0x8bc0058d691ee1 0x1a7c73e8f790616 0x8be0018509061e) (w 0x502185cff50f55 0x1a5a0a0c17710c2 0x4fc292430f85b2 0x1d041a7834d0a4e))) (q (q (w 0x1b1c36286c30dfe 0x14446aa413f867e 0xad41fb4311800e 0x3bba197c333066a) (w 0xad400940eb81d6 0x17cc6fe4339859e 0xe6436a86088683 0x15243cc4343872e)) (q (w 0xd965818e1686a7 0x2d0a1b7c5031e9d 0x6243d943798a22 0x1fa21bec7a90f72) (w 0x3121c3c8091582 0x401c1b340c58a12 0x2fb45ef438d986e 0x237c552863e8723))))) (q (q (q (q (w 0xe5604e87ac8727 0x89a1ccc5110ab9 0xf2c61443ab91be 0x3db46d44047808e) (w 0x11b21ddccaf0366 0xef6322870b1466 0xd9a1e1cce90f65 0x13321e3cca31b6e)) (q (w 0x113c21b8ccf07ba 0x35fc46f43c99dae 0x4c16783390366 0xf2e4c788eb1f2e) (w 0x47c28a8eeb0ecd 0x37e4278889a879b 0xf3e1b18341089a 0x996132807103c1))) (q (q (w 0x216a05dc8cd0175 0x1036427886d18ce 0x1e22207c3c30f55 0x7c4e2430b8616) (w 0xd4412d82368827 0x10b622782ce846f 0xb3c00982b91d99 0x10de133888a8863)) (q (w 0x117e2f9851315b1 0x10c2230c51716fd 0x3d7c18e44639a1e 0x36406a8b3c8937) (w 0x12e65e49034893f 0x25e002809717dd 0x13761b4806d2169 0x137e68381d31e25)))) (q (q (q (w 0xd960ea836505ed 0x13862b781f71c2d 0x37c2083c107145d 0x5b2272c8d51216) (w 0x20ca040c11b0102 0x2b720b6c79f04e6 0x634040452f97e2 0xd9c016848e8103)) (q (w 0x462016c5110946 0x5c208cc1910a1e 0x3c6a247c1910a1e 0x14646a94533832a) (w 0x15563918d428aa7 0x2a157c19b055d 0x154e5988f210aa6 0x8442fa85e71ce1))) (q (q (w 0x157e59e82ce8abb 0x3c7227ac49d09e9 0x28ca2b0c269129a 0xfda2b1c53d152a) (w 0x1a9435c456b9e82 0x15be4688af88adb 0x11fa2c1c4f71ced 0x2c622cbc36b093a)) (q (w 0x135c26883af09b2 0x1d047e084cc8b87 0x56454f86c5075e 0x17322e9c5c3021a) (w 0x111c34c43d187a2 0x46e08d86ee8b9b 0x176e012801f0eb9 0x3d8a2f3c211155d)))))) (q (q (q (q (q (w 0x3e2c0ad46119c3e 0x89c0368253053e 0x94e16783cb0422 0x392a1e5c47907dd) (w 0x1a7430c8cb90b0a 0xb4c49e427f84fe 0x2462fd809088f3 0x1ed2068c55501a1)) (q (w 0xc7ac45559702 0x246c57d877e8c2b 0x1ef43a487b5094a 0x23722aac555059e) (w 0x15562aa83e9094a 0x12942aa8c470e11 0x142c5f945558942 0x186678585558aaa))) (q (q (w 0xce415c83f3172d 0x28bc28580131d9a 0x1f14252891b0aaa 0x15562aa82cf0c32) (w 0x393230ccac30f81 0x18ea311cfd90bd2 0x23a2239c47308ce 0x227c5bd46438892)) (q (w 0x36ac21384490b1a 0x155428584eb0a76 0x4bc6f344278c46 0x188e285800512ae) (w 0x19f43e284eb0fd9 0x355c00587830f82 0x4cc31185550a16 0xefc27587848c47)))) (q (q (q (w 0x1f0433e87c5059e 0x5d40038783014a 0x188c4d980ab0266 0x2a055c50b0aaa) (w 0x4cc0ba80ab190a 0x2ae4d985550a16 0x1e240ca8b3116dd 0xb3a055c50b0156)) (q (w 0x4bc19a82151d6e 0xd043da40ab8156 0x1a1c7d887bd025f 0x1fec3d48789067e) (w 0x155434087c5120a 0xcfe05587b10f66 0xcfc3d682131d99 0x1f02109c0ab03fa))) (q (q (w 0x8cc153862392d2 0x27e40da829d05ce 0x17d438c825511b2 0x1bfc37986870f7a) (w 0x3943d4827319ca 0x14cc4aa848f0f12 0x1ecc21387bf0a16 0x1ebc00280ab0f62)) (q (w 0xbc482c42138426 0x1eb419f82010f7a 0x80605587b10426 0x802109ced71471) (w 0x806098850b15aa 0x806100813111c5 0x1540288a1d20b1 0x4162100c0ab0402))))) (q (q (q (q (w 0x2ac10089b314da 0x14f2055c5550a16 0x5dc68b82018a02 0x198c1a5860884ab) (w 0x4134275826c853b 0xa9e82c85551d9a 0x2c742fa871d0755 0x1ef43d6825b0422)) (q (w 0x1bfc33f8eed069e 0x39468b81570d8a 0x38fc2278a6d09da 0x109c3df85550a16) (w 0xa9c05587ab0f66 0x2a178c7090f8a 0x38fc62c82b912de 0x3af411388a0867f))) (q (q (w 0x19a43d6833f1afa 0xdcc07283af0f6a 0x29b451c8a1d06d2 0x1eac68b8921089e) (w 0x155408682a70156 0xbc438484ed0a16 0xd1427687a885e3 0x13ac3d987c505e2)) (q (w 0x189c2258ebc85e3 0x2ac1f489270276 0x142c178853b054e 0x241c16d433f8aaa) (w 0x124475e80e50c4e 0x1eac3d984270f7e 0x1ed4285853b0156 0xbc479e8c63067e)))) (q (q (q (w 0xe6c3dd42db8aaa 0x4c2bc857b0baa 0x1a5c5c686990dfa 0x112c214878904e6) (w 0x9543d98c6305b6 0x1efc29d84030156 0x3cf43e1850b084e 0x334216dc55505e2)) (q (w 0x39f434c8aef0b56 0xa9c21382db0d3e 0xb6e28582f10aaa 0x1eb46f48b650a5d) (w 0x10bc3da864300fe 0x9543d584230852 0x142c178853b0806 0xb3a19fc0ab0aaa))) (q (q (w 0x1da413287ad1bc2 0x100c4ff82730c0e 0xcfc12a853b0f12 0x2ac3d587b305b6) (w 0x155421387bf05e2 0x9b43de40ab8a16 0x9563e2867f0e12 0x2ae2aa82f10156)) (q (w 0x1cc20582690dd5 0x1ed43d681b90af6 0x2fcc5c08de10f76 0x2ac00187af0a16) (w 0x62132c4270f7e 0x2bbc2f18d7d1a76 0x391c39884eb0fda 0x1554285867f0f8a)))))))) (q (q (q (q (q (q (q (w 0x5440558003084e 0x663e182650f7a 0x67c6b28a390a79 0x2ac2aa850b04cb) (w 0x14f4109870885b7 0x643d581970a82 0x2ac2aa82db0f12 0x356427c42f18a16)) (q (w 0x1504178884d1496 0x643d581970a7a 0x155428582db0f12 0x660558003084e) (w 0x2ffc5778c050911 0x13ac00186991e7a 0x109c2aa850b0d3e 0x1c2416dc0190156))) (q (q (w 0x29b48478d7c85e3 0xc2aa850b089e 0xbc617880ab032e 0xd5c50c83151d51) (w 0x294c51d8bcf0426 0x155428582f10a82 0xb6c00c80ab084e 0xa9c2aa82db04aa)) (q (w 0x2f2c53084b28033 0x145481f42138b9e 0x344c04042558f72 0xa9e6c187ac8103) (w 0x23a16dc9f50f81 0x40fc1a3837d023e 0x2a047c7cd0f72 0xe4c82642f1a04a)))) (q (q (q (w 0x23c33e82f10f82 0x2c06c814d0f8a 0x1f347e58081079a 0x40fc08f817702de) (w 0xd1c1be82550f72 0x40fc1be82550aa6 0x1ee40bb83470f9a 0x23e66d87c08103)) (q (w 0x95616c828d16c1 0x13dc62983590d2e 0x9541ac42f182ee 0x154c3d5817706ae) (w 0x2043d981770a22 0xad482642558f72 0xbc4384844f0c76 0x1ee428885530f56))) (q (q (w 0x2043d9817704aa 0x2ca45b0835884ab 0xc12a8a4b02ee 0x5dc28885530f56) (w 0x9563dc80810f66 0x1546788a1d0e11 0x428c08f800b0092 0x95464e83cd12da)) (q (w 0x9560bb80810f66 0x2eec598896d0015 0x144412a9043030e 0x3d0a12ac7b902ee) (w 0x68a178cb292076 0xd1628e833f8266 0x1ee41a5c5090d3d 0x179c34b8143068a))))) (q (q (q (q (w 0x356414085f51942 0xa0c13a827b0366 0x3a346b74345859e 0xd1473882ce86e7) (w 0x58404c8c72868b 0x39c417788d286fb 0x178c1b0903285df 0xe6e14f8dae8727)) (q (w 0xbec03682ef0666 0xd543db835902ee 0x260a177ce550006 0x7ac19681b30c9a) (w 0xdf4177442794d6 0x234c107842704ae 0xbbe1ac83551832 0xab419881610735))) (q (q (w 0x5dc3db806d049e 0x178c1b0838482c3 0x424400586990056 0x2012156c32d0f32) (w 0x21221bec79100e6 0x10fa1cdc7a500e6 0x11fc6e9839b01c6 0x1be437987390ee2)) (q (w 0x1edc7e1837d163e 0x1eac0018f9f02ee 0xac1b483850742 0xab4199829f11be) (w 0xc1ac82fb0152 0x7ac6b786450c82 0xd5477381b303ea 0xab6156817481c7)))) (q (q (q (w 0x1ee44588c891555 0x1a0c3da82ad01ca 0x38c0cb8ee51ba6 0x7d40b08251041e) (w 0x6cc320864503d6 0xd5417d87b71ade 0x1a74738835902ee 0x291c77385ef0bf6)) (q (w 0x18da071c0030bf2 0x1a5a0b0cf3d0982 0x267a156c4c10c66 0x38c102833502c2) (w 0xbbc1aa8003148e 0x32bc3268d7081c7 0xa0c13d82750366 0x10aa071c34501c6))) (q (q (w 0x37d20b0c00306fe 0xc478822b0c8a 0xd647918a4a84eb 0x9ee0d8800306ae) (w 0x1a6479e90951be9 0x13ac141c1ad0006 0x584071827b033e 0xbbc0328da085df)) (q (w 0x3dec43142ef8006 0x35740d143458f4a 0x33ec14382830286 0x9ec17780e306aa) (w 0xa0e0b08275066a 0xcc015806d1b5d 0x24fc00585650ace 0x32ec09b84bd0d3e)))))) (q (q (q (q (q (w 0x35740a181a30152 0x18dc3228c3f0a96 0x6c418d8f3d055a 0xbec1778335035a) (w 0xa7c13d81770506 0x1edc0b082750662 0x16bc1dd41618006 0x35a46b78f4913ea)) (q (w 0x1940b080030c8a 0xa342758d0484eb 0xfdc0b081b31b52 0x9ee13a80031346) (w 0xac00542838ca2 0x42540cf846c850f 0x6bc169835506ae 0xa0c34a80e304f6))) (q (q (w 0x34c070427b80ca 0xc5416e40d388ea 0x19ec29b81a281c3 0x36a40f881f3051a) (w 0x50c06980e10366 0x9ec19983310ad6 0x2212069c1610506 0xc4d18edb0b62)) (q (w 0x3860328d6f0d2a 0xd541ab81932129 0x2a8c07081af05a6 0x358a070c0650d2a) (w 0x2410d8b3d0a2a 0x27f476d832d000e 0x268c1fb81931546 0xc06980e10ca2)))) (q (q (q (w 0x34e13a816101c6 0xfdc08e8197067d 0xccc0d98da9051a 0x34c5ff89a302c2) (w 0xc2a070c2750006 0x268c1fb817703fa 0x3e7c00187ad17fe 0x9d400180e301c2)) (q (w 0x6cc6d4828d04b6 0x3860b080d317fe 0x2410d85b109a9 0x3844fe8edb065a) (w 0x1a5c34c8bff1346 0x38c001827501a6 0xc52140d382c2 0x50e531899081c3))) (q (q (w 0xbec77041f18c1a 0x1b241aa81b9121e 0x7c40ad825b1b92 0x1ebc0f8c7ab0c1a) (w 0x5dc0cb87ad1f3e 0x34c07187b701c2 0x243c7fd40e18006 0x56c36086c903fa)) (q (w 0x1eec30681f38372 0x38c3d68177058a 0x1eac00181971f3e 0x1d34525427b832e) (w 0xc070827b06ae 0x35ba070c0d301c6 0xb647af8d491e02 0x67c5cf83571496))))) (q (q (q (q (w 0x584001850901c2 0x16ac50540e181a6 0x35244da86971ade 0x1d3413dc2d91ebe) (w 0x38c00183571496 0x9ea141c0d302c2 0xac628427b82c2 0xccc086893506d2)) (q (w 0x1ed403f8f5685bb 0xcd428982ef83fa 0x1eac16e874f097a 0x193415a898285bb) (w 0x7f482d88ec8617 0x390c198810d0be6 0x3c3a18dc7ad0666 0x1ed477b87b91db2))) (q (q (w 0xb5c26c8d6f0be6 0xb7434f831b0e9e 0x2d47cf87ad0f56 0x40ac0c98d4f0162) (w 0x76413d835504b6 0xc0b087b7035e 0x34c14181771ba6 0x178a13dc0e301c2)) (q (w 0x136434c88e71136 0x268c29587b5055a 0x7f43a088b9066a 0x1b143728c831e1e) (w 0x5840ad89911eae 0x38414181771ba6 0x1eb43d58f9f04f6 0xc3db80d301c6)))) (q (q (q (w 0xab403f8a82855b 0xb7607187ad0f56 0x43419a8bc109ad 0x14943a586cf02ae) (w 0xe2c14680308637 0xf9c1ef83f90f12 0x1a642f1836107b6 0x35bc37e831b09b2)) (q (w 0x1fc03887b505ba 0x5dc6e982ad00da 0x58413d81b30506 0x1eac7cf80e10f72) (w 0xc06980e30f5a 0xc6c26c8e8e855b 0x5dc6e98d6f0dfa 0x3e7c07087b90506))) (q (q (w 0xc06980e30f56 0x1fc6d742dd82c2 0xa0c0bb8b7f0f6a 0x1edc07187ad0f56) (w 0xd5417d829f0006 0xab616e82ad04b6 0xbec54d807f0295 0x1eac0f8828d06aa)) (q (w 0x5dc14f82ad0f5e 0x58413d81b30506 0x1edc07187ad1f3e 0x22e411d41f18006) (w 0x149426c889b0f6a 0x2a1c36284410e82 0x390c0868157126a 0x3e7c3d581f10666))))))) (q (q (q (q (q (q (w 0xa0c0bb8dd302c2 0x38407187ad0f72 0x7c600187b701a6 0x2a241df83c10435) (w 0x374c0b081331aba 0x38c3dc828302ee 0x146c3db80d301c2 0x37c59e423b83e2)) (q (w 0x20f41db821b0016 0x9ee0998aa31aba 0xab63e187f90f11 0x58411d80e504f5) (w 0x1efa11dc1f101c6 0x14a43a28999055a 0x7c40c9823b0d06 0x5dc6e987ad0f72))) (q (q (w 0x38c07080d30506 0x35cc13d87b483e3 0x58429487410f0e 0x64c3c480e502ee) (w 0xa0c3d687bb1f3e 0x1edc07080d31ba6 0x1ed211dc0e30006 0x8ec20482238446)) (q (w 0x3e7c0c981f10f12 0x3843dc82830006 0x9ee07087b88477 0xd540fb874d0365) (w 0x1e22156c2931d82 0x11fc39b87271ae6 0x8ec0c9822306d6 0x7c43d687bb04f6)))) (q (q (q (w 0x3840698dd30506 0x1e22070c0e30f6e 0x1fc03887b5055a 0x1eec07087ab03e6) (w 0x7c43d6817702c2 0x1ebc11d80e30506 0x102455540e18006 0xb5c6b7422386d6)) (q (w 0x81a11dce4318de 0x15d213dc13315a2 0x1be439c847f06d2 0x3444721829f05c6) (w 0x8b42b942838bd6 0xdcc14f863105c6 0x8b617d8e431ade 0xccc0868aed0f55))) (q (q (w 0x1b3c37d82e3053e 0x15c41b4847f0e76 0x1e8c60a8ffd0b5e 0x7dc141822d0be2) (w 0xa341aa82fb03d6 0x38143d541f78006 0x8b40da84e0845b 0x35247af810d0b5e)) (q (w 0x64c0bb82fb136a 0x58a116c5f10366 0x12f429c41638b62 0x58c1fc82ef066a) (w 0x2dc058825b17e6 0xc2c11d822d06aa 0x16641cf87ad0366 0x64c6e98f9f03ee))))) (q (q (q (q (w 0x3841628177033e 0x1edc071816101a6 0x3ebc5f941638006 0x8ec0b1869505ae) (w 0x3e7c0fb81b30616 0x5dc0cf81931ba6 0x34c00187b7058a 0x58e07080e302c2)) (q (w 0x24d41b483ad127d 0x1a5416b8333021a 0x2faa156c7b70d32 0x38c00183350b5e) (w 0x6d414342dd8be2 0x2a1c487862b05ce 0x55c49a86c906d2 0xb740868137026a))) (q (q (w 0x374c16287b7055a 0xc2c11d87c10962 0x38c0b080d30366 0x2c46a7816301c2) (w 0x8b41aa80b5016e 0x7dc0d9830b0476 0xb140bb8dd31f3e 0x1edc07180d301c2)) (q (w 0x67c0c981610006 0xd5205ac1930f56 0x6cc05a82930e9a 0x64c6e98f9f03ee) (w 0x58407187b7033e 0xb14070800301a6 0x38c05940b582ee 0x1a5205bc0d3016a)))) (q (q (q (w 0x9ec16b82190b62 0x2dc5518d5d0a2a 0x2de0b080e30616 0xd5417d81eb0505) (w 0x2dc0d9828f0b0a 0xb140b080e30f6e 0x2de0698dd301c2 0x2dc7cf85eb1c45)) (q (w 0x2d0a05bc0e10006 0x2de07080b70a12 0x8ec32583931c8d 0x2dc06981611ade) (w 0x3845f980e30a12 0x2fcc5a840b78a12 0x1eac09985151aba 0x384001816101c6))) (q (q (w 0x5840a880b282c3 0x34c07180b5016e 0x149433388628167 0x15c445287410af2) (w 0xda436486c5036a 0xbc5638aed1c0a 0x3ed45518f9f0f56 0xbec16280e10f6e)) (q (w 0x23342d7810d05a6 0x26d402b8d9b06b2 0x1a5c26c8f5f1a92 0xc5258dd305b2) (w 0x38c059835701a6 0x292c16c8a7a816b 0x34c05983570006 0x1c412240b3816a)))))) (q (q (q (q (q (w 0x2024372879b01e2 0x12743a58a68816b 0x1c462686cf1956 0x417c02690150bca) (w 0x36c06f8f38816f 0x4c275874f057e 0x41b4486886c81a7 0x2d72070c8131092)) (q (w 0x1c443e886f04d2 0x58600c87b681c7 0x3ce20b1cfbb0f75 0x18fc3e041f789d6) (w 0x11042a2862d0433 0x8ee0788160845b 0x1eb2122c4a31ff1 0x128c63c427b9a7a))) (q (q (w 0xa1e09886ee8507 0xb3a147c40b0591 0x24003801311be 0xab618887c08527) (w 0x3cf2164c2270f59 0x51e7ec8645028e 0x7ac2ba839d07f5 0x9d4339869d0632)) (q (w 0xae419c85111fb2 0x4c0a38631009a 0x161c1fd8fd88573 0x51c31882b9059f) (w 0xb3c33842b98026 0x4c0a386310572 0x178418c83bc8573 0x9d40d986970d2a)))) (q (q (q (w 0x19fc43342758a22 0xb3e0b3836b1c1a 0x51e15c854b028d 0xae60bb893b16b1) (w 0x327216ec0810f65 0x14740bb904305e2 0xbc613c83e485df 0xc2e204891110a9)) (q (w 0x1f02188cf030f69 0xac43e0431b889e 0xad615a87c08563 0x1f0219fc6490f81) (w 0x18e43e043738c9a 0xe4e31d87c086ff 0x1f021d0c63d0f81 0x237c3e043ad8a92))) (q (q (w 0xf9630e854e8777 0x1f021f3c6310f81 0x187416043f78c5e 0xfee32287c08583) (w 0x1f02213c64b0f81 0x11343e0442b8896 0x112e30e8456887f 0x1f02226c4550f81)) (q (w 0x18cc3e0444f88a6 0x115632387c088a7 0x1f0215ec2bd0f81 0x1b343e042bb8576) (w 0x11d650e87c088af 0x1532244c61d13a5 0x18744f7448f8c3a 0x135653987c08963))))) (q (q (q (q (w 0x1f02270c65b0f81 0x2c9c3e044f99616 0x14e684f87c08a6f 0x1f022a4cba70f81) (w 0x24843e0454d9646 0x154e61287c08a9f 0x1f022aac61d17a1 0x31743e045659816)) (q (w 0x15ae5df87c08acf 0x1f022b8c61d17a5 0x2fe43e0457598ee 0x166666e87c08b0b) (w 0x1f020d3c1a70f81 0x349c3e045ab996e 0x178665a87c08b5f 0x24022f1c61d1ac1))) (q (q (w 0x29dc3e045e78c3a 0x189e4b287c08c1b 0x395a315ce3f0f81 0x3a043e0462d8c3a) (w 0x18c673e87c08c5f 0x1962319cbe30f81 0x187432a46398c3a 0x18f661687c08c77)) (q (w 0x1f0231fccd50f81 0x3ba43e046439d6e 0x191e51e87c08c8b 0x1f02324ced70f81) (w 0x3aec3e0464b9d9e 0x170630e85c08c9b 0x1f0232aced10f81 0x1c2c3e046579e7a)))) (q (q (q (w 0x196e7b287c08cb3 0x1f0232ec61d1eb9 0x3c643e042cd859a 0x19ee75287c08cd3) (w 0x1f02035c61d00d5 0x18d43e046a591ba 0x1a9e30e8f888c6b 0x1f02354c61d2089)) (q (w 0x1e643e046af9842 0x48609087c08d73 0x1f02360cb630f81 0x28143e046c38efe) (w 0x1b365db87c08d8f 0x1f0236aca4f0f81 0x31cc3e046d79f0a 0x1b7e52d87c08db3))) (q (q (w 0x268a370c61d215d 0x18dc3e046eb8c3a 0x1bb64bc87c08c6f 0x1f02377c61d13f9) (w 0x1e8c3e0458f8b1e 0x1c2e30e8ffc8e13 0x1f020ebc1d70f81 0x1f2c3e0471196b6)) (q (w 0x4ee09d87c08e2b 0x1f02062c0c50f81 0x18742ec4125824a 0x1c6662d87c08bb3) (w 0x1f02103c61d040d 0xbac3e0426d84da 0x5f60be87c085d7 0x1f0238dcc7f0f81))))))))) (q (q (q (q (q (q (q (q (w 0x1874124432f865e 0x30606087c08493 0x1f0214cc2990f81 0x8943e040f981f2) (w 0xdbe1b787c0844b 0x1f021dec3bd0f81 0x32bc3e0471f9fde 0xd4e1a987c08e47)) (q (w 0x1f021e3c3c70f81 0xeac3e0402d805a 0x1cb662b87c08757 0x1f02397ca6d0f81) (w 0x187476d43c98792 0x1cde58d87c08e63 0x1f022afc61d0abd 0x384c3e043cf879e))) (q (q (w 0xe661cc87c08e93 0x1f02129c61d04a5 0x40dc3e0447388e6 0x9d613a87c08c3b) (w 0x1e520a3c1470f81 0x142429e47519f66 0x14640998d568ed7 0x12141d4802a8a33)) (q (w 0xcd21d4cb13096e 0x240c19a4485934e 0x14645a3476d8bc2 0x2692095c4850256) (w 0x114460144858636 0x24bc0ae4519825a 0x1e060d789168eff 0x415a3c1c407157d)))) (q (q (q (w 0x11942aa479396d2 0x273421a4555899a 0x2a641b3826d0942 0x1b0c324831b07ae) (w 0x128606d8392886b 0x6a3ccc19b1e4d 0x232a3d0c19d1bda 0x1e8456984ff0836)) (q (w 0x34ac3b5441b833a 0x14340ce8cef190e 0x13fe1d6855c833b 0x184a0ccc199065d) (w 0x1d422aec6550c92 0x1dcc48989dd0812 0x250c45447a1893a 0x184c2bc87a1105e))) (q (q (w 0x212420480e08c27 0x42c30988630f4a 0x96c5d08a010a96 0x2309ca5d1746) (w 0x38607087a1875a 0x1e8e3358f9d0ee5 0x243448487a10819 0x20fc11b80750e0a)) (q (w 0x1e8c41789430f36 0x184c201841701c2 0x19041f3855d0f6e 0x8c433587ad0d2a) (w 0xa2c1448279136e 0xb7c52e8ba304b6 0x17742a681ad0362 0x24fc27584f709b2))))) (q (q (q (q (w 0xa7c6ae8baa80eb 0x1bfc0008cab0de6 0xb7c4178943046e 0x90403887e281c3) (w 0x15fc0b481b91aba 0x229436986610eb6 0xc143a882ff0d6e 0x1dcc3a587430606)) (q (w 0x884070849d0a56 0x320a070c2df0f5a 0x3c485981b51e96 0x1a1c4138d5d0fe6) (w 0x190407087a510ea 0x19ac3d685430d2a 0xa2413c89b70462 0xb7c2ff825b0516))) (q (q (w 0x13642ee81ad0362 0x3861c784eb09ee 0x186a118c2df1b41 0x168c2bc83eb0806) (w 0x1c9c45f8f830ab2 0x414f82e10dee 0x20fc372885b06d6 0x8de16f894310ba)) (q (w 0x242430d84030a45 0x239445d86f90af2 0x169441942798606 0x3e0c07980790486) (w 0x1bec44782ff05ce 0x1d2c3a087730d6e 0x50434a852b0c82 0x414f827902d2)))) (q (q (q (w 0x387c27b84d90442 0x17bc3d681b9093a 0xdac49f85dd1746 0x1dcc3208c2e80f3) (w 0x5064ee8e7501e7 0x20c4181818901e5 0x8dc0a080790faa 0x17ac3e182310f5a)) (q (w 0x2e8c70f85ed0bde 0x177416f87b701c2 0x24fc27584f709b2 0x27c474d407980ea) (w 0x19ac6ae8c751392 0x1eb412d828b136e 0x17b42f7829f0c7e 0x39406b8e670c36))) (q (q (w 0x19242ae808f173a 0x144418d8a250caa 0xb7c49f807500f2 0x13dc2ee81ad0362) (w 0x177434c84f309d6 0x13203ac5dd05aa 0x1d424790571f42 0x2ce44438b6c80f3)) (q (w 0x162c0d682df00f2 0x1d435385dd127e 0x190433140799ca2 0x1d403c862c81c3) (w 0x1e65d08b9a80eb 0xb72079c12b0165 0x2cc5aa414189d6 0x5060a084eb04aa)))))) (q (q (q (q (q (w 0x56a0c3c1870f71 0x116c5eb4189950a 0x88639984071fd2 0x23c35c80d70c95) (w 0xd9a11bc5990463 0x1c342e7854d00f2 0x19b42584079875a 0xa26181834c84f3)) (q (w 0x254217fc4090a51 0x104455343058a2a 0xe3e06c8924869b 0x116e04288c907f1) (w 0xf9454b843f06cd 0x144c4eb841303f6 0x7ee00f85f70aee 0xccc10d81b10581))) (q (q (w 0x19fc3d344b1866a 0x19fc07187a689e7 0x340c4414559929e 0x1e7c20884f28abb) (w 0x9a485944f38822 0x20343cf88670372 0x118c054457f90e2 0x16622d1c4610b33)) (q (w 0x3322ccc5a3085a 0x1fdc038807b0fba 0xc7c01d80970f5a 0x17b420b84128077) (w 0x16965da83f88b47 0x145e28b8449124e 0x415a2eec43f124d 0x17742cc851b16fe)))) (q (q (q (w 0x17be2468c5e8bbb 0x12342a081650a2d 0x17742cc851b090e 0x1c1c5078e9c82cb) (w 0x296439d8f0d02ee 0x11f425f84cb1186 0x169424b84650f9e 0x104c1fc87ad0bda)) (q (w 0x299404d80271c66 0x110407281650f6e 0x118c2ee85990a36 0x145e1b18af082cb) (w 0xfa42d184650315 0x1ee20c5c5990a36 0x100c55445a582ca 0x4246e9841308fa))) (q (q (w 0x36422080e50f6e 0x118c0b285990a36 0x104c0c58fd88827 0x17b423180d90212) (w 0x121c246854e8317 0x62e2d290570316 0x62a209d057087d 0x3f45d8418b877e)) (q (w 0x7ea243c3c10b32 0x118c0848027004a 0x3f62012c48701b2 0x7ee28b844b0cae) (w 0x195c3398f45129d 0x4c37d829f08a6 0x11f422583a70e76 0x7ec24b8465095e))))) (q (q (q (q (w 0x253a0fdc7b70882 0xa7c22982e30d2e 0x1cec82b80130df6 0x7ec6318dd308fa) (w 0x1edc0b2844101ca 0x62c01280d9097e 0x961df8463090e 0x14a434b84f31fd5)) (q (w 0x1d0400987b908a6 0x3946e9847d0e66 0x62e3db81650882 0x378c02681f11fb1) (w 0x104c22585a30316 0xefc26581710326 0x36408484bf0136 0x166401284630a36))) (q (q (w 0xd047664025890e 0x374c54487b88213 0x30ac44383a50ce2 0x114c3db802707f2) (w 0x12c4199831b0db2 0x59406c80e50212 0xd042cc851b09a6 0x118c0128ced0bf6)) (q (w 0x142318a64804b 0x24941a0842d004a 0xafa012c59901b2 0x42600988770e9e) (w 0x5ac23180d913ae 0x942cc81330982 0x364012813113d6 0x132c0b840258b32)))) (q (q (q (w 0x2ec404d80270802 0x940bb85990a36 0x118c2f78d128137 0x166404d802502ee) (w 0x5961c785988137 0x4cc084c4c10211 0x146c06c816502e2 0x17cc01281770b32)) (q (w 0x415a012c4630136 0x3a0c179409b8e1a 0x17a0b2c1b1061a 0x1ad40568159027a) (w 0x1ba4734405f8d7a 0x172438986bb00be 0xd0c22e86070b96 0x15b4007405f84d2))) (q (q (w 0x5640578017018e 0x1b3c35f824102b6 0x149c02f87690d6e 0x39ca007c26914d2) (w 0x1d2c3a286b71332 0x2b2007c269001e 0x223401e86e90d7a 0x3c134820311da)) (q (w 0x94756400f80da 0x96c308401783c6 0x2f2201ec30306a2 0x38202fca2701ca) (w 0x401c2ba40ad8af2 0x2be18d83bf13ca 0x17a063c3b91595 0x5a02fc4d90806))))))) (q (q (q (q (q (q (w 0x30040de4017819e 0x244a067c1cf03fe 0x3782070c23d0c42 0x15ec070413d8a22) (w 0x59403340e1880e 0x5ae5fa861680cf 0x62e23785030d35 0x5620dec2771b01)) (q (w 0x11c40d941e39146 0x4f413f8367127e 0x173c4148b431e96 0x415c0e8846305e2) (w 0x6d47a58d9e827b 0x184430541f18482 0x303c22f41fba0ae 0x7fe2f98b2d077e))) (q (q (w 0x5d2101c5f3135d 0x4cc07e823d810e 0x1b44a88b5484ef 0x12fc512427f8a22) (w 0x128c5ee8b8685e3 0x1fb47b7869300d6 0x1a7c17885b70b52 0xee45aa860b0a22)) (q (w 0x74c247406ba0ae 0x74e3ae800b1aea 0x1eb413f82030621 0x1ac28889e703a6) (w 0x2c82b806d16aa 0x14445aa806b13ce 0x74e18887ac80d7 0xefc0058135044e)))) (q (q (q (w 0x144482b8b3513d2 0x2d5403589b100d6 0x3f42ed81d28407 0x1ac101802713ae) (w 0x9e5aa806d20ae 0x415c0138f1716a9 0x1ae2618698804f 0x13a0e9c3bf08e9)) (q (w 0x1a746bc404f835a 0x39417b8f9e8407 0x9fe13e87ac844f 0x19e2178c3ad15fd) (w 0x80c10884571daa 0x9b2188c1ad0d3a 0xdfa083c31b020e 0x4c1d68709015a))) (q (q (w 0xb8c172829f036a 0x21da056c90f114a 0x2c09b805913ca 0x29fc24a80db0706) (w 0x1444009831b0c96 0xd9c1e38d0880b3 0xc6c24a43438a22 0x12421bfc5110706)) (q (w 0x14441e383430856 0x192c4af808e8687 0xdfc1a18d390c86 0x1eb21a1c3ad0be2) (w 0x3284026412b8256 0x1a740278f5b0992 0xc4618881b2809f 0x1ea43d58073017d))))) (q (q (q (q (w 0x144c3a586cf0f6a 0x2fe284851502f2 0x2fc3dc82ff0f69 0x1444289804d1ba6) (w 0x1e24284851502f2 0x30440f782f2817f 0x43465041ef8626 0x24dc0ab42ff95da)) (q (w 0x258c82f437f85c6 0x36f21c1d0570026 0x152c1c6889b07ba 0x1444047872f055a) (w 0x35606e80db01aa 0x42a06ec1210f59 0x1d22090c34109ba 0x2dfc07c438f83a2))) (q (q (w 0x143425a40f98a36 0x9e616c8278878f 0x42aa1eec50914bd 0x144439744138a26) (w 0x10b628785328857 0xc2a157c50b055d 0xc522430b8302 0x11be2868f3688af)) (q (w 0x38c2238c5110cf5 0x17e426f44878bf6 0xf2628883c8891b 0xd2242c5110909) (w 0xdd42b44035835a 0x12c650d8a3886eb 0x2bb225ac2bf0001 0x1e42261c0f11266)))) (q (q (q (w 0x132e40788091e3a 0x3e7c3dc8dc71511 0x1edc6988d2f0dda 0xd0482b44dd840e) (w 0x416698810489bf 0x2d63d680b50fd1 0xfe414d839f0ce1 0x149c2958403068a)) (q (w 0x127407887f28537 0x11ec2408671100e 0xd163db83691a5e 0x1e343f5909b0fe5) (w 0xec62644f38fde 0x3c405b803b95da 0x1ebc1d2867109e6 0x26641a283f91856))) (q (q (w 0x1d1436786fb0e66 0x114c14d874b0e82 0x1edc08280b50002 0x1eb400284df0636) (w 0x11042f6834112ba 0x33b42fb84d309b2 0x135c012883d08c6 0x20f464e83c10a26)) (q (w 0xf0428984d7004a 0x1b3c37d803a820b 0x1cec8138877129e 0x81c1b48f9f0902) (w 0x12c41fc887f0f6e 0x414275891509da 0x17dc2208025107a 0x144c67684d709a6)))))) (q (q (q (q (q (w 0xd0423183c10012 0x4161a08fd88077 0x134c275847509b9 0x41427584f7005e) (w 0x9421f883d08b6 0x33b426b84d30bee 0x14289803b09be 0xee23183c10012)) (q (w 0x9746e081812069 0x2540428c9c820b 0x11ac656429b8076 0x133c0a4801b033a) (w 0xf0428984ed081e 0xec04a8049010a 0x21443f829b02ee 0xdd200dc03b012a))) (q (q (w 0x25742898a39122a 0x13b443f40498bee 0x133c566853e8293 0x5dc00d829b0292) (w 0x25404283c10a26 0x144c269401b8076 0x6243d541498782 0x11043db84971f3e)) (q (w 0xa6e2ac857e833b 0xa6e14d80f1129d 0x409c1a2c7b70f5a 0x118c1e084210216) (w 0x245400d808512ba 0x2540a4804909d6 0x18d419b43758076 0x204a210d0271b82)))) (q (q (q (w 0x17141348671052e 0x1e44407854507ee 0x42d446885bf1016 0x14c0428421068a) (w 0x112c22087b709d6 0xfd41b4800909ce 0x1240ce8375073e 0xec03680950036)) (q (w 0xf04231895d0f5a 0x1260a48a390a26 0xe7c0248b811689 0x245451c837507ea) (w 0xec0a484eb09d2 0x1261e0851309ae 0x12426b80250961 0x1261e085130292))) (q (q (w 0x5c24788d120ad 0x144c1e0847509a6 0x2034208800e802f 0x1ff2007c791101e) (w 0x24fc05b90b506d2 0x1eb443b9023202e 0x254042806d12ba 0x1edc024801b0076)) (q (w 0x11042698463002e 0x2de1e0851309ae 0x371c54481890fd1 0x34bc69886ed1f3e) (w 0x12400d806d197a 0x25423180050f6e 0x5c00482070076 0x134c26b84670882))))) (q (q (q (q (w 0x15820a4c5130782 0x1fbc3c687eb0372 0x26641a641898fbe 0x16843d987dd1e1e) (w 0x15fc7ab89910d96 0x283c03680f1189a 0x75c05a8189001e 0x1eb405981490bbe)) (q (w 0x254042806d12ba 0x1edc024801b0076 0x5c004820708c6 0x135c269846709b2) (w 0x3e05b83c10a26 0x2de1b490b5129d 0x214036829b0bbe 0x5c3db801b0076))) (q (q (w 0x3c26984670882 0x118c1e0851309ae 0x75a0a4c95d0f5a 0x1b44ae8149016e) (w 0x118c3db801b0076 0x110400b8009040e 0xf0428984d709a6 0xec04a87ab001e)) (q (w 0x201c5ca852a801f 0xda469786711026 0x1edc20b85df0242 0xfdc1f1838d0f56) (w 0x14c2df82cd11a2 0x1364233800f0be6 0x81c26b844109a6 0x6c02480170012)))) (q (q (q (w 0xf04231803b012a 0x244205bc513000a 0x5260908c4d0806 0x132c20882691889) (w 0x2dc0a48791101e 0x1eac2e287b70f5a 0x3c2f980530b7e 0x135c22084d309b2)) (q (w 0x25400d8049002e 0x257401d806d010a 0x2de28983c108c6 0x202405a84170241) (w 0x3c16687ab016e 0x134c103844108ce 0x12400b87b709ae 0x21402980950036))) (q (q (w 0xf0400485130076 0x1dfa007c95d08c6 0x17c3cd86e500e2 0x267421281790f56) (w 0xa7c15f80e50362 0x29e42778473144a 0xf7c3d786c30636 0x36f471c848f002a)) (q (w 0x144c2f988d10b7e 0x1eb423183c10012 0x49c02b810d12ba 0x3c098813700a2) (w 0x24084863e802f 0x3c09b80170a96 0x4dc00b8ed308c6 0xaa41734017801e)))))))) (q (q (q (q (q (q (w 0x4c4093802e8037 0x108c43f403b801e 0xff409881270076 0x14428980170bee) (w 0x1eaa01dc3c1001e 0x32aa024c00f0262 0x405439b8ac7093a 0xb3443b9023009a)) (q (w 0xff409b8057021a 0xda42318a1f0f6e 0x144c00b85f70802 0xec00780510782) (w 0x4dc76940538092 0x12e202fc00f00a6 0x279444d8a7909b2 0x43407884c30882))) (q (q (w 0x10041b48889026e 0x12401d83fd0806 0x16fc00a8a1f0f6e 0x1441e0805f00ae) (w 0x144c00b85f7001e 0x3c09b80530492 0x19bc005400f88c6 0x32ca00ac00f0a26)) (q (w 0x415c0a3401785de 0x12618d84d08077 0x258c317812505e9 0x199431282e280a3) (w 0x1ff456f40538606 0x3d407c82ac80af 0x176c1f2857680bf 0x2160ea8ce11cfe)))) (q (q (q (w 0x112a04ac5f50695 0x13ac6ce40b79c4e 0x11f46fd852481eb 0x1bfc38287331212) (w 0x426284853e81f3 0x1e5a090c3ad0c19 0x18fa04fc08d013e 0x60c3f04125875a)) (q (w 0x60c41d4127902e 0x101c2e941498fea 0x62607282e68307 0x1c6a0cec50f0eed) (w 0x3dc28c41d589d6 0x92623c8ce083af 0x72a134c69d1f29 0x3f5a0e5d0410626))) (q (q (w 0x4a40cc429783de 0xa6e0dc82e48333 0xaa616c82d30725 0xab6715830f05d1) (w 0x1ee212ac51d04a9 0x1bd417242cd8032 0x12946b242d9919e 0x95416643458a22)) (q (w 0xd2e22784a084ab 0x207202cc34300b1 0x35ac12c4127824e 0x524432425784ae) (w 0x144453f83668293 0x5ee0bd87f484b3 0x1eb2128c2510f59 0x4b45974343850a))))) (q (q (q (q (w 0x1c6c0d9434d88ae 0x114407b849086eb 0xe7e072805881ef 0x17021e0c6fb05c5) (w 0x12ec01d804d0416 0x14446e983fb0d22 0xf8e5fe803a87bf 0x14446e987c507be)) (q (w 0x3e6414f8a9a87bf 0x7ac83587b11f5e 0x16443d48de505f6 0x13dc3da87ab1f3e) (w 0x5042898515127e 0x1edc1fd86510d22 0x14446e982970f5e 0x9f412941eb892e))) (q (q (w 0x3b645e487ad021a 0xec60b87bf1c02 0x1e2402680b305ba 0x1ebc3dc869d0616) (w 0x125c2888dd3052e 0x80c7c342538f6a 0x36c814420392b2 0x12ac1d187310582)) (q (w 0x1efc10187ad00fe 0x2cc3d9803b182e 0x3e7c1298521009a 0x144c28a87b50f56) (w 0xf7c0d9829703d6 0x125c1fd864f0ca2 0x1ee428887c51ba6 0x17142dd803a81b7)))) (q (q (q (w 0x161c3df848f0e8e 0x12ec49f87b50b16 0x15e434e81410a26 0x36c34b84d90ce2) (w 0x14446e987b90f8a 0x1346e941eb892e 0x335c31842038a22 0x130431e4253861a)) (q (w 0x1a541298275136a 0x29f434b81eb0406 0x1f1406d84970cea 0x1eb206dc5111ba6) (w 0x1a2c30541eb840a 0x5c3dc420581b6 0x94e3228146802f 0x159412981ef0365))) (q (q (w 0x8142888dd3092e 0x26d433a41ef8406 0x94e31e833f098e 0x1eb43de84ff009d) (w 0x36cc3df8ed90cfe 0x1ee434e830b0f12 0x144c3da80db0d16 0x8146e980170f56)) (q (w 0x7bc28a8f9f0406 0x82c01d404f8a22 0x13a13ac129066a 0x138c18c867508aa) (w 0x94c0d982750f52 0x81410181ef092e 0x1ee406d85111ba6 0x3e841d687ba809f)))))) (q (q (q (q (q (w 0x1fc0a387bf03e6 0x13c60c87ad1db2 0x6cc13a87a909c6 0x1ed406d87b90d3a) (w 0x3e7c00b87ab0a26 0x94c0f787af0a2a 0x14446e982050406 0x100c134404f892e)) (q (w 0x3b6429387890f7e 0x1b143a087b90616 0x51c18887ad1f46 0x80c129804f035a) (w 0x144c3da8497040a 0x5c3d581ef1f3e 0x36e2888dd30a2a 0xfb43dd83af02f9))) (q (q (w 0x1c9c06d851f1a7e 0x1eb47d1807f0d96 0x13c0d681470622 0x80c0f78f9f04a6) (w 0x1ee43db84970d3a 0x5c3d585130f6a 0x8142888dd30a2a 0x195c17686ec802f)) (q (w 0x36e6a387ac809f 0x8b20bec69d05e1 0x6e47c182e7053e 0x5e284801683df) (w 0x2d4a101cfa30f59 0x83431142058806 0x196c23881b30bae 0xd74555420d800a)))) (q (q (q (w 0x22e424687ac845b 0x190427b88c684d3 0x100c5fa88b1017e 0x1a742e7854d16a6) (w 0x9d627b87d2817f 0x1eb213ec3c10e75 0xbfc10142979942 0x3a8c0428b348407)) (q (w 0x96c0f840858d3a 0x1efc37381fb0b9e 0x3e8c45c807f0d96 0x307c7ff80850f5a) (w 0x1ed43d580170a22 0x142404087b90a26 0x10ec854408596aa 0x2aac3c485cf0806))) (q (q (w 0x3841b582230f7e 0x1edc3e180170f76 0x2aea0f8cb550a22 0x4f40e882111aee) (w 0x24fa09ec5e70a22 0x1d8c3c485cf1ece 0x13947d18ef90f7e 0x21417d813d0f5a)) (q (w 0x5c5aa85e703e2 0x144c3da87ab0f86 0x21628480810f72 0x243c39a805308f9) (w 0x80c3648053914a 0x21430541f196aa 0x1edc00b81f10f5e 0x1ed43d587c30a22))))) (q (q (w 0x21628480810a26 0x1efc7d183431ea1 0x1e2420184070d9e 0x165c1118aab0e76) (w 0x9a400541f186d6 0x1e410686af0f7e 0x1a740f887bb075a 0x1f0c28887b7002e)) (w 0x14243dc85130f6a 0x423 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,1581239),(7,1695883),(9,1917106),(10,129207381909638),(11,1826905),(12,1843415),(13,11437499269896189689875),(16,1499200),(17,12618608822715979284559),(18,14161666199),(19,14429347855),(22,75264155635162102235725938),(23,123155906789409),(24,62870636635062723996123271),(26,524949448326762066995364200593),(27,31435871731116696058249230),(28,1121499123834839191),(29,16712024287),(30,792358098593123057195991621664),(35,3911074576429740081158),(36,999920077984972914),(37,74962256289212361784475745),(38,2039994),(39,1139547610426310770),(40,102816686727282),(41,1042382087327481035551121268758),(43,4888650043460178359276727489347782),(44,127008022642802),(46,79170139054095),(47,8486470648442263855218),(48,138553900974139),(49,138553901662310),(50,139104932995265),(51,1121499123834781831),(53,139104060268699),(58,139104395567159),(60,9335137999664885588082),(64,15032918049),(66,74962071790211238361309206),(71,124259243802738),(72,8191291231262276444305),(74,15772426415),(75,8486434621845811880075),(77,132506319429747),(79,788217355561451536),(80,100617193595030),(81,9187491980680044454033),(83,927837191354318991),(84,117659959279767),(85,15101255872),(86,127247965455200005283831830),(87,9335110969269685969010),(89,139102583791803),(90,39881505382408466216133134021791768608),(91,4868335444997358468319292670738547),(92,102816619495563),(93,579418808948415062281202778248),(95,2821372338866431426156833970164805735350206496),(96,1139547609419292786),(98,9335065932173967745138),(99,71939757254711307595530378),(101,6937411062853300203674309803769935),(102,6287829244992428595538186706436102),(103,8670987630975894544551),(104,34155991682703462462791694),(105,1139539363686203574),(106,8486470633048295719026),(109,102815948292142),(110,842259450974584878),(112,2454456322406842629050850762940448),(113,41875550215019623198408184581956222993),(117,11437373171306787553299),(118,100616656707630),(121,1139516821147607199),(122,139104396075233),(123,999917878961758355),(124,794824606286236820655181135894),(130,9298167921731330768929),(131,1058469622255902834),(132,123709823778976),(133,129206576603334),(135,9150449851754554531870),(139,1292558934397468686),(140,1013410532143898771),(141,8191142586633432572043),(142,106115422740637),(144,76171477279255116385763442),(145,1139547059998621724),(146,71032915243979706371031154),(147,8265006138415519318049),(149,118210050646062),(151,129202952192078),(157,999901933895303246),(158,344406966158797309978502860403217819623539),(159,710606902395427608525661249562),(160,139103052914721),(161,569469042572393745457619320846),(162,127005875298350),(163,136904902959218),(164,9298167925029865488417),(165,1826894),(166,1139532765609566362),(167,1540347076943732806),(176,1843286),(177,69515263994895108306812942),(178,1121499123834855559),(179,138554170261582),(180,128655746875456),(181,8892402629995918655633),(182,8633940996796946661425),(188,1008893188419747873),(189,9298023791149957742625),(190,75264303281179433580699762),(193,549708850217639663341953867790),(194,85771571175457),(195,123155772473377),(196,1396198901304148006),(197,1139540462661181597),(199,9297870661063897899023),(204,869297542956982386),(206,1013397337870090382),(211,9187577556224219463794),(213,9150449853955188408377),(219,9150666030035837517881),(221,14899691695),(222,6457139642003507781767),(223,131954280636463),(224,1004398935513636999),(225,8265069173412978876431),(226,101249935685653398408126478),(227,8855364983772758269967),(229,1139547610426040489),(233,1058464123824849010),(234,139103321890930),(235,127008022716563),(237,36572404390318332344270870),(238,16040714286),(239,15772475617),(240,130868618266211813188427790),(241,19647110820264355939172366),(242,4612122915974116999197),(243,138553969090746),(244,626464155262989642046305091622),(245,102815948431406),(246,11806461178465904492561),(247,7261870192064704909931283600498710),(248,344404803850792513938344706155922596290582),(249,463020706561940834398324834318),(251,139103322128538),(253,16174678131),(255,9298240006267967496327),(256,9335065933273478987933),(257,5801351034983334026245465115451414),(258,4888650045269840278872400354279456),(259,8191318250108308570227),(260,120960373448863),(262,626468692793704956595667034226),(264,5132063719015978140312749134307350),(265,9335169526511544508630),(267,71939794188743396533059756),(268,124258908258418),(271,117651435413527),(272,8376924878735887951176224853385295),(274,75264413979659922675400818),(275,963871486468407319),(278,18943588268311194510422012579210027040),(279,1139534413333717165),(280,124259243548786),(282,846820507706706249576388157522),(283,1017931725769457778),(285,123698749366295),(286,8191070525740255682695),(290,626472924366146531271154008233),(292,1040432131384664214),(296,792727004046802990),(297,9187482970184066965618),(298,1761313),(299,8781483443984602022030),(300,968390482211733654),(302,138550948528144),(304,138550948839478),(306,1013431976446140561),(309,117277610963797497126060049),(310,1058466873208397938),(311,8855365002463449587776),(314,1139533865858891804),(315,8191322745461934268551),(316,134704738541683),(317,1121502422168338478),(318,1544765462205054998),(319,97318121644078),(321,9335174015815440072885),(323,999895335282401419),(324,11806461178467179749408),(327,34155954825249060334985233),(329,15705006227),(330,7084346957107501006992),(331,129205166882862),(332,608052477799702617),(333,11437445227251558113302),(334,7627097171416228316218063256559649),(336,17833685210871661313736710),(339,765704855117422638),(340,115461137539186),(341,123707608793245),(342,76473708666583886870077597),(343,123709487816849),(344,100617462112370),(346,102816485367922),(348,8264929570068720001055),(349,100617327632498),(350,102816350888050),(352,819754100241612915),(353,123158187483167),(354,1581110),(356,1058448728715903022),(358,1761376),(359,9298212981920081043527),(362,139104932954226),(364,255032575083620988169172074518),(365,9335174026812032729202),(366,15033958433),(372,136352395329696),(373,76473450479738444485828722),(375,1121502420691329057),(377,1121499123901980838),(386,102815008735374),(391,139102986379445),(397,14430134386),(407,869297543158382706),(412,15705006261),(413,14905261979072161218600),(415,136905640812658),(416,129206509060238),(418,1013428127148810385),(421,1098996516981465202),(422,8191223665721718603935),(425,1058472916428152946),(430,18943588268311194510422012578471608343),(431,216059672625224),(434,614090803816416128957213229191),(438,106114751733806),(439,139102516387954),(440,827042477460455760500823244872),(441,139104664068210),(442,1139531663547891826),(444,16175128791),(446,7600878292668978028559),(447,16926990841650492131721238),(449,131957100306544),(451,4543710409148386094868209466605594),(452,1049465170840576134),(454,129207180583116),(455,8523220017003560591474),(456,5132053817309458590760786575179914),(457,134154512908402),(458,113809051148334),(460,118207097659506),(461,9150512881256066441231),(463,127008022347799),(464,1099002567986659442),(468,41210611678794579635670724826560053383),(469,71031291772857637833588850),(470,129208120270962),(472,99740549559793661296336906),(474,8670969627573977489550),(475,932332544376094855),(477,842271545871089778),(478,76473745564587181741637746),(481,105562780213279),(483,1013430876330262673),(484,8265109733854554488946),(485,100948589850123809736286222),(486,87971601817735),(487,581896201401813011123535929458),(488,37480722275687667310362664),(489,1058448728715944075),(492,121510599155912),(494,123709823721632),(496,435806883542358030672054009992),(497,1139547609889472685),(499,134705409581170),(505,968389930576674995),(507,134705409843314),(508,936862535504150670),(509,139104933027954),(514,463043376060961994285355622414),(518,871584749544235018415329902624),(519,105563720646689),(521,129206509445262),(522,8781686130709462900941),(524,8265082711157211136016),(525,8302034750497967579293),(526,1139543212648177871),(531,139104664330354),(532,123709286916241),(533,118761685434482),(534,1013406134097363089),(536,1917111),(538,76472749435904151890018418),(539,279805884528870633537433624608),(542,113643491678320666228826199),(543,14295916658),(545,1139539913442271447),(546,12618090908207934595091),(547,130305953980587),(549,963886882650996851),(550,14161174642),(553,134704335839346),(554,136905641074802),(555,869296994677686418),(559,129206576603271),(560,15772344527),(561,1695927),(564,131953878524016),(566,9187577550176570228920),(567,1013430876934668495),(570,118211057238130),(577,9298239982621621100591),(578,8634044613675988369522),(579,932341341542989970),(580,1103499570611110003),(583,15436898419),(588,279805884750272098667825020966),(589,9335169523759879495848),(591,129206509035667),(593,136903762043084),(597,463043376061025054576750100511),(600,1013431426623332502),(602,8633913996094399987799),(609,26297162157928485549760538),(610,8486502173637977514081),(618,1017935575871864946),(621,71939646596776410427867342),(624,9298276030116244635762),(626,279803768576604373966018437152),(632,14832697501),(634,106390084357094681826557981),(636,1139547610761887858),(637,279794095989347741577211330592),(638,8117477204229461524614),(642,8855365002462174257199),(661,12987052816778924843040),(662,117659958239255),(663,69521425955105635693109454),(664,616566986052618781477324857513),(666,130869134851607621483626527),(667,1139540463198052466),(668,139103322153074),(673,1139543212648317098),(676,1139534964968824946),(678,139104060350578),(681,1139547609486778482),(682,8191345279956436992115),(686,9298276029016866521177),(687,115462613713011),(689,75263934305763911932313745),(691,999910180501217394),(693,9335043409226081976434),(695,1058470171139063982),(696,1058469621853167731),(702,100949475365906288218857486),(705,1139532765072941213),(706,999920074092601458),(710,139102651064474),(711,8634089657371460771954),(713,4503239656761006345797381390589966),(715,103367622153040725921095702),(718,8191286724913870004366),(725,1121520564580032626),(727,9335052412577918435442),(732,71939757259213806973010062),(734,8191196642474418495623),(736,1062978718233084019),(737,549708851730272677939047038990),(739,75263823593769874975285383),(742,1139531665829879979),(744,76473708761182573151494313),(745,549708849627267291789582917646),(748,76473598008653389694763123),(752,102814673166450),(753,6899915549564329934963),(754,128655343878160),(755,1139547060938580083),(768,34156139369260888915304480),(769,7600923336362504347663),(773,2064499),(775,128655343976476),(776,139104396075184),(778,9335169528161147633857),(780,134155586953330),(782,1139542662825025650),(783,130568453148416927244681254),(787,1139547610090455154),(789,118761685311602),(793,842274297670320242),(795,1139547610090717298),(796,76171366540235082543718515),(797,1139547061005746291),(798,1121511768487010418),(802,1058448729051603058),(803,128107534303346),(805,118207835979890),(806,134152969150578),(809,34155733468823776454246414),(811,139104932823154),(812,1139547609419415666),(814,623997044287575753677247668339),(820,999920076105867378),(827,1121530463204868153),(833,1080987069696835665),(836,1837536825339363386),(838,37783396393906147640672288),(839,626472622171621155555159703751),(848,213856219643910),(849,589328980125787104889837568134),(850,71032878418061497892143218),(852,1135029166250483827),(853,222652312666118),(854,124836680667673518697349151),(855,124257096065138),(856,1085468127255675049),(857,3023169),(858,3514655),(859,3547439),(864,8634076146573921337458),(865,120960709116018),(866,3383583),(867,842269348861263986),(870,8523368657785053610098),(871,3547423),(872,1801508028320399418),(874,1042382087290659613793833115686),(875,9187537010630480781426),(877,9298212978620606193695),(878,6125540257300004097690147737665578),(879,842273747041992818),(880,579423041664680870315107106931),(881,279798327561762288056119066655),(882,8486511180284925698087),(883,3481903),(885,842273197957398643),(887,1103481976277581939),(888,100616052662419),(889,3383607),(893,3547447),(894,136355885244595),(899,3547457),(901,1139547061005787251),(903,3285347),(904,102816619380850),(906,1085498914386649202),(908,1121520566325100658),(909,139102986346610),(910,8781492448984833540251),(911,102816485163122),(913,102816485294194),(915,3481935),(916,3514703),(918,1058448729051324530),(920,950359589014364275),(921,3383639),(922,3449175),(923,1139534414810308722),(924,3514711),(926,100957481266335730660638790),(927,963870385950048399),(934,9335137971623983227054),(935,139102986346675),(937,3449191),(938,1400676665629884454),(943,1035943925054292115),(946,16040910894),(947,87971601817742),(949,123709823844512),(950,842269347921576050),(951,1053964372421337235),(954,8486466157489234174016),(958,34156139261156903793066016),(959,16624574865262352122691598),(960,9335174029561080242357),(961,34155733468823776722993184),(962,120959836577951),(963,3383631),(965,9298086856938037305359),(967,932341340871843994),(969,16980222067),(972,1013431976445845649),(1006,8486322008206566809616),(1014,120960708993171),(1016,8486470650642897944723),(1021,1139534415279677585),(1023,67103500501862538332569746),(1027,9150593984536427307062),(1037,8265105217604838694970),(1040,5030631860934739919246071394730128),(1051,9335174018564420599962),(1064,932332544376094859),(1072,12550668447),(1077,827011049595584393299989028878),(1081,139103322112160),(1083,16913350842),(1084,1013430875927601309),(1087,86871888756769),(1088,85766269542459),(1090,115462278439071),(1091,14832836817),(1095,3383655),(1096,34155069282443334821085215),(1097,1445673074652561430),(1098,128652525150224),(1099,9150621011627119288416),(1101,129207381934287),(1104,8634076138875594662035),(1106,3449209),(1109,1117015867454554321),(1110,19647258430245742634549270),(1111,3383599),(1112,36574286124865180886564896),(1113,13872496542763753201752),(1114,69521425806464304645660819),(1115,2892063),(1116,279803768576604364068803043350),(1118,36574286196931022469922886),(1120,100617260703894),(1124,116562259992721),(1126,1053939631262097546),(1127,11142297321521979711530),(1130,11806425149669892284448),(1131,51683312953622706023219214),(1136,1013406134097330321),(1138,11437526296992653131814),(1139,586850681567820297040409387030),(1140,5131999338577299913829628325912590),(1145,995401079087431744),(1146,1139543212648366288),(1147,914316493377355804),(1148,123709823385754),(1150,9335137999664885547210),(1153,842269349062525062),(1156,3514721),(1159,3449143),(1166,55500299371676765250809424672625123375),(1167,139102114128026),(1169,34154552733070276633559054),(1171,123709286916303),(1172,87421577478278),(1175,1292563332980850710),(1178,26599578080260235488083990),(1179,2547999),(1183,16980353224),(1184,2892119),(1185,9150593972441799458873),(1191,138554170064950),(1195,8191196638075298168971),(1197,932341340804694166),(1201,102816619585650),(1203,842273747645841542),(1206,118208238706835),(1207,102816284008587),(1208,138554169753616),(1209,42041784819369028507202486142413168672),(1210,932341891634372743),(1211,138555110015096),(1214,34155069304946488477171729),(1216,15975272211790069907487),(1219,1040432130981970062),(1220,8486340029205837258813),(1221,13208413754460270542886),(1222,19647110820264355939139598),(1224,14508844000472858901004302),(1225,74962293218737005958398120),(1228,3481969),(1232,1013416031379914897),(1234,8634076141075893010570),(1236,1071953479747092526),(1237,1035929631336022183),(1238,932332543839166602),(1242,102816753819802),(1245,16624574905800796888285198),(1247,113810124955694),(1248,19647258394225192691040270),(1249,100615985488010),(1251,71939720181062681064751242),(1254,1139543212648243404),(1256,13208332681418425950255),(1258,614088989948021814905978634446),(1259,129206509420686),(1260,128658297012326),(1262,9150512907648506642489),(1265,96217938935951),(1266,1139532765609935048),(1270,1053955573241077907),(1273,19647258430258388293386262),(1277,129206508961863),(1279,16980344941),(1281,102816283967647),(1286,12617969311018801094687),(1287,1080969473349263407),(1288,927828394320977935),(1290,69521425950599287017750671),(1291,69521425950599287017750662),(1296,123709890961623),(1297,999917328870465671),(1301,999920077314154635),(1302,134704738697353),(1304,8781618568468245332103),(1305,136904298930380),(1306,136352328261805),(1308,15101305032),(1311,129205166882955),(1312,8486326530506415587462),(1322,9150598492536249622688),(1326,16175194339),(1327,1013431976714641568),(1328,139104060383445),(1329,126447528566823),(1335,1139539913240846490),(1341,16980541665),(1343,999917328870744214),(1344,36572404367797585294180384),(1348,549706433878633453079281008662),(1349,1292586425544015904),(1350,122059885224090),(1352,138554170409056),(1354,8302034753246612430993),(1356,8634076146573720010956),(1357,16926990841650492131688462),(1358,72844680538322124993282214),(1361,12550815903),(1365,29319698144468883111936022),(1369,68009899714168029969629340),(1372,932338592696614958),(1373,5030631862748276263157399928823974),(1374,1139541563380875469),(1376,26296202859679909463449626),(1378,279803768724178326555694850080),(1379,26599578080272879938953242),(1384,122059348205715),(1387,999917878962176135),(1389,129205167022126),(1392,111225344855148633803726895),(1394,75264635363109005894017224),(1395,1121520017039089872),(1398,10551929453568162258970),(1401,136901614297260),(1414,1071947980309143598),(1415,1080992019110232231),(1417,74961665957369359715942550),(1418,29319845722928921377816598),(1422,1058467972317143179),(1423,11437373169657520209951),(1424,74962293209729256948105416),(1426,36573843362462369485094944),(1429,132503232192657),(1433,100949475365906288218857546),(1434,98416425255046),(1435,118208171499662),(1438,129206710821018),(1440,968387730009702535),(1441,16175128798),(1444,1040432130444902538),(1445,4206335084793312657414),(1446,8892344075504718160017),(1447,1013431975707648145),(1450,1523827),(1452,1008911873942495263),(1455,34156139369251542462447686),(1459,76171182144862937690120394),(1460,16980467917),(1461,12953452601),(1467,1058459725308846237),(1468,1139547610761494696),(1470,129207381917903),(1474,16175161566),(1478,34155991687204313848217632),(1479,96718677764131256539545629),(1480,999917328870269063),(1484,136354476007629),(1488,1085498367919333575),(1500,1058467972988231819),(1501,87971601719435),(1502,1071983720075436198),(1505,12550815901),(1507,76473450479736795956920521),(1515,12618036865563303231567),(1516,71939609680763667063554182),(1517,129205167038618),(1522,968361341193699466),(1523,8191327264457543311495),(1529,15772475614),(1530,132505379938449),(1534,139103993299117),(1535,139104932823221),(1540,181970382438406),(1542,1053957225595887754),(1544,1121523865061089449),(1547,9335174030111171870889),(1550,842273747646120104),(1551,8523238036351483216022),(1553,130307027779789),(1557,999914029798981786),(1561,819742003734659211),(1565,9335174029561080512725),(1568,134705946730703),(1569,1121530462131069129),(1572,9335169523761758757043),(1573,1842034374364004401),(1574,10551929453568162258958),(1577,106115221397649),(1584,106114483224721),(1585,136352328237113),(1587,12987052816778589241376),(1597,9335174031760842121447),(1601,9150620988537844391975),(1607,131945757810735),(1609,106114953126033),(1610,116009685147786),(1613,12550750365),(1614,123155906691105),(1618,69520872399639044158505094),(1619,8781546491630270398599),(1621,128657894359136),(1624,1117027412326662344),(1625,123158188507169),(1631,13245271208861257801798),(1633,138554572169328),(1636,106114483216529),(1637,8634085138376321482785),(1638,132503030833198),(1640,1080994218401956011),(1641,116009148244110),(1644,71939720181062681064857742),(1648,1040432681274695830),(1650,11806208973588706598929),(1651,106114885968032),(1658,106114953125934),(1670,16040943662),(1671,1925327),(1673,117659959222411),(1674,968374537145081902),(1675,105563720744993),(1678,138555109081203),(1682,1589895470011703334),(1684,569519521387309359251695526038),(1690,15772401710),(1691,9335151511013455913098),(1695,12322888959833724805134),(1701,833262149740863630),(1704,968374537145409671),(1709,7932816108707785031814),(1710,12550750367),(1719,1139544862251368620),(1721,100949106403997718168330257),(1722,1058470170803527855),(1726,67103352950441142543171730),(1727,8781442908838773792903),(1730,1071953480082710663),(1738,1058467972987986059),(1739,12987016787981905813536),(1740,13577348635934797389872),(1742,139104396075228),(1747,139104932954293),(1749,8892344075504718643412),(1750,16175194158),(1752,139104597450987),(1756,129206240559238),(1758,129206576603278),(1759,15503966415),(1763,136354474958935),(1768,1080981022584717456),(1769,136354475982937),(1771,616567892525618061064776859854),(1775,824257699600760999),(1776,15772401839),(1777,1892559),(1780,15503966383),(1781,123705796829338),(1784,12987016787981637378080),(1787,9298167906338033598497),(1788,837756402579759239),(1795,108202698242195238399959087),(1798,9298194954321929101383),(1805,7121168378859754864656),(1806,9298276032309361516649),(1807,1139543212648112304),(1808,74961702850856957110714528),(1812,129207381909585),(1814,6789226074074862731402),(1819,9150639029324163661929),(1822,123709823729818),(1825,1053945129088696492),(1830,15973753047),(1831,8855364983771751915550),(1832,139104395952301),(1834,1949911),(1839,123158188392481),(1846,13872496542763753201720),(1847,15101190319),(1857,6899911046515666509959),(1869,11807033199941621514272),(1876,869293695404605585),(1877,13208413754460270772262),(1879,968375087236694151),(1880,1121502421430042769),(1884,16040878126),(1886,67103352950441142543343774),(1887,8486430115490425069607),(1891,100061396852759),(1893,1916987),(1894,1917114),(1897,15704998003),(1900,279803768724178316658479456278),(1902,12322780866295170981919),(1903,100949106358957323512569887),(1905,6125438744705404038538038238920710),(1910,11806425149670160719904),(1913,842270996987723910),(1918,106114617442449),(1919,1072087206259336866963938205728),(1927,8855473083357954695207),(1928,13208337187768711438383),(1930,129206576603151),(1941,13577312602188029632529),(1942,1396207697397170198),(1943,16175055023),(1946,15237276345301798739990),(1948,123709823795354),(1951,136904298963161),(1952,136902151151776),(1958,8191178615430451437703),(1963,14508844018487257410486286),(1968,1139547611030438069),(1972,842274297670353043),(1973,1121530462198112440),(1975,1139540460647653546),(1979,9150404801458388541468),(1983,279794096099992167325771186190),(1985,108202661326189092844003375),(1997,136351656190009),(1998,136352327213111),(1999,117659959279639),(2001,10551893420373096783894),(2003,9335169524304802873450),(2008,23878683284360327426474001),(2011,7600923328665922953231),(2013,31131869222130632009891854),(2015,279807093454708262015361998880),(2018,1072111387911702669827462397966),(2022,8670987650767372263578),(2024,138554572750960),(2028,2064618),(2034,1932097572630626336),(2037,138554573144176),(2038,113643491624268673533354039),(2041,16980476061),(2049,10588822942266880737311),(2052,7600761173241753772063),(2056,128656686399566),(2057,931005871798895159290219675704),(2058,136355146842232),(2061,1139544862251368629),(2062,138555109621880),(2064,16912957547),(2065,128655344189494),(2067,138554169868318),(2069,1080963428250927248),(2072,8855364976073895190575),(2081,86871888371745),(2083,138552827338838),(2084,1523837),(2086,2064570),(2088,1121496924475957398),(2091,1917043),(2096,26297162157915291007500302),(2097,76473450479738993033724076),(2107,8781708649256550097035),(2114,616567892931446430686386995406),(2115,589330187723265483283583090826),(2117,569519521055146351141120532624),(2119,12550594707),(2128,121509659500714),(2131,160950038534037874867708354574),(2132,9335137998013805789329),(2138,26297162157928485549760526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec29289410b2d 0x14417d81210d1a 0x8443e2904d12c6 0x14443db87c3002e) (w 0x1ee428987b50f56 0x48604285090102 0x1e43a18df10f7d 0x8460f887bb015a)) (q (w 0x41343468a8b0405 0x1ebc63182110f8a 0x5c34e80850242 0x1eac28887b70f86) (w 0x2043dc85130f6a 0x41da042c7b30a12 0xadc24789671b72 0x89c17a8c1f1d06))) (q (q (w 0x14447cf80e50d3a 0x1d34050831c8243 0x1eb427287bf0c22 0x144c3da8017027a) (w 0x1ecc28480810f72 0xbec2888f9f01ca 0x2145aa85e70242 0x1efc2e7870a827b)) (q (w 0x48409e87bb01c2 0x1edc00b8b550bce 0x1ee428987b50f86 0x2143d985090102) (w 0x8345a441218a22 0x1e2485487be827b 0xd742018409080e 0xac415d813d0f76)))) (q (q (q (w 0x89c02882f50f62 0x1ed43db801705f6 0x142404087b90a26 0x2147cf80e50f66) (w 0x2a09ec1210a22 0x1e410686af06ca 0x836289869d075a 0x258c02888c10935)) (q (w 0x1f0c00b85cf017e 0x1ecc28480810f72 0x14440428f9f01ca 0x22c205fc13d0242) (w 0x37c420387410442 0x8343dd80bf0f7e 0x1f0c00b8121027a 0x1ee428987b50f6e))) (q (q (w 0x3943d985090102 0x2fe28880851f3e 0x182c17d80512099 0x1c42090c5111f3e) (w 0x7943d4904d0252 0x2fc3e2860b0242 0x14243dc80851f3e 0x14543d98511002e)) (q (w 0x3cd47968aba810b 0x1d2c3a087ad0df6 0x1e43df8df11172 0x7c43dd8b55075a) (w 0xfa428a87ab1f3e 0x1edc3e180170d3a 0x14243dc80030f5e 0x144404280b30f62))))) (q (q (q (q (w 0xc3c62940798296 0xbc64e84f705d2 0x1e40bb85090a2a 0x2fe3058079810a) (w 0x1ea420481990f11 0x1b143a084f50a52 0x1ebc3e1904d0406 0x4863d587c50006)) (q (w 0xbc64e81992099 0x1ee47cf80bf0242 0x1edc00b85090a2a 0x1e404280030a22) (w 0x21682b80798296 0x1e2436381c10ed9 0x43403f80730f5a 0x318c7cf8ac11536))) (q (q (w 0x4c14f89630f5e 0x14443db87ab1d9a 0x1424040808500f2 0x2160a585150f66) (w 0x2fe7ec80b31d99 0x1e62888079010a 0x2bcc60e8ef3183d 0x2f6a042c1cb00ce)) (q (w 0x48601d83e3097a 0x2160e580b90109 0x194425e89b508d9 0x142403c851117fe) (w 0x52e21f8718827b 0x131c25789b51ed5 0xcfc129863d08ca 0x70628480790a22)))) (q (q (q (w 0x16241d684db02f9 0xbca0bec5110d3a 0x4843e241cb9bbe 0x4f43e241218cfa) (w 0x4f603c804d0cfa 0x13433e80b30f89 0x14c20f2c51100f2 0x23d42e781b30c9e)) (q (w 0x134305812118f6 0x1e42c085110076 0x1ebc7cf820283e3 0x1d2c09080850d9e) (w 0x37c401d804d0c16 0x1ed409e81f10f7e 0x1ee403c80170a26 0x1eac28887b705ba))) (q (q (w 0x305c5bc40858a2a 0xec04d85cf139a 0x1eb204dc60b00f2 0xebc03f813d9aea) (w 0x26c3df87830ca6 0xdac01d804d0242 0x1eec24785130f6a 0x5c28a87ab010a)) (q (w 0x1ee428887b700f2 0x704026408585ba 0x13247e6409b80f2 0x5f41d682250366) (w 0x1e434e8147009a 0x214090c09b0a26 0x39403f88d6828f 0x41443d681b51ed2)))))) (q (q (q (q (q (w 0x72c03386330016 0xc4c026872d12c6 0x14543d580790366 0x26e28987b50136) (w 0x1e404d86450099 0x1e2042c08505ba 0x1b3c101403b8076 0x26e23f804d0e76)) (q (w 0xec04287af1f3e 0x1eac0a387bb06d6 0xb7428985150f6a 0x14443db8079002e) (w 0x48609081e5010b 0x1eec01d836b0135 0x1eac1778f9f0242 0x1ebc28985150f6a))) (q (q (w 0x5c3dc80850006 0x142428887b700f2 0xee12b8ce0802f 0x5aa03cc3731b61) (w 0x24bc5764085850a 0x14ac424409b81e2 0x400c62641219b2e 0x744124803a828f)) (q (w 0x5ae00b8de08077 0x20120bec23b0f5d 0x7064158849007a 0xcea0e5c0171709) (w 0x1aac13581ed067a 0x17e401d41d18d42 0xee01d87ac83cb 0x2bb20f6c01717e5)))) (q (q (q (w 0x1c043648289064a 0x1efa0f8c303015a 0x3c52106c7ad1122 0x24fc5be42118806) (w 0xd4c0924223883a 0x5c1d684d5087e 0x89600b8b42824b 0x89e14480ad0e01)) (q (w 0x13ac2378c4114f5 0xf0c21981088493 0x16c4e3410982ee 0x7b482b4253930e) (w 0x9ae00b8de884d3 0x1eb480888910705 0x8943d881ed04d6 0xbb60a88cb30577))) (q (q (w 0x1eda0f8c0f103e1 0xc9411342ef8c96 0x16414f80e506fe 0x89e3d783030026) (w 0x89c3db81f10f5d 0xbb43e182690f62 0x1a1c66541f183da 0x7b40a881f1024e)) (q (w 0x5a2093c0171b7e 0x1eb2093c12703da 0xaec01041f1991e 0xf742598200844f) (w 0x345c276825502ee 0x13b43608877002e 0x49c11382691a2e 0x118c00b81ed02a2))))) (q (q (q (q (w 0xaee39b8872844f 0x7b411380d3024d 0x103a093c1ed10ee 0x134a113c177078e) (w 0x5c08681110246 0x24600b80908247 0xf42176c0171699 0xd246cc86090452)) (q (w 0x1eec2bd83070612 0xe3412442298f7e 0xbae2e882ea8493 0x66c21483dd1c41) (w 0x66e00b8501055e 0x152a157c0171e5d 0xbc63d78237007a 0x131213ac4eb04e9))) (q (q (w 0x2aaa17ac0170202 0x1274203865302aa 0xc1e229869685ff 0x394434983f7042d) (w 0x3e9c2f484f7029a 0x5c2ff90150fb6 0xbd617a864a842f 0xd3c4e0815501f1)) (q (w 0x16ba0aac017021a 0xc2600b8a6f1c3e 0x269427b84530721 0x96c18487d70026) (w 0xa6417a87b702aa 0x1a1c08684c5000a 0x118c19583250222 0x55600b82af0f5a)))) (q (q (q (w 0x210c1768fb10bc9 0x9d46ce8cab0fae 0xabc3d6821702aa 0xc940888687021a) (w 0x5563e284630656 0x1ed410680170375 0x2d54093815508c6 0x3c417741558f62)) (q (w 0x8364f981bb81ca 0x83210bcf770f92 0x83644182610606 0x1f0c76381db0f5d) (w 0x83427b80490f6e 0xca41928155042e 0x2d5408687b10222 0x9cc5c64155802e))) (q (q (w 0xac412b41db8822 0x17d40e78d5105ee 0x1bc0e8420d8202 0x746142861080df) (w 0x85e456832106fd 0x5c2e78bc71641 0x98420188e884c3 0x41a139c017178e)) (q (w 0x62c12c427589d6 0x27943ff83b90b5a 0x29fc06a854b127e 0xc6c11b864b0856) (w 0x5c0c140d5802e 0x18042cf87828307 0x429c191834e8317 0x96c3088ecc850b))))))) (q (q (q (q (q (q (w 0x56436286ff050a 0x6ca176c2af0f5a 0x1844148828b00f2 0xbb403f8a112022) (w 0x54423182af0f5a 0x1e65aa81550f62 0x5ac3d681f10509 0x7c60ac86c50dfe)) (q (w 0x1ed400b807f1a69 0x1ef43d8846303e2 0x5543d8868700f2 0xc6c13940798f8a) (w 0x4fe09f87da83e3 0x136427584f71286 0x1edc0788593042e 0x2d540aa815903e2))) (q (q (w 0x4054413812710da 0x7c600b80791026 0x1fc1cd80850f59 0x173c2f4854d03e2) (w 0x2161f48b55202a 0x1b1437f803d0f5d 0x32ac078859683e3 0x7c406989d92046)) (q (w 0x1cd437f82f10f6e 0x2d5409386c90d8a 0x9ce1e4826083e3 0x1edc0e8831b04ea) (w 0xfa45aa81271d8e 0x408c11b821e83a3 0x1eb40e8821f8a96 0x7c40ab815900fe)))) (q (q (q (w 0x5545aa8127010a 0x17a4347408580f2 0x2124085c41d0216 0x42c0e041d1a02a) (w 0xa7c1818ac08217 0x1edc08580132046 0x49c5aa81d105e2 0x24fc11184348217)) (q (w 0x5c18d8a7f04c2 0x55c10f80e50a5a 0x21408586ff0d8a 0x1e40aa8b55024e) (w 0x21ec0c18862810b 0xc6c50a80d48217 0x60c41140d5802e 0x3540728217103a))) (q (q (w 0xfa40a8810b0606 0x9b2085c7af0636 0x37c46cb849709b2 0x85c40e88230383) (w 0xfa43a080d501ca 0x1ebc181815104ea 0x279401485b881ab 0x39453f8495142e)) (q (w 0x1f0c06a86c502ae 0x1b403f87ad0bea 0xc6c11b82750216 0x85a014c01707d2) (w 0x1e441388131f3a 0x37c443440d582aa 0x312a085c49d0b2e 0xd444118689058e))))) (q (q (q (q (w 0xc0c14482171582 0x1b1437f80d50f5e 0xa43db8ec702ae 0x2d5403c8155024e) (w 0x2ba014c59b010a 0x13dc09f40af802e 0x27ec83040d589b2 0x547bf87ad013a)) (q (w 0x27ea04ec89b0882 0x274240813f80da 0x218a04ec89b0882 0x1cd404e84eb01aa) (w 0x1edc0788aed0d92 0x21ec4098849015e 0x2bc3da40d5904e 0x2774763821683a3))) (q (q (w 0x312a0f8c8051032 0x404c144835105a2 0x20040d588230d12 0x1b1437f86c9114a) (w 0x13ac2958808843f 0x1cd4407809d09b2 0x55c36287410d92 0x2741818216813b)) (q (w 0x2d540938157043e 0x1364714409d8b36 0x92210bc52b18ce 0x232210fc5f3082a) (w 0x36f43518791079e 0x1b3c0ac806d00de 0x202410b874b0e0e 0x3c40748801043e)))) (q (q (q (w 0xefc2f9809d01de 0x3540e887b703e2 0x1e40aa81270052 0x5c042815116aa) (w 0xc0c56087b68053 0x4c8118237053e 0x1f12037c54b202a 0x55403c806f0052)) (q (w 0x1eb2014cb55024e 0x11c1f8406f8112 0x412401440479a7e 0x1e629b8daa8053) (w 0x15a042c31b04e5 0x173c111841d1742 0x15e00b83bf015e 0x5c0ab810d1511))) (q (q (w 0xa601487b28113 0x5c18d8a7f0d49 0x3561618028813b 0xa72074c151044d) (w 0x22943b086930c82 0x2d7c39287870b8a 0x2da41b340ef87d6 0x97443983dd1ba2)) (q (w 0x345c27681770bca 0x13341d780ee82ab 0x1ed421f857b06d6 0x66c3df84030f86) (w 0x9543db817710e6 0x413400b8d1709da 0x345c276810902aa 0x54406a87bb16aa)))))) (q (q (q (q (q (w 0x3a4093802902fe 0x54468b80d509da 0x1a7a014c7b30052 0x9c41a840d5802e) (w 0x13401440e98602 0x1b3c435815a81df 0x5c3a087870e96 0x13e2a9804e8213)) (q (w 0xd841b184a90d99 0x418c1158610824f 0x154c84241558a86 0x74600b831b07f6) (w 0xc6c1fd85531bad 0x34c43b41f1802e 0x88e00b826481a7 0x3c43db8b5500b1))) (q (q (w 0xc9c173422781ca 0x14063422b8486 0x6d45de8bd906ce 0xeb409282370456) (w 0xc34387bd0be2 0x1b9c3d880c78f5a 0x1fc36486cb121e 0x2d5413587ad1f46)) (q (w 0x7340d94227844e 0x16146ca871b0016 0x73600b84f717fa 0x89e16282270f69) (w 0x89a044c8b70111 0x222113c0171b7e 0x2261df8217093a 0x5dc1ad82811939)))) (q (q (q (w 0xc5415c81b28457 0x3cfc2b14249862e 0x31a111c0170446 0x283439d86b70df6) (w 0x1e2c2ae84e10882 0xc3d780f102a2 0x2d5411382550f6e 0x31e340804d0f5a)) (q (w 0x54c194832b1375 0x99612a87b701e2 0x1dfc0ae8327022d 0x70c0e69008822f) (w 0x6d4132811700fe 0x31c55e8367177a 0x1ebc0788151024a 0x378c11382550f6e))) (q (q (w 0x3b2c2f883ad0f5a 0x3b2a063c00316aa 0x1ec400b80c71bc2 0x31c00180d2818f) (w 0xa82063c0c703be 0x3292092c26304be 0x5c2fd859d194e 0x73606387ba82bb)) (q (w 0x54411583470491 0x74c0e08840844f 0x9260b58eca8457 0x233a12fc4d91fc9) (w 0x4340dd4125824a 0x21a43a0822a84c7 0x8ae0ad8fbb0d8a 0x1fc3c584f711ed))))) (q (q (q (q (w 0x12423a81d30456 0x8ae00b859b02a2 0x210439a87410215 0x3eec36486c510da) (w 0x15ec3aa4265989a 0x3afc4248b4b05ce 0x1fc03d81c71082 0x4072132c15104ca)) (q (w 0x9941df80890246 0x434026822b0f6e 0xcac13183290222 0x166c34281150226) (w 0x1b41a081c28223 0x98c088885b1f76 0x54408683290656 0x3fcc3e241118d0a))) (q (q (w 0x44e27886c30b5a 0x40741a586411179 0x2bc09c80631fa2 0x44c6fc8a17001e) (w 0x125453f849706d2 0x8dc18d842b0a8a 0x31c0a880030376 0x3c43db80e5009a)) (q (w 0x3b2c3408685002e 0x3c3c0e08ebe8227 0xc9c0928840822b 0x1fc03d8077038e) (w 0x454091c11705ce 0x1b24487868502a2 0x1b143a086cb0dce 0x3874788411582ae)))) (q (q (q (w 0x45405780631fa2 0x13434282370a8a 0x55c36487530d02 0x320c0858ebe80c7) (w 0x1cd448781510246 0x1d0436586e70d92 0x45a08ac1570d8a 0x21b4641855b027e)) (q (w 0x4542b780890a8a 0x1343d680630f6e 0x18e0ab86c90ea6 0x1ec03b82a51695) (w 0x225c08b82e70aae 0x1a1442d885f0dca 0x1b24487875300c6 0xc088811302ae))) (q (q (w 0x9243d68ecb0b36 0xc3d7804d018e 0x1de0bb8efc80c7 0x22603181810f12) (w 0x31c04481630f59 0x1ebc12a87b701e2 0xca403181530006 0x3272044c7b90656)) (q (w 0xd9a03bc15100ee 0x17540368a110826 0x1f747f9811706de 0x31c0a88179020a) (w 0x1ebc12a87b701e2 0x1dc3d680890006 0x18c0c08ecb0d0a 0xd9c1e7838a820b)))))))) (q (q (q (q (q (q (q (w 0xed4088c41313ae 0x45c036807f0f6a 0x54408281cd0372 0x9543db80f1018e) (w 0x1eb404480030f5e 0x3b2c031868500ee 0x10640884105802e 0x1b40e180711b7a)) (q (w 0x1eb408286e5022e 0x3c4342808900ee 0x18c12a87b70f5e 0x31c0a880031d96) (w 0x18c0e58eca80c7 0x1ec06640638f62 0x55c0ad803f0372 0x18a01fc6cf0df6))) (q (q (w 0x1de00187af0476 0x106c09c849f0961 0x54403181d3020e 0x4132044c017001e) (w 0x1a140638089043e 0x972044c0630f62 0x37841a287ad01c6 0x1a0406386a504ea)) (q (w 0x18c3d8868500ee 0xe8203bc0170112 0x32c453d40cd8b5a 0x5c275853d14be) (w 0x1eec02e859281c7 0x1ed427580e3033e 0x1dc3db904d002e 0x224031804d018e)))) (q (q (q (w 0x395202ec0030f5e 0x84c03c40778bd2 0x413400b84eb0b9e 0x13402e806300ee) (w 0x38c3e2405d96aa 0x95402687b10d02 0x176031805d02ee 0xc02e80d300c5)) (q (w 0xd34009405d8f56 0x174031c0171a1e 0x1e61e6800a80ef 0x81a044c017050d) (w 0x5c0048131078a 0x7046928236818f 0xe4c1b982e8820b 0x44618d896d08ae))) (q (q (w 0x1eec24e82210879 0x37c43a08743114a 0x4443db87bf093a 0x1dc5aa805d0f6a) (w 0xdac6e9822c8227 0x101c08887b7022b 0x44c413886d10f6 0x1dc5aa805d0f6a)) (q (w 0x2fcc02687b9209a 0x4a089c1cb002e 0x1dc02e89ed08ae 0x13dc15640778226) (w 0x27940af8a7e8227 0xc6c72a85b309ae 0x8b208bc017046e 0x1ed43dd812386d6))))) (q (q (q (q (w 0x45c092c7b71ba6 0x64c34180030f62 0x2d54687807700ba 0x1ee482681ed009a) (w 0x3b3400b8b851d9a 0x45e00b849280ef 0x1502098c0170929 0x5c29d4139802e)) (q (w 0x54600b83fe827f 0x135a0a9c01709a5 0x5c266415b802e 0x58e00b817282bf) (w 0x12420b9c01702e9 0x5c0b74175802e 0x5c600b817082df 0x288a0bcc01709a1))) (q (q (w 0x5c52a4181802e 0x70e00b8a8c8377 0x2a520e6c01714dd 0x5c26a41d3802e) (w 0x88600b8a98843f 0x2d3a115c01715ad 0x5c5dc422d802e 0x8ee00b8566846f)) (q (w 0x1612124c0171845 0x5c615425d802e 0x99600b89e484c7 0x285a136c0171af9) (w 0x5c4d24271802e 0xa0600b8b1c84e7 0x2b42142c0171721 0x5c31c4287802e)))) (q (q (q (w 0xa2e00b86688513 0x2082148c0171625 0x5c694429d802e 0xa9600b86a88543) (w 0x12a156c0171e99 0x5c45a404b802e 0xb0e00b8a888573 0x28aa0a6c0170299)) (q (w 0x5c4ab42c5802e 0xb4600b8ebc858f 0x1b82176c01717cd 0x5c84542ef802e) (w 0xbd600b88a085e3 0x1dba17bc01711cd 0x5c09d4301802e 0xc2600b85bc8277))) (q (q (w 0x164a185c0170bb1 0x5c2e3430f802e 0x81e00b82068623 0x14ba051c0170145) (w 0x5c08d4315802e 0xc5e00b85c28237 0x1552192c0170ba5 0x5c1d44329802e)) (q (w 0xcee00b87988657 0x160a13bc01704ed 0x5c53f433f802e 0x8f600b823c8687) (w 0x2da024c0170091 0x5c07c40b7802e 0x80600b820081f3 0x1ed200bc01701ed)))))) (q (q (q (q (q (w 0x16a419440f78046 0x13ac3b5830b0d26 0x1740cb801901aa 0x1740cb81108617) (w 0x3340af41118616 0xd9c6588a6108ca 0x23e40968b69057e 0x13ac0ea876b07ba)) (q (w 0x17408881970006 0xd40d940cd8616 0x44611c81d8806b 0x1eb20e7c1cf0f59) (w 0x8e405240998132 0x75611c821a814b 0x1eb20ecc20f0f59 0x2343d640938126))) (q (q (w 0x83e12787ac811b 0x1eb210dc24b0f59 0x8e42fe40838106 0x93612687ac8497) (w 0x26aa123c2470f59 0x8e43af424f8472 0xc2e4f187ac857f 0x1eb21a2cd4b0f59)) (q (w 0x38b43d6434992b6 0x29e11c80a68697 0x1eb2135c26b0f59 0x23843d6434d9b0a) (w 0xd4e38e87ac869f 0x1eb21adc2392055 0x39bc3d6416b82d6 0xd8611c8a4086bb)))) (q (q (q (w 0xae21b1c2390fe1 0x1ac43d642b98472 0x55611c815486cb 0x1eb2163c2c70f59) (w 0x1b1c3d642af855e 0xe2e77e87ac8707 0xbc214ac2390529 0x1e3c3d642f18472)) (q (w 0xe4611c8e42871b 0x1eb21c9c2391199 0xc243d6439b92de 0xe8654e87ac8613) (w 0x1eb21d1c9750f59 0x35fc3d643a9890e 0xf0684387ac876b 0x1eb21d5c3ab0f59))) (q (q (w 0x46c3d64097812e 0x2ee11c80ba8237 0x1eb21e1c42d0f59 0x1db43d643c59206) (w 0xf2666c87ac878f 0x1eb2079c0f30f59 0x6f43d640cf819e 0xe3e1c787ac837b)) (q (w 0x1eb205ac2390169 0x2543d6423984ae 0x27e04f87ac812b 0x1eb2129c2530f59) (w 0x2443d641e583ca 0x5760ae87ac8123 0x1eb2113c2270f59 0x8343d640898112))))) (q (q (q (q (w 0x95e12a87b6841b 0x61e0bb8113030d 0x5e407284d91629 0x5e6226812d02de) (w 0xf8426c828d06e9 0x58c072801d162a 0x101c0bc800b010e 0x44c3da87bf06d6)) (q (w 0x33240bb8bbb04ae 0x9546e987b916aa 0x1dc0c3805d00ee 0x41343dd8d0f00ba) (w 0x2089c04d0396 0x5dc03189ed08ae 0x1dc12b811300ba 0x415c089c1ed00c7))) (q (q (w 0x5dc4f684b482c7 0xc6f1807704ae 0x17403182250c3a 0x5c202ec1630226) (w 0x9540bb816f0e7e 0x1ef402e902080c7 0x4134066805d8226 0x17400180d3009a)) (q (w 0x10a40dd803480bb 0x17401487aa806b 0x32c22c8bd68053 0x24246f8852304ae) (w 0x1dc43bc87870e66 0x1eca03bc57b0cce 0x6d458640cb80ba 0x235436a8700819b)))) (q (q (q (w 0x17416f81ab102e 0x34e0dc88270af6 0x9941b48733029d 0x85c20989d70e82) (w 0x11843db849d077e 0x2043dc8029137e 0x15ec36a41138196 0x2bc10b87b6829f)) (q (w 0xc0c46a87051212 0x44c0658b550f7e 0x248c1088b8c815f 0x217c372889704ce) (w 0x32c18182df015e 0x1f0c06580810226 0x23940668350815f 0x1dec19087070df6))) (q (q (w 0x1edc24e8fed164a 0xc5a066c3031caa 0x27c341812d089a 0x334036808d0616) (w 0x236181857b03b6 0x2d540928d0d1ca9 0x2340578841080e 0x34345aa80cb0f62)) (q (w 0x1efc3dc8029015e 0x27e02e82dc811b 0x48a046c7c3011a 0x41441680cd893a) (w 0x9bc415857b0372 0x205c418882f106a 0x13ea082c2df00ba 0x6e406988cf064e))))))) (q (q (q (q (q (q (w 0x235437f88af04ce 0x101c0e0840c81a7 0x1c1448480d31082 0x2340578b5511aa) (w 0x2d5408283030f7e 0x217a089c08d015e 0xc0c089885b01a6 0x2340578b55020a)) (q (w 0x1cf40758c0881a7 0x1d5c65f86fb0e52 0x262c021807d0eb2 0x15ec0dc8499006e) (w 0x20d4137882b0eea 0x17440b8831105e 0x34c12a82570102 0x1f0c2cd80af011a))) (q (q (w 0x12741028c66806f 0x1c1448487b90087 0x17a402b407d807a 0x2be1578036811b) (w 0x21418d8bf504c1 0x17a45aa8056810b 0x15340424057806e 0x39409840858b9e)) (q (w 0x2d5404240d386d2 0x3e0c41f40eb806e 0x3ac3db804310b6 0x1c14447890900ae) (w 0x17a401e83030dfe 0x2bc0aa85450b9e 0x3e0a01ec0cb006e 0x96c3db8eff0eb2)))) (q (q (q (w 0x2344248611010a 0x32c01e882710da 0x2bc0aa854516aa 0x41340658081006e) (w 0xb9406989d0806f 0xf60dc86f3111e 0x10e0bb82011a2d 0x3244118b4b1d55)) (q (w 0xb9419380110082 0x6e44678a810482 0x1bfc44786f3115e 0x187a008c30306a2) (w 0x11a42bd88d50e0e 0x10464780108083 0x32c181859b0372 0xdc07a816b0f76))) (q (q (w 0x5dc0714011a09a 0x413401b801104aa 0xe5400540118f86 0x10626c8656806f) (w 0x28cc207822d1a2d 0x13400840438086 0x7fc5b380148023 0x5c0054015877e)) (q (w 0x15e220815e802f 0x42040c3bf040d 0x99c302401183da 0x2367958788810b) (w 0x5ec0bf80a30f4d 0x20da057c1770fea 0x17147df40c9927e 0x34e32b82d509b2))))) (q (q (q (q (w 0x21e2008c0111d99 0x5dc0c2829d0a02 0x97400540e384aa 0x4423187ae81d7) (w 0x41600887ae81eb 0x1eaa089c04b0f71 0x1ed2077c05d01de 0x8741a2412381ea)) (q (w 0xd2c1588a35063a 0x1404c820d1a2a 0x17e02e805f0096 0xe3c0f280930781) (w 0x17c3b281ed028a 0x2d54082804d01fe 0x3434766405f81de 0xd2c17c82b10472))) (q (q (w 0x1c0e780fb0132 0x414077804b000a 0xb0c3db412596aa 0x94c1e480e51b8e) (w 0x1edc1e080930076 0x3bc1c7814500be 0x4943b2810503da 0x11b432b403b96aa)) (q (w 0xee026803a80bf 0xc6c03b82fb0541 0x20c407a882b0532 0x174137883900ba) (w 0x12e02580ff01ea 0xbec049c4e50f69 0xc6c21582a1092e 0x2d54082804b01fe)))) (q (q (q (w 0x13407a803b01de 0x20c406688388097 0x17440b882b04de 0x15ec21b40cd81ea) (w 0x496413881b103e 0x8a208ac4070229 0x1c1c4cc8eed0d02 0x1a1c3a5874509ca)) (q (w 0x454436840d093a 0x3343da8407024a 0x1edc07a803b16aa 0x162025c04d0096) (w 0x3bc082805981fe 0x4042066c04b16aa 0x1b7208ac1ed01ea 0x3bb4165833d0646))) (q (q (w 0x1ec43a587070d6e 0x4546e384e51be2 0x1edc02585510022 0xec0658267019a) (w 0xee3dc87bf009a 0x5a2025c57b0119 0x24a2046c05d02d6 0x3361a783c301f6)) (q (w 0x5b479586b319c9 0x1794808860f1c6e 0x45607a805d0d0e 0x1e60c8808900f1) (w 0x33404681150f61 0x5ac2a586af00f2 0xec0778b55020a 0x67203cc04d0f7e)))))) (q (q (q (q (q (w 0x46c185800b01f6 0x2b9a044c1910232 0x236253831b062a 0x1bc45dd82ad0015) (w 0x23cc08340cd832a 0x1a1434081690eea 0x283c3ca8fb701a2 0x20c441c857b019a)) (q (w 0x17440b88351056 0x352068c51d01ea 0x3fc04e81078496 0x13f402a80a4813b) (w 0x47c3b383cd02de 0x247202ac19109da 0x1c0c3c389990096 0x3bb2025c0f50dfe))) (q (q (w 0x12e03c804b1102 0x13ac20589ff0ef9 0x12c03089890f3a 0x1ec402e8a0f0246) (w 0x15404e87b701a2 0x4145aa80cd05e2 0x3d401d807901de 0x3b4a025c04d0f7e)) (q (w 0x77c01d406183da 0x114c4ea40798096 0x14e427580590d2e 0x18403c88770026) (w 0x41407a803b0052 0x44a01dc04d0096 0x17472f404b855a 0x5dc02580598076)))) (q (q (q (w 0xec01480110f5e 0x4406687ae8097 0x32a02ec0290096 0x443d78089030a) (w 0x174025803b0052 0xae402a818480c3 0x3d400887af02ee 0x184065805d0076)) (q (w 0xea025c0290096 0x1ebc01480cd013e 0x15602c80118022 0x15406580e303cd) (w 0x3d4014804b0022 0x81a008c04d0076 0x3b32014c15b057e 0x1492008c0110396))) (q (q (w 0xc7c008403b8082 0x4472a80b28083 0x57411d80368097 0x4456d8097077e) (w 0xefc09e848f0276 0x6ca01bc01107d2 0x111c624404d854e 0xcfc5e184f7029a)) (q (w 0x4202ac0110252 0xcd400840599936 0x186159801080bb 0x4203cc2b50021) (w 0x85400840898416 0x27656d8010812f 0x4204fc3bb0021 0x4d400840cb826e))))) (q (q (q (q (w 0x3460948010819b 0x42071c1330021 0xcc400840ef865a 0x3fe19b801081eb) (w 0x42082c3330021 0x764008411583d6 0x46e15e80108233 0x4208fc2b70021)) (q (w 0x1043684123846e 0x4a611d8010824b 0x42096cbdb0021 0x16ac00841318ad6) (w 0x4d66ae80108267 0x4209bc5e30021 0x26d400840db81b6 0x51660e8010827b))) (q (q (w 0x420aac2810021 0xa1c008415fa11e 0x5a6326801082c7 0x420b6c3530021) (w 0x428400841798516 0x5fe1b1801082f7 0x420c2c2c50021 0x3740084187858e)) (q (w 0x6461c1801081bb 0x4208ec11d0021 0x1bac008419d8dbe 0x6ee14b80108357) (w 0x420e0c3d30021 0x82400841cf8592 0x76e17a801083b3 0x420efc7850021)))) (q (q (q (w 0x3dbc00841e590c2 0x7ae5bb801083cf 0x420ffc3910021 0xc0400842018e22) (w 0x82638a8010840b 0x42105ca3f0021 0x2214008420d8fda 0x4ee09d80108423)) (q (w 0x4210ac39b0021 0xc2400842179786 0x8a61798010843b 0x4201cc0390021) (w 0x2a8c008422d8742 0x8e62028010846f 0x4211dc4ab0021 0xce4008422f845e))) (q (q (w 0x976197801084a7 0x42130c2ab0021 0x1c8c00842818e3e 0xa2e1d58010850f) (w 0x42059c0b30021 0x280c008428d8526 0x7ce0f980108527 0x4214bc3c50021)) (q (w 0x17840084299878e 0x4ae0958010853b 0x42079c0f30021 0x33c008416582ca) (w 0xa864b38010819f 0x42033c0670021 0xc14008427784ee 0xaae19f8010854f))))))))) (q (q (q (q (q (q (q (q (w 0x42028c0510021 0x2e400842038406 0x460cc80108173 0x173201fc041007d) (w 0x6ca020c2ab09ee 0x5ac82b41999572 0x3344229869a8557 0x85c27b891f029a)) (q (w 0x33d41d142ad81a2 0x34406e82810322 0x27c226821881bb 0xdb41d18297852e) (w 0x46408a82810366 0xace0ee80d48563 0xad604780ef0909 0x35ba15bc27f0769))) (q (q (w 0x4c077827308a6 0xaac08c82b3022a 0xbfc56342b982d6 0x409c4bb82cf093a) (w 0x253c7f58a9102ce 0xacc15a87b70572 0x5ac2a582ab0232 0xae61fd8d6e856b)) (q (w 0x5ac08a82b51fb2 0x5ec34c42b58556 0x5740cc89a90466 0x94c009809f072a) (w 0x77415a82ab02d6 0x5760b58fd9001e 0xbec4ee8cf506a9 0x66642088491cda)))) (q (q (q (w 0x27c1cc818104a1 0xc6c02e8cf50196 0x1dc46f881988467 0xf6c34c41998e82) (w 0xd0c12c893f04ca 0x39463182e284a3 0x125c0cc86f304a2 0x1ebc14f809f0c56)) (q (w 0x19040f885490636 0x666119854b0c32 0x8ce00280cb0531 0x1efc11981990f71) (w 0x94c0ae82b50556 0x15a0ccc16b0026 0xdac59984c3075e 0x48408584d910da))) (q (q (w 0x277439a87270e82 0x1b2436586c5036e 0x15e0788aed1582 0x201c2bd836b0315) (w 0x204c4058805101a 0x1da085c7b7101e 0x1fcc727810f093a 0x1de3f787e50fd6)) (q (w 0x15c087c10d00b9 0x4c14f810b00ee 0x43c1c340578f6e 0x4c14f80571286) (w 0x130432b40578f6e 0x15c31b805d00ef 0x5ac2a581990166 0x3f640ae82b50556))))) (q (q (q (q (w 0xab402c405782d6 0x48612a80b31a2e 0x409c36d80dd2085 0xaac02b81211522) (w 0x15468b40dd82d6 0x3f62090c2550166 0x15c06e812102d6 0x16433f8df681bb)) (q (w 0x32cc3de82550166 0x37602b816b01ba 0x37465982270f55 0x15e0b5843100ae) (w 0x37618980ed0451 0x409a076c09d20ad 0x1cec367894f189a 0x15e15780568243))) (q (q (w 0x674116848f019d 0x3d2067c09d039e 0x33c0b68ccd028a 0x10c46d6809d06ca) (w 0x33e0778012813b 0x86c0d9830d0451 0x2a4206ec0dd022a 0x6a474d814d01f2)) (q (w 0xd3413f825b1ba6 0x86403c809f0366 0xac407280250f66 0x1741c6834901b6) (w 0x4ac3db81dd001e 0xaac07181bb0a96 0x4ac6e940db80ae 0x3dc072827c81f3)))) (q (q (q (w 0x110404c82a718c6 0x4ac3db8273013e 0x3de14f80e30376 0x3dc0a6cd13030d) (w 0x36c07982af0216 0x38c0dd80f90026 0x3de02b812b0556 0x1d046f882af1fd5)) (q (w 0xb3c220847b0e66 0x3e407b816709c2 0x152c09587b7043e 0x15c15580e30376) (w 0xc2a06dc7b901b6 0x5dc1c6817113da 0x15c07181bb01b6 0x87404e811281b7))) (q (q (w 0x6ea04ec0db00ae 0x27a06dc05701c6 0x4ac0099057029a 0x16207bc0db00ae) (w 0x45415c40418082 0x6f402640f9855e 0x3cc02081a901f2 0xa9c1398c9502e2)) (q (w 0x1c17781330132 0x3f6407180050256 0xacc06d854b01ee 0xa9a026c057013a) (w 0x26608c80dd1386 0xa4c01c81870541 0x274026821d0132 0x3b402e404d80ae)))))) (q (q (q (q (q (w 0x13ac2e68e3c80af 0xd9c1bb81508133 0x10fc79c409d924e 0xe5404e40db89ce) (w 0x152c7268297082a 0x774007803700ba 0xa2a04ec04d01b6 0x8ac270854b02aa)) (q (w 0xc6c02481f71442 0xa5a06dc04d01b6 0x1bf434b40dd8232 0x3fc7ec84eb03ee) (w 0x15c0b5854b01ba 0x13ac09840ed809a 0x303409f40f384e6 0x5ac00940f79c7a))) (q (q (w 0x1cc44a818e81f3 0x59c167894f216a 0x1e40d982b7204e 0x454139844101f2) (w 0x5ac076800501e6 0x15c04e80db0f6e 0x260439d4073809a 0xda42409027129e)) (q (w 0x3e7c17d81f50056 0x3e63db83550152 0x1cec37d8f9d163d 0xb3c4a780f10902) (w 0x41414f80f9204e 0x83c123824d0322 0x1edc02680f300e6 0x14139844101b6)))) (q (q (q (w 0x15c04e816b01da 0x1bf453d8fd880e7 0x14139807301fe 0x15c04e816b01da) (w 0xb4c1aa4057809a 0x2c7c3d740738582 0x33c02b409d98c6 0x2440d040cf806e)) (q (w 0xaec1b380c5073a 0x14e4025873709d6 0x26c4a7409183ba 0xa7c1d481b5204e) (w 0x10543db809101ea 0x13406880cd1c9a 0x7741558057021a 0xdf201bc037019e))) (q (q (w 0x88202bc15915da 0x29ec34c84530492 0x5ac7ec801309d6 0xde02682ab006e) (w 0x132048c17704b9 0x24468b81771bd6 0x21fa048c0370556 0x34401b81770716)) (q (w 0x34468b409b8122 0xde01b80910136 0x174140811504f5 0x18da048c0370556) (w 0x129c215407780ee 0x18aa04dc0e51f3e 0x2dac1bf40c5894e 0x4c4a7829f19ea))))) (q (q (q (q (w 0x4cc0b5810d204e 0x24406a8eb900ee 0x13401b82ab0136 0x33e0fc85948123) (w 0x125c25382350f6d 0x3b61fd8a7a81b7 0x129c18d82d1011d 0x10e42298c4281e7)) (q (w 0x38f407b83d7042a 0x34341ae82af1e72 0x1414c40f781aa 0xe94338845304e6) (w 0x10a407b8a39020a 0x3ae40a58d0d06ba 0x1a401840f781aa 0x46406e82470366))) (q (q (w 0xc602e8eb9022a 0xc4041806f013d 0x13b427481a1020a 0x24407b813f0272) (w 0xaac06a8eb90266 0xaa018c04d006e 0xbec0da8673019e 0xa7c2298b1f05ce)) (q (w 0x409c009894f0016 0x1cec09086fb00da 0x6140bc844101b6 0xe1404d80a90386) (w 0xc42568a331472 0xd7415780f30f6e 0x3b406a8eb91a1a 0xc602680370556)))) (q (q (q (w 0xfbc0c7897d1129 0x59c7f582cf0e4e 0x10a481380570d96 0x23409f87b70806) (w 0x6cc0de897080af 0x19e41738591036a 0x25f436482fb121e 0xb3c0788aed06fe)) (q (w 0x4cc0b38feb129e 0x1edc077829f1472 0x130410c809f018a 0x52c076810d00ae) (w 0x3ae4157835d1a1a 0xaac01880cb01aa 0x3434813804d006e 0xdc15580ed01aa))) (q (q (w 0xb3c49a4057809a 0x129c04d90270f6e 0xc40868057092e 0x354686835d01da) (w 0xc601b804d0556 0x1dac51c842f10fd 0x15e0bb82610272 0x28e468b81d310fd)) (q (w 0x98402b84ad1466 0xc4026805782ee 0x114c53d4031806e 0x1340098fd903ee) (w 0xc407182ab02d6 0xde04a804c8063 0xc601b84310061 0x8a201bc2611a2d))))))) (q (q (q (q (q (q (w 0x9ac018404d8cba 0x173c0f381b28063 0x34dc13c835480df 0x5d413885f30726) (w 0x35c003800901aa 0x41405982c10e62 0x2602e860b0062 0x58c59e84470c75)) (q (w 0x415c08282c10e62 0x562f980148107 0x1eca041c0830c15 0x20c0d5408d8012) (w 0x1b403f812e8107 0x9143db8c4d0123 0x1ad437f88d505f6 0x73446786e9115e))) (q (q (w 0x6cc3dd803104ce 0x415c04181fd0112 0x2363d7805d011a 0xda41f783b11db9) (w 0x11435681170e42 0x26340f186ff01ca 0x1eaa022c26711aa 0xb82046c7bf011a)) (q (w 0x182a04ac2a305fa 0x10c659408d811a 0x20ec05781488137 0x20c046867d0136) (w 0x72c82b40098012 0x406a004c0090107 0x2360d881ff05ae 0xaa00dc0e70035)))) (q (q (q (w 0xdec01980e50162 0xd9c0058f5706b6 0x339c0fe809706aa 0x17409e858d00c2) (w 0x73401880b3020a 0x25e09e83548067 0x182c6d882d70209 0xa0c3e1409ba0ae)) (q (w 0x1ecc1a882fb0606 0x22bc07886ff0f6e 0x73412089910066 0x415c01881b90c16) (w 0x415c0d781110122 0x1eec04d87ab0062 0x25c3d940338012 0x7ec0188c8f04b6))) (q (q (w 0x1ebc019825b0012 0x1a642d880fe8067 0x182c0a081530e9e 0x2682b80330012) (w 0x1202019ceb11d51 0x1cc07a409183de 0x904121825b03fa 0x56436586e714c6)) (q (w 0x43401880b3004e 0x1ac47e4073819a 0x3b8a035c5e90b9e 0x99c07480950036) (w 0x71c3018ebf1dda 0x90200dc07f00f6 0x3e0a03dc1b9037e 0x9043bf85050c52))))) (q (q (q (q (w 0x343c01887bb0372 0x123c305806b00e6 0x1b9c364875301e2 0x240868aed0d96) (w 0x243c37386ff0036 0x2bb436486cb0d8a 0x1cc687810d0062 0x123c004860b00d6)) (q (w 0x1b9c03d87ba8037 0x1edc01381590d96 0xc4039806b0036 0x182c004810d091e) (w 0x7b482b87af0f56 0x3d040194009a0ae 0x365c26c81228037 0x15402c40338016))) (q (q (w 0x1ae065820a80ab 0xca039c0210011 0x128c22481090622 0x20bc1378793064a) (w 0xc41a882b0c06 0x2401881ed02fe 0x2c60880b88067 0x30ec08b83110712)) (q (w 0x1e4c11c84a30072 0xc40bf80270f7e 0x182c00481ed0066 0xcac06180a68067) (w 0x434022858d1156 0xbec0fa81e30dc6 0x28475781a50e56 0x1a408081c91f8a)))) (q (q (q (w 0x1540bf80030016 0x5143da803104ce 0x179c3c980210472 0xc403580270b36) (w 0x1efc0f680090066 0x164458740218c16 0x9e1898c110452 0x9c3c0822f0365)) (q (w 0xa245724033894e 0x2c253816505da 0xc40bf803300d6 0xc542248ab28067) (w 0x110c275813f0ed6 0x84019800300aa 0x8630581ed0012 0x175c5fe817b0b81))) (q (q (w 0x57c00540338112 0xa841b0800900ce 0xc4035803300ce 0x15f2019c1ed0012) (w 0x216403f85350e56 0x212c41d848310ca 0x19f4019886f10fa 0x7b400480030062)) (q (w 0x127407040338042 0x20ac41c882f105a 0x25ca01cc831106a 0x60c244844b09de) (w 0x47c03f8dd30f72 0xe43da80310476 0x7b400487bf0006 0x219201cc0330042)))))) (q (q (q (q (q (w 0x21bc425855d01c2 0x19f46618d1d208e 0x7b401080330072 0x28cc01381b28067) (w 0x2411787810ae2 0x9e01981ed0042 0xbec222804703c5 0x134395873b001a)) (q (w 0x1fc11d85350542 0x212c41d84831c1a 0x330c82382a510de 0x9c01880030cfa) (w 0x7b4010859b0012 0x100c194813e801b 0x9e76f8d3f075e 0x7843b489ff0109))) (q (q (w 0x99c42b884f0af6 0x1eec0e280268073 0x99c275807f0072 0x7b403987b50062) (w 0x36019800d0042 0x9c3958c8f03c1 0x211441a885310d2 0xc275800d038e)) (q (w 0x840f680310012 0x415c3d5860b0066 0x2600484630106 0x2d62006c4970675) (w 0x243e282550166 0x2cc01b40218cfa 0x9e004825502ee 0x8633e80210f8a)))) (q (q (q (w 0x182c00480271965 0x162004c021068e 0x182a010c21719ce 0x243d540278166) (w 0x9dc25180168013 0x29200bc0090f6e 0x6a40b8816f003e 0x1040e6806b002e)) (q (w 0x24018905701c6 0xce07e823c802f 0xc40528b3502e5 0x1b945628ebe806f) (w 0x1062db80d48073 0x41439882110356 0x82c005810500c2 0xb0408240458012))) (q (q (w 0x17410384471b4e 0x5c23b8045000e 0x116004905701c6 0xa415085b701fd) (w 0xc4125803100d6 0xa409680668053 0x11406a824b01c6 0xc400b847704d2)) (q (w 0x75200bc60b0012 0x41402e82c10362 0xc40528d5a8053 0x2142022c0090416) (w 0x37c08240479a26 0x5c6879056809b 0x1efc5c787a8802f 0x942af40598f8a))))) (q (q (q (q (w 0x82c0054061876e 0x2c105905680cf 0x318c01c892280e7 0x2cdc26c806d0f66) (w 0x2401881d7041a 0x371c63180928073 0x5c3d987b900f7 0x1eda042c0310f7e)) (q (w 0x1cc3df80850072 0x1540d44039802e 0xcc305816f00e7 0x1eca042c00901fa) (w 0x371c029407b80f6 0x8fc036817301ca 0x235437f8701115e 0x1ec43189431012))) (q (q (w 0xc413380850f6e 0x1740fe80170f66 0xe63df80090072 0x3c005804d0abd) (w 0x2401c80610072 0x41201cc00901c6 0xe482b806b0542 0x14e039860a809b)) (q (w 0x1adc11f81fd0269 0x5bc1db805280c3 0x2402680fb047a 0x240718039002e) (w 0xa6c3dd401785ba 0x20c00b40398f5e 0x1361b58090802f 0x24022819312d9)))) (q (q (q (w 0x9c00b405380ce 0x14e82b801700a6 0x4dc1aa835b0581 0x1c0198003020a) (w 0x5c00480530062 0x41437786948067 0xcc30580030b9e 0x5c00180310052)) (q (w 0x160298007000a 0x64c014c08702e1 0x5c00280268067 0x415c687800901c6) (w 0x5e0018046800b 0x19c022819512d9 0x5ba013c0050012 0x334c06c80a5032a))) (q (q (w 0x2cd402080fe808b 0x114108819502de 0x1401380c700ce 0x412020c0090062) (w 0x9c0638041006e 0x9e82b8d0f0012 0x1745a080990c15 0xde01380050012)) (q (w 0x7da014c1950051 0x12240fb4041816e 0x1042e784eb0d26 0x9c0148007006e) (w 0x2043058009000a 0x415c01b8027000e 0x66a002c00901c6 0x1468b840f06de)))))))) (q (q (q (q (q (q (w 0x7f4086819c800f 0x1eac03f86e303c6 0xc413380050276 0x2417d80508013) (w 0x263d987bf000a 0x99c43d80ad101d 0x1fc7d1898d0d92 0x1ee2013c0050062)) (q (w 0x1fc002831b0306 0x1eac3da87bf0062 0x1eea014c1cb1966 0x1cd44878031009a) (w 0x1b243d780378ea6 0x1eac020c0311f46 0xa43db8f9f0f6a 0x582014c1ed1966))) (q (q (w 0x3e8c36487af006e 0x7b43da817d0062 0x11fa022c7ab0052 0xb9437c8739001a) (w 0x318c3dd81b906d6 0x103c3da8f9f0146 0x95412b8d170f5e 0x7b4014804502ee)) (q (w 0x72c004400d8062 0x3441004009801a 0x340048d17000a 0x9b42a98c628013) (w 0xa3414f83f305c6 0x36002801304a6 0x7443df80d30f71 0x9a014c031000a)))) (q (q (q (w 0x318c1bc8005073e 0x203a013c7b50052 0x17a022cb1f11aa 0x894022404787f6) (w 0x14018804705f6 0x243c37f809d0f6e 0x436486c5053e 0x1ed43db80311f46)) (q (w 0x32cc00480271f3e 0x1402740278f66 0x12140ed8c32808b 0x247ec404d8c96) (w 0x24dc0064027804e 0xa42006c0311f46 0x152400680e50636 0x1400480270a96))) (q (q (w 0x1ebc65987b30052 0x360048fd90f6a 0x1ed47cf80410f6d 0x1eac6598027001a) (w 0x28ca013c0ab001b 0x196427c849705ee 0x2a6c17d8f9b09d6 0x414f807f000a)) (q (w 0x1ed47ec87af0062 0x1edc00680090f66 0x3f62013c0271f3e 0x345c20780a3000e) (w 0x34004802702ee 0x2600484310f56 0x23c325829f0311 0xc6c0fb400d81c6))))) (q (q (q (q (w 0x38c100402781c6 0x5545f24029800a 0x38c18d829d0c96 0x13e00280090083) (w 0x38c0ad86d70525 0x35416d85b30b6a 0x14e11b800880a3 0x63401b870100b1)) (q (w 0x1ebc3dd828f0f12 0x5c402ec7b70062 0x35c04f8063003e 0x38c3d9800500a6) (w 0x1efc68980e50012 0x1741e58df0803f 0x1d2c39587b7080e 0xc40bb826700c2))) (q (q (w 0x5bc153806d0f72 0x1ecc00f87bf01c6 0x1440f687b50012 0x7e0028009009e) (w 0x216c43188970da9 0x1401888090dca 0xb7404987be80a3 0x13c029cdd30f72)) (q (w 0xc43d9801f18c6 0x115433b8ac4803f 0x70c1b384d907b2 0x11d409380490c8e) (w 0x1401880e30636 0x1ecc3dc87bf04aa 0x4d2024c7b50012 0x38c23a848500b6)))) (q (q (q (w 0xc40248106809f 0x6b46b74049803e 0xfec7b080470632 0x3f6400f8049000a) (w 0xebc0ef4049803e 0xe5c1af871706e2 0x2e3426c83d508ba 0x101c5628ae11be2)) (q (w 0x1bfc3c3826708ee 0x1c0c4cc87051212 0x1ed402dc25511aa 0x1ecc00485510f72) (w 0x1efc0248c630062 0x340dc805a80bb 0x152c02887b50f5e 0x1bfc38086f300ba))) (q (q (w 0x1412a87bf11aa 0x7c01887b30012 0x318c029804918c6 0x363d980310092) (w 0x7e00281cb009d 0x8c39987410075 0xc6422080c1092e 0x3f643db80470c6e)) (q (w 0xb7406a820914ba 0x14112801f0396 0x1ee43da8009001a 0x3400f80088047) (w 0xee0e5800c803f 0xb8426c8fe50df1 0x1f0c3dd81b903d2 0x1ee4000829f0062)))))) (q (q (q (q (q (w 0xb741128dd30f6e 0x8c631801f0076 0xec7ec87b3001a 0xa3c3c4400d8f5e) (w 0x7e3df87b50f76 0x6540f240238062 0x1402087b70046 0x72c004800d03da)) (q (w 0x264c3fd82948047 0xbac109807500de 0x17a400280310b9e 0x8e01187ae8077) (w 0x7dc3db83070001 0x34002802709d6 0x3f6400480e30046 0xa400440018046))) (q (q (w 0x2668780018002 0x235437f86f30071 0x1efc63187b31f3e 0x8e6f18000801b) (w 0x8c2a583fb0c31 0xb8a013c0050012 0xc6c379829101ca 0x4c37f829f0f5e)) (q (w 0x318c01887b311aa 0x1400083e90276 0x152c2a480270156 0x1400487bf0046) (w 0x9c2f68e54804f 0xb0c05a40278002 0x30401584970116 0x12fc127831903ea)))) (q (q (q (w 0xddc34b84eb077a 0x1dc04f891f0192 0xfec3138637001e 0x3e7c3db80311ec2) (w 0x8c004854b0152 0x1400083e90276 0xc4011800d004e 0x41f4813b004e)) (q (w 0x17b406a400d800a 0x360068001004f 0x346598043000d 0x3f641d68014800f) (w 0x8940008007000a 0x5618d8a30801b 0x98c02c810d1125 0x2c22f803103d6))) (q (q (w 0x3c00283bf0252 0x1b450781428053 0xc40148413083e 0xefc094800b08be) (w 0x1ebc000800f000a 0x2c00a8f9f0f66 0x17cc1df800f0252 0x1c00283e90276)) (q (w 0x363d58001001a 0xecc1fc88870d85 0x27c25183810732 0xc6c118808f04da) (w 0x3c00283e90276 0x1c0068fd8802b 0x3aa006c001004e 0x117c002800f09da))))) (q (q (w 0x108c68b80071fb2 0x40068cb3081e 0xd0409489ac800f 0xedc005400d877e) (w 0x94013c0e3001e 0x152c1fd863702d2 0x8c0048fd9000a 0x27a014c001000e)) (q (w 0x4c071800f1682 0x6e40a7402b800a 0x235438087c30f76 0x318c01180310f7e) (w 0x141f4813b0052 0x1cc0010f66 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1687744),(1,1581239),(2,115),(3,1573022),(4,1925312),(6,8670902047187865256050),(7,1695883),(8,106113409359986),(9,1917106),(10,1121520566459293854),(11,7896138814784097435787),(12,1843415),(13,136902150979729),(15,72544035606972350790557743),(16,12953321629),(17,1892544),(18,14161666199),(19,113810125013138),(20,2040000),(21,128657290551455),(22,75264155635162102235725938),(23,123155906789409),(24,46),(25,869282149592866951),(26,41210631941395630689699694956866928785),(27,15533194385811795533846),(28,131954280685600),(29,42041866001037801908819390648259174455),(30,1022603459960624828984276213807),(31,1072090532207275337998464704534),(32,129207045972082),(34,139104932913367),(37,16980492481),(38,70730093475249091228418162),(39,1053960524130410610),(42,139104865599645),(43,136904298446881),(49,819742553691799585),(50,139104932995265),(58,139104395567159),(60,12148170866),(62,2821372339365155717250278842250956729257222176),(70,1139542662825025583),(71,124259243802738),(79,98415552807026),(89,16980295873),(93,579418808837617502599097942063),(95,15705227457),(101,1269899),(106,238),(113,1302683),(122,1458346),(135,1392667),(141,12013690994),(142,12953313437),(146,219910647988330),(147,1121523315238314098),(148,13557194866),(157,12281856078),(163,26296202859673312393682958),(165,136904366006386),(183,87971601793174),(192,118211594215559),(193,63472774930821286742712334),(211,9187577556224219463794),(224,129204562944139),(225,14094540954),(229,1974507),(236,14765670559),(242,1310879),(246,1925351),(248,9335174024062515658866),(249,31131869208611586052374542),(251,139103322128538),(255,128654807236655),(257,708172730073229160141054795798),(258,15705161875),(260,132507191648370),(264,14094516383),(273,1121520015226699921),(280,124259243548786),(283,1458335),(293,8855513644349823500335),(296,1139528917453521046),(298,1761313),(303,1932165742687092768),(310,7969961829223346978962),(314,1139539913442254962),(322,118211594018951),(323,12148097138),(326,1917075),(327,34155954825249060334985233),(328,9150593985088197378198),(329,11946770591),(340,115461137539186),(358,1761376),(364,255032575083620988169172074518),(372,136352395329696),(391,544724750335511681091605094414),(397,14430134386),(441,139104664068210),(460,118207097659506),(499,134705409581170),(531,139104664330354),(553,134704335839346),(634,106390084357094681826557981),(676,1139534964968824946),(711,8634089657371460771954),(778,9335169528161147633857),(780,134155586953330),(858,3514655),(875,9187537010630480781426),(903,3285347),(921,3383639),(923,1139534414810308722),(963,3383631),(1087,86871888756769),(1109,1117015867454554321),(1113,13872496542763753201752),(1224,14508844000472858901004302),(1232,1013416031379914897),(1288,927828394320977935),(1302,134704738697353),(1429,132503232192657),(1484,136354476007629),(1530,132505379938449),(1584,106114483224721),(1585,136352328237113),(1601,9150620988537844391975),(1609,106114953126033),(1614,123155906691105),(1671,1925327),(1721,100949106403997718168330257),(1769,136354475982937),(1777,1892559),(1795,108202698242195238399959087),(1805,7121168378859754864656),(1834,1949911),(1846,13872496542763753201720),(1887,8486430115490425069607),(1900,279803768724178316658479456278),(1999,117659959279639),(2028,2064618),(2072,8855364976073895190575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546779 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x173c3db807d0f85 0x318c0038e550076 0xfa409d80230052 0x42f987b3000a) (w 0xfa409d87af0072 0x1ee2011c0050002 0x76437c8dd304be 0x39401282e303ee)) (q (w 0xa3414f80e3004e 0x318c003802b0026 0x41f4813b0052 0x4ec3d78023000a) (w 0x8e002800107d2 0x3600280e30019 0x8e00480231fb1 0x2414680e300c5))) (q (q (w 0x1400083e90276 0x18a000c023000e 0x1e07182370236 0x2617482a906ad) (w 0x216c011c07f0305 0x9601887eb1082 0x12c34a85a70c31 0x39b43e140278166)) (q (w 0xd52014c03d0ee2 0xdcc01482fb1926 0x68c01280270c82 0x49438785470012) (w 0x1a2c01880550636 0x7c40e587bf0b36 0x1402585f10166 0x400187af0002)))) (q (q (q (w 0x413a80b28013 0x3d2004c009000a 0x60405d857307ce 0x28b41d381030732) (w 0x2e6425b88ab0916 0x32c13681a30522 0x13410280550636 0xc404682e90006)) (q (w 0x2cc0228615084e 0x14000804b0bd6 0xe6405e40258012 0x2fd45cc8a2d00d2) (w 0x9b403a8b2b013e 0x186404780cb0346 0x13402a831b0f5e 0x2cc2a482310006))) (q (q (w 0x12c104806505d2 0x92c2a580050002 0x40258031004a 0x6405940098012) (w 0x1ed2004c0090002 0xc6c3d582cd0046 0x140e587bf0062 0x3b6426c830e8033)) (q (w 0x1efc3dd87b900fe 0x1ebc3db80310f6a 0x647cf81cb0f56 0x8e0f680010006) (w 0x96c81882fb1341 0x6a012c991028e 0x3afc0128a11033e 0xdc364401b8006))))) (q (q (q (q (w 0x8c018801b0406 0xc00c8f9f0f6e 0x6e00081cb03da 0xa3c3c68e1b0445) (w 0x6c3f287eb0fde 0x8c28e81ed0062 0x40e580190f6e 0x6e00080030f5e)) (q (w 0x1d6423f865f1c0d 0xdac01f81470e76 0x1f0c3dd807f0372 0x1edc00280310f6a) (w 0x400180191f3e 0x1ebc3d5801b03da 0x3f6200cc0010006 0x378c004c0190012))) (q (q (w 0x17cc2a580148033 0x5600080b30096 0x1ad405d810f02ad 0xb9c03886f90f4a) (w 0xc44368c8303e6 0xfc3bd401b8006 0xc400d87bb1166 0x740728285053e)) (q (w 0x152c2a4831b04a2 0x1404f80010166 0x1cdc45540138026 0x9b424b87ab0026) (w 0x15243df800f0636 0xc059854b0462 0x6400a86150c82 0x1402585f30bda)))) (q (q (q (w 0xc3d780010012 0x246878fd90002 0xc6c0e1802c8013 0x38c05f8005024e) (w 0x406a80090be2 0x140208008801f 0xa4c22981d88027 0x16dc0a581a70a0e)) (q (w 0x7a00ac5b30772 0x1b5c0e0800b0066 0x38c00a82110252 0x17cc004811d0062) (w 0x2cc00281cb01aa 0x4c00080030f6e 0xac027400b801e 0x2c05f8005001f))) (q (q (w 0x5ba005c0010012 0x11fc3c480e50326 0x1d043c387331ae6 0x1eec3d4836b09ea) (w 0xc43da87c50f86 0x1edc05981ed023a 0x2c0098dd30002 0x2e3dc800901c6)) (q (w 0x38c00580170019 0x2e00980090002 0x2c002800f0011 0x2e000800b017e) (w 0x2c000819703c9 0x400187af0012 0x327400280108013 0x2e0008009005e)))))) (q (q (q (w 0x3600580570011 0x21fc6308255006a 0x2c00481770042 0x34174400f8002) (w 0x36000800902ee 0x96c0fe82fb05b1 0x141ac828706ae 0x6e412a8f9f02ee)) (q (w 0x400180090f5e 0x7b43dd800d0062 0x3c03c81fe801b 0x21fc630858f09ce) (w 0x5dc00280310042 0x34000800b0012 0xc00280068017 0x580090002))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h12 h61 h76 h94 h95 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546779 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,Z2010,Z2875⟩,⟨⟨Z328,Z4166,Z328,Z328⟩,Z1216,(R (R Z2196 u47 47) u59 59),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z558,Z1399,Z2371,Z3616⟩,⟨Z786,Z1790,Z2678,Z3870⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2045,(R u61 Z2918 61)⟩,⟨Z347,Z1236,Z2250,Z3317⟩,⟨Z650,(R u61 Z1454 61),Z2448,Z3670⟩,⟨(R Z824 u76 76),(R u98 Z1829 98),(R u61 Z2709 61),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),Z2064,Z2965⟩,⟨Z404,(R Z1285 u81 81),(R u109 Z2309 109),Z3445⟩,⟨Z695,Z1512,(R Z2486 u128 128),Z3758⟩,⟨(R Z941 u17 17),(R u109 Z1893 109),(R Z2751 u125 125),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,Z1187,(R u34 Z2132 34),(R (R Z3092 u59 59) u64 64)⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1363 u31 31) u59 59),Z2344,Z3506⟩,⟨Z752,(R u98 Z1735 98),Z2626,Z3826⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z2799,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z2020,(R (R Z2884 u55 55) u64 64)⟩,⟨Z332,Z1223,Z2203,(R u61 (R Z3149 u45 45) 61)⟩,⟨(R Z562 u76 76),Z1412,(R u127 (R u109 Z2411 109) 127),Z3620⟩,⟨Z793,(R Z1795 u97 97),Z2682,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2052,(R u61 Z2930 61)⟩,⟨Z351,Z1251,Z2257,Z3324⟩,⟨(R u109 Z654 109),(R u61 Z1466 61),(R (R Z2460 u47 47) u64 64),Z3686⟩,⟨(R Z829 u76 76),(R u98 Z1840 98),Z2729,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4112,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1162,(R u109 Z2091 109),Z2995⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R u109 Z2317 109),Z3463⟩,⟨Z719,Z1617,Z2525,Z3763⟩,⟨Z951,Z1905,Z2756,Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4154,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R u98 Z2151 98),Z3111⟩,⟨Z525,Z1369,(R u109 Z2357 109),Z3542⟩,⟨Z759,Z1746,Z2636,Z3832⟩,⟨(R u82 Z997 82),Z1958,(R u127 Z2834 127),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2031,Z2901⟩,⟨Z336,Z1227,(R Z2219 u123 123),Z3220⟩,⟨Z621,Z1427,(R u127 (R u109 Z2420 109) 127),Z3639⟩,⟨Z807,(R u34 Z1802 34),Z2693,Z3901⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,(R u82 Z1114 82),Z2056,Z2947⟩,⟨Z387,Z1265,(R Z2272 u76 76),Z3333⟩,⟨(R u109 Z659 109),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2466,Z3706⟩,⟨(R u82 Z910 82),(R (R Z1877 u33 33) u45 45),Z2736,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),(R u109 Z2103 109),Z3004⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R (R u109 Z2325 109) u125 125),Z3488⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),Z2594,Z3784⟩,⟨Z961,(R u34 Z1917 34),Z2782,Z3950⟩⟩,⟨⟨⟨Z308,Z4158,Z308,Z308⟩,Z1200,(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z531,(R Z1388 u95 95),(R u109 Z2362 109),Z3560⟩,⟨(R Z774 u95 95),(R Z1770 u33 33),Z2643,Z3858⟩,⟨(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),(R u127 Z2843 127),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1071 u81 81),Z2041,(R Z2910 u128 128)⟩,⟨Z343,Z1232,Z2224,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z645,(R Z1441 u76 76),(R u127 Z2427 127),Z3649⟩,⟨Z817,(R u34 Z1814 34),(R Z2699 u114 114),Z3907⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4077,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1129,Z2060,(R (R Z2960 u123 123) u125 125)⟩,⟨Z400,Z1274,(R u109 Z2303 109),Z3352⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),Z2476,Z3722⟩,⟨Z935,(R u109 Z1886 109),Z2745,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1181 u95 95),(R u34 Z2122 34),(R Z3016 u114 114)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),Z2329,Z3495⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R Z965 u81 81),(R u98 Z1936 98),Z2789,Z3957⟩⟩,⟨⟨⟨Z316,Z4162,Z316,Z316⟩,Z1212,Z2179,(R (R Z3122 u123 123) u128 128)⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),Z2367,Z3578⟩,⟨Z779,Z1780,Z2647,Z3863⟩,⟨(R u82 Z1012 82),Z2006,(R u127 Z2850 127),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4035,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,Z2011,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z329,Z4167,Z329,Z329⟩,Z1217,Z2197,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R Z559 u76 76),Z1401,Z2374,Z3617⟩,⟨Z787,Z1792,Z2679,Z3872⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2046,(R u61 Z2919 61)⟩,⟨Z348,Z1239,Z2252,Z3318⟩,⟨(R u109 Z651 109),(R u61 Z1456 61),(R (R Z2456 u47 47) u64 64),Z3680⟩,⟨(R Z825 u76 76),(R u98 Z1836 98),(R u61 Z2717 61),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z2068,(R Z2990 u50 50)⟩,⟨Z405,(R Z1286 u81 81),(R u109 Z2311 109),Z3452⟩,⟨Z701,Z1514,(R Z2487 u128 128),Z3760⟩,⟨Z948,Z1894,(R Z2752 u125 125),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,Z1189,(R u34 Z2134 34),(R (R Z3093 u59 59) u64 64)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),Z2345,Z3536⟩,⟨Z754,(R u98 Z1736 98),Z2627,Z3829⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),(R Z2802 u114 114),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1058,Z2021,Z2889⟩,⟨Z333,Z1224,Z2205,Z3177⟩,⟨(R Z563 u76 76),Z1421,(R u127 Z2414 127),Z3632⟩,⟨Z797,(R Z1796 u97 97),Z2690,Z3896⟩⟩,⟨⟨⟨Z139,Z4067,Z139,Z139⟩,(R u82 Z1103 82),Z2053,(R u61 Z2931 61)⟩,⟨Z353,(R Z1260 u17 17),Z2261,Z3325⟩,⟨Z656,(R u61 Z1467 61),Z2462,Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),Z2730,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4113,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1167,Z2093,Z2997⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R u109 Z2320 109),Z3464⟩,⟨(R Z720 u94 94),Z1623,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩,⟨Z952,(R u34 Z1906 34),Z2757,Z3945⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4155,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1196,(R u98 Z2152 98),Z3112⟩,⟨Z528,Z1370,(R u109 Z2358 109),Z3543⟩,⟨Z761,Z1763,Z2639,Z3848⟩,⟨(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),(R u127 Z2837 127),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z2034,(R Z2906 u128 128)⟩,⟨Z340,Z1228,(R Z2221 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z630,Z1429,(R u127 (R u109 Z2422 109) 127),Z3641⟩,⟨Z811,(R u34 Z1810 34),(R Z2695 u114 114),Z3902⟩⟩,⟨⟨⟨Z174,Z4074,Z174,Z174⟩,(R u82 Z1115 82),Z2057,Z2948⟩,⟨Z393,Z1267,(R Z2273 u76 76),Z3335⟩,⟨(R u109 Z660 109),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2468,Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u109 Z1880 109),Z2738,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1177 u95 95),Z2106,Z3010⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R (R u109 Z2326 109) u125 125),Z3489⟩,⟨Z726,Z1649,Z2604,Z3787⟩,⟨Z962,(R u34 Z1918 34),Z2783,Z3952⟩⟩,⟨⟨⟨Z309,Z4159,Z309,Z309⟩,Z1202,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z532,(R (R Z1389 u95 95) u123 123),(R u109 Z2363 109),Z3572⟩,⟨(R Z775 u95 95),Z1777,(R Z2644 u123 123),Z3860⟩,⟨(R u82 Z1009 82),Z1987,(R u127 Z2846 127),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1072 u81 81),Z2042,(R Z2911 u128 128)⟩,⟨Z344,Z1233,Z2226,(R (R Z3228 u94 94) u125 125)⟩,⟨Z646,(R Z1444 u76 76),(R u127 Z2428 127),Z3651⟩,⟨Z818,(R u98 Z1826 98),Z2700,Z3909⟩⟩,⟨⟨⟨Z194,Z4078,Z194,Z194⟩,Z1135,Z2061,(R (R Z2961 u123 123) u125 125)⟩,⟨Z401,Z1277,(R u109 Z2304 109),Z3380⟩,⟨Z671,Z1501,(R Z2482 u128 128),Z3724⟩,⟨Z936,(R u109 Z1887 109),(R Z2747 u125 125),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4135,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u34 Z2125 34),(R Z3017 u114 114)⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2341,Z3496⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),Z2793,Z3959⟩⟩,⟨⟨⟨Z317,Z4163,Z317,Z317⟩,Z1213,(R (R Z2191 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨Z555,Z1394,Z2368,Z3579⟩,⟨Z780,Z1781,Z2652,Z3864⟩,⟨Z1021,Z2007,(R u127 Z2852 127),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,Z2014,(R (R Z2881 u55 55) u64 64)⟩,⟨Z330,Z1218,Z2198,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R Z560 u76 76),Z1403,Z2375,Z3618⟩,⟨Z791,(R Z1793 u97 97),Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2047,Z2922⟩,⟨Z349,Z1247,Z2254,Z3319⟩,⟨Z652,(R u61 Z1457 61),(R (R Z2458 u47 47) u64 64),Z3683⟩,⟨(R Z826 u76 76),(R u98 Z1837 98),(R u61 Z2718 61),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2080,Z2992⟩,⟨Z406,(R u18 Z1290 18),(R u109 Z2313 109),Z3460⟩,⟨Z710,Z1516,Z2488,Z3761⟩,⟨Z949,(R u109 Z1898 109),Z2753,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4140,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1190,(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3539⟩,⟨Z755,(R u98 Z1739 98),Z2632,Z3830⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R Z2804 u114 114),Z3969⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1059,Z2025,Z2895⟩,⟨Z334,Z1225,Z2211,(R u61 Z3183 61)⟩,⟨Z618,Z1424,(R u127 Z2416 127),Z3633⟩,⟨Z805,(R Z1798 u97 97),Z2691,Z3897⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u82 Z1108 82),Z2054,Z2932⟩,⟨Z377,Z1262,Z2266,Z3327⟩,⟨(R u109 Z657 109),Z1490,Z2463,Z3690⟩,⟨(R u82 Z906 82),Z1850,Z2732,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1168,(R u109 Z2096 109),Z2998⟩,⟨(R u1 Z423 1),(R u18 Z1302 18),(R (R u109 Z2323 109) u125 125),Z3465⟩,⟨(R Z721 u94 94),(R (R Z1629 u31 31) u64 64),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3771⟩,⟨Z953,(R u34 Z1911 34),(R Z2778 u50 50),Z3946⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1197,(R u98 Z2154 98),Z3113⟩,⟨Z529,Z1375,(R u109 Z2359 109),Z3553⟩,⟨Z772,Z1764,(R Z2641 u123 123),Z3849⟩,⟨(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),(R u127 Z2840 127),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z2039,(R Z2907 u128 128)⟩,⟨Z341,Z1229,(R Z2222 u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z632,Z1433,(R u127 (R u109 Z2424 109) 127),Z3642⟩,⟨Z812,(R u34 Z1811 34),(R Z2696 u114 114),Z3903⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,(R u82 Z1121 82),Z2058,Z2958⟩,⟨Z396,Z1268,(R Z2274 u76 76),Z3337⟩,⟨(R u109 Z663 109),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2472,Z3719⟩,⟨Z917,Z1881,Z2739,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1179 u95 95),(R u109 Z2109 109),(R Z3013 u114 114)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R (R u109 Z2327 109) u125 125),Z3491⟩,⟨Z735,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z963,(R u34 Z1922 34),Z2787,Z3955⟩⟩,⟨⟨⟨Z310,Z4160,Z310,Z310⟩,Z1210,(R u98 Z2161 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z550,(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3575⟩,⟨(R Z776 u95 95),Z1778,(R Z2645 u123 123),Z3861⟩,⟨(R u82 Z1010 82),Z2003,(R u127 Z2847 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1074 u81 81),Z2043,Z2912⟩,⟨Z345,Z1234,Z2229,(R u127 Z3260 127)⟩,⟨Z647,(R Z1446 u76 76),Z2435,Z3661⟩,⟨Z819,(R u98 Z1827 98),(R u61 Z2705 61),Z3912⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4103,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1151 u31 31) u55 55),Z2062,(R Z2963 u125 125)⟩,⟨Z402,Z1280,(R u109 Z2306 109),Z3397⟩,⟨Z680,Z1502,(R Z2484 u128 128),Z3745⟩,⟨(R Z938 u17 17),Z1888,(R Z2748 u125 125),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z244,Z4136,Z244,Z244⟩,Z1184,(R u34 Z2128 34),Z3071⟩,⟨(R u65 Z450 65),(R Z1337 u94 94),Z2342,Z3498⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),Z2621,Z3813⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),Z2794,Z3960⟩⟩,⟨⟨⟨Z319,Z4164,Z319,Z319⟩,Z1214,(R (R Z2193 u47 47) u59 59),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z556,Z1395,Z2369,Z3613⟩,⟨Z781,Z1782,Z2665,Z3866⟩,⟨Z1023,Z2008,Z2855,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2019,(R (R Z2883 u55 55) u64 64)⟩,⟨Z331,Z1222,Z2200,(R u63 (R u61 Z3139 61) 63)⟩,⟨(R Z561 u76 76),Z1407,Z2381,Z3619⟩,⟨Z792,(R Z1794 u97 97),Z2681,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2051,(R u61 Z2929 61)⟩,⟨Z350,Z1248,Z2255,Z3321⟩,⟨(R u109 Z653 109),(R u61 Z1465 61),(R (R Z2459 u47 47) u64 64),Z3684⟩,⟨Z827,(R u98 Z1839 98),Z2727,Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1159,(R (R Z2089 u33 33) u45 45),Z2994⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R u109 Z2315 109),Z3462⟩,⟨(R Z718 u94 94),Z1606,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3762⟩,⟨Z950,(R Z1901 u97 97),Z2755,Z3940⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4153,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,(R u98 Z2148 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R u109 Z2356 109),Z3540⟩,⟨Z757,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2633,Z3831⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R Z2805 u114 114),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z2028,Z2898⟩,⟨Z335,Z1226,(R Z2217 u123 123),(R u61 Z3187 61)⟩,⟨Z620,Z1425,(R u127 Z2418 127),Z3635⟩,⟨Z806,Z1799,Z2692,Z3900⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4070,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u82 Z1109 82),Z2055,Z2946⟩,⟨Z378,Z1264,(R Z2271 u76 76),Z3328⟩,⟨Z658,(R (R Z1494 u94 94) u95 95),Z2465,Z3697⟩,⟨(R u82 Z907 82),Z1852,Z2733,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1171,(R u109 Z2102 109),Z3003⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),(R u109 Z2324 109),Z3467⟩,⟨(R Z722 u94 94),(R (R Z1630 u31 31) u64 64),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨Z960,(R u34 Z1916 34),Z2781,Z3949⟩⟩,⟨⟨⟨Z302,Z4157,Z302,Z302⟩,Z1199,(R u98 Z2157 98),Z3117⟩,⟨Z530,Z1381,(R u109 Z2361 109),Z3559⟩,⟨(R Z773 u95 95),(R Z1769 u33 33),(R Z2642 u123 123),Z3854⟩,⟨(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),(R u127 Z2841 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1070 u81 81),Z2040,(R Z2909 u128 128)⟩,⟨Z342,Z1231,Z2223,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z643 u45 45),Z1438,(R u127 Z2425 127),Z3644⟩,⟨Z813,(R u34 Z1813 34),(R Z2697 u114 114),Z3906⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4076,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1126 u94 94),Z2059,(R (R Z2959 u123 123) u125 125)⟩,⟨Z399,Z1273,(R Z2275 u76 76),Z3339⟩,⟨(R u109 Z664 109),(R (R Z1498 u94 94) u125 125),Z2474,Z3721⟩,⟨Z922,Z1882,Z2742,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1180 u95 95),(R Z2114 u97 97),(R Z3015 u114 114)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R (R u109 Z2328 109) u125 125),Z3493⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z2788,Z3956⟩⟩,⟨⟨⟨Z314,Z4161,Z314,Z314⟩,Z1211,Z2170,(R Z3121 u123 123)⟩,⟨Z551,(R (R Z1392 u95 95) u123 123),(R u109 Z2365 109),Z3577⟩,⟨Z777,Z1779,(R Z2646 u123 123),Z3862⟩,⟨(R u82 Z1011 82),Z2005,(R u127 Z2849 127),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1075 u81 81),Z2044,(R u61 Z2917 61)⟩,⟨Z346,Z1235,Z2231,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u109 Z648 109),Z1447,Z2446,Z3663⟩,⟨Z823,(R u98 Z1828 98),(R u61 Z2708 61),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2063,(R (R Z2964 u123 123) u125 125)⟩,⟨Z403,(R Z1282 u81 81),(R u109 Z2307 109),Z3399⟩,⟨Z694,Z1503,(R Z2485 u128 128),Z3756⟩,⟨(R Z940 u17 17),(R u109 Z1892 109),(R Z2750 u125 125),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4137,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1186,(R u34 Z2131 34),Z3091⟩,⟨(R u65 Z452 65),Z1341,Z2343,Z3500⟩,⟨Z751,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3823⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z2795,Z3964⟩⟩,⟨⟨⟨Z320,Z4165,Z320,Z320⟩,Z1215,(R (R Z2195 u47 47) u59 59),(R u63 (R u61 Z3126 61) 63)⟩,⟨Z557,Z1398,Z2370,Z3614⟩,⟨Z785,Z1789,(R Z2670 u50 50),Z3868⟩,⟨Z1037,Z2009,Z2859,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
