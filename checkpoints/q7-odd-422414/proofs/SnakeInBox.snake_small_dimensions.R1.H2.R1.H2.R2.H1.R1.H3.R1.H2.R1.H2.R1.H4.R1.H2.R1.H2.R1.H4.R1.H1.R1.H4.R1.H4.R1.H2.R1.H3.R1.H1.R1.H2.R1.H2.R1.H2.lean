import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2577927 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100065222246416) (lf 155655) (lf 155655)) (lf 11879653513) (lf 5973352521) (lf 68726792478797)) (node (node (lf 927837191354310790) (lf 119857371365406) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695688721) (lf 62128917192783) (lf 2039929)) (node (node (lf 50029859659795) (lf 123157516910646) (lf 50029859659795) (lf 50029859659795)) (lf 3825655859) (lf 15101272265) (lf 3359007)) (node (node (lf 106113677910173) (lf 136353267253326) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 15101272273) (lf 3342675))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 9597689991) (lf 9597689991)) (lf 837765199746654370) (lf 58829979639883) (lf 62129722499121)) (node (node (lf 5570256915) (lf 12885426211) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 132505178579089) (lf 16711884985)) (node (node (lf 837756402579759250) (lf 15369453626) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 121510733439179) (lf 3195179)) (node (node (lf 1368227) (lf 133055940280416) (lf 1368227) (lf 1368227)) (lf 9298023808193998979228) (lf 1941733) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 133051108442136) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 6241787981) (lf 7852679219)) (node (node (lf 99516339658901) (lf 15704342563) (lf 99516339658901) (lf 99516339658901)) (lf 102816619602099) (lf 14698569875) (lf 2072769)) (node (node (lf 8117414157133615939732) (lf 133053792796736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 68725987057693) (lf 3391803)) (node (node (lf 1876149) (lf 131956831289446) (lf 1876149) (lf 1876149)) (lf 680003) (lf 1908841) (lf 3375473))) (node (node (node (lf 43432789794827) (lf 15369207836) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510351) (lf 43435743043599) (lf 68727597867061)) (node (node (lf 1499295) (lf 119858445107246) (lf 1499295) (lf 1499295)) (lf 7852171315) (lf 16443482325) (lf 3350935)) (node (node (lf 18144022437905) (lf 16107044931) (lf 18144022437905) (lf 18144022437905)) (lf 103916399583387) (lf 139103053717661) (lf 3260741)) (node (lf 6715398561535624495238) (lf 1876181) (lf 59930564976683) (lf 3424633)))) (node (node (node (node (lf 9518817198302440800262) (lf 13087408144) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 5973286921) (lf 110016382146554406048989228)) (node (node (lf 88520417992841) (lf 126454441230366) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 62128917192777) (lf 8121032793)) (node (node (lf 50031738707987) (lf 128655075131446) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957927) (lf 14564270233) (lf 3490079)) (node (node (lf 106113677893785) (lf 15369715802) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 106994141352965631956762658) (lf 3473755))) (node (node (node (lf 1171591) (lf 102264782405656) (lf 1171591) (lf 1171591)) (lf 1417261) (lf 120410416455883) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 132506252353681) (lf 1711436585663037500)) (node (node (lf 1286173) (lf 133053390143546) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 120960977617050) (lf 3359023)) (node (node (lf 368675) (lf 15436914790) (lf 368675) (lf 368675)) (lf 35737953509409) (lf 7047274567) (lf 3178857))) (node (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 14027432139) (lf 134706483716275)) (node (node (lf 12282175635) (lf 16241279011) (lf 12282175635) (lf 12282175635)) (lf 133603213615283) (lf 5973385299) (lf 1974497)) (node (node (lf 1302559) (lf 13826023502) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 139103322218715) (lf 3326269)) (node (node (lf 56628540203047) (lf 131957099724906) (lf 56628540203047) (lf 56628540203047)) (lf 1728707) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 87420906365063) (lf 133051376877596) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 1504245711217672206) (lf 136905641320629)) (node (node (lf 10330573028833030774804) (lf 126455514972206) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 4094074901) (lf 1777863) (lf 3547567)) (node (node (lf 53328528793617) (lf 16643981379) (lf 53328528793617) (lf 53328528793617)) (lf 103366643826842) (lf 9298167940976811344028) (lf 3211591)) (node (lf 3288670247) (lf 13893181639) (lf 1630361895557480490) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 13490512009) (lf 132507057873069)) (node (node (lf 7674566190327676371080) (lf 136350046027806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849709) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 101167352135846) (lf 9150593986187708924056) (lf 3227941)) (node (node (lf 106113677861009) (lf 133055537627226) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021045) (lf 8929278099347788546210) (lf 3318163))) (node (node (node (lf 1630343) (lf 113259898847256) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 981897982156300482) (lf 16175145169)) (node (node (lf 1466515) (lf 14631067738) (lf 1466515) (lf 1466515)) (lf 1466419) (lf 63228026200147) (lf 16980549853)) (node (node (lf 121506840682651) (lf 13087801408) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719513) (lf 53332555817045) (lf 3522863)) (node (node (lf 1384611) (lf 16108003440) (lf 1384611) (lf 1384611)) (lf 1441187618644951072) (lf 6912794663) (lf 3359083))) (node (node (node (lf 94568470151309) (lf 102265050841116) (lf 94568470151309) (lf 94568470151309)) (lf 1433647) (lf 14832771277) (lf 134156727894194)) (node (node (lf 12282175623) (lf 16912449571) (lf 12282175623) (lf 12282175623)) (lf 133602945163411) (lf 7852466261) (lf 3162371)) (node (node (lf 157232243359758) (lf 15033983072) (lf 157232243359758) (lf 157232243359758)) (lf 1531963) (lf 139103053766861) (lf 3440961)) (node (node (lf 127005338443943) (lf 133057014022256) (lf 127005338443943) (lf 127005338443943)) (lf 1646787) (lf 132506789404873) (lf 3309941))) (node (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 114363102478478) (lf 9298276040562678857908)) (node (node (lf 14564139161) (lf 136351119769646) (lf 14564139161) (lf 14564139161)) (lf 12148170901) (lf 53332287332377) (lf 3522833)) (node (node (lf 35736342732817) (lf 119860592590926) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026805) (lf 1843297) (lf 3244363)) (node (lf 3288670217) (lf 15503843527) (lf 129758144512202) (lf 3506557)))) (node (node (node (node (lf 1006706695) (lf 136349106503696) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 15638012041) (lf 9298240007368016167116)) (node (node (lf 7674638256168252833928) (lf 12214255651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 132506252353743) (lf 16712114361)) (node (node (lf 102815008776339) (lf 113262180548666) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 12765561280206010400794) (lf 3162407)) (node (node (lf 319523) (lf 15369764960) (lf 319523) (lf 319523)) (lf 106115557138589) (lf 893029) (lf 3473761))) (node (node (node (lf 110510650499207) (lf 15369175064) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 1335397) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 16309199059) (lf 1139544861982818492)) (node (node (lf 121508719763613) (lf 15369502784) (lf 121508719763613) (lf 121508719763613)) (lf 136901614297241) (lf 68725718605909) (lf 3359031)) (node (node (lf 1482921) (lf 16644874360) (lf 1482921) (lf 1482921)) (lf 869298094524989600) (lf 127558852821158) (lf 3539307))) (node (node (node (lf 25840603766799) (lf 113260167282716) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 14832738445) (lf 68727597867123)) (node (node (lf 1302675) (lf 105564793733166) (lf 1302675) (lf 1302675)) (lf 8929061900174174208146) (lf 14832804051) (lf 3227907)) (node (node (lf 18144022470681) (lf 15435874371) (lf 18144022470681) (lf 18144022470681)) (lf 1414163272302936090) (lf 123709890928797) (lf 3547567)) (node (node (lf 100617059360903) (lf 138554706460786) (lf 100617059360903) (lf 100617059360903)) (lf 1745097) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 113811198697607) (lf 105563719991326) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622121) (lf 53331750412365) (lf 942183)) (node (node (lf 50029859676187) (lf 12214362166) (lf 50029859676187) (lf 50029859676187)) (lf 12685058197) (lf 12691900403601361141784) (lf 3490073)) (node (node (lf 53328528744465) (lf 126457662455886) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860085) (lf 1585320401054597152) (lf 3490127)) (node (lf 12416524455) (lf 8486430125394151096454) (lf 129207784521898) (lf 85771570872336))))) (node (node (node (node (node (lf 286727) (lf 102264245534736) (lf 286727) (lf 286727)) (lf 15637815465) (lf 7047094345) (lf 68726792478765)) (node (node (lf 1187857) (lf 123155906297886) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 53331750412305) (lf 8121131113)) (node (node (lf 32437673615371) (lf 12214640694) (lf 32437673615371) (lf 32437673615371)) (lf 3825655847) (lf 16711950553) (lf 3408159)) (node (node (lf 123705863954589) (lf 138552290541646) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 15101272225) (lf 3211609))) (node (node (node (lf 1122439) (lf 10939990040) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 50033081278475) (lf 62129454063665)) (node (node (lf 5570453523) (lf 12886237248) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 132506252353737) (lf 1121530463204868280)) (node (node (lf 981871590655615122) (lf 126456320278586) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 121510733373595) (lf 3244331)) (node (node (lf 1400995) (lf 136354475212896) (lf 1400995) (lf 1400995)) (lf 1581121) (lf 2007269) (lf 3195235))) (node (node (node (lf 1812062219) (lf 136349643374616) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 7315529805) (lf 64329148424243)) (node (node (lf 117108525703317) (lf 15704809578) (lf 117108525703317) (lf 117108525703317)) (lf 100617462112403) (lf 16309182611) (lf 2040049)) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3473723)) (node (node (lf 1026919682631073954) (lf 133056342933606) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 811075) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 25840603750407) (lf 126454307012636) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 1504246261309063238) (lf 112434528969722038816768052)) (node (node (lf 1499271) (lf 123156980039726) (lf 1499271) (lf 1499271)) (lf 4094107701) (lf 14832803989) (lf 3449251)) (node (node (lf 35736342749209) (lf 16107724912) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 139103053652125) (lf 3293509)) (node (lf 8486285992611741450374) (lf 1026937276964864194) (lf 1630362445917470794) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 14027399367) (lf 110016824868412175078228012)) (node (node (lf 97316511015049) (lf 128653464518686) (lf 97316511015049) (lf 97316511015049)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 8121032761)) (node (node (lf 50031738707979) (lf 131953610063926) (lf 50031738707979) (lf 50031738707979)) (lf 12416639155) (lf 16711884953) (lf 3522847)) (node (node (lf 123705863938201) (lf 126458467762266) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 129206509478091) (lf 1657386792259289136)) (node (node (lf 12013707411) (lf 13825064995) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 8855446076609906966728) (lf 1711436585662906428)) (node (node (lf 51131384569877) (lf 136351925076026) (lf 51131384569877) (lf 51131384569877)) (lf 101717107974297) (lf 120960977551514) (lf 3408175)) (node (node (lf 368681) (lf 15704342629) (lf 368681) (lf 368681)) (lf 1441187618913452080) (lf 7047274535) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 14832738507) (lf 134706483585203)) (node (node (lf 1253523) (lf 16241680498) (lf 1253523) (lf 1253523)) (lf 133602810945683) (lf 7852433491) (lf 1974465)) (node (node (lf 157232310509594) (lf 14630469699) (lf 157232310509594) (lf 157232310509594)) (lf 9150418326558640242840) (lf 123709890977949) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 133056611369066) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1859779) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 96216999387271) (lf 136349911810076) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 113813078204559) (lf 139104664576213)) (node (node (lf 10330573028833030774792) (lf 128654538260526) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 7852236853) (lf 1728711) (lf 3383707)) (node (node (lf 53330676293663) (lf 16644595832) (lf 53330676293663) (lf 53330676293663)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3342663)) (node (lf 3825541159) (lf 113812943986823) (lf 130307900334251) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 128652524994576) (lf 1597587) (lf 1597587)) (lf 90067113590792198824411146) (lf 14564335817) (lf 139104127639757)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 123709085573321) (lf 13872496542763149099064)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 1794139) (lf 3260709)) (node (node (lf 123705863905425) (lf 136354072559706) (lf 123705863905425) (lf 123705863905425)) (lf 103916399599773) (lf 1876069) (lf 3375457))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 1053955576194228418) (lf 16175145137)) (node (node (lf 1728659) (lf 15033172003) (lf 1728659) (lf 1728659)) (lf 32439284441139) (lf 63228026183699) (lf 16980549821)) (node (node (lf 121506572230805) (lf 113262583201856) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184567) (lf 53332555817037) (lf 3211569)) (node (node (lf 1417379) (lf 16241279077) (lf 1417379) (lf 1417379)) (lf 12953559217) (lf 128108608643271) (lf 3391851))) (node (node (node (lf 112161730035853) (lf 105563585773596) (lf 112161730035853) (lf 112161730035853)) (lf 26941189349391) (lf 15906513101) (lf 134156727763122)) (node (node (lf 1253511) (lf 16912769148) (lf 1253511) (lf 1253511)) (lf 133603213598867) (lf 5973385237) (lf 3187075)) (node (node (lf 10671579279) (lf 1876035) (lf 10671579279) (lf 10671579279)) (lf 33539064422427) (lf 121510733389981) (lf 3473729)) (node (node (lf 100616656707719) (lf 136355548954736) (lf 100616656707719) (lf 100616656707719)) (lf 1679555) (lf 132506789404841) (lf 3342709))) (node (node (node (lf 113811198713999) (lf 95668115193886) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 114363102445710) (lf 991347)) (node (node (lf 7969822190145161560200) (lf 138550143057966) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443154611) (lf 66526963769417) (lf 3424531)) (node (node (lf 53328528777233) (lf 123159127523406) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026797) (lf 1585320401323098192) (lf 3359055)) (node (lf 7046832169) (lf 13893165191) (lf 129758144512170) (lf 3539325)))) (node (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 8560262142083443769480) (lf 9298240007368016167084)) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 123709085573265) (lf 136905641238745)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 1558296054712647706) (lf 3211559)) (node (node (lf 352291) (lf 126458870415456) (lf 352291) (lf 352291)) (lf 106115557073053) (lf 958565) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 5436448843) (lf 1990771)) (node (node (lf 29138736029715) (lf 1876131) (lf 29138736029715) (lf 29138736029715)) (lf 63225878437907) (lf 133605361361107) (lf 2072825)) (node (node (lf 121508719730837) (lf 126456722931776) (lf 121508719730837) (lf 121508719730837)) (lf 106115288703129) (lf 68725718605853) (lf 3522871)) (node (node (lf 1876137) (lf 16912449637) (lf 1876137) (lf 1876137)) (lf 1597507) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 119857237147676) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899384334) (lf 15906480269) (lf 68727329415253)) (node (node (lf 1499283) (lf 11677491246) (lf 1499283) (lf 1499283)) (lf 1482805) (lf 16443416787) (lf 3260675)) (node (node (lf 18144022470673) (lf 15436636262) (lf 18144022470673) (lf 18144022470673)) (lf 1414162721943142426) (lf 139103322218701) (lf 3178821)) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 1876169) (lf 8855486620552901755048) (lf 3277175))) (node (node (node (lf 113811198828687) (lf 10603749406) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 62127843434573) (lf 942135)) (node (node (lf 32437539397643) (lf 13087719478) (lf 32437539397643) (lf 32437539397643)) (lf 16443220149) (lf 15101272277) (lf 3522841)) (node (node (lf 53330676293657) (lf 128656685744206) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 12986944727638820388896) (lf 3539279)) (node (lf 11342766217) (lf 1646665) (lf 1941613) (lf 86871082516496))))) (node (node (node (node (node (lf 548871) (lf 105562780467216) (lf 548871) (lf 548871)) (lf 15637881001) (lf 5436416009) (lf 68727060930637)) (node (node (lf 26940249612303) (lf 10604027934) (lf 26940249612303) (lf 26940249612303)) (lf 35737416572945) (lf 62127843434513) (lf 8121131097)) (node (node (lf 50029859659787) (lf 15369420854) (lf 50029859659787) (lf 50029859659787)) (lf 3691405351) (lf 15101272217) (lf 3440927)) (node (node (lf 123705863954577) (lf 123159932829786) (lf 123705863954577) (lf 123705863954577)) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 3359067))) (node (node (node (lf 11208302727) (lf 95667712540696) (lf 11208302727) (lf 11208302727)) (lf 1053944578930204834) (lf 99739700883462732043010058) (lf 1657386792527921232)) (node (node (lf 10109185075051814354963) (lf 548899) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 106114751733905) (lf 123709085524113) (lf 2072701)) (node (node (lf 981886983818403986) (lf 128655343566906) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023577) (lf 120410684874907) (lf 3309867)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 35738222010417) (lf 1892455) (lf 3309923))) (node (node (node (lf 5033287691) (lf 138548666662936) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 5436448781) (lf 7718330451)) (node (node (lf 954862087250813074) (lf 16107044899) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945179827) (lf 133605361344659) (lf 2040033)) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084382990303170461848) (lf 123709890978005) (lf 3506491)) (node (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 43432789794823) (lf 128653330300956) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 1504246261309063182) (lf 139104933028083)) (node (node (lf 819742003801768070) (lf 11677769774) (lf 819742003801768070) (lf 819742003801768070)) (lf 3825639445) (lf 14564352199) (lf 3482023)) (node (node (lf 53328528793625) (lf 16241279043) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3342661)) (node (lf 8486322021408760414342) (lf 1630279) (lf 1630362445917470762) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 119856431841296) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 14564270279) (lf 139104396091627)) (node (node (lf 114908697059465) (lf 131951999451166) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783085) (lf 123709085573325) (lf 8120901689)) (node (node (lf 85231410240267290920763402) (lf 133053121708086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12416639143) (lf 123709622493337) (lf 3178789)) (node (node (lf 106113677893777) (lf 128657491050586) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 8634112179769926238370) (lf 3539291))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 129207314784459) (lf 16175177961)) (node (node (lf 14161191059) (lf 13825761358) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297269) (lf 120410617757850) (lf 3457327)) (node (node (lf 434217) (lf 15705350250) (lf 434217) (lf 434217)) (lf 1441187618913452064) (lf 6913024071) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 95667980976156) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 15906480331) (lf 133605898215603)) (node (node (lf 10671562887) (lf 16643981347) (lf 10671562887) (lf 10671562887)) (lf 102816619585683) (lf 5704933397) (lf 1843393)) (node (node (lf 1288047087694594062) (lf 14631329882) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 9150449853405433495704) (lf 139103053766869) (lf 3375425)) (node (node (lf 100617059377319) (lf 136355146301546) (lf 100617059377319) (lf 100617059377319)) (lf 696393) (lf 108807751456828358694338600) (lf 3539313))) (node (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688270) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 12416393365) (lf 131953073193006) (lf 12416393365) (lf 12416393365)) (lf 12416622771) (lf 14497235142) (lf 3424519)) (node (node (lf 35736342732825) (lf 16912449603) (lf 35736342732825) (lf 35736342732825)) (lf 102816283967642) (lf 9298154428528259072156) (lf 3162443)) (node (lf 7046766631) (lf 15503794375) (lf 130307900137643) (lf 3416479)))) (node (node (node (node (lf 106663500726406) (lf 131951059927056) (lf 106663500726406) (lf 106663500726406)) (lf 90068884478223274941366282) (lf 15638077641) (lf 139104127639725)) (node (node (lf 7674638256168252850316) (lf 11677319203) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 132505178595529) (lf 16712114409)) (node (node (lf 120407060603027) (lf 12482797626) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 51133398212635) (lf 3309861)) (node (node (lf 8265006124671624773784) (lf 138553095848026) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 139100906021037) (lf 827491) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 1053962173263995074) (lf 132506789224625)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 12470512450370236071954) (lf 16980484317)) (node (node (lf 121506572230797) (lf 119859653066816) (lf 121506572230797) (lf 121506572230797)) (lf 101717107875993) (lf 68725987057755) (lf 3162419)) (node (node (lf 1482915) (lf 16242221170) (lf 1482915) (lf 1482915)) (lf 12953526449) (lf 127008828350631) (lf 3457387))) (node (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 14027432077) (lf 133605831098546)) (node (node (lf 1499289) (lf 100067235512366) (lf 1499289) (lf 1499289)) (lf 6863008549520194945170) (lf 6241820693) (lf 3195139)) (node (node (lf 87971601793166) (lf 1597541) (lf 87971601793166) (lf 87971601793166)) (lf 1414163272303001642) (lf 139103053766813) (lf 3506497)) (node (node (lf 127005875314855) (lf 138554572243056) (lf 127005875314855) (lf 127005875314855)) (lf 1745091) (lf 136904835915977) (lf 3162487))) (node (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622125) (lf 113813011087502) (lf 991335)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 53332287234073) (lf 3375385)) (node (node (lf 53330676293661) (lf 13825253454) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 1585320401323098144) (lf 3408207)) (node (lf 7046897705) (lf 127007486173319) (lf 129758144315562) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 1663051) (lf 9298226494919463764140)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 132505178595473) (lf 16712016089)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 1558296054712582170) (lf 3309863)) (node (node (lf 417827) (lf 128657893703776) (lf 417827) (lf 417827)) (lf 139101174472861) (lf 1876195) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 128653061865496) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 6241755211) (lf 7852679267)) (node (node (lf 86321931657363) (lf 15435874339) (lf 86321931657363) (lf 86321931657363)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 2072817)) (node (node (lf 6936696433977169445004) (lf 128655746220096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614280857) (lf 68725987057749) (lf 3211577)) (node (node (lf 1482925) (lf 16913309820) (lf 1482925) (lf 1482925)) (lf 581699) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 123155772080156) (lf 43433863553039) (lf 43433863553039)) (lf 1360112928808026126) (lf 8707854109071898132620) (lf 68727329415221)) (node (node (lf 12282224775) (lf 13087653934) (lf 12282224775) (lf 12282224775)) (lf 3825639475) (lf 14832836821) (lf 3293443)) (node (node (lf 35736342749213) (lf 15704342595) (lf 35736342749213) (lf 35736342749213)) (lf 103916399648939) (lf 123709890863261) (lf 3195205)) (node (lf 127005338427527) (lf 1745101) (lf 9150666052578913616040) (lf 3309943))) (node (node (node (lf 783713206245908614) (lf 13087522846) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622097) (lf 53331750412361) (lf 843831)) (node (node (lf 50031738724379) (lf 113261912113206) (lf 50031738724379) (lf 50031738724379)) (lf 9002857885867424759956) (lf 16711885013) (lf 3244315)) (node (node (lf 53330676293649) (lf 131955220676686) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 15101305049) (lf 3162451)) (node (lf 15637749927) (lf 5973286983) (lf 68727060930667) (lf 10939924496))))) (node (node (node (node (node (lf 155659) (lf 9664225296) (lf 155659) (lf 155659)) (lf 15637749897) (lf 7047159881) (lf 68727060930605)) (node (node (lf 82209907429036952849072140) (lf 15369224222) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446953) (lf 62128917192781) (lf 8121131065)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (lf 1396146674501828646) (lf 16711885001) (lf 3473695)) (node (node (lf 88521223381137) (lf 14630559834) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 1859683) (lf 3391835))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 1053944579064422562) (lf 99740291233316286277107722) (lf 1657386792527921200)) (node (node (lf 1220755) (lf 1335363) (lf 1220755) (lf 1220755)) (lf 132504104607913) (lf 132505178546321) (lf 1711436585663037532)) (node (node (lf 981886983952621714) (lf 131953878499386) (lf 981886983952621714) (lf 981886983952621714)) (lf 94300641405253634983526424) (lf 120960977617098) (lf 3326251)) (node (node (lf 1859747) (lf 15435874405) (lf 1859747) (lf 1859747)) (lf 35738221944865) (lf 7047274595) (lf 3342691))) (node (node (node (lf 2885902347) (lf 86871887822876) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 7315628109) (lf 134706483716307)) (node (node (lf 10671562899) (lf 16107462768) (lf 10671562899) (lf 10671562899)) (lf 102816485367955) (lf 8929206032956583854226) (lf 2040001)) (node (node (lf 8117414157133615890572) (lf 13825065027) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433594024) (lf 123709890977997) (lf 3522875)) (node (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 1663171) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 43433863667727) (lf 131951865233436) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 1504246261309030414) (lf 136905641320661)) (node (node (lf 1253401) (lf 15369355310) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 1777875) (lf 3514795)) (node (node (lf 35736342749201) (lf 16241942642) (lf 35736342749201) (lf 35736342749201)) (lf 103366643826858) (lf 8265136760400524181660) (lf 3162439)) (node (lf 1384489) (lf 12027736542807803314182) (lf 1630362445917274154) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 15638012103) (lf 132507057873101)) (node (node (lf 6493974569610265067656) (lf 133051511095326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 132505178595533) (lf 66528306077785)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 12282388647) (lf 123709622395033) (lf 3195173)) (node (node (lf 123705863938193) (lf 131956025983066) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665309) (lf 8929260084949279064226) (lf 3244381))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 129207314800843) (lf 16175177905)) (node (node (lf 1269907) (lf 14630469667) (lf 1269907) (lf 1269907)) (lf 8855301943827363070096) (lf 1728595) (lf 16980549869)) (node (node (lf 85837127663781805736280076) (lf 12885450816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288719529) (lf 1810525) (lf 3506479)) (node (node (lf 10773348927599370633250) (lf 16107044965) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1441187618913386528) (lf 6913024039) (lf 3342697))) (node (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 13758980237) (lf 134156727894226)) (node (node (lf 1302681) (lf 16644333688) (lf 1302681) (lf 1302681)) (lf 133603213631667) (lf 6241853525) (lf 1135043461647171776)) (node (node (lf 157232310509582) (lf 15033172035) (lf 157232310509582) (lf 157232310509582)) (lf 9150449853405299277976) (lf 121510733455517) (lf 3408193)) (node (node (lf 96218610196615) (lf 138554169589866) (lf 96218610196615) (lf 96218610196615)) (lf 11953940565911115726914) (lf 136905372803303) (lf 3277173))) (node (node (node (lf 96217938927759) (lf 10603487262) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 936862535504150670) (lf 134706483601589)) (node (node (lf 14563942553) (lf 133052584837166) (lf 14563942553) (lf 14563942553)) (lf 12685058227) (lf 1777753) (lf 3457297)) (node (node (lf 53328528777241) (lf 16913031292) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 9298167940976408625308) (lf 3195211)) (node (lf 3825606697) (lf 13490512007) (lf 129207851638955) (lf 3473789)))) (node (node (node (node (lf 1105927) (lf 133050571571216) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 15638143177) (lf 130307900154029)) (node (node (lf 7674638256168252850312) (lf 11678277678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 114912858284177) (lf 16712114393)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 1558296054712647754) (lf 3326245)) (node (node (lf 8265006124671624741008) (lf 15033213024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021021) (lf 860261) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 10201374744) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 1053962173398212802) (lf 16174948529)) (node (node (lf 14161240211) (lf 1876003) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 14698586323) (lf 139104664395965)) (node (node (lf 121508719730843) (lf 123158187999296) (lf 121508719730843) (lf 121508719730843)) (lf 136901614297257) (lf 53332555816989) (lf 3309875)) (node (node (lf 1417385) (lf 16643981413) (lf 1417385) (lf 1417385)) (lf 12953526433) (lf 127558852821190) (lf 3506539))) (node (node (node (lf 43431850270727) (lf 13087506460) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899417126) (lf 15906611405) (lf 2007157)) (node (node (lf 12282224787) (lf 102266258800686) (lf 12282224787) (lf 12282224787)) (lf 8929043885775664726162) (lf 14564368595) (lf 3219847)) (node (node (lf 1318945) (lf 1876163) (lf 1318945) (lf 1318945)) (lf 1414163272303001626) (lf 139103322218709) (lf 3522881)) (node (node (lf 127004935774343) (lf 136355683172466) (lf 127004935774343) (lf 127004935774343)) (lf 1679561) (lf 136904835915945) (lf 3211639))) (node (node (node (lf 113810124955783) (lf 102265185058846) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688749) (lf 1712209) (lf 991287)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 16443187381) (lf 66526963769369) (lf 3424537)) (node (node (lf 35736342700049) (lf 15369617486) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311931) (lf 1585320401323032608) (lf 3457359)) (node (lf 11879653543) (lf 15503777927) (lf 1062978719843958954) (lf 83572547584016)))) (node (node (node (node (lf 9666409167489381498887) (lf 86871619387416) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 129205167055019) (lf 50033081294923) (lf 9298240007367613317292)) (node (node (lf 3422773267) (lf 12483584058) (lf 3422773267) (lf 3422773267)) (lf 106114751766673) (lf 123709085556881) (lf 16712016057)) (node (node (lf 120409073868947) (lf 12483076154) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 1558295504352788506) (lf 3162411)) (node (node (lf 811043) (lf 131956428636256) (lf 811043) (lf 811043)) (lf 9298023808194401697964) (lf 1908965) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 11611234445) (lf 7315497035) (lf 7852679251)) (node (node (lf 117108525670547) (lf 15436374118) (lf 117108525670547) (lf 117108525670547)) (lf 92487031319405306755432466) (lf 16309248211) (lf 2072801)) (node (node (lf 8117288054694580748428) (lf 131954281152576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288604825) (lf 68725987057741) (lf 3359035)) (node (node (lf 1876141) (lf 128658296356966) (lf 1876141) (lf 1876141)) (lf 614467) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 25840603750411) (lf 10469810204) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510375) (lf 1695823) (lf 68727597867093)) (node (node (lf 1302663) (lf 113261375242286) (lf 1302663) (lf 1302663)) (lf 4094074931) (lf 16443449557) (lf 3326211)) (node (node (lf 53328528793629) (lf 15705071722) (lf 53328528793629) (lf 53328528793629)) (lf 103916399648923) (lf 139103322218653) (lf 3227973)) (node (lf 127005875298439) (lf 1876173) (lf 1925227) (lf 3342711))) (node (node (node (lf 927828394321764486) (lf 113260301500446) (lf 927828394321764486) (lf 927828394321764486)) (lf 62126769446959) (lf 62127843434569) (lf 1684412238985478198)) (node (node (lf 32437673615379) (lf 119858981978166) (lf 32437673615379) (lf 32437673615379)) (lf 1499191) (lf 14564368537) (lf 3391773)) (node (node (lf 88521357631633) (lf 133054732320846) (lf 88521357631633) (lf 88521357631633)) (lf 68723839311925) (lf 15101304993) (lf 3277139)) (node (lf 12416589993) (lf 7047028807) (lf 62129722712141) (lf 95667175669776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x238a4eec4bf09d9 0x23624efc80f0502 0x20124f0c2810512 0x27864f087ff04fe) (w 0x27024f1c48108c5 0xf8a4f2c9d30cea 0x11cc21589e78826 0x34c00a49e988ea)) (q (w 0xfa427684c313d7 0x243a4f6c42b07c6 0x27c64e289ef8cfa 0x1c024f9c05904b1) (w 0x27de3a689f58fea 0x32c00a49f98296 0x170c4d149fb87e6 0x13dc41d49fd9336))) (q (q (w 0x1d32500c5c313ff 0x27dc1d74a038fea 0x267c27b883e940b 0x36c00a4a0793a6) (w 0x282e083814a9413 0x264c448892b02d6 0x283e33a883a941b 0x19d44d14a1189ee)) (q (w 0x5250ac99b1427 0x2bc1b44a1781b2 0x286e24884709433 0xec43abc6e90ead) (w 0x285450889f0943b 0x27144ff899a93e3 0xec4373875493ff 0x36c4f84a118e12)))) (q (q (q (w 0xfc41f989fb002a 0xda24f8c6bf0d76 0x1c040a58a0d01ea 0xa241d8874d0dd6) (w 0x210c40c816b0632 0x19d44fdc90f1122 0x11cc4ff84971426 0x38c01480df0b7e)) (q (w 0x541f18a07005e 0x191c2f8842b13da 0x277427684c30c96 0x1aec2d184ef13e2) (w 0x1acc35786bf0d7a 0xa241d849ed8cd6 0x220c24b8163101e 0x27c601480df08e6))) (q (q (w 0x1442509c1071239 0x11b432384ed0826 0x1abc35f86bb0be2 0x19dc4804a1f8cd6) (w 0xc944f8801501b6 0x27c62d1842b07c6 0x27f4510c58b0b6d 0x1afc4cf86bb0b82)) (q (w 0x130c00a49fd8d7a 0x105c23984ed0052 0x27c44cf4a23882a 0x1f8437187510d7a) (w 0xc9432b89fd0d26 0x1afc4d189ed106a 0x1d4650f866b0d76 0xf8a4f5c0cb13d5))))) (q (q (q (q (w 0x1fd439449f18a12 0x28960b5857893fb 0x1fec2e182890c55 0x1e5c3e28a251112) (w 0x170c19286928f2f 0x248a349c889103e 0xda433a898b020e 0x1bac380814b01ea)) (q (w 0x1a4c0b58a250f26 0x27ec3cb86e30fc2 0x106c23b849713ca 0x139c01180e301be) (w 0x195c261864b002a 0x27b435986bd0d76 0x288c2db842f0ea2 0x168c335842b07c6))) (q (q (w 0x52325c9eb143e 0x27a405886938052 0x168c32584ed0caa 0x27d43c9464b8cd6) (w 0x28943a8c14f0dc7 0x1f8633a89ee8f2f 0x241a4f2c6751121 0x1f863f089c50cee)) (q (w 0x27a4014801501b6 0x192c2c5864709da 0x192e33586bb0b46 0x204239fc7f50e7d) (w 0x1fea4f4c9c10916 0x1c524f5c88d0916 0x27b60d787630f22 0x1aec3f049ef879e)))) (q (q (q (w 0x242a50fc3f113f7 0x282450f4a278cfa 0x19d44cd4a0987e6 0x192e504864a943f) (w 0x28260d181a70be5 0x149a394ca030e51 0x28243254a29885e 0xf2c2f8464b8d5e)) (q (w 0x192e357864b078e 0x11b40ea84150bb9 0x26fc1f885bf0b6e 0x273435e85a30cea) (w 0x7f42ee4a098d76 0x282433b89089457 0x282632586bb139a 0x11ca516c4bf0a4d))) (q (q (w 0x11244f34a2f8052 0x1a4c519c4731463 0x26fa51ac4ed0162 0x28d41f88a378cea) (w 0x230c33585a30caa 0x192c35d89cd12be 0xfcc00a4a359412 0xac2df8a369473)) (q (w 0x230c224801508e6 0x1fd43e04a3792be 0x28e451b84349477 0x282451a84bf0986) (w 0x1aec4e6895f1186 0xf5c21a4a098c96 0x32c05785110a52 0x13b451884730d26)))))) (q (q (q (q (q (w 0x222c0be87968d27 0x144424880cf1026 0x15423b841307c6 0x13bc349847508da) (w 0x163432383f109da 0x230c4af899d1412 0x1afc35d85a30c96 0xf8a325c66b0d62)) (q (w 0x195224bc491092e 0x1ba43854693816a 0x1d7c3ec87ba8e17 0x9c2305c3cf0c16) (w 0x72412b4797843e 0x2826105836a8f77 0xd9a51ac9fd0f81 0x9fc1d84a37859e))) (q (q (w 0x1cb43e487069473 0x28fe0578154947b 0x2906439821f10ed 0x290e24581790af1) (w 0x16dc522c6751275 0x10ac1f183e91446 0x19ac35785a30be2 0x228c35d89431262)) (q (w 0x1abe360864b127a 0x250c357858b1489 0x1b0435d864b127a 0x1abe083814c8c97) (w 0x28cc23a4a2382d6 0x291e10882589467 0x29260b58167101d 0xec42bc86910c55)))) (q (q (q (w 0x1a463a687930f82 0x52525c1dd0b79 0x11ca526c1a505a6 0x162c4c54a4f8936) (w 0x264633986751322 0x1c3439ac7e50e69 0xeaa528c1af057a 0xbdc3384a5386ee)) (q (w 0x19841bc86a894ab 0x9ec2e5862694af 0x96012804094b3 0x53252dc48f07c5) (w 0x5940a74a5d947a 0x298617682d494bf 0x2192531c73f0e99 0x299642d8859085e))) (q (q (w 0x299e372872d04b5 0x16e2534c14f0e0e 0x19943294a6b83b6 0x29be4fb814e94db) (w 0x1fb43ca4a71875e 0x1e0c27c4a738fd6 0xe5c1b446d78dae 0x23ec44d801494eb)) (q (w 0x234c4b780149137 0x29e63ce879a94ef 0x29f62bb8a7b8eaa 0x1de23bbc7c90eed) (w 0x29fe39787798f3a 0x21d2540c25b08ce 0x15da541c8910cee 0x1fb43a74a858dc6))))) (q (q (q (q (w 0x1d541d74a878fd6 0x52544c79b0dce 0x1fd43c24a8b822a 0x1d12547c793151b) (w 0x1fb43a04a918dce 0x1e2a54ac7031527 0x2a2c48d4a919522 0x52545c917113e)) (q (w 0x44c458c94d1162 0x1fa2545ca8b022e 0x228c00a4a97951a 0x254400a48a39262) (w 0x227c00a48b5916a 0xfc4236489f922e 0x2a6e35f88929533 0x155e2ad855707c5))) (q (q (w 0x27c22adc4290a55 0x1b9439649f189fe 0x299e53387528e5b 0x48254ec48d07c5) (w 0x22ec00a4a9f8026 0x149a550c3e31177 0x1ce2551c3c70792 0xac41ab47398fea)) (q (w 0x1c0651d8700954b 0x2a9e4c0867711f9 0xf8a398c6e90e61 0x1fb43f54aa98aa2) (w 0x1b9e37387089557 0x240449b831b1345 0x1cf43f3870e8e13 0x1d6c1e7473d835e)))) (q (q (q (w 0x26f446981c2955b 0x6bc370871691a7 0xf3c17289ec8dc3 0x1c5e05a801485cb) (w 0x27b62ce85a30ca1 0x9a2557c9fd0f25 0x87c2fa4ab1843e 0x23dc33b89429567)) (q (w 0x2ade33b89a2956b 0x19943284ab99202 0x2af62c585f29577 0x9ba55fca67075d) (w 0x1fd43b94ac183b6 0x1e1a562c7931587 0xfa42394ac78fda 0x2b2e3bb87069593))) (q (q (w 0x2b360e885d30b79 0x1b5e1e786d70eb9 0x16f2567c07d08e5 0x76c1384ad183b6) (w 0xddc1ba886c95a7 0x21341c188f295ab 0xf141e585be95af 0x2b6e508814e95b3)) (q (w 0x26dc193c73d064d 0x225c46e80148e7b 0x2524456801495bb 0x2b7e2a9813e915b) (w 0x2b8642e80f91309 0x2b8e2ce85a30c9d 0xd9a0f1c1a103c5 0x12b2572c3870582))))))) (q (q (q (q (q (q (w 0x11cc23a84130892 0x2ba637287c695cf 0x21744d2853b1309 0x8f412585f495d7) (w 0x2bbe3fa87b095db 0xd62578c3f508e5 0xd22579c37d0422 0x1ec21a4c34d0372)) (q (w 0xd362f286271476 0xd1a501ca030f61 0xeb21a3c1b7037a 0x7244c54af5950e) (w 0x2bbc3f44af791fe 0x285e06f8a1695f3 0x187257dc47708e5 0xbd41b4461d8b42))) (q (q (w 0x1f943684afd85da 0x6bc004870d15ff 0x2c0e32c88909603 0x224a582c36f06d1) (w 0x1ca41d74b039606 0x1b44004472984b2 0x1ec42f246d18da6 0x1ec42f346d38dd6)) (q (w 0x2c1e55587c28f63 0x8923d8c6eb0f61 0x1fb43954b098476 0x13642b7472b8e82) (w 0xc6418d88428e83 0x298e53183589617 0x2c36495821111e1 0x2c3e46a831b11b1)))) (q (q (q (w 0x14a2588c31911e9 0x12541f14b13823a 0x1ba63748746962b 0x163e0d3859d0b1d) (w 0x11d23a3c73f0fd1 0x37c45a4b17885e 0x183630685f29633 0x1d4a51dca3b0ee5)) (q (w 0x82c13846e58dca 0x1b9637287c69637 0x25aa3e3c6290762 0x2aa258ec9310636) (w 0x2c7e2938aa98a9a 0x1ed2590c11f0a51 0x90c1364b238f92 0x7dc1364b25847a))) (q (q (w 0x2ca615c8356964f 0x1eca595c2110bcd 0x28d412c47b38fda 0xf1c1e4852c965b) (w 0x1d6c3f2877c965f 0x1db63f2876c8efb 0x2cc61e784250eb6 0x2cce476827d1029)) (q (w 0x2cca59ac25104fe 0x17f43564b3393c2 0xc7618e8942966f 0x18a259cc4bf0a59) (w 0xfc423a4b3b8bfa 0x2cfe2a383e2967b 0x214a5a0c5470a4d 0x13741f14b4386fa))))) (q (q (q (q (w 0x2d1e03d8470968b 0x14a25a4c3e908d9 0x6f41574b4b8896 0x13ec28083e2969b) (w 0x2d460db834e969f 0x149a5a9c4d907c5 0x151459f4b5589ca 0x2d5e0f085b8967f)) (q (w 0x11d254ec4931539 0x12642364b5980f6 0x20bc41180148933 0x1bac3f486ac9047) (w 0x2457f875a8dd7 0xadc580475b879e 0xbec33842b38566 0x6c400a42b78d6e))) (q (q (w 0x1ade18983108363 0x163257fc2cf06d9 0x2a242ba458d8b3a 0x15a41ee856a9513) (w 0x15ae24585788ad3 0x193a5adc79d0f95 0x12ec2948b5d89c2 0x2d86217846c96bf)) (q (w 0x20025b1c54b0a51 0x38c00a4b6580b2 0x1b8c2ba4b6781b6 0x14b25b5c14b16d3) (w 0xb3c32a4b4b9696 0x2dbe2da858e96db 0x1d6a5b8c7ed0e05 0x16f220fc41f0846)))) (q (q (q (w 0x149a211c4150816 0xe0c1d6475b8866 0x1bae375878496e7 0x2b142b947858a2e) (w 0x178a5bac48108ca 0x10440204b778bfa 0x2dc43c34411804e 0x41c28e8a0b0f0f)) (q (w 0x143c28683e296e3 0x108407c851c8a1b 0x1ed43e487888a1f 0x1ed621085e90a2e) (w 0xd9a5bcc1dd0029 0x15e25bdc2f305f6 0x2dfe0a68b7d8dc6 0x28fa5c0c0f70295))) (q (q (w 0x12dc2184a3f82fe 0x1025c1c3c707c6 0x2e1604c80950042 0x9c25c3c5350a39) (w 0x1afc1d04b27964e 0xac5674b898d9a 0x2a3c2ba4acf88e6 0x17c25c6c51b1717)) (q (w 0x2d6c3cd4b8f8c26 0x2e462148a1a96b7 0x19425c9c2870c4d 0xc7c27c4b95859e) (w 0x1fac3f6874f075a 0x1e0c0d7837f0d5a 0x1d743c887e70e2a 0x2e4a27cc3cf0ec6)))))) (q (q (q (q (q (w 0x12fc47045cb8b96 0x70c30885dc8f07 0x118a5c9c66f0cce 0x2e662bc8b97958a) (w 0x52a5cdc5371099 0x12043124b9d96fa 0x2e862e985b8973f 0x11f42bc4ba383aa)) (q (w 0x2e9e0b28824974b 0xf3a5d4c7950ae9 0x75c5d047658eca 0x16e25d0c1c30c3e) (w 0x6dc5c985b70066 0x193c337866b1742 0x176a5d0c3dd0b16 0x1b0c35d861f036e))) (q (q (w 0x13f4329830b0d46 0x23a25d5c3dd0cce 0x20925d6c8f10cea 0x2eac5d64baf81aa) (w 0x19f446a4bab91ce 0x1ab25d9c8e91763 0x2eac5d94bb5950e 0x2ede35f88f29757)) (q (w 0x1ab25dcc67511e1 0x2c400a4bbb8e8e 0x1e7c3ab8b72977b 0x1cee3ac873a977f) (w 0x1a8a5e0c03109d9 0x11b25e1c8250672 0x11d25e2c471005a 0xd5a5e3c3f30052)))) (q (q (q (w 0x2d6c2b94bc986fa 0xd9c46b4bcb8c4a 0x70c5d182d4979b 0x162c1208a4d0c3e) (w 0x75433b88d49747 0x18440e185d30b72 0x1fb43ba89e311da 0x225c29a86a70fd6)) (q (w 0x7823bac5fb11ce 0x162c5c985b9061e 0x6dc364861e9727 0x10743ba88e31726) (w 0x2c446f8ba30bf2 0x237427683e507e2 0x225c4738ba107ba 0x195426f866f0cae))) (q (q (w 0x19ac479866711e2 0x23845d5858b0c9e 0x1dd438b8b5e8eeb 0x2eac2c58ba10caa) (w 0x1c5e46e88e7112e 0x1dd65e083f909d9 0x55c13980950ffd 0x52042c055010a)) (q (w 0x2e4e46e8897178a 0x2d9e46e889716cd 0x18a25d0c8e91762 0x29341104ba38902) (w 0x23a43628bb89757 0x78e01781e29763 0x6e40f14bb98622 0xcc5d541e38622))))) (q (q (q (q (w 0x19c42eb85b70b72 0x19542fc82f30386 0x185c5d0858b0c9e 0x1c5c1f1844d0c26) (w 0x1c5e46e88e7112e 0xd525c9c4c31725 0x82c46c83771776 0xb3c2fc88d70d8e)) (q (w 0x1c5c2fd82b10c9a 0x2eee54785769757 0x2f3e083816b0a36 0x3842bb816b10e5) (w 0x1a9c3f587ed0f2a 0x1b1c46c85350cae 0xdbc1bb8bcc97a3 0x5ec2e08bc2979b))) (q (q (w 0x15cc2bb862509de 0x1fac3f687950f86 0x19442f58bcd0d5a 0x2eac36388d917a2) (w 0x2ecc5c988df0902 0x184c22988f30a6a 0x17ae47687170bf6 0x17ac3f5c4b907c5)) (q (w 0x2eb438b88dd11ce 0x183c3f545eb91c6 0x237447385eb1727 0x11343f545eb8e2e) (w 0x1c5c46e88e70bd6 0x2eb436287170f06 0x1fae19783108bd7 0x16dc5d5c3f70029)))) (q (q (q (w 0x237c2408bcb0b82 0x114c4798a990a6a 0xf8c470844d0c26 0x225c25c84c3097e) (w 0x1c5c2fd88dd11ce 0x184e47685eb0b16 0xa0c0f984d109f1 0x189431486a7080e)) (q (w 0x1e6c3ce87cb0fe2 0x33c41244f98aee 0x1e6e0b5817b10e6 0x120436388d909f2) (w 0x11342298a9911be 0x236c25c83e30872 0x237447388e5112a 0x1a042f587170bf6))) (q (q (w 0x12fc38b44f98a6a 0x2ece35d88f2975b 0x2384476861309f2 0x1b1447144f9975a) (w 0x7542dc44f989f2 0x19a416286508c27 0x1d7e3af83ce975b 0x16fa5e1c7930ae5)) (q (w 0x28ac2df4bcd87ea 0x130c5d54a2b8b6e 0x28ac38b88dd112e 0x239c2f5858b09f2) (w 0x1c5c46e88e71726 0x17ae5d3887289f3 0x225c00a8a170196 0x10742fa471791ba)))))))) (q (q (q (q (q (q (q (w 0x41c1ad4a178416 0x2e4e01a809086b7 0x176a5a0c42d1681 0x41c28e4ba783fa) (w 0x2f4606a85109757 0x1d8c1e74bd389da 0x2f562c3864e8ec7 0x193c32a82f30ce1)) (q (w 0x2f66334865297af 0x2f6e27b80cb1049 0x2f762328ac50aed 0x1df41e74bdf80b6) (w 0x1e2e3ce878a8efb 0x1dd25f0cb731099 0x2efc2ba4be389f6 0x2f9621885f0977f))) (q (q (w 0x23645878325175d 0x2f9e1c58368961f 0x2fa605a8bc10029 0x2d5a5f5c4310a52) (w 0x88416881b70bba 0x2fac1fa8a4d002a 0x137c27086671456 0x2d5e32a864f07ba)) (q (w 0x2fae1ae823d0441 0x239c44b86c916ad 0x1b145eb4b5791ba 0x17c44738b570d7e) (w 0x13e45d08abd0b16 0x225c5f48b5e96af 0x193c26f865511ba 0x2d7e1ee88dd0862)))) (q (q (q (w 0x2d7c5f4c3f109d9 0x162c2f8864f09be 0x2e6a5afcba109f2 0x2d40558573028a) (w 0x1e4c1fb801517b6 0xf944f187730fea 0x239c44b88f11456 0x237c476848111ba)) (q (w 0x16e40178bbc8ee7 0x193c46e87730d2a 0x1a5644b865517d6 0x1a5435e86c317ad) (w 0x112c215844f11c2 0x238c5af83e3085a 0x107446e88e716ae 0x2e8455e858b0be2))) (q (q (w 0x16c0a6469589f2 0x1fd618c83b08ee7 0x922c7c3cb0b1d 0xf145b7402583f6) (w 0x16360d3858c83f7 0x78216cc1a505b1 0x69c2c841e18342 0xb5e0d282d68b23)) (q (w 0x882263c3c9098d 0x68c11242218346 0x88e0d18222844b 0x792218c3c70861) (w 0xf141fc41e58342 0xb560d282d487f3 0x19c244bc5a314a9 0x68c11346718b46))))) (q (q (q (q (w 0x10d61e38434844f 0x10da219c3c70865 0xf1c5184437878e 0x176e2cf85da9463) (w 0x187a2eec59f0bb9 0x168430c461f8b42 0x186e2d0861a8c33 0x2cca52ac1a514c1)) (q (w 0x68c5844a618746 0xade27082b69613 0xf9a10ac19b0429 0xefc21343e7877a) (w 0x10961df8424884f 0x173210bc19b042d 0x166c33145cd8b2e 0xafe0ce82be8cc7))) (q (q (w 0x182215ec19d0579 0xf0425a46098b32 0x84e0cd8212896b 0x16220e5c1990395) (w 0x6745284589833e 0x1cf6466873c94a3 0x107a599c1a316f1 0x1b74004441f877e)) (q (w 0x1b7e36f80088dbb 0x2236ac6d50011 0x1b6c00446d98db2 0x7e376801e8013) (w 0x6ba052c6f30149 0x1c3c0d746db8e1a 0x1bce38881ae8ddb 0x6ba386c713035d)))) (q (q (q (w 0x1d741e741af8e2a 0xf3e3b083ce8e1f 0x19fa388c7db0cfd 0x1f7433f47138fae) (w 0x1d763ef867e8e2b 0x1bfa33fc7d50cfd 0x1f8c37b46ff8fda 0x7e3f1801e8def)) (q (w 0x1bba052c7e30149 0x1e7437c46ef8f92 0x1bc63ac86f08df3 0x1e8237dc7590df5) (w 0x1f943b347598fca 0x1c663f287188ec3 0x19fa38fc7e50e3d 0x1f9c3d1467f8fca))) (q (q (w 0x1c863f387208ecf 0x1b523b7c7e70edd 0x1f9c37646d58fce 0x1c3e3f3870e8ddb) (w 0x1bca36cc7d90db1 0x1f643af46f38fb2 0x263df80088ebf 0xf3a386c7bf0e19)) (q (w 0x1e4436e43cf8f7e 0x1d8e3c887628dbb 0x1d22393c74b0e4d 0x1d2c36f47498e96) (w 0x6860d080148dbf 0x520dac1b50029 0x68c00a41a7834e 0x6960d280148347)))))) (q (q (q (q (q (w 0x520d9c1b30029 0x22e400a474b914e 0x1e7643880148f23 0x523d0c8bf0029) (w 0x231c00a47a39196 0x1f2642580148f7f 0x523eac8cf0029 0x1ff400a47d79186)) (q (w 0x3600681c2802b 0x70a008c0110385 0xf0c2c441c39152 0x255c45d45898b2a) (w 0x1f6e1e5858c8fb3 0xada2c8c59d0b21 0xf2c0d342b78b46 0x1d2e1dd874a834f))) (q (q (w 0x70a3c8c9550f21 0x21f43ce41c392ae 0x1e864ad87a08f3b 0x1efa3d1c9670f45) (w 0x215c3e447bf92c6 0x1f564b587d48f93 0x523ebc95f0fad 0x1b1451540159012)) (q (w 0x10c40d186c907ea 0x12f61f184bb097a 0x6923eec1df05a9 0x6823efc0b907ee) (w 0xda42dc80b70066 0x6f417d85dd0442 0x1f7c32886710372 0x1afc36486c51456)))) (q (q (q (w 0x239c46e84bd07ba 0x162c2f88abd0d2a 0x2f2225ecbb109f2 0xc2c52a47e381fa) (w 0xd5c3a386a88fcb 0x1fb600681a48fcf 0xdb41b4823d0445 0x179a404c0b70ffb)) (q (w 0x1b94314484b86a6 0x229e36e873690e3 0x1952454c4d916b9 0x53245cc65109b6) (w 0x22fe23488bb9596 0x11b2461c0f502a9 0x13ec5f448c7886a 0x2be45bb48cb8972))) (q (q (w 0x2b5c2c384210d5a 0x15142ac88a911c2 0x233e47985fd0a5e 0x1ffc0b1818f17c1) (w 0x121443988250b0a 0x118c07080d508ee 0x19dc3ab877911aa 0x23b45bb87b90f6e)) (q (w 0x23ac35f88f30d92 0x23c43668b0f11b2 0xddc3f349558d8a 0x38446b8873020e) (w 0x195c33b88d516da 0x161c45c864f0562 0x108427683e512aa 0x1b14478875b11c2))))) (q (q (q (q (w 0x237c46788f30bfa 0x1b3446c86c911da 0x237447383e30d7e 0x12e427d84bd11d6) (w 0x233e46e88e707c6 0x233a4aac3810dc1 0x239c1f18bb11196 0x2a5c28e48cb91ba)) (q (w 0xdf429d80fd0d5a 0xddc37283ae919f 0x2d7629d850e96af 0x28aa5afc4af17a9) (w 0x118c2f183e50b0e 0x18a43e08ac315de 0x2dbe23b849f13c2 0x2f5c57785870bc5))) (q (q (w 0x1e1435684af0fd2 0x239c297855d15ae 0x143a5bcc6a507ba 0x213456b853b0dd6) (w 0x12143e346eb8d4a 0x20943ff89e1064a 0x55c46c818b031e 0x1d5c4f083ae8f8f)) (q (w 0x1ab443987f3030a 0x213456b86eb0a76 0x2de42c281570f8e 0x23b447885fd16de) (w 0x1b3436486c511b2 0x232c5d888e70842 0x1bae35284bd11d6 0x1f1e246844b1531)))) (q (q (q (w 0x1fcc3ab8b0f16e5 0x213456b853b0d5a 0x1ffe47888d90d4a 0xfc42e08acf0b79) (w 0xec43a98ae90c4e 0x63c41289e1064a 0x23c446c87ff0316 0x2ed41d747ff82ae)) (q (w 0x27844268ad70a76 0x55c3ff81850306 0x23b42fe87c70b0a 0x1b3436486c511b2) (w 0x2ec437588df091a 0x1a9425e88eb1196 0x6162c386548307 0x2dca375c871075d))) (q (q (w 0x1414412832502da 0xe0c35687f30eae 0x23c436688d90a76 0x2a6446f47c78d8a) (w 0x2e523ffc41d0842 0x1aa42c388d50cae 0x2bbc5558b770cee 0x17f41d6874d0e9e)) (q (w 0x90411f845c90e3 0xb3c1b38223086e 0x23ac289887106de 0x2b3e4fc83ac90e3) (w 0x235c56bc10706ee 0x58c33b88d510e2 0x1ffc478832511da 0x2b72438c45f11d6))))))) (q (q (q (q (q (q (w 0x50a587c0df01b2 0xeb40a6836f01ea 0x2ddc3dc87570e16 0x11cc51580550b0e) (w 0x237c54c83f1089e 0x2c3c439816310e2 0x141441283250ffe 0x236447887c7109a)) (q (w 0x1b142c085830afa 0x232c5d888e70d9a 0x23ac47685fd0306 0x194a0c1c6c9097a) (w 0x7142de4583895e 0x22ec23247c78b82 0x21c602d84850fff 0x61615884af0309))) (q (q (w 0x235a0c1c183176d 0xeb44268377022e 0x44443948bb96e6 0x22ec0b68163109a) (w 0x1d5c46a8baf064a 0x161c2f187b90cee 0x2d2c2938bd7083a 0x23cc47685fd097e)) (q (w 0x1b3435f86c911b2 0x12f447588e711e2 0x60c470854707ba 0x107a0c1c6c51196) (w 0xf94231441f8966 0x17f42108784897b 0x12f625e84ec9177 0x17e4465c2410c3d)))) (q (q (q (w 0x6825b7c5f1161f 0x1d8c3de4b798056 0x2b72304c2390c12 0x14a43decbc1015e) (w 0x181c30289ee9737 0x2ebe2fe86248c0f 0x2dba3f1c6e90fc5 0x1b943154b6f885e)) (q (w 0x14ec28d4bb18762 0x2a40624bb581f2 0x12d25dbc1470286 0x108428b477d8efa) (w 0x2f2600e83e6977b 0x1daa5eaca790ae5 0xf8a5edc01d0dbe 0x145a5f0c5610ac6))) (q (q (w 0x107428b4beb895e 0x1a542c584af0be2 0x118c3b48bc897db 0xeb25f7c70f08ca) (w 0x2aac3534bf182f6 0x2fd62fe86a697e7 0x2fde1f284af09d9 0x131a5fcc9e30a2e)) (q (w 0x16da5fdc4ed0166 0x16da5fec3ed0ba2 0xf5c5f24bff87da 0x2ff62c58bfc9803) (w 0x2f262328bc908c5 0x209433b80d511a9 0x30045f64c0389ee 0x300628988dd0b16))))) (q (q (q (q (w 0x2f5a602c79b11b1 0x197c3534c078b16 0x12d41e68bc89813 0x2436a877f0ed2) (w 0x145c021801d0142 0x2a3423184650a3a 0x262b987931586 0x193a605c58b0be1)) (q (w 0x303e26f8c0d8972 0x118a335c66b1819 0x150a220c441087a 0x17c22a1c75f0f1e) (w 0x2b723c7c60f085a 0x109a608c5270982 0x1162338463008a 0x1c5c06f80d30bd5))) (q (q (w 0x17ae5b388d4884f 0x304e47887178cee 0x1eba5cdc4bf1735 0xfb42764c158dc2) (w 0x30665398574982f 0x29ec2ba4c1b8d56 0x13b260fc3ad183b 0x1a541f68a21082e)) (q (w 0x308601d82088d2b 0x187a611c41d08c9 0x17e427c824107ae 0x16e2612c58b1816) (w 0x88a613c5bf081e 0x78a614c36d072a 0x19c20f1c671112e 0x112c5f24c2b85f6)))) (q (q (q (w 0xb5a616c58b1816 0x30be1b6836b05de 0xdb2618ca850295 0xb243284c33949a) (w 0xf942db4c358cda 0x30e607a8aa4986f 0x294a61dc5290ca6 0x202261ec2870646)) (q (w 0xa1c1d548098172 0x198432f86070646 0x187a303c6ad0d56 0x30fe2fc85f1043a) (w 0x2fea620c6050c49 0xc425fdc3d907da 0x1b843e94c43859e 0x311e2a783e2988b))) (q (q (w 0x115c4654c498aa6 0x852465c5f10bf2 0x16f210ac6f30e46 0x1db455646f38d3a) (w 0x28ec3144723808a 0x29cc356476d88ca 0x28ee2a0837d0aee 0x1204625c6c311d9)) (q (w 0x16dc01981e0989b 0x1aec6094c4f8b72 0x314e30785f098a3 0x315628384fd07c5) (w 0x279a5ffc5d517fd 0x12f24f3c4dd08a2 0xeb225ec41d0a42 0x4542944c5786ee)))))) (q (q (q (q (q (w 0x316e56e84c118b3 0x1a9a62ec377075d 0x2e3a62fc53d0cb6 0x2d416b4b8f885a) (w 0x84a630c36706d6 0x304a38fc6db0e3e 0x17042db4c638d8a 0x319e3858a0a98cb)) (q (w 0x12042bb8c698f3e 0x278a636c53518d7 0x17aa637c4ed07ca 0x18aa2f5c8ef0cf6) (w 0x2bbc5bb4b5796ae 0x31ce31e85e298e3 0x2a2220fc4b1083d 0x38443944b186ee))) (q (q (w 0x2142bb4c75820e 0x2ba43ca84650c56 0x2b1c22784490eee 0x120420e8be50f12) (w 0x23b461284f917da 0x23742c585cf0baa 0x23cc29a851308be 0x304c2f58ba10b82)) (q (w 0x2bd657a86aa810b 0x2f96167821d06cd 0x28841f684f91801 0x2d9c46a867d11d2) (w 0x1e6c2bb8793151a 0x236424085eb08be 0x21436186c711da 0x2164798c130a6a)))) (q (q (q (w 0x2d9e25f86951741 0x2382600c4c50ca9 0x17ac471808516ce 0x2f2a042cc130d76) (w 0x22612c4810bfa 0x18ec44a88db189a 0x1e4a004cc130bd6 0x30942b985a718e2)) (q (w 0x304c0048c4b0902 0x14d427788eb0842 0x314404288e311e6 0x2b0c5468bf88013) (w 0x15dc638c79317f3 0x23b446c84810f36 0x108460986c30d8e 0x1aec479853511d6))) (q (q (w 0x2144718c130012 0x198c1e685cc8013 0x1f3c3d585a5079b 0x193c38686ed0b1a) (w 0x7cc32b82eb0462 0x2aac31486a70d5a 0x15cc3cc879515d2 0x18ec24085fd184a)) (q (w 0x1a0444a88e51896 0x237460984ef11d6 0x304c5d985eb097e 0x24470808511c6) (w 0x1f3e2778b9c810b 0x31342948bb381ea 0x2094088887302ca 0x209625f850b0a52))))) (q (q (q (q (w 0x2132612ca790f6d 0x17ac4798541104a 0x2447088e31826 0x304c35d80850a5e) (w 0x12f43de8b38810b 0x1e6c2bb87931586 0x12fc24086c711b2 0xf8a25ecb9b0a5e)) (q (w 0x12f4625479b88a2 0x1ef61678368897b 0x21460984bd0bd5 0x26471800911c2) (w 0x194a042c481175d 0x23a25ec6690592 0xb3c5dc408f8096 0x23662c58bfe904b))) (q (q (w 0x22625c7590db5 0x552004cc130d8a 0x31360388c1382fe 0x28a263bc3f10b6d) (w 0x9041104c7989ae 0xa2c376873298f7 0x1cce1f98a2e8517 0x28a2517c06d15b9)) (q (w 0x2b7226dc4e109b6 0xc4c3514c7d8e66 0x320617d836898ff 0x31f2641cc490a55) (w 0x31e263ecbe90166 0x10ac6294c7989ba 0x321632c86aa98a7 0x1b82643c3d90acd)))) (q (q (q (w 0x2fb2644c283050e 0x294227cc8d909f2 0x13e45d04bed85ba 0x2a342f58b6711c2) (w 0x13e43c14b678f26 0x1b1c60244f98d2a 0x1e0e20e84708d2b 0x2d9c602c4270ae9)) (q (w 0x2d7c28b4b6791c6 0x1f4c1e64b5f96ee 0x7cc11886e10f5e 0xf3617586250c52) (w 0x31545af842911c1 0x11dc54c8c7d083a 0x239c46e85a5079a 0x23c431d889511ca))) (q (q (w 0x2ba43c98aef151a 0x1a9c32b86ad0f32 0xf362fe87951556 0x238446b8c751719) (w 0x235425784bf059e 0x163433e864f0ca2 0x195c46e83cd11d2 0x17f43ca8aab0d4e)) (q (w 0x23cc00488df11d6 0x1f443314895884e 0x225460247d18ec6 0x23b42f588e316ce) (w 0x225647886bb11e2 0x225246bc44b1689 0x13e447548958e2e 0x1e4c54688f1079a))))))))) (q (q (q (q (q (q (q (q (w 0x2446f88f311da 0x11dc34a8576879b 0x2446f83cd18fa 0x198a1e6c8f109de) (w 0x13443e844f9988a 0xf345d042eb85d6 0xf3647185eb112a 0x193a2f5c40f08d9)) (q (w 0x1a9a34ac4b90cce 0x14b2175c6ad05d6 0xf32472c4c5023e 0x22521e6c8f10d76) (w 0xf361e688e31806 0xf3244ac42b1435 0x10ac23643cd8d86 0x23ae2478b1491cf))) (q (q (w 0x23c224ac4951691 0x28743cf43cd879a 0x23c621a8a9891db 0x18e21e6c7170799) (w 0x231a38bc6ad0bf6 0xb5250dc3e913ba 0xb4c1b64a1d85de 0x2d162258b52962b)) (q (w 0x15e25a4c2b10ca1 0x2d7e3128b5396b6 0x3042212c4250bc5 0x316a5b3c42f178e) (w 0x23a41f885bf005e 0x23745b385910cf2 0x23842a0884d0a5e 0x238c1e688f30a6a)))) (q (q (q (w 0x2376477800911be 0xfcc0148afb1739 0x44408a887315ba 0x12fc277852901ea) (w 0x1504426852f1736 0x238446e800911be 0x238c1e688f30a6a 0xf360ef8bcc8013)) (q (w 0x2fa2426c4c518b1 0x105c51548dd8166 0x7dc0f048e98b6e 0x2b7623b8b9c91e7) (w 0x18aa004cc510011 0x122c2b58afb96b6 0x238c213800896cf 0x109e52683688013))) (q (q (w 0x2772471ca9106b1 0xfa42764b9b87d2 0x2663180089743 0x1772601c20b0bc9) (w 0x146a602c4170406 0x162c5154c1181fa 0xbc05981a0988b 0x9bc0ee858c98a3)) (q (w 0x28fc44d458d843e 0x209c063889a947f 0x316e0b5817b10ea 0x213a631c0d91135) (w 0x14d429b8911072e 0x12c629a84b098eb 0xb9263ec3f10fc1 0x7bc119844509a6))))) (q (q (q (q (w 0x28fa096c12f025a 0x1a462d412f819a 0x213c43a8827025e 0x5d40b5817b1002) (w 0x17d4484406982fa 0x2efa097c5fb0bfa 0x150454442338a82 0xe0c42742e58706)) (q (w 0x134e10f8908888b 0x242c51fc6c30fc1 0x316e192890e977f 0x209a645c679120d) (w 0x87c1b64c8d819e 0x14d453e8c5c991f 0x243c27b8c8c9923 0x324e2c585f8991b))) (q (q (w 0x10d264ac29904dd 0x244264bc4750922 0x1b1c47b4c998d7e 0x17f4269812e9937) (w 0x37c631412f91aa 0x318e3728b3a89a7 0x327627b8325183d 0x327e07f81030dbd)) (q (w 0xdfc1d682e70d55 0x9d413c86da85cf 0x16fc2f782709943 0x41436e4ca383ba) (w 0x2a3c28c4ca58202 0x15641f145198aee 0xc7c1d64ca78aba 0x9e40d74ca986e2)))) (q (q (q (w 0xbbc1b64cab84ea 0x4444d4cad86d6 0x98c4794caf920a 0x3465742638056) (w 0x31962c38c6491e7 0x9b2657c06b04dd 0x87c1b54cb1853a 0x32d62c58c0e9967)) (q (w 0x79659381e504e1 0x9c265bc0a314a1 0x18ec0fd4cb98066 0x9bc584827083f7) (w 0x14ac05b85269613 0x32f6361890a9977 0x21d265fc1d10b71 0x1ec2394cc189a6))) (q (q (w 0x331622484349987 0x15d4663ca8f0a2d 0x332e16483669993 0x10c2666c1191135) (w 0x333e2fc85f3089a 0x2402479c90511e5 0xda2668c87502ca 0x8042084cd385a6)) (q (w 0x51a208c091012a 0x2e12054c1430152 0x51e04c82070832 0x81e605858b161d) (w 0x23ec44d8a4d1801 0xb243348650961f 0x1a3e34786a699ab 0xd9a66bc1d104d1)))))) (q (q (q (q (q (w 0x226a66cc36b016a 0xcfc4794cdb815e 0x3e40a64cdd8676 0x1c24285883499bf) (w 0x5cc42347098632 0xfcc036847299c3 0x33960e2825a99c7 0x13b2673c0af0a59)) (q (w 0xa40d24ce998a2 0x125452d4ceb8162 0x844596449588da 0x298c1d74a5b9676) (w 0x90c17783a094c7 0x33b605881a4965b 0x14b429584d90f35 0xb52677c40b0f37))) (q (q (w 0x33c632a864f05e6 0x11ca349c4c30d25 0x12fc32a4cc5998a 0x193c179865499e7) (w 0xb5432a42f3897e 0x317267ac4bf05e6 0x9c2631c28918c6 0x2d6267bc1a30342)) (q (w 0x7825acc3c5078e 0x33e62db85bf03fa 0x95a67dc17b1065 0x1c244804cfd8422) (w 0x267c24e880e8e13 0x16fa67fc27f04fa 0x1cac1aa4d0187ee 0x17e463d85f08e57)))) (q (q (q (w 0x340e06c882298f7 0x11c2682c3f10b7d 0x11d2677c47519de 0xf8a683c3c5078e) (w 0xfc467c4d0987da 0x2cec5ad857a9a17 0x343636389368af7 0x16742cf8c771351)) (q (w 0x1fd613f87f49a1f 0x16f2688c41d0bd1 0x92c30f4d1387e2 0xac01685be9a2b) (w 0x30a661483688057 0x33b23c1c4770f05 0x266a68bc31101ba 0x2cc3294d198392))) (q (q (w 0x34763328b949a37 0x11362f9844d0bf1 0x347e02e80670ff5 0x347c43f80591015) (w 0x3486242862a9a3f 0x24025afc48116bd 0xe0c42e4d199a32 0x21e40b488049a47)) (q (w 0x12fc3274d25926e 0x21fc07b88589a4f 0x3dc4334d299232 0x15d2695c927111a) (w 0x18442f94d2d8a82 0x34be34a83e28c23 0x24ca698c48108c9 0x34541b54d3384fe))))) (q (q (q (q (w 0x21e268ac44d0be6 0x1c9269ac93300ce 0x1e8a392c2130dba 0x3269bc9b5001a) (w 0x227a69cc293051a 0xdb269dc921001a 0x6841344d3d823a 0x70c0068d3f8346)) (q (w 0x9b45bc82689a83 0x34ee0088d3a96f3 0x35026a1ccd916f1 0x8646a14d418022) (w 0x21f44438d411a8b 0x221c006879c9a8f 0x228a6a4c8870022 0x352e49c800d0022))) (q (q (w 0x353632888b9112d 0x228a6a7c0751145 0x162c2df4d518232 0x355617a83669aa7) (w 0x9a26abc0b70ca5 0x16fa6acc1ff03f2 0x18542f94d5b87ca 0x864592836a9abb)) (q (w 0x35561768d549abf 0x3586241848b12f9 0x358e29a853710d9 0x35964c984f71065) (w 0x16226b3cac308c9 0x118a6b4c6e10f4e 0x10842324d6b8842 0x1d403780149adb)))) (q (q (q (w 0x14b45a584329adf 0x37c06c81a29ae3 0x216c2a089949ae7 0x33ac1b44d639ac6) (w 0x87c6674ceb82aa 0x35d610f85f8999f 0x15b22c1c6570b05 0x2baa6bbc3d707b2)) (q (w 0x2e41b44aeb9ac6 0x35ee08f852d1af3 0x222a6abcd5719a5 0x2f040724d7d8bfa) (w 0x36060ee826e9aff 0x73c6574d838056 0x8640d18d491b0b 0x1ac0d04d8790fa))) (q (q (w 0x21f46c3826d04d2 0x73c03582669b0f 0x12941f14267852a 0xbc1374d89893e) (w 0x6f46a34d8b8052 0x36361258247036e 0x15da6c7c06d0f39 0x170c3134d918902)) (q (w 0x3656210851c9b27 0x2222253c4a707c5 0x45c2944d978b9e 0x366e20b85dc9b33) (w 0x1cdc0e581ad0579 0x6c04f86dd0e3a 0x95c12c835506b2 0xeac3a689fd0e7e))))))) (q (q (q (q (q (q (w 0x10c1ac46dd8422 0x1c764fe873f04b2 0x8441d586dd0e9a 0x1c76108871c8dbb) (w 0x22026cec2110bc9 0x10345104d9f8a6a 0x74463d4da1882e 0x19543348a4d1a92)) (q (w 0x368e2c5887d0c9e 0x313a6d2c5d70b71 0x6dc10d8da78bba 0x36ae1688a829b53) (w 0x36ae6d583f70f39 0x36b61fb84c30f39 0x36ae2c58dab0caa 0x175c2dc80331b45))) (q (q (w 0x162c60582411a92 0x29341104da39b56 0x175c2dc803303a2 0x36ac2c5887d1a92) (w 0x211c3f1877a9b5f 0x2ac441814513c6 0xf943ce86c5016a 0x21dc01882b110fe)) (q (w 0x22346d7823d043a 0x112c22788810d86 0x11346d1841d085a 0xfc4443887d07c6) (w 0x19546d586690cce 0x224c6d683ed0b16 0x2ac6d6864e8157 0x2ae6d586bb0b16)))) (q (q (q (w 0x51630785d107c5 0x88405c81dd0f39 0x19a466a864f0ca2 0x1e740ee82208c1f) (w 0x193c32880b90592 0x19bc6288bd68fc7 0x1f8c43e866d110e 0x2ac2df81bd0c1e)) (q (w 0x1f743ce460f8b16 0x33a23f1c0b90fbb 0x194445c86710d36 0x1a9410e887d0fc6) (w 0x16fc0fe860f1a92 0x1a6e0558a210b16 0x1f7400582d119f1 0x130c32a47dd8b7e))) (q (q (w 0x87410d87dd0fc7 0x16fc0fe860f1a92 0x368e0558a210b16 0x18ac24586bf1105) (w 0xa0412b89fd0f82 0x1e7401580930ff6 0x17746d184150832 0x224c33286bd111a)) (q (w 0x1f7432886550d36 0x8fc10d821d10e6 0x82c3078d490476 0x16fc0fe81c50b82) (w 0x8fe0558a210b16 0x19b432882c51505 0x7f435d86151a92 0x17cc0558a210b7e))))) (q (q (q (q (w 0xb52307c58b047e 0x1a6e0de81db1b1a 0x1f762c580ab0fb9 0x1a6c3ee82cf1505) (w 0x17741ec86710ca2 0x2ac51085bf03fa 0x183c226861f037a 0x183e2c5823f0be6)) (q (w 0x21f430785d51a5d 0x11340558a21110e 0x3032307c58b047e 0x18440a28d490cde) (w 0x7f4443887d0c1e 0x17cc0558a210b7e 0x22e2307c58b047e 0x18440a28d490596))) (q (q (w 0x16fc0fe888710fa 0x8fc2f980ab1442 0x31120a2c60f0b16 0xf8a308c3d90cce) (w 0x18543088bd70baa 0x2e4165864f1a92 0x16fc0fe888710fa 0x11342f980ab1442)) (q (w 0x514307858b047e 0x352430a86708c1f 0x6f4336861e8c23 0x22e41f185d50c22) (w 0x11340a2860f0ca2 0x16fc0fe823f0be6 0x21f42c580ab1442 0x10bc23840ab910e)))) (q (q (q (w 0x126c0398470828b 0x183e20a85dc847f 0x273a308c4f7103d 0x36c3ce46158842) (w 0xc4405882d88d37 0xe6c1cc8d4885b3 0x2a0c33e8d968fbb 0x2ac447487390ea)) (q (w 0x19cc697c889181b 0x7f41374d8d8cea 0x36467b4d978406 0x36ae0ac814a9b47) (w 0x16743ed81d11a81 0x14bc2948aea9b5b 0x1c3c00281ca9b5f 0x17343d487ab0e32))) (q (q (w 0x220a002c59703da 0x1ea652487fb02fa 0x23f2524c21f16f5 0x17d26d8c90b0902) (w 0x151c5a74db38416 0x36de03388fc9b6b 0x31422c8c3cb0b21 0x167c5d34c518792)) (q (w 0x28be0398a2e974f 0x349266ec33119b9 0xf1c46b47a98f52 0x2d161e48b4491af) (w 0x1fb2038c0711b1d 0xf243ef47ed8022 0x1c261d187088fbf 0x2f5a692caa30eb5)))))) (q (q (q (q (q (w 0xf043be4bd795c6 0x1f462cd87d08efb 0x1c923cdcb2f0f35 0x5d417247258336) (w 0x363e21885f085cb 0x355a3f6c1c30fd9 0x5ec64e4d5785a6 0x1636007858c993b)) (q (w 0x194269dc9211a75 0x4826dcc8b90ce2 0x1b144954dbb8016 0x36fe11c89ee9b7b) (w 0x15d2677c42f19dd 0x120c40d4dc194f2 0xca46a04dc39306 0x10844674dc5865e))) (q (q (w 0x372622484309b8f 0x2cda6e5c5a11b1d 0x373e3ca8dcd9556 0x17726e8c5fd0bc9) (w 0x220a6e9c5b9184e 0x36c0d14dd58d9a 0x376611085f29baf 0x68260acc150b99)) (q (w 0x33da6edcd1703b2 0x25ca6eec0d701ba 0x1e726efc80f090a 0xb0c1884de180f2) (w 0x378e36388908587 0x187a6f2c0d5103d 0x33da6f3c5f3089a 0x443d04de98022)))) (q (q (q (w 0x34e6149828d1a72 0x26e400680110fa9 0x37b6210851e9bd7 0x48a6f7c4210bd1) (w 0xa403f4df1815e 0x37d605780e49be7 0x37de5da8a970d55 0x37e61c483871a81)) (q (w 0x2b960de822315c9 0x1f6a6fdc2cf1a99 0x1d6a6fecdb903aa 0x15745a7475b896e) (w 0x37162ce8dc49bff 0x16740068011034d 0x380e16087ec9c03 0x223a702c0110341))) (q (q (w 0x10a45a74e07897e 0x47c6bc8b209c13 0x3364091836a9af3 0x176c20a85ea9c17) (w 0x17ae10f8d42882b 0x30fa706c1dd0b1d 0x30fe1e583c707a6 0x3642707c4bf1781)) (q (w 0x45c2954dcf9b9e 0x2cdc5838b3a9c23 0xdac1c98e02960f 0x1ac1384e1386da) (w 0xd9608983649c2b 0x1d9270bc02f1885 0x1ac3ce4e199912 0x3876071869a9c37))))) (q (q (q (q (w 0x1f6c70fc3f70b79 0x388e014879c9c43 0x38966f382470be5 0x2222713c1db0621) (w 0x1b1c0ea8e2993ca 0x38ae1c483871a92 0x160e28d85830d55 0xc42716c6751111)) (q (w 0xe1c6a4832f1c56 0x19cc4484e2b8712 0x38c644786c71c5f 0x335a715ce2b059e) (w 0x47c5bc4e338526 0x38de33e88889c6b 0x2ac4454e3990ea 0x1b1c5414e3b911e))) (q (q (w 0x35647004e2b9c56 0xcdc7004e3d9aaa 0xe441b44e3f865a 0x32066408b949c83) (w 0x208a681c0df1a05 0x20e400688390022 0x390e40486529073 0x26b4008800d0fad)) (q (w 0x391e10c8cd89c8b 0x3926008800d0345 0xccc1978e011b71 0x4400688ac9c97) (w 0x3dc42d4e4d92ee 0x39460a686af1c9f 0xd5c10880f710c9 0x39443818a9306aa)))) (q (q (q (w 0x25cc21089849ca7 0x393e0838e4e9cab 0x395e1e483c509d9 0x2f0272cc42116e1) (w 0x396e00783e309b2 0x22d272ec67d1385 0x211a72fc011001a 0x2142730c0fd020e)) (q (w 0x5944074e6381f2 0x28f43574e6582c2 0x266472f4e6784b2 0x2abe55782589cbf) (w 0x26a4008800d0f41 0x34de0088d369cd3 0x11920e4c1c914d1 0x399a53fc25914fe))) (q (q (w 0x105c4ee4e6b80b2 0x104c4ee440f881e 0x33b4329440b8816 0xf8c46b84e11c1e) (w 0x2d2c5978b39081e 0x1d42736c4bf0a52 0x3572737cd9100ce 0x1a645ca4d5d843a)) (q (w 0x1a643294e719bf6 0xa401787969ce7 0x39de01481549ceb 0xeb273cc27f075d) (w 0x389273dc31902c6 0x346a317c5f30c5e 0x33b468d4e7d85a2 0x16ac0f685cc9cff)))))))) (q (q (q (q (q (q (q (w 0x32c06981a29d03 0x3a1603389729d07 0x2ed2743c06714d1 0x16456d4e898f0e) (w 0x278449f4e8b84fa 0x7fc15649e1966a 0x3a3e2fe8d9c9d1b 0x25404882010559)) (q (w 0x20ec0b188888403 0xf241ea8bd69d23 0x14ec6fb4e938796 0xb3c3294df78706) (w 0x3a5e0378cb09d2b 0x14725a8c1bd16a1 0x91c04a4e9991c6 0x73c1374247849a))) (q (q (w 0x41c02c814c839f 0x3a6e1088e6a849b 0x1d8a6edc0d71bb5 0xc945f84e9d8a7a) (w 0x25561bf89549d3f 0x18ac31384871b7d 0x31062438c409b7f 0x1d923e9cc890fa5)) (q (w 0x2d22750c53f0a7a 0x31446214b498cae 0x3a966fd8b6d1d47 0x3a725d2c4f31749) (w 0x1cac12b4e9d8a7e 0x3a9e31d82d88e57 0x196632c86611ad1 0x72a330c1dd1799)))) (q (q (q (w 0x6e12b82590036 0x2f3608982c706d1 0x122431284070af1 0x16e46cb8dd29ad3) (w 0x1a3e34785729d53 0x43c6264eab9d3a 0x14f42408b30989b 0x33b2598c5350a7e)) (q (w 0x8146cb8311005a 0x29ac0ed85bf1ba6 0x2cec6b48b309d5b 0x2aac5748a79166e) (w 0xebc3a787530eaa 0x1c6400d4b318bfa 0x1314590401b8db6 0x3abe0368af08e33))) (q (q (w 0x182a0aac06f02a9 0x14d42bb460b888e 0x3ace2178cba9d63 0xf9a75ac6df1d41) (w 0x30223b5c6df0ed6 0x310424487631d3a 0x30263f487c10c4a 0x302431185c91d55)) (q (w 0x295c0d745c98fd2 0x2bbc53c87e90b92 0x9dc2fe8e8f0f6e 0x188e23b8bc48b93) (w 0x9ba604c0791611 0x2f12620c02903b2 0x1a346e04eab885e 0x37063558af50fe2))))) (q (q (q (q (w 0x37043438685183d 0x40e08186d08d0b 0x2d1a60fc1d11b49 0xa246904b4788ee) (w 0x2aac56385829a43 0x369602a826e8b07 0x3ac26e0c7931b21 0x1b9c0a54eb18916)) (q (w 0xdf407b83570e8a 0x41c29a8c309d6f 0x38662438e189d73 0x3aee1d6830106ad) (w 0x1cfc12b830506a9 0xc0c395430593fa 0xc143a68a530602 0x3fc081430586ee))) (q (q (w 0x2e605c82d481ff 0x18a431384030b99 0x962081c2310472 0x41c2c1472b947a) (w 0x3af60838aa50a6a 0x179a75fc4211755 0x8442fe871d1662 0x9fc1d7874d15de)) (q (w 0x1284253471d86ee 0x129e10883548943 0xd641aa809f17d9 0x2fb602580949663) (w 0x76c1888d8b19d9 0x3b0e4fa8a0a9d83 0x3b1e1d78ec58e9a 0x189a309c2050c25)))) (q (q (q (w 0xbd41884ec98d16 0x19c3574ecb85de 0x32de16e8cb69d9b 0x2caa600c2d11801) (w 0x73416c4b2b8842 0x14d45b4824c9d9f 0x229e45382be849b 0x3b464ed85351325)) (q (w 0x3b4e1c7839311e5 0x1d442bc4ed583a2 0x3b661f285bc9daf 0xda41b6823d0741) (w 0x53c51e825c847b 0x3b6e2c18702947b 0x2276ec07904dd 0x71412a8edf84de))) (q (q (w 0x229a12ac27300aa 0x360204fc19d013e 0x14d435548a780f2 0x3b8602c8a709b03) (w 0x216230bc6170be9 0x87c70a4ee38706 0x185e10e86169c2b 0x3b82772c07904e1)) (q (w 0x120440a4ee184fa 0x16f2405cd611016 0x18c6524d618bae 0x14d424189709dcf) (w 0x9b2774c5750af2 0x21d2775c219051e 0x316c4134db79b6e 0xc744154c5b9616)))))) (q (q (q (q (q (w 0x71476c431d9616 0x3bbe033814e9ddb 0x48a724c1c31c91 0xaa43f64ef18022) (w 0x2b8c4da4ef38546 0x34de4da8d369deb 0xc425d1c27f1745 0x2d6c6c84ef78342)) (q (w 0x2e7a77dcba31df3 0x34d277ecd9116b6 0x2bec6c84eff84fe 0x10845c34f018902) (w 0x206c29a880c9e07 0x367e6cf88929e0b 0x3c1e433838313a9 0x3c2643380f9131d))) (q (q (w 0x3644785ca7b1471 0x1fb4724836c9e1b 0x3c463858cde9e1f 0xd6216cc1d505b1) (w 0x1d543a283af04a6 0x213c33b886a9e27 0x1aac22186089e2b 0xdfc04f44438d4e)) (q (w 0xf2c1e285b68c13 0x3c6657486269e2f 0x29da151c2a317d9 0x2c0914bed8a6a) (w 0xeb451c8f069e37 0x3c7e00581269e3b 0x4fa790c10711e9 0x30c09f4f23809a)))) (q (q (q (w 0x4544564f258a9e 0x3ca60d28ef69e4f 0x3a1a586cb0d1399 0x19cc4bf4f2b8606) (w 0x3cbe1e28cf89e5b 0x3aea798c3cb001e 0x1c0c4fa8a930e9a 0x1b6437e810c9d77)) (q (w 0x5f43fc410d8142 0x21444646d982ea 0x34ba37ec5c110e6 0x146a439c67d0cf6) (w 0x271a20fc51d083e 0xb241b44d2f8a6a 0x3cd600987a09e67 0x3cde1c9838f1a91))) (q (q (w 0x3ce64bd85fd12f9 0x1f22061c0c301e5 0x1efa79dc00d0022 0x27ba79ec00d0022) (w 0x27be46289af12c2 0x3cfe4e785351319 0x9261cf8249027d 0xd6a7a0c15f10a5)) (q (w 0x14dc287435b8422 0x3d1654b86a69e87 0x1e8a7a3c23b1c91 0x23cc00680110cf6) (w 0x3d2633d887491e7 0x19ec6454f4b911e 0x322c72e890c9917 0x3d3607b814c9cbb))))) (q (q (q (q (w 0x57c788cf110f19 0x3e44384f4f9e86 0x57c72848718842 0x25c4440885b00ce) (w 0x19dc6f54e519236 0x337619d833f19ba 0x3d464c9867711fd 0x3d4e0af81690ff1)) (q (w 0x27227aaccdf1ca1 0x224a7abc9270422 0x276a7acc92d0d5e 0x224a7adc9110cee) (w 0x2d7237ec88b0dfa 0x33843fd4f119e22 0x19c43b4ce19ea6 0x19e44df4f539232))) (q (q (w 0x3d7e0af8b809ebb 0x20627b0c87310e9 0x3d964008f638cee 0x37627aacf5510a1) (w 0x19dc4954f678b42 0xf1c0d84f6991ea 0x3db63f48b369ed7 0x24fa126c1690499)) (q (w 0x20aa7b7c83f02f6 0x207a7b8c16b02ca 0x274a7b9c16b02f6 0x20ea7bac90b0cee) (w 0x22c27bbc8270cfa 0x20727bcc011001a 0x211a7bdc16502be 0x3dee7bd881f02de)))) (q (q (q (w 0x260279ec9b11e79 0x24aa7bec83109ee 0x3de27bfc993020e 0x13dc4954f799312) (w 0x206427b87f69f03 0x15d42bb8f7d0906 0x324c1208c0a9f07 0x211427b89da8483)) (q (w 0x21dc7a98f549f0b 0x3e067c088289eab 0x260a7c3c54110d5 0x370a7c4c8590a82) (w 0x370e2bc85750a6a 0x3e2e7c185351f09 0x370a7c3cf8713b5 0x12045034dc39f16))) (q (q (w 0x15c42ba85771efa 0x5a40bc881e940f 0x1fec0b287f69f17 0x3ce44c14f8d9f16) (w 0xc261848dd29f1f 0x25e269bc6731a6d 0x1ab27c8c9810cea 0x3127c9c9831e72)) (q (w 0x3e5609e814309c6 0x3e5e29a8b691415 0xee27ccc6c71bd5 0x222a7cdc18d053e) (w 0xc4405581c519fa 0x33f612882c51772 0x3e761cd83991ef1 0x3e7e48c8f9712e1))))))) (q (q (q (q (q (q (w 0x3e8668f880b1dad 0x2f9255dc7ed1575 0xc3c6794be58712 0x281a7d1c58b1ba6) (w 0x3d4297814b0dc6 0x38c6764fa58a4e 0x3e967d2852c9f4f 0x3a4c7d4c0db1ded)) (q (w 0x38c0d24fab81c6 0x303c5eb4fad85a2 0x3a4c7d68faa9f5f 0x137c3ba4fab8d8e) (w 0x194a7d6c89707b2 0x3eb67d68fb18616 0x34927d9c4bf1d26 0x3ed644b83dd09c2))) (q (q (w 0x3ece1998fa31f65 0x12fc7d98fb51f61 0x3ec67d583330d96 0x38c06d8f6b1f49) (w 0x3ec436584bf0d8e 0x2ee27b5c16501ce 0x136c44b4fb199da 0x194c16881b2912f)) (q (w 0x3ec41948e01112e 0x1b1c7d188cb1d26 0x1b2c2178a29178e 0x69c4744897897e) (w 0x38c1f88be901b6 0x383c6768cf29f47 0x3ec63ed8bd7181e 0x225c3638e931f46)))) (q (q (q (w 0x225e25f8ae30d96 0x69a26dc4db0ce1 0x2f1c46584db1cfa 0x3ec425f842f1452) (w 0x6e43638e931f46 0x1b2c25f8ae3112e 0x394226dc2511ed6 0x1e7c3858f551416)) (q (w 0x34ec29a8b70912f 0x281a728cf7911a6 0x225e2b88aeb112e 0x393472284211ca1) (w 0x35947744e459ef2 0x3e0c6e18f05132a 0x41c27b8b8c9cfb 0x34ec7cc8b8d8a6a))) (q (q (w 0x3ba60b28f7911a6 0x234c69d8b8d1bd5 0x26525c6c1651ef2 0x1fb47254f559eb2) (w 0x77c0d04f598652 0x162c7c1cdd31ed7 0x130c3638e930d96 0x347c3a88e7c9f63)) (q (w 0x260c7be8f9e9cfb 0xe6c1cc8e449f3f 0x3e7c74382730772 0xc440e28e7d031a) (w 0x39143268f829c8b 0x225c2618e931f62 0x59426d86cb0d8e 0x183c0a34f8381ce))))) (q (q (q (q (w 0x13ac73e85bd0096 0x2e342618e931ed6 0x3e0c19483b7076a 0x136c07384af112e) (w 0xede36386cb02ca 0x19542c58e45112d 0x3dae1cd8f9a9c8b 0x1b1c36588971cfa)) (q (w 0xb1473ec7ed112f 0x2b8c36386cb1c8a 0x3e0e06d81b29c8b 0x6927cdc0e31d26) (w 0x3e6c7ac4f9f85a2 0x39c1db8ae31c8a 0xede363816509b6 0x391649186751255))) (q (q (w 0x59407388971dd1 0x12bc5718e7c912f 0x9445dc82c5112e 0xedc0b284db01ce) (w 0x3a4c07181b2912f 0x136c25784c3171a 0x3eb444b83290d8e 0x1b1c74983b7112e)) (q (w 0x193427585be876f 0x38c06d81b089b7 0xedc3638e93112f 0x24b40838994876f) (w 0x16f46cd8be8971b 0xfc477b830f09b6 0x2ee226dc0db01c6 0x1b1c74984db034a)))) (q (q (q (w 0x94407180db0d96 0x6cc72543b7876e 0xca418580e301b6 0xedc73ec3331d26) (w 0x3ba602a8750876f 0x1b1c7498897076d 0x3bde1ee8510876f 0x1fae0dc8dfd0fd5)) (q (w 0x69a6fec3291c95 0x385c3638ea501b6 0x2f961678be51bfa 0x37f606d80e3034d) (w 0x2f9457286c71b72 0x9441db8be5859e 0x3ae423b8a98876f 0x68453b88b1078e))) (q (q (w 0x34dc6f54e4b913e 0x19cc33a89c29a6f 0x3e6e33988189387 0x273a7d6c67313a1) (w 0x3cb27d8c92d0422 0x39427d6cfad0902 0x10741e381b50366 0x3eb41f88a9916c2)) (q (w 0x16f2728c57908ee 0x11cc58b860f1c96 0x1540338f2d07e2 0x392e3cf870b029e) (w 0x1f5472584f71ca1 0x183c2394e4b82ca 0x26041f88c770c1f 0x2c3451e805500ce)))))) (q (q (q (q (q (w 0x3eb42bc4e5184a2 0x53c0338f2c9f5b 0x3eb67d6879f0e16 0x343c4748c5117d1) (w 0x3ece6e985a507e2 0x39447d984f71f59 0x392c2c88dd3038a 0x19e44e24e4b82ca)) (q (w 0x392c4e1c9c313ae 0x1b2c1db80db01c6 0xedc4e149c58d8e 0x6e416c4e4b8d8e) (w 0x394636389c285b3 0xedc4e2832f05b2 0x3cb67968980938b 0x30fc6fe81a11ba5))) (q (q (w 0x3e927d6c0db01c6 0x31440d08123078e 0x34dc1c48f6b06d2 0x16445728dd3061e) (w 0x36c07182511f5a 0x37f46e94ae59f42 0x16da572cae5061a 0x1b1c5724d378b3e)) (q (w 0x5941db89c50d96 0x37f47d94ae581ce 0x1b2c3638ae51f43 0x19cc4e94ae59c96) (w 0x3e9633c89c09c97 0x3eb64bc867912fd 0x3ed61c5818d0771 0x270c0ea8ad9112d)))) (q (q (q (w 0x225e1db86c715ca 0x2b963c984831acd 0x2a2c3bb8c230a55 0x14d47c387071aca) (w 0xd44737814f0a5e 0x38c24080671f0a 0x39c36389d31efa 0x225c27b89c502ca)) (q (w 0x1b1c7d049c58d96 0xedc72886cb138a 0xc444b58fa6938b 0x308e19781d50d8e) (w 0x39426b3c679138d 0x225c27b89c51846 0x3470243b7876e 0x41c4b848978386))) (q (q (w 0x53c0a580671ea6 0x28ce1e38a32938b 0x502611c3f1167a 0x38c3ea418d831a) (w 0xede36083b69c0b 0x29642c482771895 0x17f47478b3b14ae 0x19d43398d8d1116)) (q (w 0x2ba455586c71122 0x1e4c3cc879515de 0x1b2c44684810af2 0x21dc449888510de) (w 0x2cea13bc3b710fe 0xee41398cfd146a 0x1aa251ac7dd1a92 0x2ba43f480850d06))))) (q (q (q (q (w 0xdbc25387430e7e 0xa943f583b90562 0x2ac44585fd146a 0x1b2c44684811126) (w 0x22247b586c71122 0x21dc36388910cea 0xc246a64743876e 0x2cec52c85c88613)) (q (w 0x161c6ce8aef0f82 0x17f43a1832f0612 0x21bc43d80ab1116 0x19d44448481110a) (w 0x1b2c44686c71122 0x1d0e1db889310ee 0x1d0c3f5c673111d 0x3e2c3fd86c71122))) (q (q (w 0x39c13b81571ef6 0x378a13bc3b710fe 0x9de1db827709ee 0x36fa3a1c4bf1f45) (w 0x12242e4865f0d06 0x296459b86a714ae 0x29e43e087e90ae6 0x17f46ce87b715de)) (q (w 0x75418684da8cbf 0x367c32f85871a0a 0x21f443d88870e86 0x2244449888510de) (w 0x1fac055888b111a 0x1b1c365889109ee 0x38b41db887704ee 0x1b041db86c71122)))) (q (q (q (w 0x136e05781a284ef 0x385c715836906ce 0x9dc718887d059e 0x1b1c4f2465f876e) (w 0x223c6fe8e708e87 0xccc44882770ce6 0x9de36083b70cbe 0x210a1dbca3308e9)) (q (w 0x1f5232fc8410ce6 0x35432f49e5822a 0x197e13b8fab0d8e 0x21a2519c6731bd5) (w 0x19cc4204a358ce6 0x96c2d884669897 0x1f343e087311586 0x33f62178c7a8b63))) (q (q (w 0x2cea6dfc6751351 0x172400d4de38916 0x1f043f48a5914ae 0x3a3c3dc8aef0e62) (w 0x162c41e82110bfa 0xbfc2d283090b0e 0x210c4168821106e 0xca441c82290666)) (q (w 0x20fc4148845065e 0x9dc32f83310d96 0xcc41998843141e 0x210c62582770cbe) (w 0x9dc32f83310666 0xa045b342298d82 0x2e04505885a8613 0x9dc36388428653)))))))))) (q (q (q (q (q (q (w 0x32406887d48b93 0xc422e4c6c70b92 0x2f94420465f9f4e 0x172411482510ce6) (w 0x3a4c0d0427784ee 0x19cc3d148219886 0x75410185b8905b 0x344410882c906f)) (q (w 0x9dc34083310192 0x17e2114c2290b92 0x297412c42778346 0x17264308f3a8663) (w 0x6261c581890771 0x219a114c6c10451 0x263a410c7f90916 0x19d44e3482d966e))) (q (q (w 0x8a607082289073 0x186c30c8453048d 0x262c33a8992848f 0x283e33a89cc8c33) (w 0x3d6252bc67510c5 0xcbc1998e930366 0x1ec6f043338fb2 0x278612889e094b3)) (q (w 0x340a52ec1531c45 0x167c7364b67819e 0x2f361c78bcc97cb 0x34e21a0c34119b9) (w 0x2c450c4c4b9352 0x32061608c809433 0x39fa66ec0e11c39 0x165c60a4d398016)))) (q (q (q (w 0x1c7e0cd871e982b 0x390a32cc19f0cb1 0x16643054de185a6 0x38b60b38ee08c17) (w 0x21c2718c1671d15 0x2cbc641487182b6 0x390e0af8eb69907 0xaca081c1ab0205)) (q (w 0x162c32742b3833a 0x29760578a5c9ca3 0x196269cc0131a71 0x5d411946598b36) (w 0x39b62fe899c8467 0x268273fc3c90c9d 0x397a745c9a30ce6 0x5645c04e8f8732))) (q (q (w 0x296e2428a5a9d6f 0x2ac2770c24b1bcd 0xb340d24ab1839a 0x3d660ed8dd29e77) (w 0x30fe10f8c3f1a85 0x3df60ed8ad91d81 0x2f4a7c5c15910b9 0x3c127d0c3c507aa)) (q (w 0x82c1ac4fa38916 0x3b3e0dc8ece9f4f 0x31dc68281fd1f65 0x296e1408a5a9f57) (w 0x3ece1be80f706ad 0x2f5a60bcc1707c5 0x40e54fb79152 0x6743768a510e36))))) (q (q (q (q (w 0x16542cc8d9c8003 0x8c416f81e90002 0x291c1ad835904ba 0x2a4c3d9872d0422) (w 0x608387030e0e 0xf141e3807d08e9 0x2a3c6ca419d801e 0x72e07e85371b22)) (q (w 0x38c0f4c0db113d 0xd6e07e8d9485bf 0x1bb603380011d99 0x3a2a38dc6731345) (w 0x367600486cd0452 0x3ca2745cdfd1d49 0x25440718ea581b6 0x39f400482290d9a))) (q (q (w 0x39226cec6c11b3a 0xf247d04e7d8432 0x19d46f54fa187a2 0xa4c14682c51896) (w 0x312c0718fa89897 0x367436089c31d26 0x3ac437186ae9897 0x36746208f9e9f73)) (q (w 0x1b044e18e931896 0x312c6ce8c411f52 0x312e36089c31d26 0x3ca27cfc6751cd1) (w 0x76c56c83110162 0x312e0718c4b1b3a 0xcca6f3c1a31bcd 0x36c4e18c4b0d82)))) (q (q (q (w 0x312c1da8d9d1b16 0x36c6c583329f53 0x371410d85910d82 0x3d641da81db04d2) (w 0x312c1978d9d1f52 0x3dcc43c432f8d96 0x3bfc12e43339ee2 0x5f46b743b584ae)) (q (w 0x5ec4144c4b9a9e 0x37ec7944d4f9226 0x36026cece93034e 0x35aa6e2c5351832) (w 0x2d6467b4eff8902 0x3eee0878cea9f53 0xda4105836f0e51 0x43c3e44fbd86da))) (q (q (w 0x1d5c51c4fbf8232 0x2d4e5a9862a9f83 0x2d4c3cf868b1f81 0x28e27e0c27f0af2) (w 0x1a343158fc38dca 0x21e27e2c27f0d12 0x1a2c3154f419e82 0x3544114fc78762)) (q (w 0x19d406d87a09f93 0x87c166836c9f97 0x3f3e0d1836c9f9b 0x6c40da80e7069d) (w 0x3e847e4cfc91e52 0x5d40b588469f43 0x5ac43f4f419e82 0x15542944fd19266)))))) (q (q (q (q (w 0x24ec0b588889fa7 0x1e727ebc6751fab 0x32727ecc8a302d6 0x16ac5404fdb86ea) (w 0x36c3ea4a818b52 0x30c27efcfcb1fbb 0x19d44c54fe18902 0x17e41e381a49fc7)) (q (w 0x3f367e6821f06da 0x3f9649d86791281 0x14d47f3c3770d09 0x6943068db89fd3) (w 0x3fae0d381a3036a 0x3fb614b81cd04d1 0x19d449d8fe7138d 0x2a8c13b4fef9c8a))) (q (q (w 0x3fbc697898a84ef 0x5ec3fb4d2f8cea 0x365443f4ff182fa 0x22a42b24ff39116) (w 0x214c0b988049feb 0x5ac49c41738db2 0xddc75e46d9910e 0x37ec70b4ff79526)) (q (w 0x30260ec8c089ff3 0x39f27fdc58108e5 0x39f6137827103fe 0x3d9e2ce81bf1ecd) (w 0x1f8a7d4c07b1f51 0xb3461447e385a2 0xf141e3846c9853 0x28e413f8a669ffb)))) (q (q (q (w 0x23a669b88e894cf 0x237467481a71a09 0x130459048dd87e2 0x34de13f86269643) (w 0x21fc42c8fb31231 0x3ffe25b8a9c9f67 0xb62800c4b917d1 0xf1c70442d98c26)) (q (w 0x1ec610587b08c27 0x38261e3842b169d 0xf8a801c73311b9 0x140c28089b912d6) (w 0x401e2818e56a00b 0x23c25f9c5fd17e5 0x232a804ca990896 0x402e4548bd7168a))) (w 0x349252dc05d14b5 0x36e2806c3dd0976 0x403e0d381a5036a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,297137347494770285183347638311),(4,1425454),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(13,411078048925814595148352666896638757109794),(15,15532473782929018912775),(18,109962371203209),(21,127008760782983),(34,827043686533867342118183862342),(52,819708462857895969),(56,932325396946477086),(66,111225787599529900205940815),(71,53199119357155448965939336),(79,282270278373146871828672757766),(82,15532527832722422530067),(84,8117414157133615882380),(85,1094503917570736158),(92,950361788171845811),(97,65289853400915678606860424),(127,117570471193471488694116358),(129,111234457600773039487164461),(134,1683603422718953213516427619811334),(150,212523165492200682788326650029407069528578917757329434),(151,500184299868538469886584078382),(162,1058466322915647630),(163,70427603630808318149271692),(170,788217906391629969),(185,864776900026572833),(193,1094498417932353582),(194,133597307232307),(196,7121285486749087408281),(198,66498041368780108440174737),(206,932352336927637648),(208,106663836270726),(209,106664104706182),(210,106664641577094),(211,15234908294),(215,14905419600110310195234),(216,106663970488454),(217,106664238923910),(218,106664775794822),(225,107214464712872),(228,31131869213123432084135950),(229,279806791223248854758038175773),(231,792729753027199111),(240,819750800968704134),(241,623996742240588306150480822446),(242,8486322025257252274310),(244,102266863403066),(253,124807925784691),(256,4868293345967603203088656224075916),(259,76171292834334579537576138),(265,10994520702001000833034),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(272,102266259734699),(273,128654538801323),(274,128655344107691),(275,128655344124075),(276,106115153797167),(281,4612122915974116999197),(286,76169411027718040785748122),(287,1013423729169260689),(288,1094503917571096749),(291,76171182140358783877128334),(292,41875144472763757057525538908229812372),(294,309514329630174494103362068497),(298,3288653839),(305,100067437764751),(307,788223404620783751),(315,71032730821593108833255558),(325,2271877479334687806636249575604240),(337,72845455256526777952116878),(345,2028404386284037923462673126735878),(347,136355885326525),(350,11289920813158069854226),(351,11289920815357093109778),(353,828762948898177171),(362,837769598330101906),(363,1089971177462849682),(364,8929264587446643253417),(367,12483747898),(370,4612122915974116933661),(371,114859759342597481028821024),(373,517249969341432039186687935647780430217282),(377,133605831172277),(386,37781330205429361757511722),(388,34155991763778151293124625),(398,1116998270905163831),(403,2434136757675242939008448914014232),(404,10552519480646496944159),(407,16644579511),(408,14508844018487257410519054),(409,864778000075071521),(416,106115288629401),(419,1116998273120780461),(420,1116998273120780440),(422,34156139382775536758947882),(429,104576031414278396255363101),(434,6936818042713054355603),(474,747778050492341194612722188326),(475,8412692695292820635790),(486,1040455772629557383),(487,14794739153262386675778),(499,1468229558448218118),(508,1035941177416278150),(517,133605361328329),(519,133606300934345),(520,62871485144761566481203340),(522,8855486620551492485288),(527,57491443542417847953778846112267059206),(529,127007620407462),(530,7343049349592778218679346689310730),(531,8965991421517195591814),(536,119860593524939),(537,128656686547147),(538,128657491853515),(539,128657491869899),(544,1504253408134668358),(545,517249969260297448407461202620828797698114),(546,6715317473095985897526),(550,129207784546474),(586,72846193301955953345216706),(587,8412670175645416308881),(588,1085491219147604166),(592,8892357580805304238225),(595,11585037196439035723823),(600,309514329630174497402702397472),(602,1522279351851835410),(606,1121529911972421813),(611,1089990970819895442),(617,12215115830),(621,106664104779910),(636,2434178864865468816020628893401122),(646,8412728726838417309849),(647,104576031414278396255133725),(652,240188176272891670371462545434),(673,2515266406971510306941989988876316),(683,9335079445721964413122),(685,990912328437964954),(692,1135030266232520860),(693,12987016787981636993041),(701,2535581007247682056356713288040480),(705,1032515441575152628765896966170),(708,194621209362531),(710,68613440138143526198296711),(711,16242229475),(712,16242262243),(728,111527207249060129654824974),(740,810742502202245148),(741,13577348635934797078569),(742,13282196222757367775272),(749,1080992019110232232),(750,1117024664621220008),(757,8670843516337842946223),(771,4237577169922119083631047376055497164277121058),(772,20771499792261859285553263124611678214),(773,307042076882487431396084695084),(774,1139543212648317098),(775,74962256302714915336290446),(776,5829855740962542395422),(777,8412728727938801459403),(778,9298212923638247186507),(779,1058458625931436205),(780,136354878668890),(781,1135039063399415980),(782,1135037413930401964),(783,1135039063399170220),(785,113813010571345),(791,1135036313881682090),(805,1139545412208287850),(812,37783396502000237560561704),(815,106664977424550),(816,1040455772629491847),(817,13724918087124272185396),(821,139104530219221),(824,1135043461982617780),(831,1751966233396035638),(834,37783396411922745173442592),(839,7708187196958688130282974519984208),(840,1020099166546597742856454406176),(841,133605830647955),(842,136905506963669),(845,100615918239774),(855,10551947470165694996494),(859,100617260679225),(872,14351864145614343323654),(873,1860046026913366058),(874,14499438098204019736582),(875,297135835857880420980431011864),(876,1031429878388105249),(877,14315123789751604543522),(878,1271288134118283426971757827006145081196797986),(879,15089733908562725388294),(880,15089887040847405711394),(881,2892063),(882,3023169),(883,3514655),(884,3547451),(885,34156139261156903793066016),(886,18943669410329915909079727572120764447),(887,3481873),(888,3547409),(889,1121523315372507302),(891,3449113),(892,3514649),(893,3547417),(894,7464550726654371997607293113458718),(895,3416349),(896,3023135),(900,8265118726203019632697),(901,3547423),(902,14794739135668052885538),(903,14499591248083033849922),(904,1801505829297111094),(905,1765477032278147126),(906,1819520227806593078),(907,940907276197746886020248076348),(908,1094495670428459155),(909,136354475171936),(910,20771479611373918284407259527203119136),(911,247605539200129040543652315146),(912,3219755),(913,454634856505781752285016908601761049657410),(914,163425616307353245215308726278),(915,3350827),(916,19647258394225192691040270),(917,1292559484488859662),(918,3481903),(920,3547439),(921,13960339591),(922,3186995),(924,3383607),(925,3547447),(926,614054529363309102598229131288),(927,3383611),(928,9298167940976341516444),(929,106113476124702),(931,3121467),(932,3350845),(933,9798991939),(936,194065950040078),(939,3547457),(940,3187043),(941,70730278001253669131616450),(942,1837534626316075062),(943,14647165200672710262850),(944,3187015),(945,14942313105852063088706),(946,15052993570294320398402),(947,3219811),(949,252561531298705554139634548742),(950,34156139261164601313984526),(951,3219787),(953,10551893412126692425745),(954,8486475166888452751554),(955,3481935),(956,3514703),(958,34458075586179676921987090),(961,113808983597131),(962,37782916774058281973399612),(963,2842911),(965,3514715),(967,1085496717980950733),(968,9798991973),(971,1058448728514674830),(973,8412701700842472407194),(974,86871217586206),(976,126453636186214),(977,133050705952882),(980,1008911880251637793),(984,1860080661596823626),(985,3416427),(986,32342381650910976496230442),(989,11142297321521979711530),(990,1094478076094898330),(991,131951194325104),(995,127006881423399),(996,85771705958428),(999,8006323821136413188122),(1000,297140974714950986839901093940),(1001,112736502093620529255030818),(1002,136349240836216),(1003,128652659441770),(1004,15369126022),(1005,15705358563),(1006,7121294485151041167390),(1007,127007754608819),(1008,16644882614),(1009,133605830877331),(1010,102266997989522),(1011,37783211994004011390222362),(1013,133051511152670),(1014,1026919683100868776),(1018,96718234826095207838384153),(1022,1053945129088696474),(1023,24181431311140196295327758),(1028,1053958323832209555),(1029,1080977169931051089),(1040,8855139796093801996316),(1041,83572682702872),(1042,73450729886136926427529384),(1046,940906973449409311594649436220),(1051,1040455771018895529),(1052,138553901154425),(1061,109411771653769707727052827),(1062,1094495670428213395),(1080,34156102417216046910119953),(1081,129203219914782),(1098,1058459725644046478),(1099,1026919682631073959),(1101,100065357119542),(1103,102264380375098),(1105,105562915258432),(1107,1040445325188653191),(1108,133605831188693),(1110,113259496652878),(1112,119856566419546),(1114,123155101302880),(1116,133605831123122),(1117,309519165923766794971811274812),(1119,23879015370781403396653070),(1121,87971601694747),(1123,8634058125577939419334),(1125,9298240006267967611082),(1127,4612172457219889520669),(1129,1135006073687965820),(1131,1026942225639629000),(1132,1121529913650503881),(1134,1040450275071508614),(1137,1562782060006162458),(1138,1094495119531794579),(1139,1058460275534569670),(1140,9150666051479267909830),(1141,8892357580805304344770),(1142,1589806406348177440),(1144,8634116677870720508108),(1145,8929251052458102587560),(1194,123617277192009961460531234),(1224,1058470721632542810),(1249,16644980966),(1250,708167596529302829295919693855),(1262,133605361385670),(1263,8264925050529462878257),(1264,1080969473349263407),(1265,12322934001327489499206),(1266,9150571435200397492344),(1267,1026942225639678146),(1268,8855473062466563088465),(1269,8855148803293056737310),(1270,16309330098),(1271,594245071879327059109264850984),(1272,1026940025743884441),(1273,11142049619144025038865),(1274,3383583),(1275,2629919),(1276,176473763995674),(1277,16980426934),(1278,3383599),(1279,9150621011629736509529),(1280,69518842983037269615321177),(1281,2974017),(1282,1292568831210160160),(1283,871584749913088801011032358944),(1284,103366643630123),(1285,1288079525166710815),(1286,708176663915671796788658708545),(1287,136355146186855),(1288,1292568830941724704),(1289,8264979067335235330075),(1290,136354878718048),(1291,129758143275051),(1292,12617998483),(1293,73450877590707101048078537),(1294,851282596369686674),(1295,126458870571104),(1296,1094503917638443206),(1297,86441775180659589822799886),(1298,12986944725439260139551),(1299,131953610063975),(1300,1058466873409683663),(1301,74962256293719262832951494),(1302,133605428519114),(1303,932325396946477102),(1304,1026940026280878283),(1305,1116991675178483827),(1306,133051376934940),(1307,1094478076094898346),(1308,11806425149669892284448),(1309,37782916796570231252451357),(1310,1734183115005916078094),(1311,16175120566),(1312,8670739917045080899614),(1313,12987016787981636935697),(1314,126456723087424),(1315,11142315338119512449038),(1316,1103511113872875695),(1317,1044962120431952007),(1318,1094481374629748870),(1319,1013423728900579470),(1320,282280554095039643588122443794),(1321,11806479192865622130736),(1322,837771247731761298),(1323,126454307168284),(1324,932341339932188702),(1325,37783101309046414865981457),(1326,10403045406),(1327,1288082821822488590),(1328,1080959577744744497),(1329,19647258443765338347929626),(1330,7490080713748104462364),(1331,34154552733070276633559054),(1332,1771099121151472033806),(1333,1044962122311065775),(1334,1139547611231568050),(1335,176473763995662),(1336,2398346971950310744078),(1337,3121505),(1338,1139513522008596634),(1339,138548264091772),(1340,3514721),(1341,2892097),(1342,1445708812874547232),(1343,24181431311148993462222862),(1344,31738103154494604124217358),(1345,136351656951838),(1346,1292586425543950368),(1347,3121473),(1348,29319845722916825407553568),(1349,707150362641645626),(1350,3383643),(1351,2892123),(1352,2842939),(1353,3416379),(1354,2580767),(1355,3121499),(1356,127007553347786),(1357,123705662341150),(1358,8412728724089973891266),(1359,878304192523108507),(1360,7822338331541016559750),(1361,14765744323),(1362,1414228693312036890),(1363,136353267761230),(1364,9335079443522806939842),(1365,3416445),(1366,14315123807345938333762),(1367,1589797059895312398),(1368,8670811988390934077609),(1369,1062978718233223343),(1370,136352328237120),(1371,136354475016247),(1372,136354475720800),(1373,626472924476817994559859818664),(1374,1094504467595583658),(1375,19647258394225192422604814),(1376,1040432131049119886),(1377,3383631),(1378,2892111),(1379,3416411),(1380,114363102470286),(1381,2744607),(1382,1085494517078286505),(1383,2398346976348357255194),(1384,1044962120432017583),(1385,1040432130981970062),(1386,1134992872366907451),(1387,37782289463144991978422303),(1388,15503745190),(1389,2398328957551801262094),(1390,7711175920355106873370),(1391,66196252509633430609363084),(1392,8265123215508995563547),(1393,16309330130),(1394,13023838208638473871374),(1395,72543814295617704243101838),(1396,3481969),(1397,1135030266030686301),(1398,129206173802669),(1399,3383659),(1400,1040445877024571527),(1401,94905289007684416478355482),(1402,37783211921949166198521888),(1403,8486484158686758821927),(1404,3121515),(1405,1589832797848731696),(1406,102816753819802),(1407,1094477526070542490),(1408,2028404384168011861222355525255174),(1409,9298275992726473170974),(1410,102816283836477),(1411,37783101309053563100954672),(1412,1053944579131490446),(1413,1116976274834137143),(1414,9150639005139001606187),(1415,73450582456301174026977334),(1416,6863008486290155315225),(1417,990912328639144095),(1418,1094477525197996179),(1419,1058466322848465038),(1420,123155973816416),(1421,96218408665131),(1422,1116999922856960055),(1423,76472970792326687528386754),(1424,120960977428627),(1425,3481963),(1426,103915594293390),(1427,96218677321870),(1428,11585073225236054728730),(1429,109411771653779054783848495),(1430,9298023808193931911324),(1431,14698438810),(1432,52174511276858908223245567086349860904),(1433,8523269556600267137170),(1434,1080943079768596527),(1435,14020088508102268911676),(1436,133605361270938),(1437,13577366650333239574576),(1438,127007486197902),(1439,8412728729038447247554),(1440,1058469622188753101),(1441,7084252354570109820987),(1442,1026942225236975816),(1443,932356185285451857),(1444,133605830336563),(1445,120410617782426),(1446,8855301946026721869968),(1447,1026944424662892738),(1448,1116998273120706712),(1449,34155991763778153507848224),(1450,990912329109029063),(1451,309519165813032273038830600224),(1452,113812541137055),(1453,3023201),(1454,104576695564619044209549341),(1455,34156139369260888915304480),(1456,1058466322915647686),(1457,1013430326775750810),(1458,6715263390866586460175),(1459,1302552),(1460,1292586425544015904),(1461,3579082729846030458906),(1462,1094498968359362743),(1463,76171182131347190535807180),(1464,3394610777814538125343),(1465,11806479192865420607517),(1466,34155733486843123370377230),(1467,13356005721448725102666),(1468,873795096478564498),(1469,134702725243050),(1470,1292586425275514912),(1471,29319698112917294823981070),(1472,1288061931168718877),(1473,8412665670396320243912),(1474,515043509127709532471063355532),(1475,12765709902292852490266),(1476,1013413832088191132),(1477,1562802403186245664),(1478,9298140900131283918875),(1479,1139539913509396685),(1480,986402131606118542),(1481,62870046267194771252543623),(1482,1099011914909311159),(1483,1589814654229102662),(1484,29319698112943136233275424),(1485,1094495120471482569),(1486,3579064711049474465818),(1487,13577312604388730871887),(1488,118761350357193),(1489,111225344855148633803726895),(1490,12987052816778052313120),(1491,1080992019110232231),(1492,1873550777474809888),(1493,12765561280205473407007),(1494,1121529913046130869),(1495,13577366650333239771216),(1496,34155991687204313848217632),(1497,8006585039263870746655),(1498,12765709898993713274909),(1499,544757697290793403921059741836),(1500,8486331036855090659496),(1501,1562802403186180128),(1502,12765628834750780817487),(1503,126456051925046),(1504,14497235079),(1505,1855536378965327952),(1506,114363102478471),(1507,13893189767),(1508,100957333674368742474727496),(1509,34156139369260889183813712),(1510,102816485187731),(1511,240188176272891670370858786847),(1512,9150593986187708924087),(1513,74961665912330613857763511),(1514,1932097572630626384),(1515,9298276039463033012434),(1516,1121529911972372658),(1517,98832305488410670100766730),(1518,29319845686895725909377038),(1519,240188175867049786649616834577),(1520,9335079443521531822237),(1521,69521536622056530020729026),(1522,133606300934298),(1523,869297544366366874),(1524,127008090243279),(1525,1558361475721683018),(1526,9297816612368999489627),(1527,55497337877413208415240027529328263234),(1528,11806353092076122865689),(1529,15385147571206445949020),(1530,14020088509751939129436),(1531,14496194631),(1532,1022603758613384357447966777418),(1533,1089998118048170185),(1534,1094507216374653129),(1535,136904701657289),(1536,1094498968963309715),(1537,1630397080600928354),(1538,1117024664621359281),(1539,623996742166823858302160109778),(1540,8634008573885799587975),(1541,1094504467595583690),(1542,1058472916629209118),(1543,133605831155925),(1544,12765561280206010277917),(1545,716158662750642318),(1546,297137347494716228791800496162),(1547,69823878770936528233922754),(1548,1715924790516842528),(1549,37783211944482009621430304),(1550,1445708812874612768),(1551,1121523315976298665),(1552,70124486732194071539032209),(1553,8523422702080093708430),(1554,2974049),(1555,127008761258150),(1556,76473192009125538680750227),(1557,1135043461982617789),(1558,601710194387062244390360170690),(1559,8929066404872709161106),(1560,3579082725447983947802),(1561,8965991420966298927238),(1562,1139544311555645621),(1563,127558852821063),(1564,1414228699687387195),(1565,777500098112323837167787278395),(1566,96718677800186443045756969),(1567,76171182131326297667141807),(1568,100617126535303),(1569,1094477526137757862),(1570,614091710584585833374241325254),(1571,68916926165314924583600285),(1572,8412710713539151020189),(1573,58034896418080613427060769),(1574,932347937874485393),(1575,8560329705972183711912),(1576,1728679),(1577,1085496717980852429),(1578,1121521666105114818),(1579,11806479192865622130720),(1580,990912328638898323),(1581,1116992773347090489),(1582,11806479192865622065184),(1583,14020088509201847689301),(1584,8929070911221921120426),(1585,309519165923712737481087778833),(1586,127006881423459),(1587,1950108670390173727),(1588,1589820700200534047),(1589,279803768724232377448005894175),(1590,309519165554827403299379216415),(1591,100953275877079429279244362),(1592,874050953899138724460071870538),(1593,13355969693751284949066),(1594,57128644878783260614418486),(1595,127558852821199),(1596,1058466323519676623),(1597,1058470170803519662),(1598,136353335009462),(1599,1121530463204868153),(1600,8966135536155247419546),(1601,8412701696994047139994),(1602,14020088512500852293692),(1603,8265136760399987286172),(1604,123616834470152191827386402),(1605,15436529779),(1606,9150404803109803728950),(1607,1058448728716075162),(1608,309514329630138468605683433504),(1609,1094503917571096746),(1610,869290946491195534),(1611,70730204169238078947467406),(1612,123707272953910),(1613,136901411995702),(1614,4464548965583463874585),(1615,123615100291544634567647238),(1616,117269494144196338226946082),(1617,71032915212461105579409543),(1618,122407096840658888262115334),(1619,8412728729037172129949),(1620,11806208973589042167833),(1621,122105197422654854925770786),(1622,102816485294234),(1623,792729752825897095),(1624,1085463728873414798),(1625,1058449279075868826),(1626,1094503917571219669),(1627,282280555164973319511150526504),(1628,896312544523829383),(1629,120960977551507),(1630,136901412388918),(1631,1044962122311000233),(1632,12214255646),(1633,936862535235526815),(1634,8634058125027915120782),(1635,1589821252104241226),(1636,29319845736440270149992480),(1637,1094478076094881962),(1638,6899902026121131114550),(1639,8670987648019868377263),(1640,8264961087019103297561),(1641,1094478076094660755),(1642,1121529913046163637),(1643,1040428282691272873),(1644,103366643761299),(1645,100065961099318),(1646,1499166),(1647,10551947455322220896270),(1648,711654512695975969),(1649,114363102011527),(1650,1360178899908419598),(1651,120410617757843),(1652,118760544944295),(1653,7158183480144327598234),(1654,13020586118),(1655,71032804604059206437519502),(1656,8966135548799832473746),(1657,133605831172274),(1658,8966135553747634798738),(1659,873794544776364166),(1660,8523413684433464967302),(1661,8043465016613079097377),(1662,8670987648569691291822),(1663,67707557569739948162424879),(1664,127008760971399),(1665,10671554584),(1666,127008761307302),(1667,13893132430),(1668,8523422699330777702594),(1669,8523413689381267292294),(1670,136904230830144),(1671,15369625702),(1672,1630414672719790122),(1673,127558852665510),(1674,76171182131347188388020378),(1675,873799495061913759),(1676,8486511180284925698087),(1677,134156727500947),(1678,9335174031210079281335),(1679,927828394320977935),(1680,13577312602188029632529),(1681,8264843975289668640829),(1682,8634067138824709456076),(1683,134156727894235),(1684,7600896314770914394139),(1685,8855274911783164182555),(1686,12987070831177165439005),(1687,5111781307900984768501763357286432),(1688,12322934001327489499150),(1689,7600923311624432263215),(1690,7600923336362504347663),(1691,13577312604388730609711),(1692,16376553619),(1693,837768498281513018),(1694,986391134678106271),(1695,873795096478367878),(1696,8412526042313250930856),(1697,7158183480145401471146),(1698,7158183480145401471149),(1699,465521978694990563564387024926),(1700,810742502202261534),(1701,864790096045736000),(1702,9298276039463032791218),(1703,7084387477404552478753),(1704,7084391984856363483200),(1705,1094503917571063974),(1706,102816753819818),(1707,1099011912359174291),(1708,101716571013289),(1709,127008760971335),(1710,1139539913509134509),(1711,842269349196808334),(1712,1121523314097201318),(1713,1135026963334570077),(1714,9150566928848098377817),(1715,138553901154419),(1716,111234162421339913628229664),(1717,12322906976431257542726),(1718,12322906976431257542670),(1719,788217355763310608),(1720,1053962723422486682),(1721,13020520607),(1722,1058470170803527855),(1723,1135028616763613340),(1724,990912327162749075),(1725,986399381686542483),(1726,8633787863964255625246),(1727,7969939295830436675730),(1728,14020088509750865256508),(1729,1040455770549117063),(1730,792729753027223687),(1731,463043982848657011876903919646),(1732,8412728724089973784721),(1733,11812593799),(1734,129203220455454),(1735,8707921672962785788108),(1736,12987016787981905813536),(1737,13577348635934797389872),(1738,12765628834750780792858),(1739,128104850071694),(1740,990912328639144093),(1741,1117024664621359272),(1742,76171477315259724014436486),(1743,9298140884736309698590),(1744,1094503917571219657),(1745,873794545648779398),(1746,96768768655375),(1747,614090803558139179633424580776),(1748,5030631863957386563715866889134251),(1749,1288046537804562457),(1750,70730536080009972552138919),(1751,9298167934925336166493),(1752,8855364996965891448886),(1753,129758144315435),(1754,8412728729038447386818),(1755,7600878300365559554063),(1756,9298276039463032750258),(1757,837756402579759239),(1758,123707541356602),(1759,15436914809),(1760,15200626076827052007456),(1761,7140032177226189380179673486155808),(1762,37783211944481459865616416),(1763,37782916841612276182507549),(1764,119860794867915),(1765,8671001163217602461900),(1766,15385147569556775731260),(1767,309519165923789313519502458912),(1768,13356005721448725102634),(1769,9150666051479267508390),(1770,106113476067358),(1771,106664910217350),(1772,8707921672960638042284),(1773,873799495061987487),(1774,873798944769171598),(1775,8265069165717538734161),(1776,9003105611335123452051),(1777,111225787599529899735777297),(1778,100615917387800),(1779,623994324019996171123087786118),(1780,564559297458000805908477755526),(1781,1116991675178483832),(1782,12765628834200420999194),(1783,13355924648408021327914),(1784,119857371906203),(1785,113260302041231),(1786,819742004003143814),(1787,37783211917454912755327005),(1788,68915893012529460567990440),(1789,76171477315281164759933111),(1790,1859767),(1791,8412728729038312980637),(1792,124806650757288),(1793,8412557571359201657000),(1794,136351723962488),(1795,986404327475003422),(1796,8670996659068152176843),(1797,8043627195683057156252),(1798,1089995916138832007),(1799,133605361385607),(1800,990912328102273181),(1801,68915671624569631903293594),(1802,8670811983992216232071),(1803,1094477526137757831),(1804,153824247165813226898073070772647151149090),(1805,6457072074813548388382),(1806,12282216478),(1807,127558852329607),(1808,1053969871388590215),(1809,86871217659934),(1810,9298240006267967250602),(1811,1040432681274720431),(1812,136354878177310),(1813,869298644481982494),(1814,292766964282286097),(1815,136350045986846),(1816,292764765259030545),(1817,1040437628540108969),(1818,66195846802871445708161179),(1819,126454440845342),(1820,126456052301854),(1821,1040418382992457758),(1822,8375664084311025746090),(1823,1121521114201645228),(1824,1139513522210095258),(1825,4612122900030191558685),(1826,136354878406714),(1827,846779546028318867),(1828,1026919682631098536),(1829,136355548913776),(1830,927840490828922958),(1831,981870484633411611),(1832,1099011915513651410),(1833,38884340828257813667862648739894386702),(1834,8265123242997524987979),(1835,1769667),(1836,32342160285471893740584991),(1837,8412710711890152063111),(1838,16242229430),(1839,1008905284121591904),(1840,711654509138894875),(1841,6862891406993494630427),(1842,1008885483583037465),(1843,225322920576877649162462814222),(1844,1035926881885814886),(1845,225322920576877649162462814225),(1846,8634085101539662078048),(1847,34155733486838173420224543),(1848,9298253512116429856951),(1849,1121529911972405426),(1850,129205167054983),(1851,87971601793159),(1852,11806425149670160719904),(1853,11806208974138932191257),(1854,68915671633582329186009230),(1855,134156727894211),(1856,1621361843598065703),(1857,13020520601),(1858,8265069139324829949967),(1859,2914801762269296590879),(1860,10588994098295986184221),(1861,1135043461848195255),(1862,8855301948225745174700),(1863,67706967192906584519057504),(1864,8486213926217247629345),(1865,138555110088899),(1866,1099011913835569335),(1867,1085463728873529489),(1868,27808651491857247890653210),(1869,264946673646399610962649014289),(1870,122408351372412926619615298),(1871,11806461196059701379097),(1872,123315045737123898500644930),(1873,1094490720478625975),(1874,106664977424518),(1875,6863017558368784269427),(1876,74962256293718159898493070),(1877,1058466322915647623),(1878,74962256293718161173700783),(1879,1040445877024596103),(1880,106390084321065885076029457),(1881,1058466873409659027),(1882,20771215915288153484462596383238602758),(1883,1288061931101593625),(1884,37782510941179011878092831),(1885,86742825904327642453377050),(1886,8458542304514273450104985848602655),(1887,104576031414278396255363103),(1888,8523269561548874842287),(1889,1860036677842763807),(1890,1445705512124678175),(1891,27505460743210812423012383),(1892,13577348635934797013040),(1893,103916131229862),(1894,86441553765684210439553055),(1895,8929061902373466005673),(1896,9298276025712023183453),(1897,6973711533059362496566),(1898,571985426794724513149929889846),(1899,3579064711049474465806),(1900,127558852329543),(1901,710651031360953757292124667930),(1902,932341891634348167),(1903,96768164479022),(1904,76171182140359338062487722),(1905,7600761188634916823101),(1906,932341341542989959),(1907,1002758937318736161087940681743),(1908,194073399132191),(1909,842269349196734606),(1910,127558851551271),(1911,1288072927291637791),(1912,564566551012904980684949651611),(1913,8892357563211104788625),(1914,15369650290),(1915,9150593986187239162008),(1916,13614206086488030568480),(1917,279807093454708262015361998880),(1918,34156139369260889183739936),(1919,100949475383920686996774982),(1920,34155991763780352463994912),(1921,104576695564622343550132250),(1922,9298140877039728304144),(1923,9298239962829606625341),(1924,8855419025868774957083),(1925,13023910258534722691104),(1926,279803768724178326555694850080),(1927,8412557569709464420506),(1928,309517351944682983435171766286),(1929,1059696320886729280101571313679),(1930,136351656935452),(1931,15571148995),(1932,1914091971288039472),(1933,981871590655615111),(1934,792357796324418850233786949664),(1935,981886983952621703),(1936,6863008500583537827867),(1937,66498483964537087903039633),(1938,66196547657538609962229900),(1939,8080601732130087682126),(1940,873799495061749894),(1941,23878388113937700028153887),(1942,136355683876942),(1943,8523413682784197525638),(1944,127006680727726),(1945,1094478076094881946),(1946,126456924520550),(1947,6973711525362110013470),(1948,8855491110951476633678),(1949,873801144329461894),(1950,1080962878159519856),(1951,9298212975316300472413),(1952,864778000343506977),(1953,104576031436796394391986205),(1954,1562817797959811164),(1955,1026919682966642856),(1956,100066162270238),(1957,133053122068510),(1958,10551803340134145040398),(1959,32342344752912628957028366),(1960,136354073067610),(1961,7600896314764337471503),(1962,708177872841491411418101317646),(1963,8855491099955487432747),(1964,74962256293718160435437736),(1965,138555109589116),(1966,128658296430698),(1967,1288082823701585949),(1968,129204831371294),(1969,136349105971216),(1970,136351656837136),(1971,129207985717422),(1972,136351925583930),(1973,869295894763380881),(1974,15200680128819680215100),(1975,8855301930079440609313),(1976,864774697848676383),(1977,711652310518341665),(1978,136355549462640),(1979,126456052252696),(1980,981883686357368922),(1981,711654513232846881),(1982,1040432681274704047),(1983,9150566947541339070491),(1984,9150422813660022513722),(1985,106664910233734),(1986,9298275989428407902297),(1987,9298275991627162722397),(1988,9298086840441269624910),(1989,8264843959342521901081),(1990,711652313672720417),(1991,9298240005716868702286),(1992,136354878570574),(1993,940910601039015841510602686524),(1994,465519862336850895076083253388),(1995,37782510941183409924603935),(1996,869293695673106552),(1997,136349106462736),(1998,8043649714780571410522),(1999,1035926881885814905),(2000,9150593972441866977414),(2001,76170370064718250629636177),(2002,131956831314032),(2003,1414224295265525786),(2004,932341340804628614),(2005,1117024664487215311),(2006,133056343687246),(2007,9298276039463033053394),(2008,9298212957725321977899),(2009,777488611213829415970521333810),(2010,7121285486749087408273),(2011,9298276039463033086162),(2012,2535581004225145997741678519263246),(2013,7158183480144327598237),(2014,463043377573595008880301309966),(2015,842260551895662620),(2016,299615645240530850851462701088),(2017,13614206068893428342816),(2018,36574175408367542557073440),(2019,911220587444230069240163860512),(2020,9150458864453045862534),(2021,126456119214201),(2022,71032730672954528108855430),(2023,7158178971596495143046),(2024,7600923336364719194145),(2025,1139531116342124698),(2026,8486367051903113371681),(2027,8486367051904388440097),(2028,7084261373318934568993),(2029,36573585126059735993524249),(2030,136351723864184),(2031,136354878382214),(2032,34155733486838172413583386),(2033,126458467917914),(2034,133056343572544),(2035,37783396411922745173434400),(2036,37783396411922195417620512),(2037,74962367019223547506737286),(2038,1085468127255675049),(2039,5111781307900025510752596957823008),(2040,684626314707607585),(2041,856725236946700783730016108570),(2042,76171292771278136769462476),(2043,1032515439619671655611617468447),(2044,76171477315281164759916679),(2045,1013429227063132302),(2046,13960339651),(2047,68917073739271363154796738),(2048,1094501717541298383),(2049,1040450275138724034),(2050,1013429227398725752),(2051,16711950531),(2052,8634116679520659046607),(2053,5111781311830805532666432163913928),(2054,8966171583096624423118),(2055,9298276039460884988038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577927,get4 s2577927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374a6f3c1b31bcd 0x2c1a808c1a10362 0x13046b850138512 0x379e0d38de6a02b) (w 0x25c80bc24500a5 0xe0c59b50198122 0x277472b8d08a037 0x2004690890aa03b)) (q (w 0x406c4964d2191fa 0x407e4288925124e 0x200a810c43508e9 0x4c67850238512) (w 0xd5a812c3cb0792 0x2b4062502781ea 0x114e22985f0a053 0x23da815cad30011))) (q (q (w 0x36544ca502d863a 0x2632817c9cf1306 0x40bc28d882d905a 0x1c32818caab158e) (w 0x8ac2cd877f03de 0x132c25a8c5d05ce 0x371a3bfc3ad0d56 0x24cc4a28dc78bfa)) (q (w 0x24fc4298935127a 0x211c6e3888ca067 0x371e440887f1116 0x1fe23bfc0a30efd) (w 0x146a81ac16702ba 0x282c3c39037820e 0x40ee1bb8c9ca073 0x267449e89cd107a)))) (q (q (q (w 0x40fe33e893aa07b 0x19dc4e6504191ee 0x40ec40f50439212 0x411644188791122) (w 0x3e3441a8e651105 0x242433e89be9ccb 0x3f467e88972a08f 0x41264ce816b1279)) (q (w 0x20ca825c16b1269 0x26144c989352076 0x41360678830a077 0x377c809504f8632) (w 0x267c4ce880f06ee 0x319c3f95013926e 0x24cc1bb8f9318cf 0x2cda828c87f12e2))) (q (q (w 0x220c1bb8bab152e 0x267c4c2899d1caa 0x412c4405053926e 0x4126824888aa097) (w 0x3dd282aca8d1b29 0x415e54687e9166e 0x41662108e611d31 0x214c415815910f1)) (q (w 0x416e0b1881c82b3 0x108407e837d1d31 0x417633e88f681fb 0x417e7bb817b2081) (w 0x2d9a67dccfb1269 0x12042bd506182f6 0x13e22bdc4b1127e 0x23144d784cb0c06))))) (q (q (q (q (w 0x2cdc6c086ad03de 0x132e1bb82e718ae 0x24fc59b85fd1095 0x108428b857b0996) (w 0x2a343cf87571b2a 0x1e54555879315de 0xddc41644cb8aea 0x2f543f8457b926a)) (q (w 0x263c2bd848117ab 0x260c7e89050a0c7 0x2eac7f48878a0a3 0x1e4c54684210996) (w 0x282c44550658aea 0x15d43cf870b20ca 0x12045ea8b36a0cb 0x2f561bb816b111a))) (q (q (w 0x12045d58a8f0ae5 0x10845ea893f10f2 0x15c483190652092 0x263c75f888c97ab) (w 0x10844258d94a093 0x33b2425caef151a 0x58c498506581be 0x115c454856ca0cf)) (q (w 0x4162834cc2d0b16 0xac476d50598422 0x19c0ae8e531d9a 0x398482c888b10ca) (w 0x27e473d4e5386ee 0x372e2ce8dca93f3 0x15922c1caa50b05 0x413276dc3d707b2)))) (q (q (q (w 0xddc3618981193a 0x1b2429789731266 0x17a40c28516993b 0x1cfc2108211094e) (w 0x1f5a0c2caef151a 0x5ec41e9059819a 0x1745728576a0d7 0x370c4d14ae58906)) (q (w 0x315c3aa8a790cee 0x33c07084d318b6 0x3a5c06f81a29b87 0x1b0c06c86c91b86) (w 0x315c0678c5a9b87 0x3a5e1bb81850e9a 0x38474b90592079 0x3642978dc30012))) (q (q (w 0x370e3618c9d0d92 0x370c4c286851325 0xddc36186c90a5e 0x20d40bb880e9b87) (w 0x37c67b4e979fe2 0x3640678e9700de 0x2d9c0bd88b49d2f 0x3a627f8c1571cee)) (q (w 0x19dc4e68b0d0842 0x334458503d86a2 0x3fc407a903d2076 0x370c74b80e109a6) (w 0x1b2406c852f06ee 0x2ad264ec6c3193a 0x32763618c9d01c2 0x36436180df1fd5)))))) (q (q (q (q (q (w 0x271a64ec6cb193a 0x3847ad4dc38cfa 0x3fc606f8a769d2f 0x327664e86c31d2d) (w 0x3a5e4b986851301 0x2cc281dc7871b29 0x40f63ab8c570dd2 0x3fd282cd04b1309)) (q (w 0x3fd6616858b08ae 0x13843748aa50ca5 0x1ab42b287f309b2 0x2a9629785fb08ae) (w 0x1d343a7873f0b05 0x1d344fa8ecc8b07 0x120c5428772a0db 0x220c7f48890a0df))) (q (q (w 0x41c60718fa09fd3 0x2732839ce591339 0x3a5c83986851cb2 0x2a0a74bc3771fd2) (w 0x3fa6297904501aa 0x2ae4822c0db20e1 0x14bc74b8fe902d6 0x3fa603380089d2f)) (q (w 0x1b0c74b90451569 0x41c47190369d2f 0x41d61bb8e2920e3 0x41d4522ca451285) (w 0x115c22585f50416 0x1dd425784d90aca 0x3b6c2978e971fea 0x3a5e36186c9193a)))) (q (q (q (w 0x24d48258fe71325 0x14bc3618e97130a 0x3eda74bcc9d0d92 0x19f447f4fb78b0e) (w 0x3a5e3658e96a0eb 0x276c7ad8ac11a5d 0x154004829d0d86 0x1e343858f551d9a)) (q (w 0x41bc40d8351205e 0x2654083894502d6 0x14bc4d289831126 0x19d436189da9583) (w 0x1b245608ff5138e 0x2b063658e97193a 0x327649983771f25 0x260433b80e111f9))) (q (q (w 0x36527aac87f1d2f 0x2b8c60b5077a0ae 0x15642ae8d08982f 0x12bc78a8ae309da) (w 0x10842fe88bb119e 0x2ad47ba83772086 0x3d540708d098a5e 0x12bc60b50799582)) (q (w 0x15642ae83771176 0x371c44688791116 0x2b042978f5520f2 0x138416d86709b8f) (w 0x28c257865314a2 0xd5c81b820f0562 0x1ba45468c3d06b2 0x19dc3f987e90eae))))) (q (q (q (q (w 0x24cc4c08c9d06ee 0x14bc4ba897d12f6 0x3ab2051c1070c76 0x14bc7298009034e) (w 0x154033902a987b 0x40c4105870302a2 0x157460b84af20e2 0x14bc1bb8c3d0ab2)) (q (w 0x38c08381491582 0x79c7ac415181b6 0xdec2c386590012 0x22ec2f18b2b0d4e) (w 0x2a342578b230fd2 0x17f46ca8c170f12 0x24f42ac855d0842 0x544819893f1286))) (q (q (w 0x371c08380a31a12 0x28e560852f0b4a 0x5461ab8b490d55 0x1fa40a883771489) (w 0x40dc3c68a8d0dd2 0x1f840708e29020e 0x1f6c4548bd7095e 0x315a051c52f0146)) (q (w 0x3544198163064a 0x1d5c7a880e11102 0x24d42bd89930fe6 0x28e560852f0146) (w 0x13b456183e51ad5 0x22ec59b84af0fd2 0x3dd482181518902 0x415c75f4b499572)))) (q (q (q (w 0x1b3a61eca832086 0x1b34051cac10146 0x371e1978aa69a13 0x7cc34788cd1829) (w 0x15cc3128b3b080e 0x212c3c987c10fd2 0xdec24085a50bfa 0x1f847ba904306f2)) (q (w 0x371c1978b491572 0x28c560852f1a12 0x2d241978f509693 0x10743c240a38146) (w 0x1a1c62b4b49895e 0x36343ab815d1bee 0x12bc60880e10f1a 0x1dd43f088631276))) (q (q (w 0x19d42978d7720d2 0x17ec5a44d098146 0x30b46038b49840e 0x26c449f89c106ee) (w 0x2d2460b4df78a5e 0x282a5a4c52f185a 0x1fcc38580d51d22 0x22f44ac89a70c0e)) (q (w 0x363408385831276 0x26a465380e107f6 0x37dc2978b490fc2 0x19d468485590aba) (w 0x36e2303cac10146 0x187c61381bd061e 0x329c6fbcc2d0b16 0xddc49c8ab51276))))))) (q (q (q (q (q (q (w 0x19d4684855d0c0e 0xca2303cac10146 0x1e34448870b02ba 0x1f842578c1101c2) (w 0x35dc834886b0eea 0x181c4a180a30a5e 0x1d143738a0a9823 0xac4421835702c6)) (q (w 0x1b9e083865301aa 0x58c684c0d51085 0x1e34729c70b1416 0x195c37384af206e) (w 0x1472373c52f06ee 0x1ba45468359142e 0x1b9c35587f30fd2 0x41c1bb852f0bf6))) (q (q (w 0x1ab472987f28dcf 0x1f8407088910dce 0x30442ac855d1692 0x14bc303894306ee) (w 0x3f52303c0a31582 0x19d44cd8d2f01c2 0x3642373c3510fc2 0x3fdc0b58a178f2a)) (q (w 0x250c3f080e11122 0x1b9c4d1898113a6 0x2b0429786071fea 0x1b9e36686078146) (w 0x3fd45a4c32f0fc1 0x181e05186070dce 0x30b446584570861 0x264c4c886751316)))) (q (q (q (w 0x28e56080a30c0e 0x1fa2303ce771bcd 0x28a373cb37030a 0x101c60a49918d8a) (w 0x34be5f8904c9823 0x34bc070904f09a5 0x1fcc3ab893312e6 0x11f43e84d2f993a)) (q (w 0x1084265851909a2 0x3dbc0668cf68a33 0x194c25785191896 0x180432b899f12c2) (w 0x1aac59b82b105c2 0x1fa400483570d5a 0x1e3454682110dd2 0x18ec2108d951d32))) (q (q (w 0xd643bf83568a33 0x1e7c3ca86e92062 0x1dfe6c88a731b22 0x23044e4899d20d6) (w 0x146631d85830a32 0x15dc729c47d0ef9 0x1d545468a790a2e 0x7bc27c4e918e9a)) (q (w 0x3a4462b8c5d05ce 0x180c21084cb09a2 0x13e635686ab0c02 0x180626484791ca5) (w 0x2a3453c85170aee 0x132c27c87e90fe2 0x33c7b744f98842 0x267c46289af09f2))))) (q (q (q (q (w 0x3842c38cf089f3 0x1fa42578aef16ee 0x108427c8b371176 0x13e606c83510c76) (w 0x244098d6f1825 0x20f2609c27f0512 0x304c648817b019e 0x13e44e4899d0902)) (q (w 0x36428c80f50212 0x24f40a8893689f3 0x13e669784f9127e 0x15cc04281f31821) (w 0x12043c987c11676 0x24f449b85fd1096 0xdec4508933127e 0x13e40f9c37706f2))) (q (q (w 0x282a1bcc6810b4a 0x3fdc0b5837b8e06 0x5460a8893f111a 0x41c0b585830efd) (w 0x23044e4893d1116 0xf9463245198c76 0x2ba46b585e3010a 0x1fa43f78ac315de)) (q (w 0x108459b85fd0902 0x5460a885188eff 0x7cc1bc905320a2 0x16944c885691fea) (w 0x28c3408ac10a5e 0x25e433e88fc86f3 0x23061bb90409143 0x36523f2c0b10fc9)))) (q (q (q (w 0x2042608c5fd1e8a 0x55c0bf8c910512 0x3d4471851a9827 0x24ec2408c130c0e) (w 0x19f4105899b1382 0x14bc27c84d30bea 0x36405186811582 0x15942258457095e)) (q (w 0x384450877509b2 0xde44c885691db6 0x13e61bc80e11182 0x21fc7e88ff706f5) (w 0x414a1bdc9731266 0xa1c81e415182a2 0x12046c88c910f3e 0x3541998c910506))) (q (q (w 0x221444188730902 0x82c8388f61111a 0x159422b844b0bea 0x5443ba84af09b2) (w 0x3b6c1bc863b0a5e 0x2b044c884f906f6 0x2cdc54b8d9482a3 0x2d146d990708c0f)) (q (w 0x181c28c8775095e 0x21e449b8107154a 0x14bc0a88939127e 0x13e41bd8edb06f2) (w 0x36420a8cac11322 0x2a343c980d51ee2 0x23dc3ba84af206e 0x21e449d89370cfa)))))) (q (q (q (q (q (w 0xdec0a88377127e 0xde44c88edb09f2 0x3af20a8cac10a5e 0xdee38183799526) (w 0x223227cc1651cdd 0x289c4e045199afa 0x230633e880090e7 0x54605186c702a1)) (q (w 0x412c06c80df1161 0x1fc453c8d9111c7 0x26444c28ff50af6 0x2b044c789710a5e) (w 0x36cc59849c182a2 0x315c2bd82870506 0x1d5c3748aab18ba 0x15dc3cf87950cfa))) (q (q (w 0x24d41bb898f130e 0x2a5e0148b92944f 0x159422b88e3144d 0x14bc3ba84d9168a) (w 0x27044c589890c76 0x26444c284811db6 0x2b040a8898f12e2 0x29da051c0a30d8e)) (q (w 0x2646071815181b6 0x28c4c886c51eb5 0x5ac5dd8baa9323 0x289e06c8ff09383) (w 0x273c21089c11126 0x26444d28ff50902 0x25144ca89830a5e 0x270656080a313aa)))) (q (q (q (w 0x271c33a86c513b5 0x2442552c0a31382 0x2e4e4e380e10cfa 0x12bc5c98bcf1125) (w 0x3b6c4d287750902 0x260c4ca852f154a 0x2b0405189d5128a 0x1b1c7ad49c19382)) (q (w 0x224c0b2884501aa 0x2fe43c98d91144e 0x26947fa89cf0842 0x27544ca852f1322) (w 0x270405189831582 0x19d436389da9323 0x27040518991138e 0x26460ae905a8147))) (q (q (w 0x414a4e0c57d0145 0x3f443424aa597aa 0x24cc1bb8973019e 0x41cc4414ac19302) (w 0x2f3e1bb86851727 0x2f3c06a80691571 0x35447b40698cee 0x2ea2034c67700d2)) (q (w 0x268c4488ff702d6 0x33c0348bcf9286 0x3fd42978ac109de 0x270476d84dd0a22) (w 0x412c34240698146 0x24d44c28377019e 0x14bc28880691326 0x270405184dd1db6))))) (q (q (q (q (w 0x32740bd8c1880d3 0x2b064b989331062 0x26725eace6d133d 0x3dba373c99f0dce) (w 0x18ec26581851eda 0x9fc0bd8c909827 0x272441e8481127a 0x7cc373c6e71826)) (q (w 0x306683189849827 0x181c0bf806f1185 0x230e4cf9013133a 0x3196265877f1edd) (w 0x1d5c49e831917e1 0x20f424085730f3e 0x134c4618c651392 0x7cc609800901c2))) (q (q (w 0x1b0c5608aa51832 0x3fd403486810a16 0x13bc31d852f0b4a 0x1a64e080a30ad2) (w 0x21fc7e88ff71751 0x1374067851083e7 0x3f5c1a88fee9753 0x14bc5d48bcf143e)) (q (w 0x28c76d861909de 0x2b0230cc0691382 0x2a442534ac18d86 0x194425782b10a2e) (w 0x1fa435586570c9e 0x26741bb8421030a 0x230c0044185926e 0x61649b818506ee)))) (q (q (q (w 0x376a253c0e120bd 0x129c26590470d42 0x14bc1bb86e70012 0x142c34084ef0c76) (w 0x24f425384ca8dcf 0x18ec36181850dce 0x1f6c56086810ad2 0x270430c850b00d2)) (q (w 0x61629780a309de 0x2b040c286c31831 0x142c4e084ef0a5e 0x24ca0c2c0a30c32) (w 0x7ce4b9897103e6 0x2a92265cbbd1115 0x14bc0c281f30d86 0x18644e084ef0c76))) (q (q (w 0x38448041858146 0x2cc20f9c99b0cfa 0x8d46d983550602 0x2aac62b86ad03de) (w 0x1e542cd87570dd2 0x15d45448c1b0f3e 0x14bc25386e786ee 0x23da253c50b09de)) (q (w 0x129c49d867d01c2 0x18640c2863b03e6 0x159422b844b00d2 0x1a605184dd1382) (w 0x31040f9c0db1bcd 0x1b0c4cf827f0012 0x160c4808c5d04e6 0xddc083816313f2)))))))) (q (q (q (q (q (q (q (w 0x261449b8883106a 0x1b9a253c50b0a5e 0x14bc277844b08ae 0x24d450588788b07) (w 0x15d43cf870b0b06 0x61403484a70666 0x18ec29786190a16 0x13744e0856509de)) (q (w 0xcbc55c40698146 0x1a2253c6c7030b 0x1b2c03445839b8e 0x12044258bc28c33) (w 0x3dd48218c3d0bfa 0x33c19785830c32 0x129c76d84dd0a22 0x28c27789c100d2))) (q (q (w 0x1a41978f510a5e 0x18662fe8b2a8b07 0x160e03486c70b05 0x1b9e4b88481131d) (w 0x3fd4425c6c71691 0x1a64e080690b06 0x2dda2c1d0491391 0x41d44c548c38842)) (q (w 0x5ac5c58baa9513 0x2a4406788929523 0x25144c189cf0842 0x20e2552c995134a) (w 0x14444ed8aa51fea 0x137476d84ef0a5e 0x20e64e080690146 0xc6407484cd0969)))) (q (q (q (w 0x38436f89110f02 0x27545ba89e3003a 0x42428b88930d86 0x40bc210810b020e) (w 0x25b4468863b139e 0x1e7c37d89951306 0x15d43c98a8d1586 0x13bc285884502f6)) (q (w 0x31ac44944b58a5e 0x265436189d501c2 0x260c33e891102f6 0x271c297850b108a) (w 0x251441c84b51fea 0x1a44e080a3134a 0x1a41978f5a8147 0x1a605186c70146))) (q (q (w 0x28e4b8903910fd 0x1a225aca0f137d 0xd6c82144cd8d7e 0xd6e5468f511e2a) (w 0x2ae455a81751e29 0x6ec2cf8c4e8f03 0x3843f048398b3a 0x270635e8068937f)) (q (w 0x3c5482181cb1571 0x3f147e04a0f9eea 0x214c0e5893e954b 0x33c41941cb927a) (w 0x2cae6388d909583 0x3dd48218ab90842 0x2e2e29780e11693 0x32345dec6771085))))) (q (q (q (q (w 0x2fe43c98573019e 0x2ae4240842102f6 0x3847ba8ab52086 0x2e2e74b852f1716) (w 0x13345c580e11ea1 0x36c4564b8b9382 0x2f3e5538bc381c6 0x21944e68fdb1079)) (q (w 0x281c3c98a8d1b2a 0x283c5c981cb01aa 0x57444141cb9cc2 0x283e7a0893710ba) (w 0x72e50781cb179d 0x22044c78e4f1fc1 0x283c0e58971130a 0x2e2c266852f1382))) (q (q (w 0x33c405886548397 0x14bc5c98972979f 0x28e29780a29727 0x281a265d0370995) (w 0x132c546879301aa 0x12bc5c980a31692 0x1a42b18561182e 0x396425a40a38a5e)) (q (w 0x14bc0518f911c52 0x58c06a88348147 0x158655c89371106 0x2e4e541816b1569) (w 0x15862b0833301aa 0x38a4522816b1429 0x13342b080a2942b 0x28e4e081cb1716)))) (q (q (q (w 0x133405190451ea1 0x72e14e826e8147 0x159a266c6b51859 0x30b42c584570cd6) (w 0x159e1eb8c868ac3 0x2232266c4cd00d1 0x26e25c5c87f0902 0x38c7ef4c139b7e)) (q (w 0x133461ec7e11833 0x19f448040a38146 0x31065468dc0899b 0x28e03486bb0145) (w 0xfb4613802f19f1 0x2f6c5e44c658b16 0x35ac08581091a62 0x222c7f986750842))) (q (q (w 0x132c1e0889110de 0x1b0405144cb8902 0xd6c3c940a380d2 0xd6e3c08aa70aea) (w 0x13742b38bd11571 0xd6a5e8c0a30afa 0x13bc2978bd101aa 0x15f426e85670a22)) (q (w 0x3447ef435b8146 0x14441ad85610fc2 0x1374034857d0ace 0x58c376435b8146) (w 0x2b4400480e11106 0x2ae433b86751336 0x20d44b9863b133a 0x368450f4bd19346)))))) (q (q (q (q (q (w 0x27c420b840d17a2 0x26644d1893717c2 0xd6c2b1855f0146 0x66c2f44a1f80d2) (w 0x4243b386d50b12 0xef400e87690216 0x2bbc4f18bc91b2a 0x15cc3c98ac3151a)) (q (w 0x1694210848116ea 0x1f848218aa71eea 0x15d478580088213 0x3e440bd832515a2) (w 0x24cc4c0897d1062 0x3745488e288217 0x12d45228fdf0842 0x132c2c144b595a2))) (q (q (w 0x1c2c5618a8d1d9a 0x3dcc2ba879f0f26 0x34d2265c52f01c2 0x24fc2108b7501c2) (w 0x12d400484cb127a 0x105c20681090216 0x18ec297851107f6 0x23a2084c4dd09de)) (q (w 0x16745718c1309ca 0x2704051810913e2 0x1a41ad85630abe 0x368461e4109943e) (w 0x304a085c4dd0a22 0x42c4f885a1185a 0x158c2af80a30212 0x3d42084c06906b6)))) (q (q (q (w 0x3c344c5800915a2 0x33ec41983250cea 0x2f844f88417081a 0x264c49a8985131e) (w 0x158c084898912e2 0x14bc4e0835b0abe 0x22051c0a300d2 0x316c1d8410995a2)) (q (w 0x1a436080a28217 0x1592034c0690d76 0xf4c1ea8e93200e 0xf2c1e4864f0d62) (w 0x78a034c0690147 0x15a20f1cb95059e 0x161c461435b8d92 0x1fa42578aef17ae))) (q (q (w 0x249c1c1901f1176 0x249449688511226 0x406c78a44179232 0x2aac7ad90431eea) (w 0x2ad462d83ad0e9e 0x1f240b68822896b 0x207c0b688468997 0x36406f84ca8ac7)) (q (w 0x26442b144cb956a 0xe0c53b415982b2 0xdbc6758d511f7e 0x36407080df096a) (w 0x160e77189828ac7 0x17a678a83831eb5 0x3a2c2978ab5096a 0x14bc034835b082e))))) (q (q (q (q (w 0x56407084ca882f 0x15fc2b44417882e 0x3d6c83b9042896b 0x3e478a46d5954e) (w 0x2ad42f48a830daa 0x33c06a852f0bd3 0x2a0a20bc35b082e 0x1b5655a8f1502ba)) (q (w 0x249c4618af92035 0x249449688511226 0x158c6bf49919232 0x158c06785e88ac7) (w 0x1b5406784ca8ac7 0x264474a84b50ac6 0x13ec32985870162 0x105c26c84e11152))) (q (q (w 0x15a4034852f06b6 0x12d626c8be2882f 0x105c83480691c89 0x2bf45dc87e08997) (w 0x48c1b48b890372 0x130c46586170c9a 0x132c55986c90eea 0x12d42b684570896)) (q (w 0x105c6bb856920d2 0x105c83489bf0afa 0xc4c76044178ad2 0xebc1d68f5104e6) (w 0x15a46bb8e790306 0xe0c41687f30eae 0x14bc49a899510b6 0x2b044404183931e)))) (q (q (q (w 0x3f8a25ac15d02da 0x264c1ad84b50306 0x60e20b893510b6 0x264c0c190691fc5) (w 0x60e2b486cd082e 0x39e21adcdc31221 0x1b140c14417950e 0xdac44f41838ad2)) (q (w 0x108457244b58346 0x24401891d0997 0x12d22b1c919124a 0x144225ac0d901be) (w 0x15a676d84dd0d86 0x4c409c80690969 0x8643f644b58306 0x120c5ef456d8592))) (q (q (w 0x185e0588d7e8bd3 0x3da236ace8306d5 0x65c36a8991a08a 0x362c2138990937f) (w 0x4e403489bf053a 0x12d40c186c90262 0x1c2c4e249918d86 0x24747c085750f3e)) (q (w 0x1b542b149bf90ee 0x55c034852f032e 0x60c36481310272 0xb9c6504563896a) (w 0x1d643ab87e90762 0x16542c4878d151a 0x10843da8517033e 0x2a9c2578c5b2086))))))) (q (q (q (q (q (q (w 0x82c1678617156a 0x61c4df836b06d2 0x1a431d852f0ac6 0x4c409c81570b4a) (w 0x240c186c90d86 0x3d420cfc991096a 0x1b0c0cf891b0f7a 0x60c098813900d2)) (q (w 0x1b240778568833f 0x15d455c40ef833e 0x1ef43618f5a833f 0x4e409880ef125a) (w 0x432077c18300d2 0x145c6ca804300ae 0x1e4c5618a8d08ca 0x15e21084830aee))) (q (q (w 0x23d433b86c31255 0x33c43b410d85be 0x43225acd4f02d6 0x39dc807410d80d2) (w 0x158e08780d90d86 0x21ec43780570ff5 0x108482140579116 0x2a9c02b8f650bd2)) (q (w 0x15b41b445699572 0x14bc2b4456d86d6 0x3bc08685630252 0x3a2c03481830d92) (w 0x32ba2b4c6c3021a 0x44c69f459583ba 0xd7468d81a28dab 0x1a1472f475999ae)))) (q (q (q (w 0x1d644698deb1a96 0xe3c1b7852f056e 0x1b0c36a84270726 0x1b242b4829d0b2a) (w 0x397a4c8c183021a 0xadc3ac8d410db2 0x109c1c783930d86 0x1ea414e85950daa)) (q (w 0x3bc08685631322 0x3d42086c1830d92 0x246c36185639d16 0x204a086c10d00d2) (w 0x1b56837814d2076 0x24cc49e84cb1009 0x1d660708f688997 0x23d24c8d03b0299))) (q (q (w 0x1d644df867701aa 0x434004852f1256 0x1d6636180690d92 0x39dc4dfca4d0ff9) (w 0x12c11149c1821e 0x2640108a4c943f 0x138c2b28451012a 0xb247798a1f027a)) (q (w 0x1a141b7836906d6 0x19c821899101ea 0x15d2271c52f0012 0x1e4c28b84650c02) (w 0x1c1c4fa8ac70eee 0x26dc77786018e06 0x10844c8810109c6 0x2a9c54180672086))))) (q (q (q (q (w 0x2455c88390c76 0x1b2407785691382 0x14bc0c1810d0eb2 0x68a271cf5b156a) (w 0x15a651b87bd0226 0x4dc1c9822306d9 0x88e16780e30ad2 0x1d64086818309c6)) (q (w 0xdbc34244e38d86 0x264c7a880e30ad2 0x1b244c286c31236 0x14bc2718995126a) (w 0x2472271c18300d2 0x2ae225ac913096a 0x4344e047598d92 0x1d645c9818301de))) (q (q (w 0x138c03486c9096a 0x1b2427184b50446 0x1b0c0348183021a 0x3e82086c7e101df) (w 0x130c722810d1ff2 0x22a40348bd70d92 0x266a077c0ef0fb6 0x5ac82e410d899a)) (q (w 0x88e0868fd51c72 0x3eea077c6c301dd 0x3ba0c0c38b0302 0x172c32c40ef8d96) (w 0x2c8c3f488c30d4e 0xe043c48a8d15d2 0x17f421088bb0a2e 0x15746ff8c16896b)))) (q (q (q (w 0x1a3c04244cd8ab2 0x2bbc53c87c10fd2 0x138e24085fd0f6e 0x24742718fb71185) (w 0x24ac25a84af099a 0x24944968913124e 0x169429789211232 0x172e06f81a6899b)) (q (w 0x19663c48b231185 0x410c21085171eea 0x14bc2c38aa71eb6 0x33a4613468f895e) (w 0x27062be8ca707da 0x24e44d884b51371 0x2a9c7ad89c1135a 0x15f460b84af0d1e))) (q (q (w 0x15642d2852f1d16 0x44c0d344b58aba 0x1b3a49cc4270d1f 0x60c07784cd096a) (w 0xe9c59d44b580d2 0x2bbc53c87c11b22 0x1f021d3c4810f6e 0x84c59d804720aa)) (q (w 0x16243d387271912 0xdfc1d38b770bce 0x1dfc2fe84810702 0x244c493891d0842) (w 0x2464492891f125a 0x84e12885a5113a 0x1c7a266c0d90b95 0x179418a8283020a)))))) (q (q (q (q (q (w 0x2bbc1d683af0296 0x1fa40f387570e16 0xe4c7c98e010fe6 0x12f45e0893906de) (w 0x25ec4ba858704a2 0x79e4be89831e72 0x1a7c2eb82fd1c99 0xfdc52581330432)) (q (w 0x1c7e49c836906ce 0xdb43f4820b0da5 0x1c7c1b781371f26 0x21fc0f3864d0c8e) (w 0x25ec79c88fd1fa2 0x13342c389831266 0x14bc31d86c50426 0x230c57c8b3683cf))) (q (q (w 0x1b4e4d2899d133e 0x15404d8601029d 0x205414a826f034e 0x2cac4d7888d0bd2) (w 0x39f435146018c76 0x53c6c080550cae 0x1e7c3ca870b1556 0x273c44589c91b22)) (q (w 0x18062ce86010842 0xccc1a1803b01e5 0x380436986010f52 0xdbc09d83930272) (w 0x13b449c85b50b66 0x1b1429784bd1782 0x3802300c4cd0b0e 0x86434f85d705fa)))) (q (q (q (w 0xd9c1fb8a4b0266 0x191c326893906d2 0x175c71081a68267 0xe4c1b68e491666) (w 0x19340998137071e 0x79a099c59d0986 0x1b1410981330c02 0x292a0f3c52f0c76)) (q (w 0x191e0d3860187ee 0x1a5c34e865305a6 0x1b14109813303ce 0x310a0f3c52f0c76) (w 0x79c74a81db0d32 0x18ec36282130266 0x3ce42f241338a5e 0x15a0f3c98312f6))) (q (q (w 0x7446b046d58daa 0xfdc0ee85be8e3f 0x44c0d183668e4f 0x109e21387a7949a) (w 0x4dc1c98c1f1e1d 0x15941ef8727084e 0x84c09988a919aa 0x3bc034863b0a5e)) (q (w 0x4ce0c184b50d8a 0x9fc24083a7160d 0x249c48e80091186 0x2464492892d1226) (w 0x2f0450c81a68427 0x1b1409985870426 0x12d4297806901de 0x270660e87f49273))))) (q (q (q (q (w 0x25f447e883102f6 0x28e2522c9731266 0x267c38488c31406 0x2b064d2899d126e) (w 0x2b460d3811319a5 0x1ea468f86d51581 0x14bc07a81310122 0x230c44646d58252)) (q (w 0x3bbc571c8931116 0x1e7c3c9870b15de 0x3e540ab8ac10aea 0x8c0048a450daa) (w 0x2c071802901be 0x31544f3845915a2 0x12f449c84ef0a16 0x4cc2c382130b3a))) (q (q (w 0x3bc0c184b50d8a 0x20f236ac52f00d2 0xda249cc9c909f2 0x2aac1754ac18d1e) (w 0x3f443fa84f50e9e 0x25f447e8831148a 0x251c4c189331e72 0x220a568c97312ea)) (q (w 0x347c385814d00ae 0x146c048878d0f52 0x4a429780f50262 0x34c0118ad106d2) (w 0x1a0429780df0052 0x2f544d240578012 0x2b04071805695a3 0x159421c845108b2)))) (q (q (q (w 0x1b5425784d90c9a 0x4cc2c382130c76 0x3bc0c184b50d8a 0x3fca02bc52f00d2) (w 0x3f4221ccd951272 0x1fcc3ab8e7920c2 0x24cc4be88df1f26 0x3640d346d592e6)) (q (w 0x24e630b87fc91bf 0x84c49c84c3034d 0x24e6297858700d2 0x1ea468f8fbd0995) (w 0x3cc324803b13c2 0x237c49c83430d46 0x1b5436985d70012 0x14bc2c380690426))) (q (q (w 0x38fc0ea83108077 0x84c01d84cb859e 0xee29780690b0e 0x195c6f78c1b139d) (w 0x2bbc1b686530416 0xdbc52685750f26 0x24f473c89c88dab 0x1b542578cc90842)) (q (w 0xccc2ba879f0eae 0x1b4c1b7858711be 0xec277850b148a 0x4e409d813706de) (w 0xe3c70084cb0012 0x161c10980570726 0x1a407781830d8a 0xee09984b50a5e))))))))) (q (q (q (q (q (q (q (q (w 0xec1fb81d70b79 0xe3c1c98e010bae 0x14bc2c3821300ae 0x12d436280ef00d2) (w 0x2fe201dc1330306 0x3bec3e08d4f0a16 0x9fc24085fd1676 0x249c48e80090842)) (q (w 0x2464492892d1226 0x202c53e87f480af 0x33ac0bf883102ae 0x4e64be810f019e) (w 0x2cda0bfc1131159 0x109c02b4213882e 0x16fa20bc52f0d8a 0x105e20b83f719d2))) (q (q (w 0x3467485d70b75 0x4dc1c989bf07ee 0x15c66a83df082e 0x26fa20bc52f0d8a) (w 0x19c56d44cb8f4e 0x267c384888304fe 0x3bbc44646d3926e 0x20d40b186d28dab)) (q (w 0x10e2369c9371106 0x1b4c1998575151e 0x13bc52280f5021e 0x16ec73786fc8873) (w 0x28241da46fd838a 0x1c2c57486d50dfa 0x15d43cf87990e62 0x3e540ab80df0da6)))) (q (q (q (w 0x38c0048a450872 0x14bc265800b07ee 0x13bc66a84590d8a 0x75c2dd43b58a16) (w 0x26fc1fb800d0bae 0x105c1da81370726 0x15941ef805719aa 0x1b14099803b1152)) (q (w 0x60c034852f096a 0x158c48d403b81de 0x2e7c8258ef880af 0x16f42b685c1021e) (w 0x109c1fb81dd0e3e 0x161c60141339312 0x74460f8aef04d2 0x2c1c7bc87e904e6))) (q (q (w 0xdbc1c78393105a 0x12044c685fd0266 0x238c77d4133931e 0x1b144c2813311c2) (w 0x26344c785fd00ae 0x25c44ca891b126a 0x60c034852f0076 0x19dc4dc403b81de)) (q (w 0x1c9c261889e80af 0x2ddc2c388a917ae 0x24ac48e842109c6 0x2464492892d124e) (w 0xa46cb41338a5e 0xfdc0ee85bd0bba 0x1b34099838b084e 0x241148f688267))))) (q (q (q (q (w 0xe2c26543b5923a 0x1b3476d8133076a 0x60c01d806901de 0x2d240488f8c882f) (w 0xa422880d30046 0x14bc55c8edb1cb6 0x12d606985108873 0x4d421c84cb89ba)) (q (w 0x38c5538edb0262 0x132e2658bc08873 0x10e41b4864d1455 0x132c03483b50716) (w 0x15941ef8edb07ee 0xed40c084cb09b2 0x60c3668edb0266 0x105c03480ef0076))) (q (q (w 0xa4c1058d428267 0x38842c385dd0bca 0xe2c21381dd0e4e 0x23841148f508303) (w 0x3b6c4c284e30302 0x263c4c985fd0d9a 0x25c44ca891b131a 0x60c034852f0266)) (q (w 0x17a2099c03b01de 0x1b1c099418182d2 0x3fe43f0403b8076 0xec3ed8e45084e) (w 0x1f82099c0690306 0x4cc3ed82b7172a 0x4ce034803b1c8a 0x23d2114c33f0311)))) (q (q (q (w 0x16b446142938cfa 0x1e4c5618aef13c6 0x38443b816b1b22 0x108429789130526) (w 0x24b44938919124a 0x248c36286c7123a 0xed63628132856f 0x37c52680d91f9d)) (q (w 0x1ec41b54417821e 0x304435380f50fd2 0x193a21cc5fd0842 0x24da265c7db09ce) (w 0x1ea41158d91075e 0x39400b82670e4a 0x11c32a8b150fda 0x12bc1e080a10416))) (q (q (w 0x2bbc53c88bb0bce 0x1fc41b783930eae 0x10e407a87f30fd2 0x132c32b8c110d4e) (w 0x1f6c21088730bfa 0x142c823835b04a2 0x3f5200bc7db19aa 0x35ac31285770b52)) (q (w 0x120457487770f26 0x21cc3c48a8d0bfa 0x411c050c4210a2e 0x1dd41ad84af021a) (w 0xf7c76d8417002e 0x1f6c45485651142 0x4cc03482b7076a 0x14bc0c180ef0076)))))) (q (q (q (q (q (w 0x17f477d893a802f 0x21cc823905f0cfa 0x99e06784d306b6 0x15d44398bf30f29) (w 0x193c3ba865709de 0xd6c82380a1095e 0x1f6c08682670446 0x14bc45080170012)) (q (w 0x3bc01d83b51db6 0x15a409b8fce802f 0x3ca2050c2cf01c6 0x1f6c3f18e7101c6) (w 0x3bc09982b7002e 0x4cc363803b00d2 0x41d43f180a0802f 0x5c48d898b0306))) (q (q (w 0x5e01d87db00d2 0x5a01dcff51c89 0x3da43648e451bee 0x24840c1855d194e) (w 0x1a400b803b00d2 0x136426e87748077 0x43c06f8c3281df 0x2f043268cce8267)) (q (w 0x88e10f842706ce 0x193430b803f01e5 0xdb47008e3d0142 0x4ec1c98d15162a) (w 0x4cc1118137071e 0x372c5a783e30afe 0x60c2ac855d0d92 0x2aca01fc017043e)))) (q (q (q (w 0x3642050c4570896 0x3bc2b2413382d6 0xfc76d8ff50142 0x402a01fc03b002e) (w 0x1f842c5883918ca 0x3a2c00b803f0d92 0x3fd43f0413b8076 0x21d2111c0170276)) (q (w 0x23f448589010266 0x3bc6fe81e28267 0x88c00b8ff51db6 0xee01d803f0276) (w 0xa4c491403f8d8a 0x5c7fa80690277 0x172c2fb41e3807e 0x88e6b9810f162a))) (q (q (w 0x3c32133c067155d 0xcc2149c17b0632 0x19c0b58fbd01ea 0x21cc13f810d1ec2) (w 0x68c06f90411142 0x243ba84c30c9a 0x99c6c842b78416 0x1b4c13f8f731ec2)) (q (w 0x291411188732082 0x14bc15b84ef0a16 0x17c42fa820b0012 0x60c0f180a10d86) (w 0x159422584570076 0x3b6c00b8ff501de 0xee01d86c7007e 0x60e13f8f5304b1))))) (q (q (q (q (w 0x115c2f88dfd0075 0x3fd407785650896 0x5e01f8edb002e 0x1a47b4403b8d7e) (w 0x2b6a01fc0170d76 0x78e02d80ef8512 0x2d22111c6bd002d 0x2a9c7a887811752)) (q (w 0x88c01d85670a5e 0xade33b899284cf 0x2a0c6c88a8f1e85 0x2ae48218f751e2a) (w 0x99c5078aa7056e 0x88e01d852f0446 0x1e4c546850f1981 0x5d435e890b1b22))) (q (q (w 0x213c480890911ee 0x14bc11188ff11fa 0x158201dc03b002e 0x1fea111c0170d7e) (w 0x267a133c84702e2 0x1f8215bc86702ea 0x3c3201dc03b0446 0x274c448827f1e56)) (q (w 0x268c0b588908447 0x24040b588748663 0x4d404882ae876b 0x15b4138823b0262) (w 0x176420c80291b16 0x109c0ee86010846 0x19dc78689d28263 0x4d60678139063a)))) (q (q (q (w 0x4d433b82231301 0x2f840988009156e 0x157c1cb852f00ae 0x3f0209ac0170d7a) (w 0x4c45fc800909de 0x10845f084810f26 0x2424269890b0266 0x23f448789051202)) (q (w 0x14bc616813511fe 0xec2af803f072e 0x1f8400b86b50d7a 0xed433b83308263) (w 0xfc1cb81571f76 0x5c01d855f0262 0xee00b86c1156a 0xea01fce011575))) (q (q (w 0xb7c01dc0170d76 0x37f45ca406980d2 0xec00b80690d62 0x40d413340178146) (w 0x19dc33d89d68077 0x28e339890e80d3 0x2fea098c069121a 0x3212099cca71bfe)) (q (w 0x375a09ac3570e8e 0x9b4004413981c6 0x8ee1e58e7e8447 0x248a133c1611009) (w 0x2cba18ec86306fa 0x2b1c28d43b5953e 0x282c73144178e06 0x16c0a744198296))))))) (q (q (q (q (q (q (w 0x132e02c814e8873 0x237226cc4291531 0x1b1c03444e398aa 0x158613580088a1f) (w 0x27445d8827304fe 0x16442f785c10b9e 0x16f40b1831908ee 0x3d2c42084730b7e)) (q (w 0x34c014802f1282 0xfc4034850f01be 0x205a287c2ff1cba 0x330c0398f4b01de) (w 0xc644e8859119f2 0x1b0c215805502f6 0x26846118a311082 0x140c27e850b18aa))) (q (q (w 0xfc40348967136a 0x237428782ff1cba 0x143c17f8e5d12ce 0x10ac36389408857) (w 0xa446e442b80d2 0x2d4c3e3825a8a1f 0x223c03d88ef0502 0x1e7c398870b14be)) (q (w 0x274440b81791486 0x268424a88410922 0x140c27e850b18aa 0x1a44b389b509de) (w 0x15454c847707e2 0xbfc72e842b167a 0x259c2158b3d0a1e 0x2b6a0bcc2ff1cba)))) (q (q (q (w 0x9fc795842b84fe 0xa24538456380ce 0x34c3d1456580b6 0x152c09945678196) (w 0x13c427a87648267 0x36444aa843d0aff 0x1e4c2328e7b0af2 0x27d414387770e9a)) (q (w 0x12040a78adb0e0e 0x11042bf443d8632 0x39ec2bc8d9112aa 0x1106240874d0f26) (w 0x27c77582db11e5 0x52c18382b31252 0x74422089f50e72 0xa0c143825504de))) (q (q (w 0x2472e89b504e6 0xc640f188170ac6 0x10f4032806100aa 0x276436389410666) (w 0x268436189d10d76 0x159c42080690d8a 0x25fc4d989651192 0xace17f8f4b02f2)) (q (w 0x2acc4948c9f0afd 0x2cec2fd843f1396 0x23244b289b30c52 0x52c2bc87cd083a) (w 0x1d543ab89f514f2 0xc1a21fc3b10e9a 0x39ec62b814b0c12 0x1dec3ab870b0e76))))) (q (q (q (q (w 0x118421f82550566 0x158c00483190902 0xccc21e806500c2 0x1aec4ec86c71282) (w 0x1b144d086c313a2 0x23242b3884100d2 0x5e44bf89b312ca 0xc1a159c2ff1e96)) (q (w 0x52c1bf8255013e 0x1cec73d8c570762 0x27e18c87570e16 0x13c427a853f17dd) (w 0x1dec3cf85791b22 0x18403282b3013e 0x25041998481087a 0x1b1c4d089d113b2))) (q (q (w 0x3d2c36286c30d76 0xbfc46489651366 0x5e44bf80690cfa 0x1e8a034c5671082) (w 0x27e03480d901be 0x315a0bcca7b0af1 0x2212ac6af13ee 0xeb418982731d82)) (q (w 0x119a159c3af1cf2 0x15456d443d9db2 0x38c06d87a2887f 0x18a204fc09f121a) (w 0x1e4c3e08577088e 0x19c2334441890e 0x11e4299857688c3 0x16b608b8e128acf)))) (q (q (q (w 0x1642e5c72b029d 0x3bbc2408b7c8bb3 0x17a60f582568bcb 0x3bba2fbc70b029d) (w 0xcd4610460993ea 0x305219ac1d50ba6 0x17a400d462583ea 0x3a404e814a8037)) (q (w 0x17a62828584813b 0x5e2358c21f164d 0xc641d641798902 0x1b4e1c18e788d6b) (w 0x1bf6209840d16c1 0x14aa384c28113e5 0x14d428b472b823a 0x1d1e77281a48e77))) (q (q (w 0x40523c0ccc508e9 0x19645ae47a3823e 0x1e9e07188a28cb3 0x16fa3d8cac70a2d) (w 0x36445147c783b6 0x309446147e381be 0x20b621089cc902f 0x37a228fc7870a3d)) (q (w 0x3a6c4414787801a 0x3922420c80f133a 0x3182464c343067a 0x107420a48e19aaa) (w 0x173e2e78f16882b 0x238e11c822f06b1 0x52477cc5b2059 0x147c357490d8026)))))) (q (q (q (q (q (w 0x2a541ac4929820e 0xca420c891a9273 0x20d457089f88653 0x351220cc9371202) (w 0x14bc2bb49418522 0x259e0b189f892cb 0x18a24bfc27f1761 0x3e46d549a18512)) (q (w 0x38541648e0c9367 0x272e217852c936b 0x25e0358035012d 0x15d24e8c55d1e45) (w 0x10840c049d78a6a 0x2766508814c8303 0xdaa4f9c66905f9 0x2dc0da49f98716))) (q (q (w 0xc0c12b4a11897a 0x290e3ab87310762 0x29160338f2b15b5 0x29ee0dc81bd0559) (w 0x8641c4828d1a85 0x80c02a843c851b 0x10f60e88cd704e2 0x15da53ec5351b21)) (q (w 0x12042bc4aaf8916 0x2aee0ee8ee4956f 0x11ca560c2891bc5 0x348447b426384c6) (w 0x2b9602a814c95c3 0x2c0257cc14f10e9 0x7c400c823105d2 0x3ac1d8809d01d2)))) (q (q (q (w 0x128c59f4019829e 0x11cc20688d6813b 0x484294440d88e2 0x2c0608987be8947) (w 0x9a46ac82431e79 0x1b1c19742f585ea 0x6600c83ac865f 0x3cf44b181391ab1)) (q (w 0x2c1c09c8d54960f 0xbd41b34b0792c6 0xc341858b070432 0xc2e06d87be85eb) (w 0xbd617a89630cbd 0xbd617a81d90615 0xc3606d80e30f7d 0x6d232fc3e9194d))) (q (q (w 0x11cc0138b078196 0x1cc029809100e6 0x16143c3865f0896 0x1cc239823f0a0a) (w 0x197e14a828f0936 0x2cae0d981b10559 0xfac1228ca700a5 0x1b401a84730122)) (q (w 0x2eac42843eb8936 0x379a599c84710b6 0x10d436483eb0196 0x126c28285850896) (w 0x3241a343eb8d7e 0x13b2079c0f31d1a 0x405c01e809108d6 0x16142a58521167e))))) (q (q (q (q (w 0x126c1f584290a1a 0x15f405380f2868f 0x2cac2f486c90d8a 0x1b245e284710116) (w 0x22e1a3865f0936 0x3ce4a1815d10d5 0x249a045c6cd0115 0x24da1a3c98f020e)) (q (w 0x9fc12b43eb9ee2 0x10d674489b284af 0x12b2286c29719ad 0x19e404f44138826) (w 0x197e1b88c888a43 0x35c2595c6e51745 0x39e2404c11f1012 0x14945e04b2b9656))) (q (q (w 0x2d867c08ab69693 0x2b6a53fc20b14fd 0x43c1b54b758632 0x44c09e4b7d872e) (w 0x2e4e23b8af0827b 0x11a25d4c6e30295 0x1645344bb980ce 0x132e0b384ca97a3)) (q (w 0x2f56139827f1dbd 0x1d0629587410a59 0x1fb22b2c1670ac9 0x3fb41348bdb8522) (w 0x2b6479a4bdf8582 0x69418782cf0a42 0x59441d4be1859a 0xfaa41dc8891336)))) (q (q (q (w 0xfae41a888302c6 0x2a1c6c04be38666 0x9fc59d4a87875e 0x14e227805297df) (w 0x266a5f0c0e317c1 0x34cc4be4bf38a42 0x2fee6cf888297f3 0x2b2e7778acb1771)) (q (w 0x26625dccd23126d 0x377c4cf46d98db2 0x27a46184c039016 0x87c2f949e99112) (w 0x305e29a8180982b 0x203c4ef8e6517a1 0x3ff44a449df8292 0x24cc60b8936983b))) (q (q (w 0x41c000814c9843 0x309620186248003 0x30b623a844908e5 0x190e81b86431b01) (w 0x2a4c5638aab06ae 0x14d435781070e06 0x19443598e709867 0xf245b64c65859e)) (q (w 0x28dc50c81a3034e 0x2db46328ea298d7 0x31960718c6b1bfa 0x30a2638c3611c69) (w 0x2f841884c85823e 0x74e0e983370623 0x1d6e6c4849b0eb5 0xcfe152833f0771)))))))) (q (q (q (q (q (q (w 0x214c43c815b1009 0x19ec034403b8076 0x56e27d900480d3 0xcfa332c6650c9d) (w 0xaa419a433f8322 0xcd60c789d08553 0x3f24e8ce5719d1 0x64c04540fd8a76)) (q (w 0x321e0b18b748117 0x27123bace570ee9 0x5a483749c58292 0x1e1e0e18786993b) (w 0x78a10ac19b0429 0x14d43bf41e382ce 0x32862828e0e8eff 0x16413e8a050299))) (q (q (w 0x32be2858e0e940b 0x18722ecc27d0bb1 0x1e40e7461d8496 0x330e53c8ab6839f) (w 0xe561ca83911c01 0x229c10180790c1d 0x3692307c3f51496 0x125c6714ce984e6)) (q (w 0xfc461189d099d7 0x33ee6858d050056 0x214251dc5fd1475 0x14bc2a0852b1516) (w 0x4dc5514d158a26 0x194a09bc3b5165e 0x353c48e4d1b8fca 0x348e0718f829a43)))) (q (q (q (w 0x34be7bd8f8b1069 0xddc62e83790e9d 0xddc1bd8a229a67 0x926124814086f7) (w 0x273c4ca86ed1259 0x24aa511c9831126 0x335a69fc829064a 0x226a1ccbf0406)) (q (w 0x310428d4d4f9dd6 0x224c64888789883 0x37b26a8c88110ee 0x1b1c1994d59820e) (w 0xccc36383ea8667 0xfae46088108667 0x230626182d30ca9 0x26526b0c00b00fd))) (q (q (w 0xcc44a146158c2a 0x3b343808ba28663 0x19c626f86709adf 0x2a9c82184210bc5) (w 0xddc4b345e39ea2 0x1e7c38589c49ae7 0x1a0448d8f8113ae 0x223414487fa9aef)) (q (w 0x35466a88d7d90f2 0x73455881ff1885 0x369674288829563 0x25f26d9c5351305) (w 0x2ad26dfc88d00ce 0x37063cf87570762 0x24da6e1c05514bd 0x280c2f14dc79ae6))))) (q (q (q (q (w 0x1f8455a858b075a 0xe0c49645e38b0e 0x25c2501cad510a2 0xa5c5ed4ad59b66) (w 0x36ce13e880c97b7 0x18ac31384811f1d 0x376e6768e269b97 0x82208dc11b1145)) (q (w 0x226efc1d1052e 0x5c44074de384fe 0x5c60b9885d126e 0x5ce49f84811265) (w 0x6e416a8d170241 0x194c2ed8ba7016a 0x1d0425d84e10d46 0x1674624858b07c6))) (q (q (w 0x2d621788cb0796 0x17d45e284db1671 0xf2c05a845708a2 0x249a05ac42f1196) (w 0x69c32a44bb8902 0x2f042948ced015e 0x364c4c045db897e 0x1d06314848112f2)) (q (w 0x15d42bc847d1d41 0xb9c11a86da974f 0xebc1d681ef0d5a 0x1ecc63986a8846b) (w 0x14bc38b4bc59556 0x1c5e25f8be50a52 0x10b462a8dfd0fc1 0xac467987db0bb6)))) (q (q (q (w 0x28b429480f506ae 0x31ce25f895b1352 0x6943f08c551c1d 0x3d45a580b11bfa) (w 0x193c32982b106ae 0x31cc29786ab0cae 0x2a4c4ad89a9097e 0x18243a64c739556)) (q (w 0x85268bc3771cf2 0xd5c1aa80470456 0x294400382148457 0x207c1928890800f) (w 0x364e0708de494a3 0x3522096c4010259 0x2f8a200c28f052a 0x38ac19f4de58d7e))) (q (q (w 0x10040658d869bd3 0x37de21387ea9bdb 0x1b3436281591122 0x361c706c00b10fa) (w 0x37da715c4011bda 0xccc7bd88911b0a 0x100443e8e2b1106 0xe2c7bd43339bda)) (q (w 0x38e26fbc88317c6 0x38ae79b81cd03a2 0x4e471fc6c51505 0x38ac134887d1c8b) (w 0x1b340ac838f0802 0x6e41994df79bee 0x38ae3628e288667 0x2224715874317c5)))))) (q (q (q (q (q (w 0x1b1c5e6834a8e87 0x38345f1832f0772 0x55c3a185950f3a 0x3d2a199cdf70666) (w 0x10041a5c2c10592 0x38c7a547438666 0x1d0c72283669c1b 0x21f4199829917c6)) (q (w 0xd2c1b343339bee 0x5647bd8dd48e87 0xcec6a343338666 0xe246a44d478772) (w 0xa646f48d47070e 0x361c0648a828713 0xccc1c48a0f0d8a 0x194c4474d4782ae))) (q (q (w 0x14ec45d8673095e 0x35c43398e069b0f 0x222c6c3888118e2 0x2234449836f10fa) (w 0x1b2443f86c51122 0x2dc32987ea98e3 0x31c45208c8f16f2 0x22441a8887d04a2)) (q (w 0x14c04a4c718d8a 0x126c11f8073012b 0xbbc17d839118e2 0x283c4238d47037a) (w 0x31c60ab83330712 0x8fc0398eeb0129 0x13c21940958936 0x35e43ce404f80a6)))) (q (q (q (w 0x26401e8437167e 0x21f42f58887012e 0xf424f8432807b 0x21f42f58095009e) (w 0x129459f875a807b 0x13e24f887d110e 0x15b44618645111d 0x14e3f480f515de)) (q (w 0x14ec59b86070f0a 0x146402788810842 0x223435f88930706 0xe2443c88870952) (w 0x21f42f5888b10fe 0x181c02988ba847f 0x2232029c887166e 0xe0c29d80530d92))) (q (q (w 0x21f42f588811116 0x21fc1c488791536 0x12946bd879c894b 0x31c401e823f012e) (w 0xe245078095108e 0x37b201ec1570666 0x14a04ac3330372 0x3b241d540538a76)) (q (w 0x1fcc3f7875715d2 0x1ab429785e8812f 0x21e43628891012e 0x220402788930712) (w 0x2234445851900a6 0x21e4449838310fe 0x29043a1404f8712 0x1afc1a88251009e))))) (q (q (q (w 0x22c200829d04e6 0x2a0a027c88710fa 0x14e12f86c51d96 0x1ac3ed81dd04e1) (w 0x47c447879d0ca2 0x361c35488811606 0x224c3628891012e 0x21e4029836d1116)) (q (w 0x21fc44682730712 0xdbc443887d0116 0x224c28c82fb05de 0x14e14e84010722) (w 0x1b14045cd8d1121 0x283c01e804f00a6 0x55c1998389108e 0x26d4712403d812a))) (w 0xa7420083670f3a 0x94452085eb19b2 0x27c35110fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(2,297137347494770285183347638311),(3,18943649122957368540276134029824450600),(4,1425454),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(11,133605495619790),(12,29233222134314316329596799643072931738253860741130),(13,411078048925822023393198867443441444667426),(15,15532473782929018912775),(18,109962371203209),(21,127008760782983),(29,864778000343892001),(30,56523739139064225023139870),(31,76473745663674068514472104),(34,827043686533867342118183862342),(39,623992811128552059076154105886),(43,16644874295),(52,16241639479),(56,932325396946477086),(66,111225787599529900205940815),(69,136355213721630),(71,53199119357155448965939336),(74,56523739188604920435843102),(75,115154648939325402485588016),(78,72846193360510446223368386),(79,1982578),(80,1058467422225785007),(81,136351656599606),(82,15532527832722422530067),(84,8117414157133615882380),(85,1094503917570736158),(90,23021427561533280278235812071768215410713478774968),(92,950361788171845811),(97,65289853400915678606860424),(119,34154552733062029826465806),(121,9150449837458353037343),(126,37782879876059936313393181),(127,117570471193471488694116358),(129,111234457600773039487164461),(132,1044962120432017454),(133,96723215973969593341706272),(134,126458871070816),(141,8080538682834816122944),(150,25942769225122153660669548427196984680334556897306),(151,500184299868538469886584078382),(152,16644980918),(153,73148535509391543813816477),(154,309521584070553912365539541018),(155,986395533462945950),(156,13020618923),(157,126456320933946),(158,56826413324833400558870668),(162,1058466322915647630),(163,70427603630808318149271692),(168,138550747119740),(170,788217906391629969),(172,864778000343957537),(173,123709622419576),(184,1008911880117420065),(185,8855365002463449587776),(188,11843318655411645177888),(191,7600900817820719300686),(192,32342344757422828875407377),(193,6125797787819870336855373083172906),(194,136354475810912),(196,7121285486749087408281),(198,66498041368780108440174737),(206,932352336927637648),(207,106394622720054305575600160),(208,106663836270726),(209,106664104706182),(210,106664641577094),(211,15234908294),(215,14905419600110310195234),(216,106663970488454),(217,106664238923910),(218,106664775794822),(225,107214464712872),(228,31131869213123432084135950),(229,1085463728604979342),(231,932341891634372743),(233,1121499123834757255),(240,819750800968704134),(241,4169319980766807187473),(242,8486322025257252274310),(243,896344759624742151614636867626),(244,102266863403066),(249,9298240006265819816070),(253,124807925784691),(256,4868293345967603203088656224075916),(259,76171292834334579537576138),(265,309519165923766780676683456544),(266,262473513392659557448776220682),(267,10994736881380184383498),(272,102266259734699),(273,96768432914478),(274,128655344107691),(275,128655344124075),(276,7121285482350571135129),(277,52174349017582079009859655311515041832),(281,4612122915974116999197),(282,64475265903537215234865257122017591328),(285,16376553667),(286,76169411027718040785748122),(288,1094503917571096749),(291,76171182140358783877128334),(292,5111711971772808855189187672096916),(294,309514329630174494103362068497),(298,309512515282083774287235506190),(299,11142342363015744405542),(305,7674777888649905578151),(307,7084198277837396107289),(315,71032730821593108833255558),(325,2271877479334687806636249575604240),(326,873804443132747949),(329,279803768724178326555627741209),(337,72845455256526777952116878),(340,8892371075658583056529),(345,792351447766887042228163149856),(347,8855446047466539458593),(350,11289920813158069854226),(351,11289920815357093109778),(353,828762948898177171),(362,837769598330101906),(363,1089971177462849682),(364,8929264587446643253417),(367,12483747898),(370,4612122915974116933661),(371,114859759342597481028821024),(373,517249969341432039186687935647780430217282),(377,133605831172277),(378,1080966727188471920),(386,37781330205429361757511722),(388,34155991763778151293124625),(389,131953677353072),(390,16107626608),(392,102816686727334),(398,8486340029207381065789),(403,2434136757675242939008448914014232),(404,10552519497145680920607),(407,1581239),(408,9150593972440189042721),(409,56523739139062025999884318),(410,8301958157414907936913),(415,869298093518168209),(416,106115288629401),(419,8855419042361449373723),(420,1116998273120780440),(421,842272648134377502),(422,34156139382775536758947882),(429,138553901629564),(434,6936818042713054355603),(444,1032515439619671655611281924127),(445,601676641603635984366515249166),(458,1139535512979595432),(467,7362824205291480153206371719323709),(474,986395533261389980),(475,8412692695292820635790),(486,1040455772629557383),(487,14794739153262386675778),(499,1468229558448218118),(501,126456052187152),(508,1035941177416278150),(512,6641625099887354978334),(517,133605361328329),(518,8412710712440176369806),(519,133606300934345),(520,62871485144761566481203340),(521,8855446081008154804368),(522,8855486620551492206667),(523,1292583676697788442),(524,37222805922695227471906260298668179487),(527,57491443542417847953778846112267059206),(529,127007620407462),(530,7343049349592778218679346689310730),(531,8965991421517195616390),(533,34154552733070276230897678),(536,119860593524939),(537,128656686547147),(538,4612095891075535970329),(539,128657491869899),(540,1288072926284996625),(542,100953829121806994521063503),(543,5276061569846257909791),(544,15200626076826045120544),(545,517249969260297448407461202620828797698114),(546,6715317473095985897526),(550,129207784546474),(553,1058470171273437386),(560,12322785372643577421855),(586,72846193301955953345216706),(587,8412670175645416308881),(588,1085491219147604166),(592,8892357580805304238225),(593,66499000698567076326113426),(595,15033966688),(600,309514329630174497402702397472),(602,9150593986187708924039),(605,8855274878243026100282),(606,1121529911972421813),(611,1089990970819895442),(613,1288065230710235153),(614,1859743),(617,12215115830),(620,1040451924406165709),(621,106664104779910),(625,75264155693707248124051590),(636,34155733486838173420216345),(646,1085494515534741673),(647,1040450275071508623),(652,8855491084563197567006),(655,1292583126337929242),(656,1982567),(673,2515266406971510306941989988876316),(683,9335079445721964413122),(685,990912328437964954),(688,792727004046802990),(689,34155069282441135797829663),(690,4169319980767075622929),(691,12986944727088460570656),(692,73449401725068868234485894),(693,12987016787981636993041),(694,73450656103665879947215002),(701,7707909931336695836263705259753531),(703,123314123386405014953541657),(705,9298086840439994327101),(708,194621209362531),(710,68613440138143526198296711),(711,16242229475),(712,16242262243),(714,1040428282691068039),(726,68916852234211894783967389),(728,111527207249060129654824974),(740,810742502202245148),(741,1771099123350495289358),(742,13282196222757367775272),(743,136905372786883),(748,2398288421856620044305),(749,1094495670428696770),(750,1117024664621220008),(753,337600487890589706728128755339868942827552),(754,34155733468823774910742559),(756,1013430876397371545),(763,238046415151118),(768,127558852403335),(772,1860030079967690783),(773,307042076882487431396084695084),(774,1139543212648317098),(775,9150666051477992497287),(776,5829855740962542395422),(777,8412728727938801459403),(778,9298212975317508284491),(779,7969939295831846011032),(780,896306371543924372040243961903),(781,1135039063399415980),(782,1135037413930401981),(783,1135039063399170220),(785,113813010571345),(786,297137347494716231541116469282),(791,1135036313881682090),(801,517286689366230118061172669833153459150879),(803,1044962122378109074),(805,1139545412208287850),(812,309519165923793816569373777949),(815,1012669107979486760398422941730),(816,1040455772629491847),(817,13724918087124272185396),(818,1139547611231699154),(821,139104530219221),(824,1135043461982658740),(831,1751966233396035638),(834,37783396411922745173442592),(839,1022419930287661190),(840,1020099166546597742856454406176),(841,133605830647955),(842,136905506963669),(845,100615918239774),(855,10551947470165694996494),(856,1058448728514699406),(858,11806208974138932199449),(859,100617260679225),(872,14351864145614343323654),(873,96718677764131256539545629),(874,86447051251231685653946400),(875,297135835857880420980431011864),(876,1031447472856350753),(877,14315123789751604543522),(878,1271288134118283426971757827006145081196797986),(879,15089733908562725388294),(880,15089887040847405711394),(881,2892063),(882,3023169),(883,8855419053355559501905),(884,3547451),(885,34156139261156903793066016),(886,18943669410329915909079727572120764447),(887,3481873),(888,3547409),(889,1121523315372507302),(891,3449113),(892,3514649),(893,3547417),(894,1058466323519627465),(895,3416349),(896,3023135),(900,11142342353119804121105),(901,3547423),(902,14794739135668052885538),(903,14499591248083033849922),(904,1801505829297111094),(905,1765477032278147126),(906,1819520227806593078),(907,7707917361092588698444738874810428),(908,1094495670428459155),(909,136354475171936),(910,20771479611373918284407259527203119136),(911,1121523314097250473),(912,3219755),(913,454634856505781752285016908601761049657410),(914,163425616307353245215308726278),(915,127008761045127),(916,19647258394225192691040270),(917,990912328102273183),(918,3481903),(920,3547439),(921,13960339591),(922,3186995),(924,3383607),(925,12765709902292852555850),(926,614054529363309102598229131288),(927,3383611),(928,911198830801286066893874798640),(931,62569069307998211073687698),(932,3350845),(933,9798991939),(936,194065950040078),(939,3547457),(940,136355616571488),(941,4746648415922599919727565132546193),(942,1837534626316075062),(943,14647165200672710262850),(944,3187015),(945,14942313105852063088706),(946,15052993570294320398402),(947,3219811),(949,252561531298705554139634548742),(950,34156139261164601313984526),(951,3219787),(953,10551893412126692425745),(954,1035946675645563080),(955,3481935),(956,3514703),(958,34458075586179676921987090),(959,571966081251154743316013768764),(960,1053962173465280654),(961,113808983597131),(962,37782916774058281973399612),(963,8412526041763293757582),(965,3514715),(967,1085496717980950733),(968,9798991973),(971,1058448728514674830),(973,8412701700842472407194),(974,86871217586206),(976,126453636186214),(977,1053962723153895571),(979,105565398384704),(980,1008911880251637793),(984,1878051628255952970),(985,3416427),(986,32342381650910976496230442),(989,11142297321521979711530),(990,1094478076094898330),(991,131951194325104),(995,1040455772025577647),(996,85771705958428),(999,8006323821136413188122),(1000,297140974714950986839901093940),(1001,112736502093620529255030818),(1002,136349240836216),(1003,128652659441770),(1004,15369126022),(1005,15705358563),(1006,7121294485151041167390),(1007,127007754608819),(1008,16644882614),(1009,12886204480),(1010,12483764403),(1011,37783211994004011390222362),(1013,133051511152670),(1014,1026919683100868776),(1018,96718234826095207838384153),(1022,1053945129088696474),(1023,24181431311140196295327758),(1028,8634062628076712738963),(1029,1080977169931051089),(1035,106692315775975040398090319),(1040,8855139796093801996316),(1041,83572682702872),(1042,73450729886136926427529384),(1046,9150638968849547518027),(1051,1040455771018895529),(1052,127008962429102),(1053,8486511167094544711713),(1056,38884462527692584542482336373040078880),(1061,1884353),(1062,1094495670428213395),(1080,34156102417216046910119953),(1081,131956831862896),(1098,1058459725644046478),(1099,1026919682631073959),(1101,100065357119542),(1103,102264380375098),(1104,126457663111246),(1105,105562915258432),(1107,1040445325188653191),(1108,133605831188693),(1110,113259496652878),(1112,119856566419546),(1114,123155101302880),(1116,133605831123122),(1119,23879015370781403396653070),(1120,133605830910099),(1121,109412398870107956041179215),(1123,8634058125577939419334),(1124,9187505471138766872729),(1125,9298240006267967611082),(1127,4612172457219889520669),(1129,1135006073687965820),(1131,1026942225639629000),(1132,1121529913650503881),(1134,1040450275071508614),(1135,15235014790),(1136,8929070911222122463402),(1137,1414190210337841178),(1138,1094495119531794579),(1139,1058460275534569670),(1140,9150666051479267909830),(1141,8892357580805304344770),(1142,1589806406348177440),(1143,1116998272919207993),(1144,8634116677870720508108),(1145,8929251052458102587560),(1158,107212048482320),(1172,27506087995559712257204238),(1180,1292566082363932698),(1184,8892204445222357557421),(1194,123617277192009961460531234),(1202,1585388571379499040),(1203,2398346975798534291481),(1215,34155991687204313848209440),(1224,264946977058585738679398121486),(1232,13577312604387119996945),(1241,1288079523287638041),(1247,73450877491616362158833798),(1248,2292152473388800892537029227970585),(1249,16644980966),(1250,86446239810705904330080287),(1253,1058466323049865370),(1256,14497136807),(1259,12987070831177367224352),(1260,19647110820264355939172366),(1262,133605361385670),(1263,4543690600296139803908523778424863),(1264,1080969473349263407),(1265,12322934001327489499206),(1266,9150571435200397492344),(1267,1026942225639678146),(1268,4868347805052355173165369137561626),(1269,8855148803293056737310),(1270,16309330098),(1271,594245071879327059109264850984),(1272,1026940025743884441),(1273,75264598235408386131116180),(1274,3383583),(1275,2629919),(1276,869297543829495962),(1277,16980426934),(1278,3383599),(1279,9150621011629736509529),(1280,69518842983037269615321177),(1281,1135009371148263485),(1282,19647258389713345988214801),(1283,871584749913088801011032358944),(1284,103366643630123),(1285,1288079525166710815),(1286,708176663915671796788658708545),(1287,1008911880251736097),(1288,75264598262431633162592390),(1289,8264979067335235330075),(1290,9150621011632421322785),(1291,15348200029416728420384),(1292,12617998483),(1293,73450877590707101048078537),(1294,851282596369686674),(1295,8633859946850014077069),(1296,1094503917638443206),(1297,2810212435535938036314063761064562042285187104),(1298,12986944725439260139551),(1299,16912736380),(1300,1058466873409683663),(1301,74962256293719262832951494),(1302,133605428519114),(1303,932325396946477102),(1304,1026940026280878283),(1305,1116991675178483827),(1306,133051376934940),(1307,1094478076094898346),(1308,11806425149669892284448),(1309,309519165923789306921090285597),(1310,1734183115005916078094),(1311,16175120566),(1313,130868618297737561342558240),(1314,23878683261842879380979743),(1315,11142315338119512449038),(1316,1103511113872875695),(1317,1044962120431952007),(1318,1094481374629748870),(1319,1013423728900579470),(1320,9150296712868308394014),(1321,11806479192865622130736),(1322,837771247731761298),(1323,126454307168284),(1324,932341339932188702),(1325,37783101309046414865981457),(1326,10403045406),(1327,1288082821822488590),(1328,1080959577744744497),(1329,19647258443765338347929626),(1330,7490080713748104462364),(1331,34154552733070276633559054),(1332,1771099121151472033806),(1333,1044962122311065775),(1334,1139547611231568050),(1335,176473763995662),(1336,2398346971950310744078),(1337,3121505),(1338,1139513522008596634),(1339,138548264091772),(1340,3514721),(1341,1080969475833340078),(1342,106390084321065885076414496),(1343,51684530623402246461054990),(1344,31738103154494604124217358),(1345,136351656951838),(1346,1292586425543950368),(1347,309520072249192106574746091552),(1348,126458468417626),(1349,707150362641645626),(1350,3383643),(1351,2892123),(1352,240188176272918688670088126495),(1353,3416379),(1354,2580767),(1355,7674566194725924208775),(1356,127007553347786),(1358,8412728724089973891266),(1359,878304192523108507),(1360,7822338331541016559750),(1361,14765744323),(1362,36574175444396339576037408),(1363,136353267761230),(1364,9335079443522806939842),(1365,3416445),(1366,14315123807345938333762),(1367,12987016787981905428497),(1368,8966176068551893704873),(1369,1062978718233223343),(1370,136352328237120),(1371,12987016787981637378080),(1372,136354475720800),(1373,1040445325121503367),(1374,1094504467595583658),(1375,19647258394225192422604814),(1376,111225787599529899735916561),(1377,3383631),(1378,2892111),(1379,3416411),(1380,114363102470286),(1381,2914918868504595922975),(1382,1085494517078286505),(1383,2398346976348357255194),(1384,9298240005718076661856),(1385,1040432130981970062),(1386,9298140911124588765262),(1387,37782289463144991978422303),(1388,15503745190),(1389,2398328957551801262094),(1390,7711175920355106873370),(1391,66196252509633430609363084),(1392,911196412064140109638250856502),(1393,7342856270845887489854323978526750),(1394,1288108110657085466),(1395,72543814295617704243101838),(1396,3481969),(1397,1135030266030686301),(1398,129206173802669),(1399,3383659),(1400,1040445877024571527),(1401,94905289007684416478355482),(1402,37783211921949166198521888),(1403,8486484158686758821927),(1404,10552357352159087689742),(1405,1589832797848731696),(1406,102816753819802),(1407,1094477526070542490),(1408,8855279414832968810608),(1409,9298275992726473170974),(1410,102816283836477),(1411,106664775852166),(1412,1053944579131490446),(1413,1116976274834137143),(1414,9150639005139001606187),(1415,73450582456301174026977334),(1416,6863008486290155315225),(1417,990912328639144095),(1418,1094477525197996179),(1419,1058466322848465038),(1420,123155973816416),(1421,96218408665131),(1422,1116999922856960055),(1423,76472970792326687528386754),(1424,120960977428627),(1425,3481963),(1426,103915594293390),(1427,96218677321870),(1428,11585073225236054728730),(1429,279807093454649707523289243680),(1430,9298023808193931911324),(1431,14698438810),(1432,52174511276858908223245567086349860904),(1433,856720400505552597449374777372),(1434,1080943079768596527),(1435,14020088508102268911676),(1436,133605361270938),(1437,13577366650333239574576),(1438,127007486197902),(1439,8412728729038447247554),(1440,1058469622188753101),(1441,7084252354570109820987),(1442,1026942225236975816),(1443,932356185285451857),(1444,986407079274307719),(1445,120410617782426),(1446,8855301946026721869968),(1447,1026944424662892738),(1448,1116998273120706712),(1449,34155991763778153507848224),(1450,990912329109029063),(1451,309519165813032273038830600224),(1452,113812541137055),(1453,3023201),(1454,104576695564619044209549341),(1455,34156139369260888915304480),(1456,7140022254965532469084536254709792),(1457,1013430326775750810),(1458,6715263390866586460175),(1459,1302552),(1460,1292586425544015904),(1461,3579082729846030458906),(1462,1094498968359362743),(1463,76171182131347190535807180),(1464,3394610777814538125343),(1465,11806479192865420607517),(1466,19647073926776208520060942),(1467,13356005721448725102666),(1468,873795096478564498),(1469,134702725243050),(1470,1139513521471742109),(1471,29319698112917294823981070),(1472,1288061931168718877),(1473,8412665670396320243912),(1474,515043509127709532471063355532),(1475,12765709902292852490266),(1476,1013413832088191132),(1477,8855364983771751915550),(1478,9298140900131283918875),(1479,1139539913509396685),(1480,986402131606118542),(1481,1040445322906624081),(1482,1099011914909311159),(1483,1589814654229102662),(1484,29319698112943136233275424),(1485,1094495120471482569),(1486,3579064711049474465818),(1487,13577312604388730871887),(1488,118761350357193),(1489,111225344855148633803726895),(1490,12987052816778052313120),(1491,8276094665860160089353458796740640),(1492,194065950040090),(1493,12765561280205473407007),(1494,1121529913046130869),(1495,13577366650333239771216),(1496,34155991687204313848217632),(1497,8006585039263870746655),(1498,12765709898993713274909),(1499,544757697290793403921059741836),(1500,8265006121920630620221),(1501,1562802403186180128),(1502,136349642842136),(1503,126456051925046),(1504,14497235079),(1505,13825925198),(1506,126035128898816856807784508),(1507,13893189767),(1508,100957333674368742474727496),(1509,34156139369260889183813712),(1510,102816485187731),(1511,1094498968359354550),(1512,1771099121151472033809),(1513,74961665912330613857763511),(1514,747675611052908593),(1515,9298276039463033012434),(1516,1121529911972372658),(1517,8892357563211104788655),(1518,29319845686895725909377038),(1519,596756014607177867081553363110),(1520,12550856883),(1521,1008911880251703329),(1522,133606300934298),(1523,869297544366366874),(1524,127008090243279),(1525,1558361475721683018),(1526,9297816612368999489627),(1527,111225787599529898595065903),(1528,11806353092076122865689),(1529,133056343834720),(1530,14020088509751939129436),(1531,14496194631),(1532,8855365002462174257199),(1533,9298167939323516395550),(1534,1094507216374653129),(1535,136904701657289),(1536,1094498968963309715),(1537,1080987069696835665),(1538,1117024664621359281),(1539,623996742166823858302160109778),(1540,8634008573885799587975),(1541,1094504467595583690),(1542,1058472916629209118),(1543,133605831155925),(1544,309520072839559989372977274906),(1545,16644882661),(1546,1062978719843836079),(1547,37782879903088132489469969),(1548,16644882615),(1549,37783211944482009621430304),(1550,13960241230),(1551,1121523315976298665),(1552,4543769840547211261093262703976465),(1553,8523422702080093708430),(1554,297137347494756763937762803746),(1555,127008761258150),(1556,76473192009125538680750227),(1557,1135043461982617789),(1558,113813212414094),(1559,8929066404872709161106),(1560,3579082725447983947802),(1561,2535585955985303143781221217329166),(1562,1139544311555645621),(1563,127558852821063),(1564,1414228699687387195),(1565,777500098112323837167787278395),(1566,2031846),(1567,76171182131326297667141807),(1568,279803768724232379098615513114),(1569,1094477526137757862),(1570,614091710584585833374241325254),(1571,68916926165314924583600285),(1572,8412710713539151020189),(1573,58034896418080613427060769),(1574,932347937874485393),(1575,8560329705972183711912),(1576,1728679),(1577,1085496717980852429),(1578,1121521666105114818),(1579,11806479192865622130720),(1580,990912328638898323),(1581,1116992773347090489),(1582,11806479192865622065184),(1583,14020088509201847689301),(1584,8929070911221921120426),(1585,309519165923712737481087778833),(1586,16308986039),(1587,1715921489766907935),(1588,1589820700200534047),(1589,1094478076094898310),(1590,309519165554827403299379216415),(1591,100953275877079429279244362),(1593,1032515443494037368939343216699),(1594,57128644878783260614418486),(1595,127558852821199),(1596,1058466323519676623),(1597,1058470170803519662),(1598,136353335009462),(1599,1121530463204868153),(1600,8966135536155247419546),(1601,8412701696994047139994),(1602,76473192153242926384005267),(1603,2398324453952106733582),(1604,123616834470152191827386402),(1605,15436529779),(1606,9150404803109803728950),(1607,1058448728716075162),(1608,309514329630138468605683433504),(1609,1094503917571096746),(1610,869290946491195534),(1611,70730204169238078947467406),(1612,123707272953910),(1613,136901411995702),(1614,3579082724898160984081),(1615,123615100291544634567647238),(1616,1094498419207250055),(1617,71032915212461105579409543),(1618,122407096840658888262115334),(1619,8412728729037172129949),(1620,11806208973589042167833),(1621,122105197422654854925770786),(1622,102816485294234),(1623,1121529912576123015),(1624,1085463728873414798),(1625,1058449279075868826),(1626,1094503917571219669),(1627,282280555164973319511150526504),(1628,896312544523829383),(1629,120960977551507),(1630,136901412388918),(1631,1044962122311000233),(1632,12214255646),(1633,15827815375332908326944),(1634,8634058125027915120782),(1635,1589821252104241226),(1636,29319845736440270149992480),(1637,1094478076094881962),(1638,6899902026121131114550),(1639,8670987648019868377263),(1640,8264961087019103297561),(1641,1094478076094660755),(1642,1121529913046163637),(1643,1040428282691272873),(1644,103366643761299),(1645,100065961099318),(1646,1499166),(1647,10551947455322220896270),(1648,711654512695975969),(1649,114363102011527),(1650,1360178899908419598),(1651,120410617757843),(1652,96218407903247),(1653,8412670174545031864455),(1654,13020586118),(1655,71032804604059206437519502),(1656,8966135548799832473746),(1657,133605831172274),(1658,8966135553747634798738),(1659,873794544776364166),(1660,8523413684433464967302),(1661,69823878815972524306120878),(1662,8670987648569691291822),(1663,67707557569739948162424879),(1664,127008760971399),(1665,10671554584),(1666,127008761307302),(1667,13893132430),(1668,136351723749400),(1669,8523413689381267292294),(1670,136904230830144),(1671,15369625702),(1672,1630414672719790122),(1673,127558852665510),(1674,542278794823679445675146977338),(1675,309519164890627512059602141215),(1676,8486511180284925698087),(1677,1099011913835561145),(1678,9335174031210079281335),(1679,927828394320977935),(1680,8265006138415116664865),(1681,13020618925),(1682,8634067138824709456076),(1683,134156727894235),(1684,7600896314770914394139),(1685,8855274911783164182555),(1686,12987070831177165439005),(1687,8264852999535111446559),(1688,12322934001327489499150),(1689,4928935048016985983930494062166047),(1690,7600923336362504347663),(1691,13577312604388730609711),(1692,16376553619),(1693,837768498281513018),(1694,986391134678106271),(1695,9150422813657874776121),(1696,8412526042313250930856),(1697,1040455770481967273),(1698,7158183480145401471149),(1700,810742502202261534),(1701,864790096045736000),(1702,9298276039463032791218),(1703,842268247806033966),(1704,343044507118220237439298888728319677956126),(1705,1094503917571063974),(1706,102816753819818),(1707,1099011912359174291),(1708,104576031409769848825667615),(1709,127008760971335),(1710,1139539913509134509),(1711,842269349196808334),(1712,927828394523099279),(1713,1135026963334570077),(1714,9150566928848098377817),(1715,138553901154419),(1716,111234162421339913628229664),(1717,12322906976431257542726),(1718,12322906976431257542670),(1719,18777536180887004683810397234389057567),(1720,1053962723422486682),(1721,37781330205429360616488985),(1722,1058470170803527855),(1723,296760455348854359558339797074114439807007),(1725,986399381686542483),(1726,8855301933380122583070),(1727,7969939295830436675730),(1728,14020088509750865256508),(1729,1040455770549117063),(1730,792729753027223687),(1732,8412728724089973784721),(1733,11812593799),(1734,129203220455454),(1735,8707921672962785788108),(1736,12987016787981905813536),(1737,12281167896),(1738,12765628834750780792858),(1739,128104850071694),(1740,990912328639144093),(1741,1117024664621359272),(1742,76171477315259724014436486),(1743,9298140884736309698590),(1744,1094503917571219657),(1745,873794545648779398),(1746,8265069173412978876431),(1747,614090803558139179633424580776),(1748,5030631863957386563715866889134251),(1749,1288046537804562457),(1750,70730536080009972552138919),(1751,9298167934925336166493),(1752,8855364996965891448886),(1753,8043428983966091583535),(1754,8412728729038447386818),(1755,7600878300365559554063),(1756,9298276039463032750258),(1757,837756402579759239),(1758,123707541356602),(1759,8855364983772758269967),(1760,106696854030842772377174048),(1761,1288108115019161625),(1762,37783211944481459865616416),(1763,4543735157975533664551676160458777),(1764,119860794867915),(1765,7464550728467797728579036809797680),(1766,15385147569556775731260),(1767,309519165923789313519502458912),(1768,13356005721448725102634),(1769,9150666051479267508390),(1771,106664910217350),(1772,8707921672960638042284),(1773,8523269561548874834054),(1774,873798944769171598),(1775,72846340961464289745772680),(1776,9003105611335123452051),(1777,95665095450673),(1778,1139516269445447713),(1779,9298240006265819512966),(1781,1116991675178483832),(1783,13355924648408021327914),(1784,119857371906203),(1785,113260302041231),(1786,819742004003143814),(1788,68915893012529460567990440),(1789,76171477315281164759933111),(1790,1859767),(1791,8412728729038312980637),(1792,124806650757288),(1793,8412557571359201657000),(1794,136351723962488),(1796,8670996659068152176843),(1797,8043627195683057156252),(1798,133051511267358),(1799,133605361385607),(1800,990912328102273181),(1801,68915671624569631903293594),(1802,8670811983992216232071),(1803,1094477526137757831),(1804,153824247165813226898073070772647151149090),(1805,6457072074813548388382),(1806,12282216478),(1807,127558852329607),(1808,1053969871388590215),(1809,86871217659934),(1810,9298240006267967250602),(1811,1040432681274720431),(1812,136354878177310),(1813,126458937983006),(1814,292766964282286097),(1815,136350045986846),(1816,292764765259030545),(1817,1040437628540108969),(1818,66195846802871445708161179),(1819,126454440845342),(1820,126456052301854),(1821,1040418382992457758),(1822,8375664084311025746090),(1823,123707273232414),(1824,1139513522210095258),(1825,4612122900030191558685),(1827,846779546028318867),(1828,1026919682631098536),(1829,136355548913776),(1831,981870484633411611),(1832,1099011915513651410),(1834,8265123242997524987979),(1835,1769667),(1836,32342160285471893740584991),(1839,1008905284121591904),(1840,711654509138894875),(1842,1008893188151312417),(1843,225322920576877649162462814222),(1844,1035926881885814886),(1845,225322920576877649162462814225),(1849,1121529911972405426),(1850,129205167054983),(1852,11806425149670160719904),(1853,11806208974138932191257),(1854,68915671633582329186009230),(1856,1621361843598065703),(1859,2914801762269296590879),(1863,67706967192906584519057504),(1865,138555110088899),(1870,122408351372412926619615298),(1871,11806461196059701379097),(1872,123315045737123898500644930),(1874,106664977424518),(1875,6863017558368784269427),(1876,74962256293718159898493070),(1877,1058466322915647623),(1878,74962256293718161173700783),(1879,1040445877024596103),(1880,106390084321065885076029457),(1881,1058466873409659027),(1882,20771215915288153484462596383238602758),(1883,1288061931101593625),(1884,37782510941179011878092831),(1885,86742825904327642453377050),(1889,1860036677842763807),(1890,1445705512124678175),(1891,27505460743210812423012383),(1894,86441553765684210439553055),(1895,8929061902373466005673),(1896,9298276025712023183453),(1897,6973711533059362496566),(1898,571985426794724513149929889846),(1899,3579064711049474465806),(1902,932341891634348167),(1903,96768164479022),(1904,76171182140359338062487722),(1906,932341341542989959),(1907,1002758937318736161087940681743),(1908,194073399132191),(1909,842269349196734606),(1910,127558851551271),(1911,1288072927291637791),(1912,564566551012904980684949651611),(1913,8892357563211104788625),(1914,15369650290),(1915,9150593986187239162008),(1917,279807093454708262015361998880),(1918,34156139369260889183739936),(1919,100949475383920686996774982),(1920,34155991763780352463994912),(1921,104576695564622343550132250),(1922,9298140877039728304144),(1923,9298239962829606625341),(1924,8855419025868774957083),(1926,279803768724178326555694850080),(1928,309517351944682983435171766286),(1929,1059696320886729280101571313679),(1930,136351656935452),(1931,15571148995),(1932,1914091971288039472),(1933,981871590655615111),(1934,792357796324418850233786949664),(1935,981886983952621703),(1936,6863008500583537827867),(1938,66196547657538609962229900),(1939,8080601732130087682126),(1940,873799495061749894),(1941,23878388113937700028153887),(1942,136355683876942),(1943,8523413682784197525638),(1944,127006680727726),(1945,1094478076094881946),(1947,6973711525362110013470),(1948,8855491110951476633678),(1949,873801144329461894),(1951,9298212975316300472413),(1955,1026919682966642856),(1956,100066162270238),(1958,10551803340134145040398),(1959,32342344752912628957028366),(1960,136354073067610),(1961,7600896314764337471503),(1963,8855491099955487432747),(1964,74962256293718160435437736),(1965,138555109589116),(1966,128658296430698),(1967,1288082823701585949),(1968,129204831371294),(1969,136349105971216),(1970,136351656837136),(1971,129207985717422),(1972,136351925583930),(1973,869295894763380881),(1975,8855301930079440609313),(1977,711652310518341665),(1978,136355549462640),(1979,126456052252696),(1980,981883686357368922),(1982,1040432681274704047),(1983,9150566947541339070491),(1986,9298275989428407902297),(1987,9298275991627162722397),(1988,9298086840441269624910),(1991,9298240005716868702286),(1992,136354878570574),(1993,940910601039015841510602686524),(1995,37782510941183409924603935),(1996,869293695673106552),(1997,136349106462736),(1998,8043649714780571410522),(1999,1035926881885814905),(2001,76170370064718250629636177),(2002,131956831314032),(2003,1414224295265525786),(2004,932341340804628614),(2005,1117024664487215311),(2006,133056343687246),(2007,9298276039463033053394),(2008,9298212957725321977899),(2009,777488611213829415970521333810),(2010,7121285486749087408273),(2012,2535581004225145997741678519263246),(2017,13614206068893428342816),(2019,911220587444230069240163860512),(2020,9150458864453045862534),(2021,126456119214201),(2022,71032730672954528108855430),(2025,1139531116342124698),(2026,8486367051903113371681),(2028,7084261373318934568993),(2030,136351723864184),(2031,136354878382214),(2032,34155733486838172413583386),(2034,133056343572544),(2035,37783396411922745173434400),(2036,95662813470735),(2037,74962367019223547506737286),(2038,1085468127255675049),(2044,76171477315281164759916679),(2045,1013429227063132302),(2046,13960339651),(2047,68917073739271363154796738),(2048,1094501717541298383),(2049,1040450275138724034),(2051,16711950531),(2052,8634116679520659046607),(2054,8966171583096624423118),(2056,74962256293718161173397638),(2058,1053962723153625235),(2060,62871669612204502599975048),(2061,114852565058373786924490781),(2062,73450766964291902237212876),(2064,8634058125027982229646),(2065,6862837375893064073265),(2066,133603750527158),(2067,1414215499172503602),(2068,954879131560116373),(2069,1040432130646196270),(2079,126456722620471),(2080,126456723587136),(2081,136355146809450),(2083,128658296979562),(2092,8265123235304366096417),(2095,8486367065100608348193),(2096,87417684500513),(2098,13020586143),(2099,878307482668359705),(2102,97019654687312215718232095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34454188c913e5 0xda4089879d1c1a 0x3cdc443834b06ce 0xf406081bd012a) (w 0x386c12340538666 0x12c1278e471282 0x14c2008d490432 0x3cdc027887d02ae)) (q (w 0x4f2027c03d012a 0x19b47064053817a 0xcac541413d85fa 0x2a0a09ec6bb027a) (w 0x44c3ce813d0582 0x4f679b86bb0182 0x224409e856d0fd5 0x4f679b88870d76))) (q (q (w 0x1ac11fc035011d 0x10046a48e470f3a 0xf479b804f027a 0xf60ab8333012a) (w 0x9f439481771b25 0x1c400487fb0422 0x38aa027c05514b2 0x280c02740718156)) (q (w 0x319406d887910ee 0x2222027c88b065e 0x2a0c33e85030a1e 0x155c038804f10ea) (w 0x21f459f8017194e 0x2d145f4404f910e 0x2cf4239849313ce 0x221c3628e2907e2)))) (q (q (q (w 0x140450d409590fa 0x1c402783d70926 0x4074715404f812a 0x2cfc2a385450a02) (w 0x21f4443804f002e 0x223c3628e2e809f 0x21c4484404f809e 0x1c6485884f1002)) (q (w 0x214204ac5211315 0x155a055c0f91cc2 0x3e62af886110ae 0x2ae72780ab1235) (w 0x24ca09ec4170295 0x210a127c85906ea 0x23fa12fc9431cf6 0x12144d042c19e42))) (q (q (w 0xcae13f862885df 0xeb42bb812d0ae9 0x1bfc3a68793075e 0xcce1ba870313ea) (w 0x17e21a5cb39002d 0x87c1c4c3cb078e 0x10063448e808757 0x1a4a20bc5ab0c49)) (q (w 0x274461344938b16 0x12962c583ed1b42 0x14861ea8ced1171 0x155e1d88a531a41) (w 0x20aa2afc2110609 0x17ae40e883502ea 0x323a303c6731285 0xe1c799466d949a))))) (q (q (q (q (w 0xe1e1c38cca8e87 0x7402184b30ed5 0x35b42318d950a2e 0x762108ac3151a) (w 0x1dae2db869d11d1 0x1fae65a8da107c5 0x17da17cc2f90285 0xe0c43147ef80b2)) (q (w 0x1a7c1884871938e 0x210c0b18890911f 0x232613f8b529177 0x250605980af1395) (w 0x268619780d502b1 0x280c00482731a89 0xeb478e83b106de 0x27ce07187c8936b))) (q (q (w 0x16a44314a1b81b6 0xf945ab80091946 0x34c44f18d1700aa 0x14bc295841d14ca) (w 0x2174648857710b6 0x2b0c36188670d8a 0x31743aa8a790e9a 0x1b1c42986bb10da)) (q (w 0x177c0a483511b76 0x10745758b328b53 0x21640368471028a 0x16a423b84811042) (w 0x1b0c43386c510ba 0x1d34546814906a2 0x214c35d886d18ba 0x12fc03441458d8e)))) (q (q (q (w 0x219459b8d631b5e 0x1b1442e8dbb028a 0x286c42786c310ce 0x2aac0a4837706a2) (w 0x1aec4368c5d0e9e 0x30ea0a2c6c710a6 0x358c03486570986 0x17f459b86a90a5e)) (q (w 0x2aac3a6873f06ee 0x3ad22d4cc5d0e9e 0x19455b806107fa 0x10745328d3113c6) (w 0x212442f852f1976 0x219c362885d10aa 0x26c35d886d0d86 0x250442c48498a26))) (q (q (w 0x1d3456188491b22 0x219462e875514f2 0x286c42781490b52 0x219c43686c710a6) (w 0x1aec362885d0d86 0x34cc59488688b53 0x1f242d4885b0156 0x31743a6873f028a)) (q (w 0x286c42786c510ba 0x1aec436837706a2 0x5160a486c710a6 0x21a41bc87030651) (w 0x1b1442e885b0cf6 0xddc1a88a1b109e 0x1b1c42986bb10da 0x259c065881c8653)))))) (q (q (q (q (q (w 0x21b41bb8a1b109e 0x16a636388530d76 0x13742708be50d45 0x3d42948b4b0ade) (w 0x1aec36284c50b52 0x52403443298652 0xca61948a1b109e 0x1f242ca867d10c5)) (q (w 0xa2400487f90652 0x219c0a2827304fe 0x214c50d884f0d86 0x3643e441458d8e) (w 0x130c1658bd88653 0x16a6427867b10d2 0x364424c0df0f91 0x1f220a2c145108e))) (q (q (w 0x5ec2f580cd018e 0x21740a28855941e 0x51636388530d8a 0x31e0bd80c70bd5) (w 0x1a42d48a4d0479 0x213c36386bb10ae 0x214450d80698016 0x17ae05780d9028a)) (q (w 0xfdc4ee802f0de5 0xbc3798bc090bf 0x19343fe46f387ee 0x1a743b58a4b1442) (w 0x3bf442c464d8d86 0x170443287810bfa 0xa44e885bd1aa6 0x1b1c50781230c9a)))) (q (q (q (w 0x21b4361886710ba 0x1aec42f8aeb07ee 0x37c3e486f30d8a 0x19ec33e886910c6) (w 0x2162326c7c9109e 0x11dc240882119c6 0x17ac32646f390ce 0x51650d814510a2)) (q (w 0x17ae6b184bf1b5d 0x88e139827f0445 0x36442bb8b4710b1 0x217e4da875514f2) (w 0xcdc40e85c902f6 0x1aec42b8339065a 0x1b0c43386c510ba 0x51418986c710a6))) (q (q (w 0x1aec42b885e9437 0x1b0c43386c510ba 0x51418986c710a6 0x31c6258eea90bf) (w 0x1b1442e885f02e2 0xca20b8c6c710a6 0x17240fc8e7d00ea 0x19320fcc14510c2)) (q (w 0x7e457e83298232 0x5c60a28a1b02e2 0x51419685a90c99 0x21640f187f88b53) (w 0xd140ff81cf1b0a 0x1b1c42986c310ce 0x21620e7c1450626 0x29e46c885770c46))))) (q (q (q (q (w 0xd0c2e489b50eaa 0x1aec42b80e3039e 0x214c361886710ba 0x283c2d481450626) (w 0x5c442386c70d8a 0x78e59b8864839f 0x1d3c1b78aed1556 0x219c42b89b51c8e)) (q (w 0x214c35d886d0d86 0x5c450781450626 0x73c3e486c70d8a 0x21a433d884e82e3) (w 0xe842e48d57066e 0x16a40e787c902e2 0x51434c86c70d76 0xe8457681e282e3))) (q (q (w 0x9641058cd906de 0x15dc23b847100aa 0x1d544fe8aab14f2 0x28e442c874d0e9e) (w 0x21b4362885d1e1a 0x9fc0a283130d76 0x5c400486c710a6 0x283a0e7c6c310ce)) (q (w 0x1b1442e81cf018e 0x1932063c6c710a6 0x31c3e481cf81c6 0x7146898862818f) (w 0x21644fe82570f76 0x5ec3fa82930e9a 0xcf4105884f103a 0x9fc0638d55065a)))) (q (q (q (w 0x1b1442e81710012 0x1b1c42986c310ce 0x22063c1450d3e 0x82c02a807304b2) (w 0x208431085f508e2 0x21942fd885908ee 0x2cdc3568d910aee 0x1d544fe8aab14f2)) (q (w 0x21741d6874d0e9e 0x21b436188670d8a 0x214c50181450626 0x215435d80c70d8e) (w 0x1b1c42986c510ba 0x358c65d8848818f 0x14bc362885d0d76 0x32ec4f94171818e))) (q (q (w 0x1b1442e86bb1ac6 0x48432680c70a5e 0x358c2958cbb02e2 0x14bc362885d0d76) (w 0x2d2478d40c7818e 0x5c606381450d42 0x216c5758bbb170d 0x21740b887c9023e)) (q (w 0x107435d886d0d8a 0x1bcc3e44171818e 0x1b1442e8171015e 0x2c0e741718d86) (w 0x1f241668068839f 0x5c457e823d039e 0x5c60a286c70d76 0x8f45f080b10c99))))))) (q (q (q (q (q (q (w 0x2a345c3885b023a 0x21b4362885d0e9a 0x31c20e86c70d76 0x26d40fc8008839f) (w 0x1b0c42b81cf1e3a 0xc4c36388530d76 0xca20e7c171028a 0x5c40e78afd065a)) (q (w 0x215442e4171828a 0x73e36388530d8a 0x2bf435d80b10479 0x5140e7817101ea) (w 0x27ca0f1c8490d8e 0x2bf435d823d059a 0x5140e7817101ea 0x17ac2bb41f98d8e))) (q (q (w 0x1f2416b82cd8de6 0x1b0c3aa8a790162 0x1aec11e86c510ba 0x73c0b880f515fa) (w 0xb5e0fc86c7028a 0x1fe46c280690f91 0x9cc14480090b92 0xb5c1d88f1d136a)) (q (w 0x3d457e81e303f2 0x219c42b81cf02e2 0x1b1c42986bb0d86 0x21a2034c1450626) (w 0x2ca429185251876 0x51434c80f5024a 0x1b1c4298a03018e 0x31e35d806910a2)))) (q (q (q (w 0x1b1442e86c30599 0x280c1d6875514f2 0x1b1c42980690d76 0x1f2406381450626) (w 0x1a6433d88691a72 0x280c1d6874d0e7e 0x1b1c42980690d76 0x215442781450626)) (q (w 0x1b1c42986c510ba 0x172442b8d2280d3 0x514034832d066e 0x2d32063cf1500d3) (w 0x18cc2dc41258372 0x774015826f028b 0x195416880c682e3 0x3ebc5e040c78986))) (q (q (w 0x78e0178d00839f 0x340403481df1e29 0x21ac52b80c70f92 0x77475440c780d2) (w 0x8146e941f98056 0x37f478a42058b72 0x28e2063c0c700d2 0x31c51a417982f2)) (q (w 0x17ca034c06910d6 0x1b0c09840c79dc2 0xa413542cd8c76 0x1b0c3f0889b03ba) (w 0x1cd416682bd0136 0xa1414486db1216 0x82c10782dd04e6 0xd641ab8c5d075a))))) (q (q (q (q (w 0x1c0c4fa8a930e9a 0x2448188990296 0x52a135c377140a 0x9ae1bb826b1d76) (w 0x19dc06f80d90fa9 0x33e42758cf0850b 0xb5e2fe88ce857b 0x2242194c6bf1eb5)) (q (w 0x39421a1c677050a 0x1b1460143458d2e 0x11c6361828486b3 0x14a45a7852f033d) (w 0x41c53c8f511696 0x3174135875501ea 0x19dc4dc896b05fe 0x3d6a0cfc16709de))) (q (q (w 0x250c0cf85238d7a 0xbfc14e829b1032 0x11c433b86c31122 0x1b2c55a419f84e6) (w 0x1af47ad85258abe 0x244e6827305fe 0x19ec04f858b0d86 0x9ac29145a98cee)) (q (w 0x12fc0b38f51020e 0xa6c0cf88191286 0x224417f85a9053a 0x27c2c589cd08e2) (w 0x67e33b86c30cf6 0x2d2c29483ed188d 0x21ac7a884bf13ba 0x9ac07a80f7020e)))) (q (q (q (w 0xa6c40c894302ce 0x25ac2388891053a 0x27c2c589cd1372 0x3d6c0cf86770cf6) (w 0x67e36182ff0d7a 0x3d6c0cf85250011 0xbfc2c589cd0d7a 0x19dc361867b013e)) (q (w 0x5a43ac419f84e6 0x18bc586426b85fe 0xbcc7a845238416 0x20646f5826b1cd6) (w 0x2ad415582a70542 0x1af47ad8523060a 0xd4433d809f05fe 0x11c433b86c31122))) (q (q (w 0x9ae004819f04e6 0x31dc682863504c5 0xddc7ad426387e2 0x26043b986bd1d76) (w 0x59c7a8810704c6 0x20646f5894305e6 0xa7414b82910536 0x27c17f819f04d6)) (q (w 0x19dc36188910cf6 0xddc75d419f88e2 0x250c135ca0b04c7 0x22447a881070d96) (w 0xbfc7ad84710cee 0x1b2c198429b8d86 0xa9e33b82a18d92 0x1b0c15386bd0535)))))) (q (q (q (q (q (w 0xbc68542a788e2 0x30b41f145239a0a 0x33d434985288a4b 0x27c17f82a7097e) (w 0x14a2153c3510cf6 0x14422d4c4bf015e 0x2e722e4d00d0d92 0x11dc24e8ab91cca)) (q (w 0x34c2e487330d92 0xbc2de84ef081e 0x16a43ea83f71c1e 0xbfc25f852901ea) (w 0x27c2c586771122 0xcc414d45a98cf6 0x16a436586c90d7a 0x11c433b86c3054e))) (q (q (w 0x40246d088d68537 0x5c1f8846d2006 0x23ac4f39000854f 0x1c5a153c017054e) (w 0x1ba455586531872 0x306c3cf87950cae 0x2ae47ad83770aea 0x1b2c36486bd1286)) (q (w 0x12fc297819f09de 0x25ac4dc829b054e 0x27c17f86770d86 0xccc7af419f8cf6) (w 0x3c5455c894301ee 0xfb46248b3f0d96 0x11c4448819f13ba 0x14bc4668969136e)))) (q (q (q (w 0x25ac4dc829b054e 0x27c17f86770d86 0x3dc618419f8cf6 0x2746248ab91e2a) (w 0x22440cf84770816 0xa6c153852f08e2 0x19dc361896b1372 0xa8433d809f05fe)) (q (w 0x27633b84710d86 0x5bc44480cf1eed 0x67e17f867d02be 0xc7414dcc730f29) (w 0xbfc04e8a3e8543 0x102e363905e813b 0xf6427e84b90ee9 0x17261bb86b48b53))) (q (q (w 0x14bc2a982a10ae5 0x1aec21689c7145a 0x256c4d484ef18aa 0x21cc33e89790902) (w 0x12fc5e787db013a 0x19ec04f83510fc2 0x10745cb42a185fe 0x45441d834b1b22)) (q (w 0x15bc3d080d90196 0xf9429783d70d76 0x277470785db0eea 0x21cc4bc84810542) (w 0x12fc4ad87e1013a 0x266c33d809f05fe 0x25043d042a18cfa 0x12fc7078bcf0fb6))))) (q (q (q (q (w 0x67c14d8d2c8ae7 0x28b46248863063a 0x315435d8429138e 0xa842b984ef0a0e) (w 0x256c4d487e106a2 0x266c33d809f05fe 0x2d4514419f8cfa 0x1a5432987db0fca)) (q (w 0x13f433386bb0b52 0x2741a8819f07b2 0x27c17f84bf0fc2 0xbfc3f086c50cf6) (w 0x67e36287e0816b 0x1b1c49d429b85fe 0x1e7c3ab85c90543 0x15ce06c87a0863b))) (q (q (w 0x417c06c80cd0f41 0xa6c4cd86c71faa 0x33633e82ff0fc2 0x2cdc14383010455) (w 0x32441d682e71cf2 0x269c04e887306ee 0x2d454485350cfa 0x1ba455582a105fe)) (q (w 0xa863cf87950eae 0x120429a80cd1b22 0x1aec4e3829b1336 0x25e4544809d10e6) (w 0xbfc3f080b50cfa 0x140c205899a819b 0xbfc3f0850b0cfa 0x172617f89fa8b53)))) (q (q (q (w 0x3f542f5c10704d5 0xbfc05a8a891112 0x19f42e489c71276 0x6e420a86a28c43) (w 0x12bc16a8a550f0a 0x1f6c2fe8cf10ca2 0x266c29a8873208e 0xd4404e80cd0d8a)) (q (w 0x27c69c80b51512 0x1b1c49d83770cf6 0x17244e382ff0fc2 0x37c6f344158cfa) (w 0x1b144cd86c70c42 0x105433e895b0b92 0xbfc04e87e11a72 0x3dda20ac67b013e))) (q (q (w 0x142c2d48575063a 0x266c29a841509de 0x2d454487e10d8a 0x19f42e489c705fe) (w 0xbfc20587e0863b 0x1ccc2b986208817 0x19f414d899b0d8e 0xa6e17f87e1019a)) (q (w 0x2224083816913d1 0x14d424b83eb013a 0x199c14d8a9d1336 0x19ec04f87e1063a) (w 0x2a2406689a912b6 0x17244e382ff016a 0xa842bb44158cfa 0x2a744cd853508ee)))))))) (q (q (q (q (q (q (q (w 0x1f8418e86670536 0x26a44ad867b013e 0xbfc05a8a89019a 0x2d633e85c9138e) (w 0x105405a80cf0815 0x26a414d8a9d1336 0x199c066867d12b6 0x27c17f87e1063a)) (q (w 0x1b1c1a140b58cf6 0x237a14dc149019b 0xa862ce8c2300ee 0x308a18ec69d0c01) (w 0x1daa205cd0f00f6 0x1dfa1a2c34509ca 0x22c44518a7706ee 0x1aec45687bf0fae))) (q (q (w 0x36467a840b068a 0x19ec04f867d0e4e 0x13f405a809d06a2 0xa6c17f81490686) (w 0x1c744514415899a 0x1efc3c8874b0fae 0x13a467c44e594ee 0x133417f80b501be)) (q (w 0x36467a4415882a 0x16a66878cfa8ae7 0x1ee43ab87f51a19 0x25cc35d89a50c32) (w 0x13f433e80090b52 0x142c41a809d133e 0x2d42b98985133a 0x105433d809f06a2)))) (q (q (q (w 0xbfc0a483430a06 0x1be0378da28b93 0x300c4078c631a19 0x102c35d89a500de) (w 0x2d433e85c90e4e 0x254404e899f09fa 0x5241a18503133a 0xd12205c4cd082a)) (q (w 0x19ec04f840b0b16 0x5241a180b5013a 0x102e35d8de6868b 0x10561f88d0f0a49) (w 0x1dfc631806f1019 0xd1406f8e570902 0x29dc4568377016a 0x22d445187bf0fae))) (q (q (w 0x102c36286c711ba 0xd1472b80df01b2 0x15cc04e81490686 0x19ec04f8351016a) (w 0x346c351406f85fe 0x1aec0d3806e8817 0x36406f81490686 0x33d426684a280df)) (q (w 0xe6c0084525897e 0x2c432940118732 0x17263c585168ae7 0x15da30cc6c91239) (w 0xe5c51b462195f6 0x8a419d8d408c47 0x31c7128c3e8c5f 0xe9459840c7843e))))) (q (q (q (q (w 0x10742978bdc874b 0x149a31ac52d0a52 0x27d420e879312ca 0x18d407a814d0ffe) (w 0xbc0148b088a4f 0x193654a8f4c8c6b 0xbf218dc31b0749 0x3f2a060c0c1067a)) (q (w 0x16f217ec1d903b6 0x239a0fbc20303ee 0x77470a4203891a 0xd9c1218e3c867b) (w 0xe960ed82691c4e 0x38c06d832f1145 0x1a860b084388d33 0x8940d980c916a1))) (q (q (w 0xb145ed40c9865e 0xaca112ce271efa 0x1fcc04b87570752 0x3c62162c6870d52) (w 0xea635487530d06 0x389a343cb090011 0x38c41146b58562 0x210c33b882701b6)) (q (w 0x131c6bf46f38d8a 0xebc04b83a88e2f 0xea66a9809e812f 0x1cd629885331559) (w 0x1244616804d0821 0x20d46818f728823 0x153c62a901c8eb3 0x33cc04f47738aa6)))) (q (q (q (w 0x1e463f585da8f0b 0x20d21bcc379013d 0x16c47e47f98de6 0x16c4c0481d9002) (w 0x5a44d148219032 0x72241dc8911032 0x1644ea89c70502 0x195632a809e8393)) (q (w 0xf141e384991291 0x148e12885228933 0x1dd2424cf1712b5 0x103c59f47758a06) (w 0x107453f4855802e 0x27a2f8c5f10be6 0x36e404f45f394da 0x2166328809e90af))) (q (q (w 0x1f8442dc0e31fb9 0x774014827090bf 0x137c61548658faa 0x2192434c6b309bf) (w 0x2192436c85f015e 0x217c4368131162a 0x219610f885f90b6 0x1d603a80d70fa9)) (q (w 0x52403a8343121d 0x21b643287a280eb 0x37cc467c06b0fa9 0x68a436c07510da) (w 0x35844b5885f0052 0x27a46fc0750106 0xe3c1b24965962a 0xa646f580f3058e)))))) (q (q (q (q (q (w 0x2244130828f052a 0x22ea079c8cf00ea 0x233c03a89430196 0x18bc7da42618d9a) (w 0x3d3c0b2886b1086 0x86413089a30662 0x26e402a80f310be 0x1d44488865139a)) (q (w 0x206443689931302 0x36c09840f391be 0xd9635f89da84c3 0x161c6f785f70f71) (w 0x217c10582611182 0x237c40c88cf01e6 0x1544c0886d1326 0x1d44488865139a))) (q (q (w 0x194c4348a1880eb 0x98416984c309da 0x3ce03a80790faa 0x9840798c6518f9) (w 0x1d603a80790faa 0x22e466986b31855 0x3ce16986930ca2 0x2ad2130c8ef16e5)) (q (w 0x19464d0862f8d8a 0x2684541485f941e 0x57403448658d8a 0x1944507886502bb) (w 0x160c7c94651941e 0x21a63ac882a90cb 0x9161228243176d 0x1fde3fd81630fed)))) (q (q (q (w 0x1fdc0bb8167103d 0x1fde02a825482ef 0x21b6083837706ad 0x30ca467c38f1c01) (w 0x57c51d48df86ee 0x268655e809e92f3 0x269e19786cd1571 0x26d643e80671291)) (q (w 0x27a308c6111121 0xb2404f44bf897e 0xb2e165809e8593 0x27a334c669013d) (w 0x193c04f466f8cde 0x194e329809e8c9f 0x27a2c5c58b013d 0x18ec2c849e9949a))) (q (q (w 0x1926324809e8b23 0x27a263c63b098d 0x12e404f464b8c96 0x1316262809e8973) (w 0x27a261c4c3013d 0x199c04f42cf859e 0xb4e169809e8ccf 0x27a168c2d1013d)) (q (w 0x18ec2c749f39672 0x28165b6809e8b1f 0x27a50dcbd7013d 0x19ac04f4a21980e) (w 0x28a65fe809e8cd7 0x27a454c8a9013d 0x1a5404f48b99172 0x236646c809e8d2b))))) (q (q (q (q (w 0x27a51acc0b013d 0x209404f49dd93ba 0x2396472809e904b 0x27a520cc45013d) (w 0x2e6c04f4a4d981e 0x2136426809e94a7 0x27a52accf5013d 0x347404f42f385e6)) (q (w 0x81e103809e94af 0x27a532ccd5013d 0x334c04f4a6d961e 0x2a566a6809e94ff) (w 0x27a54dcdfb013d 0x349c04f4abd9c1e 0x2bee70b809e95db 0x27a57ecb95013d))) (q (q (w 0x310c04f4a37946e 0x2c56749809e961f 0x27a25ec4bd013d 0x320404f4b2999e2) (w 0x2ce65f2809e9667 0x27a5a2cc35013d 0x34e404f4b479bc2 0x103e207809e9693)) (q (w 0x27a5a6cbad013d 0x1c6404f4b519926 0x23ce31d88f28e33 0x270a120c241013d) (w 0x18ec7d649c38c76 0x2db631d8f2c96a7 0x3f925cac63b1d9d 0x300404f4b978c76)))) (q (q (q (w 0x2eb67f5809e9737 0x27a5ebcff9013d 0x18ec16c4bd99b3a 0x1a4e349809e85b3) (w 0x27a098c63b0261 0x109c04f4017802e 0x2f3e5e7809e884f 0x27a5eed00d013d)) (q (w 0x15a404f4a2d945a 0x15b62b6809e8ad3 0x27a5f2d01d013d 0x26fc04f4bfda04a) (w 0x2bfe57f809e937f 0x3182470c63b11c1 0x39cc04f4c018c76 0x1996332809e980f))) (q (q (w 0x27a11dc23b013d 0x1ef404f4a119422 0x302e632809e8f7b 0x30ba607cc6b013d) (w 0x18ec5f94c278c76 0x30be657809e97e7 0x27a4f6c9ed013d 0x176c04f403f807e)) (q (w 0xd2e1a5809e8bb7 0x2522f1c5e3013d 0x230404f40958c76 0x2ac6558809e9183) (w 0x27a1bdc37b013d 0x149404f42a7854e 0x188e311809e8a4b 0x27a252c4a5013d))))))) (q (q (q (q (q (q (w 0xe1c04f47438e86 0x124e249809e870f 0x27a2b9c573013d 0xaf404f47eb8fd6) (w 0x102e205809e857b 0x27a61acca1013d 0x148404f466d8cda 0x73e0e7809e8a43)) (q (w 0x27a099c63b0265 0x18ec38b4225844a 0x1c5e3b9809e8c77 0x27a3b9c791013d) (w 0x3cc04f479190aa 0x3ce11787ba813f 0x138e009800b09c5 0x1eee1ca86b310b1))) (q (q (w 0x215653f81a306d5 0x52406c83431135 0x30e61978a7f81be 0x2b0c00e83ff1ad5) (w 0x15dc2fe87931dfa 0x23fc48589091222 0x23e444c890111fa 0x30e200ec6790cf6)) (q (w 0x19f466643ff8d8e 0x4640a487a119ba 0x1aec6e94c3981be 0xffc1d086bd1872) (w 0x6c40da81a7021e 0x46406f81b30342 0x4640d181a506ce 0x18cc3b54c3981be)))) (q (q (q (w 0x9b40f28f171cae 0x37c08c81a702a6 0x54e0708c39078a 0x54c1b1867b0ca9) (w 0x333461c83c9034e 0x46606f811901c2 0x1a8a0a9c4bf1ae1 0x1dfc458436389de)) (q (w 0x31c1b787d702a6 0x29dc2b688b50f7e 0x1aec60f86c50d86 0x1f647d487a1115a) (w 0x19ec1a180d9034e 0x46406f81490cfa 0x30e6070889a8233 0x37c08c8c3b81b2))) (q (q (w 0x310e3748fa68233 0x50a622c6791245 0x189a623c0a9024e 0x3862612c629184a) (w 0x5ec3ac4c4b8912 0x23f23accd4b1cbe 0x3186484890b1dfe 0x1b4e00486d31935)) (q (w 0x406c64d40a18142 0x1b0c48580a11212 0x241447d8c551222 0x1e54555879f0eae) (w 0x142c413816f0aea 0x2404277852f109e 0x28609886bb0a06 0x23fa632c5fb0d51))))) (q (q (q (q (w 0x16545da889b1642 0x1e4c400863f151a 0x34b413982891836 0x24441c182e50a82) (w 0x213c2778c8b0d76 0x21d42858d2f0142 0x4c428189010232 0x4c464d8131197a)) (q (w 0x1d5c3698cbc8143 0x1aec4888d2d0f3e 0x140c413890102de 0x28442784ef0a16) (w 0x1aec09840a18262 0x852369c91102df 0x9fc1418b3701f6 0x1ba4555835506ae))) (q (q (w 0x1e5432e86411216 0x306c0f786c30f3e 0x8cc17281311a5a 0x13bc48181750a82) (w 0x28447a884f06ea 0x140c09840a18da6 0x3bda050c0a11202 0x1b1c09840fb87ae)) (q (w 0x28605088f702eb 0x8563398503121d 0x2b406282f106d1 0x135c05081170282) (w 0x28c2278c54815b 0x2b41c79029027e 0x24147088d9909ae 0x28e050811711f6)))) (q (q (q (w 0x28c62485070261 0x28e05088fb120a 0x28c056c50b0261 0x315435d80fa8147) (w 0x85447d89050262 0x2b0461f890885cb 0x24361890b024a 0x23dc48888010fde)) (q (w 0x3d40a542f18d8e 0xbc4026814309af 0x2ba43cf870b0142 0x4c462a89d70f32) (w 0x13bc05188ff1222 0x241447d82151202 0x2acc53088f685e3 0x7440e86c7010e))) (q (q (w 0x1b0c54c880106b2 0x113c22d8455009a 0x2841788bb70092 0x1e7c3788c8b0a6a) (w 0x241447d8c5513ae 0xb94488813109fa 0x23fc413816509de 0x12610a89010146)) (q (w 0x242c20e8e79025d 0x23dc31f86c31992 0xdbc1c58dc50d5a 0x1e7c3ab81310a6a) (w 0x4be4eb87951556 0x20040e281470b79 0x1c2412e83e504e6 0x82c033846104b2)))))) (q (q (q (q (q (w 0x7455985f50012 0x2a6448588fd0902 0x115c22584590d86 0x3154097804913ce) (w 0x322c09887311586 0x14d44eb879f0f26 0x209c0b282e51222 0x241405188ff015a)) (q (w 0x240405084ef11f6 0x30a00ec875042a 0x226a024cd890b02 0x1db2051c0d30196) (w 0x194a061c5fd0842 0x58c43a412f8562 0x209c36684d311ee 0x209c2698cd10146))) (q (q (w 0x23bc00c40a38146 0x3b4c659414791ee 0x23dc4778c5685cb 0x12e454e42f18146) (w 0x5a1acc4ed2006 0x27d421c44558262 0x116636281308873 0x116e3a78aab0d51)) (q (w 0x3d4083855b11fd 0x1b4e2a580168ab7 0x14143f08c7d06b1 0x1b1422c88fb120a) (w 0x308c2ad8ae48de3 0xd642be8b4f09f6 0x1d343f08c7d13ea 0x23ec48286f105e2)))) (q (q (q (w 0x116426988750146 0x1afc48888f50d9a 0x28c505455b8d8a 0x15f647a84d310ea) (w 0x28c25f84d70a51 0x11642a584d310ea 0x88a26bc57d11fe 0xc6c024820b011a)) (q (w 0x242c14482831002 0x1b4c28286c90b0a 0xbc418983230316 0x2a4c3a68c5718ba) (w 0x23dc26b870313ea 0x28c47d89051206 0x156c362890f08b2 0x12664c86cd11ea))) (q (q (w 0x1d32111c0c7189d 0x1b14051810b0872 0x21d436688f70512 0x42e364890b09a6) (w 0x241c51a85db1b91 0x2cec2e185fb1212 0x16143e08ae105de 0x28c47d85050872)) (q (w 0x244422c84d310ea 0x20c362890f0d7e 0x117c36688f70512 0x62c364890b090a) (w 0x152c22a40838216 0x20e362845f0106 0x31a085d0030fc1 0x17f404b418b8b16))))) (q (q (q (q (w 0x109c1b7818b1212 0x244405188fb0c1e 0x12435f86c5121e 0x1b3447b828908b2) (w 0x20c47e86c91216 0x10745bb89088637 0x23a454c88e70b0e 0x31f41ac8581169e)) (q (w 0xc6c46a87ef0f72 0x20c47e8675120e 0x21d405188fb120a 0x243c485891109a6) (w 0x116435f86c90d8a 0x1a3c70489be8107 0x338c0858a9919f2 0x2b6a085c49b18fa))) (q (q (w 0x17dc3e686270d16 0x290218dc0a304fe 0x27c252889b07ee 0x24142fe89090b16) (w 0x42c6db43599216 0x23ec48282510636 0x1b3447b84d310ea 0x20c400890f1216)) (q (w 0x1afc488890706b2 0x116402486c90d8a 0x3aa476a84268217 0x12422c88fb0e4e) (w 0x2f5218dc6c50d92 0xdbc769809703a2 0x1b3447b89110146 0x1b24362890f1216)))) (q (q (q (w 0xd3222ac0490d7e 0x9cc13885c10416 0x16540ee83f71496 0xc6c2c38455084e) (w 0x20c400890b11f6 0x2424362891106b2 0x12435f86c90316 0x32c477431b88b2)) (q (w 0x213404f836f0bc6 0x1ac44d86d3084e 0x42c46a831b00e6 0x1b3405188fb06b2) (w 0x1afc36489110d8a 0x20c40084590092 0x1b144878675120e 0x20e04e8f688093))) (q (q (w 0x254207cc0f90d71 0x52085c00f1fb2 0x22d218dc8b502d2 0x36458c435981a6) (w 0x2f9433a890688ab 0x1fac3f044a5920a 0x15342a884a509af 0x129648788fb120a)) (q (w 0x153652a80b10f09 0x23ec2a8cc550fc1 0x156e25f8b4b120a 0x242c4008ef30125) (w 0x24e48284810906 0x156c2becabd1135 0x1f6c2a6878505a6 0x140c35f8a1a8ab7))))))))) (q (q (q (q (q (q (q (q (w 0x1f822c0ca4d097e 0x1994288840f0b76 0xbc4ee8581149a 0x12fc2a68a6d01a6) (w 0x24445d48d2c8bc7 0x213c07a88750bc6 0x28c6cc85291626 0x160448084ef097e)) (q (w 0x15f22f1c54d13ba 0x12fc47d8b4b18aa 0x24142a6878505a6 0x16045b589008afb) (w 0x29b443a8abd09de 0x14bc2a680a3023a 0x16ec252855a8ccb 0x286c59c802f0062))) (q (q (w 0x226c25f88a90afa 0xb4e2a6878505a6 0xb4e16980f50cc9 0x240422780931731) (w 0x160451883e311fa 0xfcc01384ef149a 0x29b40148abd07de 0x28b42f1841d07ca)) (q (w 0x1e14179854d05a6 0x9e48288fb0146 0x244448585411fc1 0x15c428886bb0d86) (w 0x23da049c8750146 0x2ddc48586cb04c2 0x1ecc3a68c990146 0x28c0a5870313ea)))) (q (q (q (w 0x34c04989010a06 0x10a421688fd1212 0x9c2c383d707ba 0x14a407a8a2d083a) (w 0x21d46cc884f157a 0x2bc2049c4bf1626 0x3d42c58d2515ba 0x34b448842618a52)) (q (w 0x27d448587930d7a 0x23f446a8eef0bca 0x9843ed842f1cea 0xa451680270146) (w 0x21d46cc884f09de 0x2d3c48084bf1626 0x2af447d89050126 0xea421685508127))) (q (q (w 0xbc516890511f6 0x242a169c031157a 0x3ec47e86c3156e 0xb4c3ed826115e2) (w 0x24043c98b9d08ee 0x128c0a5804913ea 0x24c06980df10ea 0x2c0148abd09de)) (q (w 0x14a407a80270146 0x12fc2948cdb097e 0xd5c32b812e8127 0x28c47a837d1836) (w 0x30c443a412f9222 0xd2c07a812f023a 0x312455488d7109e 0x1ba4240852f097e))))) (q (q (q (q (w 0x36d44808ab70f3e 0x23f447d89050126 0x3882097c0a309de 0x12943d181a7005e) (w 0x137401381290ade 0x141c20788fb1b6a 0x2414049812f07ae 0x2ddc26b890884c3)) (q (w 0x45c48889f3083a 0x161c130884f0aaa 0x2adc3c98aef004e 0x23f447d8db51202) (w 0x24c1eb80a309de 0x9860978507120a 0x2ddc3f0858b1211 0xb4e48585871222))) (q (q (w 0x15544278eb71981 0x1e7c385802705a6 0x240455b879315de 0x13bc47e88fb1b6a) (w 0x142441385070146 0x23d44828093025e 0x30e2097c90b04c2 0x2bc618887501be)) (q (w 0x4bc20e834b01ea 0x14bc051890b0902 0x24140498db51202 0x21d2097c8fd11f6) (w 0x1c2c07a84d30296 0x36d448085750f3e 0x13bc05188fb120a 0x2442130c0930a5e)))) (q (q (q (w 0x213c2aa86cb05e2 0x27c466080a31702 0x23d41308b4b18aa 0x1e7c3858757097e) (w 0x24146da89010aea 0x14bc27780a311f6 0x51a130c12f0126 0x52c0a780430d96)) (q (w 0x112c62a89f1104e 0x1d5c47c88991206 0x15d43cf86fb0e16 0x23ec4828db51202) (w 0x24c29784ef0146 0x51e09784d310ea 0x20046db81cb11a9 0x32740a68029005e))) (q (q (w 0xd2c47280f5034e 0x9842698875028e 0x1c2c01388fd025e 0x36d448085750f3e) (w 0x13bc05188fb120a 0x2be2097c0930a5e 0x1c2c01381a701b2 0x36d448085750f3e)) (q (w 0x13bc05188fb120a 0xa402a80930a5e 0x23ec48289e7081a 0x226a097c12f0126) (w 0x12fc5f487db1282 0x51e0978abd004e 0x9860978abd19b5 0x19403086df0afd)))))) (q (q (q (q (q (w 0x118c234857508f2 0x1c1c4fa87770f26 0x3644278844285a7 0x1e4c3f485770aea) (w 0x2b0c4f18bbe85e3 0x213c2aa891105e2 0x235433688f51702 0x226448182d31dde)) (q (w 0x24c29780a311f2 0xfec47e85df07ca 0x51c4ee858b07f2 0x32c413809b083a) (w 0x9c0d380d910ea 0x27cc67686530cae 0x4bc55e88fb04c2 0x2aac35542d3897e))) (q (q (w 0x23d45c0837d0e06 0x244456588d50cda 0x24040248549109e 0x194c43a865705a6) (w 0x10740d38ced01b2 0x23ec051826113e6 0x24c2978027097e 0x4bc4ee83e5157a)) (q (w 0x3232130c14711fa 0x364443a890b0d86 0x1fc43858a791702 0x28c3558c1b0fe6) (w 0x24040a388fd0a5e 0x3124427837d167e 0x1f6c1f68aa91222 0x241409789dd004e)))) (q (q (q (w 0x3302169c8fb0126 0x195c32982b11c86 0x213c25f88f505a6 0x244459f89011892) (w 0x9c3ed83ed1552 0x24c482812f13ba 0x226a013c26111f6 0x2af413080270f46)) (q (w 0x242a013c147025e 0x31540984093859a 0x32f2097c90511f6 0x16a464541478902) (w 0x239c2c842618cf2 0xf7424b826107e2 0x134c6db42619916 0x9fc64d42d388be))) (q (q (w 0xb4c2de81c504b6 0x2adc3cf873111aa 0x322c34e84e90146 0x24c10a89010262) (w 0x339468942d389de 0xa043cf85c10e62 0x154400856b0612 0x28c2778c2304c2)) (q (w 0x854480890511f6 0x322c46a812f07ba 0xb4c47e40938126 0x3b4c6bd40938126) (w 0x2e6444d88ff083a 0x17042db83e518c2 0x1c9c60f85fd16be 0x2b0c24089090b22))))) (q (q (q (q (w 0x23f44858ab70f26 0x1a3c17242618146 0x87c063833d087a 0x2adc3c98ac304c2) (w 0x322c361890b0902 0x1aec48880a311fa 0x1cc6118c8a84c3 0x3ec363819704c2)) (q (w 0x2404050890509de 0x24c09783dd042a 0x51c47e40ad815a 0x76056801c828f) (w 0x2e72056c1151135 0x23f4361890b0902 0x241405180551846 0x23d4645810707ba))) (q (q (w 0x24040978875003a 0x308a0cbc4ef042a 0x122c47e880100e6 0x2dfc361890b0902) (w 0x13bc0838c8b032e 0x85448089050146 0x21d4049812f07ba 0x51a0cbc01d11ea)) (q (w 0x326a0a3c47709b2 0x1172130c0a318ba 0x8ac216864118ca 0x2d52115c9031212) (w 0x16445e2876b083a 0x13411585df0bfa 0xddc14382891002 0x98436388f71952)))) (q (q (q (w 0x142c41382511222 0x2aac37480a10aa6 0x1d5c361890b0f2a 0x24c0a385790f3e) (w 0x240427780a3025e 0x65c47f8c8b042a 0x7635d801d11ea 0x11243cd831d0159)) (q (w 0xf5c4828c8b003a 0x23fc09780a10126 0x762698131032e 0x268a049cd970f0d) (w 0x23841dc40a19da2 0x2d0c4a2412f865e 0x19cc4dc41479406 0x168c57e86c5032f))) (q (q (w 0x3e44de42158b3a 0xf6c1b7837706ea 0x1b7207cc5a10b46 0x26b433985fd058a) (w 0x1b146ec88d31372 0x169453580090d7e 0x22dc2d0859f0b3a 0x3e417f895712a6)) (q (w 0x7040dd8d4b1242 0x1b244d88215037e 0x1b146098f591bc6 0x352c2ce86c91362) (w 0x3e60df81c10376 0x3e448286c500ad 0x19c070888681f3 0x167460a80090be2))))))) (q (q (q (q (q (q (w 0x1b0c0cb42158b42 0x6fc33c8e688457 0x241453581c10376 0x9862cf859d0cf6) (w 0x2bf448286c300ad 0x15e2d1859d0456 0x8ae36186751371 0x14d421085c90e89)) (q (w 0x12bc4c4897706aa 0x3bd45768d0f0562 0x26b4108867313da 0x16842d180091bb2) (w 0x24841bb80f91332 0x6ec4698d4b00ae 0x1b0c4dc81c1037e 0x3bd2162c59d0456))) (q (q (w 0x2e60e089ed0172 0xb14535809d1209 0x167c2ce822b1352 0x15e35e80571242) (w 0x2bb44bb8eff1311 0x95c397877918ee 0x16e42db81c507ca 0x26642cf85a30b3a)) (q (w 0x7040dd8d4b01f2 0x8ae02b89b1037e 0x84411586bb1825 0x16842ce8dd9135a) (w 0x8ae0df80091242 0x16742cf8a6b1f3d 0x7040dd81bf0172 0x8ae11586bb1372)))) (q (q (q (w 0x6ec36c80cf0eb1 0xb1607c81bf0382 0x65e11586bb032d 0x27b416880e30fb1) (w 0x8ae7b382610172 0x315c2ba831306c5 0x1fcc3f8875714f2 0x262429a82c5166e)) (q (w 0x168c2ce8c1315da 0x26c407c89990b3e 0x65c469837700ae 0x6fc0e081bb1a96) (w 0x98411589ad1242 0xb4c53580b885a7 0x2e62cf859d04c2 0x241406b80dd1541))) (q (q (w 0x9fc38e855f0db2 0x8ac4d680b90012 0xf6c490819711a6 0x254c2c983e107be) (w 0x7040dd8d4b12ae 0x26c407c8999037e 0x1b945f740b980ae 0x1aec18988d31472)) (q (w 0x352c2cf85a30d46 0x26c40df81c10376 0x1aec4de40d780ae 0x2adc3cc8ae917de) (w 0x26b416280d709de 0x31dc4bb8481042a 0x19cc33c89b91352 0x167c2d1859d15fa))))) (q (q (q (q (w 0x9fc05c80f91332 0x6fc0e081bb1a96 0x3bea06bc0571362 0x26a206ec5350bfa) (w 0x35c482867d1072 0x109c43040d78012 0x234c3bf836f0706 0x1c9c35d898912ee)) (q (w 0x26e44d48aed18ee 0x2bf448286770cfa 0x35c60a8261135a 0x16842cf85a30b3a) (w 0x7040dd8d4b12ae 0x26c407c8999037e 0x26e202bc0b900ae 0xcbc48286770d8e))) (q (q (w 0x152c551405780ae 0x3f6445a40b9953e 0x3e6663857681af 0x65e35d8aa51121) (w 0x6ee05980e30f39 0xc3453b827f18b9 0x1f5444f8495007e 0x19d43a68c0b0972)) (q (w 0x58c0a789f50cf2 0x23740da88230f42 0x28bc0d888a31a46 0x2cc1e4847500aa) (w 0x35427380e3065e 0x1aec4ea41bf80ae 0xc4c1398ada8383 0x5dc10acf2904d2)))) (q (q (q (w 0x31440d188a300fa 0xcbc05983c900aa 0x6ec0df80d501c6 0x41c28f41bf88ea) (w 0x19e452389228457 0x3f1c20b42619eba 0x23ac1fd8f570c56 0xf2413084b907c6)) (q (w 0x98602b819b08ee 0x10bc44f89291161 0x2f440e2831104c2 0xc4c20e84af0bb2) (w 0x1cb45748e3105c6 0x21c11b89f50e9a 0x16426587070dde 0x54716827d08ee))) (q (q (w 0x1bca043c32f1146 0x8de3d4817704ce 0x8dc1e488dd010d 0x6fc6168473065e) (w 0x6ec27380e301aa 0x8ac50540878166 0x38c1e48cf6837f 0x21e04380090166)) (q (w 0x68c451821500f9 0x8dc043805518a2 0x6ec19780b30792 0x1efa043c0d501c6) (w 0x28bc56d827f0d86 0x19e425c421580aa 0x23743d08473092e 0x2cc27380e30792)))))) (q (q (q (q (q (w 0xd3c0b1821500ae 0x6c445181b51046 0x6ec19780b30792 0xc4c04380d501c6) (w 0x2cc1e480e31e52 0x72440d408789d6 0x51c50189128377 0x7261408bd0828f)) (q (w 0x250a0ddc1bb1221 0x3c142bb4215941a 0x107407c422b901e 0xc4399847508ee) (w 0x19f43d040318052 0x33ac80180f99136 0x21c05983c9092e 0x8de02b84b909ce))) (q (q (w 0x263c57b81690391 0x1f820b4c881101a 0x21c27380d311ba 0x14d43d841c98792) (w 0x53c53b841d0e06 0x22c418d803f0bf2 0x6c40d381b3116a 0x72403e8a590346)) (q (w 0x8dc05984af0792 0x6d402b805501a6 0xfe1e480d30166 0x379c03ec64b10b1) (w 0x11cc47581a719da 0x2cc1e480d3007e 0x15c25c85df09d6 0x267c68c89de807f)))) (q (q (q (w 0xc629a80308393 0x38e40e481690376 0x12bc4fd80091cca 0x23ac01783a9046e) (w 0x1ccc1e484b909d6 0x2cc043803f01ca 0x17bc772416980ae 0x49416a807c8377)) (q (w 0x6ec76e86c10bbe 0x12e41e4873311d6 0xc41ad407d80ae 0x12bc086807d1512) (w 0xbc1d482371cca 0x39d4275802908ea 0x21c01f80e502d2 0x9f45ba403f8166))) (q (q (w 0x244440d894500b2 0x19ec47f407d908a 0x6cc0da88f282d3 0x21c1e480d30362) (w 0x6ee02b803f0166 0xc40e4c67b1221 0x8de33d89008063 0xfc25781690062)) (q (w 0x2cc04381bb01ca 0xc601f808702de 0xc40ddc67b0145 0x17e2018c03f010e) (w 0x10bc01481a3034e 0x2cc1e48031162e 0x3414645403189d6 0xfe2c8808718a2))))) (q (q (q (q (w 0x1e02130c031097e 0x108c20a42678052 0x400c2d28c510a1e 0x24b2162c3c909ce) (w 0xfa169c995037e 0x2d409d403f8062 0x19dc363883a85ab 0x2cc13380f885cb)) (q (w 0xc413084eb010e 0xc601f84b9058a 0x15c1e48fff08e5 0x11cc2469020807f) (w 0x143c07c403f807e 0x2cc1e4803f0052 0xc427584e7010e 0x1afc3648de6807f))) (q (q (w 0xc401f802904c3 0x12e201fc3c90166 0xfc2398a9d08b2 0xc427580870792) (w 0x19ec269403180ae 0x244c51d8944807f 0x214c49b893d127e 0x99e0708030810f)) (q (w 0xf2407cc8dd01f1 0xc406f82670166 0x2a94487403189ce 0x2cec5ad8eb08167) (w 0xfac1ad82678916 0x43443990471512 0x13a427f83b6858b 0xc45d042f180ae)))) (q (q (q (w 0xc6e01884ec8613 0x23fc47a8eb91221 0x21d418ec0a31202 0xd3e6158652867b) (w 0x5d21b1c4c7002d 0x1b1c3f0437d865e 0x15c62a8d7e87b7 0xf742a9836287bf)) (q (w 0xf8602b83e286c7 0x2aa21f1c05713e1 0x15c54e43f980ae 0x103602b8b4e87f7) (w 0x28aa207c0571705 0x15c1db441780ae 0x108e02b8a20876f 0x3152006c0570019))) (q (q (w 0x15c4f3443d80ae 0x112602b8c488887 0x2c7a225c0570fd9 0x15c6c4444f80ae) (w 0x11a602b88d688b3 0x384a246c0571c05 0x15c6fc44a580ae 0x132e02b8ef0898f)) (q (w 0x23ca26bc0571c91 0x15c61144e780ae 0x13ae02b8c8289d3 0x184a24ac0570929) (w 0x15c2b644ff80ae 0x144602b8be48a1f 0x329a28fc0571bfd 0x15c250455180ae)))))))) (q (q (q (q (q (q (w 0x156e02b87868943 0x3d1a2b5c0570b59 0x15c24b456d80ae 0x15f602b875a892f) (w 0x2f7a2c0c057112d 0x15c67d459380ae 0x167e02b8bda8b3b 0xa9a2d0c05719dd)) (q (w 0x15c3f542a780ae 0x4602b80108b47 0x1dca2d4c0570f21 0x15c38b45ad80ae) (w 0x4ce02b81328b6f 0x138a112c0570449 0x15c6da44e380ae 0x15e02b80928b93))) (q (q (w 0x35c2049c5911a09 0x25541d645d9898a 0xcb401783108bc7 0x184e0188be88be3) (w 0x192e33b86c312d1 0x2bc2332c43d0c25 0x18de03c88a70c6e 0x1a2e2c58c530b45)) (q (w 0x16b224acc790929 0x1e3c57683e109c2 0x1252270c58b1452 0x1256217861307e2) (w 0xf061e083bf0e75 0x253a2d6c67d12b1 0x21ec0b586b98d8a 0x37c3a546d3925e)))) (q (q (q (w 0x3092369c6d301b2 0xebc1d8820d06fe 0x2bbc3ab8a430f82 0xefc5bb85fd0f72) (w 0x258413f88a50786 0x1b6633b867d0c96 0x1b6436ec6bb12d9 0x19dc4b4892f0da6)) (q (w 0xfdc0eb83a88da7 0x113410e81a309ae 0x236434a88c107c2 0x162c33b896914ca) (w 0x19ec2d6895d0776 0x25a20ebc8db0da6 0x75c10ec6770d8e 0x24542af86dc83af))) (q (q (w 0x258446d827f03ae 0x82c22645ad8c96 0x25b434a830507c2 0x257435d88d90b16) (w 0x874497827f0b5a 0xb5433d867712d2 0x192c4b082ff0776 0x75e0eb891511b6)) (q (w 0x167210ec5030c25 0xc162c58613149a 0x10bc22786fd14a5 0xfcc1db444f897e) (w 0x1aec06345ad80f2 0x350c2c08dd28da7 0x87c35d8b451aba 0x10320c5c58b0316))))) (q (q (q (q (w 0x162c3b542038406 0x251c4ae861307e2 0x1ddc59189e316ee 0x1aec4b683c10f12) (w 0x25841e183bf077a 0x19dc4b4867b0c96 0x15321e0c67d12b2 0x10f236cc58b0316)) (q (w 0x201c30980731722 0x1f044f18ac1128e 0x2ddc3db8aef0ef2 0x25b449786d912ba) (w 0xf044a586bb0d8e 0xf0c1dd83bf077a 0x19ec325896105fe 0x19f44ac867712d2))) (q (q (w 0x19dc4b486b903ae 0xeee6fe8eac83af 0x23e407180db0e95 0x11dc61841d783ae) (w 0xefe14b826e877b 0x1ef21e0c5350d09 0x23a21e1c36f01ea 0x192e30983f11bfa)) (q (w 0x103e216840f0a51 0x1c2c1d88ce9029d 0x37f468246b98eae 0xfc47fd86128dbb) (w 0x3f3408f81a08dcb 0x135a1d5c1d90756 0x27422f8c5f103a6 0x1b241d4858b11d2)))) (q (q (q (w 0xfb41f046ef8d8a 0x1bbc1e2858b089a 0x2ca237ec4b90de3 0x374c2ee830f0446) (w 0x2684364861f036e 0x1bc445c83d9089a 0x88e37e86c50b16 0x389413681b71b4d)) (q (w 0x10c423586c90c3e 0x2d444d0822305a2 0x22e41ec86ef089a 0x1afc362858b0de2) (w 0xfdc26181b48447 0x1b1421187df10ae 0x1afc37783c50b16 0x135c02b8cbe84db))) (q (q (w 0xb441658da90442 0xfd44f482610d8a 0x22e46c786c908d6 0x28d413683d907ba) (w 0x88c37783c50b16 0xf74364820684c3 0x88c13085ed0d7e 0xfdc26181a284c3)) (q (w 0x1bbc1e286c50846 0x88e13082230d7e 0x41603081050299 0x275a130c1d1077d) (w 0xe3c287426d8dc6 0x143a02bcd9700ae 0x90c15642d1919e 0xa40d843bf970a)))))) (q (q (q (q (w 0x6dc1cf82010226 0xf5c12883bf0372 0x1b2435f818f009a 0x29ec5c2420187a6) (w 0x1b241008bb70372 0xf741eb8251031e 0x74c0064201809a 0x74c6fe8a9a83a7)) (q (w 0x1adc56741d395f6 0xf2441181a102c6 0x1e74451865501aa 0x43c08980f50d1e) (w 0xe4c0e982cf065e 0x28dc311836f071e 0x10bc2298eaa83a7 0x32ec090442396de))) (q (q (w 0x33dc7f441218a56 0x10c602a88ad0f3a 0x156a0cac1952031 0x87c3588d5f195a) (w 0x114e24e8ce2889b 0x21e2235c9390295 0x5dc415880502c2 0x21f4833882e82c3)) (q (w 0x1776009810a82ef 0x20a22f6c9eb1aa1 0x1d5c25883b11622 0x1a9a258c9d70f3e) (w 0x187e29a89d714e6 0x188e0be88ed155d 0x12fc2ed8b410819 0x53c773814a8d4f)))) (q (q (w 0xb0c75346b783ae 0xea61fb83a88587 0x3c244b346e3805e 0xdbc1c68397127e) (w 0x1bbe35d8f74871b 0x1bba378ccc51679 0x1b3449f46ef81c6 0x1b5452f8163133e)) (w 0x25f4446883f1b7e 0xdfb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(2,297137347494770285183347638311),(3,18943649122957368540276134029824450600),(4,1425454),(6,98967590600839),(8,869298643206906003),(10,80274013601808),(11,121510666289266),(12,29233222134314316329596799643072931738253860741130),(13,411078048925822023393198867443441444667426),(14,119309226369078),(15,15532473782929018912775),(18,109962371203209),(19,120408737988662),(21,127008760782983),(24,1728719),(29,864778000343892001),(30,6899870500373311791134),(31,12215115891),(34,827043686533867342118183862342),(36,123707273224246),(39,123709890478110),(41,56826413324833400894414988),(43,576936582046189323273158901874),(52,1277980),(55,788217349924118560),(56,4868357715826667284900997350473759),(58,1116995523670302840),(62,5111642644107039784110822957252639),(65,1117025211222769719),(66,111225787599529900205940815),(67,41875550224953371713215537228148113440),(69,136355213721630),(71,53199119357155448965939336),(73,1053969320290599027),(74,126458467868762),(75,309521583996838996413585424416),(78,16173719607),(79,1117016964952383602),(80,9298276029017134923869),(81,12214255649),(82,15532527832722422530067),(84,8117414157133615882380),(85,8043618172539943247899),(86,8080493645739030790198),(89,5030488226035647576346263380418592),(90,15435522103),(92,8302021228702559617179),(96,75264635128894884081279129),(97,309519165923762285324668370958),(99,9298240006267967332527),(100,614088988804170544003790758022),(102,12952461342),(107,8265006123021551845409),(110,2535581007247682051848164851703840),(119,34154552733062029826465806),(121,91277921235013572783104045),(124,7969925791630234894470),(125,1117015867454496920),(126,37782879876059936313393181),(127,117570471193471488694116358),(129,111234457600773039487164461),(130,10551947481160811274251),(132,1044962120432017454),(133,8265019652512937033761),(134,126458871070816),(140,12550791327),(141,8080538682834816122944),(144,8117553791813754798236),(146,1080969475833340048),(150,25942769225122153660669548427196984680334556897306),(151,58337607614447471222325363),(152,16644489331),(153,8523409193479026483315),(154,309521584070553912365539541018),(155,986395533462945950),(156,13020618923),(157,126456320933946),(158,3394610782210772688922),(162,1085494518957351078),(163,1135012671697158205),(168,138550747119740),(169,1053962723153625202),(170,788217906391629969),(172,864778000343957537),(173,123709622419576),(174,85766269313055),(176,864778000075456545),(180,119858982183002),(183,16980033651),(184,1085494518957334663),(185,8855365002463449587776),(186,12953501811),(187,878307491057958945),(188,279803768576604373966018437152),(191,7600900817820719300686),(192,32342344757422828875407377),(193,6125797787819870336855373083172906),(194,136354475810912),(196,7121285486749087408281),(197,8855495628299160641650),(198,66498041368780108440174737),(202,37222603128312774286405205482049486984),(203,5131840852932020230212804009000990),(206,932352336927637648),(207,15436882102),(208,106663836270726),(209,106664104706182),(210,106664641577094),(211,15234908294),(215,14905419600110310195234),(216,106663970488454),(217,106664238923910),(218,106664775794822),(221,12214755361),(223,3357676757270472687647),(224,136905304801392),(225,107214464712872),(228,138550679928947),(229,1085463728604979342),(231,9298276030116109803634),(233,6899906535768206827634),(235,67),(240,819750800968704134),(241,15503999111),(242,8486322025257252274310),(243,896344759624742151614636867626),(244,102266863403066),(249,9298240006265819816070),(251,127006882013353),(252,9150666051479267565703),(253,124807925784691),(256,37389000026608583168143160737224859695),(257,8670983143870552391874),(258,9150666051479267647654),(259,76171182131349938308202610),(265,309519165923766780676683456544),(266,708176663915698833782136045665),(267,10994736881380184383498),(270,136904701649103),(272,102266259734699),(273,1058472921126355058),(274,8892371076209278574706),(275,128655344124075),(276,7121285482350571135129),(277,871585958248666644077842006032),(281,4612122915974116999197),(282,64475265903537215234865257122017591328),(283,123157517066336),(285,16376160370),(286,76169411027718040785748122),(287,435807185773817442327222927495),(288,1058472919582482546),(290,544757696995631995089851752600),(291,76171182140358783877128334),(292,5111711971772808855189187672096916),(294,309514329630174494103362068497),(295,7600923335263932358715),(298,309512515282083774287235506190),(299,11142342363015744405542),(303,792356585627693820366824071199),(304,1085494515534733454),(305,86745039536134485736423450),(307,309519165923789312967666040849),(309,309512515282083773737479692314),(310,10588994101595125514272),(315,71032730821593108833255558),(322,16644300855),(325,2271877479334687806636249575604240),(326,873804443132747949),(329,279803768724178326555627741209),(333,12953313335),(336,8523418198480466337951),(337,72845455256526777952116878),(339,8892371096552592654450),(340,8892371075658583056529),(345,792351447766887042228163149856),(347,8855446047466539458593),(350,571996609321662459771211530354),(351,11289920815357093109778),(352,8043618185727237677083),(353,6863017558367844589683),(354,41875550224955186282680709375343329312),(356,102816485367922),(357,99517816004722),(358,16174727283),(359,102816619585650),(360,562081301574764766021884788850),(361,623987673119747942697870295071),(362,126456320933943),(363,37783101309053012942479389),(364,8523413677836462268531),(367,12483747898),(370,8265010626621044351009),(371,114859759342597481028821024),(373,517249969341432039186687935647780430217282),(375,13577312604387052888081),(376,119310904402062),(377,124259512262770),(378,1080966727188471920),(380,66497598520821549844570252),(382,100617059360889),(386,8671010159969080557682),(388,14497210569),(389,131953677353072),(390,16107626608),(392,102816686727334),(397,14497210566),(398,623989487689348263511924850719),(403,2434136757675242939008448914014232),(404,136354542829692),(405,13577312604387119996975),(407,1581239),(408,9150593972440189042721),(409,390660774542806199975480254115423709274138),(410,8301958157414907936913),(414,623989487689348263517159555126),(415,869298093518168209),(416,106115288629401),(417,16643448862),(418,977368534273679392),(419,8855419042361449373723),(420,1116998273120780440),(421,995408780903792754),(422,34156139382775536758947882),(423,76171477175660780352585842),(428,123155571163232),(429,138553901629564),(433,8154411253364453253266),(434,136354542354552),(444,1032479775902164654429017956383),(445,309519467786282299260091490318),(446,1581171),(451,869297544567799922),(452,15772180650),(454,5132043906836160480282465047666713),(458,1139535512979595432),(466,69823841746828046554751146),(467,7362824205291480153206371719323709),(468,1058472917166252146),(469,71032730817071915745009831),(474,986395533261389980),(475,977397681265098894),(477,9150666051477120147631),(478,7711175922554130128922),(479,326705636228948679571119993354664251891852),(480,37783396411922195417628704),(481,842273743283134491),(486,1040455772629557383),(487,14794739153262386675778),(493,15436619958),(495,616557615696794525398805446802),(496,116561924391106),(497,119310703411353),(499,1468229558448218118),(501,126456052187152),(508,1139532216458084546),(509,1013426478418354370),(511,1581215),(512,1621353596187115559),(517,75264635327072511286788210),(518,123709622419650),(519,71032509456153477933236378),(520,62569475050789542951002254),(521,8855446081008154804368),(522,69823288434587174737920102),(523,9150666051479267770566),(524,37222805922695227471906260298668179487),(527,57491443542417847953778846112267059206),(529,76171182131347190535807111),(530,7343049349592778218679346689310730),(531,7158183480144126066802),(533,34154552733070276230897678),(536,7600932343567262728207),(537,128656686547147),(538,4612095891075535970329),(539,128657491869899),(540,1860030078961049617),(542,136903761952962),(543,5276061569846257909791),(544,15200626076826045120544),(545,121510599205058),(546,6715317473095985897526),(548,995415927595483293),(549,98968060395688),(550,1058448728514576526),(551,9335110967619881549938),(553,132505043869831),(554,15033688160),(556,1013426478418247825),(557,1445724207648178236),(560,12322785372643577421855),(564,121510599155912),(565,2213875024315052974106),(568,16174538807),(582,842273747646120104),(585,1058472916428152946),(586,8892389116448727490754),(587,954878033860771985),(588,132506252238926),(592,1085484072456175761),(593,66499000698567076326113426),(594,6899906535768945041562),(595,15033966688),(600,30908242676918713102727459530913218592),(602,9150593986187708924039),(604,14295916658),(605,8855274878243026100282),(606,1121511768487010418),(607,14698569842),(609,14161174642),(610,120410684416114),(611,7121294495597609738408),(613,65893098771575330949005467),(614,1859743),(617,12215115830),(619,98967590625448),(620,1040451924406165709),(621,106664104779910),(623,1135043461982658749),(624,8892389116448727384178),(625,1121523314701467795),(626,41875550224943698609323945795846004768),(627,819754099772031091),(628,1040450825162973326),(629,986399382491603098),(636,34155733486838173420216345),(639,1013430327245922507),(646,1085494515534741673),(647,6936818041063652671602),(648,8523382169133691535474),(652,8855491084563197567006),(655,1013431426757443741),(656,124259109224562),(657,1040455772629549103),(658,66499000590478486111666290),(659,542281209391555010140188172302),(673,2515266406971510306941989988876316),(678,1017933924792713330),(680,1013431425616593053),(683,6490925728341436600939762757861424),(685,810744151738220686),(687,37782879758955350617096239),(688,792727004046802990),(689,34155069282441135797829663),(690,4169319980767075622929),(691,12986944727088460570656),(692,58639839069354975934070898),(693,8080516178031825715357),(694,98967926169768),(697,134154512654450),(701,7707909931336695836263705259753531),(702,579423948580465087207121109137),(703,123314123386405014953541657),(704,98967590600871),(705,9298086840439994327101),(708,194621209362531),(709,129208120270962),(710,68613440138143526198296711),(711,15436898419),(712,15705333875),(713,72844680538322124993282214),(714,1040428282691068039),(718,8523413692131724148910),(719,1085466478256726191),(720,8670956116774357254286),(721,8671010165468115255410),(724,8597196169774670299250),(726,977397681264910471),(728,111527207249060129654824974),(731,75264155662188647130833010),(740,1013431426891849922),(741,1771099123350495289358),(742,13282196222757367775272),(743,136905372786883),(748,8634062628074497925234),(749,990912329041854578),(750,1008913531800895521),(753,8296297847301297351307029624668192),(754,34155733468823774910742559),(756,1013430876397371545),(757,37782289463144991911313439),(758,41875550185329618828039415127968317470),(760,9187320822454533054599),(761,1139547609016713330),(763,238046415151118),(768,127558852403335),(771,136352327688256),(772,1860030079967690783),(773,307042076882487431396084695084),(774,1139543212648317098),(775,9150666051477992497287),(776,9150296712870456139806),(777,15503917263),(778,9298212975317508284491),(779,7969939295831846011032),(780,132503634182202),(781,1135039063399415980),(782,1135037413930401981),(783,37783211994024354503131168),(784,34155991763780352531103776),(785,34155733486830477442940945),(786,297137347494716231541116469282),(791,123707944517696),(794,128655344132231),(795,1085494517682266247),(797,539807146944924219088103948403),(801,517286689366230118061172669833153459150879),(803,1044962122378109074),(804,134705409581170),(805,1117024664487059639),(806,11621714496409299034126),(807,134155586912370),(808,105563720744993),(809,134154512908402),(810,124258908258418),(812,309519165923793816569373777949),(815,1012669107979486760398422941730),(816,1040455772629491847),(817,13724918087124272185396),(818,1121523314701467842),(819,136905641074802),(820,136905640812658),(821,139103389261938),(822,71031550081329411241590898),(823,134704470073458),(824,1135043461982658740),(831,1751966233396035638),(834,37783396411922745173442592),(835,1053944578527313966),(837,72846451641946876092629106),(839,1022419930287661190),(840,1020099166546597742856454406176),(841,124255217016946),(842,136904366006386),(844,1499200),(845,100615918239774),(848,1288072926217838609),(851,8670983145520625107058),(855,10551947470165694996494),(856,1058448728514699406),(858,1040432681274695731),(859,122414291183444772698456095),(860,130872677081342682534772767),(872,14351864145614343323654),(873,9187559541825710022831),(874,86447051251231685653946400),(875,297135835857880420980431011864),(876,72544220187044316632703090),(877,14315123789751604543522),(878,127007486042278),(879,15089733908562725388294),(880,15089887040847405711394),(881,129208119517298),(882,127008694198414),(883,8855419053355559501905),(884,3547451),(885,34156139261156903793066016),(886,18943669410329915909079727572120764447),(887,139104328147056),(888,8634116677870653325454),(889,15100739608),(891,3449113),(892,3514649),(893,3547417),(894,86447051467429761434648623),(895,3416349),(896,3023135),(901,3547423),(902,14794739135668052885538),(903,14499591248083033849922),(904,1801505829297111094),(905,1765477032278147126),(906,1819520227806593078),(908,990912327095312498),(909,136354475171936),(910,20771479611373918284407259527203119136),(911,1121523314097250473),(912,3219755),(913,454634856505781752285016908601761049657410),(914,163425616307353245215308726278),(915,127008761045127),(916,19647258394225192691040270),(917,990912328102273183),(918,3481903),(920,3547439),(921,13960339591),(922,117269494288334069109948482),(924,3383607),(926,614054529363309102598229131288),(927,3383611),(928,911198830801286066893874798640),(929,869297544567668850),(931,62569069307998211073687698),(932,3350845),(936,194065950040078),(939,3547457),(942,1837534626316075062),(943,14647165200672710262850),(944,3187015),(945,14942313105852063088706),(946,15052993570294320398402),(947,3219811),(949,1080990919330308294),(951,3219787),(954,9187514500330804592840),(955,3481935),(958,34458075586179676921987090),(959,571966081251154743316013768764),(960,1053962173465280654),(961,113808983597131),(962,124259512238194),(965,3514715),(971,1058448728514674830),(974,86871217586206),(976,126453636186214),(979,105565398384704),(980,1008911880251637793),(985,3416427),(986,32342381650910976496230442),(989,9334903784442890092658),(990,846779546565034098),(991,131951194325104),(995,1040455772025577647),(996,85771705958428),(999,8006323821136413188122),(1000,297140974714950986839901093940),(1001,112736502093620529255030818),(1002,136349240836216),(1003,128652659441770),(1005,15705358563),(1006,7121294485151041167390),(1008,16644882614),(1009,12886204480),(1010,12483764403),(1011,37783211994004011390222362),(1015,1950084479322415121),(1018,96718234826095207838384153),(1019,354088633525081903613127950367),(1020,10201333784),(1022,1053945129088696474),(1023,24181431311140196295327758),(1028,8634062628076712738963),(1029,1080977169931051089),(1035,106692315775975040398090319),(1040,9150512881256066441231),(1042,69520134538887693346340978),(1046,9150638968849547518027),(1051,1040455771018895529),(1056,38884462527692584542482336373040078880),(1060,15570853990),(1061,1884353),(1062,990912325082046578),(1066,7158183480143924740210),(1067,9298276030114096889970),(1068,134155586650226),(1069,16644497528),(1071,864778000343236641),(1074,7707939643711617773690042519765057),(1076,1008911879848075288),(1078,94905288935630121780789279),(1080,9298194926832661831741),(1081,131956831862896),(1095,1121524412870746278),(1098,1058459725644046478),(1101,100065357119542),(1103,102264380375098),(1104,126457663111246),(1105,105562915258432),(1110,113259496652878),(1112,119856566419546),(1114,123155101302880),(1117,9150296712871999447073),(1119,23879015370781403396653070),(1120,124257364500594),(1121,109412398870107956041179215),(1123,8634058125577939419334),(1124,279805884528870633537433624608),(1125,9298240006267967611082),(1129,1135006073687965820),(1135,2535585955985303166299219354181646),(1137,1414190210337841178),(1138,986399381619105906),(1140,9150666051479267909830),(1143,1116998272919207993),(1144,8634116677870720508108),(1158,107212048482320),(1172,27506087995559712257204238),(1184,129207314800787),(1194,123617277192009961460531234),(1202,842266599142613106),(1203,2398346975798534291481),(1212,309519165923789306921090277405),(1215,34155991687204313848209440),(1224,264946977058585738679398121486),(1235,16644579424),(1241,1288079523287638041),(1242,927848736225615887),(1247,70729318626425204192100466),(1248,2292152473388800892537029227970585),(1249,16644882547),(1250,86446239810705904330080287),(1253,1058466323049865370),(1256,14497136807),(1259,12987070831177367224352),(1260,19647110820264355939172366),(1262,120411020378226),(1264,1080969473349263407),(1266,9150571435200397492344),(1268,873801144060657778),(1271,594245071879327059109264850984),(1273,120410080493682),(1274,3383583),(1275,2629919),(1276,869297543829495962),(1277,16980426934),(1278,3383599),(1279,9150621011629736509529),(1280,69518842983037269615321177),(1282,1017928977057505394),(1283,871584749913088801011032358944),(1284,103366643630123),(1285,1288079525166710815),(1287,1008911880251736097),(1288,75262790449983911955054706),(1289,8264979067335235330075),(1290,9150621011632421322785),(1291,15348200029416728420384),(1292,12617998483),(1293,9298276030116244635762),(1294,851282596369686674),(1295,8633859946850014077069),(1297,2810212435535938036314063761064562042285187104),(1298,12986944725439260139551),(1299,16912736380),(1302,120960977551474),(1305,1116991675178483827),(1306,1062978720179503218),(1307,846779546565165170),(1308,11806425149669892284448),(1309,309519165923789306921090285597),(1310,1734183115005916078094),(1311,16175120566),(1313,130868618297737561342558240),(1314,23878683261842879380979743),(1316,1103511113872875695),(1317,1044962120431952007),(1319,1013423728900579470),(1320,9150296712868308394014),(1323,9335174021861613166706),(1325,37783101309046414865981457),(1326,10403045406),(1327,1288082821822488590),(1329,19647258443765338347929626),(1330,1121520564580032626),(1331,34154552733070276633559054),(1332,1771099121151472033806),(1333,1044962122311065775),(1335,176473763995662),(1336,2398346971950310744078),(1337,3121505),(1338,1139513522008596634),(1339,138548264091772),(1340,3514721),(1341,1080969475833340078),(1342,106390084321065885076414496),(1343,16644489375),(1344,31738103154494604124217358),(1345,136351656951838),(1346,1292586425543950368),(1347,309520072249192106574746091552),(1348,126458468417626),(1349,707150362641645626),(1350,3383643),(1351,2892123),(1352,240188176272918688670088126495),(1353,3416379),(1354,9298276030114432434290),(1355,7674566194725924208775),(1356,127007553347786),(1361,14765744323),(1362,36574175444396339576037408),(1363,136353267761230),(1365,3416445),(1366,14315123807345938333762),(1368,8670811988390866919538),(1370,136352328237120),(1371,12987016787981637378080),(1372,136354475720800),(1373,1040445325121503367),(1374,120411019862130),(1375,19647258394225192422604814),(1377,3383631),(1378,2892111),(1379,3416411),(1380,114363102470286),(1382,1085494517078286505),(1383,2398346976348357255194),(1384,9298240005718076661856),(1385,1040432130981970062),(1386,9298140911124588765262),(1387,37782289463144991978422303),(1388,15503745190),(1389,2398328957551801262094),(1390,7711175920355106873370),(1391,66196252509633430609363084),(1393,7342856270845887489854323978526750),(1395,72543814295617704243101838),(1396,3481969),(1397,1135030266030686301),(1398,134155586986098),(1399,3383659),(1401,94905289007684416478355482),(1402,37783211921949166198521888),(1405,842274297670066290),(1406,1099002566443196530),(1407,842273747041992818),(1408,8855279414832968810608),(1409,9298275992726473170974),(1410,102816283836477),(1411,106664775852166),(1412,1053944579131490446),(1413,1116976274834137143),(1414,9150639005139001606187),(1415,842274297670320242),(1418,138555109695602),(1421,96218408665131),(1422,1116999922856960055),(1424,120960977428627),(1426,103915594293390),(1427,96218677321870),(1429,279807093454649707523289243680),(1430,9298023808193931911324),(1431,14698438810),(1432,52174511276858908223245567086349860904),(1433,8338770595064497520754),(1434,1080943079768596527),(1435,14020088508102268911676),(1436,128107802738802),(1437,13577366650333239574576),(1438,127007486197902),(1443,9003065053099081228402),(1444,16375767154),(1445,120410617782426),(1446,1121520564311597170),(1448,1058472919582457970),(1449,126457662562382),(1451,309519165813032273038830600224),(1452,113812541137055),(1454,104576695564619044209549341),(1456,7140022254965532469084536254709792),(1457,1013430326775750810),(1458,6715263390866586460175),(1459,1302552),(1460,1292586425544015904),(1462,136353267212366),(1464,3394610777814538125343),(1465,11806479192865420607517),(1467,13356005721448725102666),(1468,873795096478564498),(1469,134702725243050),(1470,1139513521471742109),(1471,29319698112917294823981070),(1472,1288061931168718877),(1474,515043509127709532471063355532),(1475,12765709902292852490266),(1476,1013413832088191132),(1477,8855364983771751915550),(1478,9298140900131283918875),(1479,1139539913509396685),(1481,1040445322906624081),(1482,6863017558368448749683),(1483,126456723038272),(1485,1017933924591100018),(1486,3579064711049474465818),(1487,13577312604388730871887),(1489,111225344855148633803726895),(1490,12987052816778052313120),(1491,8276094665860160089353458796740640),(1493,12765561280205473407007),(1494,74962293205203111694614642),(1495,13577366650333239771216),(1496,34155991687204313848217632),(1497,8006585039263870746655),(1500,8265006121920630620221),(1501,1562802403186180128),(1502,136349642842136),(1504,14497235079),(1505,13825925198),(1507,13893189767),(1508,100957333674368742474727496),(1509,34156139369260889183813712),(1510,102816485187731),(1511,1017928976990388338),(1513,74961665912330613857763511),(1514,747675611052908593),(1515,76171477238698530349047922),(1516,76171477063055943375306866),(1518,8634067138824910782578),(1520,12550856883),(1521,1008911880251703329),(1523,869297544366366874),(1525,1558361475721683018),(1526,9297816612368999489627),(1527,111225787599529898595065903),(1528,11806353092076122865689),(1529,126458870521952),(1530,14020088509751939129436),(1531,14496194631),(1532,8855365002462174257199),(1533,9298167939323516395550),(1534,107214867447922),(1535,136904701657289),(1536,6936818044912748806259),(1537,1080987069696835665),(1538,1117024664621359281),(1539,1121511768352768114),(1540,8634008573885799587975),(1541,12550856818),(1542,1058472916629209118),(1543,846779546564870258),(1544,309520072839559989372977274906),(1547,37782879903088132489469969),(1548,16644882615),(1550,13960241230),(1551,1121523315976298665),(1552,4543769840547211261093262703976465),(1554,61146921975065661993044060364001869858),(1555,6899902032168378056819),(1556,76473192009125538680750227),(1557,1135043461982617789),(1558,113813212414094),(1559,1121516714007257202),(1560,3579082725447983947802),(1561,2535585955985303143781221217329166),(1562,1013430322950365298),(1563,127558852821063),(1564,87420973400118),(1565,10671407158),(1566,2031846),(1568,279803768724232379098615513114),(1569,1950152650922614810),(1570,126456320385082),(1571,544759510679549847462653173900),(1573,18777373921608059924054163248659177506),(1574,932347937874485393),(1577,1085496717980852429),(1579,11806479192865622130720),(1580,990912328638898323),(1581,1116992773347090489),(1582,11806479192865622065184),(1583,14020088509201847689301),(1585,309519165923712737481087778833),(1587,1715921489766907935),(1588,1589820700200534047),(1590,309519165554827403299379216415),(1591,100953275877079429279244362),(1594,57128644878783260614418486),(1595,127558852821199),(1597,1058470170803519662),(1598,136353335009462),(1599,1121530463204868153),(1602,76473192153242926384005267),(1603,2398324453952106733582),(1604,123616834470152191827386402),(1605,15436529779),(1607,1058448728716075162),(1608,309514329630138468605683433504),(1610,869290946491195534),(1611,70730204169238078947467406),(1614,3579082724898160984081),(1615,123615100291544634567647238),(1618,122407096840658888262115334),(1620,11806208973589042167833),(1621,122105197422654854925770786),(1622,102816485294234),(1624,1085463728873414798),(1625,1058449279075868826),(1627,282280555164973319511150526504),(1628,896312544523829383),(1629,120960977551507),(1632,12214255646),(1633,15827815375332908326944),(1639,8670987648019868377263),(1643,1040428282691272873),(1644,103366643761299),(1646,1499166),(1647,10551947455322220896270),(1648,711654512695975969),(1649,114363102011527),(1651,120410617757843),(1654,13020586118),(1659,873794544776364166),(1660,8523413684433464967302),(1662,8670987648569691291822),(1663,67707557569739948162424879),(1665,10671554584),(1666,127008761307302),(1667,13893132430),(1668,136351723749400),(1669,8523413689381267292294),(1672,1630414672719790122),(1674,542278794823679445675146977338),(1679,927828394320977935),(1682,8634067138824709456076),(1684,7600896314770914394139),(1685,8855274911783164182555),(1686,12987070831177165439005),(1687,8264852999535111446559),(1688,12322934001327489499150),(1690,7600923336362504347663),(1691,13577312604388730609711),(1693,837768498281513018),(1694,986391134678106271),(1695,9150422813657874776121),(1697,1040455770481967273),(1703,842268247806033966),(1706,102816753819818),(1708,104576031409769848825667615),(1709,127008760971335),(1711,842269349196808334),(1712,927828394523099279),(1713,1135026963334570077),(1714,9150566928848098377817),(1715,138553901154419),(1716,111234162421339913628229664),(1717,12322906976431257542726),(1718,12322906976431257542670),(1719,18777536180887004683810397234389057567),(1721,37781330205429360616488985),(1722,1058470170803527855),(1723,296760455348854359558339797074114439807007),(1726,8855301933380122583070),(1727,7969939295830436675730),(1728,14020088509750865256508),(1729,1040455770549117063),(1733,11812593799),(1734,129203220455454),(1736,12987016787981905813536),(1738,12765628834750780792858),(1739,128104850071694),(1741,1117024664621359272),(1743,9298140884736309698590),(1746,8265069173412978876431),(1749,1288046537804562457),(1750,70730536080009972552138919),(1752,8855364996965891448886),(1753,8043428983966091583535),(1755,7600878300365559554063),(1758,123707541356602),(1759,8855364983772758269967),(1760,106696854030842772377174048),(1761,1288108115019161625),(1763,4543735157975533664551676160458777),(1765,7464550728467797728579036809797680),(1766,15385147569556775731260),(1767,309519165923789313519502458912),(1768,13356005721448725102634),(1769,9150666051479267508390),(1771,106664910217350),(1773,8523269561548874834054),(1774,873798944769171598),(1775,72846340961464289745772680),(1778,1139516269445447713),(1779,9298240006265819512966),(1781,1116991675178483832),(1783,13355924648408021327914),(1784,119857371906203),(1786,819742004003143814),(1790,1859767),(1792,124806650757288),(1794,136351723962488),(1797,8043627195683057156252),(1800,990912328102273181),(1802,8670811983992216232071),(1806,12282216478),(1807,127558852329607),(1809,86871217659934),(1811,1040432681274720431),(1812,136354878177310),(1815,136350045986846),(1816,292764765259030545),(1817,1040437628540108969),(1818,66195846802871445708161179),(1819,126454440845342),(1820,126456052301854),(1821,1040418382992457758),(1822,8375664084311025746090),(1823,123707273232414),(1824,1139513522210095258),(1827,846779546028318867),(1829,136355548913776),(1834,8265123242997524987979),(1835,1769667),(1836,32342160285471893740584991),(1839,1008905284121591904),(1843,225322920576877649162462814222),(1844,1035926881885814886),(1850,129205167054983),(1852,11806425149670160719904),(1853,11806208974138932191257),(1856,1621361843598065703),(1859,2914801762269296590879),(1863,67706967192906584519057504),(1870,122408351372412926619615298),(1871,11806461196059701379097),(1872,123315045737123898500644930),(1874,106664977424518),(1878,74962256293718161173700783),(1879,1040445877024596103),(1881,1058466873409659027),(1884,37782510941179011878092831),(1889,1860036677842763807),(1890,1445705512124678175),(1891,27505460743210812423012383),(1894,86441553765684210439553055),(1899,3579064711049474465806),(1903,96768164479022),(1906,932341341542989959),(1908,194073399132191),(1909,842269349196734606),(1910,127558851551271),(1911,1288072927291637791),(1917,279807093454708262015361998880),(1918,34156139369260889183739936),(1920,34155991763780352463994912),(1921,104576695564622343550132250),(1922,9298140877039728304144),(1923,9298239962829606625341),(1924,8855419025868774957083),(1926,279803768724178326555694850080),(1928,309517351944682983435171766286),(1929,1059696320886729280101571313679),(1930,136351656935452),(1931,15571148995),(1935,981886983952621703),(1938,66196547657538609962229900),(1939,8080601732130087682126),(1940,873799495061749894),(1941,23878388113937700028153887),(1943,8523413682784197525638),(1944,127006680727726),(1948,8855491110951476633678),(1949,873801144329461894),(1951,9298212975316300472413),(1956,100066162270238),(1958,10551803340134145040398),(1960,136354073067610),(1961,7600896314764337471503),(1963,8855491099955487432747),(1964,74962256293718160435437736),(1965,138555109589116),(1966,128658296430698),(1968,129204831371294),(1969,136349105971216),(1970,136351656837136),(1972,136351925583930),(1973,869295894763380881),(1975,8855301930079440609313),(1978,136355549462640),(1979,126456052252696),(1980,981883686357368922),(1982,1040432681274704047),(1983,9150566947541339070491),(1986,9298275989428407902297),(1987,9298275991627162722397),(1988,9298086840441269624910),(1991,9298240005716868702286),(1992,136354878570574),(1993,940910601039015841510602686524),(1995,37782510941183409924603935),(1996,869293695673106552),(1997,136349106462736),(1998,8043649714780571410522),(2001,76170370064718250629636177),(2002,131956831314032),(2004,932341340804628614),(2005,1117024664487215311),(2008,9298212957725321977899),(2009,777488611213829415970521333810),(2012,2535581004225145997741678519263246),(2017,13614206068893428342816),(2020,9150458864453045862534),(2021,126456119214201),(2022,71032730672954528108855430),(2025,1139531116342124698),(2031,136354878382214),(2035,37783396411922745173434400),(2036,95662813470735),(2038,1085468127255675049),(2046,13960339651),(2051,16711950531),(2056,74962256293718161173397638),(2058,1053962723153625235),(2065,6862837375893064073265),(2067,1414215499172503602),(2068,954879131560116373),(2069,1040432130646196270),(2079,126456722620471),(2080,126456723587136),(2081,136355146809450),(2083,128658296979562),(2092,8265123235304366096417),(2096,87417684500513),(2098,13020586143),(2102,97019654687312215718232095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc07a81630295 0x247758c9500ae 0x205443385bd0dfa 0x20fc1fb86a11366) (w 0x2f0202bc97d111a 0x267c34e853517d6 0x3dd41fb86c50b7a 0x275402b8703158e)) (q (w 0x1bc44be84210dde 0xa406980df005e 0x27241fb80e3131e 0x140c7ba40578dc6) (w 0x1a864eb81c08d3b 0x297c377c9f50f26 0xa8402a8be3111a 0xfc46858c2d0d8e))) (q (q (w 0x258c21e84ef133e 0x1bf6285883f09fa 0x27d43c986a11ee9 0x13bc446816b0daa) (w 0x1b5606c87be8d43 0x24350887300ae 0x1a8649f899f131e 0x1c2619786c71ee9)) (q (w 0x1c5e309850b1f55 0x1cbe33d80e31215 0x1cbc37180e310e5 0x1cee08f87be8e5f) (w 0x10ca3a2c30d1215 0x27cc5a5858b09c6 0x19ec7ba84c50a9a 0x10ce057874505fe)))) (q (q (q (w 0x2cc23a5c0db10e5 0x1ba41d783ad03de 0x19ec3a247598eae 0x10ce219874a8e8b) (w 0x138a3adc2f50ff9 0x1d6c7ba81531696 0x27a426286550b16 0x2bc009800b0e8a)) (q (w 0x24fa219c4330e96 0x1b147ba44e38d8e 0x36c485474585fe 0xd1c6b947458e8a) (w 0x1afc4ea474b924e 0x1db63628e4a8eb7 0x14723b9c0db1ee9 0x1c0c3be8ac70876))) (q (q (w 0x14d40a5813d1862 0x27540b284f109ea 0x2c406585f3107e 0x22344c789af0136) (w 0x130c3a2899f01b2 0x52a04dc7730866 0x20fa09ec1650dde 0x1dcc04d813d0196)) (q (w 0x3644468433131e 0x1b7a04dc745133e 0x75c2a1413d83ae 0x14760eb875e8877) (w 0x1d8a1e7c1d7079d 0x75c556454383ae 0x1bbe0eb87648dbf 0x1b42387c1d70e1d))))) (q (q (q (q (w 0x75c17546d183ae 0x1d7e0eb87d085d7 0x3292391c1d70e45 0x75c64f476383ae) (w 0x1c960eb87248ecb 0x3a823b9c1d71d39 0x75c38e477983ae 0x3fe0eb80fe8e3b)) (q (w 0x15fa305c1d70c15 0x75c00c457f83ae 0x1b5e0eb86d68033 0x4b23bec1d71895) (w 0x75c5d3412d83ae 0xcce0eb83328f0f 0x20fa0ebc1d70e69 0x1adc18c888d019e))) (q (q (w 0xb9c1d68cab0cfe 0x23144d783af046a 0xdbc27187358012 0x37ba271c5a50d02) (w 0x184a3c4caef1412 0x1a3c3c4897d0dfa 0x24fc39a8f070ad2 0x162c4e484e30d8e)) (q (w 0x1a044b185a500ae 0x14d435285130ae2 0x1cbc0d344e38b0e 0x138c43987db01b6) (w 0x146c1e18d8089c7 0x281457e84af0cae 0x28d44e443c38a6a 0x1efa2b4c41d0842)))) (q (q (q (w 0x23041e1887300ae 0x1c2c3ab851309c6 0x2aac3c98a8d0f3e 0xf0e0e089d70f2a) (w 0x142c2748dc3107d 0x464309888d09fa 0x7044eb879f0e16 0xf0c17a88730786)) (q (w 0x180c0f7828a89c7 0xdbc35683af075a 0x24fc42a818105ce 0x4643638057111a) (w 0x62c4e48d9501ea 0xbd4271897d10e6 0x2a3455583c304a2 0x1e7c3c987950eae))) (q (q (w 0x26bc0e0853513ae 0x6062898963118a 0x223440a810f02a9 0x24fc0b5817d056e) (w 0x6040ab85710d8e 0x14d45828af482ab 0x17cc32989d50cae 0x24fc48586170632)) (q (w 0x2c0441f86c71ede 0x21ca0becc0b1782 0x130c3df428b80ae 0x302c289887300ae) (w 0x82c0e98afe856f 0x6dc6078a3d0742 0x274c0e286bb0372 0xc9457d8b0f104a)))))) (q (q (q (q (q (w 0x58c17a80090626 0xeb20e9c32f127e 0x3bbc1b789f50e9a 0x52a1e1c0e3181e) (w 0x1bec00c8a5f0086 0x2c2c3cf87570e16 0xf7c485883f0aea 0x2d2c07180d30a5e)) (q (w 0x258c46289af0a52 0x2af42778433097e 0x15d200cc16b0292 0x1bdc3c980e90256) (w 0x259c6d5870513ea 0x20fa021c16b0632 0x45c433804301a6 0x1c2449f801901ea))) (q (q (w 0x242c55e84ef133e 0x37c446401981c6 0x6621987bf0032 0x14a42e48abd0f7d) (w 0x12fc00c843312c6 0x2af4071869c8257 0x6600c812b0e76 0x2232095cc0b10e5)) (q (w 0x24fc7b7816b019e 0x16b400443df933e 0x302c00c828a89c7 0x3dd428186fc8517) (w 0xa2c6058019131e 0x3922b8c12b0c26 0x16b628586971692 0x1d1450c838d0d9d)))) (q (q (q (w 0x2234485883f01ca 0x17ce06587be871b 0x15c408c85ad071a 0x302c145812b0c26) (w 0x8f2095c0190e12 0x37d430b817d097a 0x15c35d8709056e 0x263c43986c5133e)) (q (w 0x17cc08c8f750032 0x8f600c887300ae 0x13bc2818155133d 0x644c78f75047a) (w 0x1c2434e86a082ab 0x554095897d0032 0x17ec2b48516847b 0x11f436b82eb0992))) (q (q (w 0x2aac3c985670aee 0x3bbc38189f5158e 0x26bc07380cf111a 0x3c2404d428b8a6a) (w 0xadc44680e502fa 0x1a0435d89d50516 0x267c1ef818112fa 0x3dd443980570d8a)) (q (w 0x4ac0aa8009047a 0x1b5400c898f0e12 0x6600c887300ae 0xc9438685a50e21) (w 0x7bc13a831f03a6 0xdbc0b18a710786 0x2441f888d1b7e 0x38c06a80e1181e))))) (q (q (q (q (w 0x25f400c82ff05ea 0x26bc384893f0256 0xbfc16a4019918a 0x26e0a48d2e80af) (w 0x20a055c1490155 0x6f4122408385fe 0x26e04d84188257 0x5561d7835304b1)) (q (w 0x23d44888c631001 0x5f6485890911ee 0x213c48889791201 0x15320c0c90911ea) (w 0x3acc13b41d39916 0x14a20f7ccbb034e 0x23042a6423d897e 0x9de33989da848b))) (q (q (w 0x18d437180e306b5 0xade25789288517 0x9f613e805d04b1 0xb562d88a810c55) (w 0x1eb21a9c0d51089 0xf0e2e6838d8a86 0xd5a1efc06b0395 0x275a023c355008e)) (q (w 0x19cc3de43558afe 0x2fc407a834706de 0x1be44fa87550296 0x24fc28981650dea) (w 0x19cc00c4419865e 0x140e289888d068e 0x7c4299853113dd 0x1e4c1d885750462)))) (q (q (q (w 0x10144fa82e90e9a 0x140c5ce814b159e 0x59420c80eb01d2 0xcbc49f84f7111a) (w 0xf441e2841681d7 0x244c0b5887683e3 0x8c65fe81a282d7 0x23ec3e38c7b044d)) (q (w 0xf1c1e281a70cf6 0x90411042e98346 0xba411887c7044e 0x68c1e383c5034e) (w 0x3540bb8a3c8443 0x2cf40e28055044f 0x2419783c71a0a 0x89a118c3c50f8e))) (q (q (w 0x8c44da8ad9038a 0xf143e38009065e 0x82c070879d034e 0x7f42c042278346) (w 0x33e478b85bf0432 0x120429341fd878a 0x3bf2120c0670463 0xb2432a42e98bfa)) (q (w 0xf240d381fd0cf6 0x89c44d82210346 0x395c28280e483fb 0x395c34b896a8443) (w 0x89e1e486750c9e 0x68c0fe87a1034e 0x14d454286ae880b 0x1e8433c8404882f))))))) (q (q (q (q (q (q (w 0x1dd44b541fd83fa 0x1e841e483d10cea 0x89e33c8226880b 0xed205cc0b9165d) (w 0x21f21dacaa30aaa 0x4c0fe441981c2 0x2209cc13901c6 0x101c31245039bbe)) (q (w 0xebc1d88ab705c6 0x2e7a2b4c74d0f26 0xa1c14185cd0c16 0x18a411c85688ae3) (w 0x1d342b883af0c56 0x5341f389f50006 0x14d428a87610f56 0x159c2bb86df0e1e))) (q (q (w 0x1f3423384651ada 0x13c42fb877b0f3e 0x18a2001c48109ea 0x1dec3e68d6b0c16) (w 0xc7c50583848473 0x1d5c38583af0762 0x1c040a542398472 0x4f42e681010c56)) (q (w 0xf9c11c81a90356 0x1c3c3b087490f56 0x14dc29981d70afe 0x120427a84f10a6a) (w 0x6a6001806500c2 0x6ae2bb8a8f083d 0x29605d80a50e09 0x32ac05dcf7d0011)))) (q (q (q (w 0x1fbc3cf423984e6 0x24d40838912870b 0xd66065835887cf 0xcbc0b283430145) (w 0x29dc29a88b082cb 0x194a20fc0d901be 0x592165c2cb0cd2 0xcbc0dd41658d8e)) (q (w 0xcbc5de80a28ae3 0x194a0b2c1650d8e 0x28a176c2f705da 0x183c00442f78cee) (w 0x5960b284a68b5b 0x41922d8c6731255 0x56c72b45f3965e 0x1b340b2415b87a6))) (q (q (w 0x180e36684a682cb 0x183e1dc8f6b1d1d 0x256c36086791629 0xa6460281e10b76) (w 0x70c1cc83b90556 0x3c1e283cb065e 0x395c0788f6b0a16 0x14d4083813481e3)) (q (w 0x2ff44b782b9129a 0xdbc1ce8917026e 0x3c4152833f0452 0x254472b850b12d6) (w 0x6c2078c32f10fa 0x1b3407880cb01a6 0x55c19780a302ca 0xcec02588d2826f))))) (q (q (q (q (w 0x234a0e1c3b90286 0x49a0f0c3990736 0x1b040f081c30196 0x70e0ab8165026e) (w 0x3de4114c04b188d 0xa967ce83b90676 0xcec72f839b0451 0x70c15285350c1e)) (q (w 0x4dc0ab81650d9a 0xa40d941c38a5e 0x4541dc83410453 0x38042b8854c854b) (w 0xaae0b2833b065e 0xa94155823f0365 0x28c36680f1022a 0xee40e18137065e))) (q (q (w 0x63208ac16502ae 0x5941dc811501da 0x1532076c52f02ae 0xe641cd8e010cf6) (w 0xcbc05181c301da 0x1b1c51940ed826e 0xe641cd8e010a9a 0xee208ac137065e)) (q (w 0x5940ab81150682 0xd4114808e822b 0x1b3407881150366 0x55c19780a302ca) (w 0xd02047c1650196 0xee406580d30366 0x28c0b286cd01e2 0x3e6208ac157065e)))) (q (q (q (w 0x4d608382b9026a 0x4d40c6c6c710ad 0x2209acd3b1c02 0x4d40f041c38422) (w 0x1f740088f9d143a 0xdbc1ce83990736 0x28c076808f022a 0x2a52008c137065e)) (q (w 0x380426b844b025e 0x14c06981b2811f 0xe2c19d808f0096 0x440c486c70d82) (w 0x28c0b286cd01e2 0x4609b8157065e 0x632029c0d3160d 0x15c4360844b1c02))) (q (q (w 0x59436680f100a6 0x4dc0ab832f0146 0x194a008c011053e 0xfe425140538986) (w 0x12fc4ee83ed0196 0xcbc06680a2811f 0x180c0af806881db 0x184a008c0ed0022)) (q (w 0xb9405140ed85e2 0x463668011065e 0x3c60d381a510ad 0x44197829b0145) (w 0x456782880e8023 0x44097c0d317c5 0x34c0ac413581be 0x4409a854b026f)))))) (q (q (q (q (q (w 0x80456f413581be 0x1ac53d8009018a 0x1b2400580910132 0x3c206804d09f6) (w 0x1614282815902c2 0x37c0088157026a 0x13417c8334826b 0x4bc011813482cb)) (q (w 0x2a5a011c0df0022 0x18ec2d4413582ae 0xfbc01c841b0e66 0x16142ac855101c6) (w 0x440ab8be302c2 0x8c06f800f0016 0x37c008813701a6 0xf8c02681348073))) (q (q (w 0x14143d48a0f001e 0x4d600880df0072 0xcd209bc16b1239 0x29ec10080c5818a) (w 0x24404c806b0012 0x13428f84fb0016 0x3c20686c902c2 0x5640ab8be30072)) (q (w 0x26606f8011026a 0x1e5c21b824708b9 0xab400681651e3e 0x940108b850256) (w 0x1b246718099006e 0x1404206851f009a 0x5640b086bf09f6 0x8c01c813517c6)))) (q (q (q (w 0x37c007801102ae 0x12e40718130801b 0x1b1422c84fb1782 0x37c007801102c2) (w 0x7fc2b6400d801a 0x32010c26f04e2 0x4406f812f01a6 0x44011c0d7001b)) (q (w 0x960088be30196 0x12a405c8de70af9 0x141435f8585093e 0x59c0b180150de6) (w 0x440ab88a30f3a 0xde012854b001a 0xdc01cc0110ca1 0x440658158806f))) (q (q (w 0x2642a58c588133 0xde01280370982 0x2d8c034816d0fc5 0x26600880cf0de6) (w 0x1f240b680cf0de5 0x4404c81110236 0x6ea04cc0d9001a 0x26604c84bf01c2)) (q (w 0x4445a90611145 0x26408dc0d9001a 0x1b141424037806e 0x26608d80e10146) (w 0xe208dc27f0abd 0x36c7e440398132 0x4ae00680110d8a 0x4ac0bb85051cad))))) (q (q (q (q (w 0x4c110412b8022 0x2bc3378248825f 0x33b40d38653017e 0x116435f84b90a42) (w 0x440ab8017025e 0xe40958037001a 0x4ac0dd40398132 0x228a01cc0390132)) (q (w 0x2fe3ce801502ce 0xe40b386c51ec5 0x18bc17f80991c7e 0x28a095c01105fe) (w 0xe40b0812b01aa 0x26401280990022 0x35405a80a28073 0x12441f18613026e))) (q (q (w 0x2643d485dd17c6 0x194a095c0110072 0x2fa09ac4b90cce 0x440b080cb001a) (w 0x4ac01c849b0132 0x2fe18485508073 0xec28285851cae 0x440ab81610f52)) (q (w 0x4ae0ae885e8077 0x1614184804f0aa2 0x26401c801102ae 0x5760088099142a) (w 0x5720b3c0730011 0x28520aec0391ffa 0x264008815d0a0a 0x6e40db839e82bb)))) (q (q (q (w 0x10446238073077e 0x5ae1eb855d009a 0x5ac20680bf0b09 0x5dc0ac86bf0d92) (w 0x55c01d815d17c6 0xe404c80370022 0x2fe45d89428077 0x49c09f81652051)) (q (w 0x103450d804d0986 0x270c00b858509f6 0xe435f80370fb6 0x5dc0b0815902ae) (w 0x4404c803b17c6 0x2a46158b48824f 0x13ec206804d1bce 0xdc00680170b0a))) (q (q (w 0x55c01c86bf0076 0x5dc0b081590d92 0x49c008809917c6 0x4450a40a99386) (w 0x270c00b85e90132 0xdc0ab803b0152 0x1b14011403b8072 0x32c01d80110132)) (q (w 0x4401d86c517c6 0x4ac02740238132 0x55c2c280170266 0xe404c80370022) (w 0xee0118e570c26 0x35a027c29d0011 0x26400680110076 0x141406b40a98196)))))))) (q (q (q (q (q (q (q (w 0x3400880cb0152 0x92c30d40a98132 0x19cc111843708ba 0x134364816b188e) (w 0xec20680bf0a3e 0x5640b086c50d7e 0x8c0548be302ee 0x55c01b80990072)) (q (w 0x395c0da40238022 0x94282800d0196 0x37ac3398856806f 0x6cc0d381a50d8a) (w 0x3472b86bf0196 0xde01b80250a0a 0xdc72b80cb0361 0xde0128505001a))) (q (q (w 0x1b1405f80db05ed 0xe601280370022 0xe43ce81631145 0xdc01286f3001a) (w 0x1b146e940258022 0x3640d381b10342 0x1e84797800d004a 0x46407081a70cfa)) (q (w 0x8c00680d91872 0x1f8a006c6c9004a 0x33c434845502f6 0x360088025001a) (w 0x1efa008c5f31a79 0x3418c8f0d08e2 0x33c68181190012 0x313445680e11136)))) (q (q (q (w 0x2df40878011083e 0x8e06f80d903fa 0x7f401189f90fc5 0x364087845501be) (w 0x960da80f08047 0x226c7d48d0b0169 0xde06f81a7113e 0x22c435d8c9114ed)) (q (w 0x1efc2a6827f0902 0x34142809d0cf6 0x22b40d3889f1136 0xffc3f180370012) (w 0x1bc07080df01b2 0x36422a889b113e 0x8c070800d01be 0x3abc1fa8c968047))) (q (q (w 0xe63639042806f 0xe201dc4bf0a4d 0x32c0d34039865e 0x2a614880088133) (w 0x2205fc28d0011 0x357c00440d78432 0x49e3588008821f 0xeba095c71f0011)) (q (w 0x13542a1413386e6 0x3a42ba85670472 0x1bd43c98ca90762 0x7e400440e98e9a) (w 0x576226800882af 0x58616883930a1d 0x220b1c18b0011 0x1704464416b89ca))))) (q (q (q (q (w 0x5de6ba800882db 0x3d620bdca131309 0x10cc3df418985b2 0x66c0cc825c8317) (w 0x1540e58820831b 0x1af446f89da8333 0x117c0ed81990337 0x24033819a8333)) (q (w 0x268c198892b0332 0x19cc30381311326 0x1f9454a41998292 0x324134419b8b16) (w 0x200c14e8595036f 0x8940cd8925182e 0xb045c6891703b6 0x6ee041817b020e))) (q (q (w 0x200c4c880550395 0x14d40cd8c9d124a 0x3da449681db044a 0x66c11241e1923a) (w 0xddc1e08ab883f3 0x7fe55a890f1eb6 0x954139828b036d 0x39620dbc31313b2)) (q (w 0x16c0e58813022a 0x7e456c81b700aa 0x7fc0ed8699044a 0x66435e81bb03c2) (w 0x3546bb41158106 0xb045c6892b036f 0x6ee22f817b020e 0x24ac7b481b71259)))) (q (q (q (w 0xdec4ed41b7923a 0xc9407441cb9286 0xdec4dd8f85108a 0x275a074c793174a) (w 0x3a4415894509ee 0x1e4c0e5819b01aa 0x35419287f881d3 0x24dc4d189a504aa)) (q (w 0x117c0db81ff01d2 0x3c0c49240e980ce 0x3cfc7f3419b923a 0x1bb44ce893d139a) (w 0x6340748a230336 0x1c1c4fa8ac70e5a 0x1af40dd814d0e06 0x20c08a800900ce))) (q (q (w 0x66422f85a50292 0x1940a740e9801a 0x4543b28ace822b 0x27d453c8ba50ef2) (w 0xc4c1d6874d0eaa 0x264c4c388af044a 0x66e4ca891b06ee 0x20cc4fa874d1d3d)) (q (w 0x66c00480d5138a 0x1af44ca83770d0a 0x264c48d845f1ea2 0x3a44c29059126a) (w 0x3a636481490332 0x2b5c43683130d69 0x66650587031526 0x9a456c81f90191)))))) (q (q (q (q (q (w 0x76c11286bd0b2a 0x3a45b6419b853a 0x275c53c8f12836f 0xddc27780091866) (w 0x276c30981070332 0x19cc30389a31256 0x4c436486bd036e 0x13bc5ce89a2836f)) (q (w 0x72e0d08d048377 0x7867fe849d0339 0x7e64c18ad50d09 0x26040fc86c912e5) (w 0x2464499898306ee 0x184a0fcc6bd01d2 0x162c6298b150b46 0x806604889e83ff))) (q (q (w 0x186210cc453113d 0x200c3f7879f13ae 0x13bc10080090432 0x7fc496861301b6) (w 0x8060db86bd03f2 0x86660481a70f8d 0x107402a82b717a5 0x2a6423983d707ba)) (q (w 0x2102110c3f111e2 0x11dc24e8b9d19fe 0x13bc08381490442 0x93449b42298c26) (w 0x8a424e8945100a 0x86400486c90442 0x184c1f880db09de 0x6dc35e81f903fe)))) (q (q (q (w 0x1f1c0f042018402 0x2eaa114c3cb078a 0x2b1c065835917da 0x15403c86af0e06) (w 0x2a6423980fb083a 0x8e61f8861311e2 0x23bc5ce8ad71349 0x8e423b848f07c6)) (q (w 0x41c309868b09de 0x14d41de423f8d92 0x251408389370472 0x1a2c7b4823f0d92) (w 0x7e435e81b70c26 0xa404c42398402 0x11cc1ee80fb0b3a 0x2661f8861311e2))) (q (q (w 0x1f456b8eb9126d 0x127424783e311de 0x184c004809908ee 0x6dc7b486c9060a) (w 0x80411c81f90d7a 0x25bc58e87f680fb 0x24c448b8d0711f6 0x1af40fc820100fa)) (q (w 0x6de339899280fb 0x7e61f880db0431 0x8064b881b703fe 0x22c439484531b65) (w 0x866004847300aa 0x12742bc83851019 0x13bc4c2821908ee 0x184c1f880db0d92))))) (q (q (q (q (w 0x241088009126a 0x6dc0ff898d0402 0x25c435e899506ee 0x1f449a891b01d2) (w 0x1f6006807d1ea2 0x3a60ed8ad90775 0x18ac12c822f0ad1 0x9fc6b78ae90e5a)) (q (w 0x1c1c4fa88cd0902 0x19c76686731c96 0x2db42d280e90012 0x66413b41ff8e36) (w 0x16c40ff81b68403 0xaca0ffc13100fa 0x241bb8ecd13ee 0x274c35f820113b6))) (q (q (w 0x260a100c67312d6 0x8045b642198d7e 0x4c40ff807d0b62 0x1545bf41b7836e) (w 0x268c40c8ae70916 0x1f432541ff89de 0x7430941b7836e 0x184c1f882028403)) (q (w 0x340db81308407 0x3b602a80ec836f 0x3aa0dbc1b70c0d 0x263c0a4883f064a) (w 0x1f44e98f75133e 0x3ae03e8f7501aa 0x1bb400481990eb5 0x274c2d28f750cee)))) (q (q (q (w 0x263c07582231392 0x6dc03e897d124e 0x8be35c879e81d7 0x76c06a8d3f16c2) (w 0x24742408aa50012 0x18aa11cc9191256 0x1d7211fc4810ad2 0xdcc1b8823f1912)) (q (w 0x27d4574874d0566 0xbfc2d28a0b0e0e 0x23344b589811346 0x177c0644247936e) (w 0x76c7be860b04d2 0xa0c72b80e3173e 0x13bc344800904e6 0x2a9475c86910a62))) (q (q (w 0x12046c88ab7174a 0x27d43c9870715d2 0x38c45a40c99416 0x91c064824981b6) (w 0x25241dd40c98472 0x6bc29885428497 0x122434683230aea 0x245528a39090e)) (q (w 0xacc1b983710496 0x25d44a4874d0f26 0x3244b98ec31156 0x1f52064c239048e) (w 0x162c3718bcf0986 0x35645fb8d6a8473 0x2b1c3bb8239139a 0x2e74381870709de))))))) (q (q (q (q (q (q (w 0x3da40838ab91416 0x8e65538ab90902 0x1a44567865f0ddd 0x14c4299868d09e6) (w 0x282c6188b9d13ea 0x19dc4818899020e 0x2a9c7b484810472 0x3ab2064c0c91572)) (q (w 0x8bc55b42398b16 0x264c4198d65064a 0x2a9400481db01aa 0x264c4c28f510dce) (w 0x6dc03e80c912e2 0x59406240c981d6 0x36c28284fb081a 0x3d4055818f0b0a))) (q (q (w 0x2ddc2c38eac8157 0x2ac0a587030f66 0x245c23b84851006 0x24b411189250842) (w 0x35469f40ab8d7e 0x2cec02a8bd4818b 0x1ae43bd87cd08ca 0x1afc49680ab018a)) (q (w 0x5c03e80eb03b6 0x32411189250842 0x31456d40ab836e 0x2ac0048f5304fe) (w 0x542055c0eb0292 0x3240cc86bf0516 0x3ec2062c0ab036e 0x19c62e8e670d7e)))) (q (q (q (w 0x1d34062800904fe 0x32411180eb13ea 0x2ac50580ab036e 0x3161bb82188157) (w 0x3140a8cec50565 0x3ac05589491232 0x38c45840ab8192 0x2ae05580c581b6)) (q (w 0x59648782630651 0x24420c7c1071416 0x12442786bf05ae 0x3da4210818f0cee) (w 0x2ac8218f51154e 0x6dc07580c90446 0x162c56e82208157 0x184c1f884ef11d2))) (q (q (w 0x3264938347133e 0x11cc401806d113d 0x2455284770916 0x36c474858b03f2) (w 0x24ac48e861307e2 0x1f42c58faa81d7 0x28e20c7c0ab036e 0x24586827f0036)) (q (w 0xacc1b9837103f2 0x1c1c4fa872d0e9a 0x23344db82ff0b4a 0x3ac4d1821512d6) (w 0x1f40db80ab0192 0x1bc210ac18f0292 0x2a944ce800100aa 0x7e4110800908ee))))) (q (q (q (q (w 0x3ac0c7821507e2 0x6dc03e85a50192 0x22064c0ab05fe 0x1b940fc80550002) (w 0xbfc2d289271392 0x34fc21540018446 0x7e428280550012 0x3ae11186130dca)) (q (w 0x5440c7c37706c9 0xc944ec415192d6 0x15400486f304fe 0x184c37281f90a0a) (w 0x4075810702a2 0x6dc03e80c90446 0x1b445840018156 0x11dc2458473101a))) (q (q (w 0x3442064c009154a 0xfec2fb8a990f72 0x261437284fb00aa 0x7e400482110192) (w 0x23a42c3858b131a 0x263c30983f101b6 0x44a6891b1326 0x605581b700fa)) (q (w 0x3260ed8ad90471 0x2dfa075c0730de1 0x19dc02a88010916 0x31f47ba81ff15ce) (w 0x6ea0a8cab909de 0x2404c8477154a 0x3dd455c815101d6 0x3d44083861318fa)))) (q (q (q (w 0x23bc12a83288133 0x264372850500aa 0x31f430988e90b16 0x6dc03e8f511ed2) (w 0x1efa000c0010156 0x1a6455a407d80f2 0x3812000c00d0002 0x120c29380998982)) (q (w 0x2db47cd89a31042 0x9a2055c0010ce6 0x54614e81db0272 0x6de23c853f0aed) (w 0x1b840ddc57f0f0d 0x12820ffc1b7063e 0x61c02582a31e4a 0x1cf415482db1bd6))) (q (q (w 0x315c04081ff1086 0x1af413c827513b6 0x1cb43a6879302aa 0x26dc17f870713ea) (w 0x3d4004896b119a 0x3dc43580e3029e 0x19cc0a88b6d0292 0x2060ff873c8097)) (q (w 0xd5c13c8275056a 0x276c1bb8c5d18ae 0x2a4c3a687930d7a 0x12c0a6870313ea) (w 0x23344db8b6d05fe 0x19c33981510012 0x24ac4d181510012 0x2ac000867316da)))))) (q (q (q (q (q (w 0x2ae260889a8097 0x4c20a8c40f09d5 0x1f0411f404b8096 0x26604c852882ab) (w 0x19c074c0e90011 0x27d404c80f5029a 0xdd4435855502aa 0x274c46685a506e6)) (q (w 0x10ec07b88e28133 0x101c26784470c16 0x29e43158d91156e 0x1d4c3aa873f15d2) (w 0x26415986eb0e9a 0xed435285df0a26 0x274c24089b70292 0x26413f80e88133))) (q (q (w 0x12c000867313a6 0x2665b681310b62 0x1c6c04c804b0d9d 0x1af458a84e08097) (w 0x144204cc04b0002 0xed45c785a30cd6 0x1b3c000858b0292 0x552025c0990096)) (q (w 0x1e1204cc74d0266 0x162c37180e999da 0x12520aac0010267 0x12c00081490452) (w 0x854325804a842b 0x124c4e542158262 0x33f433081fd098a 0x10bc10a858b16a2)))) (q (q (q (w 0x181c025c0010096 0x12c4988154842b 0x19cc42d404b842a 0x4ca10ac13102ab) (w 0x524000804b0172 0x22025c00d042a 0x279429440b98f8e 0x27d45c0421981c6)) (q (w 0x24ac1ba82b30e9a 0x165c2cc8b9e8443 0x341406d81a0845f 0x8a61148239879a) (w 0x8fe0ed82c31e51 0x1362114c1490451 0x149a123c3e308ee 0x260440c88210906))) (q (q (w 0xf3c26885748497 0x1c4438a87730d56 0x9d43ac879f0fe6 0x149c394847d08f2) (w 0x66c0048b0d00ce 0x1af44ed83770496 0x24ac4db85a5097e 0x8544c082ff1346)) (q (w 0x12c0a483310002 0x155425f82188337 0x274c110886b0d9e 0x25ac10a80010336) (w 0x8e20cdc1490662 0x25ac0cd82199bfa 0x66c041890e8337 0x210c3e7808e8443))))) (q (q (q (q (w 0xdd451d89671eb6 0x25ac0a4886b01ee 0x23e240890f1256 0x1f541eb84b51781) (w 0x12fc5ee884d1a4a 0x1e541bb8dcc8473 0x14bc2aa8d9113b6 0x268c495808f0472)) (q (w 0x8844e98981139a 0x52419882150002 0x210a047c19b0096 0x3dc0218b9d048e) (w 0x10e30984ef12d6 0x14243cf875704bd 0x25ac29784490aea 0x10c487422189de))) (q (q (w 0x2e740148b928087 0x3f4c42680f50faa 0x12fc30984ef0aaa 0x91e131814a8473) (w 0xddc110823d01ea 0x243c309823913b6 0x66c047804310d6 0x524198892b1346)) (q (w 0x1a12021c001042a 0x214449681470a82 0x23e48e80430d7a 0x144c0718a8b02a5) (w 0x12c0008215011e 0x240ed8b08811f 0x149c02a8f530337 0x88648c8149097e)))) (q (q (q (w 0x8e600480670bed 0x23c49384810441 0x8540258919123a 0x3dc567408f8002) (w 0x886112831300d2 0x15d429780db0945 0x1d343c983ad0d1a 0x8840048eef13ea)) (q (w 0x23c02186bd028e 0x410a8149097e 0x11ac11081c2849b 0x9344bd8d29049e) (w 0x23c10a804b0292 0x2b6406d80f08387 0x8940ed86bd05da 0x286a112c4bf01c6))) (q (q (w 0x9365ee884d034e 0x14442778b691ddd 0x934297854f0aa6 0x95625f80e30d7a) (w 0x3f4c2978fe71305 0x2412a8f27047a 0x10c02581c3044a 0x425f80e3011e)) (q (w 0x193457941c3842a 0x3dc11080091b4a 0x8861bb814910ba 0xfb42de81c51479) (w 0x11246d282110ba2 0x884112824d0012 0x26744a886bd134a 0x52425f80e30386))))))))) (q (q (q (q (q (q (q (q (w 0x23c10a80010096 0x5241da83ba8387 0x3d3429783328443 0x10cc4338d2b0946) (w 0x149c24088c5135e 0x298a112c14900ce 0x93c4be821104fe 0x524112897b1a52)) (q (w 0x6940d38784844b 0x8942aa884d049f 0x5241da84bf01c6 0x12c00082210012) (w 0x70c04782150d9e 0x8964a883ba8443 0x3694108827f0b95 0x89400442118292))) (q (q (w 0x8844ce899f0422 0x34025808f0386 0x70e33b8026811f 0x23c02182150002) (w 0x8461da8b14811f 0x23c0a482218432 0x1cca047c001042a 0x2bc5ce81a708ee)) (q (w 0x89630984ef01ea 0x854021808f0385 0x2ad434c80438002 0x63c39440438086) (w 0x24586806704fe 0x24ac36489d30312 0x23e2c8867316da 0x10a0c4c6bf0085)))) (q (q (q (w 0x23e303804b011e 0x15142a385c90a21 0x2f746fe8a1a831f 0x62410884bf031e) (w 0x404780430096 0x8a2047c00d0292 0x3eac047804b0b22 0x884047804b0b22)) (q (w 0x23e0008149011e 0x5940a541898262 0x70c0c7823d01ea 0x84404780431ed2) (w 0x2ad40a480010312 0x13fc5164001811e 0x2021c613031e 0x38c7e54001801a))) (q (q (w 0x3fc4c386da811f 0xa2431140ff820e 0x2aac321886c82cb 0x1d343a7873f151a) (w 0x116c1d6418986ee 0x8560248900831f 0x88624b8ac907c1 0x1a9a000c0011879)) (q (w 0x8c44d142298a92 0x14bc2ed425593a6 0x96655b8d9109de 0x1a12ec0db03f9) (w 0x39e416e8283050e 0x2a4c3a6886d18ba 0x282c235870313ea 0x1e083837715ae))))) (q (q (q (q (w 0x1f5212fc06b0011 0x1aa2131c0e3011e 0x1d3a137c59b0b32 0x1e0c5b8427786f2) (w 0x2146c5351d72 0x1aec00042918d86 0x12cc15d80a48537 0x1bbc368814b1912)) (q (w 0x6ac0d4853303ae 0xc278806100ca 0x86c26b400389ea 0x6647f48c3280c3) (w 0x12044ea892706ee 0xddc0c482b2814b 0x252448c898315aa 0x1b9c052818992fa))) (q (q (w 0xacc8368008814b 0x26944cf83770332 0x24744a88973130a 0x6ae14383b08353) (w 0x3df4134832d00c1 0x18ac5d78273124a 0x1860ed85c10bae 0x18410dcdfd14d5)) (q (w 0x1e7c3cc8ae90472 0x24b449385350aee 0x6647f440619236 0x8e64c789d5082e) (w 0x23445ce800306a5 0x169434081991376 0x234404c4003820e 0x9fc7668c9113ea)))) (q (q (q (w 0x169434080030012 0x52c08a87648007 0x22bc06a88330afe 0x29e451281b7130e) (w 0xacc3a6875513ea 0xc4a6899506ee 0x25c2001c0610472 0x6a405280030312)) (q (w 0x18633d8db08007 0x3fa052c67b11e9 0x3ae40b44189862a 0x8dc03080a50392) (w 0xa44000829b0006 0x18625d89188007 0x6640048dbf06f5 0xaca052c14913aa))) (q (q (w 0x25244c1837704ee 0x1b9c03080a50902 0x242e08a6a814b 0x32240c1858b1e02) (w 0xb9c1c08217124a 0x2aac15981051186 0x1d5c398870b15de 0x1e7c3c987950b12)) (q (w 0x1d742bb87670e42 0x246449385350e26 0x245c48f889d125a 0x169400086810292) (w 0x13d40eb416985fe 0x2e7461888451376 0x19fc08380d51d72 0x1a040b482ff0b4a)))))) (q (q (q (q (q (w 0x2ebc02241698002 0x1dbc38783fd080e 0x15dc0db853d0e26 0x2b0c5748a79144a) (w 0xacc3a687530eaa 0x25c44ca898f06ee 0x5a448d894d130e 0x1a0417f81a9014a)) (q (w 0xa4400186bb0b4a 0x9ac4ea40458002 0x260a052c1070902 0x1b9c03080a50bd6) (w 0xc5c0d540a59b62 0x6bc081823482d3 0xb9c3b186d10f5a 0x5a408a8c310202))) (q (q (w 0x1c2c5748aab020a 0x1e7c3cc87950eae 0x249c47a85350aee 0x247c44e892d1232) (w 0x130c53b41038b4a 0x118a0b4c58b179e 0x5a430a82d317ee 0x158c3bb80090516)) (q (w 0x282c5ce870709de 0x27544c18eb9020e 0x1a04081831d1d72 0x1952081c6bb014a) (w 0x1b8c4588ced0986 0x15ea083c94d0b16 0x1f120b4c57714e6 0x10246b48065003e)))) (q (q (q (w 0xc0c36b80ff07fa 0xddc62b8e7b062a 0x35a43b286ee803f 0x1d4c4fa8ae9022a) (w 0x7e512801f0e9a 0x1c2c62b81150311 0x91c00f879f0eae 0xa0c0b4853f0a7a)) (q (w 0x26342fe86eb050e 0x22bc0008681020e 0x246c1bb898f130e 0x40c4b8899511fe) (w 0xa4400186bb014a 0x2402001c0450002 0x26140bd89a504d6 0x1aec0228003123a))) (q (q (w 0x1aec6b340038002 0x7c6368fa4803f 0x40018b53188a 0x7e00180950522) (w 0x245c022c0e31bcd 0xb5204ac0010d76 0x36c04a40a584fe 0x12044b18044812b)) (q (w 0x25bc1458de681ff 0x1e542bb41038d76 0x40c1bb853506f2 0x3fe35d80db01fe) (w 0x1aec07f89490089 0xb5404c404581b6 0x6340e0848104fe 0x1c1c4fa837b0e5a))))) (q (q (q (q (w 0x3fe3408ecd00ce 0x260c1bb827718b9 0x3fc4be827f0d76 0x404a80450012) (w 0x205a00fc01f0522 0x14d417485770b4e 0x18449286bb125a 0x1164918919124e)) (q (w 0x1c1c257877718dd 0x2adc2778a0b05a6 0x18544ea8ec30f26 0x31b472c89c8812b) (w 0x11435d80950a6a 0xddc6338b36812b 0x25ec4be898315aa 0x7c02280950d76))) (q (q (w 0x31414880010006 0x1aec00389a4803f 0x177c148899f0cf2 0x266c48e82ff0002) (w 0x7c4c289970006 0x21b41438cb6800f 0x1c0c1078a931d8e 0x282c56b846b037e)) (q (w 0x1aec4d2837705fe 0x267c72a8985132e 0x1c4ce8bf30522 0x400f891d02f6) (w 0xc64540078006 0xde450b401f800e 0x21cc1ad83770a6a 0x2a2409d86bb1142)))) (q (q (q (w 0xc000801f0522 0xc003810d000e 0x7e0ef8e1e800f 0x15dc20e80e31a29) (w 0x17dc3bd879f08ca 0x38c12e8ad2808b 0x11402a8f530012 0x40a486bb125a)) (q (w 0x1c14880611232 0x38c34f823e808b 0x18ac2fb87cc812b 0x22062c06704fe) (w 0x12040628095812a 0x3fe00085c1061a 0x379a081c01f0315 0x2403382310982))) (q (q (w 0x3fc00f81030436 0x3fe003829b0522 0xf2c1e388cb1545 0xa6c148800701fe) (w 0x119c2fb877a81ff 0x15458441038902 0x1f1c1f2818b0206 0x40e2c881db01c6)) (q (w 0x312083c2910619 0x40c00481070902 0x3fc14880070b82 0x1dec61b84608207) (w 0x19c18684810bee 0x40c2c88a6b0012 0x3eca07fc29101fe 0x14bc22486ab0c82))))))) (q (q (q (q (q (q (w 0x54469441039292 0x1754081814b01ea 0x1d3439f89f50292 0xddc159874f1556) (w 0x40e4a486bb1306 0x1aec081801f03e5 0x1df2081c94912fa 0x2ebc6e5853d0cba)) (q (w 0x2ba42e08f930d52 0x1d3c3a98a6b1556 0x1c742fe82b30012 0x25ec35d898306ee) (w 0x25f44ba81030b22 0xa4407f88ab1292 0x3fe02280070002 0x162c32a830f15b1))) (q (q (w 0x1442081c4bf0266 0x41e1eb83d90a0e 0x8c402a80670335 0x12fc07186c30316) (w 0xea2081c0010206 0x1aec3618de703be 0x40a08ac58b1736 0x5aa081c00701fe)) (q (w 0x173c1da87c7040e 0xf1400983c707a6 0x10920a8c3cb001e 0x1dc41708589008e) (w 0x1dcc28e875f0f4a 0x1aa46b4853f0a7a 0x2aac5748a791f26 0x1d4c3aa873f15de)))) (q (q (q (w 0x3ce4159874d0e9e 0x25f435d898306ee 0x40c4bd89750d86 0x11407f8151022a) (w 0x434081490b4a 0x2e52022c0070a26 0x38c3d04047866e 0x40e33c80db01ff)) (q (w 0x1b0c1864045808a 0x11400384bf0462 0x38c21840458002 0x52406d8045022b) (w 0x195c07a87e6808b 0x195432785290562 0xddc6e7895e82a3 0x29dc0fe85f90a5e))) (q (q (w 0x245c55183b512c6 0xf2c0078013078e 0x40a486c3008a 0xf944ee4045800e) (w 0x9240228bc282d3 0x395c28580e4808b 0x2620b5c00f0026 0x7f20c1c2890872)) (q (w 0x7ec13885ef19ce 0x8c45e084ed00aa 0x175432341898b22 0x3dc621418d87c2) (w 0x364442785f50f3e 0x23f4297836308ae 0x1ac58d846a81ef 0x48407a80ad005e))))) (q (q (q (q (w 0x63421680f70a56 0x5ac0c484c1096e 0x200448883770292 0x226400e890b0306) (w 0x1a042d288f511fa 0x14f4002402f8b22 0x2afc3028d91080e 0x9fc59587510bca)) (q (w 0x1ae1bb8067018a 0x10422484ab0329 0x2bc06585291696 0x379c260823100aa) (w 0x2ac29440418292 0x1040c08449015a 0xbc5ff8c1f0e4e 0x60c400806b0012))) (q (q (w 0x2264488890b1b62 0x1c34088fd11ea 0x5ac2d2829b0522 0x19ec0a48001008a) (w 0xbc2c781d2805f 0x1492017c045000e 0x2a2c0578c310a5e 0x199c2888b4b01ea)) (q (w 0x2af44ee85b30816 0x1062a684bf0a26 0x10f45a580f51739 0x184020806b89de) (w 0x69a020c4bf17fa 0x259a030c433157a 0x20fc055cb4b01ea 0xddc030850b087a)))) (q (q (q (w 0x18635d84bf13aa 0x14445a580af034d 0x27742d9840b0cce 0x1ac056cabd097e) (w 0x18625f80610902 0xc045a586e9204d 0x1aa40c785110fe6 0x16cc20586570cce)) (q (w 0x1ae1bb84bf13ba 0x142c21e80ab1061 0x260c1bb8f3900d6 0x162c361804100c2) (w 0x12fc013854d0d76 0xbc022800717fa 0x275c37340418002 0x1b0405040618af2))) (q (q (w 0x3dfc0c284811862 0x20c33b8aa71eea 0x20e36386cd065e 0x28629a86c11eb5) (w 0x240419e86cb1b61 0x1b340a486c1065e 0x310448540838106 0x12bc48886c30a6a)) (q (w 0x3c544f281528157 0xe414c89790b2a 0x12fc36c84810496 0xcbc0e18f751eb6) (w 0x20c25386cb0d82 0x3161978f690d9a 0x3da404e84bf04a9 0x31400480670386)))))) (q (q (q (q (q (w 0x20c33d86cd065e 0x276363832f154e 0x20c04e837d004d 0x69c0e54083865e) (w 0x184c27e8414813b 0x802062cd070b4a 0x3de041832f0cf6 0x13bc19780a10ae9)) (q (w 0x85442740a18c26 0x15d477484e88243 0x89411e852f09ba 0x6140c0c61309de) (w 0xcbc108854d0086 0x3de07b80830292 0xcbc7a88c690141 0x3da404180f7134e))) (q (q (w 0x272041c6c7065e 0x104a050c0cb01a6 0x184c59e8a9900e6 0xc4676865480e7) (w 0x60e2c88faa81ef 0x20a0c4c3cb03e1 0x32e40f24083801a 0x20c1ed418d88ea)) (q (w 0xf8c18d4083865e 0x28b20cac3e107d2 0x66626c842908a2 0x99a066c0830199) (w 0x334660419b8502 0x962041c083065e 0x330c3db40cd94f2 0x3c0fe83888353)))) (q (q (q (w 0x184c4ff41ab8026 0x69c80841bf89de 0x7260e680088383 0x220e5c21f0011) (w 0x1e400441cd83b2 0x74e0ee800880f3 0x220ebca4b0011 0xa5c00441d984d2)) (q (w 0x796138800883bb 0x220edc1db0011 0x1ec00441f184ca 0x7460e8800880f7) (w 0x220fdc2950011 0x2c940044207851e 0x8465938008841f 0x2210acacd0011))) (q (q (w 0x33dc00442178b1a 0x87e1288cf88437 0x22112cb590011 0x2de4004423599ae) (w 0x8e66678008846f 0x22123c7970011 0x32c400442499bba 0x9566c580088497)) (q (w 0x2212ccd970011 0x36b4004425d898e 0x9a6535800884cb 0x22135ce750011) (w 0x38f400442719c8e 0xa061288b4684ef 0x22141ce350011 0x385400442879dca))))) (q (q (q (q (w 0xa3e7ac80088517 0x2214acfed0011 0x143c00442979f9a 0xa7660f80088533) (w 0x2214fc251137d 0x165400442a38e4e 0xaa61288a1e854b 0x22155c6010011)) (q (w 0x32cc00442ad8ab6 0xad664780088563 0x2215bc2511851 0x94440442b985ea) (w 0xb0628680088577 0x22161cabb0011 0x164c00442d19c4e 0xb5e128859c85a7))) (q (q (w 0x2216cc2511909 0x376c004403d807a 0xb763a3800885b7 0x22170c59f0011) (w 0x2ac400442e59a86 0xba6524800885cf 0x2215ec2510579 0x1bc00442ed9b06)) (q (w 0xbc6336800880df 0x22063c0c70011 0xe94004417182e2 0x1d603a800885eb) (w 0x67217bc2fd0011 0x1984004419d84a2 0x46608c800885f3 0xc1217ec6370011)))) (q (q (q (w 0x1b4c004430184a2 0xc2636c8008860b 0x22186c3ab0011 0x584004426184c2) (w 0x86010800882c3 0x22187ce330011 0x9440f0431787be 0x9461288f3083c3)) (q (w 0x2203ec07d0011 0x3ac0044047808e 0x8fe11f800881d7 0x22039c0730011) (w 0x7e4004418d831a 0x26064800883f3 0x2042064cbbb1b29 0x232c0f7431b8046))) (q (q (w 0xa320f7c42f0846 0x201218ec37b00aa 0x12c1a143238046 0xaf2025c08300ae) (w 0xaf62c586e301b2 0x244c48e802f10ed 0x16cc27643258106 0x20c09b83248653)) (q (w 0x19941e38072826f 0x20c2f6888280e7 0x122c0b388048663 0x24fc49a8eb9051a) (w 0x3da146c937128a 0xc0407bc58b05f2 0x19ec17f8bfd0667 0x10448e433580ae)))))))) (q (q (q (q (q (q (w 0x24d219dc0831226 0x25140b98eb90612 0x19ec184433d926e 0xcf400182ff00ae) (w 0xbfc02586bb0106 0x177c71d83350676 0x24d2001c0570cf6 0x25140b98eb90a9a)) (q (w 0x25ca184c083126e 0xc24020899f0ac6 0x38ec19a833b0006 0x12c35d85df0106) (w 0x15c33d858b05fe 0x1b8c06c889e8007 0x1bc02b867b0006 0x19ec00182bd0006))) (q (q (w 0x12c36282ff00ae 0xe02586c3001a 0x2c0a025c6c50001 0x12a15ec0830002) (w 0xe04612404b8106 0x1aec7b443098bfa 0x408c643433585fe 0xedc414805502ce)) (q (w 0x184c1f8850b09fa 0x249c04189130676 0xcf617f813b1ed2 0x1ec1f88c2d00e5) (w 0x446088823c867f 0x14bc2a0891b10a2 0x155a1a0cdcf0efe 0xbbc18c87cd0eae)))) (q (q (q (w 0x33c40188290512 0x24641a081470046 0x247419e8877067e 0x17f404189130cf6) (w 0x24944938335125a 0xbfc09d8f690006 0xcf617f8f690d8a 0x13bc28584b11235)) (q (w 0xcec33286130332 0x245c33d82ff00ae 0x24ac496891d04fe 0x249c19e83350cee) (w 0xb5a19dc0831226 0x199430983dd0542 0x14d4088891a8543 0x2cac77d81470a5e))) (q (q (w 0x21dc09d82a11232 0x19dc2fe892b0676 0xbfc48e8335125a 0xc49289170cf6) (w 0xcf449380831226 0x44433b8dbc8223 0x12142f084648223 0x17613e82ef00ba)) (q (w 0xd0a088c00d0221 0x10209dc0830002 0x142c30941478106 0xb5e35d813a84fb) (w 0x1ce03981990519 0x16dc0568bb30479 0x20c49882ff0a9a 0xf9c29a80c8815b))))) (q (q (q (q (w 0x5cc04380ad126a 0x1bc43c80731266 0x4ec088867b00ae 0xb5c4a28003127a) (w 0x1ce0068083126e 0x6642778f971269 0x32649886650c26 0x21c05684171269)) (q (w 0x52406481731a6a 0x251449b807300ae 0x44400182d70276 0x21a056c0830cf6) (w 0x24cc0b98a5b0646 0x15c05688790542 0x24c409d811105fe 0x2514001893d127e))) (q (q (w 0x1cc041893705ae 0x3bc40d4073801a 0x30b4075831900aa 0x19941f888450332) (w 0x20c449804104fa 0x21e17f816b0006 0x2a64406841d1521 0x3b5c23b848b1f46)) (q (w 0x30b407584ef00aa 0x19941f886130332 0x19ec00180830082 0x5ac02b807305ae) (w 0x444037813b05fe 0x6640758330815b 0x19ec001866507e2 0xbfc0b5805705ae)))) (q (q (q (w 0x326088806f0276 0x107427781a916ed 0x1534516858700d6 0x21fc6e7852f17f6) (w 0x2b471d85190192 0x19ec001808706ee 0x15c039813b05ae 0x21e17f811100de)) (q (w 0x20fc056c1990e95 0x2234020827d0cca 0x1bc0b5808713aa 0x19ec17f808300ae) (w 0x1cc09d82d70222 0x6640bd8dc68083 0x20c13e8665106a 0x254409d81110cf6))) (q (q (w 0x371a043c2d7134a 0x10f441a8b4b01ea 0x153425f806b0a16 0x2d44418087000e) (w 0x254456889a500de 0x19ec17f80830082 0x4ec00182d70222 0x154643404180e6)) (q (w 0xfc44228893185a 0xbfc13e82a10cca 0xe34200406b92de 0x27f420384cf04ae) (w 0x26455b8d910bfe 0x1ac4c18dcb1746 0x3ec4521879f0f9a 0x4444e788d11376)))))) (q (q (q (w 0xc09d868105ae 0x1cc13f80570b4a 0x282c4c6406f8082 0xa84332888b0332) (w 0x1c8a043c95f05fe 0x101c29e8f3f02d2 0x36440db83451922 0x372c71d8481156e)) (q (w 0x29e4043814712f6 0x26ac4fa8ac315d2 0x157c3a687530eaa 0x19ec13f806f18ba) (w 0x1cc09d82d70222 0x1be02b80030082 0x199441f80ad1119 0x19ec17f827d0542))) (q (q (w 0x27544b180730276 0x13342a6408785ae 0x8c43380fd131e 0x21c4be8147111a) (w 0x27247ab855f166a 0xbfc02b806f13aa 0x1cc16b81110cf6 0x269202bc0030082)) (w 0x15c4cf899d0236 0xb5c08880030082 0x1c00d00e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,131956429242423),(2,297137347494770285183347638311),(3,554663031657942712200563261471),(4,74962256311735307723489326),(6,33),(8,986391134141145242),(10,80274013601808),(11,121510666289266),(12,131953945624688),(13,411078048925822023393198867443441444667426),(14,119309226369078),(15,127558852468871),(16,833264898251276334),(17,123155973906577),(18,9298276012519628783730),(19,120408737988662),(21,127008760782983),(23,4543769840549461799902350890237983),(24,1728719),(27,70730683825116388485349511),(28,15705055338),(29,542252195171884259039995224078),(30,6899793932026177134622),(31,12215115891),(33,8523409192380387573874),(34,554659404363948011002140033055),(35,9187316318854703898670),(36,123707273224246),(37,15101018143),(39,132503030603822),(41,134152365170802),(46,7464753769368126177029977337618449),(48,871582331249792817666055667744),(52,1277980),(53,5111783784082888659485049294815279),(56,4868357715826667284900997350473759),(58,1116995521522630702),(60,113809051148334),(61,113810124955694),(62,8855369480777396781102),(64,2157939308590392963786150591463319825063485149159276953632),(65,1581242),(66,111225787599529900205940815),(69,136355213721630),(71,15436537977),(73,1053969320290599027),(74,616564568016381491697576468526),(75,309521583996838996413585424416),(77,4543799551110257259754182165364767),(78,1040445326396375174),(79,1117016964952383602),(80,127007486132377),(81,12214255649),(82,34155954793723863614480398),(84,132503030833198),(85,41875732709681865544706648199357792282),(89,5030488226035647576346263380418592),(92,1040455772025577518),(93,1040432681274703918),(95,873804443132731438),(96,75264635128894884081279129),(97,309519165923762285324668370958),(98,1121523314701435022),(99,9298240006267967332398),(102,1062218749553330349896507187232),(107,102815948431406),(110,2535581007247682051848164851703840),(116,1017933925329191026),(118,127007485796367),(120,76171477094579491499458674),(121,91277921235013572783104045),(123,8671010159969885372462),(124,7969925791630234894470),(125,1117015867454496920),(127,126456119312486),(129,15436537971),(130,10551947481160811274251),(131,1121523315506749554),(132,1044962120432017454),(133,8265019652512937033761),(134,126458871070816),(135,842268248410013742),(138,7600932357311963480079),(140,12550660142),(144,100062001020956),(146,1080969475833340048),(147,1058448728111824942),(149,1121523314097201198),(150,3166841946426044148029137236295895989476368410),(151,1013417130757177478),(152,16644489331),(153,1058472920723505266),(154,136903493304434),(155,8265069188810302971962),(156,1499307),(157,16644522039),(158,1841990940500246534),(162,1085494518957351078),(168,4584369330238999902557572564484155),(169,1053962723153625202),(170,16644497523),(171,9150666051479267237934),(172,864778000343957537),(173,15101091960),(174,1058448727105191982),(176,68613440102104832433602606),(177,8855495628299160141870),(178,4169401060404111015953),(179,113809185431598),(181,136902285377694),(182,576914214040456032428866527264),(183,16980033651),(184,1085494518957006894),(185,8855365002463449587776),(186,12953501811),(187,1058470170803527726),(188,279803768576604373966018437152),(190,41875550224943700085279670314656514080),(191,7600900817820719300686),(192,571996912770715029295381872671),(193,9150666053128870813811),(194,136354475810912),(196,136355549864131),(197,131956093272176),(198,69520872489714884996612142),(199,37783211994006760236449824),(202,954876934147817625),(203,5131840852932020230212804009000990),(204,1040451924339040370),(205,309519165923789312967598931985),(206,932352335853781039),(207,15436882102),(208,106663836270726),(209,106664104706182),(210,106664641577094),(211,15234908294),(213,1925315),(215,14905419600110310195234),(216,106663970488454),(217,106664238923910),(218,106664775794822),(219,12987070831176561827872),(221,8276094665860160089348510792810521),(223,9150593980686123450457),(224,9150666051477119844486),(225,120408738046066),(228,100616656707630),(229,129205167022126),(230,100616522227758),(231,9298276030116109803634),(232,127004935774254),(233,127004801294382),(235,1044962120431624238),(236,96768433111086),(237,127005875298350),(238,132503030800430),(240,1085481322737287215),(241,15503999111),(242,93469629595694),(243,896344759624742151614636867626),(244,102266863403066),(247,9298240006267967594703),(248,94019452526638),(249,9298240006265819816070),(251,127006882013353),(252,8634116671821929963566),(253,97318121644078),(254,11476811910),(255,3925101312742167678799194081404364583195639833),(256,1040445325590814774),(257,1058472921126265026),(258,9150666051479267647654),(259,97318390079534),(263,103915459821614),(264,93469830922286),(265,309519165923766780676683456544),(266,1085494517078237230),(267,68613440138141325228826670),(268,127007486132407),(269,873778601589260334),(270,136904701649103),(271,8523413684433464639535),(272,7822351844538921918606),(273,1058472921126355058),(274,113812541005870),(275,15168200807),(276,9335110970919221739634),(277,871585958248666644077842006032),(279,1657386792058101839),(280,542281209981927381692559122446),(281,4612122915974116999197),(282,1040428282355720238),(283,873795096142823470),(284,8670987648019868377134),(285,16376160370),(286,120960977158258),(287,571986937915114554884065484846),(288,542281209981927381693565763615),(290,1017933924523991154),(291,1058448727910498350),(292,873798943695290414),(293,1085460978416599086),(294,41875712484228992996991608041315025010),(295,986394980821024882),(296,127006680727599),(298,11812266030),(299,11142342363015744405542),(300,128104447197230),(302,7121294495597609680942),(303,79724190687278),(304,1085494515131858990),(305,136354878382226),(306,70730536080009972350771246),(307,309519165923789312967666040849),(308,1044962122311065646),(309,129205166727214),(310,10588994101595125514272),(311,208915598712892),(312,846779545893888046),(315,8375664084310824402990),(318,136904701501593),(320,9003065053097269018671),(321,66195846802871445372493870),(322,16644300855),(323,932338592495231022),(325,8670811979043004538926),(327,74962256293718160435380270),(328,132504037572639),(329,279803768724178326555627741209),(330,1085468126920122414),(331,71032730672954526699405358),(332,6936818037214422122542),(333,139101107339295),(334,1121523315976249390),(335,70729318626414207733481519),(336,75264155599124507647008815),(337,127008760717358),(338,1040428280677720110),(339,8892371096552592654450),(340,8633846428353745231919),(341,127558852075566),(342,810742502202130478),(344,1058449279075696686),(345,792351447766887042228163149856),(346,1058448728715903022),(347,76473192009125537338515503),(348,1080966727187955758),(349,8634062628076712517679),(350,9298276008122387439731),(351,11289920815357093109778),(352,1085494515199189038),(353,1040445324785672238),(354,41875550224955186282680709375343329312),(356,102816485367922),(357,1121511768084078706),(358,16174727283),(359,102816619585650),(360,1040432681274720302),(361,72844680538322124657705006),(362,34155954793723862473629710),(364,76473192153242926383783983),(365,8523269561548874498094),(366,62569069307995462026018862),(367,12483747898),(368,1085466478256726062),(370,1040455770146414638),(371,8670811988390463815726),(372,1103511113872875566),(373,63140865398124028221031242144504447048),(374,1040455770548789294),(376,71031550081317865027158062),(377,124259512262770),(378,69823841746828046554710062),(379,100616522113070),(380,1040455772629164078),(382,1085494517681938478),(384,8671010159969080066095),(386,9187559541825710022702),(388,4103507277653807241283252995609058716256960546),(389,131953677353072),(390,71032730817071915744944174),(391,1040437628204556334),(392,102816686727334),(395,1085458779393286190),(397,8486511167644636069904),(398,4198768307423682060056341107703839),(402,67707446794734001946312736),(403,2434136757675242939008448914014232),(404,1049465722005815506),(405,13577312604387119996975),(407,1581239),(408,5111761499046967445958431825199134),(409,8671010159969885929586),(417,16643448862),(420,1116998273120780440),(421,995408780903792754),(422,34156139382775536758947882),(423,76171477175660780352585842),(426,8276094665860160089355107862577177),(429,138553901629564),(444,1032479775902164654429017956383),(451,869297544567799922),(458,1139535512979595432),(467,7362824205291480153206371719323709),(481,297137347494842347175700660264),(496,116561924391106),(497,119310703411353),(501,126456052187152),(514,8486515697085337190534),(523,309514329630138465305336471566),(524,13087727646),(531,7158183480144126066802),(536,7600932343567262728207),(538,4612095891075535970329),(539,128657491869899),(540,1860030078961049617),(542,136903761952962),(543,5276061569846257909791),(544,15200626076826045120544),(545,121510599205058),(546,6715317473095985897526),(549,98968060395688),(551,9335110967619881549938),(554,15033688160),(560,12322785372643577421855),(564,121510599155912),(582,842273747646120104),(586,8892389116448727490754),(587,954878033860771985),(588,132506252238926),(594,6899906535768945041562),(595,15033966688),(604,14295916658),(606,1121511768487010418),(607,14698569842),(609,14161174642),(613,65893098771575330949005467),(617,12215115830),(619,98967590625448),(621,106664104779910),(623,1135043461982658749),(625,977397681264582702),(626,41875550224943698609323945795846004768),(627,819754099772031091),(636,34155733486838173420216345),(641,72846340961464289342849070),(652,8855491084563197567006),(657,1040455772629549103),(659,542281209391555010140188172302),(688,792727004046802990),(689,34155069282441135797829663),(690,4169319980767075622929),(693,8080516178031825715357),(694,98967926169768),(697,134154512654450),(703,15052993577442018426905),(704,98967590600871),(705,9298086840439994327101),(709,129208120270962),(711,15436898419),(712,15705333875),(720,8670956116774357254286),(726,9150666051477992169518),(731,75264155662188647130833010),(742,13282196222757367775272),(743,136905372786883),(748,8634062628074497925234),(753,8296297847301297351307029624668192),(760,9187320822454533054599),(763,238046415151118),(771,136352327688256),(772,1860030079967690783),(773,37480722275694266527842348),(774,1139543212648317098),(776,9150296712870456139806),(777,15503917263),(779,7969939295831846011032),(781,1135039063399415980),(782,1135037413930401981),(783,37783211994024354503131168),(784,34155991763780352531103776),(791,123707944517696),(804,134705409581170),(808,105563720744993),(809,134154512908402),(810,124258908258418),(812,309519165923793816569373777949),(817,13724918087124272185396),(818,1121523314701467842),(819,136905641074802),(820,136905640812658),(824,1135043461982658740),(834,37783396411922745173442592),(835,1053944578527313966),(839,1022419930287661190),(841,124255217016946),(842,136904366006386),(844,1499200),(845,100615918239774),(859,122414291183444772698456095),(875,36271464338120168576712728),(878,127007486042278),(881,129208119517298),(882,127008694198414),(885,34156139261156903793066016),(895,3416349),(901,3547423),(903,1769969634775760968),(907,1080990919330226329),(908,990912327095312498),(910,2535581007247792759326507889188896),(914,17531121683048928624328710),(917,990912328102273183),(920,3547439),(924,3383607),(928,911198830801286066893874798640),(929,869297544567668850),(936,194065950040078),(939,3547457),(942,1837534626316075062),(949,1080990919330308294),(950,131956495769712),(953,14942425704640249831496),(955,3481935),(960,1053962173465280654),(962,124259512238194),(963,1010265462141132823407404638240),(965,3514715),(974,86871217586206),(979,105565398384704),(980,1008911880251637793),(986,32342381650910976496230442),(989,9334903784442890092658),(991,131951194325104),(1001,112736502093620529255030818),(1003,128652659441770),(1005,15705358563),(1008,16644882614),(1018,96718234826095207838384153),(1023,24181431311140196295327758),(1029,1080977169931051089),(1046,9150638968849547518027),(1051,1040455771018895529),(1060,15570853990),(1061,1884353),(1066,7158183480143924740210),(1067,9298276030114096889970),(1068,134155586650226),(1074,7707939643711617773690042519765057),(1080,9298194926832661831741),(1081,131956831862896),(1095,1121524412870746278),(1098,1058459725644046478),(1101,100065357119542),(1103,102264380375098),(1104,126457663111246),(1105,105562915258432),(1110,113259496652878),(1112,119856566419546),(1114,123155101302880),(1119,23879015370781403396653070),(1120,124257364500594),(1121,109412398870107956041179215),(1123,8634058125577939419334),(1138,986399381619105906),(1143,1116998272919207993),(1144,8634116677870720508108),(1158,107212048482320),(1184,129207314800787),(1194,123617277192009961460531234),(1202,842266599142613106),(1215,34155991687204313848209440),(1224,264946977058585738679398121486),(1248,2292152473388800892537029227970585),(1249,16644882547),(1256,14497136807),(1259,12987070831177367224352),(1260,19647110820264355939172366),(1262,120411020378226),(1264,1080969473349263407),(1268,873801144060657778),(1273,120410080493682),(1274,3383583),(1277,16980426934),(1278,3383599),(1279,9150621011629736509529),(1280,69518842983037269615321177),(1282,1017928977057505394),(1283,871584749913088801011032358944),(1287,1008911880251736097),(1288,75262790449983911955054706),(1299,16912736380),(1302,120960977551474),(1307,846779546565165170),(1308,11806425149669892284448),(1311,16175120566),(1314,23878683261842879380979743),(1319,1013423728900579470),(1320,9150296712868308394014),(1323,9335174021861613166706),(1326,10403045406),(1327,1288082821822488590),(1330,1121520564580032626),(1331,34154552733070276633559054),(1332,1771099121151472033806),(1335,176473763995662),(1336,2398346971950310744078),(1338,1139513522008596634),(1339,138548264091772),(1340,3514721),(1342,106390084321065885076414496),(1343,16644489375),(1345,136351656951838),(1347,309520072249192106574746091552),(1348,126458468417626),(1349,707150362641645626),(1350,3383643),(1356,127007553347786),(1361,14765744323),(1362,36574175444396339576037408),(1363,136353267761230),(1365,3416445),(1370,136352328237120),(1371,12987016787981637378080),(1372,136354475720800),(1374,120411019862130),(1375,19647258394225192422604814),(1377,3383631),(1378,2892111),(1379,3416411),(1384,9298240005718076661856),(1386,9298140911124588765262),(1388,15503745190),(1389,2398328957551801262094),(1393,7342856270845887489854323978526750),(1396,3481969),(1397,1135030266030686301),(1398,134155586986098),(1399,3383659),(1402,37783211921949166198521888),(1407,842273747041992818),(1424,120960977428627),(1429,279807093454649707523289243680),(1430,9298023808193931911324),(1433,8338770595064497520754),(1435,14020088508102268911676),(1436,128107802738802),(1437,13577366650333239574576),(1444,16375767154),(1445,120410617782426),(1446,1121520564311597170),(1449,126457662562382),(1451,309519165813032273038830600224),(1454,104576695564619044209549341),(1458,6715263390866586460175),(1459,1302552),(1462,136353267212366),(1465,11806479192865420607517),(1467,13356005721448725102666),(1469,134702725243050),(1475,12765709902292852490266),(1476,1013413832088191132),(1477,8855364983771751915550),(1483,126456723038272),(1485,1017933924591100018),(1489,111225344855148633803726895),(1494,74962293205203111694614642),(1496,34155991687204313848217632),(1500,8265006121920630620221),(1504,14497235079),(1507,13893189767),(1508,100957333674368742474727496),(1509,34156139369260889183813712),(1510,102816485187731),(1513,74961665912330613857763511),(1514,747675611052908593),(1515,76171477238698530349047922),(1516,76171477063055943375306866),(1520,12550856883),(1521,1008911880251703329),(1523,869297544366366874),(1527,111225787599529898595065903),(1529,126458870521952),(1530,14020088509751939129436),(1532,8855365002462174257199),(1533,9298167939323516395550),(1536,6936818044912748806259),(1537,1080987069696835665),(1539,1121511768352768114),(1541,12550856818),(1542,1058472916629209118),(1544,309520072839559989372977274906),(1547,37782879903088132489469969),(1548,16644882615),(1550,13960241230),(1552,4543769840547211261093262703976465),(1555,6899902032168378056819),(1557,1135043461982617789),(1559,1121516714007257202),(1562,1013430322950365298),(1564,87420973400118),(1565,10671407158),(1574,932347937874485393),(1581,1116992773347090489),(1582,11806479192865622065184),(1583,14020088509201847689301),(1585,309519165923712737481087778833),(1594,57128644878783260614418486),(1595,127558852821199),(1599,1121530463204868153),(1603,2398324453952106733582),(1605,15436529779),(1608,309514329630138468605683433504),(1622,102816485294234),(1632,12214255646),(1644,103366643761299),(1646,1499166),(1647,10551947455322220896270),(1648,711654512695975969),(1666,127008761307302),(1667,13893132430),(1668,136351723749400),(1679,927828394320977935),(1686,12987070831177165439005),(1688,12322934001327489499150),(1690,7600923336362504347663),(1691,13577312604388730609711),(1703,842268247806033966),(1706,102816753819818),(1709,127008760971335),(1712,927828394523099279),(1713,1135026963334570077),(1714,9150566928848098377817),(1716,111234162421339913628229664),(1718,12322906976431257542670),(1726,8855301933380122583070),(1727,7969939295830436675730),(1734,129203220455454),(1736,12987016787981905813536),(1741,1117024664621359272),(1743,9298140884736309698590),(1752,8855364996965891448886),(1755,7600878300365559554063),(1759,8855364983772758269967),(1760,106696854030842772377174048),(1765,7464550728467797728579036809797680),(1767,309519165923789313519502458912),(1768,13356005721448725102634),(1771,106664910217350),(1778,1139516269445447713),(1779,9298240006265819512966),(1783,13355924648408021327914),(1784,119857371906203),(1790,1859767),(1792,124806650757288),(1797,8043627195683057156252),(1800,990912328102273181),(1806,12282216478),(1809,86871217659934),(1812,136354878177310),(1815,136350045986846),(1816,292764765259030545),(1819,126454440845342),(1820,126456052301854),(1821,1040418382992457758),(1823,123707273232414),(1824,1139513522210095258),(1829,136355548913776),(1835,1769667),(1844,1035926881885814886),(1856,1621361843598065703),(1859,2914801762269296590879),(1874,106664977424518),(1884,37782510941179011878092831),(1903,96768164479022),(1910,127558851551271),(1911,1288072927291637791),(1917,279807093454708262015361998880),(1920,34155991763780352463994912),(1926,279803768724178326555694850080),(1928,309517351944682983435171766286),(1930,136351656935452),(1941,23878388113937700028153887),(1949,873801144329461894),(1951,9298212975316300472413),(1956,100066162270238),(1960,136354073067610),(1965,138555109589116),(1966,128658296430698),(1968,129204831371294),(1970,136351656837136),(1978,136355549462640),(1979,126456052252696),(1987,9298275991627162722397),(1988,9298086840441269624910),(1991,9298240005716868702286),(1992,136354878570574),(2002,131956831314032),(2005,1117024664487215311),(2012,2535581004225145997741678519263246),(2017,13614206068893428342816),(2031,136354878382214),(2051,16711950531),(2058,1053962723153625235),(2069,1040432130646196270),(2079,126456722620471),(2080,126456723587136),(2081,136355146809450),(2083,128658296979562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577927 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe00186c50275 0x4ea020c67712d5 0x2242001c0030d86 0x40018875011e) (w 0x134a037c08300af 0x1ce001806f01c2 0xb6a043c00309a5 0x2661898a5101a2)) (q (w 0x22e04180010115 0x384056c0030401 0x1cc0c180730116 0x242698c0c816b) (w 0x240fc88748013 0x20c0008073016a 0x38404380098006 0x40c64540098012))) (q (q (w 0x32635d8008816b 0x922068c0db0435 0x23fa075c22500f6 0x240405a8027063a) (w 0x23d4064891110ea 0x3be001808311ee 0x3f607186bb03e5 0x3bc0718d0701a1)) (q (w 0x6ac4a08de681a3 0x318a088c6bb01c6 0x22d400a88a30916 0x2e6c3eb889f14ee) (w 0x20c0c581110fb6 0x7ca088c6bb01c6 0x5208dc0e30356 0x22c453b88b51f72)))) (q (q (q (w 0x36c0b3805500fa 0x59c088833103d2 0x3bc07186bb01a2 0x21c00ac009016a) (w 0x2b400ac01501d6 0x15b4196823e80fb 0x2b64023902b1dbe 0x76c36e404783b6)) (q (w 0x31203ec01500fa 0x5f2056c66507ae 0x242c04188010916 0x59c05640b58006) (w 0x3dc48080c9016a 0x2400a807d11f6 0x3dc0fc40098006 0x240ed8ad900fa))) (q (q (w 0x12c004c00d002a 0x15a00ac0031982 0x24025c0830d8a 0x2202bc01501c2) (w 0x540ed8ad90406 0x59c76f407d80ae 0xddc04b82731afa 0x223435f88930a32)) (q (w 0x20c000889110ee 0x5434c81db0012 0x2410e807d00ae 0x1ec343400980ae) (w 0x540ed807d0012 0x21d2004c00d00ae 0xc00480830522 0x23c00ac00309a6))))) (q (q (q (q (w 0x1b0c04180011122 0x15e00a80e10012 0x76c56c84950011 0x2fea03dc01500ae) (w 0x224c1bb8af50d92 0x21dc15e807b0132 0x40ed8ad90d32 0x15c00486bd0106)) (q (w 0x24c00a80e1002a 0x1b0c00a805703b6 0x384606407b8012 0x1ec041800103f2) (w 0x24361801500ae 0x86443a4009801a 0x20c000807310fa 0x80418040158006))) (q (q (w 0x384043801480af 0xde447f4015802a 0xddc62e874f004e 0x5464586bb1222) (w 0x9fc43a80a311ea 0xc04188f71216 0xc00480570012 0x1ce35d801480af)) (q (w 0x242438e80031222 0x240c47a88f700ae 0xc48580830146 0x1b1448040578012) (w 0x15e001801500ae 0x15e02b86c30029 0x15a03dc6791111 0x38c0f9407d85be)))) (q (q (q (w 0x1cc08d8056811f 0x25e36280148127 0x2660ce849b1839 0x95c2d585af0699) (w 0xbac2ba40a384fe 0x121c53c8aab016b 0x18843e587c30912 0x27d435b40c58c4e)) (q (w 0x1fa422080b48193 0x6bc06480d18f26 0xdfc06285c70b8a 0x15405640eb8702) (w 0x3de171830881df 0x8ec0d381a510b1 0x20c27288b48223 0x1f4039800901c6))) (q (q (w 0x15c06d80570126 0x117c04c4009812e 0x1b0c006800880af 0x130c1654009802a) (w 0x1ce0438008802b 0xc03980e31875 0x1aec04540098012 0x21d4013800680e7)) (q (w 0x20c367400791ee 0xbc480407d80e6 0xc04188f710ea 0x22e34c802f8012) (w 0x119c1f280950211 0x11c3a680551586 0x19e444480e30566 0x220c449848106ee)))))) (q (q (q (q (q (w 0x11443e887f111a 0x1cc0048083064a 0x11e045802f00fa 0x240018083000d) (w 0x12fc08a8230800f 0x21e449f81ab01b6 0x1c49b80091266 0x24d203ec083008e)) (q (w 0x25140b9807d1d72 0x20c4898879126e 0x3872039c0730012 0x11c0038009008a) (w 0xa6a023c0730106 0x24c46f340738106 0x24d429384c101c6 0x34d40398945082e))) (q (q (w 0x21e4499893702e6 0x11c09b802f0106 0x3bb423340738012 0x12040cb407d84b6) (w 0x114446888310fe 0x20c004804700e6 0x7c34d4093805e 0x19e45ab88890b82)) (q (w 0x120413f80931126 0x11443f888d1106 0x20c09b802f00e6 0x8c2039c009008e) (w 0x105c49a8093897e 0x34d400086bb128a 0x21e4499893702e6 0x11c0418913127e)))) (q (q (q (w 0x220204ac0730012 0x31746488755019a 0x9fc03786bb1126 0x22344418c0d0902) (w 0x11443b887d10fe 0x11c0398007012a 0x3372023c0090106 0x20c004808b008a)) (q (w 0x11434c402f805e 0xbc00380090106 0x1be07181c0808b 0x1c71480db10fa) (w 0x542039c045005e 0x2fec1bb84bf1bfa 0x14641bb8dcf0a5e 0x222c03986bb1126))) (q (q (w 0x21e443f888d1106 0x11c041804510ee 0x1e01780070012 0x1a017c00309a6) (w 0x2ca003c02f01c2 0x12c003402f9b62 0x1140708087008b 0x21d406d806e808b)) (q (w 0x11404180010006 0x11e0708086808b 0x2b8c4404045808a 0x1c36280448097) (w 0x20c0008418808b 0x401c001804511f6 0x1e0068007008a 0x14bc5fd84bf0499))))) (q (q (q (q (w 0x224444983770d0a 0x4441887910ee 0x2635e80090106 0x22022c6c9000d) (w 0x1b2444886731b1a 0x38c0418001000e 0x20c000800310ea 0xc06a88748013)) (q (w 0x8ca001c0830002 0x1af444188930c22 0x1c0018a51008a 0x4004884710f2) (w 0x1a000c00d0106 0x6ea000c0010d86 0x11c0004003836e 0x1f02003c3510003))) (q (q (w 0x2014139862b0872 0x76449981730f52 0x3f7c17b82870516 0x250c49b893b0b86) (w 0x1f8419782b910f2 0x69a004c0010396 0x634472817700f2 0x11600081cb085e)) (q (w 0x1b3a00cc0190001 0x28dc17382cf0f76 0x241d187e11386 0x112004c0010396) (w 0x10bc0bb858f1816 0x163c18240458002 0xbc2023c0010012 0x1be000815d0052)))) (q (q (q (w 0x1bc08f826b1bcd 0x402380090d76 0x33840af803c8013 0xb1c000403d8002) (w 0x1be1648000808f 0x2039c3910001 0x72c0004083871e 0x22e4f48000810f)) (q (w 0x204ac11f0001 0x4740004097822e 0x2ce1af80008133 0x2066c38b0001) (w 0xd9c00041098226 0x4561b580008227 0x208bc3690001 0xdb4000411b872e))) (q (q (w 0x47e00382be823b 0x209bc2cf0001 0xd7400040d781ae 0x51e1b080008277) (w 0x20a8c0071515 0x2dec000415f940a 0x5de472800082d3 0x20bdc2170001)) (q (w 0x2594000417d98ea 0x62e52b80008307 0x20c6ccd90001 0x1c392419794ca) (w 0x67611c8000800f 0x20d4c2470001 0x3554000410f821e 0x6ee24680008357))))))) (q (q (q (q (q (q (w 0x20e5c4a50001 0x28dc00041e99c16 0x7e612e800083e7 0x2100c4bd0001) (w 0x2ccc00042039c82 0x8961388000842f 0x2118c2770001 0x2f3400042338502)) (q (w 0x8ee14180008473 0x211fc7190001 0x2f5c00042479a9e 0x9365ec80008493) (w 0x212bc2970001 0x109c000417f82fe 0x976347800084b7 0x2138c2990001))) (q (q (w 0x38440004277853e 0xa0e57f80008503 0x2143cc010001 0xad4000428b8562) (w 0xa462b58000851b 0x214bc72b0001 0x28440004299856e 0xa7e5f380008537)) (q (w 0x2158c2b90001 0xaec0004127824e 0x2fe05f80008567 0x215acb210001) (w 0xe5400042b79816 0xaee18880008573 0x215ecbe10001 0x309c00042bf85a6)))) (q (q (q (w 0xb2616c8000858f 0x2165c8c10001 0xe1c00042cf8e86 0xb5e174800085a7) (w 0x2063c0c70001 0x9ac00042d9911e 0x27e04f800084d7 0x216dc2f50001)) (q (w 0x1d400042df995a 0xb9e42a800080eb 0x2174cc4d0001 0xc1400041198232) (w 0x58e0b1800085df 0x2178c30d0001 0x17c400042f59e76 0x5860b0800085ef))) (q (q (w 0x20aec15d0001 0x44000430594ea 0x4610882ac8003 0x73c078410f821e) (w 0x3c625f824505e6 0x3c404586971579 0x243ed878515da 0xf20e7c9fb1916)) (q (w 0x4dc3c241298252 0x240e787db1386 0xcdc0e482ba8423 0x35c17b8dd68393) (w 0x3fa122c1cf0422 0x91408e80950cf2 0x3fe0e782bd039e 0x90c0e680290ac1))))) (q (q (q (q (w 0x7cc5a683a10366 0xa4407f818b1736 0x1f6c10881c9048a 0x260e7832f0012) (w 0x2207fc2b90c19 0xbc20c5c7e10d86 0xa3414182bf0b1e 0x9ac0da41cd810e)) (q (w 0x6ec08980ff0742 0x73404a823b0152 0xcbc04382950522 0x4dc10b885681ff) (w 0x1f6c4e186c30d7a 0x62c00486c301fe 0x3fc04a826281ff 0x260c580090d86))) (q (q (w 0x43a019c0330f01 0xb7c08e81a500f2 0x8bc4ba40ff8306 0xb7403c80328317) (w 0xce089818d0116 0x972003c22d000d 0x3fc03ccdf104d6 0x322c004808705de)) (q (w 0x138c5e0418d8fc2 0x1a5416581b10062 0x69606b819709ae 0xcc05980310ca9) (w 0x6343ed81a501fe 0x2ce3f080091916 0x53c07a805502b9 0x15dc3cf870b0296)))) (q (q (q (w 0xd6c54484810a6a 0x27ec05988731142 0x40400340ff8012 0x35b45c385e700ca) (w 0x2b0c5468aef020a 0x373c3cf87930e16 0x17f421085350aee 0x411c1ad8a890902)) (q (w 0x38e407f88731142 0x3400489fb0166 0x6d2003ca3f021a 0x306400340658212) (w 0x1aec36180c68167 0x38c1968ea481ff 0x5760b38246820b 0x574408828904cd))) (q (q (w 0x271c49d81051cd2 0xcbc33c8f5d1316 0x1aec2c780ff0392 0xcb415d41058562) (w 0x72406b81f109ae 0x343618104831b 0x2fcc00480070166 0x2a343228516820b)) (q (w 0x36441d387931186 0x24ec21085351b9e 0x2d4c7ae898b138e 0xcbc15886bb0cf2) (w 0x163c07f81050012 0x2cc36180070166 0x1c15b800d17e6 0x40540d140078232)))))) (q (q (q (q (q (w 0xb7c0874009810e 0x3fe36480c68167 0xeba082c6bf000d 0x12442789110706) (w 0x2d7447e410f91ee 0x124484884f1222 0x1e40ce41a591fe 0x6760cf800680f3)) (q (w 0x21c089811b1be1 0x163c17a825701fe 0x1c0718045056e 0xbd41464045833a) (w 0x379a07fc19d01c6 0x1c07180950d7e 0x11403c80ff033a 0x11600386c901fe))) (q (q (w 0x6746eb80e30339 0x1e44e1828280f3 0x1e600386c5033a 0x270c12486930499) (w 0x1143ed819d020a 0x46400386c500f2 0xa342c88fab000f 0x130c3388572808b)) (q (w 0x1e636082cf0c26 0x1e436786b300a5 0xd3a029c007022e 0x1afc30984c309f6) (w 0x45c2d681a300a6 0x68a022c007008a 0x5f46e740538546 0x3dd47ad8f51154e)))) (q (q (q (w 0x3b7c03a86770386 0x129c01c82650252 0x1b341d9885700d2 0xa3436082cf053e) (w 0x1ed203cc11706de 0x2a9c0a98f510a6e 0x12bc2c38ab92086 0x1acc034865310b2)) (q (w 0x45c14686cf060a 0x35c022813100f2 0x23343e940ff8416 0x19dc18a85390cc6) (w 0x6941378b370d52 0x1e2c3f483ad075e 0x1ee43db8aef0eae 0x17f47a884210bce))) (q (q (w 0x3d6c8218aa702a6 0x3fc35f8ab51eea 0x45c1b7828d1506 0x35c022813100f2) (w 0x11608e800d0416 0x9c41fb81f704a9 0x1c09d81310116 0x74c0d04079808a)) (q (w 0x4540c1824303b2 0x3fe00380790262 0x7dc01686490221 0xb940598183046a) (w 0x11403780ff0896 0x11603c80070262 0x1e618783b303f1 0x25144028c211269))))) (q (q (q (q (w 0x137c32940ff927a 0xb9c04584c30c26 0x4c435e82fd0346 0x852082c045000e) (w 0x54a08dc261005a 0x4a60988087020a 0x18c4028845d07c1 0xaac18b85d10c5a)) (q (w 0x130c25c81a303a6 0x1c04182fb0ca6 0x234281405181ae 0x32c30e83490c72) (w 0x130c3298c2b07ba 0x77408d807f0346 0x14426b82610ba6 0x1c35e86cb002e))) (q (q (w 0x4c408b80d7008a 0x4140948087086e 0x22c08d827080a3 0x4c402880070276) (w 0x74c0454051808a 0xb7c08e82e103b2 0x1c022813100a2 0x14604a8052808b)) (q (w 0x1c02285ad09b5 0x14c17e84da80a7 0x366a029c007008a 0x2af401482ab04b2) (w 0x114046c0950346 0x18aa082c131000e 0x1ffc3e0805517aa 0x12046f7842115de)))) (q (q (q (w 0x2ae48218aa71ea2 0x161c2e08a83156a 0x136c0e981570556 0x11410580f50032) (w 0x1afc3608053010e 0x4160828131000e 0x5ea046c08d000d 0x1c2c139814d00aa)) (q (w 0x37442fe87b9069a 0x17045418f5b2086 0x82c0ab82ab0b0e 0x19647a8411b810e) (w 0x4a67ad9043154e 0x1a4c03485871506 0x23408d81a304b6 0x1140a380f50032))) (q (q (w 0x4c40298007010e 0x18cc0bd4053820a 0x68c0b880290556 0x1c0298045012a) (w 0xaac3198254811b 0x14c022814704b6 0x1146f880070262 0xf42534053811a)) (q (w 0xf632880690d9a 0x379a029c00d00a5 0x1a046c0070586 0x49a082c0950382) (w 0x46e11a81fb00fe 0x49e00381090381 0x75a09dc07f0435 0x51e0f2802d0c66)))))))) (q (q (q (q (q (q (q (w 0x14c0abc0af046d 0x112c0894171808a 0xc3c16980bf00f2 0x293c3674079800e) (w 0x44c42c80730b6a 0x794008806f02d2 0x194a008c15d02ce 0x70401980b70d66)) (q (w 0x14c16181050116 0x114003813102c6 0xcc1218b88817f 0x2fc3678171024a) (w 0xb0c0938011020a 0x58c0298079008a 0x3dd2008c0070262 0x216403985870252))) (q (q (w 0x132c03781690226 0x49c03481fb040e 0x4402981711506 0x4c40b18045020a) (w 0x83c0f44033800e 0x4940f281d10b02 0xcc03f807902e2 0x1c08281270022)) (q (w 0x460298131008a 0xce0e9802903c9 0x4600380530022 0x1af416180af0049) (w 0x14c09880070022 0x2dc09d4073808a 0xab403781690ca6 0x5c402780a900fe)))) (q (q (q (w 0x4c400380110582 0x116039804500a6 0x2c0e98147046d 0x14c0088045000e) (w 0x81441b80ba8017 0x1d2008c1db051e 0x442c881a90ce6 0x116003800b03b6)) (q (w 0x11409b813905b5 0x46003800b0022 0x512022c1390015 0xafc05482d10462) (w 0x440ed804503b2 0x16fa005c0070016 0x1644003876b13a2 0x4600383f1010e))) (q (q (w 0x373c48040098012 0x242c484891111fa 0x440048aeb0cf6 0x1b1411c811706de) (w 0x135c0d180470406 0x2c0438591053a 0x3c02004c0d7000e 0x23fc47e89010a6a)) (q (w 0x9cc33d890b1222 0x11631e8c108023 0x21c2c882a3000d 0x11c0068008808f) (w 0x21c2c880508013 0x42023c0070012 0xbe417685b90b82 0x21c2c886bb03a6))))) (q (q (q (q (w 0x24362804709b6 0x192008c00b000e 0x1b140088a0f03c6 0xa7426b80090d8e) (w 0x1c04380d70b22 0x2c408e40098016 0x392008c009058e 0x99c3fd40478e2e)) (q (w 0x35f4441888b1102 0x91a027c88d1126 0x23f40388f1100aa 0x242448888ff109e) (w 0x14633d8f4909ce 0x2c35d80af0119 0xe82029c0110012 0x25414381b30d8e))) (q (q (w 0x11a038c6bb012e 0x1c0298591015e 0x2540da40478022 0x90c0ab405380e2) (w 0x31c143811b1c02 0x4402380070d76 0x22fa038c00b0012 0x1f5c21884211ab6)) (q (w 0x5440bf81a10f3a 0x1ce07a80070212 0x1c42c882e500a2 0x14c02380070d76) (w 0x14600580090022 0x240435180ab0651 0x19ec00e88ff11fa 0x31c16b81ab0d8a)))) (q (q (q (w 0x1962038c0f50d76 0x213c47e853b008a 0x242c484891111fe 0x194038867b1e92) (w 0x3d4023805300a2 0x1c00586bb0022 0x90c14340118012 0x4ac36382af024a)) (q (w 0x7940ec825f005a 0x34008404583a6 0x1c0058009008a 0x2c1f8812a8013) (w 0x22409f4011800e 0x7ec02682091dbe 0x159453c822a808b 0x1bac1d78f8f0eaa))) (q (q (w 0x13c60180ff17aa 0xf8405380451ac2 0xfb43298c070cce 0x1aec00c834b0986) (w 0x74409586c70d8a 0x10dc003800b0bae 0xdbc1d080110bb2 0x1aec0d182e70116)) (q (w 0x135c00481630d8e 0xfdc003800b01ae 0x2c06b84d70256 0x22c08e4011800e) (w 0x3802022c0090022 0xac0ec812b0486 0x2cc02281d3005a 0x1c0058011022a)))))) (q (q (q (q (q (w 0x4ac1fb84da8023 0x1c00580d709ae 0x2bc04e402b8022 0xac00880070586) (w 0x11612e8072805b 0x11e1d0808b0225 0x90c03f82250435 0x1140238157040e)) (q (w 0x58c00586c70d76 0xb40158011000e 0x1c01580330012 0x540d34011801a) (w 0x240058011032e 0x260c21a8830802b 0x2bac04d8f0112e2 0x22043da887e8057))) (q (q (w 0x1704575802b1c76 0x6415580d302a6 0x1a4138836f02c6 0x9cc014817a8057) (w 0x82c00a80310056 0x1b1435d82df02c2 0x161c00381b90d8e 0x4410084af032e)) (q (w 0x79a00ac0090016 0x1c2c577814b0096 0x11dc31587cd0f82 0x17541f0804d08ba) (w 0xaac25c80170b82 0x10dc00586bb0032 0xae00382a504e6 0x82c015812504a9)))) (q (q (q (w 0x1bc04180970226 0x161c35d81bd0c36 0xa6c01880f5032e 0x441008163002a) (w 0x24003800b0d8e 0xac25f81228057 0x441008015016e 0x30200ac0090016)) (q (w 0x5401e8be30106 0x1b1c008806f0cd2 0x1b0c00580090d8a 0x72c59640098016) (w 0x46197828d0516 0x442c882d904d1 0xa0c35d81c903b2 0xaec1968021031a))) (q (q (w 0x24003800b03b6 0x1544ec8e228023 0x543628be2802b 0xc4c34c832f0212) (w 0x6340ec82730672 0xcb4010801101ea 0x240ed800b0576 0x276452e4015800e)) (q (w 0x4407a801502b2 0xce41898699065e 0x6340ec827300aa 0x2c15d832d0042) (w 0x464003800903b6 0x27f4561807c800f 0x28e44bf874d0b82 0xaa408a400984fe))))) (q (q (q (q (w 0xa04427400b8286 0x36442a0841d0a5e 0x463cf877b1a62 0x124427838314e1) (w 0x17dc48880111202 0x337a008c8f704fe 0x43c427874d13ea 0x23fc53e89010092)) (q (w 0x9fc2fb879f0022 0x242c0ba891111ee 0x46166800711fa 0x5613f83830dd5) (w 0x42010c75114f9 0x19ec43a80071b6e 0x19ec00e861302de 0x1aec0aa40119916))) (q (q (w 0x75415d401d8022 0x74047402b866e 0xcbc303401d8022 0x24d416487a6805b) (w 0xcbc49e877b1ada 0x3d414c87a68063 0xcbc018870b029a 0x24cc69a893702e6)) (q (w 0x101c1e14031865e 0x18ac26785ff03ea 0x242bc85770656 0x17dc240879f0f9a) (w 0x19cc4e689b71346 0x2db42d2827f00ce 0xc435d89c30067 0xc600e80070022)))) (q (q (q (w 0xc601886bb1c95 0x14bc49a82b51145 0x38c3a88d9114fa 0x19c1978945126e) (w 0x1160e28a68807b 0x120400483130576 0x299a004c27f00ce 0x11e13f8abf01ee)) (q (w 0x1ebc1898955031d 0x3a040f682bb0cb6 0x11ec02381c5000a 0x1f341958d3708fe) (w 0x2b444ce89a50bee 0xf400488b3132e 0x19c2d2868105fe 0x121c62f8004807b))) (q (q (w 0x372c1958d69008e 0x17dc3cf87cd0fe6 0x13e15988ac8097 0x4f431f81010a35) (w 0x18456a857f17ea 0x20c400f804f12e2 0xcac2e0848701aa 0x1e7c3e687f31b96)) (q (w 0x12c031805f0f1a 0xbfc4ba89731f1e 0xcbc4998bf912f6 0x1a042d288ab1306) (w 0x36c0ef88ac803f 0x1d5c51c83130576 0x1c1978933003e 0x740038011007a))))))) (q (q (q (q (q (q (w 0x17f4025401f8062 0x19e445e89c71336 0x9fc17f80671eba 0x1a0400f8b9716a6) (w 0x740038011065e 0xcc303401f8062 0x4400f89c3065e 0xeb200fc01d000e)) (q (w 0xce197893f14de 0x15fc01ec0d5107d 0x267c0db89af0f0e 0x12c4aa80328097) (w 0x275446289af0f3e 0x1c197893f04f2 0x1efa019c97d0bee 0xc4c15d80db03be))) (q (q (w 0xc8401e40338066 0x1d341d783b112aa 0x17dc3cf804b0c12 0x23144d780070066) (w 0xcbc49f89d512fa 0xc400f8dbf1f4a 0x1aa200fc0070022 0x143d7865b12aa)) (q (w 0x11fc23d8e8103da 0x17f45f780471a6e 0xc6362801e800b 0x276a016c011005a) (w 0x23344db86bf000a 0x19cc3e687f3139a 0x2db417f80670bee 0x1c00885a5005a)))) (q (q (q (w 0x270c018801f003a 0x1600f876d0062 0xa4451c820b0035 0xe0442387570e62) (w 0x543e68bfb06fe 0x17f45f78efb1656 0x224401586bb1126 0xbfc4418b8b154a)) (q (w 0x222c43f888510de 0xcbc43c827f003a 0x1c002888d0022 0x1471786c50b4a) (w 0x178a002c00500f6 0xc13a827903fe 0x1824001c74d0f26 0x6e3618004802b))) (q (q (w 0x20200ec47d0dad 0x7e171838103d6 0xcbc30380151a11 0x276c4d189b7119a) (w 0x6c00286730d7a 0x2b6a015c0070022 0xac7438a71003e 0xbfc0a789f50f26)) (q (w 0xcbc303800700ce 0x276c4d189b7119a 0x1435e801b0ce6 0x1600286c90022) (w 0x16002801b16d9 0x16002801b1c5d 0x6e00886c301f9 0x165c2cc8d37135d))))) (q (q (q (q (w 0x1c0228d04803f 0x164434c800704fe 0x6c07780e30616 0x6e3618011000a) (w 0x55400d81030021 0x275c4ed401b8022 0x42015c9a31326 0x6c03d80050432)) (q (w 0x460368036800b 0xfc002c00d0009 0x15041c182128037 0x6c0708004805b) (w 0x162c16580e4800b 0x78c0e0401b8dc6 0xada018c58b013e 0xc6447e4033800a))) (q (q (w 0x1400d40379062 0x27d477788a08037 0x38e401eca390e9a 0x2f8c003801b2082) (w 0xb5201fc0050032 0x3cac08689071b62 0x1400c827f00ce 0x21d201bc037000e)) (q (w 0x410401b881f0632 0x28fc5f1801b007e 0x1b2443940378036 0xdc8208007007a) (w 0x316a01ecf610036 0x6c820803d0d8a 0xde019800d006e 0xf9427789dd1269)))) (q (q (q (w 0x1c23085791ada 0x1b0c0b9403d800a 0x24f449b8ab5007a 0x1c1c3bb8d35006e) (w 0x21e477789f50f26 0xf65f180071266 0x1aec2b1802f1571 0xbe0028019000e)) (q (w 0x1af401786bb154d 0x23fa017c03d17c6 0x24040138db10186 0x9fc2b189091222) (w 0x1c03380050032 0xc4fa8a5e807f 0x29144db8843119a 0x275a001c0670cee))) (q (q (w 0x5447f84f71b82 0x240c4138027121e 0x2ae47ad80031132 0x1401f86c311de) (w 0xbac0304003800e 0x3d4243815315aa 0x29e40a58b3b1ad2 0x1d544fa8aab15d2)) (q (w 0x1fd43a6874f0ea6 0x1c00c8bf91f1e 0x25d401e8be3000a 0xdc4bd898312e6) (w 0x1b0c47e86771062 0x2f8c01b8003154e 0x2e8a001c02f007a 0x1c28c80191f86)))))) (q (q (q (q (q (w 0x1aec44986c3000a 0x21fc5f180371506 0xf443a83191106 0x62001c003103e) (w 0x1afc00140158d92 0x1c2b18014805f 0x3c444274015800a 0xf6013804911fe)) (q (w 0x19c00a89091222 0x2a9a00ac005000e 0xbc31780150d8a 0x38fc0068003006e) (w 0x379a001c0330006 0x1b0c06c86bb0dc6 0xbe81f8015800a 0x2cea01bc09902a5))) (q (q (w 0x2ba469885e704a6 0x1e4c3cc8ac315de 0xdc49a842114fa 0x5cc35d89450bfa) (w 0x1c49980050032 0x1b0c017893d001a 0x36437181c0805f 0xc0178ab4807f)) (q (w 0x2ad4362893711ee 0x1160708002805f 0x7f4000402f805e 0x604c80d901be) (w 0x289c44d85350525 0x37c22a88b116ce 0x64017800701b2 0x1400180010d76)))) (q (q (q (w 0x600180151142 0x243a00ac005007d 0x101c500860b01e6 0x1d045d889ff099e) (w 0x9fc503848102f2 0x1d4c574874d13fa 0x3e4451c875514f2 0x177c3528015021a)) (q (w 0x1c0028019001a 0x23bc01780030d9e 0x31fc78640018002 0xf8429784690cce) (w 0x41c11e8b391696 0x1c04c84bf13e6 0x8aa00ac00d000a 0x2ba453c802300ba))) (q (q (w 0x3cfc6b189fd1586 0x3c343a687530eaa 0xfe240800d1472 0x1d742fe89551655) (w 0x226448189091222 0x3400383190642 0x20ca023c0050032 0x11c422883d01ba)) (q (w 0x1a040038015007e 0x16940028019001a 0x26411e40158d76 0x2ee4109852f15d6) (w 0x2ba402e880f0046 0x1d343a989fd1586 0x24044ce89a50fea 0x340038015106a))))) (q (q (q (q (w 0x435d80050032 0x219200ac003005e 0x2cec40580231f12 0x1d3c3a98aab15d2) (w 0x23f44c1897b0fea 0x1aec00a89731062 0x9fc00680010006 0x1c01780050032)) (q (w 0xfc18c8f76802b 0x134c01b810d1142 0xc00c80150d76 0x140008007005e) (w 0x3594552882c802b 0x1da45e4841d052e 0x111c26784070e1e 0x2e8c55b8bb10a5e))) (q (q (w 0x2b0c13f84811e1a 0x7c3aa8a790e9a 0x3451c875315d2 0xc2d28ab9154e) (w 0x23bc0008007005e 0x1f840028019002a 0xc6c4384001802a 0x29fc3618000802b)) (q (w 0xa000c6c50006 0xc2698001050a 0xc043f04001808a 0x1aec00282b7000e) (w 0xadc55a40038002 0x8fc014809c803f 0x11dc29788c708e6 0x1d5453c85790aea)))) (q (q (q (w 0x3ec00f8a391572 0x13bc1f880070032 0x415b88ef0c26 0x1aec35f801f800a) (w 0xadc82040038006 0xadc3f04023800a 0x1af400186bb000a 0x9b40a740039bca)) (q (w 0x24dc49a8945005f 0xbc419403790f2 0x1c0358c87106a 0x143328199043a) (w 0x184c27780ad00aa 0x24040178910807f 0x87415b803f11fe 0x15400286650332))) (q (q (w 0xfe30984ef015a 0x21d45fd89c11105 0xdc13f803f103e 0x640cc805509de) (w 0x87433280ad0c26 0x1400082b7000e 0x379a01bc6c30006 0xfe2178177178e)) (q (w 0x11600080050006 0x10a423784431459 0x22c21e83f30052 0x12fc16587851afe) (w 0x1143ed8005056e 0xa636180370002 0x4d2022c0370045 0x10f411084b90c2e))))))))) (q (q (q (q (q (q (q (w 0x1544088047912a 0x19f418c8c871c62 0x1415b8f77000e 0x200402a80468097) (w 0xadc0038e3115b6 0x11041aa404f800a 0x17dc4fa89550f3e 0x14613f814f14e2)) (q (w 0x1c02a804716c9 0x482023c005056e 0x11c53880510706 0x2264481804f0642) (w 0xd6c7bb8a890096 0x1c13f8005056e 0x6400080290006 0x3d8401b8045000a))) (q (q (w 0x47a023c005056e 0x3a042e68307035a 0x40439b87ad0806 0x52c35b8b3b1a6e) (w 0x1d4c4fa873915d2 0xc643fa88bd0e9a 0x1c13f80050cfa 0x1454109404b8bfa)) (q (w 0x171c0d78b7706fe 0x28c69b820d0b4e 0x2bbc574814b0d6e 0x1d343a989f513fa) (w 0x1714068404f8bfa 0x6bc29a80c50192 0xc8418f83811202 0x13c1d883af021e)))) (q (q (q (w 0x17f4003827f000a 0x12c48389031132 0x411c1ad8f771512 0x11c71c8005056e) (w 0x1415b80450032 0xa401b86810006 0xadc55a80038d86 0x6044d14029800a)) (q (w 0xadc29181c30086 0x1b9201bc007000a 0x6400f827f087e 0xc04014800311de) (w 0x40038005056e 0x23c436480fa803f 0x19dc40c8043893a 0x10c40040458c26))) (q (q (w 0x23bc718801f008a 0x184c00383010052 0xc01b8005056e 0xadc0018a830002) (w 0xadc00187e1000a 0x1a001c00d000a 0x415b80030542 0xadc53f401f800a)) (q (w 0x7e001801f000a 0x16840bb8077034d 0x1404c842f03de 0x195c5a481108053) (w 0x9fc0b28015150e 0x21cc06f85350632 0xd6c7bb867d021a 0x134c81f80291512))))) (q (q (q (q (w 0x1c35d86c30d8a 0x7c0018001056e 0x7c0114029800a 0x26406f82768047) (w 0xc0148005000e 0x14d400a82128087 0x1aec1ad810d04ce 0x10c5448029208e)) (q (w 0x1b0c15b887304fe 0x8c00f80050006 0x5633e86c5000e 0x14d417484450425) (w 0x1aec1ad810d058a 0x10c5448029208e 0x1b0c15b887304fe 0x7c00280010006))) (q (q (w 0x1b1400a80070046 0x1415b801f0fc2 0xe3608001801a 0x56000832f0035) (w 0x1f8400dc6c70001 0x54000832f003f 0x8e3668000802b 0x18a43d6827b0b99)) (q (w 0x12040428d690ee6 0x1c1c57484f90316 0x17f477789f50f26 0x29f404988328053) (w 0x1c03380050ea2 0x9c01088fe8087 0x19dc0144021800a 0xa619781851eb6)))) (q (q (q (w 0xa442280431069 0x1436585a50032 0xc00380010072 0xcbc553801b002a) (w 0x8e011801b0002 0x242c010803d1201 0x36dc47e89111212 0x54001832f0046)) (q (w 0x1400086cb000e 0x6c000832f1506 0x4197801b0fc2 0x1419783328007) (w 0x441198024802b 0x66c30f88190cae 0x19dc7ba8f510bfa 0x1c0c28f5b006e))) (q (q (w 0x6fc36586c1065e 0x5401c86c70b4a 0x400280030d9a 0x4363832f1506) (w 0x1a0c23b8bca8043 0x3ec29a861f11e2 0x17f401b86131ea2 0x243c488890b1202)) (q (w 0x5401c802110ea 0x1b2c36386cd037e 0x419785a50d82 0x1401f40038006) (w 0xcbc001801e8043 0x6c1a140038002 0xa00dc0030292 0x6c000832f09a6)))))) (q (q (q (q (q (w 0x140994001801a 0x30bc065824e8007 0x8200dc0050002 0x228200fc005089e) (w 0x64003903f0ac6 0x36c40524021800a 0x23dc47e8db7120e 0x1400c810d0042)) (q (w 0x379a010ce39000e 0x142c586e30596 0x2b6a014c6bb0047 0x4d201bca690606) (w 0x225406981950116 0x15402c83eb007b 0x9fc0028001006e 0xc9a01fc00710e6))) (q (q (w 0x2b6c0e3837f0702 0x39c0038a6914e2 0xf45b240438002 0x1a04000804300aa) (w 0x240c44c8007000a 0x410413f803f120e 0x1c1ad88730042 0x867b080290d76)) (q (w 0x1f8401080050061 0x8600282b70042 0xb2c5d640298d86 0x162c01480210dc6) (w 0xcc01487e1000a 0x8a2014c6c50043 0x92018c021000a 0x40028c350196)))) (q (q (q (w 0xc601480210062 0x1f8201ec0cb0001 0x1401480310446 0x8600680330042) (w 0x5cc69a803b1265 0x413e8007000a 0x16dc11e40298d86 0x24da018c097000a)) (q (w 0x1a014d0410052 0x84c4c1403b8482 0xec4bd85831f12 0x1413e84bf0032) (w 0xee35d80070002 0x9fc522827d12e5 0x4003803b133e 0x3a201dc0310d86))) (q (q (w 0x1f6c0028001185e 0x9c01080290076 0x1d442bb4029800a 0x413e81731a6a) (w 0x24d44a28535000e 0x22b201dc029126e 0x64069827f148a 0x14000827d007a)) (q (w 0x1b0c35d803b000e 0x24401a80f88077 0x9fc01e803700aa 0x61c00380050032) (w 0x65424b804d0002 0x19f401688a110c6 0x434162835b148a 0x6434a827f208e))))) (q (q (q (q (w 0x1c00280010a16 0xec3ed86bb2082 0xd636180210052 0x17f477d827d11f9) (w 0x242c35d89110a6a 0x242447f88f70002 0xee36180070042 0x14d42fe80eb0425)) (q (w 0x242c35d827f1222 0x240c44c8681000a 0x1b0c483800711fe 0x23dc48089090076) (w 0xa60108029006a 0xc443f8d9f1df5 0x1464016884704fa 0x444686bb1126))) (q (q (w 0x222c4418879000e 0x38dc36180210052 0x2ad4014c02910ea 0x2a9c0768036805b) (w 0xb47ba856304fe 0xb600380290002 0x36c4018c0a10001 0x2404487890b154a)) (q (w 0x1c014802d11ee 0x2d201ac6bd005b 0x8f431c852f0bf6 0x1e4c3818aab1672) (w 0x4b45b9403b93ea 0x3c547c383831a5a 0x1e4c01d80f5012e 0x1c0c4fa86ff0e9a)))) (q (q (q (w 0x70c46689b71eb6 0x11f4777847704e6 0x2914033852708f2 0x1c55a8ab9154e) (w 0x12fc014802d006a 0x6641f1403b800a 0x4002803b0c26 0x72013c005004e)) (q (w 0x119401581b70992 0x2b1c3bb87930a2e 0x14d4381870713ea 0x19c2108eef136e) (w 0x19dc00080e7000e 0x740508aa6803b 0x2ae48218f511eb6 0xd401380290002))) (q (q (w 0x34c44d401d8042 0x3d40c38141017a 0x23f460b89911002 0x14d400080071b6e) (w 0x23fc00282a70062 0x1a141b78383109e 0x243c48888ff0a6a 0x7447b89011212)) (q (w 0x840168035004e 0x2a0c01487e10052 0x7600680330052 0x1b1400e40278d7e) (w 0xae4f080368053 0x3c4069803d034d 0xa40138001000a 0xc60148ab4805b))))))) (q (q (q (q (q (w 0x3d6c55380670185 0x11dc13f90431ea2 0x64c36485850032 0xa40138021000e) (w 0x141430980170062 0x14016801d0002 0x124364802a806b 0x3d6c5538f111e2a)) (q (w 0xd468f90431ea2 0x400385050c26 0xa4013801d0042 0x1f82010c031005a) (w 0x7471f80210052 0x200ec033001a 0x7600e8021819e 0x1b1c00e40278d82))) (q (q (w 0x3c406981a68053 0x14013832f0052 0x400e80070566 0x6c3f040038006) (w 0xe00e832f0006 0x9c00e86cb0045 0x6c01487e08037 0x3d4200dc01d065e)) (q (w 0x8e7ad8aa71e22 0xcbc0118067154d 0x6c00e8039000e 0x2a0c0348003004e) (w 0x8e00e832f0052 0x40c8800b000d 0x92005c01d019a 0x5c005810901a6)))) (q (q (q (w 0x6c01480050002 0x3401180270006 0x29f45628d6c8017 0x6147ad8aa71ea2) (w 0x9c19780050032 0x7400d80390006 0x2c60180071a3e 0x3400e86cb0052)) (q (w 0x2843ed40038042 0x1400f802901e2 0x9c00e832f0002 0x2bc13b40018006) (w 0x5400280070382 0x7400a8011003a 0x1f8400080290006 0x2e00e832f0052))) (q (q (w 0x3d6c7a8819b1ec9 0x1c19780050032 0x7400180150072 0x1b1c0058185004e) (w 0x72000c001003a 0x1b2c00680011096 0x600e86cd003a 0x3c00040038796)) (q (w 0x1e1e88000800b 0x2005c3c90001 0xf54000400f878a 0x4e00980008023) (w 0x200ac3c70001 0x4c0fe401787a6 0x5ac0c44019800a 0x3c00180010172))))) (q (q (q (q (w 0xbfc0b580408037 0x24498401d8002 0x7447d832f0216 0x21f43df894912a2) (w 0x2600280130002 0x760008005025d 0x19cc0ad401f85fe 0x7c47d815f0002)) (q (w 0x2c00180010012 0x1410f40098036 0x30e417f8003001e 0x46400980050012) (w 0xc11340098012 0x864ad801f8002 0x942004c0010012 0x3c00085cf17a6))) (q (q (w 0x8e0058011000e 0x2a8c04b86bd0add 0x5c00880090a5a 0x4600580150002) (w 0x82012c24b1219 0x8e00080090046 0x395c4b784ef005d 0x254443e80090d7a)) (q (w 0x4008894d001a 0x15402d80248023 0x1400080091292 0x21f401180110032) (w 0x57c10f40098002 0x240ad84050ce6 0x3c002800b0006 0x72005c0130002)))) (q (q (q (w 0x2c00484050172 0x4c0008003001e 0x87c4ad4009800a 0x14004801f01c2) (w 0x464000800f0006 0x2e22f80098012 0x4600481e10001 0x31dc23b816d0d31)) (q (w 0x256c2778a990a46 0x1efc4a8801f1cae 0xc004800d0022 0x140098001002a) (w 0x16004800100ae 0x1407085230041 0xe00180010012 0x11d400440058232))) (q (q (w 0x11b2006c015001e 0x3e00a8009001e 0x34004800302cd 0x7c31888488013) (w 0x24000800f095a 0x1262003c007002e 0x1e00380010016 0x4002801b0041)) (w 0x70006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h55 h59 h69 h75 h95 h107 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577927 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1008 82),(R u34 Z1810 34),Z2761⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1192,Z2019,Z3071⟩,⟨⟨Z631,Z4041,Z631,Z631⟩,(R u59 Z1345 59),(R u107 Z2254 107),Z3460⟩,⟨⟨Z806,Z4112,Z806,Z806⟩,Z1515,(R u128 Z2478 128),Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3920,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1070 u69 69),Z1866,Z2875⟩,⟨⟨(R u1 Z424 1),Z3987,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1223,Z2053,(R u128 Z3116 128)⟩,⟨⟨(R Z665 u69 69),Z4058,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1411,Z2307,Z3519⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4138,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1552,(R u98 (R u82 Z2586 82) 98),Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3937,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u34 Z1916 34),(R u59 Z2916 59)⟩,⟨⟨Z497,Z4007,Z497,Z497⟩,Z1262,(R u107 Z2103 107),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z720,Z4076,Z720,Z720⟩,Z1439,Z2345,Z3591⟩,⟨⟨(R u82 Z914 82),Z4154,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u34 (R u1 Z1668 1) 34),Z2647,Z3826⟩⟩,⟨⟨⟨Z315,Z3954,Z315,Z315⟩,Z1158,Z1971,Z2978⟩,⟨⟨(R u107 (R u75 Z557 75) 107),Z4024,(R u107 (R u75 Z557 75) 107),(R u107 (R u75 Z557 75) 107)⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3328⟩,⟨⟨Z782,Z4095,Z782,Z782⟩,Z1481,Z2374,Z3637⟩,⟨Z964,(R u98 Z1742 98),Z2710,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3905,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R u34 Z1814 34),Z2776⟩,⟨⟨Z384,Z3975,Z384,Z384⟩,Z1202,Z2028,(R u59 Z3079 59)⟩,⟨⟨Z637,Z4045,Z637,Z637⟩,Z1369,(R u107 Z2258 107),Z3465⟩,⟨⟨Z815,Z4126,Z815,Z815⟩,Z1528,Z2512,Z3738⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3924,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1076,Z1880,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2057,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,Z1421,(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨⟨(R u18 Z886 18),Z4142,(R u18 Z886 18),(R u18 Z886 18)⟩,Z1623,(R u59 Z2602 59),Z3793⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R u82 Z1119 82),(R u98 Z1932 98),Z2947⟩,⟨⟨(R u75 Z541 75),Z4011,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1268,(R u34 Z2119 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,Z1443,Z2358,Z3604⟩,⟨⟨Z935,Z4158,Z935,Z935⟩,(R u98 (R u65 Z1694 65) 98),Z2664,Z3830⟩⟩,⟨⟨⟨Z331,Z3958,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),(R (R Z1984 u47 47) u55 55),Z2995⟩,⟨⟨(R Z588 u11 11),Z4028,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u18 Z1305 18),(R u107 (R u75 Z2205 75) 107),Z3339⟩,⟨⟨Z786,Z4099,Z786,Z786⟩,(R (R Z1496 u95 95) u125 125),Z2378,Z3644⟩,⟨(R u18 Z971 18),(R u107 Z1777 107),(R (R Z2726 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u98 Z1829 98),Z2783⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,Z1212,Z2041,Z3091⟩,⟨⟨Z648,Z4049,Z648,Z648⟩,(R (R Z1389 u95 95) u123 123),Z2275,Z3491⟩,⟨⟨Z820,Z4130,Z820,Z820⟩,Z1533,Z2539,Z3756⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3928,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u18 Z1087 18),(R Z1900 u69 69),(R u128 Z2902 128)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3998,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1235,Z2070,(R u128 Z3215 128)⟩,⟨⟨Z701,Z4066,Z701,Z701⟩,Z1426,Z2330,Z3543⟩,⟨⟨(R u82 Z901 82),Z4146,(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R Z1631 u31 31) u64 64),(R u59 Z2614 59),Z3801⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3945,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1129,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u75 Z546 75),Z4015,(R u75 Z546 75),(R u75 Z546 75)⟩,Z1277,(R u34 Z2131 34),Z3317⟩,⟨⟨(R (R (R Z750 u11 11) u31 31) u47 47),Z4086,(R (R (R Z750 u11 11) u31 31) u47 47),(R (R (R Z750 u11 11) u31 31) u47 47)⟩,Z1447,Z2363,Z3616⟩,⟨⟨Z950,Z4162,Z950,Z950⟩,(R u98 Z1730 98),Z2679,Z3848⟩⟩,⟨⟨⟨Z335,Z3962,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z3017⟩,⟨⟨(R u75 Z601 75),Z4032,(R u75 Z601 75),(R u75 Z601 75)⟩,(R u82 Z1322 82),Z2236,Z3399⟩,⟨⟨Z791,Z4104,Z791,Z791⟩,Z1501,Z2435,Z3665⟩,⟨(R u18 Z982 18),(R u107 Z1789 107),(R (R Z2747 u119 119) u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3916,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,(R u98 Z1841 98),Z2800⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,Z1216,Z2045,(R u128 Z3110 128)⟩,⟨⟨Z656,Z4053,Z656,Z656⟩,Z1400,(R Z2298 u47 47),Z3498⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4134,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1538,(R u34 (R u18 Z2560 18) 34),Z3761⟩⟩,⟨⟨⟨Z174,Z3933,Z174,Z174⟩,(R u18 Z1094 18),Z1905,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z452 65),Z4003,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R u107 Z2093 107),(R Z3228 u125 125)⟩,⟨⟨Z713,Z4072,Z713,Z713⟩,Z1430,Z2335,Z3572⟩,⟨⟨(R u82 Z907 82),Z4150,(R u82 Z907 82),(R u82 Z907 82)⟩,(R Z1653 u95 95),(R (R Z2642 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨Z308,Z3949,Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1949 98),Z2966⟩,⟨⟨(R u107 (R u75 Z551 75) 107),Z4019,(R u107 (R u75 Z551 75) 107),(R u107 (R u75 Z551 75) 107)⟩,Z1286,(R u98 Z2148 98),Z3321⟩,⟨⟨Z778,Z4091,Z778,Z778⟩,(R (R Z1471 u31 31) u61 61),Z2368,Z3620⟩,⟨⟨Z960,Z4166,Z960,Z960⟩,(R u98 Z1736 98),Z2683,Z3854⟩⟩,⟨⟨⟨Z345,Z3966,Z345,Z345⟩,Z1187,Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,(R u82 Z1331 82),(R Z2247 u43 43),Z3437⟩,⟨⟨Z795,Z4108,Z795,Z795⟩,Z1507,(R (R Z2460 u47 47) u64 64),Z3686⟩,⟨(R u82 Z998 82),Z1795,(R (R Z2752 u119 119) u125 125),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3902,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1009 82),(R u34 Z1811 34),Z2762⟩,⟨⟨Z353,Z3972,Z353,Z353⟩,Z1197,Z2020,(R u59 Z3073 59)⟩,⟨⟨Z632,Z4042,Z632,Z632⟩,(R u59 Z1350 59),(R u107 Z2255 107),Z3462⟩,⟨⟨Z807,Z4113,Z807,Z807⟩,Z1516,(R u128 Z2480 128),Z3726⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3921,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1072 u69 69),Z1867,Z2878⟩,⟨⟨(R u1 Z426 1),Z3988,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,Z2054,(R Z3121 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4059,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1412,Z2311,Z3521⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4139,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1606,(R u98 (R u82 Z2587 82) 98),Z3767⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3938,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R u34 Z1917 34),Z2922⟩,⟨⟨Z498,Z4008,Z498,Z498⟩,Z1264,(R u107 Z2106 107),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z721,Z4077,Z721,Z721⟩,Z1440,Z2354,Z3594⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4155,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u34 (R u1 Z1669 1) 34),Z2652,Z3827⟩⟩,⟨⟨⟨Z317,Z3955,Z317,Z317⟩,Z1161,(R (R Z1979 u47 47) u55 55),Z2989⟩,⟨⟨(R u107 (R u75 Z558 75) 107),Z4025,(R u107 (R u75 Z558 75) 107),(R u107 (R u75 Z558 75) 107)⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3333⟩,⟨⟨Z783,Z4096,Z783,Z783⟩,Z1490,Z2375,Z3639⟩,⟨Z966,(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u98 Z1826 98),Z2778⟩,⟨⟨Z385,Z3976,Z385,Z385⟩,Z1205,Z2031,(R u59 Z3080 59)⟩,⟨⟨Z638,Z4046,Z638,Z638⟩,(R u75 Z1370 75),(R u107 Z2259 107),Z3467⟩,⟨⟨Z816,Z4127,Z816,Z816⟩,Z1529,Z2525,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z1881,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z3993,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,Z2058,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z690,Z4063,Z690,Z690⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨⟨(R u18 Z890 18),Z4143,(R u18 Z890 18),(R u18 Z890 18)⟩,(R (R Z1628 u31 31) u64 64),(R u59 Z2603 59),Z3794⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,(R u82 Z1120 82),(R u98 Z1936 98),Z2948⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4012,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,Z1271,(R u34 Z2125 34),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z4083,(R (R (R Z747 u11 11) u31 31) u47 47),(R (R (R Z747 u11 11) u31 31) u47 47)⟩,Z1444,Z2359,Z3613⟩,⟨⟨Z941,Z4159,Z941,Z941⟩,(R u98 (R u65 Z1695 65) 98),Z2665,Z3831⟩⟩,⟨⟨⟨Z332,Z3959,Z332,Z332⟩,(R Z1178 u119 119),Z1997,Z2997⟩,⟨⟨(R Z590 u11 11),Z4029,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u18 Z1306 18),(R u107 (R u75 Z2211 75) 107),Z3341⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,(R (R Z1497 u95 95) u125 125),Z2379,Z3651⟩,⟨(R u18 Z972 18),Z1779,Z2733,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1044,(R u98 Z1836 98),Z2787⟩,⟨⟨Z402,Z3980,Z402,Z402⟩,Z1213,Z2042,(R Z3097 u64 64)⟩,⟨⟨Z650,Z4050,Z650,Z650⟩,Z1394,Z2276,Z3493⟩,⟨⟨Z821,Z4131,Z821,Z821⟩,Z1534,Z2541,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R Z1901 u69 69),(R u128 Z2903 128)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3999,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1236,Z2083,(R u128 Z3216 128)⟩,⟨⟨Z704,Z4067,Z704,Z704⟩,Z1427,Z2331,Z3546⟩,⟨⟨(R u82 Z902 82),Z4147,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u128 Z1647 128),Z2623,Z3803⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3946,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1132,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4016,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,Z1280,(R u34 Z2132 34),Z3318⟩,⟨⟨(R u75 Z761 75),Z4088,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1455,Z2364,Z3617⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,(R u98 Z1731 98),Z2680,Z3849⟩⟩,⟨⟨⟨Z336,Z3963,Z336,Z336⟩,Z1182,(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z617,Z4033,Z617,Z617⟩,(R u82 Z1323 82),Z2240,Z3405⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,Z1502,(R (R Z2456 u47 47) u64 64),Z3680⟩,⟨(R u18 Z983 18),(R u107 Z1790 107),(R (R Z2748 u119 119) u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,Z1850,Z2801⟩,⟨⟨Z406,Z3984,Z406,Z406⟩,Z1217,Z2046,Z3111⟩,⟨⟨Z657,Z4055,Z657,Z657⟩,Z1401,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4135,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1540,(R u34 (R u18 Z2561 18) 34),Z3762⟩⟩,⟨⟨⟨Z184,Z3934,Z184,Z184⟩,(R u82 Z1103 82),(R u34 Z1906 34),Z2912⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,Z1254,Z2096,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z716,Z4073,Z716,Z716⟩,Z1432,Z2339,Z3579⟩,⟨⟨(R u82 Z909 82),Z4151,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1659,(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨Z309,Z3951,Z309,Z309⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1950 98),Z2971⟩,⟨⟨(R u107 (R u75 Z554 75) 107),Z4020,(R u107 (R u75 Z554 75) 107),(R u107 (R u75 Z554 75) 107)⟩,Z1288,(R u98 Z2151 98),Z3323⟩,⟨⟨Z779,Z4092,Z779,Z779⟩,(R (R Z1473 u31 31) u61 61),Z2369,Z3632⟩,⟨⟨Z961,Z4167,Z961,Z961⟩,(R u98 Z1737 98),Z2696,Z3855⟩⟩,⟨⟨⟨Z346,Z3967,Z346,Z346⟩,Z1189,Z2014,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z626,Z4037,Z626,Z626⟩,(R u82 Z1332 82),(R u107 Z2250 107),Z3439⟩,⟨⟨Z796,Z4109,Z796,Z796⟩,Z1509,(R Z2461 u64 64),Z3688⟩,⟨(R u82 Z999 82),Z1799,Z2753,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3903,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1011 82),(R u34 Z1812 34),Z2767⟩,⟨⟨Z361,Z3973,Z361,Z361⟩,Z1199,Z2021,(R u59 Z3074 59)⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R u59 Z1356 59),(R u107 Z2256 107),Z3463⟩,⟨⟨Z812,Z4124,Z812,Z812⟩,Z1525,(R Z2483 u111 111),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1074 u69 69),Z1874,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z429 u11 11),Z3989,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1225,Z2055,Z3177⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1413,Z2320,Z3524⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4140,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1617,Z2594,Z3773⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3939,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R u34 Z1918 34),(R u59 Z2926 59)⟩,⟨⟨(R Z509 u66 66),Z4009,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1265,Z2109,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z722,Z4078,Z722,Z722⟩,Z1441,Z2356,Z3595⟩,⟨⟨Z917,Z4156,Z917,Z917⟩,(R u98 (R u65 Z1689 65) 98),Z2653,Z3828⟩⟩,⟨⟨⟨Z318,Z3956,Z318,Z318⟩,Z1167,(R (R Z1982 u47 47) u55 55),Z2992⟩,⟨⟨(R u75 Z559 75),Z4026,(R u75 Z559 75),(R u75 Z559 75)⟩,(R u18 Z1302 18),(R u107 Z2198 107),Z3335⟩,⟨⟨Z784,Z4097,Z784,Z784⟩,(R Z1494 u95 95),Z2376,Z3641⟩,⟨Z967,Z1746,(R (R Z2722 u55 55) u61 61),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u98 Z1827 98),Z2781⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,Z1210,Z2039,(R u59 Z3081 59)⟩,⟨⟨Z639,Z4047,Z639,Z639⟩,(R u75 Z1375 75),Z2262,Z3488⟩,⟨⟨Z817,Z4128,Z817,Z817⟩,Z1530,Z2537,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z1886,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z441 65),Z3994,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,Z2063,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z694,Z4064,Z694,Z694⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨⟨(R u18 Z891 18),Z4144,(R u18 Z891 18),(R u18 Z891 18)⟩,(R (R Z1629 u31 31) u64 64),(R u59 Z2608 59),Z3799⟩⟩,⟨⟨⟨Z288,Z3943,Z288,Z288⟩,(R u82 Z1121 82),(R u98 Z1937 98),Z2958⟩,⟨⟨(R u75 Z543 75),Z4013,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1273,(R u34 Z2126 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4084,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1445,Z2361,Z3614⟩,⟨⟨Z948,Z4160,Z948,Z948⟩,(R u34 Z1720 34),Z2671,Z3832⟩⟩,⟨⟨⟨Z333,Z3960,Z333,Z333⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨(R u75 Z594 75),Z4030,(R u75 Z594 75),(R u75 Z594 75)⟩,(R u82 Z1316 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3343⟩,⟨⟨Z789,Z4101,Z789,Z789⟩,(R (R Z1499 u95 95) u125 125),Z2380,Z3661⟩,⟨(R u18 Z974 18),(R u107 Z1780 107),Z2736,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3914,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1046,(R u98 Z1837 98),Z2788⟩,⟨⟨Z403,Z3981,Z403,Z403⟩,Z1214,Z2043,(R u128 Z3108 128)⟩,⟨⟨Z651,Z4051,Z651,Z651⟩,Z1395,Z2285,Z3495⟩,⟨⟨Z826,Z4132,Z826,Z826⟩,Z1535,(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,(R u18 Z1089 18),(R Z1903 u69 69),Z2904⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,(R Z2088 u43 43),(R u128 Z3217 128)⟩,⟨⟨Z706,Z4069,Z706,Z706⟩,Z1428,Z2332,Z3553⟩,⟨⟨(R u82 Z903 82),Z4148,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u128 Z1650 128),Z2636,Z3806⟩⟩,⟨⟨⟨Z300,Z3947,Z300,Z300⟩,Z1135,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4017,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,Z1282,(R u34 Z2135 34),Z3319⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4089,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3618⟩,⟨⟨Z952,Z4164,Z952,Z952⟩,(R u98 Z1732 98),Z2681,Z3850⟩⟩,⟨⟨⟨Z343,Z3964,Z343,Z343⟩,Z1184,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,(R u82 Z1325 82),Z2241,Z3432⟩,⟨⟨Z793,Z4106,Z793,Z793⟩,Z1503,(R (R Z2458 u47 47) u64 64),Z3682⟩,⟨(R u18 Z985 18),Z1791,(R (R Z2750 u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,Z1852,Z2804⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2047,(R u128 Z3114 128)⟩,⟨⟨Z660,Z4056,Z660,Z660⟩,Z1404,(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4136,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1542,(R u98 (R u82 Z2577 82) 98),Z3763⟩⟩,⟨⟨⟨Z185,Z3935,Z185,Z185⟩,(R u82 Z1107 82),(R u34 Z1910 34),(R u59 Z2914 59)⟩,⟨⟨Z486,Z4005,Z486,Z486⟩,Z1259,Z2100,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z718,Z4074,Z718,Z718⟩,Z1436,Z2341,Z3582⟩,⟨⟨(R u82 Z910 82),Z4152,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z310,Z3952,Z310,Z310⟩,(R (R Z1155 u31 31) u55 55),Z1955,Z2972⟩,⟨⟨(R u75 Z555 75),Z4021,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3325⟩,⟨⟨Z780,Z4093,Z780,Z780⟩,Z1478,Z2370,Z3633⟩,⟨Z962,(R u98 Z1739 98),Z2699,Z3856⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3968,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1190,Z2016,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z628,Z4038,Z628,Z628⟩,Z1337,(R u107 Z2252 107),Z3445⟩,⟨⟨Z797,Z4110,Z797,Z797⟩,Z1510,(R u128 Z2473 128),Z3697⟩,⟨(R u82 Z1000 82),(R u34 Z1801 34),Z2755,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3904,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1012 82),(R u34 Z1813 34),Z2768⟩,⟨⟨Z377,Z3974,Z377,Z377⟩,Z1200,Z2025,(R u59 Z3075 59)⟩,⟨⟨Z634,Z4044,Z634,Z634⟩,(R (R Z1362 u11 11) u31 31),(R u107 Z2257 107),Z3464⟩,⟨⟨Z814,Z4125,Z814,Z814⟩,Z1527,Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1075 u69 69),Z1877,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3991,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1226,Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4061,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1418,(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4141,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1620,(R u59 Z2596 59),Z3774⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3940,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u34 Z1922 34),Z2946⟩,⟨⟨(R u75 Z539 75),Z4010,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1267,Z2115,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z723,Z4079,Z723,Z723⟩,Z1442,Z2357,Z3596⟩,⟨⟨Z924,Z4157,Z924,Z924⟩,(R u98 (R u65 Z1692 65) 98),Z2654,Z3829⟩⟩,⟨⟨⟨Z320,Z3957,Z320,Z320⟩,(R Z1176 u95 95),(R (R Z1983 u47 47) u55 55),Z2994⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,(R u18 Z1303 18),(R u107 (R u75 Z2200 75) 107),Z3337⟩,⟨⟨Z785,Z4098,Z785,Z785⟩,(R (R Z1495 u95 95) u125 125),Z2377,Z3642⟩,⟨Z970,(R Z1770 u43 43),(R (R Z2724 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u98 Z1828 98),Z2782⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,Z1211,Z2040,Z3085⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,(R u75 Z1381 75),Z2267,Z3489⟩,⟨⟨Z818,Z4129,Z818,Z818⟩,Z1532,Z2538,Z3745⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3927,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z1083 18),Z1892,(R u128 Z2900 128)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3997,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1234,Z2064,(R u128 Z3214 128)⟩,⟨⟨Z695,Z4065,Z695,Z695⟩,Z1425,Z2329,Z3542⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4145,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R Z1630 u31 31) u64 64),(R u59 Z2609 59),Z3800⟩⟩,⟨⟨⟨Z289,Z3944,Z289,Z289⟩,Z1126,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4014,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,Z1274,(R u34 Z2128 34),(R u128 Z3316 128)⟩,⟨⟨(R (R (R Z749 u11 11) u31 31) u47 47),Z4085,(R (R (R Z749 u11 11) u31 31) u47 47),(R (R (R Z749 u11 11) u31 31) u47 47)⟩,Z1446,Z2362,Z3615⟩,⟨⟨Z949,Z4161,Z949,Z949⟩,(R u34 (R Z1729 u2 2) 34),Z2678,Z3847⟩⟩,⟨⟨⟨Z334,Z3961,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),(R Z2006 u111 111),Z3001⟩,⟨⟨(R u75 Z598 75),Z4031,(R u75 Z598 75),(R u75 Z598 75)⟩,(R u82 Z1319 82),Z2223,Z3395⟩,⟨⟨Z790,Z4102,Z790,Z790⟩,Z1500,Z2381,Z3663⟩,⟨(R u18 Z981 18),(R u107 Z1781 107),Z2745,Z3877⟩⟩⟩,⟨⟨⟨⟨Z88,Z3915,Z88,Z88⟩,Z1048,(R u98 Z1839 98),Z2789⟩,⟨⟨Z404,Z3982,Z404,Z404⟩,Z1215,Z2044,(R u128 Z3109 128)⟩,⟨⟨Z654,Z4052,Z654,Z654⟩,Z1399,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨⟨Z828,Z4133,Z828,Z828⟩,Z1536,(R u34 (R u18 Z2557 18) 34),Z3760⟩⟩,⟨⟨⟨Z173,Z3932,Z173,Z173⟩,(R u18 Z1093 18),(R Z1904 u69 69),(R u128 Z2905 128)⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u107 Z2091 107),Z3222⟩,⟨⟨Z707,Z4070,Z707,Z707⟩,Z1429,Z2333,Z3560⟩,⟨⟨(R u82 Z906 82),Z4149,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u128 Z1651 128),(R (R Z2641 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨Z307,Z3948,Z307,Z307⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),Z2965⟩,⟨⟨(R u75 Z550 75),Z4018,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1285,(R u98 Z2145 98),Z3320⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,(R (R Z1470 u31 31) u61 61),Z2367,Z3619⟩,⟨⟨Z953,Z4165,Z953,Z953⟩,(R u98 Z1735 98),Z2682,Z3852⟩⟩,⟨⟨⟨Z344,Z3965,Z344,Z344⟩,Z1186,Z2011,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,(R u82 Z1329 82),Z2242,Z3434⟩,⟨⟨Z794,Z4107,Z794,Z794⟩,Z1504,(R (R Z2459 u47 47) u64 64),Z3684⟩,⟨(R u82 Z997 82),(R u107 Z1792 107),(R Z2751 u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z3919,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1064,Z1854,Z2805⟩,⟨⟨(R u1 Z423 1),Z3986,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1222,Z2052,(R u128 Z3115 128)⟩,⟨⟨Z663,Z4057,Z663,Z663⟩,Z1406,(R (R Z2302 u47 47) u61 61),Z3517⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4137,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1548,(R u98 (R u82 Z2583 82) 98),Z3764⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,(R u82 Z1108 82),(R u34 Z1911 34),(R u59 Z2915 59)⟩,⟨⟨Z492,Z4006,Z492,Z492⟩,Z1260,(R u107 Z2102 107),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z719,Z4075,Z719,Z719⟩,Z1437,Z2343,Z3589⟩,⟨⟨(R u82 Z912 82),Z4153,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨Z314,Z3953,Z314,Z314⟩,Z1156,Z1958,Z2977⟩,⟨⟨(R u107 (R u75 Z556 75) 107),Z4022,(R u107 (R u75 Z556 75) 107),(R u107 (R u75 Z556 75) 107)⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3327⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,Z1479,Z2371,Z3635⟩,⟨Z963,(R u98 Z1740 98),Z2700,Z3857⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3969,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1191,Z2017,(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z630,Z4040,Z630,Z630⟩,Z1341,(R u107 Z2253 107),Z3452⟩,⟨⟨Z805,Z4111,Z805,Z805⟩,Z1513,(R u128 Z2477 128),Z3703⟩,⟨(R u82 Z1007 82),(R u34 Z1802 34),Z2756,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
