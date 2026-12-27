import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2400306 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597536) (lf 90119) (lf 90119)) (lf 1482915) (lf 14564270279) (lf 132506789224625)) (node (lf 43433863553039) (lf 8707709976289488486540) (lf 132505178546321) (lf 8658067553)) (node (lf 117108257235091) (lf 12685058197) (lf 119311441764505) (lf 113259361976336)) (node (lf 103914386137229) (lf 4362592287) (lf 127008828350631) (lf 1597603))) (node (node (node (lf 4764917767) (lf 131955220676686) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 927853687049044106) (lf 66528306159669)) (node (lf 113810124955787) (lf 35737416622121) (lf 117661905731730) (lf 3227941)) (node (lf 10268893319) (lf 66524816023605) (lf 68725987057755) (lf 10201096216)) (node (lf 87971601793166) (lf 106115490054320) (lf 132506789404841) (lf 1335420))) (node (node (node (lf 110511187435657) (lf 15435874394) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 15906480269) (lf 66528440164409)) (node (lf 97316511015053) (lf 132504104607919) (lf 1761367) (lf 3211591)) (node (lf 101715094462613) (lf 106115288703129) (lf 6510338079) (lf 10469457948)) (node (lf 53328528777233) (lf 1679555) (lf 1859755) (lf 12885426234))) (node (node (node (lf 13624500363) (lf 1876082) (lf 13624500363) (lf 13624500363)) (lf 4094009387) (lf 53331750412365) (lf 576529479565672508)) (node (lf 1204243) (lf 98968060313746) (lf 53332287348821) (lf 3285391)) (node (lf 32437673631771) (lf 35738222026781) (lf 827491) (lf 13087522846)) (node (lf 725166411895472272) (lf 113812943986823) (lf 7584210991) (lf 117660629778496)))) (node (node (node (node (lf 9518817198302440800262) (lf 16107724912) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 15638077641) (lf 132506990543024)) (node (lf 43432789794823) (lf 4058562945784431820814) (lf 1080978823360086160) (lf 8658034753)) (node (lf 117110136316053) (lf 12416606375) (lf 136903762026649) (lf 15369109520)) (node (lf 8117414157133615939724) (lf 1581121) (lf 127558852591782) (lf 1335386))) (node (node (node (lf 10134610055) (lf 14362034262) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 7315497035) (lf 136355885383860)) (node (lf 113811198697607) (lf 35737416605713) (lf 5973385237) (lf 3244331)) (node (lf 118208171532435) (lf 66524816023577) (lf 68725718605853) (lf 10201284632)) (node (lf 18144022470681) (lf 581699) (lf 136905372803241) (lf 13087653934))) (node (node (node (lf 1138699) (lf 1015898) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 4058707078566841499662) (lf 4722911483303528562776)) (node (lf 114909770817679) (lf 132503030833297) (lf 4353854988144777773078) (lf 3244363)) (node (lf 119307280507017) (lf 136902151184553) (lf 6376054863) (lf 117658213859356)) (node (lf 53330676293657) (lf 1876169) (lf 1941613) (lf 737338))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 62127843434513) (lf 1056879)) (node (lf 10134659219) (lf 4094107701) (lf 53332287348761) (lf 3277175)) (node (lf 87421711769747) (lf 68723570860061) (lf 1876195) (lf 10603986974)) (node (lf 319523) (lf 118211393151111) (lf 13503521126143398363182) (lf 15369502784)))) (node (node (node (node (lf 1597575) (lf 1015875) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 15638012041) (lf 64329148424243)) (node (lf 113809185431691) (lf 96218744414351) (lf 47834460741651) (lf 3162371)) (node (lf 17044108140563) (lf 101167016493206) (lf 1117012018828214424) (lf 136349106503696)) (node (lf 18144022454295) (lf 4722659250934311747616) (lf 66527500755017) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 14027432139) (lf 8121147479)) (node (lf 7600842263877932630150) (lf 62126769446929) (lf 14295916693) (lf 3350935)) (node (lf 14429708439) (lf 12416622745) (lf 68725718491165) (lf 126454038577176)) (node (lf 35736342749209) (lf 1630403) (lf 9150666052578913616040) (lf 11677728814))) (node (node (node (lf 10403029131) (lf 16107044960) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 114912858267791) (lf 136904835801273)) (node (lf 114910844559497) (lf 132504104607889) (lf 119311441748119) (lf 3228003)) (node (lf 119309428007049) (lf 33539064487963) (lf 53332555800609) (lf 131951865233436)) (node (lf 106113677910173) (lf 1026937276964864194) (lf 13429788191944442740780) (lf 15435874362))) (node (node (node (lf 112710479126669) (lf 16107061360) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 53331750363153) (lf 974943)) (node (lf 12013723795) (lf 7852171285) (lf 53332287332377) (lf 83572547584016)) (node (lf 85772310036618) (lf 106115557138589) (lf 1892455) (lf 10604134430)) (node (lf 1368227) (lf 8486430125394151096454) (lf 62129856716849) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 13825212494) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 13893214411) (lf 531487984525656114)) (node (lf 96217938927759) (lf 96768768655502) (lf 118211795902611) (lf 3350935)) (node (lf 118207768879251) (lf 12349390998) (lf 423388398255423514) (lf 10939990040)) (node (lf 87421577519247) (lf 106115557171361) (lf 108807456308923179341512744) (lf 1335410))) (node (node (node (lf 9740205152083657170950) (lf 14362312790) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 14832771277) (lf 13798705064518622167126)) (node (lf 1187857) (lf 106114751783081) (lf 16443482325) (lf 3260741)) (node (lf 48932092846089) (lf 16711688377) (lf 14832730268) (lf 10201563160)) (node (lf 53330676293663) (lf 630857) (lf 1941707) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 11611234443) (lf 114363102478478) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 1466419) (lf 118761685926038) (lf 3342697)) (node (lf 7969822186296669536392) (lf 279255615845777434) (lf 4722803383716452892704) (lf 10940039198)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 132507057627309) (lf 1015866))) (node (node (node (lf 918828892453732493) (lf 1015922) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 132505178595529) (lf 778303)) (node (lf 14161436819) (lf 16443154611) (lf 66526963769369) (lf 95667175669776)) (node (lf 3394471143134332141588) (lf 105565801250972) (lf 4353927054535982596134) (lf 475171)) (node (lf 368681) (lf 7047094345) (lf 4722875450107657584688) (lf 14362894422))))) (node (node (node (node (node (lf 286727) (lf 1876163) (lf 286727) (lf 286727)) (lf 1417385) (lf 15638012103) (lf 132506990739664)) (node (lf 25840603750411) (lf 1433647) (lf 1080978823360118984) (lf 8658067521)) (node (lf 99516339626131) (lf 16443220149) (lf 136903762043081) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 4228341807) (lf 127558852821190) (lf 13825761358))) (node (node (node (lf 9597689991) (lf 13825359950) (lf 9597689991) (lf 9597689991)) (lf 15503581351) (lf 1679437) (lf 68727329415253)) (node (lf 113811198697611) (lf 35737416622097) (lf 1744981) (lf 3309861)) (node (lf 118207768879239) (lf 66524279119897) (lf 53332555816989) (lf 13087473688)) (node (lf 87971601760398) (lf 106115490054304) (lf 136904835915977) (lf 11677417518))) (node (node (node (lf 900812294115631238) (lf 16107044954) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 8707854109071898132620) (lf 66528306077753)) (node (lf 97316511015049) (lf 132503030849681) (lf 65426915254355) (lf 3293511)) (node (lf 88520954929289) (lf 136902151184565) (lf 6376087639) (lf 105563585773596)) (node (lf 53330676293661) (lf 1745091) (lf 15235375275) (lf 1597498))) (node (node (node (lf 7453250302387237781643) (lf 16644874360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3020251149) (lf 53331750412361) (lf 576529479565541436)) (node (lf 3422724115) (lf 1482805) (lf 48934106603545) (lf 3309941)) (node (lf 50029859676187) (lf 68723839311931) (lf 860261) (lf 113260301500446)) (node (lf 864779649745649816) (lf 127008023060679) (lf 7449927759) (lf 12885639232)))) (node (node (node (node (lf 1138823) (lf 933955) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 14027399305) (lf 132506722107568)) (node (lf 43433863667727) (lf 97318524510375) (lf 1080978823225868432) (lf 8657969249)) (node (lf 954862087250813074) (lf 12416606359) (lf 136903761928345) (lf 126453501706256)) (node (lf 8117414155484147122316) (lf 35738356260921) (lf 127008761233574) (lf 786467))) (node (node (node (lf 11208351879) (lf 14362083414) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 6241787981) (lf 134705476960436)) (node (lf 113811198828687) (lf 62126769446957) (lf 14564368595) (lf 3162419)) (node (lf 14429642899) (lf 66524279021593) (lf 68725987057749) (lf 10201333784)) (node (lf 18144022470673) (lf 614467) (lf 9150666052579048063144) (lf 113261375242286))) (node (node (node (lf 5033385995) (lf 827488) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 4722911483303528562744)) (node (lf 97316510998665) (lf 106114751733905) (lf 4353854988144777674774) (lf 3277145)) (node (lf 119307280490633) (lf 136902151184537) (lf 6376054815) (lf 10469720092)) (node (lf 53330676293649) (lf 1745101) (lf 68727060930637) (lf 786490))) (node (node (node (lf 95118293049483) (lf 15435972710) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 62128917192781) (lf 1056863)) (node (lf 10403094675) (lf 7852204085) (lf 48934106505241) (lf 3309943)) (node (lf 87421711769739) (lf 68723839311925) (lf 1908965) (lf 15369224222)) (node (lf 352291) (lf 127007486173319) (lf 1974385) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 1597564) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 8560262142083443769480) (lf 531488535422451794)) (node (lf 87420906365063) (lf 792729753094504590) (lf 63228026200147) (lf 3187075)) (node (lf 47830836387863) (lf 12349489318) (lf 423388948615282762) (lf 9664692240)) (node (lf 88521357615255) (lf 4722659250934311682080) (lf 66527500754985) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 14832738507) (lf 7986896999)) (node (lf 7600842271574581174410) (lf 106114751783085) (lf 14832836821) (lf 3178821)) (node (lf 14429642887) (lf 16711622837) (lf 105181121531399715324264476) (lf 131951596797976)) (node (lf 53328528793625) (lf 1663171) (lf 1941731) (lf 11677769774))) (node (node (node (lf 11476770955) (lf 933984) (lf 11476770955) (lf 11476770955)) (lf 10994466657705893576714) (lf 113813078204559) (lf 136905574121688)) (node (lf 114910844690577) (lf 7084346957107568115856) (lf 119311441649815) (lf 3178857)) (node (lf 6789122479188201341064) (lf 279256166205636650) (lf 4722803383716721393744) (lf 10469916700)) (node (lf 88521357598865) (lf 1630279) (lf 16175177933) (lf 16107044922))) (node (node (node (lf 918820095555379338) (lf 136355548954736) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 62128917192721) (lf 974911)) (node (lf 14161207443) (lf 12416622771) (lf 66526426865689) (lf 85771570872336)) (node (lf 86871821664394) (lf 106115557073053) (lf 61029942616163) (lf 136350046027806)) (node (lf 1400995) (lf 8486466154191170060422) (lf 4722875450107926216784) (lf 12885917760)))) (node (node (node (node (lf 1597587) (lf 13825253454) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 113813212455051) (lf 2007157)) (node (lf 113810124972175) (lf 96218677297294) (lf 117661972979906) (lf 3293449)) (node (lf 87421443301511) (lf 11946737814) (lf 1810525) (lf 95667712540696)) (node (lf 720663361889681550) (lf 106115557105825) (lf 108807751456828358694338600) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 786522) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 15906513101) (lf 2039929)) (node (lf 2951695242168969052172) (lf 97318524493969) (lf 14832803989) (lf 3293509)) (node (lf 3246879176145877778452) (lf 12416524441) (lf 6510338139) (lf 86871887822876)) (node (lf 35736342732825) (lf 696397) (lf 1941675) (lf 11677876270))) (node (node (node (lf 13624270987) (lf 16107044965) (lf 13624270987) (lf 13624270987)) (lf 11745452171) (lf 114363102445710) (lf 136904768684216)) (node (lf 7674638256168252850316) (lf 63225878437907) (lf 118761685827734) (lf 3244397)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1859683) (lf 95668115193886)) (node (lf 106113677893785) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 12885450816))) (node (node (node (lf 1171471) (lf 16644014200) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 114912858284177) (lf 576525630872207422)) (node (lf 1220629) (lf 12685090997) (lf 66526426767385) (lf 9664151568)) (node (lf 103914654638235) (lf 103915929829532) (lf 4353927054535982366758) (lf 1335354)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 132507057856721) (lf 737347))))) (node (node (node (node (node (lf 548871) (lf 15435874371) (lf 548871) (lf 548871)) (lf 1482921) (lf 13490512009) (lf 132506990739632)) (node (lf 43432789794827) (lf 61026184060971) (lf 941365585509941392) (lf 8658034801)) (node (lf 99516339658901) (lf 16443154581) (lf 119311441666201) (lf 9664413712)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 127558852821158) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 5436448843) (lf 112434528969722038816768052)) (node (lf 96217938911367) (lf 62126769446959) (lf 5704933397) (lf 3326245)) (node (lf 14429659287) (lf 35737953443865) (lf 68725718605909) (lf 113259898847256)) (node (lf 87421510402190) (lf 106115489988768) (lf 136904835915945) (lf 105564793733166))) (node (node (node (lf 900812294652502150) (lf 933978) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 1695823) (lf 66528305946681)) (node (lf 114908697059465) (lf 106114751766673) (lf 4353854988144777773126) (lf 3162443)) (node (lf 119307817394327) (lf 136901614280857) (lf 6376087631) (lf 13087506460)) (node (lf 35736342700049) (lf 1679561) (lf 1663147) (lf 13825065018))) (node (node (node (lf 86321394720907) (lf 1015909) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 62128917192783) (lf 576529479028670524)) (node (lf 3422773267) (lf 3825639475) (lf 53332287348809) (lf 3342709)) (node (lf 50031738724379) (lf 68723570860085) (lf 893029) (lf 117658348077086)) (node (lf 864779649745617040) (lf 118210990497927) (lf 7449927727) (lf 12885688384)))) (node (node (node (node (lf 1204359) (lf 1597554) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 15638143177) (lf 1085497268139327664)) (node (lf 87420906365067) (lf 97318524510351) (lf 1728595) (lf 8657969217)) (node (lf 954862087519248530) (lf 12416508055) (lf 1117012018962530504) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 1908841) (lf 1335392))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 7315529805) (lf 8121147507)) (node (lf 6420178585566483398790) (lf 35737416572945) (lf 14832804051) (lf 3326259)) (node (lf 10671546503) (lf 11511308765289616048152) (lf 68725987057741) (lf 10201374744)) (node (lf 35736342749213) (lf 680003) (lf 8855486620552901755048) (lf 117659421818926))) (node (node (node (lf 5033517067) (lf 1876064) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 114912858300615) (lf 4722911483303528431672)) (node (lf 114908697043081) (lf 132504104607913) (lf 4353854987594686316566) (lf 3244381)) (node (lf 119309428007061) (lf 136901614182553) (lf 6375989279) (lf 10469769244)) (node (lf 88521357631641) (lf 1876173) (lf 68727060930605) (lf 827450))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 53331750395921) (lf 1056831)) (node (lf 12013707411) (lf 4094074901) (lf 66526426882073) (lf 3187075)) (node (lf 86871888846994) (lf 68723839311917) (lf 1941733) (lf 126454441230366)) (node (lf 417827) (lf 127008023044231) (lf 62129856946257) (lf 131954281152576)))) (node (node (node (node (lf 1335435) (lf 117661569302606) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 1663051) (lf 531488535422451762)) (node (lf 96216999387271) (lf 96768768688294) (lf 63228026216531) (lf 3293443)) (node (lf 87421443301523) (lf 12349489302) (lf 423388948615282714) (lf 85772107743256)) (node (lf 88521357615247) (lf 4722659250934043246624) (lf 66528037642313) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 14362230870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766601) (lf 15906480331) (lf 7986896983)) (node (lf 7600842271574581174406) (lf 97318524526737) (lf 16443449557) (lf 3195205)) (node (lf 7895918115861830975622) (lf 12953526441) (lf 14832795852) (lf 10201481240)) (node (lf 35736342749201) (lf 1728707) (lf 15906660555) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 16643981408) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 114363102478534) (lf 136905574121656)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 118211661586583) (lf 3211625)) (node (lf 7969714099905612644488) (lf 279256166205636634) (lf 4722803383716721393696) (lf 136349911810076)) (node (lf 106113677910169) (lf 56630151028807) (lf 16175177901) (lf 933946))) (node (node (node (lf 918828891648401546) (lf 16107143280) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 132505178595533) (lf 909407)) (node (lf 12013756563) (lf 12685058227) (lf 66526963769417) (lf 86871082516496)) (node (lf 1286173) (lf 105565801316524) (lf 65427989127239) (lf 10604216350)) (node (lf 1466531) (lf 5436416071) (lf 4722875450107926216752) (lf 13826023502)))) (node (node (node (node (lf 873787397950750854) (lf 15369617486) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766215) (lf 13758980235) (lf 68727597867123)) (node (lf 113811198713999) (lf 1450033) (lf 963886882651390098) (lf 3178789)) (node (lf 10671562903) (lf 1515577) (lf 53332555817045) (lf 10201022488)) (node (lf 720663361889681550) (lf 106115288670369) (lf 136905372803303) (lf 16644333688))) (node (node (node (lf 92919001325703) (lf 827482) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 14027432077) (lf 66528440393817)) (node (lf 2951695242168969052168) (lf 132503030849705) (lf 16443416725) (lf 3342661)) (node (lf 3246879176145877778440) (lf 16711622825) (lf 6510338135) (lf 10940022812)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 15906463915) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 16108003440) (lf 11476885643) (lf 11476885643)) (lf 783720904639398026) (lf 113813011087502) (lf 68726792364093)) (node (lf 7674638256168252850312) (lf 11289920812058490978322) (lf 118211594469526) (lf 3309933)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 13060754226330580041762) (lf 10603675678)) (node (lf 106113677893777) (lf 118211393167559) (lf 7584211047) (lf 13087801408))) (node (node (lf 25840603766799) (lf 15906349229) (lf 132505178595473) (lf 8658067577)) (node (lf 29138736029715) (lf 12416622741) (lf 103972048106303450790821912) (lf 105562780467216)) (node (lf 103914386186389) (lf 4362592315) (lf 128108608643239) (lf 12885426211)) (node (lf 1384611) (lf 5973286921) (lf 132507057856689) (lf 1597530))))) (node (node (node (node (node (lf 155659) (lf 15436636262) (lf 155659) (lf 155659)) (lf 1876137) (lf 14564335817) (lf 1085497268139327664)) (node (lf 25840603750407) (lf 4058562945784431853582) (lf 1080978823360118928) (lf 8658034785)) (node (lf 117108525703317) (lf 9002857885867424759956) (lf 136903762043033) (lf 9664462864)) (node (lf 8117414157133615939732) (lf 4228243487) (lf 1044962122311188646) (lf 737315))) (node (node (node (lf 13355786375) (lf 13825441870) (lf 13355786375) (lf 13355786375)) (lf 15503515783) (lf 6241755211) (lf 136905641074869)) (node (lf 113810124955783) (lf 62125695688721) (lf 7852466261) (lf 3162407)) (node (lf 10671546515) (lf 66524816023593) (lf 68725718605901) (lf 117657945423896)) (node (lf 1318945) (lf 106115221553312) (lf 136905372803273) (lf 11677491246))) (node (node (node (lf 900812294652559497) (lf 16643981402) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637881001) (lf 61028331806795) (lf 66527500640313)) (node (lf 97317584773263) (lf 132504104607917) (lf 3468384250458863616022) (lf 3195211)) (node (lf 101715094462601) (lf 106115288604825) (lf 6376087583) (lf 113260167282716)) (node (lf 53328528744465) (lf 1745097) (lf 129757540335786) (lf 14362001466))) (node (node (node (lf 95117487743115) (lf 1876092) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 53331750412305) (lf 1056887)) (node (lf 3025491222364862709779) (lf 7852171315) (lf 66526963769431) (lf 3252619)) (node (lf 50031738740763) (lf 68723570860077) (lf 958565) (lf 10603937822)) (node (lf 864779649611399312) (lf 127008023109831) (lf 7449731119) (lf 12885729344)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 14564270217) (lf 65428794531891)) (node (lf 96216999387275) (lf 97318524477583) (lf 50033618231379) (lf 8657838145)) (node (lf 1237015) (lf 12013854871) (lf 977398781112287384) (lf 9664610320)) (node (lf 1302559) (lf 4722659250934311747632) (lf 66528037642343) (lf 1876131))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 7315628109) (lf 8121147495)) (node (lf 7600770206283894702214) (lf 62126769446953) (lf 16443416787) (lf 3211577)) (node (lf 118208171532423) (lf 12953526453) (lf 68725987057693) (lf 15369175064)) (node (lf 53328528793629) (lf 811075) (lf 9150634525732254580904) (lf 11677679662))) (node (node (node (lf 9597722763) (lf 15435874400) (lf 9597722763) (lf 9597722763)) (lf 32438747504683) (lf 114912858300559) (lf 4722911483302723125304)) (node (lf 114910844559501) (lf 132503030800529) (lf 119311441748167) (lf 3318163)) (node (lf 119309428072601) (lf 9150449853405299277976) (lf 53332555800657) (lf 126454307012636)) (node (lf 88521357631633) (lf 1876181) (lf 13429734148748914294828) (lf 1876026))) (node (node (node (lf 95118293082253) (lf 15436054630) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 62128917192777) (lf 974959)) (node (lf 10403111059) (lf 7852236853) (lf 66526963769429) (lf 3219847)) (node (lf 86871888846986) (lf 68723839311901) (lf 2007269) (lf 131951999451166)) (node (lf 811043) (lf 7896134315035445444742) (lf 62129856946225) (lf 12885835840)))) (node (node (node (node (lf 1597579) (lf 13825163342) (lf 1597579) (lf 1597579)) (lf 10847144904496058220550) (lf 12175202411205714526218) (lf 531488535422320690)) (node (lf 113809185431687) (lf 96768768688270) (lf 63228026183699) (lf 3326211)) (node (lf 10268893331) (lf 101167016493206) (lf 423388948615217178) (lf 86871619387416)) (node (lf 88521357582479) (lf 106115557171377) (lf 66528037642281) (lf 933923))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 11879653543) (lf 13758980237) (lf 7986798679)) (node (lf 7600842271574514024582) (lf 132503030849709) (lf 14564368533) (lf 3227973)) (node (lf 1253401) (lf 12953526425) (lf 14832795804) (lf 136349643374616)) (node (lf 53328528793617) (lf 1859779) (lf 15906660523) (lf 126455514972206))) (node (node (node (lf 10403045515) (lf 1015904) (lf 10403045515) (lf 10403045515)) (lf 11745468587) (lf 936862535504150670) (lf 136905573990584)) (node (lf 7674566190327676371080) (lf 8855301943827363070096) (lf 118761685926086) (lf 3309929)) (node (lf 7969822190145161576596) (lf 279256166205571098) (lf 4722803383716721328160) (lf 10469998620)) (node (lf 106113677910161) (lf 56630687948871) (lf 15906480301) (lf 16643981370))) (node (node (node (lf 918828892453707914) (lf 16643981426) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 114912858316945) (lf 909375)) (node (lf 14161240211) (lf 12148170901) (lf 53332287234073) (lf 10939924496)) (node (lf 33537319477275) (lf 105565801316508) (lf 4353927054535982596166) (lf 11678277678)) (node (lf 1859747) (lf 5973352521) (lf 4722875450107926020144) (lf 14362001475)))) (node (node (node (node (lf 2617319431) (lf 126457662455886) (lf 2617319431) (lf 2617319431)) (lf 15503532199) (lf 13893197963) (lf 66528306159701)) (node (lf 96217938911371) (lf 35737416622125) (lf 116562394103954) (lf 3195173)) (node (lf 118208171548823) (lf 35737953542169) (lf 53332555817037) (lf 105563317338136)) (node (lf 87971601793174) (lf 869298094524989600) (lf 132506789404873) (lf 1015843))) (node (node (node (lf 92919001391241) (lf 1876058) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 15906611405) (lf 66528440393785)) (node (lf 79724190736521) (lf 106114751783057) (lf 9003002018649834406036) (lf 3162439)) (node (lf 84122774184073) (lf 16711622809) (lf 6510338127) (lf 95667980976156)) (node (lf 35736342732817) (lf 1646787) (lf 1859787) (lf 11677958190))) (node (node (node (lf 13624369291) (lf 933989) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 1712209) (lf 576529479565672540)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 1777753) (lf 3211631)) (node (lf 1269787) (lf 35738222026797) (lf 1035953273856082082) (lf 105563719991326)) (node (lf 106113677861009) (lf 127007486189767) (lf 7584211023) (lf 113262583201856))) (node (node (lf 43432789811215) (lf 15906218125) (lf 132505178579089) (lf 8658067569)) (node (lf 86321931657363) (lf 16443187381) (lf 136903762043093) (lf 13087408144)) (node (lf 121508719730843) (lf 4362592303) (lf 128108608413863) (lf 12886237248)) (node (lf 1417379) (lf 14027399367) (lf 132507057660081) (lf 786499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f638382a70f61 0x1e9243fc5650ba1 0x1bf2440c2a70562 0x220644086f9054a) (w 0x220e2ee85df103d 0x15de1d483af0aed 0x15e60f481ef0af1 0x1162442c40707a1)) (q (w 0x1eda443c45d07fe 0x1ee2444c8690bc2 0x222644485dd0bca 0xe52445c07d050d) (w 0x6e41ca488d8546 0x213c2c78854911f 0x224e27c87309123 0x21cc42884f90e65))) (q (q (w 0x225e23b8458912b 0x224c4274899813a 0x101c288489390da 0x227628283d09137) (w 0x6e444fc5410ab1 0x21a4239870a9143 0x22962ee867a9147 0xc7418a48a78c5e)) (q (w 0x22ae11e85b09153 0x2212456c02908b5 0x22c622d88af8862 0x22ce23b847b07a1) (w 0x131245ac41b07a1 0x1b9c36d48b787a6 0x17461de85d10d6e 0x1d4245cc2a50729)))) (q (q (q (w 0x68245dc8430a46 0xd843a848bd82d2 0x11cc0e38558917f 0x230e09184da9183) (w 0x231631786311061 0x231e29d853d1051 0x23144368637106d 0x20ac2a1883a918b)) (q (w 0x2ac3ae48c7918e 0xdfc1c0837d0f46 0x22c6458845c9193 0x232e29d85410ecd) (w 0x232c41d85470ed1 0x6e40da87069197 0xdfc1be87a2919b 0x23462738558919f))) (q (q (w 0x1564469c6470bf1 0xf9c42048d5872a 0x18b442248d79052 0x1a7437686aa91b3) (w 0x692355c1fb05ba 0x15fc2d748db8262 0xd8c1c748dd8806 0x182c21d860491bf)) (q (w 0x238e012804491c3 0x23961ff840709b5 0x193a473c58f0af5 0x11d41e848e98b1e) (w 0xe42475c3ff07e2 0x76c3f248ed86c6 0x23c62ce860491df 0x196a479c2230b09))))) (q (q (q (q (w 0xe041c948f58a0e 0x1eb408f819e91ef 0x4740cf48f98eb6 0x23f605581a091f7) (w 0x23fe3fc87850039 0xe4a480c33b02a5 0xb341d3490386fa 0x241e2a08556920b)) (q (w 0x72484c68310ad 0x723c4c7fd0f12 0x72485c7a11026 0x723bfc7dd0efe) (w 0x723c6c78d1002 0xdea3bdc7c30ef6 0x1a6435e490d84ea 0x1152487c6a5077a))) (q (q (w 0x140444e491187ce 0x244e1118294913b 0x24563c480a1102d 0x245e3c680a11031) (w 0x246640c80ab0f61 0x5b60b7801302d9 0x20fa0b7c78f0039 0x21223c7c84d0a76)) (q (w 0x1d7a48dc8570a76 0x54a48ec37d070a 0xa5a48fc337023a 0xacc1d2492184aa) (w 0x2496111831a9247 0x1a7a493c5070cad 0x24a60fd86af0dde 0x24ae415863110a9)))) (q (q (q (w 0x83a496c0a10341 0x2ac14b492f8566 0x20bc3c2820e9263 0x1ace35983bc8f0b) (w 0x1e8643387a1041d 0x24ce3e386310fad 0x24d63b286310ee5 0x24de3b785df0ec5)) (q (w 0x1a660fd86990d49 0x67a352c09f0341 0xae44974939822a 0x247e0ea891e925f) (w 0x24ee3c6853b0f11 0x1eaa49ec0a10efd 0xc6a49fc0a1013e 0x6924a0c1f103ea))) (q (q (w 0x24f43ef4943813e 0xec41da84dc927b 0x251e05581a4928b 0x25263f8862d0fdd) (w 0x252e3f086350fdd 0x20ac4a6c63510a5 0x254616083a0929f 0x21d24a9c53d0aad)) (q (w 0x116a4aac86f0b3a 0x125428a495787ce 0x1efc160887492b3 0x20cc2ce883092b7) (w 0x1a0433e885492bb 0x86c2d0858892bf 0x258e16383a492c3 0x25960f881f50625)))))) (q (q (q (q (q (w 0x116c22a805b0159 0x25a61d883f292cf 0x1e8a4b5c2f50625 0x1d724b6c75b070a) (w 0x25b44b7c3870706 0x88c4b5892e92db 0x88c2c4496592ca 0x25c6111829a92d7)) (q (w 0x25ce3b685e30ec5 0x25d643584951081 0x25de1b183610ead 0x25e63e883610e9d) (w 0x1f8c4bdc4950fdd 0x25fe2f387de92fb 0xedc2c549818f4a 0x239c3b749838762))) (q (q (w 0xe041ca49858eda 0x1dbc2ee8984930f 0x24a419649858eda 0x1ddc3d4801c9253) (w 0x25144a0801c9313 0x1fd43c1801c9283 0x43617b810c8f07 0x26163b9862f1309)) (q (w 0x23824c5c3870511 0x175c2e3498d856e 0x180a4c7c41904ae 0x26461e888eb0bb2) (w 0x14044c9c49909b1 0x8a60f88228932b 0x182430284090b5d 0x266617c82e0932f)))) (q (q (q (w 0x266e10c82b90531 0x267631b86331069 0x267e2b5856f0ca9 0x2686203840d0c15) (w 0x101c4d1c4310915 0x1ef24d2c45b08ba 0x20ea4d3c7ad09ce 0x26a63a688570a52)) (q (w 0x26ae2b6843b0bb5 0x26b61e383cb0915 0x17ca4d7c61d0c99 0xfac22d49b19122) (w 0x26d6276864c9367 0x67a4dbc23f05a5 0x91c20949b982d2 0x26f617d837a9377))) (q (q (w 0x26fe09781290039 0xd5a4e0c45f08b5 0x151441d49c386d2 0x1bb434849c59032) (w 0x1a760fd80090d3a 0x198a4e3c61d0ee5 0x103c02149c986b6 0x271e4e387749397)) (q (w 0x224e6c3690cc5 0x25a2348c6930d22 0x1874331469387fe 0x2746018845a939f) (w 0x1a4e22e869308b1 0xe824e9c29d0725 0x275e16689d586f6 0x205a4ecc203040a))))) (q (q (q (q (w 0x27164e2853b0a7e 0x157a4edc47907a1 0x68a2afc1f70ad2 0x27343a649dd814e) (w 0x1e340b489df9352 0x232c42b866b0f96 0x1824204848493c3 0x11a44d849e38c0a)) (q (w 0x27961b083909363 0x163c4f3c4730bf1 0x17402c81a093d3 0x27b6160876e93d7) (w 0x27be1378275052d 0xe824f8c237052d 0x167c30149f3866a 0x245c29d891493eb))) (q (q (w 0x27de4e28445014e 0x27e63e4853b0f95 0x27ee427853b1081 0x209a362c6ed0d89) (w 0x2ac4c449fd8c3a 0x163432749ff814e 0x1ee4151870c9403 0x2816276864e9407)) (q (w 0x280e14182a51405 0xc52503c02b08b5 0x1172504c2290472 0x14ec3f24a0b87ce) (w 0xda43a14a0d8fc6 0x28462c7864a941f 0x284e017803309b9 0x116250ac4b307a1)))) (q (q (q (w 0xf7422a4a178156 0x1f7c053893c9433 0x286e10482d6927b 0x180c30482430b5d) (w 0x287e07a831a943b 0xd3a510c3e909b9 0x172432f4a238406 0x196c17f862a944b)) (q (w 0x18743254a278ca6 0x195c12385ac9453 0x19ac2fc4a2b8ca6 0x90c32d4a2d8cea) (w 0x28c614e85f8945f 0x1172519c25b0535 0x282418d4a358156 0x7251bc0f51413))) (q (q (w 0xe9238cc7230e32 0x7251cc3a705f6 0x15bc51341fd83fa 0x2340d04a3b8ca6) (w 0x28fe2c785f8947b 0x28fa487c90f03f5 0xe8a520c6750cd6 0x198a521c3a704ea)) (q (w 0x5943a44a458c36 0x14a43324a479052 0x1a0434787f29493 0x293620083ee9497) (w 0x14de29b83cb0a71 0x68a29cc4730ab1 0x22744614a4f8142 0x29461b089029187))))))) (q (q (q (q (q (q (w 0x294e32982470cad 0x24ba2c0c5810abd 0xb7c18a4a55865e 0x24be4978a5514af) (w 0x29561c2836306a9 0x19ea52cc62d0cf5 0x297629d8a5b8d02 0xde01b832b0279)) (q (w 0x4f620483ff0b11 0xe4252fc16106ad 0x1a3433d4a618d12 0x135426984be94c7) (w 0x9c202804494cb 0x182a122c245004f 0x76c1d14a678b3a 0x29ae0b3851694d3))) (q (q (w 0x268430285d907a1 0x29be233855894db 0x29c62c784f90c9d 0x145a539c3e709b9) (w 0x27c414d4a758a42 0x116c015896693e3 0x17c02b845894ef 0x29ee2f3867a94f3)) (q (w 0x116a53ec62f0cf5 0x74c0d14a7f8136 0x2a0e23285f29503 0x2a1604681d30335) (w 0x1122543c10f0995 0x163c5414a8988ce 0x2a3629185549517 0x1cfa547c7af0e7e)))) (q (q (q (w 0x6cc0de875b02d6 0x87c2d085849523 0x2a5623185589527 0x155254bc4f90aa9) (w 0xb2c1d34a998a42 0x2a7611b82289537 0x132a54fc1b30e35 0x14bc2aa4aa187ae)) (q (w 0x2a962f1867a9547 0xef2084c10902b1 0x51c06a46bd8d7a 0x2aa622f8556954f) (w 0x2a2a555c5210aa5 0x67c3ad4a8b8bc6 0xda40b28354955b 0x135c01884d8955f))) (q (q (w 0x2ace22f84549563 0x115252ac16714a9 0x154a55ac459005a 0xcfc32b4ab788be) (w 0x2aee0e185549573 0x135a55ec31d074d 0x1d6a55fcab107e2 0x2ad41f94ac18136)) (q (w 0xc418c43f388aa 0x137c2a94ab58066 0x2b1626f85549587 0xc4c18a802f0451) (w 0x2b2608984ca958f 0x2a0a565c1670a29 0xf5c2624a838d16 0x2b3e29d8512959b))))) (q (q (q (q (w 0xc62568c4150a25 0x11942a94ad3847e 0x2b5e079831495ab 0x16942c282390cb5) (w 0x2b6e10f858495b3 0xfba35bc6b70779 0x2b762c185850066 0x162a56fc3eb0b15)) (q (w 0xd5a455c5831156 0x16743294ae182ce 0x2b3e2908ace95c7 0x155a572c3390631) (w 0x2a7c3ad4ae78a42 0x744df8119153f 0x1e92574c7a90eee 0x10641f94aeb8672))) (q (q (w 0x2bbe444867a95db 0x196c578c23d0b59 0x1374092851095e7 0x1aec1de4af589ae) (w 0x18bc34286488d77 0x24c00e4af78b1e 0x5ac4df81a302d2 0x23e43ad873f0df2)) (q (w 0x69c0dc81c30396 0x1dde26087a90eee 0x182203fc07f0895 0x59428b49bf9552) (w 0x2bee03a818a95f3 0x2a6257ec09b0915 0xf9c26b4aff8366 0x2c0e2ce86029603)))) (q (q (q (w 0x112a582c32914c1 0xce432b4b0787a6 0x157e1db855e9613 0x432471c23b11c5) (w 0xec42c0410d81da 0xb860fa82e08b03 0x18aa24ec3b50939 0xec41f7462b8ade)) (q (w 0x127e1da849e87df 0x108212ec1f304b9 0xed424d44218766 0x12861da84a08937) (w 0xfc246ec56b11b9 0x15bc31443f18762 0x22be1d988ae8c53 0x16b22d5c56b0b55))) (q (q (w 0x15ac2d845ad8ad6 0x176e2b685da8b63 0x26622d7c56b0b5d 0x27dc465499983ea) (w 0x27fe05089fe93ef 0x94a526c3b11499 0x158c2cc425383d6 0x228634788a08b33)) (q (w 0x105a1edc3a907b5 0x158c2cd44178756 0x18962b386248b37 0x173a16ec1ed05b9) (w 0x7a410b45cf8aca 0xea61d483d8842f 0x26520f7c1ef0ab9 0x27c51943d98232)))))) (q (q (q (q (q (w 0x265629d8a748abb 0x23aa460c68b1181 0xdf446f48eb8762 0x29d6345853891bf) (w 0x25920f6c1ed0d55 0x6449746ab872e 0x259629e84ca925f 0x155252fc38514bd)) (q (w 0x14fc2ac4b0b8d1e 0x2c3e2a68a6e961b 0x2a2a588c53b1531 0x14ec28a4a8b8d16) (w 0x1fe2a6807e9627 0x29c24c2c9850ed9 0x1a2446a4a718d0e 0x235610589908d13))) (q (q (w 0x2234ac6950011 0x1a7c0fd40098d2e 0x1a7e35081fa8d2f 0xef20fdc6a303f5) (w 0x1ae41de46a18d6a 0x17a636f85e8877b 0x18e2351c6e90c71 0x1bb435f46398dd6)) (q (w 0x1a9e37686a68d6b 0x1a5a35cc6ef0d8d 0x1bbc35046978dde 0x1afe37386d08d43) (w 0x1ada34fc6e70d3d 0x1b841de46b78dce 0x1a6e367869a877b 0x1a52361c6cf0d85)))) (q (q (q (w 0x1b3c35d46958d9e 0x1ab635886ac8d77 0x72004c6b10011 0x80400e41f183e2) (w 0x7de0fb801c8403 0x720f9c1f30039 0x7fc00e41f583ea 0x1ac63ac801c83ff)) (q (w 0x72363c7930039 0x1e5400e46cf8f32 0x1b7e39e801c8da3 0x72370c79d0039) (w 0x3c107401d8dee 0x5600a820e801f 0x83a00cc019041d 0xebc0f7420f8f02))) (q (q (w 0x200c0b741ef8ac2 0xebe11e88dc82df 0x83a0fbc3b703ed 0x1d84358420f9006) (w 0x1ac640386c68ac3 0x1b42363c80d0d9d 0x1d1436f46cf9012 0x1b7e40786e08da3)) (q (w 0x237a00ec6ff0039 0x151c53546e18d06 0x1ba60db8b0e8dcf 0x2562375c6811621) (w 0x18bc53846ed8a86 0x1bde1d888d48ddf 0x7d237fc3070031 0x182239ec015001e))))) (q (q (q (q (w 0xfdc4874759887e 0x16442c9890e8f03 0x340798a088b23 0x1e4e1b189028b27) (w 0x1a623cac3290721 0xda4524436d86da 0x4b409381f68f33 0x200e1b983a48f3b)) (q (w 0xe4a46ac2270631 0x3c4c448dd86c6 0x256600a88df8032 0xe941a38341058e) (w 0x5c24c8c7b50746 0xb644544a49801a 0x16744e9860a94d7 0x4ac099898893a7))) (q (q (w 0x2c3e11b831294e3 0x1c6a58ac3ed09b9 0x289450e4b17866e 0x2c663088514944b) (w 0x1ed41a1834912b1 0x2c76098896c9637 0x1452575c8cf15d5 0x2c645574b1f82ca)) (q (w 0x2c660b283690cc6 0x7c2590c5d50c11 0x18b44d74b238056 0x2c9e2ef867a964b) (w 0x1b5a594c32911d1 0x1aec36e4b2b8d76 0x1662596c26b0b9e 0x2b32597c6970daa)))) (q (q (q (w 0x16c4c44acd892a 0x2cce04981a29663 0xe5259ac61d15ed 0x17c4c44b37863a) (w 0x68c26a812f08ba 0x68a59cc9ff0342 0x14a44e64b3b825a 0xb341b888de967b)) (q (w 0x1ed41d383a3058e 0x17342e5890e91bf 0x2cfe19a82288b9b 0xc743218a31074d) (w 0xe8c13a82d48c87 0x190c3274a31874e 0x29643de46438c92 0x2d0e30083a69683))) (q (q (w 0x18125a2c6350cf5 0x186c32b4b478baa 0x2c662948b189693 0x14525a5c3390cb5) (w 0x164a5a6c1630a52 0x18b4593459381f2 0x2d4619b8a68969f 0x25625a9c02d09b9)) (q (w 0x70c58549598f6a 0x2b5656a87b896ab 0x19ec28984470aa5 0x2d3e5a787bc96af) (w 0x13625abc49516ad 0xb244ac4b59823e 0x2d760e4871a96b7 0x1c6a5afc61d0cbd)))))))) (q (q (q (q (q (q (q (w 0x3cc24f4b618eee 0x1e925b1c4db09ae 0x173a3bbc7771322 0x264632f866304d6) (w 0x155a2e7c6db0b9d 0xd6c3bb4b65834e 0x2d9e2ab861d0cc6 0x2da635b86db1321)) (q (w 0x2dae3d387b308c2 0x18745b58b6516cd 0x13d45a787b90f7e 0x13e438d89a709de) (w 0xb441d24b658f7a 0x1adc249851296cf 0x118c23089910db6 0x1efc2a9861d088e))) (q (q (w 0x2d3c3de87a70f66 0x2d82249cb651682 0x14843df49918392 0xd044ac44938926) (w 0x182420486049683 0x2d8608f84da969f 0x182a249c4930f75 0x49426d4b6585a2)) (q (w 0x2db60d3855896d7 0x525b7c37112b1 0x10dc06b4b7186e2 0x4bc0918a9e886f) (w 0x4cc58a4a9f95d2 0x124e24987ae95d3 0x1b6258ac3d309b5 0xfc12546d98d32)))) (q (q (q (w 0x2dce08681588497 0x2dd62c584030b09 0xe425bbc4650ab1 0xfb426d4b79863a) (w 0x2df607a831496f7 0x185c28a83510cc5 0xabc19386e086a3 0xf1c1ff8b6296ff)) (q (w 0xf1c1f18b629703 0x124e24987b09707 0x155a5c2c31d0c9d 0xb441d34b878a5e) (w 0x1be438d834b1713 0x70c0e081bd0f4a 0x2aa44e94b8b834e 0x1a7c354825293a7))) (q (q (w 0x1aa60978b7a84a7 0x155a5c6c6330cf5 0x71c37c4b8f88ca 0x2a7c38d808d1723) (w 0x1d6c0cf88f90342 0x2a9247cc1a70f5a 0x166a5c9c7b70c66 0xce41d04b2b9656)) (q (w 0xc6417982e0972b 0x2e661138b978636 0x140c26d4b9b825a 0x137c32b43e387c6) (w 0x13640948988973b 0x1ec5834b9f9562 0x22ba5d0c1a509b6 0x2d6c24248af8956))))) (q (q (q (q (w 0x2d6e3028603047e 0xf425d1c5a707a1 0x2dea5d2c50309fe 0x13842a94b7b8266) (w 0x100456e4ba78a56 0x14241e84ba98b06 0xd2c1d34bab8a16 0x2ebe25c8a26975b)) (q (w 0x22125d8c59d15c6 0x289a442c4b30872 0x25625d9c3c70b4e 0xd2c32d4bb5847e) (w 0x136c2bf8318976f 0x2eee092865b1773 0x6cc38d8bbd867e 0xc7416c8316977f))) (q (q (w 0xf1c2048a269783 0x188e31186129787 0x2d6c1a685d512b1 0x2ecc513865b0c4e) (w 0x1edc3dc859d15c6 0x11143da85e30bbe 0xf2c2ce8a26978b 0x177c5e287b70f72)) (q (w 0x124c33d87b50bc6 0x14845ab84e90e36 0x1eec3d786350f7e 0x2b644ac4bc58f62) (w 0xf2c5ad85b30baa 0x2b8c513865b0c4e 0x262256cc7b50b3a 0x23e40d180f700ae)))) (q (q (q (w 0x4c426c8557034e 0x1ebc290875b16f6 0x2efc2ab4b5b8f5a 0x2b643dc846516b6) (w 0x11145e287ad1706 0x1ebc3df85210926 0x2b663dd8b930f62 0x16945adc33d0cb5)) (q (w 0x2f1601f815a977f 0xb4a5aecb5d0f49 0x8143154bc784da 0x11fc5b24bc98b5a) (w 0x7240e387a50df2 0x2e94283871b0dd6 0x2d5c3dc87ad0b3a 0x124c3da87a9164e))) (q (q (w 0x148456c84df0f76 0x167456a4b578f5e 0x124c3d7852109be 0x137c5854ad595b2) (w 0x1c6c5b287a50392 0x119c3dc86f90a0e 0x2b542a9845f08ca 0x14845ab86350f5a)) (q (w 0x2b6426f87bb0f5e 0x59c3ad44938926 0x1ec424987be95ab 0x2b6622f860a8927) (w 0x2e4a566c6331599 0x2c2a249c7bb0926 0xd8c4e94b578392 0x2d960b3899493a7)))))) (q (q (q (q (q (w 0x23525b7c37316dd 0xd145ae48d58242 0x35258dc9591636 0x17545da4b5d80de) (w 0x11525c9c6030c16 0x2e941f38419156e 0x18d431987ad0f6e 0x137c3dd87b50f52)) (q (w 0x2b025dac4930f56 0x106438d84590366 0x1ed43d48ba50a0e 0x2ed65da867a9583) (w 0x171c136805904b9 0x157c44485d30c12 0x2f2e20c891108b2 0x1ed43d48ba5156e))) (q (q (w 0x2ed424987ab09be 0x26c0e781a0976b 0x5943ad873f179b 0x1eac28a815f02ce) (w 0xfca5e7c7a3092a 0x167446f83d10836 0x1e9439f87b90a12 0x72c0e084730e36)) (q (w 0x1ea45e786f9038e 0x154c20686510f6a 0x1eac3d68555034e 0x124c5da8ab709be) (w 0x1ec43d787bb09be 0x1bac5608b908837 0x2adc283871b09be 0x237e24987ab09be)))) (q (q (q (w 0x180c560c5d307a1 0x1c6c3dc850b0a12 0x1ed43d481c708e6 0x2e445e786f89723) (w 0x2adc26f85550aa6 0x137c24988df0f5a 0x160a46fc7af0f76 0x2a7c0d14b9187ce)) (q (w 0x23e437c8a910136 0x69c0d981c70eb6 0x2a4624a84c491f3 0x1efc3d8841b11bd) (w 0x115420083f28837 0x23e626088f891bf 0x26b254fc71b0aaa 0x107c22a845d0122))) (q (q (w 0x136c2578a7115c6 0x1edc58083e716c6 0x1eec31a86330f5a 0x195c1ad8a4494e3) (w 0x1c6c3d2834b0746 0x1bac0d388f91322 0x1d6a522c4930f56 0x144c0b3848d173e)) (q (w 0x1341ac4b9f932a 0x2da43628611082e 0x1b9c28a84250d66 0x4a44ff404d82ce) (w 0x1e9c3d9804d0eb6 0x2b52026c4930f56 0x123424c851513fe 0x155c1fb804d09b2))))) (q (q (q (q (w 0xf741e884a308b2 0x1ed424987ab08aa 0x2dbc3bb404d8f52 0x2e2c38d87a50e7e) (w 0x1340d388f91322 0x1edc44485dd0b52 0x1e8c24987ab1222 0xfde3138656809b)) (q (w 0x13420a841f173d 0x2f2c3df87bb0f46 0x136a026c4930f56 0x19ea3bbc3e9115a) (w 0x1363df8a45009a 0x2c0433d8b931111 0x196c5138627095e 0x1eac3da804d0ca6))) (q (q (w 0x2edc3d2404d8926 0x12bc1e848ad8e36 0x106c538867a9323 0x2daa522c4930f56) (w 0x2444c44ad587ce 0x2b4422e4b69812e 0x2b8c4d68b6f96d2 0x12345b184af0932)) (q (w 0x1e925c5cb0107ce 0x23e40e5871b175a 0x1be43008aa9034e 0x2e4e24987ab08fa) (w 0x2aa447c81cb1159 0x222423e86f91726 0x1eac538804d1716 0x291420d87b10926)))) (q (q (q (w 0x1acc3628416809b 0x43c0c88aac8d8b 0x57c22a83d3099a 0x1bc37c48ad834e) (w 0x41c3d281830396 0x294c39f834b1636 0x186c1ad81770cae 0x2f0c32f866507a2)) (q (w 0x57c3da87a90f7e 0x16741144177834e 0x10544564a458b52 0x1eac2ab85130a2a) (w 0x188c35b48ad892a 0x1afc2f481ef08de 0x12c20b86c90d72 0x1ecc2898515084a))) (q (q (w 0x125424988ad0f4e 0x5da0f7c7bf0ae2 0x12c36284230852 0x13a428985150e36) (w 0x2e9c2ab855309ca 0x1ec43d387b30f7e 0x7bc22f87bb092a 0x1343d6867b0f76)) (q (w 0x106c24987ab14e2 0xab434c404b8f62 0x2ecc56883f282ef 0x124c3d587b50f52) (w 0x19ec44487bb092a 0xd2c5a141ef8f5a 0x72c38d87a5176e 0x1be42ab81a7038e))))))) (q (q (q (q (q (q (w 0x22240f7845f08fa 0x29c4026867b0096 0x1ec420d84930f56 0x7042ab404b8f5e) (w 0x2cc422d404d88e6 0x7be1f389110eee 0x10641a5c89d153d 0x1eac3da87a91222)) (q (w 0x115220bc4df0926 0x1eb426f841b916e 0x131401083a8884b 0x2b4421240218992) (w 0x1ec420b87ad092a 0x1eac02587bd0c5a 0x136a212c7bb0926 0x2c041f381ef01e6))) (q (q (w 0x1254568841a83df 0x10940f787ad134e 0x12c3de862d0f62 0x7be3dd84930f56) (w 0x2dba20dc45f1585 0x12345b189ad0932 0x10963d78b0107ce 0x106c21289a70aa5)) (q (w 0x124c3d581ef08be 0x7be3d7804b0f62 0x2bba20dca590f75 0x12c3de862d03de) (w 0x2adc20b41ef8f76 0x18741a8441789be 0xd4631687a30f7e 0x1eac20b8b01091a)))) (q (q (q (w 0x105e3dd87af0926 0x1ed43d48bcb0695 0x137c20d8ab709be 0xd2e24987ab0f7a) (w 0x106e1e383dd16c5 0x1efc30e87b51449 0x2d62212c7bb0f7a 0x1c6c3ad83d91672)) (q (w 0x2aa40d388f9036e 0x11f423a86f907a2 0x1eac3da87a9084a 0xd2c20d834b0926) (w 0x124c3d587bd082e 0x1eb424a83508697 0x1ec43d781ef0696 0x12e3dd804b0f7a))) (q (q (w 0x7be30a82d90629 0x1a621a5c12b14e5 0x197a1a8c2ab055e 0x105e30e85530bda) (w 0x1162172c2e503d9 0xce41d14425882a 0x1aec37186248927 0x188e2198a148bd3)) (q (w 0xbbe17784a70bd1 0x1362253c41f08b1 0xbbc32f46b98256 0x106444b42ef8cca) (w 0x244421a86028d7f 0x1152364c4750b3a 0x11d44ed46e38832 0x1ea623c8a188f4f))))) (q (q (q (q (w 0x182a3d9c3c515d9 0xf2c28647b5847e 0x17c0d04897878a 0xe8a45bc45d115b) (w 0x9f41d248f98606 0x6460c8851493b7 0x2e4250cc2c51681 0xf4c4e04a258b3a)) (q (w 0x294e30e86489383 0x1622538c22715bd 0x127a54fc22707d6 0x13fc24f4aa98956) (w 0x136c0798b00955b 0x3bc5394ab787ce 0x10344554ac381ee 0x186c30b4ad18b06))) (q (q (w 0x16941a6865a95bf 0x2bb621a8454869b 0x2b5258dca750df1 0x14843d74b318a0e) (w 0x1ec402587bf1673 0x2d0624a84c88097 0x2d8250cca190e35 0x5a40ce4b43913a)) (q (w 0x18d40898b4096c3 0x2e2e093819e96df 0x2a425c9c3710305 0x1a043df4b9f8c6a) (w 0x148c28b4ba78f62 0x2ede24a8512976b 0x180a025cba70095 0x160a5d3c3d1087e)))) (q (q (q (w 0x1742e34bcb8b3a 0xf2c0d085db00be 0x4744c4850f011a 0x15f41138b1d024e) (w 0xbd44b68313062a 0x9d42d689591462 0x10341d383a30486 0xa741d049898ca2)) (q (w 0x19b454c87ae963b 0x69c26f8bcf8096 0x2f4e0e8896c97a3 0x2f4c5eacaa30e7d) (w 0x12c5e8898897a7 0x2f4a4c4c7b10f7e 0x91c1d38bd1834e 0x12c33685b10486))) (q (q (w 0x103426f87b10f7e 0x12d431549899312 0x8245ebc65517a7 0xe8c1d081dd05aa) (w 0x137c3df866d17aa 0x2f6602583a3034e 0x1ee45ec82cb1635 0xe8c0d383a109be)) (q (w 0x19525ecc9890f62 0x19b45b64bdb8606 0xc6409382e097bb 0x2f7e11b896d0626) (w 0x1efc025866d17a1 0x2f7e5ef895897c3 0x137c5f083a704ea 0x198a5f0c04b17b6)))))) (q (q (q (q (q (w 0x2f9639f8be38a5e 0x26243d88be117b1 0x77458d49898672 0x2f3a5ecc1a71637) (w 0x137c3d883a3034e 0x9d41b88bde979f 0x2f8608e81a297bf 0x1eec30e8bdf17c9)) (q (w 0xe9c1ad804b0cda 0x12c3368bcf17a2 0x2f3e3de84df0f62 0x1c6c28d814d0319) (w 0x1be423988c10aa6 0x5364ac82c504ee 0x26be339866d135d 0x137c336832f0299))) (q (q (w 0x53602583a5047e 0x7040de8a190df1 0x53439f852f0aaa 0x12c33683a5047e) (w 0xcd44ac414d89be 0x273a50cc2fb06e6 0x26c0d14bd18cda 0x14bc5e887ba97bf)) (q (w 0x5341ad8a190e7e 0x137c58d414d8096 0x69c5ea814d034e 0x137c025866d029a) (w 0x1ee44c487bd179e 0x1c6a0a6c7b10f7e 0x6cc58b498997c2 0x26c0de89889637)))) (q (q (q (w 0x25641b8896d0e7e 0x11cc3d586f90596 0x19b42aa855308ca 0x12c1d183a704ea) (w 0x1be423985569313 0x2f564b6804a979f 0x195c1818a2f12b1 0x28be1d183a704ea)) (q (w 0x68c12080c31461 0x13e438d811f02b6 0x2f5451787bd134e 0x1ee41d38b391312) (w 0x269e33685549313 0x17e2517c1a70096 0x75c5e74be58b1a 0x69c025866d17aa))) (q (q (w 0x2d265a48662979f 0x5344c48bcf0f71 0x1efc59c87bf0f62 0xcbc4ac414d8f62) (w 0x11cc37c82c51313 0x19b41d2823f0aa6 0x9ec06d4bcf8096 0x1eac1a3809b12b2)) (q (w 0x11943ad86f90e36 0x2c6c0e081bd08be 0x286439f85550aa6 0x19b45e7839705f6) (w 0xe5e3dc8b390096 0x2bac3de84f9162d 0x28bc1cbc04b072e 0x1d6e3df87b1029a))))) (q (q (q (q (w 0x1d6c2978bd90e7d 0x1ec40a683970f72 0xce43de43978f7e 0xcdc38d839709f2) (w 0x7c20a6c7b1029a 0x136a1cbc02f01e6 0x34c0f3475b87d2 0x2c5e2908b0a945f)) (q (w 0x1a2258dc52f1615 0x148c2ab4b39854a 0x2f5602e81f2979f 0xfa426d84ab1161) (w 0x13e453a4bd99442 0x16542cb85cc97cf 0x13a429e85588b2b 0x2fa615283928b2f))) (q (q (w 0x2fae190836b0721 0xe425f6c52316a9 0x7ea1aec35d063e 0x22625f7c29f0542) (w 0x92432d4bf18832 0x261a013c027048a 0xaa40bb4bf38652 0x148c58941778d7a)) (q (w 0x2fde04a829897eb 0x2aaa5fcc6690dd1 0xa5a555c6750cd2 0x171414b4bfb8586) (w 0x2ffe151879297fb 0xa5a600c5ff052d 0x28c22e4c03856e 0x301e255849c980b)))) (q (q (q (w 0x1822604c2c30531 0x2ac22d4c0b8b76 0xdc41a083a2981b 0x200e1628802981f) (w 0xe8a608c3830cf5 0x3ac0c64c1386e2 0x75c1d34c158312 0x306610d8294982f)) (q (w 0x2d0260dc6811531 0xb140564b418c6a 0x3076009800d0566 0x115a60fc1c10e75) (w 0x194a610c3e9012e 0x2f245154baf975e 0x8444c24bc9944e 0xac42fc4c238536))) (q (q (w 0x135c1cb84da984b 0x80c15b8996984f 0x30ae44885f89853 0x1212616c8e10909) (w 0x2ac4e24c2f8862 0x2aa426d4c319196 0x30d61f48a211867 0x79a61bc0f103e9)) (q (w 0xf2c44c85110672 0x9cc00c4899829e 0xe740f34c398c0a 0x195261ec33f1877) (w 0x224461e83151332 0xa7442885ad145a 0x16042ff85c6945b 0xf9c069845f145a))))))))) (q (q (q (q (q (q (q (q (w 0x239451a829713e2 0x29e402f805d0aba 0x231c4e2801302d6 0x30c446581a3034a) (w 0x2e945948854945b 0x79c1618bf110a2 0x137c0a78a0d0e56 0x27ec18a84d9073a)) (q (w 0x2b0c0b480f501ee 0x2134338866b03e2 0x69446389c51002 0x232c14b8a2d0346) (w 0x22bc26d4c3f9862 0x288451a88af88b6 0x270c48d4c4187d2 0x57c3e5874d0cf2))) (q (q (w 0x7c461f824d02d2 0x2004516884d1882 0x271461888cb034a 0xe7437f49c3918e) (w 0x186c3f282b90736 0x9b448d89e10f26 0xa6c07a80eb053a 0x31044e1878d0532)) (q (w 0x6940d181a7145a 0x30c442688cb0cd6 0x4c446387cb138a 0xfc2075c8cb118e) (w 0x137426c86ff8802 0x278615887929387 0xa6a516c2230631 0x28d2618c1f303e2)))) (q (q (q (w 0x310261fc3b10766 0x211a620c0ab025e 0x210c00c8b290666 0x79c39482c3056a) (w 0xc54497814f141a 0x137c2e289f1052e 0x3d407b89fb09b2 0x17c3c48ac302d2)) (q (w 0x6940d186710cd6 0x14f44148c410156 0x2714075853b107e 0x53c0f34c439196) (w 0xa5c18a80d3125e 0x2ca423e8842925f 0x19c43358a0d03ce 0x28d446b8a170346))) (q (q (w 0x136426f81691886 0x271405581a501ee 0x1ca429e88291196 0x122a622c0eb0a76) (w 0x31140eb832f1872 0x22645d288470b5e 0xc5410c828b029e 0x24bc1ee8c3f0636)) (q (w 0x5a407a80f709b2 0x28d41f38789034a 0x31040d18c43142e 0x14ec41f853d1052) (w 0x232c4e280ab01d6 0x24be0a78c3a9133 0x26b42d686550a21 0x34c49781e70582))))) (q (q (q (q (w 0x211c52088429873 0x30e444e850708ea 0x30fc49783151332 0x4c22f83dd11ae) (w 0x28d41f389f102d6 0x14ec41f853d1052 0xa5c069829d01d6 0x285c0d2889900ba)) (q (w 0x271405581a31886 0xb040f348d79196 0xbdc4d681591483 0x4c18482e1093e) (w 0x34c021829b02d6 0xf740d18a17052e 0x20fc6208c43146a 0x69444c805d13e2))) (q (q (w 0x136446589c50156 0x14f429d882911ae 0xe5450648d781d6 0x235c18a831d073a) (w 0x226402e8297053a 0x19ac0d181a5034e 0x232c4e280ab0cf2 0x14f429d88290262)) (q (w 0x22da075c8cb01d6 0x4a43c448998142 0x2b0c4fb48b7825e 0x226445b81a3033e) (w 0x231c4e283e71196 0x27dc0538a36916f 0x232c09881a3033e 0x22dc46389c501d6)))) (q (q (q (w 0x4a4561819e916f 0x1e3409781a291af 0xf9c44c88d713ee 0x14ec46389c51196) (w 0x2cfc18d4899916e 0x27dc05380f5062a 0x3ac09881a3033e 0x232c44c88c7138a)) (q (w 0x235e1e9857a9133 0x27dc59fc1310345 0x29424fbc8c71196 0x1c1c3a682a3037e) (w 0x67c04d89f902d2 0x19ac4fb81290346 0x1ec446389c51196 0x283407588b70a76))) (q (q (w 0x12ac26d48999132 0x1c1a45bc3e91442 0xa94151885108fa 0x29460538b3a93ef) (w 0xc6c18c832f05c1 0x30e6094819e9677 0xc5261dc3e70b15 0x8a4102823905c2)) (q (w 0x11741f38c41972e 0x22640c9893b00be 0x1a7249dc8cb01d6 0x28da109c2150426) (w 0x64c075893b1586 0x2f6210ac8991196 0x64c10a89450f1e 0x240a10ac8991196)))))) (q (q (q (q (q (w 0xbe432a469d854a 0x310e4488a289277 0x311632d858d0be9 0x1c12623c99f10c5) (w 0x1eba624c7070a76 0x2162625c7b10a76 0x31362b4856b1722 0x29ca625c0eb1895)) (q (w 0x22be1f38a0b115e 0x313e25584cf1161 0x3146428853b1085 0x314e423853b10a9) (w 0x856465821511b5 0x3156206840309b5 0x271262bc0810511 0xb437f4215842a))) (q (q (w 0x2e5a37fc4dd09b2 0x316e6208c598056 0x162a58ac4df1629 0x136262ec02b005a) (w 0x65c4a04c5f81f2 0x271405380a11132 0x1362630c8cb042a 0x3e419c8c638a22)) (q (w 0x65c0758a090632 0x318410a89c5014e 0x319644c88cb03aa 0x319e26e80f91411) (w 0x314423a8aed0c11 0x2bb6625829d054e 0x2bb462889a107a1 0x1e3c4a2829d054e)))) (q (q (q (w 0x271404d8c491896 0x65c26d84dd0956 0x1e3e44c88cb042a 0x22640cb80eb18cd) (w 0x8544e28c61014e 0xa8c46e4aed9196 0x193c2c78c5091bb 0x314c2d7860b09be)) (q (w 0xcd41ce8629097e 0x3b407c831d0672 0x282418c82df18ca 0x65c07586710cd6) (w 0xf744fd8c61014e 0x271410a8aed08a2 0x232c44c81d10a6e 0x2bb612685c6897f))) (q (q (w 0x27e425f88dd1419 0x19ac6258c491236 0x26c44c81a70cf2 0x12fe4658215138a) (w 0x117c23a85f918a1 0x31541e886e30f1e 0x313426d84ab0b1a 0x15c41f38a730b12)) (q (w 0x251433a866b097e 0x8544e28899032e 0xf9c3c744bf9196 0x19d433c8289138a) (w 0x312c25f821100f6 0x18ac32a466b842a 0x176c2c783cb18a6 0x15ec2e3860b18a2))))) (q (q (q (q (w 0x27ec10886710cea 0x8dc11e823905be 0x157c114820304ba 0x1374229845107a6) (w 0x3ac3358a0901f2 0x29c05084bf03e2 0x22644658197128a 0x23fa075c215138a)) (q (w 0x69410ac12d024e 0xc4c0968c3688a7 0x16742c244bf8632 0x19c625a850e8cd7) (w 0x814101823713a9 0xc54189812d0452 0x226623c89688f1f 0x26ca075c0eb118d))) (q (q (w 0xa8c1c948c7814e 0x23764d08ac09197 0x25a248dc40312d1 0x5ac0d049c58802) (w 0x27e62d3860293ab 0x1bd24fdc4691849 0x1c02506c0810116 0x2836506876300fa)) (q (w 0x112a612c6eb102d 0x11a42fc4c4987ae 0x314637587e29897 0x1d42629c68b16ed) (w 0x1bf2630c8751546 0x31963f2875f036e 0x21d2541c5df1505 0x19fc2f94c678d1a)))) (q (q (q (w 0x101c204865898d3 0x2ed633c8bb48cb3 0x31ae38782bf0fdd 0x218400a800f0d8d) (w 0xae4159800e98db 0xae41598c6c98df 0xae4159873c98e3 0x3c0f9829498e7)) (q (w 0x3c0f8820f002a 0x3c3bd4c75802a 0x68a63bc7cf002a 0x31ee08d8c79814a) (w 0x31d263ec61d1679 0x15c5914c75841e 0x2c4a591c297052a 0x6463a4c7f892a))) (q (q (w 0x3c00a856098eb 0x32063b580190ed6 0x320e19b891d0eb9 0x3c00a80190efd) (w 0xadc5914c858fd2 0x884090831a990f 0x320c1c087c09913 0x1dfa641c337123a)) (q (w 0x14bc5e84c8b814a 0x28a62c78a28991b 0x323e04f80a50401 0x322a648cc7d0fdd) (w 0x119c2ab4c8b813e 0x2d640a781a29927 0x68c07b8c8a992b 0x2ac1144c97833e))))))) (q (q (q (q (q (q (w 0x326e0d189dd1933 0x1f8264cc02b1931 0xe0c3e04c9d89ce 0x32861118c9f8f4a) (w 0xfba651c3eb0069 0x3d45c54ca596ea 0xcdc64f4ca78636 0x324c29787e49953)) (q (w 0x69c0e687430fca 0x1f7c33c866d033e 0x320c04c86fd0156 0x320c0d283371952) (w 0xcfc5e887f09957 0x7343a1852906d2 0x68c3e087e30fde 0x32425e8c3371906))) (q (q (w 0x1f8c19f87f10cda 0x322c0b487c10e86 0x320c6548cab17a2 0x2f46641811d066e) (w 0x324611f82390529 0x2f4619b8bd10fe5 0xa6a654c1d31665 0x233c5e84cab84ae)) (q (w 0x19e43368b86995b 0x69c1be84670fb2 0x232646481a4995f 0x1f2a658c1a51905) (w 0x67c0e68741195e 0x1f1465880990df6 0xdf46418cad1192 0x2940d248c997a2)))) (q (q (q (w 0x320c08e88c8995b 0x119c23988209193 0x14842918756995f 0x32ce110829a9963) (w 0x1f4c3e889e90df5 0xdf433b866d0fae 0xad411187cb13d3 0xa5c14d829d056e)) (q (w 0x32d619f8bd106fa 0x82c65bc5d5132d 0x1f4c2c789fa9973 0x88c14787d11972) (w 0x1f5c33b866d0636 0x3d437d837d0f8a 0x2ac04c833b067e 0xdf44648cb5023a))) (q (q (w 0x27c3bd8c8317a2 0x2f441be8cb5014a 0x47464a49fb9906 0x2f444fd88ce992b) (w 0x32d63e7801893f7 0x31da65cc52318fd 0xdf44fd8cbb996a 0x27ee19d833117a2)) (q (w 0xa6265ec37d1975 0x233c1108cbf814a 0xcc419d8cbd04da 0x32f64fd8c8317a2) (w 0x1f2c27385231575 0x1f1c3eb86790cda 0x1f240b48741067e 0x27ec02e8cbd0ef6))))) (q (q (q (q (w 0x2f441be88c91906 0x341708c889577 0xa4464a4c898662 0x250407a80f70636) (w 0x17455d88cf1912 0x2f44464811d13f6 0xe9465048c99906 0x974504826f04da)) (q (w 0xc6c0ca8291119e 0x27ee098894101ea 0x1f2c3e988c10df5 0x18140a683830e3a) (w 0x9cc650857f03ae 0x19e412e8a0904da 0x3dc26c84df09ba 0x3d418d89fb0346))) (q (q (w 0x2aee09888c91282 0x14442e289ad142d 0xa2c11c8339132e 0x4c418d822307e2) (w 0x79c139820b0802 0x2e925e8c1310346 0x75c06c834f08ee 0x824105827117a2)) (q (w 0x68c1228239128a 0xc6c11183f10516 0x1fb25e8c4010262 0x3643f8847d0dde) (w 0x1fac03b8ba50fca 0x75c5f8871f0fd2 0x31d41e785109907 0x320c0f38339065e)))) (q (q (q (w 0x88c14583f117a2 0x5a44a2831d1576 0x137412284d90802 0x8e44fd81a301ee) (w 0x23244a080f50636 0x2c943ea4abb8262 0x6419987d70fb2 0xdf446787cf17a2)) (q (w 0xc7433689fb1576 0xc6c11c81691192 0x137426c84df01ea 0x27ee098894101ee) (w 0x1f4c497c2c3125d 0x32d419987d71652 0x19b41be871d0fa2 0x8e40b488c90ce6))) (q (q (w 0xc6c11181a309be 0x4c407b84d901ea 0x24be49784d89577 0x1fc449788e90fd9) (w 0x2aec3f58c850666 0x5a418e86730cda 0x3dc26c84df0472 0xe7407a831b0446)) (q (w 0x79a497c1310346 0xa5c1ce892f056a 0x27ec4a081691192 0x1f2a497c1310346) (w 0x5324fdc7b10706 0x19e453a4abb8cf2 0x2aec1c186fb0fa6 0x1214592c60b13f6)))))) (q (q (q (q (q (w 0xe740eb85110796 0x3284561857f0672 0x69c49788cf1412 0x3d418d88c90346) (w 0x137426c840109be 0x24be098894101ee 0x2ca637f82230161 0x1f225e8ca731931)) (q (w 0x19e43368741151a 0x320c1c18a8e9907 0x1c6a547c6790cda 0x1d02641c73f037a) (w 0x320c1c1871d037a 0x5a44fd84df151e 0x1bfc11188c909b2 0xc6c497823917a2))) (q (q (w 0x4c44a080f701ea 0x233c6508a08925f 0x2fd43f24a8f8262 0x32261998c8497a3) (w 0x57c3a18bd10fc5 0x270c246892f02d6 0x4c41848a8f0446 0x1f2c5fa874097a3)) (q (w 0x270c246816b02be 0x4c41848a8f0446 0x24bc5e8837d0f92 0x29e45178b2297a3) (w 0x25144648a8f17a2 0x68c0b5805d0026 0xc24098892f00ae 0x321c1f38a08945f)))) (q (q (q (w 0xf2c4d68015090a 0x2a3e02e8013079e 0x2f465058c2d0911 0xebc5e882970451) (w 0x14425e8c8e509b6 0x2f464728bd10956 0x1d3c3a88a8b0e8d 0x2a2c4204c2d8eaa)) (q (w 0x2fd442388171086 0x4c5544a8b985a 0x1d045fa87c8990f 0x27ec3058abb0706) (w 0x4c426d83af02be 0x2aee33c851493f7 0x32663aa84f90e29 0x32d642384f90e51))) (q (q (w 0x2f44643829713f5 0x17c02e88c9091a 0xe7419c823902d6 0x15c0d18a2f03ae) (w 0x270a4fdc131125e 0x2f460988223142e 0xebc2888a8f164a 0x136426e84df0802)) (q (w 0xcbc1ce81d713f6 0x8e41848a2f0672 0x69c02f89451192 0x4c449780570346) (w 0x233e4678c9e93f7 0x24bc00989fb172d 0x31542d7492f8262 0x28be234844a93f7))))) (q (q (q (q (w 0x29be33c866d14dd 0x119c53784df1741 0x19dc3e286fb0f96 0x2640cf81a70cf2) (w 0x4c449788db0156 0x19dc2338ba0951f 0x2142592c1310cf2 0xce4305885511ce)) (q (w 0x19cc592884f0fca 0x84426d83d30cee 0x4c426c80f90636 0x20943778820964b) (w 0x207c48c83390c16 0xc7459287df0e4a 0x2fd2592c8db1192 0x7443798bf582ca))) (q (q (w 0x2c9437e87070e0a 0xa3c1f88b8118aa 0x123407c831b0446 0xa0c0cf84d909b6) (w 0x27c4a080ab0132 0x2c961be813111b6 0x321e2468bf50e09 0x2ca464fc2570529)) (q (w 0xe743798019190e 0x1c240e8832f066a 0x2640cf86fd0e0e 0x236c04f89410156) (w 0x24bc547837d0262 0xe7464f8018990f 0x29bc3ef881d066a 0x69c111831b05e6)))) (q (q (q (w 0x1bbc3944cbd89be 0x59442388431082 0xa042e48a8b185a 0xe6430580730032) (w 0x232418e81d1065e 0x1bbc4d087ec9517 0x2a2c38f87eb0fe2 0x27ec44d83c50792)) (q (w 0x67c464831d0a22 0x8e424c848d06fa 0x236c37f80f90636 0x314c3f64a8b8262) (w 0x1fa43ef8c8514da 0x2a2c19c83330ca2 0xc6c11c8291051e 0x32f437f849901f2))) (q (q (w 0x67c0d389450cf2 0x27c05580990262 0x2a2e26f837d11b6 0xa0442885c91361) (w 0xf1414880730c16 0x3e4288889b0636 0x19b437f89fb0932 0xce440c88c90cee)) (q (w 0xcd4426832f0032 0xf2c242860880e7 0x26c61118c9e8dff 0xe741cc801900e6) (w 0x1f940e8832f066a 0x2c946438a8b109a 0x25040558099033e 0x4c449788db013e)))))))) (q (q (q (q (q (q (q (w 0x1612039ca8f06fa 0x8fc1238c190b82 0x88c18d82f3069e 0x1cfc5fa87b09517) (w 0x29ba3d7c3830f5e 0x1f5c3e58a8f89f2 0x2c9638e87c50df6 0x24fa60cc0f905c1)) (q (w 0x1c6c37c87b1151e 0x2c459283830f7a 0x136c60c8a0907ce 0x1eba49fc13109b2) (w 0x1eaa547ca73091a 0xe0c3d886f914de 0x182c37787b8985b 0x1edc07c84dd08a2))) (q (q (w 0x27fc5478a0913f6 0x1ef438d87b1185a 0x4c4464831d0706 0x13723dbc3350672) (w 0x250430580f908a2 0x316a4ffc1310142 0x1f4c4ff80b10026 0x28244fd87d10dde)) (q (w 0x2c924ffc7d70262 0x23043e94a8f94e6 0x2a3c25585111342 0x1c7437d87cb13fe) (w 0x75c49f84df0f6e 0xce41978335073a 0x69c03988cf03a2 0x19e449788db033e)))) (q (q (q (w 0x1ce09888c9063a 0xc6a3dbc00d1735 0x233c1a7822105e6 0x12ac536492f9192) (w 0x25140198a13184e 0x1f4c59d87cf0016 0xe7463b87cb0dde 0xc744fd892f065e)) (q (w 0x232438e800d0262 0x1cc3db87d10fae 0x8e465f88ce927f 0x1f4a4d0c335047e) (w 0x3459d49ff8dde 0x4c403989a1125e 0x24fc0e887ae94db 0xac50981a3091a))) (q (q (w 0x4c44978a6d0442 0x32123d7c0731342 0x2946558c7706fa 0xce419988cf0442) (w 0x1cc00689a10f5e 0x1f2c291874080e7 0x59429185148f5f 0x26860b48c38927f)) (q (w 0x29404c809f0039 0x19e43368a8c94db 0x2c960978cac951f 0xc6a59dc1311281) (w 0x27c46d4b9b8442 0x30e62908b12985b 0x250263bc57f0ca5 0x321e098808d0126))))) (q (q (q (q (w 0x69229bc5370885 0x127c6314cad8162 0x212265ec3c50796 0x32c6658874b0a5e) (w 0x21ba4fec9fd1045 0x1874310879f0b22 0x32c42aa4cbf8ac6 0x1c4c30e870e9983)) (q (w 0x19cc336864c9987 0x26be27c89ae998b 0x269a663c0810895 0x10f403b49a78cf2) (w 0x17e2664c0d501ba 0x2b9a665c6770cda 0xbc0d14ccd88e6 0x26a665889a8999f))) (q (q (w 0xa621a4c349074d 0x171a658c029005e 0x10345784cd18abe 0x2bca669c6550cae) (w 0x334c31584b5078e 0xba4215878095e7 0x197c2f98267045e 0x8be33f85f50cc2)) (q (w 0x17e22f9c5210cc5 0x7c01c47818bc2 0x1a6c0fd401f87fa 0x2ec05e8263003e) (w 0x121c1e28488803f 0x2ee1e584848073 0x98e16482cf1901 0x2d6a1fec04102a9)))) (q (q (q (w 0x125458f44878b52 0x1a6e24a86188913 0x30da5adc48107a1 0xc4c18c80a30152) (w 0x341f84cd58532 0x2c5a66bc49f16c6 0x10342d84b1781d6 0x1d9a66cc651048e)) (q (w 0x178433d4cdb8a42 0x337e32d877299bb 0x1da670c4df09ce 0x8241bc4ce380a6) (w 0x1a042f9437786ee 0x215c343887a86f3 0x24243f2495f92be 0xce418949099496))) (q (q (w 0x339646481569497 0x309a673cc491049 0x10242d84ce98066 0xc6414783a699d7) (w 0x33b609880730346 0x33be105827d132d 0x5400c81f1097d 0x9d46378c81041e)) (q (w 0x195c1d183a70606 0x311a678c339133e 0x1caa679c84d09ce 0x215267ac4e709da) (w 0x33de67a873709d2 0x33e63b98ced106d 0x33ee41584f90e4d 0x33b43b484f90e2d)))))) (q (q (q (q (q (w 0x33c467b8cf919f6 0xe9a67ec38509be 0x33f415c8cff866a 0x1f8427487e499fb) (w 0x329e0938ca69a03 0x34040988c9709b1 0x137c67e891d0e3e 0xbe460c4c9786fa)) (q (w 0x340e1eb857a99fb 0x10242d68601052d 0x341e1be87e49a0b 0x1c7a684ca350fbd) (w 0x1f92680c37d1a02 0x33f432b87f109f2 0x4c403984d9062a 0x137c48e871f1a02))) (q (q (w 0x7440b94d0186fa 0x3dc591805d02e2 0x33ec41b4d0b876a 0x343e19c8d0d99ee) (w 0x1740b880f5062a 0x6540c9829709b2 0x342e68584df03a2 0xe8427c83390ee5)) (q (w 0x1c5c0b6817b0ed2 0x2f945a5417b9a16 0x1da427c84730ee6 0x137c685c7170ede) (w 0x1d5449f88549a23 0x285c1f8493f8cf2 0x136c24f83c7135a 0x33dc49f8cfb09b2)))) (q (q (q (w 0x5c44cc805f1612 0xc54111822101ea 0x34440e881930632 0xa7433b866d09be) (w 0x325c0bd839d0582 0x2e605c8d01070a 0x3d44cc8b091a19 0x137c0c9831509b2)) (q (w 0x2e42468d0b19ef 0xa7433b866d09be 0x325c0bd839d0582 0x1c4205ccd01070a) (w 0xc5467e84f91612 0x1bd40c98cf70e0e 0xe7405c82bf0de2 0x325c1c284df02f6))) (q (q (w 0x13a440a40b99a02 0xbe4189417b8e4a 0x136467e831499ef 0x20a419c8b091a17) (w 0x20ec27c84e9108e 0x2e43b387290326 0x340464b838509be 0x34464a088fe8173)) (q (w 0x2afa689c0f709b1 0x1bfa68ac4d70806 0x2d2c579862b0b4e 0x13a442946ff9612) (w 0x1cc6874d178e6a 0x27c07c89409a1f 0x236c59284d9062a 0x9f437f4b258262))))) (q (q (q (q (w 0x88c17c83a118ea 0xc54055828f0432 0x2c244cf81a50632 0x25444f78c748dff) (w 0x34664cf8af30582 0x19e42748bb70e51 0x1d3459e8856976f 0x19b468b8bb71076)) (q (w 0x291c5da4bb79352 0x2edc414882b0e92 0x7c403c8063082a 0x2bc414583bf078a) (w 0x82418189510742 0x2d2c10c861b1a32 0x26641898223025a 0x49c0cb81d1133e))) (q (q (w 0x343458481d70dfe 0x325c68780b9164a 0x1bd2031c4df1a02 0x1dbc14e82bf13ce) (w 0x272403cc9510742 0x2e62c6861b0a42 0x1dd24e4c0590529 0x2d2c19c87690172)) (q (w 0x1da427c87731612 0x2e63b3871709be 0xc6418980f105c1 0xa54111899693cf) (w 0x291e101826f04fa 0x19b468080630171 0x342a031c3850cee 0x1eb45758b090262)))) (q (q (q (w 0x1ec427c84e90f7a 0x18c467896d0e36 0x2562031c38309be 0xe9c13a83010482) (w 0x474672815b0746 0x232426f88cf03aa 0x7c41df80428173 0x68c076809f0132)) (q (w 0x9064648ce502b6 0x1fc42738b430fc1 0xf1420884050cb6 0xc6410c82210086) (w 0x4743ee87e909be 0x195c64e87f08e37 0x43425884bd16b2 0x74c0e6871b02b2))) (q (q (w 0x90408e831509be 0xc6418a82190442 0x232426f87e5023a 0x1e146798c728483) (w 0xc5417b80ed041e 0x137c08e8ced19ca 0x7541d382b30572 0xdf405c82411192)) (q (w 0x1dca05cc0630706 0x1d9420884e71696 0x57409081250086 0xafc640830119ca) (w 0xe8c1d382b90566 0x90626f87691192 0x1dcc27384db0ec9 0x1da420884051696))))))) (q (q (q (q (q (q (w 0x25b4120814309be 0xe1405c837d0ebe 0x884021471b80c6 0x50c38d83190432) (w 0x25b412081df1192 0x2e4031837d0ebe 0x13643b24143870a 0x12f4584877309ce)) (q (w 0xc540ac810d0962 0x2f8c3ba410d89be 0x2c2403c861b06b6 0x139c67087730b1a) (w 0x50c08681250eca 0x1da412081db0e76 0x232433b866d09be 0xdf41c2875f00c6))) (q (q (w 0x3202031c0b912da 0xa6203cc37306e2 0xb1c64040b99392 0x18b43b8410d859a) (w 0x195425a88dc8287 0x8f414c42418cb6 0x341422d471b8486 0x227452048dd9236)) (q (w 0x196a48dc0d30916 0x25924e4c4d70806 0x196c6864a4187ae 0x143c3294aeb89be) (w 0xf242b783cf0ad6 0x7c461f8782964b 0x1a840028216976f 0x166c36986d50d4e)))) (q (q (q (w 0x10a002c563045a 0x136c0ad8033080a 0x1bd40e58768842f 0x6bc54646a7919a) (w 0x233623987808da7 0x325e1b4816106a9 0x3ec16c861b060d 0xda40bc83550cc6)) (q (w 0xd840e18392860f 0x33861e5850e993b 0x2bc21cbc3b5072d 0x2745b44af18ad6) (w 0x856098821496d3 0x303a353c6a718c9 0x33d467d4c0f83b6 0x188e1d9862298cb))) (q (q (w 0x1cf2672c6830f25 0x11e44fc473d8032 0x273e33e89ce88f3 0x32a24fcc5431681) (w 0x95c6014ca98236 0x2e6e0998b9a99db 0x2e025a6c5471699 0x15145664b81880e)) (q (w 0x2ece1e48bb2959b 0x2faa0a6c0eb0299 0xdf41ae4beb8cfa 0x114e46d845286bb) (w 0x312a5c7c68b171d 0x140c4e44c4b8bbe 0x230e00888c29393 0x1b122f4c5670bd1))))) (q (q (q (q (w 0x1a344f046c58756 0x313e1da8c4e93c3 0x2c6a669c99f19a5 0x19f452c4b1b8386) (w 0x33ee3458b2699eb 0x1732680c6830cc5 0x1a1c3ca45cd8aca 0x342e2a185188f2b)) (q (w 0x1652687c53b0aad 0x1a045f145958ac6 0x151e2a38b6e97c7 0x19ea5b7c01117b1) (w 0x7a41094bd986fa 0x84e2b1859083d3 0x13122a5c54b1591 0x1a1c2ac45918a92))) (q (q (w 0x187e30f8cbe9593 0x2ca245cc37f1171 0x19d420b4b298056 0x190e3428642882f) (w 0x155233ac37d13a5 0x2c05a49d38a76 0x83c39e40b38166 0x1cf62a18b9e816b)) (q (w 0x2e3a5cfc5030835 0x14ec5f64b8f8a7e 0x314e29f8c5297db 0x30a25ffc68317fd) (w 0x14fc67d4c298416 0x33ee3408b86997f 0x1e523c9c68f0f25 0x150c54847958392)))) (q (q (q (w 0x2f663418bd89523 0x105a45cc68d1171 0x27c446e44178cd2 0x19d6347867491bb) (w 0x14f41eb8467198d 0x215c0d7875693e3 0x2d4e0148b52998f 0x340268cc221172d)) (q (w 0x14a44e74d0186de 0x34761818c749a37 0x347e291816518fd 0x2562690c00b1491) (w 0x18242b5827d18ea 0x28e419a8d238c16 0x117c1c183a7074a 0x19e43368aa29a4b))) (q (q (w 0x1ec439f87bf1a4f 0x34940e881a700c6 0x119c3894d298706 0x119c3a34d2b904e) (w 0x34ac6938d2d8de6 0x16f414b4d2f80c6 0x20ea698c0ab142e 0x215c3a6866d0f32)) (q (w 0x34bc22f86090b92 0x7443048d291a62 0x34940d3845f03ae 0x34a60318d268f33) (w 0x31d4697c32f0741 0xa52698c76b00f2 0x34c410c8d338b76 0x69c694873b0baa)))))) (q (q (q (q (q (w 0x117c4b686091a4a 0x34961c287990eea 0x34d619a832f18e9 0x1e641c28d250ed1) (w 0x5c00d877e8f33 0x34de1b489ce9a4b 0x34e63ef84670df9 0xf1413881cf19c5)) (q (w 0x16bc20880dd01b2 0x119c37e8099052e 0x8641d78c0d0fbe 0x34e2671c45f0446) (w 0x338c14c80ab0132 0x1e64467891d0fca 0x49c52b4ce386fa 0x88412d877e9a73))) (q (q (w 0x34ee6458299052e 0xc5410c8b210169 0x4c00d8d39097e 0x17546444d3d824e) (w 0x338c2d486091a7a 0x1fa44678d3b15b2 0xdf422f8799123a 0x16a46448d3c8f33)) (q (w 0x18242ea860b0fd2 0x19b45c28d3c9913 0x16343f480630ce6 0x233c64487f10c16) (w 0x18125c2c37d123a 0xbcc64282470b76 0xa5425f831b04ae 0x4c00d88cf06fa)))) (q (q (q (w 0x154a644c91d024e 0x2d1a671c6790cda 0x19cc2624b478b1a 0x1cc3f080630cf2) (w 0x1172262c37d123a 0xf5c3ef80ab17fa 0x1f844be84c507a6 0x88c3f5891d00e6)) (q (w 0x1082262c37d119e 0xa5c66880ab0862 0x34e464285d504ae 0x32241118219098a) (w 0x247400988cf06fa 0x69448e44c5970a 0x2ff64b287e4970b 0x19cc1eb8a871709))) (q (q (w 0x88c3f580630cf2 0x1dfc02e88db0fc2 0x322c14b82990442 0xdf448e88cf098a) (w 0x285c44c8a34970b 0x22645c287de9133 0x1dfc02e806111b6 0xa6414b82230442)) (q (w 0x247446784c51916 0x19cc26544c586fa 0x15644154b858cf2 0x34ee12d82969913) (w 0xe8469ec2f50629 0x265a69fcd3518ea 0x82c13989ef172a 0xa64111899b052e))))) (q (q (q (q (w 0x1ac4520878c9a83 0x694229810f024e 0xa6411182211a76 0x1ec2520c0630ce6) (w 0x69c0eb86f914de 0x18c1c18a410342 0x34a43a34a41898a 0x69c0e888271032)) (q (w 0x20746a08d35074e 0x13141c18a410f56 0x125467188528f57 0x1212520c6790a2a) (w 0x34fc60583c9079a 0x64e26281d70326 0xf361d3830d0345 0xc544a080f91385))) (q (q (w 0x64c1e64d4380e6 0xa6414b899b1a82 0x26220c9c7ab098a 0x19e45ee47ab866a) (w 0xe0c3d8879900c6 0x232464185589313 0x18c33c866d074e 0x26241c184c50f32)) (q (w 0xe924c4c3830f62 0x26240e883a71432 0x13141c181931313 0x19b403185588327) (w 0x341144a198cf2 0xbd45eec9e705c2 0xe0c4c484c49907 0x30c403088989a8b)))) (q (w 0xa5c69f8d390262 0x88c61f8d411336 0xdec10682990442 0xf341cc81d11a82) (w 0x15b430243cd8532 0xd478ad6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,9135377725378476221837874714749569226125850320910),(16,6612357715470792692375182931247176),(19,1121515067826962569),(27,36573252854964684002082833),(28,131955422773392),(37,95663820357678),(38,38689795628729639024959505),(49,5973205051),(57,118209916428351),(60,7121294485151041167390),(63,4058644027621698166801),(89,927837191354318991),(90,1026919683100868776),(92,96768768655499),(93,959381633421082768),(117,95),(132,65289853400927223210492040),(134,8892199937224012447774),(158,127007620407462),(161,86869539741726),(166,131954348769326),(182,10604478619),(183,125903880405126),(187,16617053857906804223007045228454756369),(189,7896134288640320413774),(200,28413151371725996445392919),(201,72845381483060731232903227),(244,2089335797133173826439968242941962),(246,34458075442046894512341010),(247,6789077423948192178274),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(263,107214464712872),(265,2454431560583041301546289728946210),(266,87421308977238),(267,4381532844222440085561630317002896),(276,1035923583082487942),(279,1393954484703992034737852033073080888092729378),(288,616566986089552809716763525296),(290,109413823348873),(293,70124486732194071539032209),(297,247603725590029681966163705866),(302,95669055742090),(305,8892141388778314014750),(366,1378164161628233746),(368,12081062034),(370,34458075464564892649193490),(375,174245343485126068015606331356558073069634),(387,255922915839881866282870239558241706287130),(420,1121502421899878560),(421,1040449725517127827),(422,1121523315305160857),(424,123616834470152191827386402),(430,4722659249284574347289),(438,1012672734756945604285477224482),(443,12886450332),(444,563013731606028348),(459,116009685147786),(468,12027736546106405347334),(471,136355079839911),(478,14794739153262386675778),(486,596749667968012839111397466254),(492,118211795427475),(493,12027736550504451858438),(497,1121523315238314134),(503,963883583378350214),(504,1035941177416278150),(505,69521130771167260737863874),(507,1121515068766748853),(510,65289410570967669760229521),(523,309521584070648515997811310680),(525,118761685901513),(528,113263389532298),(530,114363101986891),(539,62871706699349633019265160),(553,716157012677836886),(572,1121528814205788361),(579,136905372663977),(580,34760085716187645504610333),(585,136902151209120),(589,14363033811),(590,117661972979858),(591,14228807826),(592,14363025554),(595,114363101986955),(607,873799493921005706),(610,1085473075124232251),(667,8707800064226900541580),(668,38689795628729638756548625),(675,4243161012903637934105),(677,4353827965996116467737),(686,96218408804491),(687,1884387),(688,711649014735487006),(699,531485236149411907),(700,531485236149411875),(704,15235342503),(712,4353827965996922167366),(713,126457998590099),(714,2535600816102142132265419658395682),(715,4722803379867624931353),(716,13282160193960348811304),(717,13282196222757367775272),(725,1117024664621465768),(726,1080992019110232232),(727,1117020816129196200),(728,1117024664621220008),(742,2535581007851665260734022372622370),(743,1783487032405360684),(744,307042076661085965716877230124),(749,131957301805228),(756,297140974714950986839901093940),(761,4722929496601251242044),(783,569488992394374353920775962668),(785,1026942225639629000),(786,13724918087124272185396),(788,16645005492),(789,16443408564),(796,14905509708941195264086),(801,3914901230891703697420953219432528),(812,1121530461661241528),(821,1121528813870399654),(824,1103501220080320664),(826,41377110001486067257503549450413891616),(836,20106865620908193778685512627303874592),(840,14351864145614343323654),(841,8486466158039661658246),(842,14942159955973048975366),(843,14499591230488700059682),(844,15089887040847405711394),(845,4353949569234779168818),(846,38689795484595757036986400),(847,14647165183078376472610),(848,14499591248083033849922),(849,14757935756351518851158),(850,788217906391629963),(851,105563720646689),(852,1040450275608092807),(853,8523422688884410425519),(854,3350835),(856,1035908187906162790),(857,14315123807345938333762),(858,3187015),(859,14647165200672710262850),(860,118761685926035),(861,14942313105852063088706),(862,15052993570294320398402),(863,113813211979918),(865,3318087),(866,30226244894692669982834698),(867,80273610948722),(868,9187564043225576104141),(871,1080944184179867760),(872,702641815480746012),(873,38689205319406831901335581),(876,13318999609771288756258),(879,1116972981198831736),(880,562985691509096496),(881,114363102503110),(883,414381198463688735),(884,4722803380417313628177),(885,563003285842886688),(886,517964540790104090),(887,4464621029226963206169),(891,596757225119548087985425981574),(895,5050854839743697206283961086689424),(908,684627416971264024),(909,128104850071694),(926,517963990832963654),(940,1085489020191482032),(941,972895730904776839),(955,972895730972352647),(957,80273610948666),(959,864771402066083904),(960,4722875446807511826479),(961,927821796849270862),(962,963869287847886934),(964,80273610948698),(966,80273610948704),(967,69520355899813829081817244),(969,4612122903329330561056),(970,4464548950739855573017),(972,1085464272655867963),(974,124805241299082),(976,98967590600828),(979,8892357580805304344770),(980,1085485721589465289),(981,869296444586426414),(983,85768148836410),(985,8486466158589753532610),(986,1085495067505270953),(987,15503450247),(1025,869289846577012881),(1086,783705507583754289),(1087,1639378441399271468),(1088,864786795631353905),(1089,126457662546031),(1090,1026942225639678146),(1091,113813011112078),(1092,131956831797359),(1093,33247747651866065744683025),(1094,38688024583651682209234961),(1095,38689205188786497641644063),(1096,1117019159009239136),(1097,1117019161626460249),(1098,1117024659184681049),(1099,136354006221005),(1100,596756620066319953411897024646),(1101,1117012018828288152),(1102,8412692696941886718105),(1103,4722803380417380745247),(1104,436897547735801887),(1105,8855473062466563088465),(1106,4722897969754994884670),(1107,4722911480553876996158),(1108,11946606649),(1109,74962256293719262832951494),(1110,914318695957905547),(1111,8523422700980246069390),(1112,68916778559838786648817806),(1113,8412670175645416308881),(1114,68916594069877852527411339),(1115,968391031765778567),(1116,508942495779250208),(1117,1080949679992873053),(1118,720663362090983566),(1119,8855139778499468304443),(1120,4169401061505165893649),(1121,8412683683694915035271),(1122,136354878636151),(1123,1040445877024710791),(1124,12416393279),(1125,38688024583653881232490513),(1126,38689795660256482731352081),(1127,12886327359),(1128,38690090776634818042658848),(1129,316949224232560298457716695088),(1130,127005942292615),(1131,7342335626572550955046),(1132,8121147482),(1133,118208171557006),(1134,576949579437753854169768378502),(1135,69521241478653850850771138),(1136,132506722082992),(1137,109962371203209),(1138,118211527385238),(1139,36574359983911165934223398),(1140,38690090871220856651710520),(1141,72846267160992591470190726),(1142,38690238206454625577926688),(1143,725165861937872960),(1144,1121528814205984944),(1145,127558852821167),(1146,1121523864993988761),(1147,4722659249833994616863),(1148,1103488023927365792),(1149,87971601793177),(1150,932341340871843994),(1151,963850593868234838),(1152,6235720156976914792584),(1153,4722659249834732945440),(1154,1085473625417785504),(1155,4722803382616404000799),(1156,1572993),(1157,80273610948732),(1158,103915929870492),(1159,2028448957264014187371642338213922),(1160,1040449725382910154),(1161,127005405601962),(1162,5866722219609308217422),(1163,5866722219609308266574),(1164,716150962276384814),(1165,310373578302517129905776959619067538579612),(1166,105563719983163),(1167,869282149525782664),(1168,792729753295634571),(1169,869298093920985248),(1170,127005539819670),(1171,1121530462063755417),(1172,297135834677144667480610062360),(1173,136353804116064),(1174,932333094467485835),(1175,74960485199089613407313983),(1176,932341891634380959),(1177,136353804116026),(1178,1117010365936230430),(1179,1080977170870689822),(1180,720663361889706131),(1181,1121523862913589427),(1182,7084265876919165763648),(1183,74959156740739994778853435),(1184,968356393055764614),(1185,788217356300238987),(1186,14430003350),(1187,932341340804694166),(1188,136352327721024),(1189,117660630048832),(1190,7986741335),(1191,14362271840),(1192,1085473625686343855),(1193,4722803382616874156064),(1194,1121524408642306150),(1195,1040449725382910094),(1196,810743601982406702),(1197,869292043183980590),(1198,9187528005075795230806),(1199,2031745),(1200,1085494517078286505),(1201,1085473625686253728),(1202,4353868498943659786262),(1203,62871780463815627174445190),(1204,1035945575462789254),(1205,127558852591791),(1206,11678236735),(1207,10603716655),(1208,127005338452110),(1209,1035941174596984862),(1210,126450683011155),(1211,85766269542459),(1212,1035913683047817277),(1213,864741162073350208),(1214,105558955417664),(1215,927847083804196911),(1216,927847088032440384),(1217,15503745190),(1218,74962256289177169828298782),(1219,4722659247634971361311),(1220,596745436100387326055384834094),(1221,4058499894839288782862),(1222,1085495067303862445),(1223,1017927328997957805),(1224,9039931532844889342146),(1225,972895731307430035),(1226,563003285842771994),(1227,74962293209726508034556072),(1228,16443138194),(1229,106114617516174),(1230,14362271847),(1231,16711983288),(1232,968361891486474387),(1233,1080978823158759568),(1234,8855414550312466382990),(1235,436899747295911968),(1236,1278045),(1237,131957301846188),(1238,131955691233424),(1239,37783396492990287110930457),(1240,127005405601965),(1241,1040445877024571527),(1242,38690090871222504845148185),(1243,7084382987553988771984),(1244,720663362091008147),(1245,65289669010057027776749704),(1246,103916265373852),(1247,596758432052740983653374066720),(1248,113808983597127),(1249,8486470663288824971398),(1250,1035947225669755014),(1251,1116979576859156510),(1252,1121514518809747640),(1253,977373487780929670),(1254,4722929496600915435549),(1255,563016481593065532),(1256,936862532081139847),(1257,4722803382617142657056),(1258,720663362090942603),(1259,72844901903755158689751196),(1260,1085473625417785500),(1261,1067459226371465376),(1262,932333094467453063),(1263,5755960680476945678395),(1264,4612194960923368357905),(1265,8892393606303452627088),(1266,38688024583653332080656413),(1267,12349505702),(1268,614090803520876339683859619888),(1269,94018982895755),(1270,7121240445803803050014),(1271,103915594293390),(1272,33249260505578484384784401),(1273,106115489988777),(1274,1085497268072218825),(1275,7711671320714378879023),(1276,517963990832963606),(1277,9150634525731381903510),(1278,113257818792014),(1279,72540013752867680019742745),(1280,8596759265629327523896),(1281,1080943079768596527),(1282,38690090871215907775381529),(1283,936862535235461255),(1284,1035925782508257414),(1285,1040449725315760270),(1286,927828394320977935),(1287,7084252354570109820987),(1288,38690090871222506590363704),(1289,118211594215559),(1290,8412710712439907877058),(1291,936862535503962271),(1292,436893148548390944),(1293,8855301946026721869968),(1294,74962293209726508034818248),(1295,91269868208275),(1296,968389382498336903),(1297,9150449853405299318936),(1298,9187564043226314367183),(1299,1121523865866666196),(1300,316950433453563861359129321528),(1301,75264635363109006095352008),(1302,127005942472854),(1303,34156213111191290666688526),(1304,72542670448848202592682128),(1305,96218408665227),(1306,932356186829086879),(1307,8486285985463774896262),(1308,106115020226720),(1309,136904768684244),(1310,720663361889640587),(1311,38690090848701209247350832),(1312,27808651554922487490273306),(1313,106115221528736),(1314,9187564044322335940742),(1315,74962293173675167537553581),(1316,85772309971079),(1317,136902151127206),(1318,977398780709625990),(1319,932333094467453067),(1320,113810192195719),(1321,38690238458686994794741848),(1322,4612095881731566354463),(1323,101167217688723),(1324,4722911481653858385982),(1325,4612217503663067480126),(1326,4612217503663067455550),(1327,270248416054075421),(1328,4464404833902378024992),(1329,4353940568632795340862),(1330,73752592532275843088703636),(1331,1121528813870252208),(1332,869298094524833945),(1333,10066796595),(1334,788217355763310608),(1335,3579064710501799034897),(1336,127008761307271),(1337,1040449725517127830),(1338,4169401061505165950993),(1339,62871780463815627778539664),(1340,114363102093451),(1341,4722897959308023545903),(1342,4722911478904609554494),(1343,936862535235395729),(1344,716156463458951310),(1345,508966138500882511),(1346,5866758253904959512715),(1347,5571448186699267104838),(1348,33249039131134402605752334),(1349,74961924076661907670630550),(1350,38689205319406831901343773),(1351,3579078226248483471389),(1352,4353949565386287145030),(1353,132506655146153),(1354,38689205319405182030258208),(1355,38690090776634818377809945),(1356,38690238350587407987572768),(1357,869295894494970001),(1358,1035925232752582790),(1359,127558852665479),(1360,35667112131297494145032214),(1361,38690238350587407785787421),(1362,4722897964256832643134),(1363,458091013175300982749267083404),(1364,14564352146),(1365,4612185971318447603792),(1366,1121515618657001618),(1367,4612095880082298912797),(1368,118761685926023),(1369,113813011087441),(1370,13356171399),(1371,1040450275608486035),(1372,136905573990553),(1373,414381199000592410),(1374,106114684551225),(1375,69521204589670402503540930),(1376,8892398121998244970690),(1377,1040449725315375251),(1378,8006463442074871758880),(1379,1035929081311772840),(1380,4464548966684519170080),(1381,3468402267056396263455),(1382,4243215057748501389391),(1383,563003285842837578),(1384,74962256293719262833090758),(1385,97318121816214),(1386,1040450275608486041),(1387,116010826219667),(1388,132506721845329),(1389,127558852821161),(1390,70126220951341723301773506),(1391,1103446787610001458),(1392,3357586677581343965215),(1393,1121530463808970968),(1394,136902151028886),(1395,38690238350587407987507232),(1396,127008023134343),(1397,1044952773643403353),(1398,129757540335659),(1399,72544035462848368702373950),(1400,1080992019110232231),(1401,75264487744119317680521383),(1402,9150553451042149302470),(1403,544999334170386520),(1404,3468402267055859392541),(1405,4462635249165255837419295248351370),(1406,72543260848257847549747343),(1407,316950432568012046234196107289),(1408,1040450275608510671),(1409,1121528814205984976),(1410,4464404833902377828377),(1411,7342299588977828159502),(1412,136905573990593),(1413,3579091739248066830368),(1414,4722803380417381130272),(1415,101167016583337),(1416,4722929486155488100384),(1417,436899747497394202),(1418,118207567044679),(1419,4612122917624928018464),(1420,316950433232094832885995364381),(1421,4612122919274195460125),(1422,106115490054193),(1423,3468402267056396263453),(1424,132505111232685),(1425,7158129430352400441490),(1426,136904567341208),(1427,4722897969754390782014),(1428,532377693099054028217438560394),(1429,2434149150677748508063339809095720),(1430,277331515718236839119298248765),(1431,2271889873848535090615370251567138),(1432,1121523315238363289),(1433,720663361621205127),(1434,4612231017211802476632),(1435,6825871803763126566944),(1436,20106865620908193778685512627303866400),(1437,968361340858089606),(1438,4722929496600848326685),(1439,118208238706830),(1440,4243174525351855054870),(1441,68916704736828746720600217),(1442,4722884457306241294398),(1443,132502963724393),(1444,75263602093183217221468220),(1445,136904768684225),(1446,562999986703556637),(1447,132506990485680),(1448,106115489833113),(1449,118211594018951),(1450,3579091739248066830365),(1451,3579091739248066830361),(1452,972895731106177177),(1453,72846193301957052991029393),(1454,53199119357155448965939336),(1455,4722929499351238410332),(1456,5903674262249538740366),(1457,118761685942470),(1458,4612122917623988445215),(1459,1085473625686147217),(1460,932325396946477102),(1461,118761685827737),(1462,5940428105819401945168),(1463,8412683685340961161351),(1464,68915893012521213693763723),(1465,534854176828931903333271257224),(1466,127008761258150),(1467,38689795628729638756933664),(1468,6825871803763126665248),(1469,127008090284167),(1470,101165472858259),(1471,4612231016109069262889),(1472,14430118089),(1473,127008090284233),(1474,396364600662548502),(1475,38690238350587407248916509),(1476,1085473625417711761),(1477,87971601793171),(1478,4722884457306845331518),(1479,508960090381475872),(1480,1044962122311327951),(1481,58337349238422802915295372),(1482,136902151209136),(1483,11141300370),(1484,127003660533895),(1485,118209446797447),(1486,136905573728345),(1487,136903627759817),(1488,4381532836666137127547448691654735),(1489,75264524651118265860980930),(1490,9187505488733838868674),(1491,596757225045801650684908077250),(1492,70126220951343373106135234),(1493,9187505488733100589209),(1494,1121502421899804825),(1495,1121523865866707160),(1496,9187564043226448634072),(1497,136905372664009),(1498,3579078218551902052378),(1499,52896666536813259746492494),(1500,8597223188624259350678),(1501,9187518998982965002393),(1502,1121523315305537689),(1503,136904701575337),(1504,91269531902003),(1505,1121521666038046921),(1506,65288783422205408773849233),(1507,7084346957107501006992),(1508,75264487744119319828267208),(1509,1121528813870399686),(1510,932332544577454225),(1511,38689205319406831364472861),(1512,532377693172998644244673716358),(1513,16443449524),(1514,873792346357121158),(1515,1121523865128206516),(1516,4612217503662865915963),(1517,1121523863249158325),(1518,8486331035205890326696),(1519,932333094467453073),(1520,87971601784974),(1521,563013731605774365),(1522,8596759261230744076336),(1523,36574175444404033942659089),(1524,38689795484596856615723040),(1525,4612230989720588820512),(1526,436899197540114461),(1527,122105197422654854925770786),(1528,113813212225681),(1529,38690090632494337507975193),(1530,436899197137412125),(1531,792729752825897095),(1532,4095614081911188873233),(1533,1085463728873414798),(1534,58032793169468196502634518),(1535,4611978784841914384401),(1536,8892398111550401233038),(1537,1085463729074946190),(1538,932356186829086859),(1539,119311374639250),(1540,1085463728604979342),(1541,132505111232683),(1542,936862535235526815),(1543,106115020071065),(1544,4722897968105123176495),(1545,869295895300276381),(1546,8117414157133615882380),(1547,869295894964723857),(1548,14161445043),(1549,4612122919274396975136),(1550,7121240444704291709071),(1551,5829873742162616893457),(1552,7933036814230610911367),(1553,5030631862444163001636653388840990),(1554,7600621561653976743968),(1555,7969961822627082592394),(1556,9150670557827942441133),(1557,614087777443051907634631934000),(1558,968370137823658123),(1559,941365585442832528),(1560,7158124910807975280774),(1561,968389931650171026),(1562,968387729405657223),(1563,873796744135131270),(1564,563003285842837530),(1565,1040455773166624934),(1566,9187311811956005109904),(1567,113812541137055),(1568,1035923581874356358),(1569,41210733140491665397779388095615729720),(1570,616559428347356908882406244400),(1571,15369437304),(1572,33249260492067685570043918),(1573,4722875446807444717585),(1574,125908511481958),(1575,8412692696942356586638),(1576,7084112727590109184032),(1577,508960090113040416),(1578,128107534688406),(1579,33248374904215516744040465),(1580,82473171148935),(1581,1035923581874356367),(1582,127008760782983),(1583,972895729025728659),(1584,594258371686818441849926778912),(1585,74961333870937287085457558),(1586,117657945710681),(1587,131950053392449),(1588,4612194985665668907088),(1589,797233348962942992),(1590,810742502202163314),(1591,8412584591307564245127),(1592,7121253957703337918578),(1593,564559297937638673671957897362),(1594,8412526042313250930856),(1595,9187577554024525258919),(1596,788217906391597191),(1597,788217906391621767),(1598,38690238458685343916318749),(1599,4243188036700694306842),(1600,810742502202261534),(1601,8486353555403050434728),(1602,864790096045736000),(1603,968361340858146959),(1604,64682254139252279748460576),(1605,7084337941660231131200),(1606,37783396492990287110963229),(1607,7158151948349799022735),(1608,101716571013289),(1609,38689205319407381053177873),(1610,7933045809332352131214),(1611,4611965274043233591325),(1612,9150287705671201398812),(1613,69520872336584250657857686),(1614,38689205188786497842970653),(1615,96768768712870),(1616,1040437078246555711),(1617,69823103782471361639809159),(1618,69823804974949734867583110),(1619,91270203826323),(1620,87421443252359),(1621,96218878623886),(1622,510083890325488161882828259462),(1623,1080977166776803345),(1624,96768768532615),(1625,96218677100679),(1626,1116976276981891161),(1627,74962293182703807269019816),(1628,4243188036150669582362),(1629,98967590600762),(1630,9150553447189965881490),(1631,531486884946894910),(1632,5755960665082306428960),(1633,79172958330896),(1634,544999332492337208),(1635,85770228736031),(1636,435806883542358030672054009992),(1637,508963937866735664),(1638,316950433158321369041252646929),(1639,752189109372567687),(1640,129757808771242),(1641,9187577558973266985127),(1642,7637825846010346594470),(1643,69521204589671502350762184),(1644,131957033476281),(1645,711637467111596062),(1646,4722897969754390642735),(1647,8560262128886417915934),(1648,977398780642525336),(1649,436899747296051263),(1650,562985691509030944),(1651,5030547649273633177869712605446158),(1652,7969961820426247159943),(1653,1117024664621293736),(1654,132502896615566),(1655,74962293182682366792278184),(1656,75263602133741455277293598),(1657,125906430140503),(1658,4612231017211601076286),(1659,134702523916454),(1660,614076596613426089922837078046),(1661,4612122919273658318877),(1662,16443400371),(1663,106114684625056),(1664,563013731270271005),(1665,35667370430758768689668134),(1666,70428415436174596618125454),(1667,105559559233595),(1668,61058059665979308698615872),(1669,409875400350056474),(1670,136353804386393),(1671,4722803382617142591520),(1672,675620217716523094),(1673,972895727415115923),(1674,70428415467721786926940354),(1675,83570534850647),(1676,96217334956167),(1677,4612231017210325729309),(1678,74055119017970746848018600),(1679,4243188036150669828125),(1680,10470252679),(1681,72845455328595368381579310),(1682,107215269707840),(1683,4612122915973982584861),(1684,4612122902229818802205),(1685,927820696397815889),(1686,7600761199081552486428),(1687,106115490029744),(1688,477898054357354967098581032990),(1689,130303940485286),(1690,8412584594056276205740),(1691,4612231017210392829981),(1692,101167217762451),(1693,96768768458891),(1694,103916198338710),(1695,68915892953976068073914518),(1696,8892199935024855097486),(1697,569517405434853925953458978879),(1698,8892123372730603528251),(1699,16175112368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400306,get4 s2400306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x351c69a83cd0741 0x13140c98d451a82 0xe840cb8d3c8327 0x13140c9832f1472) (w 0x350c67086fe879b 0x7540ca8197090a 0x88c2d78339074e 0x9f414a8605169e)) (q (w 0x2ac1c18d2304de 0x64c04c809f014a 0x13146a383cd18ea 0x17544d88c2899c3) (w 0x31d467083a10672 0xf362628d47079a 0xe9c670c1970631 0x64c1e683350432))) (q (q (w 0x13141c18989098a 0xcd44d88cb68327 0x25b41c2876b1a6a 0x136a1e6c4c50326) (w 0x244c614498987e2 0x265a65bc27d04de 0x33526a0c2230432 0xa642b080af0036)) (q (w 0xa418c4d458172 0xa640648d451a93 0x34cc3b586091a82 0x64c4b683cd074e) (w 0x1da2699c385098a 0x69c33c877519f6 0x34cc10c8d310e76 0x1e644b683a1196e)))) (q (q (q (w 0xf341d383850326 0x15643b443cd898a 0x1e6403186790cda 0xe9c0d38193070a) (w 0x64e26283cd0672 0x1964189822315e1 0xf3618182f50caa 0xc4c6a480f10ac1)) (q (w 0x131614c80b90632 0x1fac32ccc490fc1 0x5a45c5479980e6 0x34c61118cd299f7) (w 0x33866988ce10531 0x1e62517c3d7145d 0x19dc18d83150446 0x322c093807b0cf2))) (q (q (w 0x1f7c04c86fd08d2 0xdf4467891d0156 0x88c1848af28f33 0x1fb43cc82df0fd2) (w 0x24741be88cf1916 0x34ce12b8c848613 0xb7c14a89e7067a 0x322c0c987ed0f32)) (q (w 0x1e6648e837d119e 0x1e626a0c1a714dd 0x2592184c1930612 0x1e660318673021e) (w 0x3d418a83331a65 0x24740d2805d0efe 0xdf446782210432 0x19cc1eb8a871a67))))) (q (q (q (q (w 0x1fac14b80630cf2 0x233c18482990446 0x1746a14a8786fa 0x2a1c3f0813111b6) (w 0xa5c48e837d088a 0xc2414c82210446 0x1843494a87919e 0x34cc09381310efe)) (q (w 0x24741be8a870fbe 0xa641108223052e 0x3472184c8cf0612 0x1314698899b13de) (w 0x2e540c9838512da 0x18ec1848339188e 0x27bc68e8ce0950f 0x18ec6238b951336))) (q (q (w 0x2a1c0a68339074e 0x2a1e18481930706 0x2f4a68ec3830299 0x65c67086ff0606) (w 0xe9c5ca81d7032a 0xc0c57941958672 0x6542628d310446 0x2e546238a871a3a)) (q (w 0x64c1c283090672 0x83c0f841958c76 0x11945864309802a 0x4c455087e0898b) (w 0x1744a046ff821e 0xc6407a82211646 0x2a1e0398945062a 0x88402e8d2503e9)))) (q (q (q (w 0x3d46458299052e 0xc7447487ea9543 0x19b418d83151942 0x2a843f880630ce6) (w 0x233c0ca81930fda 0x342a550c37d123a 0x1d0a586c459082a 0x1745914ca1837a)) (q (w 0x49c692877f19c3 0x233c48e8aa1025a 0xf5c6844aa186fa 0x1843f58b8507a6) (w 0x1dfc14c82970446 0x4c409387e11916 0x2474031810f025a 0x694684c37d119e))) (q (q (w 0x25aa68ec91d1542 0xbcc1a78247160e 0x19dc18c831b1192 0x1bf4234807b0cf2) (w 0x251c3ef8d1d0132 0x1fb448e8aa11a12 0x233c0ca819306fa 0x1fac6a18658960f)) (q (w 0x1f7c23486790cee 0x24741be88cf128e 0x19641118b068cb3 0x264052809f0dfa) (w 0x2a846848d1d00f6 0xdf448e87ed119e 0x2dd42d846598326 0x95c69a45b18b0a)))))) (q (q (q (q (q (w 0xc6419a85b10ad2 0xa5432c81950326 0xcbc12b8c809543 0x7cc1898127066a) (w 0x2e45508029186e 0xe144c18299052a 0x23a43b64aa18cb2 0x19cc336876f0ee6)) (q (w 0x6540c98063070a 0x19b44744b07863a 0x2dd603188e98ce6 0x2db44274d09863a) (w 0x1c2c40f8469074a 0x18c33c866d1a12 0x28bc3884b6d8cb2 0x2db4412886d106e))) (q (q (w 0x1ec0ca86790cee 0x35044284a2f80e6 0x28bc3868821074a 0x9bc58380990156) (w 0x2a8432c819300c6 0x2132517c2950532 0x217442c88630dde 0x23245178d350e5e)) (q (w 0x19640ca8193063a 0x65c1cf4a2f9542 0xa407882f50ac2 0x28bc18c831313ce) (w 0x2e414c8659070a 0x20945378710945f 0x69c0318a6e9543 0x6545ba8772960f)))) (q (q (q (w 0x88c3b681930ede 0x196455e8385145e 0x2db669c8018957b 0x2dd6437858f10f5) (w 0x34260938b7d1715 0x196268ec09f13a9 0x1bbc38c4d33874e 0x15c36786b10dbe)) (q (w 0x1e32377c19f0346 0x1bbc0cf81a300ae 0x224432188548ddf 0x18c33b867310a2) (w 0x64c0ca86590446 0x31244194643945e 0x312633c86771042 0x31244748ce719f1))) (q (q (w 0x18c1c286790cee 0x88c18e80731936 0x64c0ca86590432 0x34cc18681a300f6) (w 0x2902624ca2f157a 0x20c4420874f0a46 0x57c32180631892 0x1cc377819f02d2)) (q (w 0x884111831d1192 0x34cc1868193032a 0x2152321cabd145e 0x2906439882508ca) (w 0x26406d827b0749 0x6442884670e1a 0x312622f885d1042 0x88403186ef11d2))))) (q (q (q (q (w 0x326c520832f063a 0xe9c18682230432 0x196455e8643145e 0x213a520c193032a) (w 0x2904624881f08ca 0xc3464d88c90dde 0x190c1d3831d065e 0x19640ca8193157a)) (q (w 0x28bc11182210432 0x1bbe46b8c0c8c87 0x213c38384691032 0x65433b86731122) (w 0x75c51782230422 0x235e22f86430cb2 0x1c44380858f0ddd 0x235c451846508e6))) (q (q (w 0x6540c986770ce6 0x75c51782230422 0x1bbe22f86430cb2 0x20cc4218d1f10e1) (w 0x1b3c0938947150e 0x2ac50b829700c2 0x1d44428870d195e 0x8840c9845f0dde)) (q (w 0x19640eb81d1145e 0x148c67146ef8c86 0x156442848d780c6 0x69c33680630326) (w 0x290637786790c86 0x117444388db12d1 0x1a4a55ec06100ba 0x49c0d28a870b8a)))) (q (q (q (w 0x30fc14b8abd03e2 0x28bc11182210156 0x49c0098d429893 0x2064681882a9937) (w 0x19dc3398891109e 0x19dc33988e69123 0x2f8e30e8be299c7 0x15644484ce786d2)) (q (w 0x18c33c866d1936 0x88c1108211032a 0x1bbc32181a7145e 0x270a448cc491482) (w 0x88c11081311866 0x20641eb8ce299f3 0x19e43368559109e 0x1bbc0d3821100c6))) (q (q (w 0x312411186431482 0x2a8442a4a41945e 0x69c0ca80631482 0x3124321865903ae) (w 0x4c454388da832b 0x19e43368c89013e 0x190c0d386ef00c6 0x8546a146ef832a)) (q (w 0x22440ca86ef11fe 0x312451782230442 0x1bbe0d38d28832b 0x1bd4448c8c10e2d) (w 0x1bbc39d81dd03b6 0x1da41c280630cf2 0x190c0c9876f0eea 0x65632c8385032a))))))) (q (q (q (q (q (q (w 0xe0c0c9814d0cb1 0x1b642cd4193832a 0x190e25e810a832b 0xe0c1be814d0f49) (w 0x279a36cc5eb0cb3 0x74460946ef846e 0x1554297895a945f 0x18c33c866d0382)) (q (w 0x1e9416886f90bd6 0x1ee41c1819306fa 0x1cfc3d883830db2 0x28bc4ac46d98706) (w 0x196416382cd0f56 0x1e944b681930db2 0x236a32cc38306fa 0xc4236cc13118b6))) (q (q (w 0xa7466546f985be 0x2edc25f473f8326 0x6840d1805f025a 0x12fc11081f08f57) (w 0x1d0c54687e28f63 0x34e43d581a7039e 0x26403186790cda 0x321448e87df187e)) (q (w 0x64c32c82bb056a 0xc3414d47b986fa 0x29e4030894712b3 0x4b4497495b942e) (w 0x23a43f5492f923a 0x24bc3bf81271516 0xc7448e865900c6 0x256c1be87f11192)))) (q (q (q (w 0xad464280990666 0x19641be81930576 0x4b461848e9923a 0x23a43dc4a41824e) (w 0x247437e87df142e 0x1c123dcc65906fa 0x69c0e886f3151a 0x19e43368b6d0f56)) (q (w 0x1c2415c82b300c6 0x1bd43808c3f0156 0xe1432c8193057e 0x256c52081a28f57) (w 0x30fc50b87ab073a 0xafc37a87010156 0xe1423984650f72 0x1eae22f86590326))) (q (q (w 0x68c1ce8b6d0f61 0x213440c8c3f1482 0x1f9415982b91232 0xdf41c1870708d2) (w 0xe0e3d586590326 0xdf41c182bf0fc9 0xe0e3d586590326 0x20aa3dcc7ab1a0d)) (q (w 0x236c08788e9970a 0x303453c83d3128e 0xafc38384691032 0x18c1c1809f0f72) (w 0x1eac22f86590326 0x1c1c23488188707 0x256e19783108f73 0x1582543c4951a15))))) (q (q (q (q (w 0x2742545c0a90146 0xe0c3b44a8d8152 0x308a1c1c3850f56 0x15842d68b4b00c2) (w 0x4ac1ee83e709a6 0x247415c85eb070a 0x1eae1e986590326 0xf4c3d584cb0ec9)) (q (w 0x19e4339845b08b2 0x2a340878063070a 0xb7c18947ab8cb2 0x1eac1478a8b151b) (w 0xae41598c81065e 0x24741c281930cb2 0x195417c83148f57 0xbe466989849543))) (q (q (w 0x17ac18c83150422 0xacc640832f145a 0x24741c281930572 0x116c1e989858cb2) (w 0x1be45454bb78f56 0xcbc3d58bb7051e 0x196415c82b31902 0x1be648e83850326)) (q (w 0xf4c1eb896b0ed9 0x1db41eb89848f57 0xacc640832f145a 0xe140c986590572) (w 0x2f943d54985923a 0x19dc33689850f32 0x64c32c8383053a 0x4944484799870a)))) (q (q (q (w 0xafc37a80630cf2 0x24741c281930cb2 0x163c32a87728f57 0x1db417c85f90b1a) (w 0x19dc3368a2d062a 0x32041978383053a 0x64c32c82b90566 0x1d943d5891d070a)) (q (w 0x1d8c3b483850f32 0x185237cc3850df2 0x156c16c8771138e 0x19cc11185b10626) (w 0xe141598c81065e 0x64c32c82b90bd6 0x28fc3b64799923a 0xa7433b866d0f32))) (q (q (w 0xe143b981930706 0x1da43d5850e8f33 0x189c5a58407028a 0x88c1458d311a0a) (w 0xe8c18a8313051e 0x17ac3cc86f9079a 0xae41598c81065e 0x24741c281930cb2)) (q (w 0xbe45f28654879b 0x19dc3368799079a 0x32041978383053a 0x64c32c82b90566) (w 0x30aa1e6c91d070a 0x64c14e86770cda 0xe0c50c46f98706 0x21ac2c788768f33)))))) (q (q (q (q (q (w 0x224600c8c308f57 0xae41078c6f002a 0xe0c39f49858566 0x5400c86b08e7f) (w 0x2ede15c82b318de 0x2eda611ca75109d 0x30ae42c87eb065e 0x1b7a624c32f0031)) (q (w 0x322600780150032 0xcbc19c8ccb90c6 0x32aa671c23f0566 0x1964645877f0442) (w 0x692681c3cd06fa 0x340c13c8cd100be 0x19641368c8b12e2 0x64c11f8333190a))) (q (q (w 0x322c4ac837d079a 0x321413683cd0cb2 0x64c1be823f0666 0x3296652858a92b3) (w 0x1bf40318a6f1a0d 0x32ac05587df056a 0x64c11f8333190a 0x329c0d3837d0cb2)) (q (w 0x1642537c3cd12b2 0x5a461e459192fa 0x29bc14781a50346 0x321415a8959024e) (w 0x8fc67187f10666 0xf3432c819306fa 0x29be0938b7c92b3 0x30f6005841f0d25)))) (q (q (q (w 0x1ec45208a6f128d 0x26aa671cc3f0156 0x334450b8d0384f2 0x2ac0058abd083e) (w 0x19640c987df19c6 0x2af61be83cd0bd6 0x8844e18cfd1a61 0x196409883150632)) (q (w 0x1fca683c3cd0bd6 0xf5c2c84d1f8a42 0x2af42228d070fc2 0xdf403186730ae2) (w 0x260c2ae84be8b23 0xdf42c887eb0446 0x6922c8c3cd0cb2 0x443d84abd824e))) (q (q (w 0x16443f84d07801a 0x1c2a2c8c95906fa 0x308e03186791846 0x2db43d880110dbd) (w 0x8544a24d2990c6 0x1e32699c01111fe 0x34cc24a8abb0a46 0x28bc36386d102ca)) (q (w 0x1ec4008820f0f12 0xf34694899f16da 0x164415c82b312b2 0x195255dc1930cb2) (w 0x4c408e8b4b0ce2 0x20ec4fc882a8ce3 0x2f943384d2990a6 0xe0c14e86770cda))))) (q (q (q (q (w 0x16444ac8193079a 0x34a40d387988ce3 0xf34098810f00c6 0xe8c2068bda8f33) (w 0x54338879919e2 0xacc4ac8385133e 0x64c32c85910572 0x172466846719576)) (q (w 0x1cdc46088548f33 0x19e408e86710e22 0x164415f83cd00c6 0x226a338c6590326) (w 0x10545e884d9135a 0x12540b28bb5106e 0x75449f8755091a 0xc6400585eb03a2))) (q (q (w 0xf3442a8847057e 0x19642c88abb10ee 0xe8c4ac86710326 0xacc431801505ea) (w 0x2aec0c985910572 0x256433883150cb2 0x34c417c8014927f 0xc6418a893f133e)) (q (w 0xacc15c8abb0ce2 0x19640c989590b22 0x18ec37c45918bd6 0xe8c0d385590b22) (w 0xcbc516831505ea 0xe0c03186790cda 0x28fc42c46718cb2 0xa7433b866d145a)))) (q (q (q (w 0x19c400a85910706 0x19640c982b90566 0x19c41ce81a28ce3 0x64c32c83cd013e) (w 0x16142b480b48ce3 0x163c61582230636 0x16441be873f0b1a 0x64c32c82b90566)) (q (w 0xa3c53781a48df3 0x83c37c83190f62 0x196415c82b3079a 0x70450c46f98326) (w 0x88400e86d10f1a 0xcbc69c8a2f0632 0xf341c186710df2 0x19c632c8193057e))) (q (q (w 0x19b45168a3f0fd5 0x64c14e837d0cee 0x164433883830cb2 0xc6c11187ea8df3) (w 0xd3c39f82f30b1e 0x19c437c88c9047e 0x18ec32c819306fa 0xf4c4b246718b22)) (q (w 0x1fac4b587e50df3 0x19cc39f858d0b1e 0x19642c8810f00c6 0xf3433881310fc2) (w 0x123c420493f86fa 0x163c3c888050b2a 0x1324171863b16ea 0x17dc2c78859130a)))))))) (q (q (q (q (q (q (q (w 0x19dc339866d0bf2 0xe0c14e80630cf2 0xa3c49f810f0b22 0x19c432c81930446) (w 0x123c51f8830891f 0xa7433b866d0446 0x19c409885910706 0xe0e0c98659079a)) (q (w 0x123e41a861d1071 0xafc1d181a71845 0xacc42c801505ea 0x30ac189893f0572) (w 0x1ac41c1837d0326 0x19643388127025a 0x164439f858f079a 0x16c42ae81f68b2b))) (q (q (w 0x24fc15c83830b2a 0x18ec3388127025a 0x64c2f583cd0b22 0x26b428743838cb2) (w 0x1646111855c879b 0x1b3c3d8832f18dd 0x12fa2cac2c110ba 0x21742c885951892)) (q (w 0x260c16082b30572 0x49c10045958446 0xbcc199831b125e 0xaf415b8c85097e) (w 0x64c32c83830fda 0x16542ae867186fa 0x19640c982231306 0x18c5c245958706)))) (q (q (q (w 0x1fac46d87e107ae 0x69239fc37d0b2a 0x2ff239fc73f021e 0x1f841be80630ce6) (w 0x15643f2479186fa 0x1e441e98c0d08be 0x1cfc3ef81a1034e 0x19b446d81a5021e)) (q (w 0xdf432c80630cf2 0x1f8c5da87428e7f 0x17c61887e502d2 0x349432c8a35082a) (w 0x1e4639f815f06fa 0x5ac0f3891b02b1 0xc5467181a305ee 0x226402180730262))) (q (q (w 0x165422683ff08ea 0xadc64282c30fd2 0x19641c187ed057a 0x1cfc1be8d250326) (w 0x1cc18a444d8f22 0x1f844be8d0a8f23 0x105416f87e30f22 0x29e450b8c311482)) (q (w 0xadc64287df089a 0x19641c187ed057a 0x57c1be8d250326 0x19cc548444d8e7e) (w 0xf5c3f7880580c6 0x1fac6a187e10fc6 0x1134222837d0b2a 0x33e41e383f09133))))) (q (q (q (q (w 0x246e32c84a1093e 0x1f82402c3d71009 0x1fbc48d88051386 0x4c02e829b0fc6) (w 0x16543f586591132 0x1134222873f06fa 0x19e4339844d0dfe 0xdf42ca87eb00c6)) (q (w 0x49c16f831a889b 0x32142268c8b051e 0xe0c3f682bd056e 0xdf61be81930cb2) (w 0x2c00882210ce1 0x338a1bec65906fa 0x21740558985065e 0x64c32c83830582))) (q (q (w 0x34c465e444d86fa 0x68c17c848b03aa 0xa6c34981310f22 0x17402f8a79110e) (w 0x1654226800b0026 0x2ac4c2832f057e 0x19641c182c110ba 0x210a226c37d0326)) (q (w 0x7444288751151e 0x2ac22681a1034e 0xdf4160838300c6 0x2142226c1930cb2) (w 0xafc38681a1160e 0xdf4160844d1042 0x19c61c181930cb2 0x19c237fc46711ad)))) (q (q (q (w 0x256a39fc659013e 0x49c402c01905be 0x19c4052828f0d9e 0x217415c82b30e7e) (w 0x64c32c837d0582 0x201436746718706 0xacc052828f0332 0x666160885d0572)) (q (w 0x210c43883d71521 0x19cc3678c9b1066 0x20842ca886900c6 0x19641c182c1089a) (w 0xcbc683837d0326 0xb0442e8199130a 0xe0c0c9865906fa 0x1bfc42840638ce2))) (q (q (w 0x113441082bf0e1a 0x18c0b587511086 0x19641be82c10ce2 0x2472031c3830326) (w 0x19641c1806313da 0x1d74031c3850326 0x269c29087d88327 0x1f1c27481a70f92)) (q (w 0x18c08b812b0e3a 0x32da0ccc0630f96 0xe9c1d28d350672 0x1dea1bec2c11a8e) (w 0x32c4031830d0172 0x2e1c3e543838582 0x69c1c2c6790cda 0x1f6422f80630e82)))))) (q (q (q (q (q (w 0x82410183731a46 0x2544160828300c6 0x11361be81990706 0x2c222cac4110089) (w 0x23c69d465989fe 0x1bfe16081e10ce3 0x195c3eb84e71a4d 0x1bfc09281450f8e)) (q (w 0xdc43a087d90f96 0x2e410c8cbb0606 0x32c40d380630ef6 0x6641c189510582) (w 0x7820ccc44d06fa 0x27406c438388fa 0xb046a38d3e889b 0xe1237fc2190332))) (q (q (w 0x1f643a0845f00c6 0x1bfc10483731a46 0xb04141806312a2 0xdf610c837d034e) (w 0xce41c2c5d51851 0x351c111837d1a6a 0x9cc614437d8582 0xb046a38d351362)) (q (w 0x1bfe16082950632 0x1bfa39fc00d1a31 0xdf4572837d0332 0x27ca0ccc96d0332) (w 0x49418a437d859a 0x2016500860a8dff 0x22660b185290dd9 0x219a46bc5691a69)))) (q (q (q (w 0x246e43188610c3a 0x1b7c485861d18d9 0x246c00780150032 0x5400c81f69237) (w 0x16c248ec569001e 0x640f8492f8446 0x25661078015127f 0x21c24adc4af0c55)) (q (w 0x211a4b2c8750c3a 0x2f224d3c7550a52 0xec422a49b18972 0xcc22d48df91be) (w 0x27ce2978b8e93db 0x13633c866d0099 0x155233ccb8f0edd 0x134c09a4a019a1a))) (q (q (w 0x25142008a149433 0x27e251fc4d909ba 0xac6a44a9189da 0x1024203865a9577) (w 0x2b960de8d268813 0x1c5a583caa30e75 0xa9c37a4b85824a 0x2ed60958314970f)) (q (w 0x11625e8c2230625 0x2d2a5f2c05900c2 0x2ff62d48bd797ae 0x1dca611c1330631) (w 0x2f4c32d4c29939e 0x18743304c498caa 0x326e0988a2c98df 0x32de199833d1239))))) (q (q (q (q (w 0x1c62678c35b139d 0x1c6267cc127025a 0x3c39780150032 0x15d46254d078e5e) (w 0x1fe234807f0cf6 0x15d600c800f03e5 0x6400a800f0f05 0x18c1ab481d903a)) (q (w 0x1e8e03187a29a17 0x7c41894d238096 0x2d400c800f1a4b 0x83c31d8c47002a) (w 0x34d603e898a9a4f 0x31d269fcacd0f89 0x1a1c33d4d419a8e 0x1c743438a969a8b))) (q (q (w 0x1e3254bc0eb0f96 0x352600a8019001e 0x352e0e081bd0de1 0x33a6005801119d1) (w 0x35360b281670e75 0x1c743ae81130f8d 0x354603182869a9f 0x35226a9c0150039)) (q (w 0x3c3584d49909a 0x216400a80191aab 0x356600c8c6c9aaf 0x2b1a6adc4ed0a8d) (w 0x1f46a84d5d9906 0x357e075867a9aa3 0x5ca6b0c47d0c15 0xd526b1c0170036)))) (q (q (q (w 0x312c383435580c6 0x359e23e86069acb 0x35a631b81331055 0x35ae2f3808b1315) (w 0x61c0c180710a69 0x35be2f2867a9adb 0x64a6b8c2a3130d 0x1ab43724d738702)) (q (w 0xb7617382dd0c4a 0x10a173c61b1739 0x194a062c40b018a 0xe3a2b7c56f0ad6) (w 0x12fa312c6e118ce 0x2645fd46538172 0x1b8616283a48d5b 0x1b961eb85e30895))) (q (q (w 0x193a511c2091445 0x14ac35d4b9d864e 0x15462a8866298cf 0x23fa1b5c36b06d9) (w 0x35d60d0836d82d6 0x35de296852b0d79 0x2a526bcc5211051 0x14b46334a9589ea)) (q (w 0x35ee090831898cf 0x24e26bec0650305 0x25c4d9493982d2 0x360604c81a09aff) (w 0xa5a2e8c42f0ba1 0x88414c4d838146 0x5ac51e4d858152 0x198c31f83909b0f))))))) (q (q (q (q (q (q (w 0x2b860318ae08c7f 0xa746724d8986c6 0x3636031867a9b17 0xe426c7c59d0ca9) (w 0xd8c3418d9180c6 0x173e34f85ce9b27 0x2d9620a8b651051 0x2d826cac0631abd)) (q (w 0x57c1aa4d97822a 0xb9e17386629b33 0x1e126cdc3730f09 0xe941d38373068e) (w 0xdea6cec1db181e 0xacc3c24d9f8606 0x36766ce8c0f0572 0x33326cdc3711b35))) (q (q (w 0x19fc6af4ccd8cfe 0x368e1b483549b43 0x2b9a64bc063192d 0x25422a0c6810a82) (w 0x272a573c2f505e6 0xc040ab8153004a 0x1a3c1c949cb85f6 0x369e031882b1b4b)) (q (w 0x32726d4c5dd1061 0xa946724c9d8d1e 0x20c46bc86749b57 0x36b62f085e51066) (w 0x2de26d7cd8b1071 0xd8c3418db180c6 0x257412088f09b67 0x20c43fc882f1066)))) (q (q (q (w 0x32a40b4836c9b6b 0x1d243938703179a 0xdb60e181c90396 0x1eb42f388151b5a) (w 0x174c23f8b029b5b 0x20cc4ae865b1756 0x25762b887f9105e 0x36326dbc2d11ac1)) (q (w 0x6e43b24db98bca 0x21c04186949b77 0x17d41fc859a8d2b 0x99e133826b0bee) (w 0x23ea6dec521139d 0xd8c6de4dbf839a 0x20d46bc89ce9b83 0x20e41b1882b106e))) (q (q (w 0xcf43c24dc38f8e 0xef43514dc58666 0x182c2ec8ba28d47 0x11fc5ad4ba38c12) (w 0x36c26e3cba316b7 0x20e41b1882b0d1e 0x3941724db18f8e 0x396031835706a6)) (q (w 0x1f1a172c16b0f61 0x1e6433243539b5e 0x14846c4824d16ca 0xd8c415868f1052) (w 0xe4418e8db50ae2 0x20ac347806306a6 0x370c3e3883906c6 0x319c36b47998bd6))))) (q (q (q (q (w 0x33440558c2e96cb 0xa5c4788609169e 0x2d3e12b85d50d5a 0x2db46478d3b0f61) (w 0x371432982190f0a 0x1fe44178353169e 0x1eb43cc87651b86 0x20e41b18da68ca7)) (q (w 0x35e433247998f8e 0x267433d45ef8bde 0x1a3c0758063105f 0x32c447f4b4f9056) (w 0x28b44f380b9151a 0x17bc5a788310446 0x1a3c6d88799053a 0x1f1c41c83631056))) (q (q (w 0x17be32988330f5a 0x30da329c06f01b5 0x28b418980b91962 0xd4c3f047998446) (w 0x36d42f2882e86a7 0x3ac03183531b62 0x370c3e3882b0d1e 0x1a3c34e87e10bde)) (q (w 0x1f1c41c83631056 0x66a1a9c7e10bde 0x47404c8d9705ca 0x20c44ce8bd885cb) (w 0xcfc3e380eb12ba 0x334c17c8af28bdf 0x119417385528d3b 0x36b42f783630d1e)))) (q (q (q (w 0xcfc6bc881505ca 0x1d24393870306da 0x70c0e481cb0eca 0x370c1a981a70372) (w 0x1f843e387f91072 0x20d2172c82b01d6 0x45c47f42e78c5a 0xdb61238ada86a7)) (q (w 0x182a2f7ca591069 0x196a240c59f0902 0x167e19f85a30a16 0xc4a3d6c0631149) (w 0x279a417c2f505f6 0x272c18848a58432 0x18124aec2f5040a 0x1b843c242418482))) (q (q (w 0xb9419783351b36 0xe9c1658d9a8dc3 0x1b8617286e10746 0xce42ce82c1158d) (w 0x1d4c30e87569397 0x2d3e62887f295b7 0x139c412846712a5 0x18d443b49538aaa)) (q (w 0x14844234bd98c62 0x34ac2ac4c5190f6 0x35e608789f89963 0x35826c4c3d30b11) (w 0xa8c47b4da78b42 0x36b623686bc91ef 0x14526d7cd730cf5 0xf426d8c5550986)))))) (q (q (q (q (q (w 0x9d44784db58846 0x2b7c32b4dc384fa 0x2a414d4adf89be 0x155427387109b8b) (w 0x34b4468495392a6 0x34ac4684dc98eaa 0x254c6e4852f10f6 0x254e208804291a3)) (q (w 0x32bc38084650e19 0x37262f2881e995f 0x14bc0264dcb8bce 0x373633f8850809b) (w 0x37226e7c4e90e3d 0x205a6e4c67b14f6 0x15642908dd188ce 0x10342874dd38aaa))) (q (q (w 0x375632b86550966 0x11f42d482cf0c15 0x376615a82969baf 0x376e424854710f1) (w 0x1bac2ac84670e09 0xa62658ccb1184a 0x15d26eec2bb0432 0xea22bac20f002a)) (q (w 0xf4c39e46c18d82 0x36c66d8867a9bbf 0x1dba6acc8611ab1 0x32bc2ab4b7796ee) (w 0x179c2f088209bc3 0x343e2908d0e9bc7 0x379638985210e09 0x1dd26f3c4390909)))) (q (q (q (w 0x146c0c54cdb99b6 0x37ae32083949bd3 0x59c1ab82851205 0x37b6672877486af) (w 0x37be40b81650e8d 0xd5a6f8c21f13cd 0x1bfa1abc67b06c6 0x196a6f9c31d05b2)) (q (w 0x10b45964df58b3a 0x160a216c65f0cc6 0x261a596c3b70762 0xb243294df7863a) (w 0x1d4c0b18db08ca7 0x89c6514163908a 0x328e01d8121012e 0x1baa2f7c5ef106d))) (q (q (w 0xfc06a4db189ce 0x3c00c8d529bf3 0x2c00681729aa7 0x194e23e86529bf7) (w 0x54a6fec0710309 0x8f44f34dff820a 0x34960fa8d249c03 0x208a177c54f05dd)) (q (w 0xcec5e2454f8c5a 0x369e1678da6978b 0xd5e1c0868306ad 0x1bca341c06501ad) (w 0x21b2701c1c30396 0xb9c41b49f193e2 0x45c2b042e797b2 0x46c049819a9c0b))))) (q (q (q (q (w 0x3c00c86d09c0f 0x18d44354e09802a 0xe4a705c99d1062 0x18bc3b64e0d86fe) (w 0x5ac5424e0f8ee6 0x14240838156950b 0x384e2e98b029c23 0x5400780190d9d)) (q (w 0x385e0e187469c2b 0x20f43c387fb121d 0x38664fc87e2921f 0x35ba70dc8cf0cf5) (w 0x6bc3a14d6f8c5e 0x2eac3d38e129c3b 0xcfc2ce865b0a12 0x384e13e86048a13))) (q (q (w 0x64624a819113f1 0x209a136c26d0ae9 0x28443eb4e1f99ea 0x1bca508c7d10fa6) (w 0x1dba710c1af036e 0x2a8c6964b87970e 0x21d2711c5591a56 0x1dd2712c68b0d02)) (q (w 0xb9c33d4cc7998e 0x4945b986fe9c4f 0x81410482d496e7 0x38ae0ef8b889c53) (w 0x307e7108c1f0de9 0x20e43a489f31029 0x1d324f9c1251066 0x325c3a34e2d8356)))) (q (q (q (w 0x1d32717c7c5104e 0x17843674e31992e 0x38d603c8a689c67 0xb7260dc1b71835) (w 0x2c6433180e3094a 0x6ac0bc8aaf169a 0x7243f640e386d2 0x6cc38f42dd8e66)) (q (w 0x72438b44a58372 0x3c3c44b4d8372 0x1c5271bc019002a 0x1cea71cc1b3035e) (w 0x38ee71c8717037a 0xe8c1d082d103c1 0x385642e8e149c7b 0x38fe39284f91049))) (q (q (w 0x355271bc83f1c6d 0x13e43eb4d55802a 0x1c4427c86f09c83 0x15542ab8e3f08ce) (w 0x1bd453a876e9c87 0x1c9c0e387029c8b 0x39263848d529c8f 0x352c38a81c70de5)) (q (w 0x1ce427c887a9a97 0x3906720871c9c97 0x34aa726c52f0ea9 0x393e2ac85550a42) (w 0x394672185211c95 0x394e39c84e91071 0x395616282d11c29 0x393a726ce4d10f5))))))))) (q (q (q (q (q (q (q (q (w 0x9fc06c4e519ca2 0x2b165628b0884ff 0x7741a44e579352 0x7741d343498596) (w 0x396e34e83189cb3 0x155c71f84651129 0x26a45004e5d8aaa 0x6dc0e387169cbf)) (q (w 0x241619a89049cc3 0x1d1a731c4e90e61 0x1ce2732c725037a 0x37940e387290a42) (w 0x399e6868caf0aa6 0x1d42734ccf51ab1 0x279a735c733037a 0x27c441b4e6d905e))) (q (q (w 0x123c33149f18e22 0x27d2737c839106e 0x197c28785c90812 0x363c32d861b096a) (w 0x12ec0854e718b3a 0x4d225dc1830312 0x2b1c1898315044e 0x39d662380b49ce7)) (q (w 0x39de0ee82c5073d 0x2e2273cc3711ab1 0x25bc33d4b8983ba 0x18d457f88449cf7) (w 0xdcc1b88e3695ff 0x18d457f88789cfb 0x39fe54c881695ff 0x1e9c28783df14ed)))) (q (q (q (w 0x2d2c17c86270626 0x363c2ce8b8917ae 0x2d942cc4e818672 0x192401b855907f2) (w 0x7745b340378366 0x211c30e80371bca 0x179442088451d02 0x25bc14185eb0cf6)) (q (w 0x26a408981370982 0x20f43fd87fd107e 0x337442140378a42 0x14844d48e7d006e) (w 0x25bc57f8a7b1cfe 0x13a457f40378366 0x39cc00d8e8087f3 0x2f5c18182f91c7a))) (q (q (w 0xce44cf8d8f0b3a 0x155401b8dda8b33 0x21ba01bc4e90366 0x21c257fc8411622) (w 0x2c4666e88431682 0x2d961028df10abd 0x38f633d85e515fd 0x25bc5b28b111526)) (q (w 0xfe408984e90366 0x1d2201bc037066a 0xb1c64b83a106e6 0xfe63c288390f8e) (w 0xc6426e80331385 0x1b860ee86e09623 0xe8c1d082cb03c1 0x2d96101820506f6))))) (q (q (q (q (w 0x2c2432a85030b59 0x14845c74e738672 0xe8413b818a9d03 0x26a472e4e8386e6) (w 0x392c2a08cb49cbb 0x212465a8dd29d0b 0x374e7218e511bca 0x394629081671625)) (q (w 0x3a1e4138e3f1cfd 0x374a73bc3731ced 0x2c72744c1b3026e 0x28340f0898b06e6) (w 0x1372506c2831462 0x384c1d04b1d8afe 0x39645b24e13858e 0x59c4244b658596))) (q (q (w 0xdc41844e8b8fb2 0xc2673b81dd0746 0x29d4451862f10e5 0x33343884e8d8ab2) (w 0x392c27c8cb5112a 0x3a346f24e8f826e 0x19ec7478e8d8aaa 0x1e842a08e369d1f)) (q (w 0xdcc035818a9d23 0x3a4e0ee880280d7 0x20a441c8d0d1531 0x3a5e0d981371d2b) (w 0x136a74cce931981 0x3a6e0228245081e 0x3a7622f8e850ab1 0x3a7e095813303ed)))) (q (q (q (w 0x11942bf84551029 0x39c42aa883315d6 0x148422f86e7082a 0x20e43e388290a82) (w 0x35ac73f8826902b 0xc0c26f8b95053a 0x16746c78bd71696 0x3a043674aeb8672)) (q (w 0x39c648587890f06 0x784750c3711a5d 0xb561048a3105aa 0x11ac23784f10d89) (w 0x20843738e7f0a82 0x1f1440b881b104e 0x183c2f946e78366 0x1f4c3a88369192e))) (q (q (w 0x2e3c43a884310e2 0x6cc4d48e7b0dce 0xb5474846e79bc6 0x1b9c1848caf141a) (w 0x2bac6f18e710092 0x267c0d981370506 0x2e92373c2110672 0x28943648b4b076e)) (q (w 0x117c488481b8b3a 0x242c3c483b30a82 0x10e47414a0d83e2 0x26b40f080150216) (w 0x15c51882d50916 0x107c4888a0b0122 0x1b9c5cf881b141a 0x6cc09b8815176a)))))) (q (q (q (q (q (w 0x2b1c525899f006e 0x292c01783390506 0x1c0c60d88288dcf 0x1f1c64b874903ba) (w 0x77429b48159072 0x16cc16a806901a6 0x363c1008ba50b7e 0xce44cf89830b16)) (q (w 0x259c65840699612 0x1a473982d10c02 0xa0c40a813309a6 0x2c2426f83390caa) (w 0xbd417c8b950926 0xb64078830f05c2 0xdc0d981370dce 0x326458c887680d3))) (q (q (w 0x390472584f9196a 0x2e2429bc9a90aaa 0x6cc09b896f1ba6 0x289674e89108dcf) (w 0x3962506ca0d083e 0x1b9c6b58e5d053a 0x8445068dd31d0e 0x4ac1418313158e)) (q (w 0xdc0348e950266 0x17ca506c1370366 0x1e8471b891b06b6 0x14dc0ee8e9316ce) (w 0x6cc09b896f1ba6 0x30ec2df8a248a6f 0x1e842908e368be7 0xf7453285af0dee)))) (q (q (q (w 0x3ec22f851b12ce 0x43c09d85590aaa 0x117c2ea8a1c81f7 0x3a1420d88631912) (w 0x6cc09b84df09f2 0x6cc14180fa8def 0x16bc2dc87a881f7 0xb446db8d47132e)) (q (w 0x14dc2f986f701f6 0x3ee31481b3026e 0x332a314cb8d10ed 0x397237bc7a11cd2) (w 0x18b46ac48639d26 0x3a1c7498a7b1996 0x28964b78e5d1ba6 0xa0c44481b31d1d))) (q (q (w 0x18b4317886a95d7 0x32c674c86f69913 0x32c427c86291125 0x28942f9888915d6) (w 0xc74197830d01f6 0xa0c74a8133141a 0xdc0d9813712de 0xdcc5b840fb80d2)) (q (w 0x2836746867a8c53 0x2872512c63310ed 0xec41ee8a651582 0x156428d845f12ce) (w 0x17945c64a1d8aaa 0x13e4532c89310ee 0xb4437385f3143a 0x6cc09b896f0506))))) (q (q (q (q (w 0x6cc09b8e5c8be7 0xecc20f81f48dcf 0x31c0ee86e708b2 0x4cc2f982d501a6) (w 0x6cc09b82831d2a 0xbe41068069006e 0x20bc1d18d2f05ee 0xc2c07882e1061e)) (q (w 0x18b4388406981f6 0x320c2ce8bd681f7 0x2c422f9c33905ea 0xcc40a8a77155a) (w 0x363c620860109be 0xbe416f8aa11612 0x124c16382d1016a 0x267c14185f3172a))) (q (q (w 0xce418a82d90632 0x375425c862a8dcf 0x3b407c8e8309ba 0x39d4170857f01ea) (w 0x28c416a81e117ae 0xc544cf869d0c76 0x137216ac3390632 0x137c40a84ff093e)) (q (w 0x2a842498b090afe 0xc6417a82f905be 0x12e619c831505b2 0x20e43e38c970e91) (w 0x15fc73b80f909ba 0x12e45eb8e7505c2 0xa0c373869d05aa 0xb6418c899f0c76)))) (q (q (q (w 0x2f5a16ac339062a 0x1c3a25cc3391542 0x2052373c82308ce 0xf9c61948159a1a) (w 0xe8c40a8a1d94e6 0xc5416c82f505be 0xfe407c8a72955b 0xc5416c8aad05c2)) (q (w 0x83445b87a6955b 0xe8c1708a77102a 0x320c00680110066 0xa0c7448aad0452) (w 0xb6409b803705aa 0x20560348319062a 0x384c07c83af09b9 0xbd405a82e107f2))) (q (q (w 0x205416883a11a8e 0xc6409b803705aa 0xfe6034831505b2 0x17544cb8a730a6d) (w 0x14441e780b5058e 0x3e426e84d90802 0xcbc74b8b970636 0x4dc03482d507f2)) (q (w 0x12ac3d34537806e 0xf9c6268a7709b6 0x20564a2857114e6 0x3450988b7093d) (w 0xa0c6e988150452 0x35402d85c6955b 0xa0430283990afa 0x5403382590baa))))))) (q (q (q (q (q (q (w 0x1372033c2d11a8e 0x11fc1d783d10932 0x642ea86090c0a 0x120474d806703e2) (w 0x351c4a2832f044e 0x1754007406785a2 0x351c0338229132e 0x3a5c29b8aad05a2)) (q (w 0xdc03482d50506 0xfe419781370366 0x29cc4318dd284b3 0x4dc2d8891d1d2e) (w 0x33d441a42818366 0x1d521fcc839106e 0x12063eb887b192e 0x14de14188891419))) (q (q (w 0x136426f8cc11d26 0xa0444486f707f2 0x2e5c18d82df01f2 0x1a416a896f0506) (w 0x96409b81b3006e 0x343437588288503 0x77472e43f99072 0x28361978d3d0746)) (q (w 0x374c50688630ded 0x1a416a82591bc6 0x25bc09b81b3006e 0x16fc44d891090c7) (w 0x313426d8ad10956 0xfe44318a7307ce 0xdc03482d50ae2 0xfe612c81370366)))) (q (q (q (w 0x20cc418848f15ed 0x21c2431c8371a1a 0x208a44dc87519ea 0x30cc5094a0d9c3e) (w 0x8a4006803310c6 0xb54141828107f2 0x96409b803700d2 0x2b445c188aa806f)) (q (w 0x1a62b883e7189a 0x9665cb82271a21 0x2e5c62d89ed1881 0x2e5c0198c408503) (w 0x8146f842d58b26 0x6cc56c855887f3 0xcd44f3823d059a 0x14da4f6c037040a))) (q (q (w 0x4dc4b78b6515e6 0xfe44f682070366 0xdc19a820513ce 0x8f45a58a648a6f) (w 0x14dc26f84f913ce 0xdc102833507f2 0x21b201bc13712de 0x209229bcc89144a)) (q (w 0x226c43949ed941a 0x267c72d8ac69137 0x330c57b4a0d8672 0x284e38888a30e1a) (w 0xfe2512c5370cf5 0x8145fe4a65866a 0x119444d4aad866a 0x18b443949ed93da))))) (q (q (q (q (w 0x153e2a788249583 0x208a568c63310d1 0x289256cc81f0c66 0x12bc5b14aeb9112) (w 0x136a5b8c3e71602 0x3c5044bfd87ce 0x3c49f4c83816a 0x144249fc015041e)) (q (w 0x144626c84dd0802 0x27fe3eb89ff0fa1 0x282c644c3b31161 0x196424f4cb187ce) (w 0x1f2232cc0f919fa 0x2e2439d47af8f5e 0x1554233852f0dea 0x1d8c3ba83390ab2))) (q (q (w 0x33d43b84cc3806e 0x1dd44b78cc30ee6 0x2ddc01b87630bce 0x1e25bbc0370ec6) (w 0x330e5c48b67066a 0x34be249834900f1 0x4dc1d18b6500f1 0x3a4c6404079806e)) (q (w 0xdc03c832f066a 0x69c71d8e610dea 0x1e601b813716ee 0x16745638cfd157d) (w 0x19e45bbc5a90b4e 0x1dcc19c8b4b0cae 0x137c274876509f2 0x1d8c141876100f2)))) (q (q (q (w 0x7746974679806e 0x34bc5c387809a5f 0x1dd433c852f0e76 0x2ddc3b784650b1a) (w 0x1dcc19c8b4b0cae 0x137c274876509f2 0x1d8c141876100f2 0x34bc37a4679806e)) (q (w 0x19e45bbce3b1cc2 0x4dc03c84f90ee6 0xb342cc4079806e 0xce42ce881b0482) (w 0x17945c687708b33 0x25bc14185990eda 0xdc3b0876b026e 0xdc722467980f2))) (q (q (w 0x206c6978b069037 0x19e601b86790eea 0x1ae667e86b91331 0x2d2c2cc85a9158e) (w 0x195a40dc3390cae 0x1bd2583c33916e2 0x2d2c2c68b87119a 0x13a43b2881b0ede)) (q (w 0x1e45bb867909be 0xa0c09b876b0ec2 0x33f44e448cd806e 0x23345b28ac70b5a) (w 0x195c3b2881b160e 0x19e426f84e91696 0x4dc141833916ee 0x1e401b87610ed6)))))) (q (q (q (q (q (w 0x1dd4375876680f3 0xdc03c877309f2 0x398466186f48cf3 0x4dc33c81a71c76) (w 0x33d43ba4679806e 0x17844b787710ee6 0xdc03c86790ede 0x1e62f08cf4806f)) (q (w 0x19e660783731c29 0x3c00c81f11495 0xdcc00a820f016a 0x134c526481b981e) (w 0x206c37848cd8062 0x69c24981b71c42 0x341c1b88e3a9393 0x2dc660d8728960f))) (q (q (w 0xdcc73e8a990f41 0x1bc45b28b0696ef 0x69c1d183a704ea 0x1c246078d52960f) (w 0x325a5c3c1b71c42 0x18a41cf4cc385b2 0xdec1cf462983b6 0x1bc45b887389a5f)) (q (w 0x2e5424982d1028a 0x2d2c5eb84b90606 0x15525b8c59d1b1e 0x1ca42908c1b160e) (w 0x354e01b8b078e72 0x33020b1c63502c5 0x36de1418a3103b6 0x3302644cc8908b9)))) (q (q (q (w 0x36dc0ef84931036 0xdc5b88d53133e 0x27e43a44b7187f2 0xbd418a86ff021e) (w 0x9d43a98e090e96 0x6bc24983a71036 0x267c6a98b71034e 0x2ddc5344b7187f2)) (q (w 0x354e6608b77981e 0x36de01b8b0707f2 0x38845c383730745 0x2c1c7158db7034e) (w 0x2962583c3f9006e 0x1ccc39a8db78bc2 0xdc6a98df18e6e 0x36dc6ac4d5392de))) (q (q (w 0x303c33c8ccb1c13 0x1d544e787529c27 0x384c66389a91c3f 0xe8c1d3835b04ea) (w 0x37c46a981a7035e 0xdc4b78b71160e 0x5142494b0787f2 0x2d2c5eb84b90606)) (q (w 0x1d4a5b8c59d1b1e 0x18b437f87d51986 0x296443c4cc385ce 0x354e7268554998f) (w 0x37c64cf881b14d1 0x1ccc39a80790e6d 0x45c52b4e138e72 0x18b4661887894af))))) (q (q (q (q (w 0x1bfc16c84809987 0x2d2a661c2e71986 0x10b42ab4e218b3a 0x3262216c521036e) (w 0x10b43788b89167a 0x1ca430e84ef09ea 0x1c7439c87350e6e 0x39162f5872d0e42)) (q (w 0x366c10bc125042d 0x279c1b98ccb09ce 0x137c0ed8c0f14d2 0x211c0b080e29cb3) (w 0x21ec3eb87110eaa 0x20b4247842c81c7 0x1c0c41c88290fee 0x205416c8e2e891f))) (q (q (w 0x123c09286ff0632 0x38c27784f509ce 0x26a46618e7b0bce 0xa0c7228e2b1cb2) (w 0x38842f5803712de 0x1fde1fc8b0709be 0x1bc44e48473120d 0x341a397c7330e5e)) (q (w 0x1cbc73b81dd11f2 0x1ce432b87290a42 0x107c38c472f87f2 0x1cda414cab71222) (w 0x25bc39a872f1b6e 0x1fdc3998b0709be 0x183c2f4472f806e 0x198c63284a905e2)))) (q (q (q (w 0x11ac237882902f2 0x19ec2ab872508be 0xb641898227171e 0x14bc0b08369192e) (w 0x17843978e390e2a 0x1c8438e87390e66 0x2c1c26f803712de 0x37c472c41618fee)) (q (w 0x1e846de8cca82f3 0x303c1ad8e7d1ab2 0x5e473b81db0746 0x2e520bcc3f91be2) (w 0x27ca178ce290606 0x5646f1867b02c6 0x12f44d6804314ee 0x279c31582270afe))) (q (q (w 0xdc14189c905e2 0x195c5a5899f07f2 0x5e44d4859f09be 0x25bc58387f702c2) (w 0x124c13a8d9e82c7 0x195c0b181df175a 0x2c1c0b0817909be 0x17bc2f0883282c7)) (q (w 0x10c08482e08953 0x13645c180f9093e 0x12a409286ff16f6 0x137c4d480e309ce) (w 0x21ca084c3f902f2 0x4240b045e999ba 0x58c4b78b070fee 0x209425386de8213)))))))) (q (q (q (q (q (q (w 0xb9c2548a7b09ce 0x89c0ae80d10186 0xbd441783010dfe 0xe9c13a837b14ae) (w 0x77c0bc84df0746 0x25bc0b081630212 0x1cd2061c7f7160e 0x25bc39885e5171a)) (q (w 0xbe45624109806e 0x17cc5ca82c71cea 0x37c456389c91352 0x5764cf863b155a) (w 0x76c6f882431759 0x58e1bd8b9482c3 0x586607816117ad 0x5e64cf8af313cd))) (q (q (w 0x283451881451611 0x5740bc820505e2 0x30c01b82830212 0x341c1b884928213) (w 0x325c38a8e7703ba 0x1ce45b28ac705b2 0xbd4563415d8e3a 0xb2c162881b06f6)) (q (w 0x5740ef8bad0926 0xdc141899f0212 0xa9c3c041098186 0x1cc20aec58f08e6) (w 0xdc4b787371ade 0x2e1c72c8b768953 0x29a41d38373059a 0x3e462045ef83b6)))) (q (q (q (w 0x136c26c83190066 0x123c2f9c1250dfe 0x137c27784f509ce 0x307c4d480e30aaa) (w 0x25bc14185eb0bde 0x38e06181090952 0xc64247c0330451 0x38c57545ef89b6)) (q (w 0x30c084896f0506 0x42406184a881c7 0x80c1658d2e8953 0x2f74563472f840a) (w 0x77c6078a9b0f03 0xbd45b38aee8fef 0x1fdc3978ac70f02 0xa0c25481df0a6e))) (q (q (w 0x38c08480c312de 0x139c2f986e08187 0xfe471a40e389be 0x42606180370e2e) (w 0x1d92254c5071775 0x1dbc2f084a9168a 0x30a43b8896f16e2 0x42439d852f06d2)) (q (w 0x1dd401b87170ee2 0xe9a084c0c30eba 0x4360ed8c0f021a 0x57457b80e30de9) (w 0x1dcc4e3810d0ede 0xdc38b828302c2 0x30c084876d0ee2 0x38ac39785ac81c7))))) (q (q (q (q (w 0x142c2aa81a7183e 0x186c584865509be 0xda44e786630ee6 0x1dc4071873b0a5e) (w 0x1c5c3ae87750212 0x10b2061c0370186 0x1ca460d84ef09ea 0x187438b87210e5a)) (q (w 0x1bc42f580370e6e 0xcd41978d071d26 0xdc19b87390e6a 0x1cca071c0c30672) (w 0x25bc39a80e300f2 0xcdc39c83390e6e 0x1cd203cc0370186 0x1c542978369139e))) (q (q (w 0x1c7439c873700f2 0xdc06183370672 0x284c23988ba806f 0x20e203cc5550ab2) (w 0x1e427388331b42 0x114a061c63b0a6e 0x38e0058abb02e2 0x2d02084c20313ad)) (q (w 0x34946cd801519e6 0x31b4107810f0262 0xb841b98e7d062a 0x74467d8a2f0746) (w 0x27d42d98bca821b 0x4c428784090802 0x16746c784b9096a 0x107c692442d9c42)))) (q (q (q (w 0x10b472f450b8766 0x3e424f45f3806e 0xf9c53984db0956 0x4c418a8e430e43) (w 0x4344d48d4b0be6 0xdc21687b714ca 0x26646a58e56821b 0x1e045638d39145e)) (q (w 0x43401b8283155a 0xe9c1668780885b 0x38a2f9c1d1145e 0x13043c082291a72) (w 0x276472f81310632 0xa0c21685f31a96 0x3262071c10d006e 0x388c7218e4b0a5e))) (q (q (w 0x363465d410d9a96 0x1ccc2748832885b 0x1bcc23987508be7 0x32bc73385588e5b) (w 0x1fde0b5892c8e5f 0x20a638e84e90f8d 0x1cb62ac8aa30e59 0x14e6389853910e9)) (q (w 0x13a43a4472d8e5a 0x3434396482d8e2a 0x972496cd4b11f3 0x1bbc51849c993d6) (w 0xa0c0e88a2f074e 0x2c72377c0e3006e 0xc5418c84b90cb2 0x273441444b98262)))))) (q (q (q (q (q (w 0x394c32b861b105a 0xdc25c8cc109be 0x12e637789a91a96 0x4c418a87210219) (w 0x280425c86ef006e 0x1bbc6a589a90972 0x38a417a83a0821b 0x1bc225cc1790f1e)) (q (w 0x224c44a84f902ba 0x14dc03cc0790bd2 0xdc141810d0972 0x4363778d4b01c6) (w 0x1bec3a0804d0fa5 0x1bbc08680630fb2 0x2aec69240e381c6 0x4360cf81a302d6))) (q (q (w 0x4320aecd4b0e59 0x43667d8131128a 0x12e66928227097d 0x2cca2f4c08d1159) (w 0x28bc1074659825a 0x161a377ce770692 0x1ac42c683f90612 0x1b7c30e8af70c92)) (q (w 0xec431a84e90dde 0x1b1c0868d250dc2 0x5bc5c486cf03ee 0x75c67d86591b0e) (w 0x33ec6c3890b0e32 0xdc07181d70cb2 0x176c2f485c68b0f 0x143c1e183cb1a4a)))) (q (q (q (w 0x195409885a30afa 0xc0c69e878f0cae 0xdec4e482f5105e 0x124c1d382c505a2) (w 0x176e0eb8d090cb2 0x242c3688be30dbd 0x387c3ab46ef8d8e 0x34347098555037a)) (q (w 0x346c3e447219352 0x1f643ea87d70e82 0x34f4098872100c6 0xd6c16282d106f6) (w 0x176c0eb83a3074e 0xa0c01b80e30b0e 0x1b441b486ee81c7 0x2cfa2c3c77b1216))) (q (q (w 0x32fc73245db990e 0x55a390c5551cd6 0xbdc1df83c30a1a 0x2aec692810d05c2) (w 0x67c0d18057062a 0x7540b08cfb023a 0xe9c4ae890c821b 0x4740ea810d0746)) (q (w 0x1b4416c8da282c3 0x342418a877b1216 0x67c0d1805702be 0x4740b08ca9021a) (w 0x38e01b80e303aa 0x22ba086c9ff0e39 0x2a5c3eb478f8142 0x2c45618940915b))))) (q (q (q (w 0x8a4653490d80ae 0x102c02249c9801a 0x33d2205c0d501b6 0x1b7c3bd890b00c6) (w 0x117c40249cd8d8e 0x20162aa85591c9a 0x1f643ea89af0fad 0x211a4d7c0630e3a)) (q (w 0x21ec3aa88771632 0xb9c40249d78fae 0xdc0e8839d1a1a 0xc7419b8339034e) (w 0x17544df480581c6 0x26fe4d48d470032 0x543c785d513c5 0x26fc5cb81f1197a))) (q (q (w 0x351c4028131128a 0xcd419c8337065e 0x744071839d034e 0x2c7a4dfc0370f6e) (w 0x390465a84d9091a 0x26a439684df1932 0x7444df88f90262 0xcdc19c81a7006e)) (w 0x72d81c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,9135377725378476221837874714749569226125850320910),(16,6612357715470792692375182931247176),(19,1121515067826962569),(27,7121154851568265969711),(28,131955422773392),(37,95663820357678),(38,4612194978515822813201),(49,516155),(51,337600155664712967344264267619713716240529),(52,9150666051479267893455),(53,66498041301226114029617291),(57,118209916428351),(60,22655951781138519503398116615469557812477143932960),(63,21269940117221808556201260498976759825),(89,927837191354318991),(90,1026919683100868776),(92,96768768655499),(93,959381633421082768),(97,2676402519161255340080763163144317675055333408),(98,941344690694856838),(113,7121271945158577602607),(114,282280554316432100968563556392),(117,95),(125,1116971880411979792),(132,8892199939423237120156),(134,74962256289173873105518648),(158,127007620407462),(161,86869539741726),(166,131954348769326),(174,594258372572406289618692718680),(176,869295893823824016),(177,9187347842403298279580),(182,10604478619),(183,125903880405126),(187,16617053857906804223007045228454756369),(188,1121528264047132852),(189,7896134288640320413774),(200,284754622187009192525402742815),(201,10603716638),(202,2434149150677748454006948261855266),(204,132504104452159),(244,2089335797133173826439968242941962),(246,34458075442046894512341010),(247,6789077423948192178274),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(253,14905419600110310195234),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(263,107214464712872),(265,2454431560583041301546289728946210),(266,87421308977238),(267,534855083523247080757034950800),(276,1035923583082487942),(279,1393954484703992034737852033073080888092729378),(288,75264524646614665025487024),(290,109413823348873),(293,70124486732194071539032209),(297,247603725590029681966163705866),(300,1040413987093692502),(302,95669055742090),(305,8892141388778314014750),(307,7301984406236602458022956436398120),(310,1026919682966642856),(319,71636529450430093679771784),(320,8486439136440018452626),(362,1035943926128033942),(366,8855301930079440609313),(368,12081062034),(370,14362869846),(371,16644751479),(375,1427417853830152749183847250940367220729512002),(376,75264672256576809394880656),(387,255922915839881866282870239558241706287130),(388,4624867290104531573915252033724550),(420,1121502421430018193),(421,1040449725517127827),(422,1121523315305160857),(424,123616834470152191827386402),(425,7895895597313065795670),(426,32989308665882),(427,2535593382718844513869897874538527),(430,4722659249284574347289),(437,123617277192009961460531234),(438,127008761127081),(443,12886450332),(444,563013731606028348),(446,132504104698025),(449,72845492303137862524829848),(450,1117025214175502509),(459,116009685147786),(468,12027736546106405347334),(471,136355079839911),(478,14794739153262386675778),(486,72543556027690973073178768),(492,118211795427475),(493,12027736550504451858438),(497,1121523315238314134),(503,963883583378350214),(504,1035941177416278150),(505,69521130771167260737863874),(507,1121515068766748853),(508,15503655081),(510,65289410570967669760229521),(516,136903225057464),(517,435805674616520401644369838214),(523,309521584070648515997811310680),(525,118761685901513),(528,113263389532298),(530,114363101986891),(534,54408008319294783009701982),(539,62871706699349633019265160),(550,62871780364736984255660168),(553,716157012677836886),(572,1121528814205788361),(576,1116978477548322847),(579,136905372663977),(580,34760085716187645504610333),(583,1035937327380496551),(585,136902151209120),(589,14363033811),(590,117661972979858),(591,14228807826),(592,14363025554),(594,864774697848676383),(595,114363101986955),(596,1121523315238174873),(604,8523269561547263983754),(605,465519862336850895076083253388),(607,873799493921005706),(610,4722875442959758254112),(644,75264524642111066270613657),(645,932356735645139078),(648,9150553451042148909206),(667,16644882551),(668,594254744909413641157931106336),(672,4612122917624390877215),(675,4243161012903637934105),(677,4353827965996116467737),(679,136353267245134),(680,38690238436157450040606753),(686,96218408804491),(687,1884387),(688,711649014735487006),(695,16711983320),(698,1026919682631098536),(699,531485236149411907),(700,531485236149411875),(704,15235342503),(707,9150287702375418347617),(712,127005338361995),(713,126457998590099),(714,1049431082355728518),(715,4722803379867624931353),(716,41377110001517201156092737863153860760),(717,13282196222757367775272),(719,136904701452441),(725,1117024664621465768),(726,1080992019110232232),(727,1117020816129196200),(728,9150666051479267508390),(742,2535581007851665260734022372622370),(743,277331515718200797126260490274),(744,307042076661126502511570075692),(749,968361891486384273),(756,914318695957930123),(759,69521204589656106704634006),(761,8855401009271242760281),(783,569488992394374353920775962668),(785,1026942225639629000),(786,72537947532863498929766448),(788,564558995374124356240726499467),(789,16443408564),(796,14905509708941195264086),(799,2596457950851631942132952361041952),(801,1103480874954039442),(809,72845418363038630533013646),(812,87971601719431),(821,1121528813870399654),(824,96768768483467),(826,41377110001486067257503549450413891616),(828,72542670471362901456396400),(833,62870046285209169762017416),(836,20106865620908193778685512627303874592),(840,14351864145614343323654),(841,8486466158039661658246),(842,122406174417886809864421391),(843,14499591230488700059682),(844,15089887040847405711394),(845,4353949569234779168818),(846,75264487744119317680513191),(847,14647165183078376472610),(848,14499591248083033849922),(849,19940833825797732897540601842516951106),(850,788217906391629963),(851,105563720646689),(852,1040450275608092807),(853,8523422688884410425519),(854,1085463728873529489),(856,1035908187906162790),(857,14315123807345938333762),(858,3187015),(859,14647165200672710262850),(860,134704671678643),(861,14942313105852063088706),(862,15052993570294320398402),(863,113813211979918),(864,14462706763836066160646),(865,3318087),(866,30226244894692669982834698),(867,80273610948722),(868,9187564043225576104141),(871,1080944184179867760),(872,702641815480746012),(873,38689205319406831901335581),(876,8486470643494461587602),(879,1116972981198831736),(880,963876433666646102),(881,114363102503110),(882,3800452665383265624078),(883,927820695726727249),(884,4722803380417313628177),(885,563003285842886688),(886,517964540790104090),(887,74959156857859427103678524),(891,74960042418685046537568318),(892,7342335619424651501590),(895,118209849475225),(908,684627416971264024),(909,128104850071694),(912,326705303029424657140150334076016357212222),(918,571986634761142273317146443823),(919,41210936177537870563231464397621411928),(926,517963990832963654),(927,11745280135),(940,1085489020191482032),(941,972895730904776839),(955,972895730972352647),(957,80273610948666),(959,864771402066083904),(960,1035929081445990568),(961,927821796849270862),(962,963869287847886934),(964,80273610948698),(966,80273610948704),(967,69823878766430176404488331),(968,968371787091066943),(969,4612122903329330561056),(970,4464548950739855573017),(972,1040438178899951791),(974,124805241299082),(976,98967590600828),(977,11677458478),(979,8892357580805304344770),(980,1085485721589465289),(981,1117019159076413545),(982,4722897969754994884667),(983,10469744698),(984,7158165459148681134218),(985,8486466158589753532610),(986,1085495067505270953),(987,15503450247),(988,927820695659610193),(1019,932333094467510411),(1025,869289846577012881),(1026,596751783588071037529372737583),(1034,4888632707765602957909279837962384),(1037,75264044855606920887902361),(1038,927840490828922958),(1044,963853889651286074),(1046,7895909108658951888924),(1047,12685058214),(1073,9150666050928706256982),(1086,783705507583754289),(1087,1639378441399271468),(1088,864786795631353905),(1089,126457662546031),(1090,1026942225639678146),(1091,113813011112078),(1092,131956831797359),(1093,33247747651866065744683025),(1094,38688024583651682209234961),(1095,38689205188786497641644063),(1096,4624869764775942602002249773301894),(1097,1117019161626460249),(1098,1117024659184681049),(1099,136354006221005),(1100,4612203982418153299997),(1101,9150665986050540421182),(1102,8412692696941886718105),(1103,4722803380417380745247),(1104,436897547735801887),(1105,8855473062466563088465),(1106,101167150784681),(1107,4722911480553876996158),(1108,11946606649),(1109,74962256293719262832951494),(1110,1116976276646084640),(1111,8523422700980246069390),(1112,68916778559838786648817806),(1113,8412670175645416308881),(1114,68916594069877852527411339),(1115,968391031765778567),(1116,508942495779250208),(1117,1080949679992873053),(1118,720663362090983566),(1119,8855139778499468304443),(1120,4169401061505165893649),(1121,8412683683694915035271),(1122,136354878636151),(1123,1040445877024710791),(1124,12416393279),(1125,38688024583653881232490513),(1126,119310837670039),(1127,12886327359),(1128,5030547660155220045590027848835104),(1129,316949224232560298457716695088),(1130,127005942292615),(1131,8375691105908857102508),(1132,8121147482),(1133,118208171557006),(1134,576949579437753854169768378502),(1135,8486479672687237652682),(1136,132506722082992),(1137,109962371203209),(1138,118211527385238),(1139,36574359983911165934223398),(1140,7895638857495125418006),(1141,72846267160992591470190726),(1142,38690238206454625577926688),(1143,725165861937872960),(1144,1121528814205984944),(1145,127558852821167),(1146,1121523864993988761),(1147,38688024574639534145527825),(1149,87971601793177),(1150,932341340871843994),(1151,963850593868234838),(1152,6235720156976914792584),(1153,4722659249834732945440),(1154,132504104542368),(1155,4722803382616404000799),(1156,1572993),(1157,80273610948732),(1158,571993284332815051387739168902),(1159,27203930336646697224339496),(1160,1040449725382910154),(1161,127005405601962),(1162,5866722219609308217422),(1163,5866722219609308266574),(1164,716150962276384814),(1165,1116991675178483829),(1166,124806650757288),(1167,869282149525782664),(1168,792729753295634571),(1169,869298093920985248),(1170,127005539819670),(1171,1121530462063755417),(1172,297135834677144667480610062360),(1173,136353804116064),(1174,5030631857607758665830844913688670),(1175,9150666051479267565736),(1176,932341891634380959),(1177,136353804116026),(1178,1117010365936230430),(1179,1080977170870689822),(1180,720663362091032723),(1181,1121523862913589427),(1182,7084265876919165763648),(1183,1026919682631073959),(1184,968356393055764614),(1185,788217356300238987),(1186,14430003350),(1187,932341340804694166),(1188,136352327721024),(1189,117660630048832),(1190,7986741335),(1191,14362271840),(1192,1085473625686343855),(1193,1049431081818857606),(1194,1121524408642306150),(1195,1040449725382910094),(1196,8412526040113757872262),(1197,16443400372),(1198,57128534193849857373028496),(1199,2031745),(1200,1085494517078286505),(1201,1085473625686253728),(1202,131949516464240),(1203,62871780463815627174445190),(1204,1035945575462789254),(1205,127558852591791),(1206,11678236735),(1207,10603716655),(1208,127005338452110),(1209,1035941174596984862),(1210,126450683011155),(1211,85766269542459),(1212,1035913683047817277),(1213,864741162073350208),(1214,105558955417664),(1215,927847083804196911),(1216,927847088032440384),(1217,15503745190),(1218,8412584591307564245134),(1219,4722659247634971361311),(1220,69521204589668203077222534),(1221,4058499894839288782862),(1222,1085495067303862445),(1223,1017927328997957805),(1224,9039931532844889342146),(1225,972895731307430035),(1226,563003285842771994),(1227,74962293209726508034556072),(1228,16443138194),(1229,106114617516174),(1230,14362271847),(1231,16711983288),(1232,968361891486474387),(1233,1080978823158759568),(1234,8855414550312466382990),(1235,1116978477884440669),(1236,1278045),(1237,131957301846188),(1238,131955691233424),(1239,1116976276981669944),(1240,616568195126043881590753001672),(1241,1040445877024571527),(1242,38690090871222504845148185),(1243,7084382987553988771984),(1244,720663362091008147),(1245,65289669010057027776749704),(1246,103916265373852),(1248,113808983597127),(1249,8486470663288824971398),(1250,1035947225669755014),(1251,1116979576859156510),(1252,8486285992611271663763),(1253,75264524651099022125572264),(1254,9150242661980829499486),(1255,563016481593065532),(1256,936862532081139847),(1257,4722803382617142657056),(1258,720663362090942603),(1259,9150287692478605410366),(1260,1085473625417785500),(1261,1067459226371465376),(1262,932333094467453063),(1263,5755960680476945678395),(1264,4612194960923368357905),(1266,38688024583653332080656413),(1267,12349505702),(1268,614090803520876339683859619888),(1270,614090802635279501760416849982),(1271,103915594293390),(1272,5030607098806530092233696047915055),(1275,7711671320714378879023),(1276,517963990832963606),(1277,9150634525731381903510),(1278,113257818792014),(1281,1080943079768596527),(1282,38690090871215907775381529),(1283,936862535235461255),(1284,1035925782508257414),(1285,1040449725315760270),(1287,7084252354570109820987),(1288,614090803520804293638116294712),(1289,614090803520876339685403271184),(1290,8412710712439907877058),(1291,936862535503962271),(1292,65591568229887283272237190),(1293,8855301946026721869968),(1294,1040449725315334290),(1295,91269868208275),(1296,968389382498336903),(1297,1116998273120706712),(1298,9150620958850359738430),(1299,1121523865866666196),(1300,316950433453563861359129321528),(1301,75264635363109006095352008),(1302,127005942472854),(1303,869295895300268189),(1304,72542670448848202592682128),(1305,96218408665227),(1306,932356186829086879),(1307,8486285985463774896262),(1308,106115020226720),(1309,136904768684244),(1310,720663361889640587),(1311,8412710711340798935190),(1312,7158124917955404873866),(1313,106115221528736),(1314,9187564044322335940742),(1315,74962293173675167537553581),(1316,85772309971079),(1317,136902151127206),(1318,977398780709625990),(1319,932333094467453067),(1320,113810192195719),(1321,38690238458686994794741848),(1322,4612095881731566354463),(1323,101167217713299),(1324,4722911481653858385982),(1325,4612217503663067480126),(1326,4612217503663067455550),(1327,270248416054075421),(1328,4464404833902378024992),(1329,4353940568632795340862),(1330,15503728809),(1331,1121528813870252208),(1332,869298094524833945),(1333,10066796595),(1334,788217355763310608),(1335,101165741334675),(1336,127008761307271),(1337,1040449725517127830),(1338,4169401061505165950993),(1339,62871780463815627778539664),(1340,114363102093451),(1341,4722897959308023545903),(1342,4722911478904609554494),(1343,936862535235395729),(1344,716156463458951310),(1345,508966138500882511),(1346,5866771764703841624203),(1347,517963990765748250),(1348,33249039131134402605752334),(1349,7637740263321761865758),(1350,101167217819795),(1351,3579078226248483471389),(1352,4464630029828476837910),(1353,132506655146153),(1354,38690090776634817505730592),(1356,38690238350587407987572768),(1358,1035925232752582790),(1359,127558852665479),(1360,1121523862913589398),(1361,38690238350587407785787421),(1362,4722897964256832643134),(1363,458091013175300982749267083404),(1364,14564352146),(1365,4612185971318447603792),(1366,136905372475561),(1367,4612095880082298912797),(1368,118761685926023),(1369,113813011087441),(1370,13356171399),(1371,1040450275608486035),(1372,136905573990553),(1373,12349202567),(1374,87421510377614),(1375,69521204589670402503540930),(1376,1117024656970113136),(1377,1040449725315375251),(1379,1035929081311772840),(1380,4464548966684519170080),(1381,3468402267056396263455),(1382,4243215057748501389391),(1383,563003285842837578),(1384,1080990362393010288),(1385,97318121816214),(1386,1040450275608486041),(1387,116010826219667),(1388,126457662595150),(1389,85770028097564),(1390,70126220951341723301773506),(1391,75262421204317775162130482),(1392,409860555399315487),(1393,1121530463808970968),(1394,4612122915973982560281),(1395,1085473625216540847),(1396,127008023134343),(1397,74962256289185969814093886),(1398,129757540335659),(1400,1080992019110232231),(1401,75264487744119317680521383),(1402,9150553451042149302470),(1403,544999334170386520),(1404,3468402267055859392541),(1405,4462635249165255837419295248351370),(1406,72543260848257847549747343),(1407,8486078790740300464160),(1408,1040450275608510671),(1409,1121528814205984976),(1410,4464404833902377828377),(1412,136905573990593),(1413,3579091739248066830368),(1414,62871780211568413543907354),(1415,101167016583337),(1416,8486470663288825249942),(1417,436899747497394202),(1418,118207567044679),(1419,4612122917624928018464),(1420,316950433232094832885995364381),(1421,4612122919274195460125),(1424,132505111232685),(1425,7158129430352400441490),(1426,136904567341208),(1427,4722897969754390782014),(1428,532377693099054028217438560394),(1429,2434149150677748508063339809095720),(1430,15571148995),(1431,2271889873848535090615370251567138),(1432,1121523315238363289),(1434,4612231017211802476632),(1435,6825871803763126566944),(1436,20106865620908193778685512627303866400),(1437,968361340858089606),(1438,4722929496600848326685),(1440,4243174525351855054870),(1441,68916704736828746720600217),(1443,132502963724393),(1444,75263602093183217221468220),(1445,136904768684225),(1446,711652310518341665),(1447,864744460675186720),(1448,106115489833113),(1449,118211594018951),(1450,3579091739248066830365),(1451,3579091739248066830361),(1452,972895731106177177),(1453,8892357580805304238225),(1454,53199119357155448965939336),(1455,4722929499351238410332),(1456,5903674262249538740366),(1457,118761685942470),(1459,1085473625686147217),(1460,932325396946477102),(1461,118761685827737),(1462,8412544054512267288723),(1463,8412683685340961161351),(1465,65289927314005957083865224),(1466,1117019159747502185),(1468,6825871803763126665248),(1470,101165472858259),(1471,4612231016109069262889),(1472,14430118089),(1473,127008090284233),(1474,968360791436935192),(1476,1085473625417687185),(1477,87971601793171),(1479,508960090381475872),(1480,1044962122311327951),(1481,58337349238422802915295372),(1482,136902151209136),(1483,11141300370),(1484,127003660533895),(1485,118209446797447),(1486,38690090871215907842564137),(1487,136903627759817),(1488,4381532836666137127547448691654735),(1489,616566985757421333402327842989),(1490,9187505488733838868674),(1491,596757225045801650684908077250),(1492,70126220951343373106135234),(1493,9187505488733100589209),(1494,1121502421899804825),(1495,1121523865866707160),(1496,9187564043226448634072),(1497,136905372664009),(1498,118209849475219),(1499,69521647212432485109850214),(1500,8597223188624259350678),(1502,1121523315305537689),(1503,136904701575337),(1504,91269531902003),(1505,1121521666038046921),(1506,7969754636150751019153),(1507,7084346957107501006992),(1508,75264487744119319828267208),(1509,1121528813870399686),(1510,932332544577454225),(1511,38689205319406831364472861),(1512,127005942497455),(1513,16443449524),(1514,873792346357121158),(1515,1121523863517593780),(1516,16643973207),(1517,1121523863249158325),(1519,932333094467453073),(1520,87971601784974),(1522,114363102224523),(1523,36574175444404033942659089),(1524,38689795484596856615723040),(1525,4612230989720588820512),(1526,436899197540114461),(1527,122105197422654854925770786),(1528,113813212225681),(1529,38690090632494337507975193),(1530,436899197137412125),(1531,792729752825897095),(1532,4095614081911188873233),(1533,1085463728873414798),(1534,1040450275608486038),(1535,4611978784841914384401),(1536,8892398111550401233038),(1537,1085463729074946190),(1538,932356186829086859),(1539,119311374639250),(1540,1085463728604979342),(1541,132505111232683),(1542,936862535235526815),(1543,106115020071065),(1544,4722897968105123176495),(1545,869295895300276381),(1546,8117414157133615882380),(1547,869295894964723857),(1548,14161445043),(1549,37782510954695860020305937),(1550,7121240444704291709071),(1551,711654512695975969),(1552,7933036814230610911367),(1553,118209849376903),(1554,7600621561653976743968),(1555,7969961822627082592394),(1557,8486335537155981230144),(1558,968370137823658123),(1559,941365585442832528),(1560,7158124910807975280774),(1561,968389931650171026),(1562,968387729405657223),(1563,873796744135131270),(1564,563003285842837530),(1565,1040455773166624934),(1566,1035945575932084363),(1567,113812541137055),(1568,1035923581874356358),(1569,41210733140491665397779388095615729720),(1570,616559428347356908882406244400),(1571,15369437304),(1572,136904768422068),(1573,4722875446807444717585),(1574,125908511481958),(1575,8412692696942356586638),(1576,136347495702621),(1577,508960090113040416),(1578,128107534688406),(1579,33248374904215516744040465),(1580,82473171148935),(1581,1035923581874356367),(1582,127008760782983),(1583,972895729025728659),(1584,594258371686818441849926778912),(1585,74961333870937287085457558),(1587,122408351372412926619615298),(1588,4612194985665668907088),(1589,797233348962942992),(1591,4722929499351238410300),(1592,7121253957703337918578),(1593,564559297937638673671957897362),(1594,8412526042313250930856),(1595,9187577554024525258919),(1596,788217906391597191),(1597,788217906391621767),(1598,38690238458685343916318749),(1599,4243188036700694306842),(1600,810742502202261534),(1601,69521647153882391083548822),(1602,864790096045736000),(1603,968361340858146959),(1604,8412692695292820635790),(1605,7084337941660231131200),(1606,37783396492990287110963229),(1607,7158151948349799022735),(1608,101716571013289),(1609,38689205319407381053177873),(1610,7933045809332352131214),(1611,562982392370028573),(1613,1040449723772035231),(1614,3578961118364252373021),(1615,96768768712870),(1616,7084252339176946802713),(1617,1040445323644903559),(1618,8523413693231168536710),(1619,91270203826323),(1620,87421443252359),(1621,96218878623886),(1622,510083890325488161882828259462),(1623,1080977169931051089),(1624,69823878775441777262977166),(1625,96218677100679),(1626,1116976276981891161),(1627,136904432885932),(1628,4243188036150669582362),(1629,98967590600762),(1630,9150553447189965881490),(1631,531486884946894910),(1632,5755960665082306428960),(1634,544999332492337208),(1635,4722924995751275380798),(1636,435806883542358030672054009992),(1637,1116991675178483832),(1638,37783101264018667076845585),(1639,752189109372567687),(1640,129757808771242),(1641,9187577558973266985127),(1642,7637825846010346594470),(1643,69521204589671502350762184),(1644,131957033476281),(1645,86867928915998),(1647,8560262128886417915934),(1648,7158129430351393734795),(1649,932346289680801930),(1650,562985691509030944),(1651,4612231017210728374301),(1652,118761685573767),(1653,1117024664621293736),(1654,132502896615566),(1655,74962293182682366792278184),(1656,851249057170874460),(1658,4612231017211601076286),(1659,134702523916454),(1660,716155913770188824),(1661,87971601817747),(1662,16443400371),(1663,106114684625056),(1664,563013731270271005),(1665,131957301846193),(1666,70428415436174596618125454),(1667,810742502202212376),(1668,101165808476307),(1669,32989308600346),(1670,136353804386393),(1671,4722929486155488034848),(1672,675620217716523094),(1673,972895727415115923),(1674,70428415467721786926940354),(1675,83570534850647),(1676,96217334956167),(1677,4612231017210325729309),(1678,788217906391654539),(1679,864744461010952256),(1680,10470252679),(1681,11677712430),(1682,873799492578656390),(1683,1121497474366013608),(1684,117654187343894),(1685,927820696397815889),(1686,7600761199081552486428),(1688,9187577558970179903655),(1689,878289348310679638),(1690,4058499894839288782865),(1691,4612231017210392829981),(1693,96768768458891),(1694,103916198338710),(1695,62263922925211150998757434),(1696,8892141388229699272872),(1697,569517405434853925953458978879),(1698,4464643551073391067198),(1699,16175112368),(1700,98967590600800),(1701,702645114417979425),(1702,711654509138894875),(1703,963857191876902935),(1704,33247636971401623487373329),(1705,614065412315420555045331730464),(1706,69521647153881291303305318),(1707,1035926881885814886),(1708,98967590600818),(1709,4464630029828476887065),(1710,1035931830493495464),(1711,70376663924798),(1712,1085495067438088337),(1713,13087522971),(1714,43526052381573458875244592),(1715,8892393620597305114769),(1716,680117768754618464),(1717,355810761995763743),(1718,64080005136009323428872337),(1719,4722911475055714615343),(1720,38688024556625135636045841),(1721,10603733055),(1722,529886699713699103678827380822),(1723,123315045737123898500644930),(1724,680106771759169623),(1725,101166211080327),(1726,56825417187140972093513867),(1727,1040445877024596103),(1728,788217906391629969),(1729,932341891634380939),(1730,113811266068615),(1731,720663362090967179),(1732,127558852329543),(1733,797205857883873312),(1734,576525630872207419),(1735,1121530463808970936),(1736,4722659249834733010976),(1737,562985691509096480),(1738,70376663924795),(1739,5903674262249740066958),(1740,85216178167858),(1742,7896075754493575372886),(1745,562982392370012186),(1746,3578961118364319481888),(1747,1085494517682217105),(1748,1035945569623597142),(1749,4612194960923368480800),(1750,1010189298781407367250458460177),(1751,5829747652923090518081),(1752,4612231007314721300512),(1753,833234654902837280),(1754,1026937276696379469),(1755,38690090857710057165406255),(1756,4722897964256832479279),(1757,7895918085620898471969),(1758,4612231017210728636476),(1759,87421711761561),(1760,37783396492990288990052411),(1761,1121528813870096557),(1762,932341341542989959),(1763,616566985757421325704538464401),(1764,69520835262925175679074351),(1765,126457662529583),(1766,131950053400672),(1767,7084234324780115484736),(1768,927794855592730641),(1769,614080524773717556881762533408),(1770,9187577548526832779416),(1771,1121528812259319953),(1772,788225053955334286),(1773,558494738144288793),(1774,96218610016398),(1775,896279553872953431),(1776,594273483849931492667354218528),(1777,131955220668463),(1778,79171347521552),(1779,995410430440046736),(1780,6936682921528617173085),(1781,316949224453826638554708967456),(1782,5829463893706811899934),(1783,927827290380263451),(1785,118207768109107),(1786,1121528813870317752),(1787,6825871803762186911775),(1788,53198971783200660266270860),(1789,10604470407),(1790,66498483964537087903039633),(1791,55617266144289887205113992),(1792,128105454141609),(1793,702640713217089569),(1794,5829860261057596014622),(1795,5903674260600472608903),(1796,3651259630810422182420049140629551),(1797,15436791927),(1798,4722659249833994739744),(1799,1117019162029252638),(1800,75263491412736369298186390),(1802,1080962878159519856),(1803,7600761173241754034209),(1804,7084067686645966045206),(1805,7084333421016294211678),(1806,7084252339176946802719),(1808,1121528813870317761),(1809,510078449605780451109529911328),(1810,16107184225),(1811,9150548901256321810494),(1812,1080963428250927248),(1813,1085473625417654417),(1814,702614320642777105),(1816,5755947153731319382047),(1817,8855094756801476681775),(1819,98967590600794),(1821,711654513232846881),(1822,4665271157156832025226849924014112),(1823,9150512885652569923662),(1824,1116976276981882938),(1827,7895891089862395871265),(1828,810742502202146832),(1829,1116976278793887833),(1831,510074822237886183625382887456),(1832,4612122917624525316127),(1833,963853891463290969),(1834,7121253957702868148336),(1839,614082942772966767526807322656),(1841,8486186877131357364311),(1842,7600761203479598972961),(1846,12685082790),(1847,9150548901255113785404),(1850,6789212565475876470904),(1851,869295894763380881),(1852,7121294487350735511666),(1856,4612194978517702271008),(1861,8321753115),(1865,106114483200145),(1871,124808999395466),(1872,106115020226717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x351c4cb85d51905 0xcbc14188050262 0x1cb401b839d066a 0x14dc03c80e30672) (w 0x69c0e889af0e5a 0xce419b831d006e 0xdcc4b1407981c6 0xc3452781f08e5b)) (q (w 0xf4c2f3858b103a 0x1e1471b873d19ea 0x83c67d87b71a1a 0x24743d08ccb1ab2) (w 0x67a402ccbb00c6 0x4c412c88f982d6 0x33ec39688050982 0xcd419c8337065e))) (q (q (w 0xce46a58e5e900b 0x68a4b1c0e3066e 0x2436098819f121a 0x2434071880512c5) (w 0xa0c01b80790f6e 0x278e71989cc937f 0xdcc65d80630ded 0x13c05084bb1bc6)) (q (w 0x33ec4f1816b0342 0x34344df815d13c7 0xdc14187b7121a 0xcd419c8337065e) (w 0x35520aec07901c6 0x18c33d85e510b2 0xdc67d872d1976 0x14dc03c8335065e)))) (q (q (q (w 0x258c071833902ba 0x272462d81a292c7 0x277439749bf8262 0x258c49689e3025a) (w 0x1e40ae89bf1a1a 0xcdc19780370506 0x1e607183350672 0x49c186898303fd)) (q (w 0x3994612882682bb 0x1cbe6868e270bce 0x176c033c067194d 0x26c0ae89af0e5e) (w 0x26f413d840b011a 0xce419b831d100a 0x2d9c32c80e3066a 0x1e4168803703ae))) (q (q (w 0x27342f286b082bb 0x1cbe32c8cfb1b0e 0x5743978cef1379 0xcd419c8b6705a2) (w 0xdc03c81d701c6 0x75c32c89e282bb 0x26a404d87208e5f 0x26bc0eb81270346)) (q (w 0xcd403c815d0e5e 0x343418e8037065e 0x38c19c82e7066e 0x39542f086f68e43) (w 0x684028840b058a 0x19643908587011a 0x57439789af03ae 0xdc197833500f2))))) (q (q (q (q (w 0x38c18e83370672 0x137c4f685528b0f 0x3dc56184d91bc6 0x176c0cf89a9137e) (w 0x1cbc4d785870262 0xcd403c81d702ba 0xc7419783370672 0x1e601b828301c6)) (q (w 0x57638880811049 0x3122a9c2490b29 0x2ac54540c58046 0x165609887908b0f) (w 0x395237bc11d19f1 0x1b8417247218596 0xd6603183588dc3 0x34ca397c063155d))) (q (q (w 0x21645db4791802e 0x15262a486e4900b 0x361a372c1cd1b2d 0xf043d9492d839e) (w 0x258e1998aa08f67 0x2a524dac6311369 0x16a44e5453f8a7e 0x272629d8ccc937f)) (q (w 0x265a446c37f1119 0xf245e149979a8e 0x278e0988d429397 0x6524f5c2fb1a79) (w 0x18c31241958ac6 0x173e2b285ce8c4b 0x25724f6c53b1835 0x15942e8495d85f6)))) (q (q (q (w 0x174629d86d28acb 0x35c2369c1b511ed 0x7e413348f7836a 0x27ce1058ba284cf) (w 0x29ea4fac20b1b8d 0x14ec5a049ff8a9a 0x27c62f389f09403 0x2f5a506c62f0c9d)) (q (w 0x14ec5e74a7b8672 0x2a2e0318b188a77 0x18fa54ac99f15e5 0x267c34e463f8cce) (w 0x15362a68b268d3b 0x64229ec53d11a1 0x18c18341918a86 0x9066a38240860f))) (q (q (w 0x7a03fc5df00fd 0x6c3c8401f83d6 0x14fe343853e8a87 0x2b5a3c8c4071395) (w 0x18c64e48d181f2 0x27d616489f49397 0x14ea1c3c38713fd 0x19cc31f453b835e)) (q (w 0x1fe2a2807e8c7f 0x2ea2a2c9f11049 0x49c0f940bb878e 0x11cc50949f1825a) (w 0x2d4c0168c3293ff 0x1c1429186f29427 0x2a6e1398574952f 0x268e22d89a308b9)))))) (q (q (q (q (q (w 0x3802550c2cb19fd 0x27ee4fd8205066a 0x2abe18a8c191621 0x15c6848abb1281) (w 0x2b16098819f0346 0x1f2c56bcb3d1075 0x18740e88aef8e9a 0x215403c885710a6)) (q (w 0x36343e54af380f2 0x76c2a3872a960f 0x1f2c41d8b3d0e9a 0x215c429861d1056) (w 0x23bc5774b1980f2 0x18741c48b191a1a 0x1da442b885310aa 0x162a477c07915e6))) (q (q (w 0xc744da4aef8b7e 0x20ec4d48488936b 0x1f2c42981d10e9a 0x14242cc4af380f2) (w 0x178440c884f10a2 0x2bcc33d85e70bca 0x267c14187cb00c6 0x23bc03c88010672)) (q (w 0x20ac4a680791056 0xcdc0b0459980f2 0x23be68484b882c3 0x21442f082e71abd) (w 0x253603c87cb00c6 0x1d3467d892d0f19 0x19643e5883b167a 0x352451789de95e7)))) (q (q (q (w 0x18741d183a704ea 0x1e43e5890510ae 0x25340b0872b136a 0x214c42b861d15e6) (w 0x166403c88551056 0x26d61fc8a3082c3 0x1d02579c3691a35 0x1f5a58cc7c90a52)) (q (w 0x122642389a70912 0x21ea216c2e70859 0x2dd2244c7550912 0x273a4d3c64f19ea) (w 0x215442988571352 0x2c7e19a842c963b 0x2cce1b883731995 0x34a259fc371073d))) (q (q (w 0x1da4686872b0226 0x5860b080791056 0x18743e5837113bd 0x215442988571a92) (w 0xe8c1d38275120a 0x1e44a68161066e 0x178458341618b32 0x20ac42988510c6a)) (q (w 0x90c53d494d80f2 0x26fc32a4243840a 0x26fe19c82f50606 0x26fc53d859d0f01) (w 0x124c1d38243129a 0x166414181610672 0x90e234854882c3 0x5322ccc72f1075))))) (q (q (q (q (w 0xcd40b08205114a 0x1bbe377878c929b 0x2cd442749df822e 0x29ee42b885310a2) (w 0x1f4c37d8a750f95 0x177457f4b0780c6 0x14844ff88429683 0x69c2aa85390ab2)) (q (w 0x343453d85399a1a 0x1f1c27387ca968b 0x2c1e0318b0716cb 0x33042738da91065) (w 0x31f43a640c38186 0x215c429883b0f96 0x2d1453480c38186 0x20825a2c1a7160e))) (q (q (w 0x2d9e44188690bc6 0x1f5c43987ad10d9 0xe8415f8b4516e3 0x26bc3e54b4585ce) (w 0x26be19b831d00c6 0x214442785dd19e9 0x397a5bbc85710a6 0x26bc5bb853903ba)) (q (w 0x5345a28337034e 0x1bac42349af82c2 0x34344d7885510f6 0x5340d38b45066e) (w 0x139c4fc49af82c2 0x1f1c3ea87cb0f92 0x26a40d38de0968b 0x2144593881896ef)))) (q (q (q (w 0xb9c5a2806316ee 0x2c9c2408772964f 0x7dc09a80a314d2 0x2a34087819705b2) (w 0x247451683131576 0xa5406382b3073a 0x88c2d885c112e2 0x25340b0814d135e)) (q (w 0x193c4d387aa818f 0x1bec02687408903 0x18c3ec87d30f96 0x1f2c6468740809b) (w 0xd6c03187d90faa 0x177457f884e8f57 0x318442849a78cf6 0x69c1738d0d134e))) (q (q (w 0x269c0ef80c2934f 0x35223d5c1a70f56 0x7741b883730a72 0x21da29cc7ab03b6) (w 0x1eae41b84898912 0x39b229cc5391666 0x53429c89a78446 0x31c1cc894d02c2)) (q (w 0x88c4c18798818f 0x25366a988548a73 0x265c6a385d518e9 0x348c4a882c1065e) (w 0x26be0b080c706fa 0x18242c584511949 0x31d413985c118ba 0xcbc14a82991a8e))))))) (q (q (q (q (q (q (w 0x348c4a882230582 0x31c0b0837d135e 0x1d04572871c84e7 0xdf603187d90f96) (w 0x26be42785e31031 0x214a572c5e3104d 0x2bfe711885718de 0x348c2dd82970156)) (q (w 0x25340eb85c902c2 0x2b6c3304b27834e 0x297c3e54adb9546 0x93456d87690e9a) (w 0x19ea599c5c9052e 0x2ccc04e8adb135e 0x7842e4837d034e 0x1dd42e8884886fb))) (q (q (w 0x2c9c1be88570eae 0x69c1738997129a 0x584691839b06b6 0x9cc1cc89d91a1a) (w 0x229463a437d818e 0x351c1be837106e6 0x58469189a70736 0xdf606382730732)) (q (w 0x2e41888abb13bd 0x1a4a188c35b0532 0x1bba2dec2970b7a 0x2bfc2de80a314ae) (w 0xd6c4a683110442 0x265c13e837b0b92 0x199443d4311934e 0x26a47378b1d09ce)))) (q (q (q (w 0x9f41bd8ae70622 0x76c4ec89970b92 0x348c4d3837d03be 0x9cc1ad83990736) (w 0x31e06381a702c2 0x30ac21685dd1c29 0xacc15c8389065e 0x29ec6a580c284e7)) (q (w 0xafc3d5804d809a 0xcbc1d143119a1a 0x24bc2b4891d0d56 0x1da21bec2b30572) (w 0xe6660f87071c5a 0x1eac1cc8b070185 0xe8c1bd895d023a 0xacc1be8311066e))) (q (q (w 0x38ec72f40c3857e 0x34340268a7b0132 0x244c43189ef0912 0xe9c1bd833704de) (w 0x1360618a39074a 0x332c48d8af71009 0x9cc1d183711c2a 0xacc15c804d1a1a)) (q (w 0x139c57b40c386fa 0x3524665891b100a 0x2d446ce8c0f0cf2 0xae4159837d0186) (w 0x216463a40c3809a 0x2c7c70a892f0bba 0xe9c1b9833511ae 0x1340618a39074a))))) (q (q (q (q (w 0x1360638161029a 0x226a061c0a31879 0x28e46a042738902 0xc464828d230582) (w 0xb1c1d28a471a45 0x31c02683110416 0x268c3dc404d82c2 0x117c23983d30826)) (q (w 0x31e2c785f90af6 0x2a8c45181dd0e9d 0x69c437884f0ab2 0x215c273883882c3) (w 0xacc1b88e148733 0xe6e1d383a30572 0x215a209c3731245 0x214c42888551886))) (q (q (w 0xf0c57a442d8a6e 0x8dc3c043c38762 0x224c0b0448993ce 0x16f6290884082c3) (w 0x174627c84730de1 0x1bea33cc07910a9 0x1eae15f86ef9392 0x1f243d58cf10741)) (q (w 0x1f54071852f1a46 0x334414684588f57 0x1eae3d587ca851b 0x20163e98741034e) (w 0x1bfc38e81a90f55 0x1d7413a837b05ea 0x201456283a3074e 0x6a602687d30e82)))) (q (q (q (w 0x6a43d5c0631449 0x218e2948662900b 0x228e3a78c7d1081 0x6a440285dd10d6) (w 0xda44318842900b 0x259446bc75110c7 0x21ba0d4c1a9100a 0x1f640318875114e)) (q (w 0x187450841a98352 0x6a429b831d0faa 0x228c3e841a98f56 0x235c3e9480590d6) (w 0x6a440285dd12ca 0x21bc3d687d88353 0x6a629b81a910ea 0x1c743e58be70df5))) (q (q (w 0x201610288a48f5b 0x246c68384f915ed 0xdcc15983a09147 0x17e42e889fe8567) (w 0x228c1b883a1053a 0x38c69188050566 0x173411740e38b1e 0xc8c27d84f3045f)) (q (w 0x1cac53d861d0656 0x38c21688531096 0x5842c785770af2 0xc8e29b81dd03b6) (w 0xcae4208521082d 0x1774435884f1126 0x13e430e8734882f 0xc74240842d0c96)))))) (q (q (q (q (q (w 0x105c0b083230b1e 0x7740ed87ad00c6 0x31a0b0c537034e 0xf243848217008e) (w 0x2bdc2ee898509be 0xa3c48d8d570b56 0x122415f82b90422 0x39b41b98371053a)) (q (w 0x58429b83a3074e 0x341a023c04d0352 0x18c24084f90826 0x14dc03c8d23021a) (w 0xc740d48161085a 0x11c19a8337065e 0x17742098d56818f 0xcbc19a80c71112))) (q (q (w 0x11e0d48161008e 0x214444a86eb1085 0x1222063c1a703b6 0xe8c1d3839b06e2) (w 0x225432640c7818e 0x25940638337063a 0x11e29b81a9008e 0x7740ed80e310ad)) (q (w 0x31e43788750bba 0xdc424482b90f41 0x31c1d183a706e6 0x193c725842c818f) (w 0x2dd4063831d066e 0x6a429b804710ea 0x1c444e48846808f 0x31e0d381dd10aa)))) (q (q (q (w 0x21cc43685dd1449 0x11e02387d700c6 0x38e3df807910ad 0x1d343e583691639) (w 0x436691807910ae 0x18520b0c62d0a99 0x1f643ea81a98c3a 0xc1a10bc0630ce6)) (q (w 0x1f543a9852902ca 0x331c33d862d11b2 0x1d1c6f78da2860f 0x177c191c8270f8a) (w 0xb640518217060e 0x279c1898abb186e 0xa54355839d145a 0x156c2b485c112e2))) (q (q (w 0x4341118983125e 0x85e0238a65034e 0x1f4c3a88a8b1085 0x85e10b887110ea) (w 0x26f2183ca5f0ee9 0xe9c1d2829504de 0x85c086822306fa 0x36dc4294217808e)) (q (w 0x744428896f06d3 0xe6e6918079042e 0x33ec0cf816b1a21 0x104e26087b70262) (w 0x3074245830d1979 0x33ac5c083a50b12 0x2474505845506e6 0xcbc1f380690b7e))))) (q (q (q (q (w 0xda469143a5866e 0x348c03c841312de 0xe946f1896f1136 0x104c6918a65136a) (w 0x13402382170736 0xdc4704872086d3 0x3a4c53283a3074e 0x35646db8e14874b)) (q (w 0xda474983a5065e 0x134532841312de 0xe6c6918217008e 0xcd415c879886d3) (w 0x1da449b8d448737 0x5821d2c1930286 0x1f2c429881900c6 0x32bc44f41619ba6))) (q (q (w 0x58442888950827 0x28b474f80a3074a 0xafc0d381d103b6 0x25c414a837d073a) (w 0xe6c49782170b82 0x11c02682231306 0x1edc486416186d2 0x85e33c87bc83b7)) (q (w 0x31c4eb436982c2 0xa543eb837d00c6 0x16c4439887b0b82 0x584407839b0446) (w 0x213a023c04706d2 0x1e429b87cb1b72 0xcbc60940c79a46 0x1d3430e8ad682c3)))) (q (q (q (w 0x1e43e580e310a6 0x16450543699a46 0x17ec3c6850b0b8e 0x205453b812b061a) (w 0xf9c61d8b91044e 0x62c1b8891c80b3 0x12dc02b804f00d6 0x2ba458080ad0966)) (q (w 0x2444505848d0f4e 0x1642ad85bf0c26 0x18b433d85e71032 0x200442681990c3a) (w 0x7740e880e310a6 0x1346918079021a 0x85c02380c714ca 0x76c033825880b3))) (q (q (w 0x67c0d1833700ae 0x29942608131158a 0x1ae19b83a680cf 0xda439681611a91) (w 0x31c02c8a6500f2 0x6640258679008e 0x134063805900ce 0xcd40844059808e)) (q (w 0x16ec14b4067840a 0x238447284850156 0x4c40eb89fb0c16 0x2bcc48540c78582) (w 0x1e243bd86df0d8e 0x1bfc0f0808f0da2 0x2b9c1978221176a 0x16ec63a8295052e)))))))) (q (q (q (q (q (q (q (w 0x265c0638d470baa 0x13402c82c100ce 0x2b94437404d808e 0x31e19a880480cf) (w 0x1342ea8ea118e9 0xb0406389971a8e 0xc42026c04700b2 0x31c4cb804d13b6)) (q (w 0x11c02c82c10506 0xcbc12b8c74809b 0xa544c1839b0f32 0xb046a3804d0446) (w 0x1172023c04700b2 0xec400b83b3015a 0x2c3c563404d8022 0x1f4c2ee87d080b3))) (q (q (w 0x21442ee884e81c7 0x332c2738d488213 0x2d943eb410d8f0a 0x85e0398ac483b7) (w 0xf0a12cc2cb073d 0x21b2188c3bf076a 0x1f4a19ac8730bba 0x1f521b4c7d70f5a)) (q (w 0x1f643e987d1166a 0xe6e2c78a0c86fb 0x392c44a8a290e69 0x14dc13984f91126) (w 0xa5c138840a84e7 0x12945a6875e873b 0x36403281e2873f 0x8ec11443a581ba)))) (q (q (q (w 0x1fcc59a87ee8477 0x10b60e386fc8787 0xf0e3f583c30fd9 0x1ce43988b350e69) (w 0xf0c240c3290e66 0x12de1c083c28913 0x13ce64581cb14d9 0x273227dc1c90e31)) (q (w 0x1d0449681cf19f6 0x1f641b481931546 0x11c0318677096e 0x120413943699a1a) (w 0xd8c1bc44819a1a 0x142e4b28843096f 0x12045a0854d90ea 0x34341b4837d0786))) (q (q (w 0x72438e4369808e 0x177439845778f82 0x18c1e181c90902 0x11c1b482dd0aee) (w 0xd8c3ca43699a1a 0x15e60e78b8a8903 0x9ca240c4810e65 0x73c10b42738912)) (q (w 0x1eb455181930e82 0x1f4c72085770702 0x11c03187c10fb2 0x334468184588913) (w 0x96c20f80a3052e 0x177420b886e8b57 0x105c2408874882f 0x9ce139837d0786))))) (q (q (q (q (w 0x105e39a8dc10e3d 0x13e47208e4b196a 0xda4023848904e6 0x47427981a284e7) (w 0x4946884369834e 0x11c4678aea8903 0x192c1088bc08913 0x163c473861d0c2e)) (q (w 0x16ee3f587f30fde 0x27a22e6c0991501 0x4742e686fb0562 0x1f043e983810326) (w 0xcac43545d180c6 0x174451285dd10de 0x153402382730912 0xcae023837d0786))) (q (q (w 0xe441bec3630fa9 0x185a1e1c6450c3a 0x14dc3ea8a111be6 0x198c296890e8a9b) (w 0x2dfc1b182ab06f2 0x2fac1e1854d19ca 0x136424684f509de 0x139c172812509be)) (q (w 0x3e45cb43c3808e 0x18742a8454d8636 0x1f4443583c306c6 0x14dc2dd88e710de) (w 0x84426d83d3091a 0x49426f84d90a9a 0xf0e02384e705ca 0x1bfc4c783310031)))) (q (q (q (w 0x34441ec80f907a2 0x17742d583dd10b2 0x17442af83c316ce 0x153410c84db0622) (w 0x9cc09284df09b2 0x11c19584e705ca 0x142c3e942738912 0x11c13987ed10ea)) (q (w 0xcae04d8be084e7 0x1d0a1e1c0911879 0x30c2244c7e31972 0x2640f3450b987e) (w 0xd4e09283528aa3 0x129a2ddc11d1c09 0x10b438f45d18122 0x69c47d8a3d085b))) (q (q (w 0x3fc0ec81528bf7 0x15842dd819e8c27 0x136417246158e32 0x1c7a30bc4df09ce) (w 0x68c3a1811d037a 0x191602b81a702d6 0x36233bce1d0ebd 0x1c6211dca9d0476)) (q (w 0x1c521a9c0ef06a6 0x1c6233cc16b023a 0x22322ddc0ef0b76 0x2fd43f147098652) (w 0x1c62390c7c10e86 0x17c41ca44818902 0x4dc1a745f18ab2 0x120469281fd0402)))))) (q (q (q (q (q (w 0x19ea188c4c10622 0x6e439d44818be2 0x35f42f8c6770386 0xbd417b81a7147a) (w 0x6e43b1467785c2 0x6e43b647858fbe 0x72430a47ad8fd6 0x1dfc0dc85608c2b)) (q (w 0x1dfc1b484fa8f7f 0x227420d83d086d3 0x2dc220dc3d90036 0x251a139c53704e6) (w 0x1eac3eb44fb824e 0xf1c25589888f57 0x23c5fd4815893e 0x125408784c8912b))) (q (q (w 0x27c17281db034a 0x1f541c08193185a 0x11c03188cf0f82 0x139c71e489b8a6e) (w 0x229669182e51147 0x1db240ac8151385 0x3104437813106ae 0x17943f587d11a46)) (q (w 0x348c45288a7944a 0x226c29b8013008e 0x22960f281869137 0xadc0ac83310029) (w 0x10e44a82970086 0xb9427380c31c9d 0x116460085c691af 0x236612d841f0146)))) (q (q (q (w 0x390427c84171c95 0x236440a81251c9e 0x226c12d889511ae 0x4c13980470abe) (w 0x14841b1863e882f 0x235e6e0886e9137 0x17943f587d110d6 0x11c29b8d231c36)) (q (w 0xde41c58cc49227 0x1f043ea87d90c3a 0x248e33d838b80c6 0xe040c984fb1a7d) (w 0x1f043e8877b0faa 0x242a4a6c4e700c6 0x1dfc3bd86c71b82 0x139c54c87d892bb))) (q (q (w 0x27f425b87de92cb 0x1054559496f904e 0x336c0b385190ab2 0x1cf424a83d30aaa) (w 0x25742f1896f09f6 0x253433d896509ce 0xb9429b84171226 0x235c3f5494d808e)) (q (w 0xb944b2894d11af 0x2a6443c494d808e 0x11c17284e7129a 0x15cc18e81ee929b) (w 0x1f620f7c6490c9a 0x11c49145738dd6 0x187c32749238a6e 0x1ce41aa832906be))))) (q (q (q (q (w 0x106428c841b0c22 0x25964088867082a 0x188430f8b9d0d31 0xd7c15483929313) (w 0x1c4c23886bd1312 0x21944b28459013a 0x7bc22f88110f3e 0x13ec66d81670ab2)) (q (w 0x21bc3f985e312de 0x155428e851f0a42 0x4ac023838b0ae6 0x21e20f7c9230a6e) (w 0x11c0f787ef162e 0x11c48984170622 0x175430341ef929a 0x23ac1988cbb056e))) (q (q (w 0x3212491c7cf1c82 0x1f7c198841b131e 0x106a4b2c7e90e3e 0xcc43d08827131a) (w 0x25946e088671c96 0x178c46b441b89f2 0x157c0238d8d0836 0x23b443c441b8a6e)) (q (w 0x9cc023841b0fde 0xebc4918063063a 0x3e42a68bb50432 0x137c30b84db0932) (w 0x2534188812b03de 0x9cc4898417008e 0xebe54c87f283df 0x105e0318d6f1081)))) (q (q (q (w 0x9a4109441b8f92 0x33945f586490cc2 0x10ac295861d06c6 0x18bc03185590aaa) (w 0x18c53e88408857 0x236440b452b8f92 0x21043c4852b0bc6 0x9cc20d8d230abe)) (q (w 0xaf410c82948837 0x1f2420b8d228a57 0x14b4193890e882f 0x198413484ef09ea) (w 0x10ac5f589cf0722 0x1fec30e836319ca 0x1f8c42480630f0e 0x1f244228841008e))) (q (q (w 0x29020f7c1ef04d3 0x178c3e2442b832e 0x164c62048d78fa2 0x10042028158921f) (w 0x244e3d38454880b 0x1f22491c37f1449 0x374a1c5c0630716 0x1e224a6c815024a)) (q (w 0x35cc3e0495d92ba 0x2254727496580c6 0x106c61e88a31a46 0x15c009853705ca) (w 0xe2c0f7827300ba 0x229c691441b808e 0xe2c0098537082e 0x9a220bc41b008e))))))) (q (q (q (q (q (q (w 0x105c44a88d91c9e 0x7bc2af827300ba 0x2364098881484d3 0x4c2af88cf12ca) (w 0x4942f28892882f 0x4c6918c41144a 0x9a427382e5082e 0x253220bc04704e6)) (q (w 0xb9420b889511b2 0x4c02e826909ce 0x9cc2af81ef008e 0x105e1c5867a84d3) (w 0x1f241b188a914c1 0x187a20dc7e31092 0x1934327851f06be 0xcc439c85550f2a))) (q (q (w 0xc6c18e82190032 0x17946918385062a 0x219c40888790fb2 0x105c1d78b1710de) (w 0x3d41c5853704e6 0x11c134895d01de 0x3d4077841b03de 0x7bc023838b12ba)) (q (w 0x3dc188438b84d2 0x13e417283530c2e 0x11c134838b09ce 0xc4447f41ef83de) (w 0x12c402181e684d3 0x221c44a81a3079e 0x1740b5849f0432 0x2054620805f00ae)))) (q (q (q (w 0x4c41348617172e 0x10e27382e509be 0x1a4a134cdd10e09 0x25a2188c05f00ae) (w 0x7243784353880a 0x47451e838b8396 0x1f821d7c1a70bf6 0x14840c843cf9b76)) (q (w 0x6e43f787e30fe6 0xebc30a877e8323 0x69c0c78b8b033e 0x1d744e384b6875f) (w 0x1d9c3b8875f0eea 0xf3c2738191080b 0x11c0f783af0323 0x98c0dc8c84879f))) (q (q (w 0x19dc18b42638d4e 0x8ec01f82630662 0x24432980d701b6 0x1efc40a806508fa) (w 0x4942f886a7034e 0x1fca11dc3af073e 0xd6c3f787e31b7a 0x69c2028d6d0372)) (q (w 0xf64131c5f10d4e 0x17c41e7823b01fe 0x9cc02383af073e 0x72433c423b83de) (w 0x15c32281a30386 0x2f7c3c14317834e 0x724566801d0b76 0x1ac43c486c70396))))) (q (q (q (q (w 0x63c0d380430efe 0x12543904043862e 0x1d1a1e7c7ef0fc6 0x1d3c3798acd0136) (w 0x70c0e5874b0ea6 0x3bc0b481a3079e 0x69c139804309ce 0x3442021c04703de)) (q (w 0xc5c0218215146e 0x10e11d81ef008e 0x1efc40a847d14f1 0x28dc1cf81250d4e) (w 0x10c1cf8191024a 0x7bc13980470476 0x64623e85d08087 0x19c210ac1c30da1))) (q (q (w 0x8ee02386a70586 0x10a430b82130c91 0x197c1b28367091a 0x18744e789950a2a) (w 0x98c3f984a30a42 0x59c3f7877d0fb6 0x18bc3af87e30f82 0x1efc07f8117008e)) (q (w 0x1eb411d85f1073e 0x9cc0f78043075e 0x6e42024213808e 0x11c0f783af0426) (w 0x1d0c0e086fc8427 0x68c04c823b9c06 0xc5c1b480ef02d2 0x33843df4263834e)))) (q (q (q (w 0xd960208968862f 0x95c3ef809d17f5 0xd9e6428a7d0bc6 0x29f44b9809d0ca5) (w 0xcc41b381b91902 0x3bc18d83150432 0x25946b1831701ea 0x1a9c2f887ad0586)) (q (w 0x11c1098263073e 0x9cc02181ef034e 0x1dac0dc87e88087 0x47468689f883df) (w 0x151405081a5021e 0x211c43b86d9106e 0x84e02187bd0dbe 0x1cdc686852316ad))) (q (q (w 0x24b40e988db0eaa 0x1fc41098a3d011a 0x10c36f8847008e 0x343450088768427) (w 0x250c41b810f023a 0x211c36f8213185a 0x248c3f842138086 0x21b43de85e5008e)) (q (w 0x178c3d542638086 0x13ec412804310da 0x84e021821304c6 0x179402387f11b5e) (w 0x10c29b886d0f7a 0x157c46c86de84c7 0xc5c5528824862f 0x1fc41098d7310da)))))) (q (q (q (q (q (w 0x14dc1398263008e 0x39443b942638086 0x20dc24a87d710f6 0x10c42388770426) (w 0xd9e5358354862f 0x21ec1b183698722 0xc5c09587d702ce 0x84c3b981b91ae6)) (q (w 0x211c13180470fe2 0x3461a42138086 0xc5e0068a1284c7 0x116a1d7c0ab0a15) (w 0x248400a43cf80b6 0x42c0c54405930a 0xec41d984548217 0xed41d884d6882f))) (q (q (w 0xc6c08e834e8837 0x7f40f881f51a4a 0xcfc5b944298402 0x15ac2b6860289af) (w 0xefc1d888aa89f7 0x5be0fb816f0852 0x30ea253c0a1094d 0xf9c55b8c2703ee)) (q (w 0xfe61b683f88a17 0x28aa2a2c5db1219 0x714399456d9362 0x46c4ee45bb8e1a) (w 0x18562ce8ba88bf7 0x187e016802909b5 0x19160da81ad0de5 0x2b2a324c9e10ebd)))) (q (q (q (w 0x3ac289465f81d6 0x19de3c9875e8a27 0x1f8a33dc7851031 0x1bce41d86d98372) (w 0x20643ef81cb0e01 0x1cde07585568e43 0x1d9a3b5c06311d9 0x72c39b46d98db2)) (q (w 0x3ac57c477d88ce 0x155607585548f0b 0x11a3d5c343145d 0xa8c3c9404781d6) (w 0x3ac64947bd8e02 0x1cac0e287069147 0x7243c6438b8716 0x22a66c58608914f))) (q (q (w 0x2d2236cc6d91075 0x10e43ac48d9863a 0x1f7c2f187ea8eb3 0x205c2f1884091db) (w 0x24860758a5a921b 0x28aa491c33f0dfd 0x33ec2ed494d8ade 0x205c23288428bb7)) (q (w 0x1456075851492bb 0x1da24b7c3e51185 0x17c43f2874d035a 0x3fc08c81548be3) (w 0x26261b08d90930b 0x263e3f181c30e95 0x10b61c5842d0fc9 0x1f7a4cacd4d06a9))))) (q (q (q (q (w 0x22fc3f649979c2e 0x269e1bf8be8917f 0x374a4d8c8a30f95 0x8945fb49b581d6) (w 0x20643408826937b 0x275e4968718939b 0x8961f682250b15 0x1cda4edc31d1171)) (q (w 0x12cc55f49df995e 0x3ac6e449e1895a 0x38946e6885693d3 0x27fe12d8e9e93f7) (w 0x228a506c1410305 0xac44c34a11836e 0x28960758d449427 0x28a639d81bf0de9))) (q (q (w 0x21424cbc9971031 0x1dca515c7510386 0x692517c8550372 0x180a2a8c19f0aa2) (w 0x191451446038b52 0x2afc4f08cd68c8b 0x27f64fe882493c3 0x145c07584470aad)) (q (w 0x4ac0f9451781d6 0x15622abc31b1736 0x3ac460455981d6 0x132e07584ca9183) (w 0x1322266c0eb0999 0x3ac28c44c981d6 0x131e07584c68a33 0x1122344c0eb0d11)))) (q (q (q (w 0x3ac225444981d6 0x28a60758b0a8897 0x33d251bc0eb14e9 0x3ac5454a3d81d6) (w 0x29660758a58948f 0x2e8233ac0eb0ce9 0x3ac0254a5b81d6 0x8607580208097)) (q (w 0x304252fc0eb1635 0x3ac5644a6581d6 0x29b60758b5494d7 0xd5a53ac0eb1a45) (w 0x3ac531435781d6 0x1e6075807894c7 0x2a2201bc0eb006d 0x3ac5514a7781d6))) (q (q (w 0x10e075804294f7 0x1202139c0eb04e5 0x3ac59c448181d6 0x3ae075821294fb) (w 0x21e2109c0291965 0xd0c1fb4a818d02 0x2f2c1d886148687 0x14a629487848c2b)) (q (w 0x2c2456382f90f01 0x144a3c0c3391c42 0x9ac0ca4785882a 0x142a544c5f90bee) (w 0x244423b8091174a 0xa418b4a8b9416 0xd0e1a18404862f 0x17e254cc3d30895))))))))) (q (q (q (q (q (q (q (q (w 0x2112551c66f0cce 0xbfc4ad4aa58a46 0x612559cae31bea 0x14844224ab780ca) (w 0x3dc02b86c6957f 0x1892562c1a3033e 0x13dc35e4625863a 0x1dac3ea4ac989e2)) (q (w 0x196c2c68aa28ed7 0x228e29088a29547 0x12a3c0c4870f01 0x2b5e14e8acb8f32) (w 0xa9c5654adb863a 0x2b6c1c842a7853a 0x24a2565c393134e 0xe54135822b05d2))) (q (q (w 0xa942fa82890726 0x155c0958c5e9253 0x203405c82950d8e 0xccc67b865695b7) (w 0x2ba615a8c9e95cb 0x2232575cce510f1 0x24422d4af5838a 0x91413f8d5895f3)) (q (w 0x12bc32b8333067e 0x1e0213fc4d909b6 0x154c36383a50686 0x4c409281330256) (w 0x21845d283d104fe 0x16a42d38609101a 0xbe4491427f8c16 0xccc572865711c6)))) (q (q (q (w 0x154c4718c228687 0x356419983430a0e 0x9fc22085d901b2 0x182c2d485a70c12) (w 0x176616f8bb484ff 0x1fba4c9c12b1325 0x214c3338079054a 0xfc462a8a2695ff)) (q (w 0x88c613812b1326 0x2740478adb0d8e 0x289e40688610c3e 0x9146ac827101b1) (w 0x13644688333067e 0x20343638c270256 0xd0c208865a848b 0x14c6ac80d90666))) (q (q (w 0xa64674824504aa 0x14e5138ddd052e 0x78e06c806f03c5 0xb9c68b833f1be9) (w 0x19cc1538aa2848b 0x37d44388473101a 0x2caa153c853067e 0x2f439b842f046a)) (q (w 0x11cc0db85f70bf2 0x382c153870e846b 0x48412d8c36854f 0x88c4b88a2d0626) (w 0x2034411808b0096 0x21e21a1ce0b0ce6 0x289e42984118a42 0x144a551cae513cd))))) (q (q (q (q (w 0x21e463485cb0d8a 0x16343c2845908be 0x21c4337885f0cb6 0x124222833f1bea) (w 0x211465186c7144e 0x13841538e0b0986 0x214c2728bd91a2e 0x206a024c4df0982)) (q (w 0x1fbc3a98a691542 0x21840d381b9035e 0x12a261c33f10a6 0x124c03c8bad0d56) (w 0x269c56b45cb83be 0x2bac3ea47858726 0x20343cc829d1037 0x214c2e587ef067e))) (q (q (w 0x289e43086670ce6 0x14174846b1511 0x262c49488b9045a 0x1e1451387bb15fe) (w 0x19bc3cb885f101a 0x130c19f8df510e2 0x19cc42985cb0fde 0xd0a002c8610cce)) (q (w 0xa9c002807b0092 0x18c431b877109be 0x214c27084e909ca 0x345c19f84c11c16) (w 0x10bc2fb404997b2 0x1acc116c46b0e6e 0x1404380830d22 0x19bc3cb880b10be)))) (q (q (q (w 0x37d44388aff01c2 0x1eec03c87ef0372 0x199c19f8117145a 0x1f411a400590a6) (w 0x1eec57f80050e1e 0x21c40248117145a 0x1384705833f1bea 0x13945ec8d1709d2)) (q (w 0x217c26086370c62 0x214c33786671016 0xef2002c77109be 0x4dc27e86cb045a) (w 0x14337880b10be 0x199c03c87ef0372 0x12631d88530ee2 0x3112041c1330eb5))) (q (q (w 0xc7c19281fb04d6 0x22e44d386bb063a 0x1e5c405885f045a 0x199c03c87ef0cde) (w 0x137c024873510a6 0x199c03c87ef0372 0x208a024c8530ee2 0x13e4232873515aa)) (q (w 0x12429b887714fa 0x20d426f866f0ce6 0x1e43f781b9000a 0x12642987710cce) (w 0x6e43398deb10ed 0x1dc433380790fde 0xef2116c85301c3 0x169c36584af1b6a)))))) (q (q (q (q (q (w 0x23d427e865709b2 0x137c09b833f024a 0x169c4c842358c76 0x2cdc153c65b0cae) (w 0x19cc40688610846 0x199c03c87ef0372 0x112a1a1c4d910a6 0xdac43c43bd8116)) (q (w 0xe541c9832506d7 0x19cc333879710be 0x6e41a186bd085f 0x1dc433380790fde) (w 0x8d439a84df10a6 0x20d40248871045a 0x203442f880b000a 0x6e46fb434390c2))) (q (q (w 0x214c33380790fde 0x356416483a48987 0x3454313847d0122 0x1af421182a707a2) (w 0x217c4068861085e 0x1e43f781b91016 0x121c42987710cce 0x169c32b8df50e6a)) (q (w 0x10bc6d642a78cb6 0x1f447b8139017a 0x196c2a982a70e1e 0x4cc09586c70986) (w 0x1e43f781b90686 0x137c42987710cce 0x21c411682350e6a 0x202c00288350092)))) (q (q (q (w 0x126430880d10be 0x8b6230851f0e6d 0x1dc442981b91035 0xb6437f81e0846b) (w 0x1d4c3048c970192 0x35644f782b304fa 0x21e418183a70faa 0xce458489510582)) (q (w 0x1dc426f82350fde 0x1240258005106a 0x223c3f742358ce6 0x1cd40928319066e) (w 0x21dc11184f90c82 0x214c33382350a6e 0x12c00288350ee2 0xc5211ac6730092))) (q (q (w 0xa9e18c8a2d0d3a 0x214c33380790096 0x14a19bc3390ce6 0x117c239870f18d6) (w 0x1e4025866f0bf2 0x163433988530cce 0x2a8a029c7ef1696 0x14c1a1ce0b0446)) (q (w 0x214c33380790096 0x14e3f783390ce6 0x1aac24981a7146d 0x2034430879918d6) (w 0x214c33380790096 0x108e3f783390ce6 0xc0c5ca88c118d5 0x199c3f780790096))))) (q (q (q (q (w 0x141c39a88530ce6 0x2f4c26f84231c16 0x382c28185ad0caa 0xce42f584df0846) (w 0xce40bc44238fde 0x10bc6388798885f 0x199c03c804b101a 0x4ac19c867310a6)) (q (w 0xa740294337866e 0x17ac19b8303172a 0x12c1a187ef1612 0x19cc429866700f2) (w 0x108a029c7ef0672 0x12c19c8053100a 0x214c33387ef00f2 0x11c3f740538ce6))) (q (q (w 0x14e02983378cce 0x4c40f0847f04fd 0x2c2418a86ff174a 0x3564181837115ce) (w 0xe9c430829104de 0x39b440687991c16 0x21c41608b95155a 0x199c03c804b00a6)) (q (w 0xcdc19c867310a6 0x22540f8427f8fde 0x1bfc5da813103c2 0xe9c1b88ae7062a) (w 0x1cda1a1c2210582 0x1824552842388be 0x3564159827d0ea6 0x69c736827f0686)))) (q (q (q (w 0x2e543cc83a71c16 0xb0419b8339155a 0x1e4025805310e2 0x19cc333880d0fde) (w 0x4c4557405390a6 0x27ca13fc7990156 0x136426e84ff08a2 0xc5417088d11622)) (q (w 0x382c14b82191ab2 0x61219bc80d0f32 0x2a9432b87530c86 0x156439b84df0a36) (w 0x28c02786e703ca 0x4ac0f88b23112a 0x1dc40dc8337024a 0xe24429866704fe))) (q (q (w 0x20343cc8e0b00a6 0x8d213fc2970442 0xf54278842702ee 0x29dc22585590e6e) (w 0x202c42f81250e6a 0x214c33786670f2e 0x5de705886b00a6 0xbe432b84df0dd1)) (q (w 0x1b9c4118177062a 0x28c3b8870f0d4e 0x199c0f88c8f112a 0x1e64029838910a6) (w 0x1ec1108219101a 0x176413f82e3052e 0x20343cc8e0b04fe 0x176412d81f082ef))))))) (q (q (q (q (q (q (w 0x88440687991c16 0x325c43c423582ee 0x1364442818b0ea6 0x3b416c88db0ee2) (w 0x4ac5da88d101ea 0x95430487d503e2 0x356454d827104de 0x8840bb8291046a)) (q (w 0x1e6470588610432 0x4ac3634177901a 0x2e418c8abb046b 0x1e6470581770532) (w 0x4e42ac4177901a 0x1b9c1588a13017a 0x1ec04780a30e1e 0x34ec02988530cce))) (q (q (w 0xe7c099812b0d8e 0x1cd442980530712 0x382c0988771024a 0x5dc438880d0f32) (w 0xb8417c8cd2817b 0x2f418a831902ee 0x4e6009880d0f32 0x7c416f817702f1)) (q (w 0x1e6418a82210272 0x2f605e8319101a 0x1b1c0b589cb0ea5 0x382c46d87d514de) (w 0xc645168221051e 0x4e614e805310a6 0x4b470585910d8d 0x2f409c8131024e)))) (q (q (q (w 0x5de12d89708273 0x8d213fc4d30cb5 0x17042c542358266 0x30dc01882130523) (w 0x1f5457580528427 0x4e43b881b9053a 0x2f605e885300a6 0x1cda09ccc550b59)) (q (w 0x4440044337957e 0x446333876a8013 0xcfc39a81c9063a 0x21e40298853017a) (w 0xf5611f8804817b 0x1dc41cf8bf30e69 0x199c5168c9b024a 0xb9c029838910a6))) (q (q (w 0x88c14a829d10ee 0x261a217c0bd0a6e 0x4c40928771073e 0x14c1c488530cce) (w 0x1c3c0e5839488a3 0x8fc1798d59056a 0x10bc18e84510636 0x19cc3338295053a)) (q (w 0x88c173805310a6 0xdb2217c0bd0a6e 0xc6421784c38b82 0x13f605e85370446) (w 0x10bc27e82571ab1 0x88c18c831b05e6 0x2fca217c0bd0a6e 0x1dc439a839f053a))))) (q (q (q (q (w 0x8d409881250172 0xb9c43b8223085e 0x214c33380bd0a6e 0x363a05ec0530712) (w 0x21e2217c33319ee 0x13dc02444fd9b16 0xf4457f84a30ab2 0x1562251c47710e2)) (q (w 0x297c43c459188be 0x4c09a45cb8ea6 0x47439a46418016 0x6e40e487710c87) (w 0x214a365c05310a6 0x20d468b80530b96 0x172e3b88131023a 0x214c22f84a70dcd))) (q (q (w 0x199c2e5892d0ab2 0x4b436386cb10a6 0x47441a8d17024e 0x182a2e5c7710262) (w 0x1b2c42986670b22 0x110421f818c8eb7 0x10fe28783d1028a 0x35ac03d84571045)) (q (w 0x16242da82111316 0x2c0c21f84010b06 0xc1452f875316b6 0x37d443c83030c4e) (w 0xb3c6ac83331b1e 0x16743ad829d0592 0x214c337880d10c2 0x382c05e87bb00a6)))) (q (q (q (w 0x63c41a800505ce 0x124426344018b96 0x1b0c35d86950752 0x197443f4087810e) (w 0x99c0fd82330bea 0x217c04386d70dba 0x18c433787971016 0x11bc2aa810f098a)) (q (w 0x63c002855908d6 0xe5417488530b96 0x2f43dd8aff0726 0x199c02986cb0ce6) (w 0x17d4633887e810f 0x1a7c0ca81fb0db6 0x262c143822b04c2 0xe541c982e9010e))) (q (q (w 0x15642aa846f08d6 0x199c3cb880b10be 0x14c429866f0ce6 0x63c00286310d96) (w 0x2f43dd8aff0b96 0x20d44ce840110e2 0x11f423d84a2810f 0x7ee406886108be)) (q (w 0x63c36588530cce 0x208c04381250e6a 0x172c05e87bb0116 0x13dc278804884cf) (w 0xea605e87bb10a6 0x1742200c6670ab1 0x208c043823504ce 0x172c05e87bb0116)))))) (q (q (q (q (q (w 0xf9c0fd845a84cf 0x1eec42986670122 0x1cd411a818f017a 0x172c3658087024a) (w 0x10fe27886a283f7 0x1cdc21384f909ee 0x19bc33384490ab2 0x10fe27c843e8883)) (q (w 0x114409d82ed17dd 0x1e5c31c83290f2a 0x10fc05e87bb00a6 0x43c220846308c2) (w 0x208c36582670ce6 0x49439a857103f6 0x202c42980870982 0x1474422413b90be))) (q (q (w 0x155409d86bb05db 0x11042318461087e 0x217c2b881fb1046 0x130442986671016) (w 0x99c04381250e6a 0x1044422413b8d96 0x7ee42986670aaa 0x35dc33142678d96)) (q (w 0x195c34c861b10f2 0x217c18e831f071a 0x137c33387971016 0xa7c150885309ee) (w 0x1cd413383a900a6 0x172c0c78087024a 0x4ec29b80bd0f76 0x182c2a983a48277)))) (q (q (q (w 0x117c23088230122 0xc7e029838910a6 0xc7c39b851f1089 0x4cc11a88530cce) (w 0x2bfc438829d0d96 0x49439a82670752 0x1eec2e5818f010e 0xdac5644235817a)) (q (w 0xa8409d8391046a 0x49439a82670752 0x1e5c405885f010e 0x14c42986730cce) (w 0x63c36580bd0f76 0xbb435e40878b96 0xea42ac855508e2 0x214c40581250e6a))) (q (q (w 0x8ac1748699031e 0x9843cb88f71316 0x1b4c33782a31116 0x1f442f866700a6) (w 0x2f43dd80870e1e 0x4ee33985cb0d96 0x1b9c11ac3df0a1d 0x15642c484b5026e)) (q (w 0x16746fa8d8f065a 0x382c1738631000a 0x63c429813b106a 0x1a5c3578211063a) (w 0x1f44c5822b05d2 0xa8c445826111ee 0x1b4c339866f0d96 0x14c2e580870e1e))))) (q (q (q (q (w 0x1e5c33380bd0f76 0xea400f413b90be 0x214c42f8a3708e6 0x1b4c174888b031e) (w 0x19bc151898b0456 0x1f4333805311ee 0x2f43dd80870e1e 0x7e33985cb0d96)) (q (w 0xeec23680490ab1 0x7c438813b0772 0x63c043870f0546 0x214c33386cb0b96) (w 0x7e05e87bb00a6 0x18fa024c40110a5 0xf9c16a40879aee 0x7c05e84db09b2))) (q (q (w 0x7ec002883509be 0x78e0f180dc8277 0x187c1f885a70c15 0xcfc6ac802703c6) (w 0x136c24783190666 0x14dc243801f0712 0x1eec151870f053a 0x1441a8053017a)) (q (w 0x9e0fd84df0276 0xea439a833f0bdd 0x2f429b8487004e 0x1441a84df003e) (w 0x2acc070402783f6 0x2f43dd885309b2 0x1441a84df003e 0x1a641be808681c3)))) (q (q (q (w 0x202c42f8d5905c6 0x21e02988530f2e 0x9c070829d1641 0xcec12541e383f6) (w 0x21e2115c21f0b42 0x13d414f82a1010e 0x21dc27c87350456 0xa8c387885314ce)) (q (w 0xa7402980bd0f76 0x78c01381fb01c2 0x136c1e983bc804f 0x20d426f801f0cde) (w 0x1dc405e87bb000a 0x7ec09d882308be 0x91441a4005804e 0x14bc680402789be))) (q (q (w 0x18f439a81cd0ea6 0x2b14559887709f2 0x214c01386a909b2 0x137c002801f00a6) (w 0x136c16a84d8804f 0x2f401380879c16 0x9e43c84df003e 0x386581827914cd)) (q (w 0x121c4b18d590b22 0x7c42986670b3a 0x9c024413b804e 0x73c52f87528093) (w 0x2b141f380490dce 0xb9c35484db09b2 0x7c02988530276 0x21c43c8027000a)))))))) (q (q (q (q (q (q (w 0xa02024c01f017a 0x44402940878b26 0x12fc52286548223 0x4c16f831d17a6) (w 0x288450482810222 0x203443087a7010e 0x13fc002801f017a 0x21e29b80491c16)) (q (w 0x44600685931385 0x316c0d2815f06d1 0x19cc33387d506c6 0x382c043811100a6) (w 0x21e405e801f000a 0x2e9427e88e0810f 0x14c40688610b3a 0x211209dc0870092))) (q (q (w 0x21dc02988531136 0x4ee43c87d50276 0xb240f1c5d511e1 0x29342c4821f1ab2) (w 0x35620fdc2e70b3a 0x7ec6d38d610592 0x363a0fdc2e70b3a 0x299c0708bd3136e)) (q (w 0x258c3db81fb0b22 0x21c09d82e70b3a 0x199c00280270092 0x2f4029838910a6) (w 0x8cc0ca4005803e 0x1f541b18878804f 0x14c33389a700a6 0x2f43dd800510e2)))) (q (q (q (w 0x100c5788318800b 0x141c19f84db0cb6 0x5a465486c68093 0x1d4c3878a851b7e) (w 0x70c0e587710e6a 0x14043c1b90392 0x164298053003e 0x7e0cf81690d8d)) (q (w 0x14e049808d0d8d 0x357a049c5e11abd 0x24b436340bd800a 0x1c3c04381150236) (w 0x72c3b887350ea6 0x21e0dc81c90386 0x24b438781c70c85 0x46c08a86c68277))) (q (q (w 0x4ec09686c6832b 0x2a9c715413b824e 0x17843dd41fb85a2 0x2eb443b8297144a) (w 0x1a2c0494233800a 0x91600280630127 0x8cc15f80930f75 0x1f5403181fb10e2)) (q (w 0x2340d0805d00a2 0x70439a870f032a 0x1409d8753037a 0x24e04387ef034e) (w 0x31ac06a8147074d 0x356209dc70f0fde 0x41406a8e770596 0x21c209fc13f0282))))) (q (q (q (q (w 0x5063f782d1048a 0x35401f81470c51 0x1f5409d87bb0282 0x1fbc430806500ae) (w 0x356209dc70f0e6a 0x32fc41141418682 0x5061a38140828f 0x3bc09d81210d8d)) (q (w 0xe9a09dc7530e6a 0x8ce03781fb8282 0x1eec438868b006d 0x1d4c11982bf05a2) (w 0x35641658df8806f 0x4fc0c1837306e2 0x2e4a01bc753006e 0x3041658d59020a))) (q (q (w 0x283473b40c183f6 0xdc060806f06e6 0x1cd438787530276 0x1dc40d981b7035e) (w 0x21c3f781a70126 0x21c423b8146806f 0x18c2038b5b07a2 0xfc3ea815b01be)) (q (w 0x41c0828d590596 0x504002880d10c2 0xfc73c40939006 0x50404981530306) (w 0x9646ac40939006 0x50408281810183 0x32c59f8d588277 0x24c09d8153007e)))) (q (q (q (w 0x1c3c3a988030282 0x67c3b881b7035e 0xdc04387ef034e 0xfc6078d588127) (w 0x30201fc14102a6 0x50401f817d020a 0x6bc38787531d26 0x21c3f781a7036e)) (q (w 0x21e201fc093006e 0x208c2f380051242 0x29405380630f76 0x15c0b486c70faa) (w 0x257c6af40c18346 0x179c00282c5175a 0x21c2065c0630f76 0x32c0a08e2b197e))) (q (q (w 0x26c41187d500c6 0x1d4c0e0870f0b9a 0xfc3b881a30182 0x1fbc0d380050126) (w 0x68a01fc037010e 0x1d4c0cf816900a6 0x71c0de87710e1e 0xdc01f87350366)) (q (w 0x33c0c64037834e 0x14e2f38d5e807f 0x1a0a043cb4b008d 0x4c67040938122) (w 0x6140a580de8183 0xdc42940cb80e2 0x4ee1988d58806f 0x11209fc37f14c5)))))) (q (q (q (q (q (w 0x7540cf4045881e 0x4fe2f0813e8283 0x37140a3c0a303e9 0x6be234844a8303) (w 0x1fc20d9c1330efd 0x22643a141fb8086 0x91603187c08467 0x1462125c2230b15)) (q (w 0x117c5354259882a 0x1fbc274873c84c3 0xa7e1e9854a84cf 0x12a150c20517a5) (w 0x3c44842cb8512 0xb566768015802a 0x1e9c1e88b030f65 0x16a43da42ed88f2))) (q (q (w 0x1674596431f8cb6 0x9ac1328d0a865b 0xd0608984c884cb 0x1fe21a3c0ef0efd) (w 0x335c24d436b8836 0x5c00d801c871b 0xea60b38518874b 0x1d321dcc6371abd)) (q (w 0x24243f287cb13ca 0x10064848d5e8777 0x101e006812d172d 0x10fe56e83ff0b05) (w 0xe52220c2570ae9 0x95c6ec444991a6 0x86405c80ae88a3 0xec06e40af9336)))) (q (q (q (w 0x1ac1724461812a 0x20dc33e804680d7 0xb4441c83a70672 0x1aa231c1a705ca) (w 0x6f40258727057e 0x1d243e3806300f2 0x69c41c867f0dc2 0xb9441584631066)) (q (w 0x69c3728d7480d7 0x7043a481b70eca 0x1ac4158e470e06 0x23fc02b8dbe88c7) (w 0x6dc3b2893908c6 0x391c38181c10e92 0x118e0d3806b1056 0x8c48f817d16a1))) (q (q (w 0x118c08d81410346 0x6dc3f087490eca 0x20ac0e581c11c8e 0x8e0358703034e) (w 0xf601e81211201 0x612035c5a10c15 0x24242aa417d81fe 0x118e17d8bda836f)) (q (w 0x262a23dc4730e6d 0x8c459744918bc2 0x126e2f28d5e8463 0x128e27084e50d79) (w 0x1562262c68114f5 0x178c6af44c79212 0x11b423886b289c3 0x139671483a088db))))) (q (w 0xb5a27ecc5d12e1 0x152e05c829b011e 0x3412252c4a50fc9 0x154e0558a7900ba) (w 0x338c2a988db0185 0x154e10280ab0666 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,974962),(4,1012654900665982928595003195398),(7,1026919682631073927),(10,68915929865478614002499726),(12,1026919682631073939),(14,657604719695413264),(15,48362899556348220757033074),(16,807172572689278726433099333704),(17,14362001441),(19,297137347494716231541116469282),(27,933921),(28,131955422773392),(30,761196308224704647),(31,544756790596415182150296567953),(33,9150620962150102802529),(34,977373488317800582),(35,16644579456),(36,9187559539076192477334),(37,11677450286),(38,932352336927637648),(41,576525628791570479),(44,1035929081311797422),(49,516155),(51,126457662636143),(52,9150666051479267893455),(53,1085494517749383337),(57,118209916428351),(60,106111462809647),(63,2596428234849489828523950397972497),(65,118761685901447),(67,127557845917824),(73,62871780292669494613074056),(87,510089633350415215916007686278),(89,927837191354318991),(90,1026919683100868776),(92,96768768655499),(93,117112015798416),(94,70376395489342),(96,873795096478441611),(97,1035945575932354699),(98,114910240563337),(99,12953444521),(101,36558171682014199202284711022618157201),(112,1121528813870252205),(113,131956831281210),(114,282280554316432100968563556392),(117,9150620973145621790817),(125,1116971880411979792),(132,131956831281248),(133,4462655056206179551408873255616652),(134,9150548929847785488473),(136,8486470661087654232211),(156,8855486620552029077654),(157,833260500339073138),(158,127007620407462),(159,64878769872943),(160,869282149592932502),(161,86869539741726),(163,62569069307998209462886534),(166,131954348769326),(174,9150512881256066572303),(176,106115020095645),(177,9187347842403298279580),(182,10604478619),(183,614090803557986034703689400454),(187,127005338222731),(188,1121528264047132852),(189,7896134288640320413774),(190,66496823744058005826723980),(192,512565815771121345115649622159),(200,132505043869835),(201,10603716638),(202,716156463526002802),(204,132504104452159),(212,4612231018861204095026),(215,4169459600052776476686),(217,7932964725846489251904),(219,864744460943818784),(237,136353803870266),(241,1121528813869990061),(244,2089335797133173826439968242941962),(246,34458075442046894512341010),(247,1031429878388105249),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(253,74961887183145719550451776),(254,873791246241448070),(255,873793445264703622),(256,873797843311214726),(263,107214464712872),(265,69822624225685985853366410),(266,47153494035810483368894497),(267,118208238706751),(274,1040455773166362759),(276,1035923583082487942),(277,8892371071810292359313),(278,4722803382066581446688),(279,93546701936190281051610632972559879971672774001623074),(280,2271889873848535090615370587144226),(281,475416127804754978517230813215),(282,69823472933559707167678616),(285,864776900026572833),(288,9187564043773922443440),(289,4169428079254035374094),(290,12885426239),(293,127008761233583),(297,247603725590029681966163705866),(300,111606537797658),(302,95669055742090),(304,941318849084194848),(305,118211392749703),(306,59927343505434),(307,58032018419727899583578137),(308,927820694585819217),(310,1026919682966642856),(313,9150666050923337351265),(319,9187523502031762817175),(320,8486439136440018452626),(326,71335109796399563205386415),(328,127006881964198),(335,7342335614476781608985),(336,16443449513),(339,1121528260960051350),(345,869295894897729693),(357,6419962367698016714766),(362,72846193220876314833387662),(366,8855301930079440609313),(368,12081062034),(370,14362869846),(371,16644751479),(374,616566986052641299475461693634),(375,1427417853830152749183847250940367220729512002),(376,75264672256576809394880656),(387,5829729606635320852509),(388,4624867290104531573915252033724550),(392,8486466158036507517062),(395,14429577351),(399,9187564043775399035049),(401,113260167282738),(405,932333094467477649),(406,136905372786883),(410,1117024664419237999),(411,4722929495501739524128),(416,4353827965996921774105),(417,40047354571464448667590310579706085543),(419,7084247865269100265536),(420,1121502421430018193),(421,1040449725517127827),(422,1121523315305160857),(424,123616834470152191827386402),(425,569517102945257196904988704902),(426,32989308665882),(427,309520676490623888115099762719),(428,32438948806682),(430,4722659249284574347289),(434,69521130730605173451858054),(435,675572933414297626),(436,371420699810197736351775064090),(437,14497112150),(438,127008761127081),(443,12886450332),(444,563013731606028348),(446,68727127679037),(449,72845492303137862524829848),(450,1117025214175502509),(451,576525628791447583),(453,83572547919905),(454,8486475167988299972808),(459,116009685147786),(460,117656066662489),(461,4722911480553876947000),(462,3570137421548684402711922130141318),(463,864778000075071521),(466,107212048482320),(468,409872651033993247),(471,7637740263871517638790),(476,576521232355876926),(477,7084252338627056959520),(478,4058644027621698297887),(481,1035945575932108939),(486,72543556027690973073178768),(487,936862535571259531),(490,11879702697),(492,118211795427475),(493,12027736550504451858438),(497,1121523315238314134),(503,963883583378350214),(504,1035941177416278150),(505,69521130771167260737863874),(507,1121515068766748853),(508,15503999145),(510,65289410570967669760229521),(512,105561036013630),(514,68915892971990466314748043),(515,11141374087),(516,136903225057464),(517,435805674616520401644369838214),(520,62678673104987),(521,594273483849931492666951073823),(523,13960339651),(525,14497276099),(528,113263389532298),(529,941322697374924832),(530,114363101986891),(532,74960559017586157566378118),(533,7158124919055453446282),(534,105563317993505),(535,1121528813870031014),(539,62871706699349633019265160),(543,70126220951341723503149250),(544,1026919682832425128),(548,21270102383928393440998323840176488480),(549,495439944778039310),(550,62871780364736984255660168),(552,96218878451854),(553,716157012677836886),(560,62870636662092568835793031),(561,136904768463029),(566,117269494288329120636485649),(572,1121528814205788361),(573,4722875442960026304529),(576,2596440617272418632826203694104608),(579,136905372663977),(580,58034195243620487066550298),(583,1035937327380496551),(584,4169180359281546092558),(585,136902151209120),(589,576525630402183215),(590,117661972979858),(591,14228807826),(592,14363025554),(593,123314123386405015691821122),(594,864774695634083871),(595,114363102126219),(596,1121523315238174873),(603,4612208489316584267835),(604,8523269561547263983754),(605,465519862336850895076083253388),(607,873799493921005706),(609,127006009548969),(610,563003285641101341),(611,864744460675317792),(612,531473140380483606),(613,531473140380385302),(614,531472590289027094),(619,75263602232840987239194760),(624,576525630402322494),(626,72542670466868099532832912),(633,58034896418080613427060769),(637,16175112400),(638,1040455770481967239),(644,75264524642111066270613657),(645,69823436044572409723961478),(648,9150553451042148909206),(649,50583642456138),(650,50583642456090),(651,316946201327634387832225923098),(652,50033282596890),(660,562999986166915101),(661,132502896591017),(667,16644882551),(668,127005942481071),(669,4722803382066648178717),(670,614080524921291509471438888992),(671,544988886527975456),(672,4612122917624390877215),(673,13087531094),(674,69823398966410836710670470),(675,4243161012903637934105),(676,463918595744325646),(677,594269253753459172555980325003),(678,14161330326),(679,136353267245134),(680,58034896418086111723847830),(681,75264229489690740673339551),(682,576514084792107040),(683,64986920942723869862838410),(684,576514084523606048),(686,96218408804491),(687,1884387),(688,711649014735487006),(690,37480722217142522764345388),(694,75264487744119320163844296),(695,16711983320),(697,436899197540057120),(698,1026919682631098536),(699,864774697848881185),(700,716158662750658705),(704,15235342503),(707,932341339932188702),(714,118209446666303),(715,4722803379867624931353),(716,563002733939277853),(717,13282196222757367775272),(719,136904701452441),(725,1080990368299081867),(726,1080992019110232232),(727,1117020816129196200),(728,9150666051479267508390),(733,8855121781696299016225),(734,1035896640617848925),(742,788217356233130129),(743,33853944681719847509622818),(744,114363102011531),(748,118209849499795),(749,968361891486474385),(756,914318695957930123),(760,105563720744993),(761,8855401009271242760281),(765,932333094467477639),(769,1121528814205796521),(777,55616380669045303061651592),(778,75264524642109967430238414),(779,7748497284557959864409),(783,118761685377159),(785,1026942225639629000),(786,8855270357049803235376),(789,16443408564),(799,37783396511001936975593504),(800,963857191877664907),(802,711654512695713825),(804,475416732267655761036686114833),(809,72845418363038630533013646),(812,87971601719431),(815,414381199000559647),(821,1121528813870399654),(824,96768768483467),(826,5050916748228279694518374927654944),(827,475416732267583703443721945118),(828,5866762756404336099352),(829,927847086958428193),(836,2454451369739769685316055043801120),(840,14351864145614343323654),(841,8486466158039661658246),(844,15089887040847405711394),(845,4353949569234779168818),(846,9187559539074112315559),(848,14499591248083033849922),(850,788217906391629963),(851,105563720646689),(853,8523422688884410425519),(854,1085463728873529489),(856,1035908187906162790),(857,14315123807345938333762),(858,3187015),(859,14647165200672710262850),(860,134704671678643),(862,15052993570294320398402),(863,113813211979918),(864,14462706763836066160646),(866,30226244894692669982834698),(868,9187564043225576104141),(871,1080944184179867760),(872,702641815480746012),(873,4722659249833927499793),(876,105563720204321),(879,1116972981198831736),(881,114363102503110),(884,4722803380417313628177),(885,563003285842886688),(886,517964540790104090),(887,43525941701105167991521312),(889,105559156334623),(891,87421308977176),(892,7342335619424651501590),(895,118209849475225),(900,38690090632493787752112145),(908,684627416971264024),(909,128104850071694),(912,927847086018904097),(918,1085473624679514269),(919,562999985160208413),(923,576514084792041504),(926,517963990832963654),(927,11745280135),(940,132505983885488),(955,972895730972352647),(957,80273610948666),(958,4722803382616337162257),(959,864771402066083904),(960,1121528812863496366),(961,927821796849270862),(964,80273610948698),(966,80273610948704),(967,69823878766430176404488331),(968,16711819465),(969,4612122903329330561056),(974,124805241299082),(976,98967590600828),(977,11677458478),(979,8892357580805304344770),(980,1085485721589465289),(981,1121502422235340957),(982,8486367051903113371681),(983,10469744698),(984,7158165459148681134218),(987,15503450247),(988,927820695659610193),(990,4178532942866069179476275097886752),(991,58034269170230913495998497),(1019,932333094467510411),(1026,12349464745),(1034,8486470661086043586694),(1037,62676525252640),(1038,927840490828922958),(1044,963853889651286074),(1046,7895909108658951888924),(1047,12685058214),(1073,72540272106374352739983389),(1086,783705507583754289),(1088,864786795631353905),(1089,126457662546031),(1090,1026942225639678146),(1091,113813011112078),(1092,131956831797359),(1093,33247747651866065744683025),(1094,4722659247634904252433),(1097,1117019161626460249),(1099,136354006221005),(1102,8412692696941886718105),(1103,4722803380417380745247),(1104,436897547735801887),(1105,38690238350585757914365969),(1106,4462605538603796479458634070392976),(1107,5387070839943407607833),(1108,72846488431801645016768544),(1109,74962256293719262832951494),(1110,1116976276646084640),(1111,8523422700980246069390),(1112,68916778559838786648817806),(1113,8412670175645416308881),(1114,68916594069877852527411339),(1115,968391031765778567),(1117,1080949679992873053),(1118,720663362090983566),(1119,8855301932278463569979),(1121,8412683683694915035271),(1122,136354878636151),(1123,1040445877024710791),(1124,12416393279),(1125,38688024583653881232490513),(1126,119310837670039),(1127,12886327359),(1128,14161477779),(1130,127005942292615),(1131,126457662529594),(1132,75263601840979986606424121),(1133,118208171557006),(1134,576949579437753854169768378502),(1135,8486479672687237652682),(1136,132506722082992),(1137,109962371203209),(1138,118211527385238),(1139,36574359983911165934223398),(1140,7895638857495125418006),(1141,72846267160992591470190726),(1142,1035941176878686272),(1143,8523269561547331199114),(1144,1121528814205984944),(1145,127558852821167),(1148,720663362091008139),(1149,87971601793177),(1150,932341340871843994),(1151,963850593868234838),(1153,4722659249834732945440),(1154,132504104542368),(1155,4722803382616404000799),(1156,1572993),(1157,80273610948732),(1158,126457662529626),(1159,1035943924450115718),(1160,1040449725382910154),(1161,72846193301955953345216706),(1162,5866722219609308217422),(1163,5866722219609308266574),(1164,716150962276384814),(1165,1116991675178483829),(1166,124806650757288),(1169,136903627522201),(1170,127005539819670),(1171,1121530462063755417),(1173,136353804116064),(1174,87421711687819),(1175,9150666051479267565736),(1176,932341891634380959),(1177,136353804116026),(1178,1117010365936230430),(1179,1080977170870689822),(1180,720663362091032723),(1181,1121523862913589427),(1182,7084265876919165763648),(1183,1026919682631073959),(1184,968356393055764614),(1185,788217356300238987),(1186,14430003350),(1187,932341340804694166),(1188,136352327721024),(1189,117660630048832),(1190,9187577558973267247304),(1191,14362271840),(1192,1085473625686343855),(1193,1049431081818857606),(1194,1121524408642306150),(1195,1040449725382910094),(1196,8412526040113757872262),(1197,16443400372),(1198,1080977166776877137),(1199,2031745),(1200,1085494517078286505),(1201,136904768397462),(1202,12886196287),(1203,62871780463815627174445190),(1204,1035945575462789254),(1205,127558852591791),(1206,11678236735),(1207,8412683683695116361863),(1208,127005338452110),(1209,1035941174596984862),(1210,126450683011155),(1211,85766269542459),(1212,1035913683047817277),(1213,864741162073350208),(1214,105558955417664),(1215,927847083804196911),(1216,927847088032440384),(1217,15503745190),(1218,65289927079803932852248712),(1219,4722659247634971361311),(1220,4722659249284775673885),(1221,4058499894839288782862),(1222,1085495067303862445),(1223,864776896872398881),(1225,118761685950611),(1226,5829873738865894187058),(1227,927847086824210465),(1228,16443138194),(1229,106114617516174),(1231,16711983288),(1232,968361891486474387),(1233,8855369510467901980814),(1234,8855414550312466382990),(1236,1278045),(1237,131957301846188),(1238,131955691233424),(1239,126457662529632),(1240,4722780857469965172753),(1241,1040445877024571527),(1242,74961001559291693955293216),(1243,7084382987553988771984),(1244,720663362091008147),(1245,65289669010057027776749704),(1246,1040428282691068039),(1247,9187564022333110132913),(1248,113808983597127),(1249,8486470663288824971398),(1250,1035947225669755014),(1251,1116979576859156510),(1252,4612194978517701885969),(1254,13825482830),(1255,563016481593065532),(1256,936862532081139847),(1257,4722803382617142657056),(1258,720663362090942603),(1259,48060594291948071934803992),(1260,1085473625417785500),(1261,833228057832972320),(1262,932333094467453063),(1263,72543149884024840413478944),(1264,69521389061617488005497026),(1265,69521167655621816327651391),(1267,12349505702),(1268,8486430085806295597103),(1269,12685058198),(1270,4612122917624927739921),(1271,103915594293390),(1272,873792346625597578),(1273,75264524556531677361733805),(1274,9187564032778806075537),(1275,7711671320714378879023),(1276,517963990832963606),(1277,1966209),(1278,136353267228750),(1279,1022435324658540695),(1280,4243188036150737166358),(1281,1080943079768596527),(1282,38690090871215907775381529),(1283,936862535235461255),(1284,1035925782508257414),(1285,1040449725315760270),(1287,7084252354570109820987),(1288,4722803382616336883729),(1290,8412710712439907877058),(1291,936862535503962271),(1292,65591568229887283272237190),(1293,8855301946026721869968),(1294,1040449725315334290),(1295,91269868208275),(1297,1116998273120706712),(1300,436899747295928352),(1301,1080949679992610849),(1302,127005942472854),(1303,1116979577060073505),(1304,72542670448848202592682128),(1305,96218408665227),(1306,932356186829086879),(1307,508960090112655377),(1308,106115020226720),(1309,136904768684244),(1310,563016481593212990),(1311,8412710711340798935190),(1312,7158124917955404873866),(1313,106115221528736),(1315,4722929496051092512797),(1316,85772309971079),(1317,136902151127206),(1319,932333094467453067),(1320,113810192195719),(1321,38690238458686994794741848),(1322,4612095881731566354463),(1323,101167217713299),(1324,576527280475324478),(1325,534855082600846817327569305679),(1326,4612217503663067455550),(1328,4464404833902378024992),(1330,576525630871920687),(1331,1121528813870252208),(1333,544988887132012576),(1334,436899747295928349),(1335,101165741334675),(1336,127008761307271),(1337,1040449725517127830),(1338,1425454),(1340,114363102093451),(1343,936862535235395729),(1344,8657977441),(1345,508966138500882511),(1347,517963990765748250),(1349,5050891988524120531591613591462022),(1350,101167217819795),(1351,3579078226248483471389),(1352,4464630029828476837910),(1353,132506655146153),(1354,9187559539074112323751),(1355,702640713217318928),(1356,896276804355612686),(1358,1035925232752582790),(1359,127558852665479),(1360,106114214789265),(1364,14564352146),(1365,4612185971318447603792),(1366,136905372475561),(1368,118761685926023),(1369,1121528813870317779),(1370,13356171399),(1371,66496823744058005491163275),(1372,136905573990553),(1373,12349202567),(1374,87421510377614),(1375,68727127941213),(1376,1117024656970113136),(1377,1040449725315375251),(1379,1035929081311772840),(1380,123314123386405014953541657),(1381,571986935774972421884195864608),(1382,4243215057748501389391),(1383,563003285842837578),(1384,1080990362393010288),(1385,97318121816214),(1388,126457662595150),(1391,75262421204317775162130482),(1392,409860555399315487),(1393,1121530463808970968),(1394,136903694655654),(1395,1085473625216540847),(1396,96218878623889),(1397,513446095607955488),(1398,129757540335659),(1399,127007217729702),(1400,1080992019110232231),(1401,4612231017210325721117),(1402,4722659247634904195089),(1403,544999334170386520),(1404,936862535235281035),(1405,4462635249165255837419295248351370),(1406,72543260848257847549747343),(1408,1040450275608510671),(1409,1121528814205984976),(1410,4464404833902377828377),(1412,136905573990593),(1414,62871780211568413543907354),(1417,436899747497394202),(1418,118207567044679),(1419,4612122917624928018464),(1420,85770296336442),(1422,136349911613500),(1426,136904567341208),(1428,532377693099054028217438560394),(1430,15571148995),(1432,1121523315238363289),(1437,968361340858089606),(1438,4722929496600848326685),(1441,68916704736828746720600217),(1443,132502963724393),(1446,711652310518341665),(1447,864744460675186720),(1449,118211594018951),(1452,972895731106177177),(1453,8892357580805304238225),(1454,53199119357155448965939336),(1455,4722929499351238410332),(1456,5903674262249538740366),(1457,118761685942470),(1459,131956832059503),(1460,932325396946477102),(1461,118761685827737),(1462,8412544054512267288723),(1463,8412683685340961161351),(1468,6825871803763126665248),(1470,101165472858259),(1473,127008090284233),(1474,968360791436935192),(1476,1085473625417687185),(1477,87971601793171),(1479,508960090381475872),(1482,136902151209136),(1483,11141300370),(1484,127003660533895),(1485,118209446797447),(1487,136903627759817),(1490,9187505488733838868674),(1491,596757225045801650684908077250),(1493,9187505488733100589209),(1495,1121523865866707160),(1496,9187564043226448634072),(1497,136905372664009),(1498,118209849475219),(1500,8597223188624259350678),(1502,1121523315305537689),(1503,136904701575337),(1506,7969754636150751019153),(1507,7084346957107501006992),(1508,75264487744119319828267208),(1510,932332544577454225),(1512,127005942497455),(1514,873792346357121158),(1519,932333094467453073),(1520,87971601784974),(1522,114363102224523),(1525,4612230989720588820512),(1526,436899197540114461),(1528,113813212225681),(1530,436899197137412125),(1532,4095614081911188873233),(1534,1040450275608486038),(1535,4611978784841914384401),(1537,1085463729074946190),(1538,932356186829086859),(1539,119311374639250),(1540,1085463728604979342),(1541,132505111232683),(1542,936862535235526815),(1546,8117414157133615882380),(1547,869295894964723857),(1552,7933036814230610911367),(1558,968370137823658123),(1559,941365585442832528),(1560,7158124910807975280774),(1563,873796744135131270),(1564,563003285842837530),(1566,1035945575932084363),(1567,113812541137055),(1568,1035923581874356358),(1571,15369437304),(1572,136904768422068),(1573,4722875446807444717585),(1574,125908511481958),(1575,8412692696942356586638),(1576,136347495702621),(1577,508960090113040416),(1579,33248374904215516744040465),(1580,82473171148935),(1581,1035923581874356367),(1583,972895729025728659),(1585,74961333870937287085457558),(1588,4612194985665668907088),(1593,564559297937638673671957897362),(1594,8412526042313250930856),(1595,9187577554024525258919),(1596,788217906391597191),(1597,788217906391621767),(1599,4243188036700694306842),(1602,864790096045736000),(1603,968361340858146959),(1604,8412692695292820635790),(1605,7084337941660231131200),(1608,101716571013289),(1610,7933045809332352131214),(1611,562982392370028573),(1613,1040449723772035231),(1615,96768768712870),(1616,7084252339176946802713),(1617,1040445323644903559),(1618,8523413693231168536710),(1619,91270203826323),(1620,87421443252359),(1621,96218878623886),(1622,510083890325488161882828259462),(1623,1080977169931051089),(1624,69823878775441777262977166),(1626,1116976276981891161),(1627,136904432885932),(1629,98967590600762),(1631,531486884946894910),(1636,435806883542358030672054009992),(1639,752189109372567687),(1640,129757808771242),(1641,9187577558973266985127),(1642,7637825846010346594470),(1644,131957033476281),(1645,86867928915998),(1647,8560262128886417915934),(1649,932346289680801930),(1650,562985691509030944),(1651,4612231017210728374301),(1661,87971601817747),(1662,16443400371),(1668,101165808476307),(1669,32989308600346),(1670,136353804386393),(1671,4722929486155488034848),(1673,972895727415115923),(1675,83570534850647),(1676,96217334956167),(1678,788217906391654539),(1679,864744461010952256),(1680,10470252679),(1682,873799492578656390),(1683,1121497474366013608),(1685,927820696397815889),(1686,7600761199081552486428),(1688,9187577558970179903655),(1690,4058499894839288782865),(1691,4612231017210392829981),(1699,16175112368),(1701,702645114417979425),(1703,963857191876902935),(1704,33247636971401623487373329),(1707,1035926881885814886),(1708,98967590600818),(1709,4464630029828476887065),(1710,1035931830493495464),(1711,70376663924798),(1712,1085495067438088337),(1714,43526052381573458875244592),(1715,8892393620597305114769),(1716,680117768754618464),(1723,123315045737123898500644930),(1724,680106771759169623),(1725,101166211080327),(1727,1040445877024596103),(1728,788217906391629969),(1729,932341891634380939),(1730,113811266068615),(1732,127558852329543),(1735,1121530463808970936),(1737,562985691509096480),(1738,70376663924795),(1740,85216178167858),(1746,3578961118364319481888),(1749,4612194960923368480800),(1752,4612231007314721300512),(1753,833234654902837280),(1759,87421711761561),(1761,1121528813870096557),(1762,932341341542989959),(1765,126457662529583),(1767,7084234324780115484736),(1770,9187577548526832779416),(1771,1121528812259319953),(1773,558494738144288793),(1774,96218610016398),(1775,896279553872953431),(1777,131955220668463),(1778,79171347521552),(1779,995410430440046736),(1780,6936682921528617173085),(1782,5829463893706811899934),(1783,927827290380263451),(1786,1121528813870317752),(1789,10604470407),(1790,66498483964537087903039633),(1791,55617266144289887205113992),(1795,5903674260600472608903),(1797,15436791927),(1798,4722659249833994739744),(1799,1117019162029252638),(1800,75263491412736369298186390),(1804,7084067686645966045206),(1808,1121528813870317761),(1812,1080963428250927248),(1816,5755947153731319382047),(1819,98967590600794),(1823,9150512885652569923662),(1828,810742502202146832),(1832,4612122917624525316127),(1833,963853891463290969),(1841,8486186877131357364311),(1846,12685082790),(1850,6789212565475876470904),(1856,4612194978517702271008),(1861,8321753115),(1871,124808999395466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b22c8c6330009 0x19541028593881a 0x174c17645cb82f2 0x10de218843685db) (w 0x28521fec1d907f9 0x103e0a98157081e 0x2ce5ad87a70165 0x17be19d83311c6d)) (q (w 0x314a01fc0d3007d 0x3040c245f589be 0x2eac485875900da 0x204c4338a57028a) (w 0x156422f8c0a80db 0xc0c32b8d3109be 0x9bc10c857505f6 0x215c0e4890910ce))) (q (q (w 0xc041bb806d0e72 0xc5418186571a62 0x8642ba82fb05ea 0x1b63f9886704de) (w 0x96c4098a41060d 0x1f643ab8315049a 0xbec17a806d06e2 0x219c1ad82190aea)) (q (w 0x213a036c29904de 0xc1e6af83018b22 0x2d21bbc5911abd 0x1a044094629856e) (w 0x129231cc78d00f2 0xe7c39587690362 0x206431a8386873f 0x12963b488531056)))) (q (q (q (w 0x151a31ec6350009 0x20ec24a863d15be 0x1da4429882b0e56 0x1fbc70c87e08c87) (w 0x2e945d581348cbb 0xdfe1bf82448cff 0x132627089750991 0x1a0e484837f1abd)) (q (w 0x1da234ac5f310a1 0x7bc426469799b6 0x32bc3dc885083df 0x1a8e20f8a0a8d3f) (w 0x2c92354c4d312d1 0x277a357c99f067e 0x20aa35dca330146 0x1bbc3e443b98772))) (q (q (w 0x20ea361c7d30fb2 0x215a363c7cb132a 0x21f469a46cb992e 0x1b6e2f086d78e0e) (w 0x155236ec4170fe9 0xcb440446e19052 0x23f407781a28dcb 0x20a42ac40ef8156)) (q (w 0x1bbe03187ca8dcf 0x1e8c1bf866d00f2 0x29040bb80c28e4f 0x1d660558c3f0262) (w 0x19544e284b51161 0xc34075865b0eb7 0x18414d897111ba 0x4c4096866d00be))))) (q (q (q (q (w 0x1dae0558c3f1482 0x1dac33986f91469 0x1f3c3e582e51052 0x18c0878131023a) (w 0xc423b5c7270326 0x23245168ce30016 0x34646184785928e 0x1e140f3816b02d2)) (q (w 0x2ac0d18947187e 0x29e43d784228f0b 0x1e140398ce302d6 0x251c33680630f96) (w 0x1dac05581a3034e 0x154a211c7270326 0x21a3b5c963145a 0x2ac61f85530eb6))) (q (q (w 0xce4671800b133e 0x221c1e6475b808e 0x1845f28ae5085e 0x4743ad89710446) (w 0x338c202876b0262 0x266c0238339133e 0x64c055866d0846 0x25c418844238e4e)) (q (w 0x34c14c431180ba 0x1dae4b8822317ca 0x196c68680eb11d1 0xc3460683d3138a) (w 0x24c414d88dd01a6 0x23f43b5869300c2 0x4c408e8a410622 0x30fc336810f025a)))) (q (q (q (w 0x34c53c40618156 0x165441440c18182 0x1d043e480f5151e 0x18c11081f10f96) (w 0xc4650f8c30861b 0xc422cac9a90aa9 0x68c0d3830d1492 0x173461f80ab128e)) (q (w 0x2ac0d180c1039e 0x108c61f8061128e 0x18c3e287270326 0x51450c89a480c3) (w 0x2f245cf88dc8183 0xa3c15f80c1010e 0x306023802f0446 0x25943368a4b008d))) (q (q (w 0x1f2a0c9c061031e 0x124c26f81a7146e 0xafc4178ae50df6 0x64c66a80f118e6) (w 0x6643e987cf0f86 0xce44b680630f8a 0x63c4b2866d008e 0x1f3c060419380c2)) (q (w 0xa2c249862700c6 0xce46988303172a 0x19b44b280470332 0x2714043430d92da) (w 0x116c186812b11ba 0xa3c1458223005e 0xce46988303172a 0x19b44b280470332)))))) (q (q (q (q (q (w 0x134c4e2430d92da 0xc342048bc9134a 0xc0c5ca828f057e 0xbc03187cf0c4e) (w 0x11c19c8d310446 0x25940cc896d0cda 0xce40c9822302f2 0x18c3e28199008e)) (q (w 0x63c336896512da 0xce4153419380c2 0x64c4b682a7808e 0x1840c789650332) (w 0x64e6af80618cda 0x220c40f830d8b22 0x2062188c8210446 0x25c40cb87630826))) (q (q (w 0x10342d6858b0b82 0x137c4668655034e 0x20bc57282f90926 0x267c15f82b918e6) (w 0x292c07887f50672 0x39b41d04413808e 0x11c19c83110826 0xc0c0bc4311854e)) (q (w 0x14e41d08e6d1a62 0x1d6a209c0470672 0x271445844238262 0x1a4c46e83b3010e) (w 0x1c9e0238339133e 0x108c3938bb50181 0x5e418186270926 0x88c698828b051e)))) (q (q (q (w 0xce44cf802f061e 0xf345f240c1808e 0x269401883e703e6 0x51a1e6c1450536) (w 0x10344c183cd0052 0x2b9417c86550b96 0x39b44f380f10926 0x11c19c80c11496)) (q (w 0xa9c1888413057e 0xec41d9845c8183 0x1174218845a828f 0x19542bf89a4854f) (w 0xc4602383391612 0x12d44d28cb10469 0x15fc4d14235828a 0xc4411a80870b46))) (q (q (w 0x256413a82c50926 0xce44cf8059046e 0xb16187802f008e 0x1d443e9886310e9) (w 0x253c6af43cd8bc2 0x12bc58083cd081b 0x15fc30d82a707a2 0x267c0438b090b46)) (q (w 0xdcc0a3804b00f2 0x21e02383390742 0x357c23b8ba5129d 0x1e43b486db01b2) (w 0xe8413d81470422 0x25640438145008a 0xce416283a7133e 0x1784017821f008e))))) (q (q (q (q (w 0x8d418840458096 0x21c1d38045182e 0x267c017821f12b2 0x214416280470672) (w 0x3122022c04b00f2 0xce40228ac7047a 0xc42022c30f008e 0x20aa043c04705e2)) (q (w 0x15fc458863d09fe 0xce44cf8b090caa 0x255c41540d9828e 0x364313863d1166) (w 0x11c19c899f1abe 0x214403c85e1028e 0x1141028229010e 0x116017804b00f2))) (q (q (w 0x1b6c3b481310771 0x2224025884f10a2 0x21e108804b00f2 0x214443e84910ed1) (w 0xce410f8a31032e 0x1e4043807b0422 0x4ac20640878096 0x1e4428878d0bc2)) (q (w 0x21c048802f0096 0x30da022c047008a 0xa404880878c72 0x3c404340d981e2) (w 0x8d619c89e6810f 0xf2c3208cb10b59 0x19fc32a81df078a 0x20bc57282f90926)))) (q (q (q (w 0x21c00b8235040a 0x3640788339133e 0x39b424941df9496 0x8f619c81d7046b) (w 0xc1a11ac3390469 0x39b45ca80d31366 0x77c11a88510bc2 0x1e419c80d9047a)) (q (w 0x279a06cc0471496 0xce45ca81df9c52 0x12c02280d9008e 0x11402383391cda) (w 0x36613a8e74808b 0x9ee1d382371461 0x1e43a6859910ad 0xb6418c827b03a2))) (q (q (w 0x11c19c8045062a 0x9ee02580790f96 0x11413d81d717bd 0x2a8417a80d884f7) (w 0xce431d8493074e 0xc5416c86ca81b3 0x9ec3e587690e9a 0x11418a80d903ba)) (q (w 0x12c03c80470672 0x178413d87690dae 0x11418c821110a2 0x12c03c80470672) (w 0x30402580791032 0x116a022c9fb00c2 0x30620381970d52 0x7a4668849704b1))))))) (q (q (q (q (q (q (w 0x93c12888491d16 0x1f4445898b049a 0x1c4c43788790eea 0x1f640888650fb2) (w 0x334432184191749 0x1c1c3b4888b049a 0x1b74060807d0d02 0xb442fe8601028a)) (q (w 0x20bc5ca8493053a 0x267c334806105c6 0x169c5848d8f05b2 0xc6407889990caa) (w 0x279c02283391496 0x20bc1d1407d8672 0x1f44af40c1865e 0xe9c1638e7480fb))) (q (q (w 0x17941bb40c18182 0x3c44cc8d8f109e 0x1e419c8a4b0632 0x114030807d008e) (w 0x363c300828080fb 0xc3c16f82f912c6 0x134c4b340d98672 0x51469284a7026a)) (q (w 0x96619c899f0f4e 0x49c05685b908b1 0x1e9c58182590026 0x1b947108d8f0c4e) (w 0x36418a8059005e 0xce44cf85eb05a2 0xc0c6c78ac680b3 0xce402c8b9505ea)))) (q (q (q (w 0xbc6e1895880b3 0x3572017c315158e 0x2e540178e751b86 0xbe19c899f0c76) (w 0x267c01782c7127d 0x26fc1d3402f8672 0xce401780590926 0x1664af8046805f)) (q (w 0x184025807d005e 0x123c503402f808a 0x376c39c407d8452 0xbc556805881b3) (w 0xb1c40e402f808a 0x241424983a7137e 0x273403c42598672 0x184025802f1032))) (q (q (w 0x197c3088378805f 0x9ee290816706aa 0xb6414b81970629 0x37bc6858355049a) (w 0x9ec3b1428183a2 0x206441188170502 0xd6c12c88270672 0xb044e68047172a)) (q (w 0x11e022802f0f8a 0x116a12cc33900b1 0xe0c0f08281813a 0x154c58481450d52) (w 0xdc411083150b4e 0x20bc57384630606 0x96429c83a712a2 0x3342162c0590582))))) (q (q (q (q (w 0x27bc13e8609089e 0x351c1628c7504de 0xb0412c853912a2 0xbc0238259100a) (w 0x774272402f808a 0x116197837102c2 0x2772023c57f15e1 0x1bf435381c70dee)) (q (w 0x6920b0c1a70016 0x2be44b34259825a 0xbc610e807c858b 0x1d0c3af81ab0df9) (w 0x6644b241ab8c8a 0xbd61988a568333 0x1bda187c1690af1 0x179c1de43118cf2))) (q (q (w 0x8ae167822a865f 0x6ba1b9c68b08f5 0x177447341af8bbe 0x10e34380428707) (w 0x2eba1d1c3c512dd 0xcb428443b98ade 0xf3628384d6877b 0x10fa206c6351abd)) (q (w 0x24240fd4413965a 0x56107801483f7 0x8c20f5c1eb04a5 0x18dc270420f8ac6) (w 0x94e00582c48463 0x2b2a162c41b13c1 0x764065441b8d1a 0x1fe031807e8197)))) (q (q (q (w 0xe72211c68f0901 0x19a428b439d8406 0x10fe2b7856c8863 0xda2227caad1ab9) (w 0xd0c4a8436980c6 0x18142be85c68687 0x1754601805b19a2 0x11ee15b8257052a)) (q (w 0x12061c489090725 0x18bc1c143818702 0x10e31d80428707 0xe6a1d1c3c90745) (w 0x19f45af439b8d0a 0x44609581108793 0x1221cec2b50739 0xae40574049824a))) (q (q (w 0xae619c844e815f 0x902227c29d0701 0xce469342418b3a 0x100c023448f80b2) (w 0x100e040870c808f 0x1246383887d18ad 0x2b1a26bc06306ed 0x138602c83390d3a)) (q (w 0xce427082051529 0x38c43b444e180b2 0x12440eb84e583ba 0xe1a284c0631486) (w 0x12fc61b87691ad2 0x213c2708a4b0632 0x200402c8339005e 0xe1e4fd814d00f2)))))) (q (q (q (q (q (w 0x325c3a6804513cd 0x12fc16c87cb0ed2 0x200402c83391496 0x27ec0a6807910ae) (w 0x1f2c2848018808b 0x18ec62382d905be 0x215c428802f0bce 0x8444fd814d00f2)) (q (w 0x1292270c0590672 0x138418a8bb5024e 0x11410f82270f1a 0x11140a68079070e) (w 0x27ec02c8339005e 0x28b44c18212808b 0x16419c822317a2 0x2b942c986548427))) (q (q (w 0xce40bc80c705f2 0x16452580450426 0x10ac03f8768818f 0x1c1c3e5883b109e) (w 0x1b9a03fc8511002 0x2ed417a8e0b1b2a 0x1fc65781a716ce 0x1a7418a8493053a)) (q (w 0xc0c1d082bf13f6 0x84c0638cd302f2 0x111402280590672 0x135c3bd407f805e) (w 0x2d9c4fd807f0d62 0x31c110802f088a 0x277a022c0450426 0x26a44fd802f088a)))) (q (q (q (w 0x20ec523874c80ff 0x31e42b87cb10a6 0x5e43d589fb00fe 0xdda03fc0590672) (w 0xbc2228b6713f6 0x1f2c427806302f3 0x21bc2a088408427 0x84c657806302f2)) (q (w 0x1cda0bcc02f088a 0x1fc0bc89fb19b6 0xbc2228213195e 0x101203fc2130d86) (w 0x334c10c81798606 0x114047863b188e 0x16419c82bf172a 0x9541bd421380fe))) (q (q (w 0x774109882f0526 0xafc0478b95074e 0x1fc02280590672 0x8f416c84e483bb) (w 0x1f2c02c8a4b046a 0x80c1a481628427 0x84c1148a9d040a 0x7740a6807910ae)) (q (w 0x2c4fd805900fe 0x8dc0bc407f808a 0x311c6698a9d051e 0xe9c11a800b0c76) (w 0xce403f81a70926 0x77a03fc04500b2 0x215c10980590672 0x58e4fd814d00f2))))) (q (q (q (q (w 0xce40b18e6d1729 0x3594428416380b2 0x13c221851b0d76 0x16fc2ae8a330cfe) (w 0x23342c6858b0b66 0xe45728655034e 0xafc63989990926 0x58c29c829d0d56)) (q (w 0xbc2228a4b0632 0x16419c863b188e 0x4c00b800b13f6 0x124201cc07f008a) (w 0x214401785e70422 0x53403c87cb00c6 0x27ec03f80390446 0x58c18480c682c7))) (q (q (w 0x114009800b043e 0x16419c863b188e 0xe4111814d00f2 0x1c4a01cc9fb00fe) (w 0x22c040877503ae 0xce412082b8808b 0x1fe02c8b950072 0x1e2045c2831026)) (q (w 0x200403f40c78d02 0x22e141808b018e 0x1f2c383806318ad 0xa74108802f0bce) (w 0x536045803905a2 0x31c33680450511 0x26fc249814d00f2 0xa7416382cd091e)))) (q (q (q (w 0xe402c82110116 0x354203cc02f0bce 0x1dd4043841d15da 0x20e40988133174a) (w 0x157c2fe80450a92 0x3043898d2b10de 0xa741688d8f0caa 0x1fc4cc8781155a)) (q (w 0xa0c31d8c47088a 0xc64078802f0bce 0x204c03c8a4b0672 0x16401c80c70fb2) (w 0x20ac0988768808b 0x105424b8acd0752 0x93c12885c703d2 0x17f41448287049a))) (q (q (w 0x137c171884f0abe 0xa7441d8d8f0caa 0x26643c089e710a6 0x18c383808100fe) (w 0x200442b87cb0426 0x3c4022884b0ffe 0x179c03c8a4b0632 0x16419c802f0506)) (q (w 0x96c69240458072 0xf5c41585d90686 0x2004231858d0af6 0x16440178445135e) (w 0x8441608539109e 0xe44a88e6d0442 0x11453a80590672 0x108423f8c2e80f3)))))))) (q (q (q (q (q (q (q (w 0x95c23d86090b8e 0x312424785a70baa 0x157c556802f088a 0x29d401c82c10a72) (w 0x1fe02c8339008a 0x14bc508407980f2 0x1c0c3a480878d02 0x1d3a045c8390eca)) (q (w 0x21bc3b6870b010e 0x21c2a4808a810f 0x31405d81e1079a 0x1ec304845f0192) (w 0x80c15989ef04fa 0xe9c4a8802f088a 0x11453a82c10a72 0xe403c80590672))) (q (q (w 0x242c26286d0810f 0x20e426287488117 0xe9c0d3808b176a 0xe40228a750582) (w 0x16419c8abb00f2 0x382c34084c88117 0x3643ba40c18982 0x784047808b0182)) (q (w 0x2c2408784df028a 0xdec5738303062a 0xe9c4a88539005e 0xce40228a750582) (w 0xe40cc807900b2 0x2bc247408b810e 0x2aec0458b8906e2 0x29d44a8802f088a)))) (q (q (q (w 0x16419c8039008a 0x137c2ca408b810e 0x1a041b883031612 0x266c110806d0aea) (w 0x21c0458299052e 0x69c4a8863b188e 0x11453a82c1074e 0x1e402c83390072)) (q (w 0x143c05d8c0a80db 0xc542d38b090262 0x15d457384630606 0xbc222829713de) (w 0x75c4a8863b188e 0x1b40e889d903aa 0x11453a82c1074e 0xbe01c80590672))) (q (q (w 0x65c18a8ae700fd 0xb041d3806d005e 0xe419c804514ea 0xe6263802f80b2) (w 0x632022c5770f95 0x1460b9816d00a2 0x16638e83290fad 0x1b63ae86770ee9)) (q (w 0x5ca03cc23715a5 0x2e3c3ef407f80ae 0x6242f840878a42 0x28bc3f8408b834e) (w 0x3060178964815f 0x1d7c3b782b10de9 0x22744c2406d80da 0x31e2908826818b))))) (q (q (q (q (w 0x1f62064c4df0dd5 0x3664bb874106de 0x205a028c051030d 0xaf431440c7818e) (w 0x20942f1886c81e3 0x5360c0829a828b 0x5320b1c1cf0cb1 0x88c08b8c3704b6)) (q (w 0x1b020a6ca2d17a2 0x13ac36286a10002 0x149c28c89f9099a 0x60b3865f0a4a) (w 0x33ec49e89d50efd 0x914200416d888a 0x2ac3ac81a282f3 0x69c0b0816c8303))) (q (q (w 0x1bf40e087430d4e 0xb6449241618fca 0x5b62ad855f0c32 0x61e3f685dd0fd5) (w 0x65e43a85dd10dd 0x6662598885174d 0x29b20e0c02f05c9 0x6fc38341d189be)) (q (w 0x6fe11d874d0fca 0x7563f684650fbd 0x152a0ebc5d30c05 0x1c0f541dd84b6) (w 0xbac2b380e503da 0x1c5c1948772800f 0x77e0988b8481cb 0xf743d383cf0f51)))) (q (q (q (w 0x16740cc8bb083c3 0x49419f8bb883d3 0x7b609f804a83d7 0x552039c07312c9) (w 0x1f7a101c15b05fa 0x1f72109c74706c2 0x142a0d6c745035a 0x1ddc488845b00b6)) (q (w 0x21540e587108433 0x34b429182688453 0x299a11ac5550ab2 0xbb211bc8f10876) (w 0x6d4465423b8796 0x1c7a11ec6730cce 0x93e38a872b0386 0x2f52128c1bb0e99))) (q (q (w 0x36043568c7b022a 0x5a43bf42558b9a 0x126c3f54269833e 0x926124895284fb) (w 0x3012143c33f1af5 0x142c1f38293883e 0x98627382608567 0x64a15cc02f1295)) (q (w 0x64e0178909088a 0xbc0d38a51073d 0xb362738a6a858f 0x1dfc11085c51b89) (w 0x25ec32f42d1805e 0x1f0401787e51a3e 0x99c3f242e3805e 0xf4c0b881cd0e3e)))))) (q (q (q (q (q (w 0x4b45288a35128e 0x99e01787e30efe 0x1f8c13382e30ebd 0x9f2133c2d1005e) (w 0x1114030804b1212 0x2bbc22e427d805e 0x9f613e822707d6 0x99c13e802918b1)) (q (w 0x1f8415c802f0efe 0x29443534267805e 0xf2213ec02f034e 0x382c0c942b98a42) (w 0x32ac357800e85a3 0x1b1a171c0a90442 0xb964d480d91452 0x88414c83d505c5))) (q (q (w 0x24ec18942e38152 0xbae11082e30666 0x33e06980cf0305 0x170c5728a710b25) (w 0xbc16b80cf08ae 0x81405482991b8a 0xc4c17b8ab5105e 0x2292067c2210666)) (q (w 0xbc0678c091baa 0xbdc17c882f1956 0x2a41108dfb0626 0x4417183330f62) (w 0x1c5a067c00b001a 0x20b42748829192e 0x36417286c71ca6 0x70413382eb019e)))) (q (q (q (w 0x3400887b1058e 0xb8c199831305b2 0x884143800b0442 0x195c25e83d0819f) (w 0x1abc5d581590812 0x484008807d054e 0x89c01580cf067e 0xa1c0128033043a)) (q (w 0x34e6d5886e8057 0x1f2c4288dab10ad 0xb8e2ce8a9e850f 0x29c40058e9f04c5) (w 0x18f406781ec85cb 0x2c00682670382 0x7b6222806105ca 0x1dbc39984950681))) (q (q (w 0x7b434a88711086 0x18f411384070056 0x7b617182e50382 0x2e5a113c02913a1) (w 0x340f6833d00fa 0xc6203ec227019e 0x7b4113807d05e2 0xd5c420407d819e)) (q (w 0x1b8c5d242278eda 0x13ec03e808307d2 0xb1c2ac407d8022 0x137c5d28507109a) (w 0xbc48480110106 0xb8e03e847508be 0x704274849b0e61 0xb9424d884e85cb))))) (q (q (q (q (w 0x242422280611c16 0x18dc24d42e5805e 0x15642228061109e 0xac02582c705ca) (w 0x117c17181c1019e 0x2424222806100fa 0x98a015c1ed005e 0x2224168807d8266)) (q (w 0x7b60f6802b0506 0x269401a80d108b5 0x33c041813307d2 0xac05482210532) (w 0xac0f6804a8057 0xc32015c44500c2 0x33e0178909088a 0x230c45984371841))) (q (q (w 0xec04b83e90022 0x69c017865903de 0x37fa068c121116e 0x12cc01f41ed8662) (w 0x35c459810702aa 0x98e5ae806f04ea 0xd408383e10a19 0x3c10e803d178a)) (q (w 0x17c40f781ed04c6 0x25c01d80d114a2 0xbc00881a704fa 0xd616381210056) (w 0x17c201ec2330fdd 0x7241884097805e 0x7b61028a1a81a3 0xe241bf844914d5)))) (q (q (q (w 0x91c2d841ef854a 0x94021421d8b0a 0xc9c323822e804b 0x4b4368422f8642) (w 0x48439f4233824e 0x9f6324876e84c7 0x1b7a163c09b115d 0x19aa168c16b02d2)) (q (w 0xf42171c93f123a 0x16a418f42a7854e 0x21d4158871285cb 0x19cc3338d93072a) (w 0xf9c62682a685d7 0x340188b96854f 0xa462e08291194a 0x1f52176ce63109d))) (q (q (w 0x1cc64d42f180c6 0xbde179826c80e7 0xc41b68299124a 0x329455a84fd005a) (w 0x92c479856b00e6 0x233c03084450446 0x12540b642f98182 0x15743ce86730382)) (q (w 0x233c11180730182 0x1ce17880c105f2 0x68435280a50ef5 0xc6c03c82f682db) (w 0x228c3e542f78f62 0x58c0d186fb034e 0x4b405280610cda 0x5a4031816b0ef6))))))) (q (q (q (q (q (q (w 0x9643bd42f98182 0xbe403180c1157a 0x19b4290877c84b3 0x26437d87cb00c2) (w 0x91403180c104b2 0x69c0e686e084b3 0x47402286e08607 0x1f2c29083030336)) (q (w 0xbe412c8c2d013e 0x116060866d00c6 0x2c640308b8f0f95 0x66e03181a7008a) (w 0x96c11089e30dc1 0x1ab460481d30f96 0x184222866d0132 0xbda12cc1a700c6))) (q (q (w 0x26c437d428b8516 0x304030866d04b2 0x69c0228b1900e6 0x1ce031819b0fa6) (w 0x1f520b6cb8b02d9 0x2c640b6815f0dda 0x1cc10b81c1008a 0xbc46780630182)) (q (w 0xa3c6c4844a808b 0xbc405e407380f6 0x214a060ca81017b 0x242405e416d9502) (w 0x66e41185e7017b 0xbc3f781c9036d 0x1eec002813e836f 0x2f210bc02f0fde)))) (q (q (q (w 0x10440db40bd805e 0x1ae432b41b7908a 0x1f5212ccdf5158e 0xc7401787ef1b26) (w 0x11f4172887904b2 0x20d443b821710e2 0x6dc26f8d1709f2 0xbc3f787350392)) (q (w 0x66e01787bb0336 0x363c6fa82a105a5 0xca443b8a6701c2 0x21ac01787ef063a) (w 0x117c44687bb0bca 0x1fbc39a81c91212 0x21c40cd870f005e 0x1c220cdc7bb042e))) (q (q (w 0xcdc43c41b78392 0x1cd40e489090336 0x66e05e802f0fde 0x1f5210bc81b0fdd) (w 0x214a12cc87906ae 0x48c5fe419b8336 0x1eec00282588543 0x211401787ef006e)) (q (w 0x24b40ca801e84b3 0x1dc40cd8ca903a6 0xdf43f7401f84b2 0x66e1c98195805e) (w 0x208c23e870f0546 0xbc42f085e710e2 0x1fbc01b89090f76 0x2f605e8879005e))))) (q (q (q (q (w 0x1fbc01b82f10335 0x1c3a0cdc02f1212 0x1eec178801f1196 0xbc3f780371212) (w 0x26c212401f832a 0x357c2f388230a52 0x66c151870f0faa 0x1400f8753108a)) (q (w 0x1fbc48487bb05e2 0x2f412c8771005e 0x13e4211401f90f2 0x20d415082b2817b) (w 0x7c40684df09ce 0x66e1948d92832b 0x157c1788b790a71 0xbc3f74259803e))) (q (q (w 0xe4c15680068543 0xbc41aa82650722 0x198c3ea801f0506 0x1e0b688790cca) (w 0x21e468583630541 0x13e40ca873482db 0x99619f8314832b 0x4ea159c5df1b29)) (q (w 0x44c39a8a2d0676 0x104a09dc01f021e 0x2492169c0e10b3a 0x47451642f185e6) (w 0x260048ac885ef 0x11cc41182810e1d 0xbe622f801f08ca 0xc0e11082230085)))) (q (q (q (w 0x171c13c85ff1355 0x9e651a8a170b02 0xa74150803715d5 0x1d6400f42a18faa) (w 0x9340af816c8613 0xc3600f89310faa 0x7c1868309128d 0xdb46ac43098542)) (q (w 0x24941b182f304b2 0x2e412b89f110f2 0x88c29c87ef052a 0xdc00f880d005e) (w 0x178c43582a11502 0x1f5418480c11046 0xa5c126816c8173 0x272443c4259803e))) (q (q (w 0x59c12c809d0e1e 0x2e43b88037003e 0x96642287d510e2 0x1cdc43b845f14cd) (w 0xdc3758521032a 0x96443c88451502 0x10c40b387d484b3 0x208c43c88450a42)) (q (w 0x1dc4060803704b2 0x1c38742598172 0xd8c1268297013a 0x1f54290816702da) (w 0xdc01787ef108a 0x178c41180b90ee2 0x30412c886b10f2 0xb0410b4007803e)))))) (q (q (q (q (q (w 0x1c00f8037053a 0x2a0401b855882db 0xad409d84ca842f 0xf4c1f3870f106a) (w 0x1410b82f908e6 0x1c05c8771003e 0x177443585df1046 0x16060816d10e2)) (q (w 0x17b4235846f05dd 0x21e4540885f1016 0x177c4118005032a 0x5b443885dd10d6) (w 0x2afc48340058182 0x2e43b88a81006e 0x1562002c00510f2 0x214a003c4cb1382))) (q (q (w 0x15c1a34005800a 0xbf40f28182803f 0x2f441118331105e 0x13c047802f1916) (w 0x312c2c68072806f 0x1fb4039c5df08d2 0x1d0c01b8c85056e 0x143f987e3148e)) (q (w 0x28c04787df0dfa 0x32443e089090efe 0x88c14a829d17a2 0xbc4928971003e) (w 0x9d413b8de8806f 0xccc00c803d0cbe 0x1fcc3f18a910fe2 0xbc3f4897d000a)))) (q (q (q (w 0x1d7c3f0871f007b 0x49c095811701d2 0xa54648801f006e 0xbc3e0822312e2) (w 0x7e492810f17a2 0x1fcc3f184450001 0xa444be80051296 0x1f042b887e70fb6)) (q (w 0x88c2ab87e1021e 0x1c7c3ee89f10ebe 0x7c12d877f022e 0x1fc2000c02f124a) (w 0x252c2c68cb7140a 0x16242c5871f0fc2 0xa40908b9b1956 0x2f4418e80010062))) (q (q (w 0x88c0178909124a 0x242452987f28003 0xc42c4858d005e 0x141118b970efe) (w 0x25aa00fc02f1296 0x279c1a78247053e 0x4111802f05be 0x190400f4037826e)) (q (w 0x88c0c78037172e 0x4dc017894b0fc2 0x6bc3f6401f8c76 0xfbc37e83ff0c0e) (w 0x25ac03d809907a6 0x32443ef85b70532 0x251c1b68079048e 0x10a417980f5069e))))) (q (q (q (q (w 0x1edc2ae8c37097e 0x1f7431d801f0ebe 0x4dc01780010446 0xde14e8072803f) (w 0x2ac3af81130cb9 0x1fb437e80370fbe 0x32ac14a80f1056a 0x279c19e8c8504ae)) (q (w 0x88c3f4890905be 0x7c3f887e10002 0xacc3ef4073805e 0x10bc3f681dd04ce) (w 0x1cc17082050412 0x88c484801f0fe2 0xbc4a580010f82 0x1d7c089803c803f))) (q (q (w 0x1bf401b87df0156 0xa5407882b50fda 0x3d407682571956 0x2efc4f382e1190a) (w 0x137c27687f115ca 0x88c3f48909003e 0xbc3f080010f82 0x156c34d87e2803f)) (q (w 0x279c078833f043a 0xb6411187e905be 0xbc3d280050002 0x1fcc2ad81a8807b) (w 0x5342178ca50fe2 0x7d4104833103ba 0x1f741ea803d05c2 0x1f8400082d90446)))) (q (q (q (w 0x1c7c131894b000a 0xf601787a5003e 0xa54179833b0881 0x7c38f803d0a72) (w 0x1e9400082230fd2 0x336462f401f805e 0xadc4f382e10616 0x17f42e3403d8412)) (q (w 0xb7c10081dd00b6 0x23cc112803d016a 0x88c01787e90fba 0xf64b883d50002) (w 0x1fc44a481a90fe5 0x2aec61b81dd085e 0x2d416f82f3172e 0xb6411187e90fba))) (q (q (w 0x1ce01780050002 0x3e453980370fbd 0xb843f686fd0616 0x82415b82b513ce) (w 0x25c401e855b00e6 0xbc00082231212 0x6cc5cb403787aa 0xdc12d826d05be)) (q (w 0x88c01787e907aa 0x130c05a40378002 0x14e414a82f304ae 0x1fa4000801f006e) (w 0x601787a50446 0xbc099812b0efd 0xde6e18374803f 0x17ac2f08001030d))))))))) (q (q (q (q (q (q (q (q (w 0x1ce1e381e0807b 0x2f4203cc3e70431 0x23646c940b985b2 0x5a40f940c186c6) (w 0x147c35940e982d6 0x33ec4eb40ed8a3a 0x93c5a681a70cb2 0x4ae1c5872b0712)) (q (w 0x136209dc02f1211 0x4ec6af416d99fa 0x6a609d8d94832b 0x1f12029c13b00a5) (w 0x14c413881706ae 0x4ae095871e835f 0x9f2022c0450fb1 0x1dd437a875d038a))) (q (q (w 0x17e20d9c7170ebe 0x1bc20f0c13b0bbe 0x1c5a0d8c6f50362 0x6c60d881c5036a) (w 0x19a0dac36300cd 0x210400281b504f6 0x6d62f1844511ae 0x26ba102c2b7193d)) (q (w 0x9ea0dac445036a 0x866420821786c6 0x27a210ec4031041 0x4ec1ca42258276) (w 0x93e09d838e848f 0x193212cc13b0aa9 0x4ec32742778276 0xa4609d864a84fb)))) (q (q (q (w 0x198214fc13b0bed 0x4ec39b42a18276 0xad609d86628567 0x17e216fc13b0721) (w 0x4ec48142ef8276 0xbf609d898685f3 0x227a184c13b0dd1 0x4ec59e430b8276)) (q (w 0xc4609d8a58861b 0x274a18fc13b06b9 0x4ec53243218276 0xce609d86d2866f) (w 0x38321a0c13b0a79 0x4ec29d43438276 0xd2609d89b4868f 0xda2139c13b04e5))) (q (q (w 0x4ec07543558276 0xd7609d8a1081d7 0x1032116c13b0459 0x4ec57a43698276) (w 0xdbe09d898886db 0x8c21b8c13b0b2d 0x4ec18342318276 0x8d609d8234860f)) (q (w 0x6da1bbc13b1a1d 0x4ec0f741b78276 0x1e09d800683df 0xb2a060c13b0181) (w 0x22fc3e9413b9102 0xa1e14387e48597 0xdee19f84a90091 0x248c092850702d9))))) (q (q (q (q (w 0x15ea0b6c33f124e 0x90c1eb8851168e 0x2db459486330382 0x213c4d78211051e) (w 0x1418c880511a2 0x1ec383884d145a 0x49c14189190156 0xdf6052809f0f1a)) (q (w 0x29bc0b4831d0775 0x49c0d181a5034e 0xbaa1c3c6ef005e 0x13643288ba5131a) (w 0x1407c86351056 0x49c00d8301124a 0xbc3f2838b063a 0xcf419980190f96))) (q (q (w 0x2641be833f109a 0x81442842eb870e 0x6a44d785df0446 0xccc00c87cb05d6) (w 0x2ac48c837d067a 0x213414183870132 0x26c0b481be85d7 0xc060d381a3033e)) (q (w 0x6521bec0ab115d 0x23b40ca438796ce 0xe2e22f82b28713 0x211a1c7c16b1285) (w 0x62a1c8c83b09ce 0x1143e441038206 0x2fd43aa404580c6 0x5cc0c4418b90aa)))) (q (q (q (w 0x18cc0ca4173982a 0xe5631981a88727 0x35a1d0c5c90541 0x26414c43a78296) (w 0xdd215dc21b0576 0x17840ca427584ea 0xf2618e82fc86eb 0x652114c2290fe1)) (q (w 0x70c3e543cd8bca 0x20021e7c7c10e82 0xf5e00880170f7e 0xe7a062c01b0189) (w 0x72412843e1805e 0x94465087e484a3 0xdfc1b442518256 0xfa66f1819486ff))) (q (q (w 0x1dfa200c3750095 0xa0c15288811952 0x5e62f381788807 0x1e32202c45f0071) (w 0x27e04f80a509e6 0x2aaa052c5df0fa5 0x101e24a8513088e 0x1dfa10ac2150efd)) (q (w 0x102600e878d0396 0x10363e98bf50ea1 0xe20bdc17b1031 0xbfc17144118d3e) (w 0xaf415b8df515c6 0x1dc1e288e2883b 0xa641ce840b1992 0x314442a439d937a)))))) (q (q (q (q (q (w 0xa5c074839c8817 0x26415d89bd0ce2 0x283c3f9439d857e 0x18c3e7442181b2) (w 0x2162212c19500c7 0xde441f442b91e6 0x32141b1884d1236 0x83410582070f42)) (q (w 0x267c18e824e886f 0x32141b18063086e 0x83410582070f42 0x93e3e78d47053a) (w 0x10aa099c1330e7d 0x1774212442b8c66 0x834103820b1aae 0x1002212c24f10ba))) (q (q (w 0x23cc127885d00c6 0x1006212856b0ad2 0x143168625188d 0x2174031804b054a) (w 0x32143d08363049e 0x1f3c105820d040e 0x15a421540638802 0x100403180050ad6)) (q (w 0x1efc3c64063805e 0x142f28392840f 0x1114030804b0417 0x83607985870eda) (w 0x127a127c0f30941 0x6dc3b98ab3135a 0x16c48886f503be 0x184025875f0ac2)))) (q (q (q (w 0x1114014824f09a2 0xbc0798587041a 0x122c04886a28053 0x1db43b9807915c6) (w 0x253202dc6330c5a 0x83604880798d46 0x2f63b980e50179 0x2f4106802900f1)) (q (w 0x1d7c22280610ede 0xbc1cf876903be 0x14257805b024a 0x20c2b083c70796) (w 0xed412784d101e6 0x1cec29182b280b7 0x15402f845f030a 0xa40f2845d08b6))) (q (q (w 0x1344041856109aa 0xbc1cf876901e6 0x1d9c25684b1024a 0x11f457c4029849e) (w 0x20c2b084d50052 0x16c079824f09a2 0x16e4598af88053 0x18c03988b51225)) (q (w 0x6cc031805a80e7 0xa40398125005e 0x3cc26880830ac2 0xa61da824f09aa) (w 0x2da4285820b0d61 0x1114030845d0122 0x134404180f3076a 0x1ce2688b6280b7))))) (q (q (q (q (w 0xacc3f280d90701 0xbc0f281851352 0xd1c3a1407988be 0x1e205ec7e30fca) (w 0x12b402b804f024a 0xa402d80730962 0x6140d5407988aa 0x2a5c15941ab834e)) (q (w 0x61405e89f70546 0x1e422a81e508be 0x15c027804b0356 0xbc2228061180a) (w 0x12c4014805b024a 0xbf2039c073095a 0xa5418e8079853a 0x1dfc05681b11a4a))) (q (q (w 0xed4039839703e6 0x1344041802f01e6 0x1174014805b024a 0x1dec1d4878880b7) (w 0x16c20a848d083e 0x3cc01484d10106 0x111403083cc80b7 0x16e02d824e80c3)) (q (w 0x15602a805f0309 0x197a039c1d9156d 0x211c499892b18a2 0x18c4257848d1572) (w 0x12341e98c07099a 0x1fb2041c49d0382 0x43c04140bd8372 0x3cc01881350052)))) (q (q (q (w 0x21ea014c05b09aa 0x3643e040318732 0x1774420405b8842 0x379415940839086) (w 0x22240ca40d98e0e 0x69c02a85f0826b 0x3cc09884a080ab 0xc7418940298052)) (q (w 0x6ae0e68d1c81e7 0x18c26985011911 0x9f430e80308363 0xf2c24f41b38522) (w 0x77e03183d083b3 0x2272105c06311d5 0x18c455420d80c6 0x660318018849f))) (q (q (w 0x2e92007c063001d 0x18c44242a380c6 0xc4e0318baa85fb 0x2dba1a3c0631685) (w 0x18c457439380c6 0x2d603180b4872f 0x1e9a1e3c063189d 0x18c31143cd80c6)) (q (w 0x10060318c7487a3 0x15d2210c063147d 0x18c1de442580c6 0x10ae031878e877b) (w 0x2d6a16ac06305a9 0x18c545443780c6 0x5603180148883 0x103a136c06304d9))))))) (q (q (q (q (q (q (w 0x18c459440f80c6 0x1126031893e888f 0x662059c0630165 0x18c078419980c6) (w 0x8ee031823a81e3 0xb8a0f4c06303d1 0x18c16342e380c6 0xa2e031828a858f)) (q (w 0x3121bec06306f9 0x18c20e40c580c6 0x2c040148bfc80c7 0x1b2420ec2a30053) (w 0xeb41d58ace88af 0xeb61b082f88757 0x20443fd83ab0ffd 0x30626f80c08757))) (q (q (w 0x11a601482fd1221 0x1dfa122c2450711 0x58e1878163125a 0xe262d2833d1891) (w 0x3a020bcc1790fbd 0x1fcc3f2837b073e 0xa43ef85d50fda 0x1f8c3ee85d70546)) (q (w 0x15344ad8c7686f7 0xdec09884d909b6 0xe2464285d70546 0x754634437b8fba) (w 0x26043f6858d0fca 0x17240148df50cb6 0xccc00087f30506 0x19642a2437b86f6)))) (q (q (q (w 0x9441cf842d19f6 0x24440ea8039034e 0x1f942e984350876 0xdec26f82a30a0e) (w 0xdee00082830fba 0x83a212c3310849 0x83e13e82770c42 0x176a053c0a70725)) (q (w 0x12b4210427d839e 0x6c1eb43938a6a 0xdce0e5837287af 0x4c006830f1959) (w 0xdba210c12702d2 0x30e43f1436f8376 0xa0c09a44358fca 0x10ee0e78b60826b))) (q (q (w 0x15c401484ff054d 0x8c60228230854f 0x20c2235c0450329 0x2ec51d42ed85da) (w 0x2a344f3446f94ce 0x1dbc0dc885088e7 0xafc3f6447b8fda 0x122e492804a88ff)) (q (w 0xda2247c2831411 0x1141c34369808a 0xfa602283e8870f 0x1145b38de30915) (w 0x124634f83708917 0x6760e9809b0339 0x22ec3a881d10fd9 0x2ff4024827283a3))))) (q (q (q (q (w 0x126428800d03a2 0x20cc00284950819 0x4540a088430092 0xaca024c8511b7e) (w 0x214445d80490d3e 0x2e2c6df81a703a6 0x70c30b82588093 0xbc3f687511176)) (q (w 0x3d4132885110e6 0x45402480f702d2 0x50601782dc8093 0x12c24881cf1b01) (w 0x11441987331bc6 0x210c6bc894683a3 0x1ad4010449182d2 0xdc41d5847108da))) (q (q (w 0x12c2f283210a3a 0x1ccc42d870d0922 0x20cc2f984950cde 0x5a40a081d1088a) (w 0x1144218049000a 0x2142010c851061e 0x144198495081a 0xdb2010c0211086)) (q (w 0x29cc4688141863a 0x2ac386804b1112 0x1fb402487330136 0x11401780210252) (w 0x79c5f882a283a3 0x5a4444827309b2 0x68c0d2839701ee 0x6c006885103a2)))) (q (q (q (w 0x8401781290092 0x137c208885083a3 0x2e2c26c8099034e 0x12c07a80f911b6) (w 0x4a40e88de30916 0x11aa010c0450042 0x4a6010837d15a2 0x1140108ad10329)) (q (w 0x23440a0870c83a3 0x12c0e88a73058e 0x1ccc01787ed0252 0x12e00280450092) (w 0xdba094c1a71341 0x1d44165816506ce 0x6520a0c02f0fda 0x20cc31e80450042))) (q (q (w 0x21d2025c1270096 0x2b4464d831d1b26 0xbc3f68421000a 0x20ca0e8c04b034e) (w 0x214434f81d106e2 0x12439981a7039e 0x840ca8cfb0096 0x49c0a0404b808a)) (q (w 0x210c02580490e66 0x11414440498fa6 0x50602282468097 0xb7a0cac0450901) (w 0x11434441d1808a 0xa260228a60848f 0x28f2165c04514b9 0x11465f42df808a)))))) (q (q (q (q (q (w 0xdb61d586b686cf 0x1af21b8c3ab0d65 0xeac350437d8756 0x10461d58690881b) (w 0x2faa188c0450621 0xeac6bb446d808a 0x12061d5856488e3 0x106a211c0450845)) (q (w 0x1141dd441b808a 0x122e1d584a28777 0x3692183c045060d 0xeac1174491808a) (w 0x124e0228b04845f 0x14a0d7c045035d 0xeac0764053808a 0x261d5800881db))) (q (q (w 0xdd209dc0450275 0x1141124375808a 0x1160228134844b 0x21d209ac0a30d9d) (w 0xbc01e43ab86ee 0x25e0c78096807b 0x185a0b1c02f02c5 0xbc214449b805e)) (q (w 0x5be017816e8853 0x29d20d9c2e70365 0xf5416b423d847a 0xccc13f42d7805e) (w 0xda40e0427f92c6 0x1276705846a87ab 0xe0a250c63308d5 0x10ba1c1c39b162a)))) (q (q (q (w 0x69c0d1439b8446 0x128e1188838885f 0x2122252c5df10e9 0xf4c26f80050e7a) (w 0xb9431387a08953 0xf7c0ef84a915c6 0x1152172c0e11026 0x2c0c17285830b6a)) (q (w 0xb962b8887512aa 0xf7e2ce806308dd 0x11aa237c29d0281 0x372c34144a98bc6) (w 0x12be2ef846a895b 0x5204ac0951811 0x12c614c8319047e 0x12ce38581c70e61))) (q (q (w 0x12fe04c80ab0e01 0x3bc3fb8ccf075d 0x3922261c4bf0e02 0x86c160872d1472) (w 0x178c2ef84b30e1a 0x69c2168d4b0986 0x6820e3c1c7026e 0x23b43ee89bd01d2)) (q (w 0x26414b84451472 0x1f7415d82d48583 0x72409b88ed05ba 0xb762ef84450132) (w 0x8e410d8b8910d1 0x86c12b84008437 0x69c14b82c105ba 0x178c0e380990392))))) (q (q (q (q (w 0xb0c23f421b8bbe 0x1d3c1ce81a08473 0x8e410d87450e86 0x4dc0d385e30bbe) (w 0x71c04c81c9037a 0x6060c087de8343 0x7240d381a1005e 0x8e42ef81808343)) (q (w 0x69c04c8299057e 0x71e017842c837b 0x72409b81a1037a 0xf820d0c13707c2) (w 0x22f43bf41bd826e 0x26c23e8191118e 0x260412887ed0fd6 0x72409b81a7005e))) (q (q (w 0x6f453a85e50bc2 0x4de09b81c70342 0x6863c185df0d9d 0x17842ef818114e9) (w 0x3bc1d741818fda 0x720dec7f70bf6 0x69c0d58c7b1272 0xc020e3c1bf0d4e)) (q (w 0x1fdc2fd801d022a 0x1c040df86a7034e 0x4ac0e38a750bce 0x1dfa0e3c02f026e) (w 0x31ec134421b8602 0x1a9c0d389810356 0x17ec10d4239837e 0x1a9c0d38239149e)))) (q (q (q (w 0x1fdc0d589808437 0x86c08d81150efe 0x1a9c0df81c70396 0x4dc0d3802f0256) (w 0x60412a89808237 0x4542e641ab8fba 0x179c4dc8746838f 0x86e08a81c714ea)) (q (w 0x29d404c82231811 0x9a63c185e70473 0x29d42f3892d0e8d 0x9a400b81a704aa) (w 0x32a409581a70436 0x4dc09581ab0386 0x265a10dc1a70236 0x682134ca2b0bbe))) (q (q (w 0x71c1348c7b1a3a 0x6ac10d8de314ea 0x4dc095811b034e 0x69c04d89d48357) (w 0x86e5438004838f 0x57c0118843082a 0xfac703834708ba 0x178402481c70d9e)) (q (w 0x1afc0a381bd14ea 0x19c20dec1a70136 0x157412d85e904f2 0xaec63d80150402) (w 0x178453a80ef08a2 0x69c0c081bd1456 0x26c0a381370256 0x86a077c1ab0236)))))))) (q (q (q (q (q (q (w 0x85408a819d02be 0x4dc0958191131e 0x26c22c8415118e 0x11f453f83e70046) (w 0x6060d5811b01de 0x1208ac1150875 0x7f4171810d0e7a 0x194c08a82010f12)) (q (w 0xf4c1f380230302 0x64423e88c714fe 0x6ac04d814701de 0x4dc095811b034e) (w 0x11f46bf87be81df 0x2f43b7410d8322 0xd40bb8560817b 0x43405e85e114ea))) (q (q (w 0xf208ac11b01de 0x43405e81150372 0x17845b480ef0236 0x3bc08d810d017a) (w 0xb0c33887be821b 0x29d408d85df017a 0x3bc086867b0bce 0x29d405e82c3137a)) (q (w 0x43433d85e70bbe 0x1d72077c0ef0236 0x101a086c7c10372 0x6e43f941158a42) (w 0x2b842b041378eea 0x146c0b941778a86 0xd5c32f81a7035a 0x36fc25d4173831e)))) (q (q (q (w 0x6040b282328303 0xd8c685815f033e 0x1c620b2c02f0efe 0x2bcc36881cd0926) (w 0x69c6d586e5101e 0x12540b9876102ca 0x242c1b181770c6a 0x824138826f0f12)) (q (w 0x92c3bf8a7504ba 0xec40fb824d005e 0x596002877b03e6 0x29d40b9c5e50941) (w 0x60600281650d62 0x7a0d5c1a90ef5 0x7044a0817706c6 0x242c3c481a90c6e))) (q (q (w 0x594358824d0ef6 0xddc3fe41ad83e6 0x27408d86dd08be 0xec4485878d08ba) (w 0x6040f987f50766 0xd8c485411b835a 0x23fc4e18177003e 0x11ac35883b50c6e)) (q (w 0x178c222824d0ef6 0x1e240b286b10236 0x2e6c00d811b83e6 0x28b453a41658aae) (w 0x137c2c68cde82ef 0x314c0f08247063a 0xfec01341818282 0x6540a08c5305d2))))) (q (q (q (q (w 0x8dc1518ae2804f 0x6f61968240835b 0x71e40b85df1085 0x7ce43a85df104d) (w 0x31c03385e30b79 0x148425280c683fb 0xbc45164215838e 0x8ce1b182888437)) (q (w 0x2a0a035c2cf00d5 0xabc155859b0902 0xa7c13580268483 0xc120819505de) (w 0x148435a86d507b6 0x8b41598371081a 0x119427b84f10896 0x8b6240829e8007))) (q (q (w 0x8b40fc859b05dd 0x148428f840d0daa 0x7e623284f709e2 0x12a073c0fd01cd) (w 0xec10140fd8422 0x273c05742038246 0x7862c781e0845b 0x6c61cb81b10051)) (q (w 0x1372120c5dd0351 0x352123c4db1552 0x68a06ac0dd087a 0x4be09781a7062e) (w 0x26ea12ec311015d 0x1bc0ef800f07ca 0x35a007c01100e2 0x1a9c0d3803b0c3e)))) (q (q (q (w 0xbc1cf812f005e 0x4bc1f0406f825e 0x554083800e84d3 0x1a9c01d820302b6) (w 0x69c03782690246 0xbc2f8812f005e 0x1eb4427400f825e 0x43608687ca80df)) (q (w 0x35c00681d916a5 0x83403881a70076 0xbc35385f10022 0xbc1cf812f001e) (w 0xbc353400f825e 0xe7a101c12f02b7 0x4bc01782030076 0xa6c11f826c8077))) (q (q (w 0x7640ef42038532 0x41c00683a31562 0xec0d3812302aa 0xbc09785f1073e) (w 0xa740f041558022 0xb41f680d500de 0x2bc01d845f034e 0x111c33d820d0a0e)) (q (w 0x554280843708f6 0x3c00886a7073e 0x1372007c02f025e 0xbc097839f0246) (w 0x34280849e805b 0xe7c0aa800f005a 0x215a007c02f025e 0x41413a402d826e)))))) (q (q (q (q (q (w 0xee03280730312 0x18b44a481c30ea9 0x47c2e68a7500a6 0x26c5ac8507132e) (w 0x9440df817101ee 0x69c0d18005005e 0x3560178251023e 0x6a2091c11f085d)) (q (w 0x2154002812f8c5a 0x265c5ac85e70a0e 0x3dc06a81230136 0x173453a83cf02e2) (w 0xbc128811f037e 0xbc12881a711f6 0x35404681a281ab 0xbc128811f037e))) (q (q (w 0x48e13e80d5834e 0xbc00781290811 0x10b408f81a711f2 0x35606a8123005e) (w 0x127a08fc6ad14e9 0xf2c21c843d02fa 0x41c03982068247 0x48c0ef83931326)) (q (w 0x1a9c2f8800f034e 0x4a6017839f024a 0x2bc4e7832f0d2d 0x25c42418a751566) (w 0x127c03f805d0796 0x1409480f7040e 0x19ec086845f06c6 0x3c1f883b107a6)))) (q (q (q (w 0x133c01780d507fe 0x17601780d5005a 0x11ec094c5df0621 0x141c21b80af000a) (w 0x49402e84d90a02 0xbc33d86a7073e 0x127a02ec3b101aa 0x69c26e812301ee)) (q (w 0xe7c10685010be2 0xe7c02e8125005e 0xf5c5b5802f01aa 0xbc06a839f00ba) (w 0x10e4689818480bb 0x26141fe80cd03be 0x33607f8119034e 0xf4c1f8832f0001))) (q (q (w 0x1d7c33d845f001e 0xbc1cf850500ba 0x61407b84dd01aa 0x33410682fd087a) (w 0xe7c0d3811901fe 0xbc1eb86a70be2 0x25241b340cd81aa 0x3541cf85070fca)) (q (w 0x17421b87ed005e 0x3541eb86a70cf6 0x49426c4123805e 0x3341cf849f026f) (w 0x336091802f01aa 0xe7c32f848d026d 0x48e017875f021a 0x1b6409185210059))))) (q (q (q (q (w 0x140401780d50fca 0x33406a802f073e 0x1774235405d80ba 0x1bc2c880bd019b) (w 0x214205ec02f0052 0x1bc2c880bd0482 0x11dc23e820d0052 0xe7c353810d07ae)) (q (w 0x17602e80d5005e 0x29d205ec31d0dfd 0x1c6c2d74123813a 0x29d4161809d0c16) (w 0x11ac2ee85e508f6 0x2bc317805d02b6 0x4de01780d500de 0x10404980c5040d))) (q (q (w 0x69c2f88137078a 0x1740ad800f005e 0x354017839f01aa 0xa841b187e48127) (w 0x1ba09bc61d0572 0x18bc25441558952 0x19ec01780af00de 0x24e01780d50126)) (q (w 0x55c4fa83450031 0x141c08c80ff07b2 0x5f62e8820682e3 0x2e7c21f8dd702e2) (w 0xf5c35385f1001e 0xbc0d3839f0a0e 0x766092881482e3 0xb141e28041018a)))) (w 0x1a9c2f8800f02e2 0xbc0d3839f0a0e 0x18b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15502671918),(1,89804983679604162538499791698768595262126312260837390),(2,114),(3,512550097484612252087598972950),(4,16617317561419300461217300369379508230),(7,14429511713),(10,810744151738220686),(12,98967590600851),(14,657604719695413264),(15,118207634554944),(16,1080951331609247855),(17,14362001441),(18,1035919732711039073),(19,163354313597396501869930193911286614736928),(20,127008090284239),(21,16711803015),(22,105563720482849),(23,193),(24,136353804157017),(26,13892640801),(27,9187564043224032452788),(28,53332220182560),(29,4462605535279324262494698745241739),(30,7584211008),(31,66498631664601462463430801),(33,126452830773345),(34,131956831338543),(35,131957033328807),(36,131952066846832),(37,495422350444249102),(38,932352336927637648),(40,66497856775239131735425170),(41,7919493167),(42,66498410321676530493775905),(44,1116976274834145337),(45,12886179901),(46,14430117921),(48,113807373164591),(49,9187564043225642967215),(51,126457662636143),(52,9150666051479267893455),(53,1085494517749325969),(54,72542633438249967421751326),(55,1035933478015516705),(57,66496713050082214595928203),(60,797172871930839071),(62,14430101639),(63,86871821664399),(65,131956831281242),(67,510089329237113153976527224864),(69,66498004475292510776819745),(73,136354878644257),(74,1085463728604979335),(75,10469253151),(79,7084337941660231131169),(82,131948845064250),(83,968387730009669767),(87,1116998271308333089),(89,72845602992627647052497039),(90,98968060395688),(92,127005942472755),(93,117112015798416),(94,118209446617145),(96,75260244371409191861444640),(97,1035945575932354699),(98,75264118768698301628006433),(99,113256207982670),(100,977349845126438944),(101,4462667441652123926058495919726737),(102,7919771751),(103,13892436071),(104,48060520500441234064810012),(105,69517404051404735983771680),(106,14429708321),(108,79170206171152),(112,1121528813870252205),(113,131956831281210),(114,9150296712868308394014),(115,24784934882165987991535635),(116,7158106903557298151558),(117,1117019161760940129),(118,14315123814493904920648),(119,8523260533454066688033),(120,1085466478256726191),(121,11946737721),(125,1116971880411979792),(126,752161614132011022),(129,66497856869814173953056908),(132,131956831281248),(133,4462655056206179551408873255616652),(134,105563719942177),(136,1035946125621051539),(138,309519770534273072874614612047),(141,94018043199622),(143,1085460979356147758),(145,113809185431598),(148,66528171925583),(149,105563317084184),(151,66528171900987),(153,14429839495),(154,72543186917134474973069424),(155,58033051572519411852730427),(156,8855486620552029077654),(157,58034859457020327440465934),(158,127007620407462),(159,64878769872943),(160,35737886392352),(161,86869539741726),(162,1117019165250486383),(163,13893132430),(166,69823103908590845118587014),(170,8486367051904186966049),(173,10604380193),(174,9150512881256066572303),(176,932350685646159905),(177,87421711687744),(178,7932901688647523549322),(182,16711868569),(183,74962256293681324312576134),(185,7718363183),(187,127005942267950),(188,927847084273958959),(189,963883580156223566),(190,515045625338144624737499791393),(192,26254545101413429174352282616665997342),(195,1080990367291924544),(197,9150287688078612643899),(200,132505043869835),(201,13892501614),(202,35738154827808),(203,131956831387759),(204,8892375600152152965314),(205,4612230989720387321881),(206,7637668203529170501777),(208,8855364977177434046575),(212,7919747131),(213,657601420891963502),(214,75264635367613154605940912),(215,7600590018861647265823),(216,1040449725315358862),(217,9150548897408366739512),(218,1035888942492688415),(219,4464548950738848653329),(222,1121528813870055600),(223,105563586428961),(224,1753174),(227,131955220668506),(232,35738154893344),(234,8855365002463449587776),(235,1121528812326723753),(236,8486470661086244913286),(237,136353803870266),(238,72542633514826559015665803),(239,116561924391106),(241,1121528813869990061),(244,9187564043225978699970),(245,9187528014428624314521),(246,1080969475833340048),(247,299615645720186729164557377568),(248,873790146729820294),(249,131955220775023),(250,873796743799586950),(251,124804368777350),(252,1338198537820639648117122004198034495024529433),(253,9150620994036342464576),(254,1035941171442753629),(255,873793445264703622),(256,873797843311214726),(257,833264898855452814),(258,132502896615590),(259,7084261373319203307553),(261,8892366588004559020166),(262,977399330331181209),(263,164716274035426477644996016506605872185378),(265,7600923335263932358715),(266,1080977167716458589),(267,37783175050993310903001119),(268,569490201246348441061171879967),(269,127005741146262),(270,8855364976076176875535),(274,126457662586927),(275,4665345435675584131636193162289184),(276,1116998270368808993),(277,1085494515131949201),(278,614076293754624259024084238369),(279,1393961290849851804105826533386441266353872930),(280,6912925775),(281,4612230989720387518496),(282,7600761199081552543776),(283,1121528813870227632),(284,1085494514460794926),(285,9187564033879190380738),(286,6420002901744735739921),(289,4169428079254035374094),(290,1035941176878743616),(291,118210788769938),(292,128102769434758),(293,127008761233583),(295,9150666051479267770566),(296,105563586494497),(297,7674777888649368551563),(298,72844938756699913473695889),(300,53332488683552),(302,9150449838557529751585),(304,941318849084186656),(305,11745304711),(306,136901144289430),(307,963884129509785664),(310,98967926169768),(313,1117024664419352673),(314,105565801316529),(315,545000433883217976),(316,62569364446896191171780767),(317,37783175050993310567456799),(318,118208171581585),(319,1121523864994111669),(320,936862535235526801),(323,1080969470128021536),(324,544971293066723360),(325,480374236667376122757706301578),(326,71335109796399563205386415),(328,545000433883349048),(329,113812742463627),(336,68727262249020),(337,1121515618656944322),(339,75264155635160452699799694),(345,53332488618016),(346,68727262117948),(355,8523364149783822516369),(357,563014831990120539),(358,544988887064903712),(360,9150301219222755262584),(361,75264524642109967228846253),(362,8892204440823505682574),(363,1080961229093437584),(367,68727597850734),(368,12081062034),(369,9187564043223227007144),(370,616563962704980013679150760023),(371,16644751479),(373,1121492525154197600),(374,1035945572240769113),(375,508967238012370992),(378,12147957907),(379,1040432680737693849),(380,292766965087731744),(384,7637816825065451446305),(385,96218475602017),(387,15435939936),(388,436897547668414481),(389,436897547735531551),(390,563013731203112989),(391,87421711704209),(392,8121114734),(393,1121515617918664857),(395,14429577351),(399,292766414929133593),(400,436899747497443360),(401,113260167282738),(405,932333094467477649),(406,136905372786883),(410,1117024664419237999),(411,64878568497199),(412,292766964282286097),(416,74961001577306090384318496),(417,292766964349526048),(420,9150512885655724105760),(421,1040449725517127827),(422,1121523315305160857),(424,123616834470152191827386402),(425,569517102945257196904988704902),(426,5534315989077953085466),(427,309520676490623888115099762719),(428,32438948806682),(430,436899746691670033),(434,69521130730605173451858054),(436,7718420567),(437,14497112150),(438,1787984033285242952),(439,292766415130435609),(441,508960090381361169),(442,7919771695),(443,563003285842821152),(444,563013731606028348),(445,9187546028827066499136),(446,1837523629186318408),(447,864754357756420143),(448,292766964349403167),(449,64985297372506115237412902),(450,1117025214175502509),(451,131956832059510),(452,136904701280425),(453,114905475416096),(454,8486475167988299972808),(455,788217356501565579),(456,136345482371159),(457,121510464946326),(458,63229301415995),(459,1040449725315334286),(460,117656066662489),(461,1121528813870031023),(463,105563720712225),(464,130300517449788),(466,107212048482320),(467,537328847096122236276697055372),(468,409872651033993247),(469,8854941611871271780384),(470,292766414593589277),(471,7637740263871517638790),(476,136904768725208),(477,864776896805011488),(478,1121528813870243993),(481,1035945575932108939),(483,977399330801049742),(484,833201668412932127),(486,1085484072456282306),(488,121510599155912),(490,14362239086),(491,107215269904417),(492,118211795427475),(495,75264524642104469133582480),(497,1121523315238314134),(500,131955220725807),(503,963883583378350214),(505,69521130771167260737863874),(507,1121515068766748853),(508,15503999145),(510,65289410557456870878118033),(512,810744701695393960),(513,475417035532276995045563179055),(514,114905475383328),(516,7084207329024163233825),(517,16643981405),(519,547231159739103878495264227476),(520,1751918947952836614),(521,8560329705974331482318),(523,13960339651),(525,8523269522508292259872),(526,9187518998432672481474),(528,927837191421534355),(529,35667481079689765741592608),(530,833260500540522649),(532,9150458846308620910726),(533,8523364149783822516363),(534,105563317993505),(536,33551270577037458050121754),(538,864759853435322394),(539,1085484072456175761),(541,5866771763054372855950),(544,616563962963234429616270745734),(547,954878033860771985),(548,98967590600871),(549,495439944778039310),(550,62871780364736984255660168),(551,797172872199274527),(552,96218878451854),(553,716157012677836886),(555,9187564043225576104130),(560,62870636662092568835793031),(561,136904768463029),(564,8523391175782854901954),(565,966766),(566,563016478237302816),(567,97311141593120),(568,15053106169082507141192),(569,12349390995),(572,1121528814205788361),(573,1080969474289303585),(579,136905372663977),(580,58034195243620487066550298),(581,15052993577442018517068),(583,1035925780897513519),(584,436884902009765920),(585,544971293066526745),(589,945838393240854617),(590,15436791918),(591,14228807826),(592,7718420583),(593,117656066515023),(595,114363102126219),(598,1035941176878743599),(599,7919771727),(600,6641616091039369707662),(603,4612208489316584267835),(604,8523269561547263983754),(607,788217355561451536),(613,531473140380385302),(648,9150553451042148909206),(650,50583642456090),(660,562999986166915101),(661,132502896591017),(667,16644882551),(668,127005942481071),(671,544988886527975456),(673,13087531094),(674,69823398966410836710670470),(675,4243161012903637934105),(678,14161330326),(679,136353267245134),(680,58034896418086111723847830),(686,96218408804491),(697,436899197540057120),(707,932341339932188702),(712,974951),(719,136904701452441),(725,1080990368299081867),(733,8855121781696299016225),(742,788217356233130129),(743,33853944681719847509622818),(748,118209849499795),(759,101716369547354),(760,105563720744993),(762,977343248056573984),(777,55616380669045303061651592),(778,75264524642109967430238414),(789,16443408564),(799,37783396511001936975593504),(812,87971601719431),(815,414381199000559647),(821,1121528813870399654),(824,96768768483467),(826,5050916748228279694518374927654944),(829,927847086958428193),(833,105561036013615),(841,8486466158039661658246),(842,1080981568514555993),(844,15089887040847405711394),(847,131955220938833),(851,105563720646689),(856,1035908187906162790),(865,1080943081916153888),(871,1080944184179867760),(876,105563720204321),(878,13960241230),(879,1116972981198831736),(881,114363102503110),(885,563003285842886688),(889,105559156334623),(892,7342335619424651501590),(912,927847086018904097),(919,562999985160208413),(927,11745280135),(940,113811198828695),(957,80273610948666),(959,864771402066083904),(961,927821796849270862),(964,80273610948698),(966,80273610948704),(968,16711819465),(969,4612122903329330561056),(976,98967590600828),(984,7158165459148681134218),(987,15503450247),(990,4178532942866069179476275097886752),(1019,932333094467510411),(1026,12349464745),(1034,8486470661086043586694),(1044,963853889651286074),(1092,131956831797359),(1097,1117019161626460249),(1099,136354006221005),(1104,436897547735801887),(1107,5387070839943407607833),(1108,72846488431801645016768544),(1110,1116976276646084640),(1119,8855301932278463569979),(1122,136354878636151),(1128,14161477779),(1130,127005942292615),(1131,126457662529594),(1133,118208171557006),(1134,576949579437753854169768378502),(1135,8486479672687237652682),(1136,132506722082992),(1137,109962371203209),(1138,118211527385238),(1142,1035941176878686272),(1143,8523269561547331199114),(1149,87971601793177),(1157,80273610948732),(1158,126457662529626),(1159,1035943924450115718),(1160,1040449725382910154),(1162,5866722219609308217422),(1163,5866722219609308266574),(1170,127005539819670),(1174,87421711687819),(1175,9150666051479267565736),(1178,1117010365936230430),(1179,1080977170870689822),(1180,720663362091032723),(1185,788217356300238987),(1186,14430003350),(1187,932341340804694166),(1188,136352327721024),(1189,117660630048832),(1197,16443400372),(1198,1080977166776877137),(1200,1085494517078286505),(1201,136904768397462),(1208,127005338452110),(1209,1035941174596984862),(1212,1035913683047817277),(1215,927847083804196911),(1216,927847088032440384),(1217,15503745190),(1225,118761685950611),(1236,1278045),(1239,126457662529632),(1243,7084382987553988771984),(1249,8486470663288824971398),(1251,1116979576859156510),(1252,4612194978517701885969),(1255,563016481593065532),(1261,833228057832972320),(1267,12349505702),(1269,12685058198),(1270,4612122917624927739921),(1272,873792346625597578),(1273,75264524556531677361733805),(1278,136353267228750),(1279,1022435324658540695),(1280,4243188036150737166358),(1281,1080943079768596527),(1285,1040449725315760270),(1294,1040449725315334290),(1297,1116998273120706712),(1302,127005942472854),(1307,508960090112655377),(1309,136904768684244),(1320,113810192195719),(1322,4612095881731566354463),(1325,534855082600846817327569305679),(1331,1121528813870252208),(1335,101165741334675),(1337,1040449725517127830),(1338,1425454),(1353,132506655146153),(1356,896276804355612686),(1372,136905573990553),(1376,1117024656970113136),(1377,1040449725315375251),(1384,1080990362393010288),(1388,126457662595150),(1392,409860555399315487),(1393,1121530463808970968),(1396,96218878623889),(1401,4612231017210325721117),(1403,544999334170386520),(1405,4462635249165255837419295248351370),(1406,72543260848257847549747343),(1409,1121528814205984976),(1414,62871780211568413543907354),(1417,436899747497394202),(1419,4612122917624928018464),(1422,136349911613500),(1432,1121523315238363289),(1437,968361340858089606),(1447,864744460675186720),(1459,131956832059503),(1461,118761685827737),(1470,101165472858259),(1473,127008090284233),(1483,11141300370),(1484,127003660533895),(1487,136903627759817),(1497,136905372664009),(1502,1121523315305537689),(1507,7084346957107501006992),(1510,932332544577454225),(1519,932333094467453073),(1520,87971601784974),(1526,436899197540114461),(1532,4095614081911188873233),(1535,4611978784841914384401),(1540,1085463728604979342),(1560,7158124910807975280774),(1566,1035945575932084363),(1567,113812541137055),(1568,1035923581874356358),(1572,136904768422068),(1576,136347495702621),(1577,508960090113040416),(1581,1035923581874356367),(1585,74961333870937287085457558),(1596,788217906391597191),(1597,788217906391621767),(1599,4243188036700694306842),(1603,968361340858146959),(1610,7933045809332352131214),(1613,1040449723772035231),(1617,1040445323644903559),(1619,91270203826323),(1621,96218878623886),(1626,1116976276981891161),(1629,98967590600762),(1640,129757808771242),(1642,7637825846010346594470),(1649,932346289680801930),(1650,562985691509030944),(1651,4612231017210728374301),(1661,87971601817747),(1668,101165808476307),(1669,32989308600346),(1670,136353804386393),(1678,788217906391654539),(1680,10470252679),(1682,873799492578656390),(1691,4612231017210392829981),(1703,963857191876902935),(1709,4464630029828476887065),(1712,1085495067438088337),(1715,8892393620597305114769),(1725,101166211080327),(1727,1040445877024596103),(1728,788217906391629969),(1729,932341891634380939),(1730,113811266068615),(1735,1121530463808970936),(1737,562985691509096480),(1740,85216178167858),(1749,4612194960923368480800),(1752,4612231007314721300512),(1753,833234654902837280),(1759,87421711761561),(1761,1121528813870096557),(1762,932341341542989959),(1765,126457662529583),(1767,7084234324780115484736),(1771,1121528812259319953),(1774,96218610016398),(1775,896279553872953431),(1777,131955220668463),(1778,79171347521552),(1779,995410430440046736),(1782,5829463893706811899934),(1783,927827290380263451),(1786,1121528813870317752),(1789,10604470407),(1790,66498483964537087903039633),(1797,15436791927),(1799,1117019162029252638),(1800,75263491412736369298186390),(1823,9150512885652569923662),(1832,4612122917624525316127),(1833,963853891463290969),(1856,4612194978517702271008),(1861,8321753115),(1871,124808999395466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe320b8c00f03b1 0x3fc1ec89c307fa 0x17c400781710232 0xbc1cf85070d4e) (w 0x77c07b8dfc82e3 0x46407f83d909b2 0x5c45cf817d03b3 0xf5c35385f1001e)) (q (w 0x69c062839f0a0e 0x35402e8093005e 0x9d403f80da8127 0x1ce032805100e6) (w 0x9d406d8925016d 0x3dc07c818305f6 0x3c0d384d902ae 0x464009809300ba))) (q (q (w 0x31606a802f01fe 0x177c05b82c308f5 0x54423580df01ae 0xb7a05bc67b034e) (w 0x2dc5168a750bce 0x31428380af0c5a 0x10cc234867b000a 0xbc0ef802d00e2)) (q (w 0x6c02e80d5001e 0x24c1ec81190026 0x31628283fc816f 0x29d206dc5e70621) (w 0x1406d80df924a 0x3d456180af0cf6 0x1c40ec81850a0e 0x69c06281df016e)))) (q (q (q (w 0x46400d80d5005e 0x1a9c07f809307b2 0xbc2f880d5005e 0x8b401640b781aa) (w 0x196c0238b96818b 0x7a40928b6b067e 0x2e0c28d80b7018a 0x24c260836b000a)) (q (w 0x4341b180d5005e 0x31601780d5005a 0xee207cc02f04b9 0x1f9407780f903d6) (w 0xbc05b8005018a 0x19ea062c0d50126 0xbec03940ef895e 0x127c083815700a2))) (q (q (w 0x1740d3812509b2 0x2dc10386a70be2 0x314017800f01aa 0x1ce1618a7480a3) (w 0x22c0c6807f074d 0x22e35385f1034e 0x28b4062c0db14e9 0x11a433d814902a2)) (q (w 0x2bc1eb850507a2 0x31206dc02f0a0e 0x1406d80d7011e 0x22c1e884690cf6) (w 0x1414049805d034e 0x19428380af07ae 0x17c400780b7040e 0xbc06a80510d4e))))) (q (q (q (q (w 0x146c4e7802c8117 0x23c01d80ca811f 0xee35385f1034e 0x77c02e807f000a) (w 0x2bc1eb85010a0a 0x3c05b82070a0e 0xd6c01780d500a2 0x172409b407f8116)) (q (w 0x154221408f805e 0x15635385f100ca 0x23c02a817f0075 0x35c0a5802d000a) (w 0x194045835b00fe 0xf5c10381df015e 0x17c4353810d0db2 0x14428085050a0e))) (q (q (w 0x3c01781a7016e 0x3541cf805d01aa 0xf1c26e400f805e 0x43c37c403b89b6) (w 0x132c1fa803880a3 0x15629684710916 0x1766fa82ff15c5 0x29d2032c5e305d9)) (q (w 0xdbc299407f856e 0x1a6436683251b26 0x109c1be836d063e 0x652045c3a90cbe) (w 0x22c1af8ae104be 0x212c3c587e5073e 0xb9c235408b8ed2 0x24e1198774811f)))) (q (q (q (w 0x9da05bc35f05f1 0xd8c20d40c5863a 0x35650087c88197 0x260206bc4951ca1) (w 0x36e3378a75035e 0x3e62f181151081 0x24ba083c0cb10a1 0x76c2b9411587f2)) (q (w 0x3343b741198f92 0x33442841378eda 0x80c5164149909e 0x54608c87ca8297) (w 0xbda0b8c2b70c11 0xac4383417d867e 0x24d4235417f8282 0x88c10d814a8307))) (q (q (w 0x1f5c10b887a8297 0x2524423819590aa 0x78623581d98c5a 0xc443eb41eb800a) (w 0x8fe007808e845b 0x17041798a930169 0x19c429c829502ca 0x90611182050586)) (q (w 0x1484120835d0df5 0x4663e581190fb2 0x10c2120c54d0935 0x90212ec8550816) (w 0x2fe41cc825f824a 0x111442b87130692 0x2e2134c16704ba 0x2e66c98a55063a)))))) (q (q (q (q (q (w 0xb6410781650731 0x7440a0835906be 0x14e414a831d049a 0x9a429f82c30ce2) (w 0x15c405c88570f3e 0x97411180010bd6 0x179c53a811902ce 0x109208cc1eb0cde)) (q (w 0x8ac29c829515d2 0x1a9c1cf82c30446 0x179c53a818f0232 0x16c0e8411983d6) (w 0x46608c800482cb 0x74642384930e51 0x83e2f7844f0a71 0xd8c107819b0e51))) (q (q (w 0x1f2411182051092 0x1f8c379820f908e 0x7ac2f38a750232 0x18b40ca89488233) (w 0x97c71f419588d6 0x377c22a424d904a 0xea401c841508be 0x9762738039892a)) (q (w 0x1f1441380b901b5 0x1bac3e5425f8fbe 0x1baa134c02909be 0x9a43e5826b83b6) (w 0x4640ca825f0fb2 0xd5c05c8a7484d3 0x9c63f8887b04df 0x81474f821b0f41)))) (q (q (q (w 0x92c4b082930172 0xd2a13ac3e70446 0xc5c1d4890b091a 0x244422d8253082a) (w 0x9d453a8357080a 0xa426f83e7031e 0x9d6137885684a7 0x7c539425384a6)) (q (w 0x10d437e848d0322 0x94c3f287f313da 0x7e01484df02ce 0x9743f2866f04e9) (w 0x9c4337801f0382 0x65412f866f04d2 0x11f4026401f8232 0x31c31f404d882e))) (q (q (w 0x20941378819104e 0x1f143ef882706c6 0x7e00f8004818f 0x83428080b30dc5) (w 0xa41f381d10362 0x18741d040b38ffa 0x1f2442383631152 0x704423883b04c2)) (q (w 0x63c3e483630166 0x205c0028849041e 0x7e00f87e30232 0x6ca059c18f0cf5) (w 0x17541648d670b1a 0x55c18e83310032 0x6120cac11709be 0x2fc44b840f16fa))))) (q (q (q (q (w 0x11f420b815302ae 0x2c3406280ff022e 0x64410380ff032a 0xb9c23e8d7f034e) (w 0x8ac0078023092a 0x2bc016861d073e 0x1a9c379810d02ce 0x4640598097031e)) (q (w 0x1f4a00fc005003e 0x25e3e287d70252 0x25c2057cde303dd 0x90205fc14b13fe) (w 0x29d40e081250446 0x314c05782cd196a 0x211c421883b08ca 0x4a443a40af902e))) (q (q (w 0x21ea062c0b910f6 0x6bc3168ac11d02 0x4640628a748233 0x9ba062c01f018e) (w 0x31442a88570c5a 0x25e00f8097015e 0x2be26f802903b5 0xc7402c88d50299)) (q (w 0x178453a80af0846 0x1f4c3e187cb045a 0x279a02cc7d70c5a 0x162057c53903da) (w 0x1c4202cc097003e 0x27405f40c5946e 0x282c20f8e9e817f 0x21d2034c069072e)))) (q (q (q (w 0xa40e040c784de 0x108c08cc4df09ce 0x5041588707024b 0x4a418e80ae8253) (w 0x17044b840af8446 0x29d408a80af013a 0x9c4063846b0bc2 0x76402c8097003e)) (q (w 0x1e241e4847280b3 0xb5a057c0a90146 0x2bc4b8829904ae 0x88c42187050562) (w 0xe440878006815f 0x2fc04e81c10296 0x178453a8115015e 0x164421883b03c2))) (q (q (w 0x1e04b801f03b2 0x11ea02cc2cd0381 0x25e003801f031e 0x3c173818f01dd) (w 0x80a04bc097000e 0x88c04e814d0662 0x8fc2f080af94ea 0x1a9c1eb839f1946)) (q (w 0x7c0dc8851031e 0x1a0a003c097000e 0x7c3f68001007a 0x1e00280071292) (w 0x7e232802705dd 0x209a013c14b14e9 0x4d204bc41b06c6 0x177c00f40bf8152))))))) (q (q (q (q (q (q (w 0x34941318724803f 0x31e18e832908e6 0x2094273824d0381 0x201410481dc81df) (w 0x108c18e80c713ce 0x2094410822301de 0x18c402940c78a9e 0x7e05b801e80a7)) (q (w 0x29d205bc3750fa5 0xa9400f40ef8496 0x88c2398d24821f 0x4a631884ae822b) (w 0x205209ac73f14e9 0x3ae4e180eb01ee 0xe0a0a0c1330085 0x15344688211063a))) (q (q (w 0x52e09989c3102a 0x5120a9c13304e5 0x235c0338363139e 0xca46bd872482af) (w 0xc0c0da8289063a 0x372c53a89af0086 0x51446b806706c6 0x211a0a2c00703d6)) (q (w 0x1f5c43d836304f6 0x29d40a0826a830b 0x1f643e487d10bca 0x6560f58185000e) (w 0x146c23a835b15f5 0x1ce43ab82f9020a 0x2fb400a8b13161a 0xa7415e84951ab6)))) (q (q (q (w 0x7040188095040a 0x2c6fd8d850152 0x63c02181410606 0x179453a8e8b1092) (w 0x7ac0c2800710de 0x4d2018c195028a 0x21040e885e50242 0x10c03e81c11b62)) (q (w 0x614003803106c6 0xc60ca814503d6 0x1cac05e82d914a9 0x112204ac8550652) (w 0x33541c2880505ea 0x339414e8d850f1a 0xca439580950186 0x29d44008145063a))) (q (q (w 0x1c42785e51076 0x1f2c42a885703d6 0x1f2c42b8d930062 0x8bc14840318062) (w 0x187457b84ef09ea 0x1f643e880e30b1e 0x1f343bc87d70fa6 0x33443a40958a6e)) (q (w 0x11aa054c53710de 0x210a05ec537066a 0x3361bc884115ee 0x54c03e83e914e9) (w 0x70400385370086 0x18741b180cd09ce 0x2540548007017a 0xc40a48031000e))))) (q (q (q (q (w 0x1fcc018c0070a6e 0x36c40a081c0812b 0x1f8c3f585e514ea 0xc40f587f1012a) (w 0x1401887e5000e 0x2566c28a748063 0x2a633785e5044d 0xa0202ac69900a9)) (q (w 0x27406e846106ca 0x26bc53a82c308fa 0x1a9c0f585e50212 0x1c0c7806f073e) (w 0xc40dc800f034e 0x37401287e480df 0x29d404e82c31812 0x23b42f286a708fa))) (q (q (w 0x1fc43f581eb030e 0x1c01881a700de 0x26dc6fa4007831e 0x2c0c2e982a307be) (w 0x9619680e114ce 0x215c41383090e25 0x2e41b1823c8063 0x36445087cb1076)) (q (w 0x2ec51d84df0062 0x18d40e0802508be 0x9623580070b3a 0x174c17182a300b9) (w 0xcb40708b0300d6 0xfc0f182e28063 0x12f40b28037090e 0x37d4571831d05fe)))) (q (q (q (w 0x1e4421b81e909fe 0xcb431a81c10062 0x96012846b000e 0x299c6fa8063136d) (w 0x167420982d30c2a 0x9601280048063 0x39a01bc3ab1085 0x10441a8849705b6)) (q (w 0x147c076837d0012 0x21404482b303f2 0xe27b800309e2 0x119443a82170fa5) (w 0x1fd404b87c48013 0x2574004803f9042 0x200408388568013 0xddc3ec405d8f96))) (q (q (w 0x2ef439c40638f92 0x1e7c18584df0006 0x15c431d80b910ca 0x7a001c1670982) (w 0x29d415287930f3e 0xe2b8863b0006 0xc3fe80cb1091 0xfc1ea8063006e)) (q (w 0x94003805d0012 0x12843e84003800a 0x7e19985d88013 0x85c004839510dd) (w 0x2600180050012 0x2400184a11081 0x377400a4009800a 0xc183401588a2)))))) (q (q (q (q (q (w 0x256c26c40038012 0x2611b81ad0546 0x364c14e831d0379 0x140c5d9402599ca) (w 0xfe19e8804806f 0x176186860f0e5d 0x2142031c147054d 0x1f12035c8190bbe)) (q (w 0xec4127406f814a 0x1d32042c3b7077e 0x115a044c85715e6 0x36c43c44097865a) (w 0x25cc235409d8dbe 0x105c57e8146814b 0x224a05cc3c1077e 0x18a05ec4df0052))) (q (q (w 0x1940bd40cd973e 0x2f605e8d0c80cb 0x29d206cc25b14e9 0x88453a40dd84ae) (w 0x2c614180b081cf 0x29d2056c2830159 0xa6453a40ed852a 0x5061118a74820f)) (q (w 0x29d20a2c2831111 0xa3c53a40998132 0x28e0518a748293 0x29d2055c0ab14e9) (w 0x258453a41658aba 0x6161418c4082f7 0x316a0c7cc3114e9 0x30fc53a41958506)))) (q (q (q (w 0x6be63d8a74835b 0x29d20d8ccab14e9 0x161c53a41b38802 0x6f64a38a74836b) (w 0x29d20ecc7b114e9 0x113453a41db99c6 0x7864b88a7483bb 0x29d20f5c8dd14e9)) (q (w 0x371453a41ef9936 0x80e1468a7483f3 0x29d2104c283121d 0x16ac53a420d8a56) (w 0x8861418544841f 0x29d2111c94314e9 0x19c453a40c38186 0x8ae2a88a74844f))) (q (q (w 0x29d2116c283178d 0x360453a422f85aa 0x4461418110846f 0x29d211ecd8314e9) (w 0x1d6453a423f8b9a 0x5360a68a748483 0x29d2078c0f114e9 0x95453a424b8516)) (q (w 0x93e68e8a74849b 0x29d2129c27914e9 0xa0c09d4205840a 0x9561818a748277) (w 0x29d212bc2eb14e9 0xe3c53a425b875e 0x27e04f8a7484bb 0x29d212fc2830841))))) (q (q (q (q (w 0x5f453a42638736 0x9a62588a7482fb 0x36a0b8c17114e9 0x31e453a40db8506) (w 0x86e10d8a7484d7 0x29d2138c4bf14e9 0xa0c026415382a6 0x2fe05f8a74809b)) (q (w 0x29d200ac01514e9 0x52c53a403f807e 0x45608a8a748297 0x29d2063c0c714e9) (w 0x3c01141338266 0x9d60508c3c8047 0x22642a80891075 0x6a213bc5e50729))) (q (q (w 0x27c0c742798bc2 0xa060178682831f 0xbc3e081870351 0xa2649c81be8507) (w 0xa2e42385290ea9 0xa363b78dab0ee9 0x1baa147c3690045 0xdda060c5210182)) (q (w 0x80c304429188be 0x80e2e984750832 0x35e3f280d70fc5 0x1faa149c8290dd5) (w 0x932054c5e50152 0x3043b3424d83a6 0x594129823c8183 0x94202fc05f01b2)))) (q (q (q (w 0x21ca11ec1bf049a 0x4fc4284253827e 0x1f04001875c852b 0x1b43b44297805e) (w 0x148433a406d805e 0xd341a282e28533 0xa6e19683131bea 0xa7e0178007138d)) (q (w 0x69c04f82890859 0x1fc4f9409f8132 0x7dc0f8866a8513 0x6c40f6826883ef) (w 0x5a412d80e7012a 0x2ac0d1802f039e 0x9cc58e41b1837a 0x6f40d8805b1a42))) (q (q (w 0x1c09b820f0482 0x7e20f6c537005e 0x3407380950496 0x9740d841f98016) (w 0x5dc090814c8363 0x494072c31d01ca 0x1d843af87690286 0xbc003876f0ee6)) (q (w 0x904013412183da 0x7b409081258156 0x21bc10c876c8243 0xbc31987d10fd6) (w 0x65c10b80828287 0x4dc23580e3030e 0x1282041c02f0286 0x20e041884f0212)))))))) (q (q (q (q (q (q (q (w 0xcfc199801503cd 0x68c0d8820f03b6 0xbc04180ab0482 0x72041c0050242) (w 0x1e24485878d1392 0x760518123017e 0x36413683330229 0x260c01f81e1020e)) (q (w 0x1e407640bf8282 0x50400e801901ba 0xc74199806d0002 0x2fc09180a3022a) (w 0x5044c1803f0056 0x2fa00ec1210106 0x20c00e80ab0056 0xf14031401d8242))) (q (q (w 0xbd400a4063883a 0x1a9c1cf82070246 0x9040d14015806a 0x5403cc09f00db) (w 0x3c0d3802f0186 0xe7a041c01d002b 0x260c01a86a7015e 0x1e60d380790282)) (q (w 0x76017801d0106 0x364a036c0ab00d9 0x1dfc0fa81f101e6 0xa746f640839216) (w 0x1d7c3b98043012a 0x1da401780070eba 0x77a04ac02f000e 0x2be01b82a307ee)))) (q (q (q (w 0x1dec17a882904b1 0x8bc19980af0186 0x1f0c01f82030056 0x1f6400e87c90a42) (w 0xa8c4c981de8187 0xbd465d4037806e 0x16e412c81711052 0x3663ec87c90a42)) (q (w 0x36446f8bb307e5 0x28c3bd80370716 0x1f243ec85210186 0x80c01587c30f96) (w 0x30e00e8095007e 0x195432d84b503bd 0x17142dc81eb08f2 0x8bc19980af0d26))) (q (q (w 0x2be101802b028e 0x28c01580370105 0x1d8410b87fc8107 0x20a06cc7dd1026) (w 0x562041c01d005e 0x312431582490202 0xc4c55c82f5022e 0xaa402a40e3867e)) (q (w 0xe0418f8259055a 0x38c394811309d2 0x1e24382884906c6 0x1563c3883d0fc6) (w 0x148448580e30e71 0x125401c851509d2 0xe6015805502ce 0x38c38b84e9162d))))) (q (q (q (q (w 0x1d7c3ba8767036a 0x36404181c10072 0x80c015802f0286 0xfc05780a30246) (w 0xe6061801d012a 0x151c27584e30115 0x38c0e0872b092a 0x1da43c6883b0106)) (q (w 0xbc06180391002 0x28c09182030056 0x7404a803f015e 0x1cc23e81dc8073) (w 0x238c51181e700ee 0x3d41ec81690636 0x6f403681db04b6 0x90401d83dd03be))) (q (q (w 0x17c03e81ad0156 0x21ea02ac241037a 0x105404480430516 0x2ac12d869302d2) (w 0x54412081bd00be 0x9040d681f90072 0x325463140778072 0x76c1ee80f70796)) (q (w 0x1f401d8b3b00aa 0x2ac00e802f00ee 0xe412081bd00be 0xec01f80ae8077) (w 0x1400e80390156 0x1d7407280928073 0x5044c180010ee6 0x49401c802f000e)))) (q (q (q (w 0x1fc0f1403b8072 0x98c01f805585c6 0xe400e803b00bf 0xd402187688073) (w 0xe40d3806d0ee6 0xbc03c802f000e 0x5401c40358072 0x541318054802b)) (q (w 0x5600e8035007e 0x236c24780f50309 0x11400a401d8262 0x1e34496874c806b) (w 0x1843b64039885a 0xbc00380151c1e 0x21b4021884e8077 0x5429b81930bca))) (q (q (w 0x15609680a6808b 0x139c4208b1710dd 0x64c2f2886d109e 0x15413381c1002a) (w 0xec022800d0016 0x11401d8055118a 0x1b7c18787548017 0x7ec02181c30452)) (q (w 0x1e340938300801b 0x34022c1a714a2 0xbc01d827514a2 0x2e005800f034e) (w 0x1d9c3ba829f096d 0x1dc43af875d0ed2 0x11aa006c02f000e 0xee01787ed007a)))))) (q (q (q (q (q (w 0x284505845f00b1 0x84367841f094e 0x2c00a846b0bc2 0x543db8295001a) (w 0x8601d800d0016 0xbc01082530fe1 0x137c0624021802a 0x215403480290136)) (q (w 0x84560862d05ce 0x86006800b000a 0x2c08c802f169d 0x1d44f5810280ab) (w 0xe4c0f38a23069e 0x87c0cf86e3029e 0x153446880f7079a 0x12ac21582c7143a))) (q (q (w 0xa4098894514e6 0x34005802f07ce 0x37940db87388053 0x10a40b4830f1b7e) (w 0xc844d48261094e 0x343db80151092 0x2c08c80290382 0x23ba02cc02100aa)) (q (w 0xc743a581cd0fee 0x339c1198db103a2 0x5440e0805906c6 0x154005800d0052) (w 0x27440940558042 0x1edc02a80170036 0xa40e0800d0016 0x33ec48b40558042)))) (q (q (q (w 0x1caa02cc1cd17c2 0x215c1b180590926 0xbc02a87e50112 0x3401481510f6e) (w 0x15622280210016 0x2f40c582d11b7d 0x215462884950642 0x7040a88055108e)) (q (w 0x342b887b70052 0x86002800b0042 0x26c0b18be104a1 0x942014c1a702c2) (w 0x1560d381bf0656 0x5bc214847d0db9 0x15467d87f70812 0x840d38a51088a))) (q (q (w 0x2e017800b001a 0x1f4c3e8863306e9 0x12843f54021802a 0x540a28059805e) (w 0x2b4431980d280c3 0x840308015006a 0xd605b80148043 0x12030c0910d85)) (q (w 0x18d401a40218042 0xf9c14886e280d3 0x1f8c01d894b083a 0xbc3ee87e50fe6) (w 0x2b2036c0210016 0x33420c80610882 0x1f2c03481c1083a 0x2c01580150f86))))) (q (q (q (q (w 0x36440040618042 0xd6c0c4805a80d3 0x2b40f280570702 0x1b8c2208469087a) (w 0xf9c034841d0832 0x18d40e08b31019a 0xbc2f082a50352 0x84005802b002a)) (q (w 0x210a034c06100da 0x1a44288875042e 0x184146806100da 0x186002801500da) (w 0xd4c22386e303bd 0x184c07f8e110082 0xac1e18207022e 0xf5c2f8800f034e))) (q (q (w 0x1061cf833f0d4e 0xbc3f6803d06d1 0x6e413c8850807b 0x8c01e8635002a) (w 0xf6030802f021a 0x1dbc3b485e10595 0x5431a802d007a 0xbc03086d90046)) (q (w 0x18cc141402d800a 0x1f4201ec02f0fd6 0x21ba030c01502e6 0x2102034c01504ee) (w 0x11ac319884f04f6 0x1a4054805906c6 0x16600a802f00c2 0x1f2c6a7882901a9)))) (q (q (q (w 0x35c3f940618382 0x394c20282e480d3 0x7042f5885700db 0x358203ac00b012e) (w 0xd8c19c8705089e 0x184034807504de 0x18d42ce83bd0476 0x13402c80970382)) (q (w 0xbc005802d002a 0x3043ba4059800a 0xbc3af875d0016 0x1dd202cc0590ed2) (w 0x17940674025804a 0x1c4231818c80c3 0x66414d82e3060a 0x3842cf8df51b1e))) (q (q (w 0x11f46eb80410b3a 0xe7c2f886a7067e 0xb400a804d005e 0xb602c81a70016) (w 0x10625c89db0d9d 0x280c34a81d317c1 0x21d429087930642 0x284505813f1086)) (q (w 0xec01a8041083e 0x54143802b0172 0xbc010800b005a 0xd41ba8048806b) (w 0x4ea01ac02d002a 0x1ec2a680490422 0x18c1638a73048e 0x18d40e083e70262))))))) (q (q (q (q (q (q (w 0x5401780350cde 0x2c01680b90042 0x32426c4021800a 0x5404b81310412) (w 0x2c015802d0042 0xc841de8dce806b 0x7041b485e50fd6 0x1fcc3f18521006a)) (q (w 0x840028015005e 0x8b466840358016 0x174c23a81d70c12 0x61404d80370832) (w 0x25c0988543003a 0xac00a802f0982 0x21ba00ec00b005a 0x741ea403780c2))) (q (q (w 0x38a01dc021000a 0x123c17680f5033a 0x8ec09385210642 0x179440386b11082) (w 0x5413a80370076 0x84016801d0056 0xa4c3e440378016 0x17ac036403b8fb2)) (q (w 0x117402881a48083 0x24543c4841f02d6 0x2ffc382404d888a 0x1ca4274804d061e) (w 0x10433a82991352 0xcb41de823b0076 0xac00a8035006e 0x1400e81c10c6a)))) (q (q (q (w 0x760058021005a 0x1c1a01ac061109d 0xde3c6819117fe 0x49c4b18db31891) (w 0x215c01a859d006e 0xbc00e87cb0fca 0xac0168021002a 0xcb40fb400b8016)) (q (w 0x2f7c0688bcc802b 0x33ec3fb8409008a 0x294402a802902ea 0xbc016800b034e) (w 0x6000803c8017 0x11ac319841b0ed9 0x1d843b7877506c6 0x2c01782970006))) (q (q (w 0x9bc0e3401d8002 0x7cc037893716ce 0x2c000801d0cde 0xbc0bc401d800a) (w 0x1f8a014c00b0043 0x7543f9802b86ee 0xb6005802f0fca 0x1d8c23282a50301)) (q (w 0xb4001876f0ed2 0xbc005801d1bc6 0x137c62980c6803b 0x15345cb84d90092) (w 0x54c09885430282 0xb6005802f0982 0xd600e8001011e 0x2d9c2ef8085018d))))) (q (q (q (q (w 0x4005802f006a 0x1b3c3db8386806b 0x21cc024825502ca 0x2c01682e7006a) (w 0x196a016c001003a 0x1f442fa886f1b66 0x4e42358ad90c66 0xb401f80010016)) (q (w 0x209a01ac01d0262 0x314c14e87c50f26 0x136406e84df01da 0x37c10d854d016a) (w 0x400580350282 0x74098802d007e 0x8541b98270806b 0xd45b385df017e))) (q (q (w 0x400e800b0266 0x128c437402d805a 0x7cc3fa80ca806b 0x11ac0378b670bbe) (w 0x2c01681c10c6a 0x47411f40018002 0x2e5c0a08814805b 0xde00581330262)) (q (w 0x2c410823110d1 0x402480370382 0x594367403b803a 0x12401d81410f6e) (w 0x213a000c01d0002 0x5fa01dc00b0296 0x7bc013831d0132 0xdc12b88550076)))) (q (q (q (w 0xf5401787e50262 0x2c000885100d6 0x2c1f48001803a 0x1f5c3cd810e804f) (w 0x153c31689490c66 0x2c000802f004e 0xbc0058086804f 0xee01787f30fc6)) (q (w 0x9fc17089db0629 0x4c45cb8247008e 0x1f1410982f8807b 0x29ba020c00b005e) (w 0x17d452d404593b6 0x97c0208465008a 0x4c40058de3007a 0x4013803b054a))) (q (q (w 0xdfc0e04027803a 0x46f1802f004e 0x57c1aa40278016 0x9f446d88bf0077) (w 0x1243f68a03190e 0x874225403d8262 0x1064108de30d3e 0x10413e88bf0685)) (q (w 0x4c412383d3007a 0x1f4c01787ed0002 0x9c005801d0092 0x70431a8280804f) (w 0x4013800b1bc6 0x1c1c040844a804f 0xf640c8de30d3e 0xf2020c3ad0e99)))))) (q (q (q (q (q (w 0x97c13e824707a6 0x2c3e581310082 0xbc3f282a5003a 0xf54000802710a2) (w 0x1400580011bc6 0x7600583868003 0x9aa013c12d0269 0xcc5cb403d825a)) (q (w 0x4c40888247102a 0x60a019ce0b0016 0x1c49b8001001e 0x72020c00b005e) (w 0x76000800f118a 0x8dc0f080e904a1 0x69c32c809f005a 0xa9424487e4808b))) (q (q (w 0x97c65382110096 0x57c03d805702de 0x69c01788fb17c2 0x4011800b1bc6) (w 0xc3c4968428808f 0x94402380048097 0x1964025802f008a 0x4020801d034e)) (q (w 0x1c840948228803b 0x4011800b005e 0x9cc428401d803a 0x1c3b781a70cb2) (w 0x2142020c001005e 0x1fb4020870d0396 0x1cca020c001005e 0x2343a88be10376)))) (q (q (q (w 0x69c32c86cf0096 0x1edc36740458092 0x16ec47d8be100ae 0x1dbc0248041008a) (w 0xbc003801d0fda 0xa3a00ec001034e 0x2c23d867b0bbe 0x106002802f0002)) (q (w 0x2f8468480571a49 0xe2022c33f11f6 0x5d418781630392 0x1964022812b04a2) (w 0x23bc0ca4039834e 0xcfc08e8be103b2 0x10b467d8dbf02d6 0x69c0178039037e))) (q (q (w 0x400e80410073 0x5c0d081aa803b 0x74008801b0016 0x203c00080230c62) (w 0x3bc4034047803a 0x2f8403d80b10486 0x69c1d281c50e46 0xec400883b70046)) (q (w 0x3f2024c7f5002e 0x2f84201831900f6 0x5c19f811d005a 0x724400402d8036) (w 0x124023802d0e46 0x2c00b81a10082 0x69c40480110036 0x74000802f0fba))))) (q (q (q (q (w 0x7600580a48003 0xb6005802f0005 0x1644017800b0489 0x2432020c02f0fd6) (w 0x14033836304f6 0x10401688d7135e 0x2c25640418016 0x10400e4047805e)) (q (w 0x76020876d0b22 0xaa020c05f0001 0x1fcc1bd8b0308be 0x401780291296) (w 0x74020802f0fca 0x36c0164029801a 0x2c01780410052 0x2014c01d001a))) (q (q (w 0x1d74006801d004a 0x76014802f0ebe 0x2cc011863502a9 0x96017801d0016) (w 0x8c012897306d1 0x632011c00b003a 0xc4c231810500e2 0x167c6fa8c4903d2)) (q (w 0xbc1cf85f1067e 0x8c2ce801d034e 0x56c002800d0002 0x6a4456400d803a) (w 0x740ab88ec803b 0x27c408d843b1352 0x14dc005802f044e 0x41c12680e7023e)))) (q (q (q (w 0x4039800d0132 0xaa42e782a0803b 0x14c430e846d064e 0xeec38382f91a6e) (w 0x1f9442a874d10ae 0x2c1a087cb0f16 0xbc02d80010bd6 0xb44021878c8047)) (q (w 0x7346df81af19f6 0x3aa012c11d04ba 0x8c58e81c10266 0x94017805b0016) (w 0x66c3954023823a 0x1f2c3f2885510ae 0x8c005802f0692 0xa0200ec00d003a))) (q (q (w 0x740058dcb0a6e 0x3411c8000803b 0x4f428883ee8047 0x2a4c2db860d0176) (w 0x8340bd85a10676 0x37c2a6801901e2 0x45421481270436 0x4005820502ca)) (q (w 0x8c0a0800d0f6e 0x252419b4023803a 0x2c01787c112fe 0x1d5402e887a804b) (w 0xa631687d7108e 0x84c68582850921 0x11ac2f387c51bde 0x2c01780250052))))))))) (q (q (q (q (q (w 0x743db804b0046 0x179c097401d801a 0x963e5881910aa 0x76011800b003a) (w 0x119c12f8a99048d 0x3ec014815d0262 0x11ac31682e70a9e 0x7400680230016)) (q (w 0x1f143de88268053 0xbc014897f0bce 0x9400e80230016 0x63a00ec00b0046) (w 0xf40178cfb049e 0x8f2011c1a7001a 0x8c0068001005e 0xb9c0104023803a))) (q (q (w 0x74011800b001e 0x196449688a68043 0x960d3842d0256 0x8940068b990851) (w 0x9408e8dbf02d6 0x97c00782e7005e 0x74011800d0016 0xc3440b40218042)) (q (w 0x1f143a389fd104e 0x84011800b0bce 0x3c17380230d06 0x11200ec02f003a) (w 0x3cc2374021839a 0x7c40fa82010366 0x33ec127877f03fe 0xe4013803f005e)))) (q (q (q (w 0x2382011c00d003a 0x239424284db0ca2 0x114c0a482890416 0x234424c854d0032) (w 0x9744e1801f02d2 0x2c2608131006e 0x4013803f0082 0x3401181cf003a)) (q (w 0x74020849d0033 0x640328258803f 0x26bc01381fd0042 0xe40058041003e) (w 0x42a00cc01d001a 0x3846e180bb1bce 0x6944b1804f05c6 0x5ac2ce83e3043e))) (q (q (w 0x4c459d8185172e 0x2c12f800104fa 0x1e0c11886b0803f 0x70431a80468047) (w 0x143c51d4025803e 0x16cc58187910176 0x167400a892d0062 0xbc010801f004a)) (q (w 0x2c12f801d0002 0x11aa00ac019001a 0x543db8dcb0066 0x56006800b0032) (w 0xd200cc00b0645 0x186c4d4805b056a 0xbc11a84df1572 0xb6400c824d0016))))) (q (q (q (q (w 0x5b401c811d04ca 0x7400a800102fa 0x36641114019801a 0x1f2c3a6878d06c2) (w 0xb6400c87e504ae 0x9c017811d04ca 0x66006801d002a 0xdc4e180f70455)) (q (w 0x9c005802f0262 0x37bc63f8816803f 0x70400587c51352 0x3e44374021803e) (w 0x841ea80650bc6 0x54005801f0382 0x1272010c019001a 0x54005801f135e))) (q (q (w 0x1040108019001a 0x2c1128019803a 0x65401d88da803f 0x4443f587d112f2) (w 0x7c70586330262 0x6400a800b005e 0x3c24e401f801a 0x640058dcb003e)) (q (w 0x68c00980b0801f 0x2c01781e70442 0xa6440c40138262 0x179c3e28827102e) (w 0x2c017846b12fe 0x400e8019001e 0xe2416482e2803f 0x70409889630012)))) (q (q (q (w 0x42ce801f0c6a 0x4c006801d001e 0x7c31a81c102da 0x5400e800d0f6e) (w 0x7401c800f0032 0x1d82002c005001a 0x1f7400583d70006 0x8a001c005005e)) (q (w 0x6c59d81c10016 0x260028011002e 0x1c2f1832d100d 0x401787610006) (w 0xe00580050fea 0x14c40740078012 0x704003832d01de 0xedc00080031676))) (w 0x6c00b83b10022 0x580050fea 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h91 h95 h112 h117 h125 h128 h143
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2400306 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4086 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z903 82),(R u98 Z1827 98),Z2904⟩,⟨Z310,Z1126,Z2056,(R u63 Z3267 63)⟩,⟨Z489,(R u82 Z1331 82),Z2253,Z3906⟩,⟨Z714,(R u63 Z1563 63),Z2636,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z960 91),(R Z1900 u109 109),Z2969⟩,⟨Z341,Z1187,(R (R Z2116 u109 109) u121 121),Z3491⟩,⟨(R u91 Z546 91),Z1407,Z2332,Z3926⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2680,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z185,(R Z4127 u109 109),Z185,Z185⟩,(R u82 Z1008 82),(R u98 Z1950 98),Z3081⟩,⟨Z382,Z1217,Z2170,Z3644⟩,⟨Z594,Z1432,(R u63 Z2392 63),(R Z3945 u93 93)⟩,⟨Z792,(R u98 Z1731 98),(R u125 (R u117 Z2744 117) 125),(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4148 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1081 18),Z2013,(R (R Z3199 u61 61) u190 190)⟩,⟨Z406,(R (R Z1286 u93 93) u121 121),Z2224,Z3823⟩,⟨Z621,Z1503,(R u34 (R u18 Z2551 18) 34),Z3968⟩,⟨(R Z825 u112 112),Z1779,(R u63 Z2815 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4096,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z318,(R Z1154 u151 151),(R Z2062 u112 112),(R u63 Z3271 63)⟩,⟨Z501,(R u91 Z1369 91),Z2265,Z3911⟩,⟨Z721,Z1606,(R (R Z2645 u119 119) u123 123),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4114 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z966,(R u34 Z1911 34),(R (R Z3013 u121 121) u126 126)⟩,⟨Z345,Z1196,(R u34 Z2132 34),Z3521⟩,⟨Z551,Z1413,Z2339,(R Z3930 u109 109)⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2691,Z4021⟩⟩,⟨⟨⟨Z194,(R (R Z4132 u109 109) u126 126),Z194,Z194⟩,(R u82 Z1012 82),(R Z1982 u167 167),(R Z3092 u188 188)⟩,⟨Z388,Z1224,(R Z2193 u171 171),Z3665⟩,⟨Z600,Z1438,(R u63 Z2399 63),Z3950⟩,⟨Z796,(R u98 Z1737 98),Z2753,(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,(R u18 Z1089 18),Z2021,(R u63 Z3234 63)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2230,Z3855⟩,⟨Z645,Z1510,(R u98 (R u82 Z2577 82) 98),(R Z3972 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R Z2829 u53 53),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4101 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z917,(R u98 Z1841 98),Z2922⟩,⟨Z330,Z1167,Z2068,Z3317⟩,⟨Z513,(R (R u91 Z1388 91) u95 95),(R Z2275 u112 112),Z3916⟩,⟨Z725,(R Z1629 u160 160),Z2655,Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),(R u63 Z3024 63)⟩,⟨Z349,Z1202,(R u98 Z2152 98),Z3613⟩,⟨(R u91 Z557 91),(R u91 Z1423 91),Z2349,Z3934⟩,⟨Z783,(R u98 (R u65 Z1689 65) 98),Z2699,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4137 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,Z1991,Z3117⟩,⟨Z398,Z1228,Z2200,Z3769⟩,⟨Z611,Z1453,Z2448,Z3957⟩,⟨Z806,(R u98 (R Z1745 u66 66) 98),(R Z2778 u53 53),(R Z4059 u93 93)⟩⟩,⟨⟨⟨Z288,(R Z4162 u121 121),Z288,Z288⟩,(R u82 Z1108 82),Z2029,(R u63 Z3242 63)⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),Z2236,Z3895⟩,⟨(R (R Z669 u93 93) u109 109),Z1538,Z2594,(R Z3978 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1795,Z2869,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4105 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z948 91),(R u117 Z1881 117),(R (R Z2938 u61 61) u185 185)⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),Z2094,Z3328⟩,⟨Z542,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2302 u61 61) u173 173),Z3921⟩,⟨Z761,Z1644,Z2670,(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4123 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R Z3042 u27 27)⟩,⟨Z353,Z1213,(R u98 Z2160 98),Z3637⟩,⟨Z585,(R u91 Z1427 91),(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z3939 u126 126)⟩,⟨Z787,(R u34 Z1719 34),(R u125 (R u117 Z2734 117) 125),Z4030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1059 117),(R (R Z2008 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨Z402,Z1235,(R (R Z2219 u111 111) u123 123),Z3800⟩,⟨Z615,(R (R Z1473 u61 61) u157 157),(R Z2460 u176 176),Z3962⟩,⟨Z814,Z1769,Z2795,(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4166 u121 121) u126 126),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1115 82),Z2043,(R u63 Z3246 63)⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2242,Z3900⟩,⟨(R Z694 u142 142),(R (R Z1550 u93 93) u126 126),(R Z2616 u179 179),(R Z3985 u93 93)⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),(R Z2884 u184 184),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4090,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z906 82),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128)⟩,⟨Z314,Z1129,(R Z2058 u112 112),(R u63 Z3268 63)⟩,⟨Z491,(R u82 Z1332 82),Z2257,Z3907⟩,⟨Z718,(R u63 Z1568 63),(R (R Z2641 u119 119) u123 123),Z3994⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4111 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z961 91),Z1905,Z2971⟩,⟨Z342,Z1190,Z2117,Z3495⟩,⟨Z547,Z1410,Z2333,Z3927⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),Z2681,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4129 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z1955,Z3086⟩,⟨Z385,Z1218,Z2173,Z3649⟩,⟨Z596,Z1433,(R u63 Z2394 63),Z3946⟩,⟨Z793,(R u98 Z1732 98),(R u117 Z2745 117),(R Z4052 u93 93)⟩⟩,⟨⟨⟨Z244,Z4150,Z244,Z244⟩,(R u18 Z1082 18),Z2016,(R (R Z3200 u61 61) u190 190)⟩,⟨(R u1 Z414 1),Z1288,Z2227,Z3848⟩,⟨Z622,Z1504,(R u34 (R u18 Z2557 18) 34),Z3969⟩,⟨(R Z826 u112 112),Z1780,(R u63 Z2823 63),(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4097 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z320,Z1156,(R Z2063 u112 112),(R u63 Z3272 63)⟩,⟨(R Z509 u66 66),(R u91 Z1370 91),Z2269,Z3912⟩,⟨Z722,Z1607,(R (R Z2646 u119 119) u123 123),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4115 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u34 Z1916 34),(R (R Z3016 u121 121) u126 126)⟩,⟨Z346,Z1197,(R u98 Z2145 98),Z3553⟩,⟨(R u91 Z554 91),Z1414,Z2341,(R Z3931 u112 112)⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),Z2695,Z4022⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4133 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,(R Z1983 u167 167),(R Z3093 u188 188)⟩,⟨Z391,Z1225,(R Z2195 u171 171),Z3729⟩,⟨Z606,Z1439,(R u63 Z2401 63),(R Z3951 u109 109)⟩,⟨Z797,(R u98 Z1739 98),Z2767,(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4155 u121 121),Z281,Z281⟩,(R u18 Z1094 18),Z2025,(R u63 Z3235 63)⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2232,Z3856⟩,⟨Z646,Z1513,(R u98 (R u82 Z2583 82) 98),Z3974⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2859,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4102 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,Z1850,(R (R Z2933 u61 61) u185 185)⟩,⟨Z331,(R Z1176 u95 95),Z2070,Z3318⟩,⟨Z519,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2297 u61 61) u173 173),(R Z3917 u126 126)⟩,⟨Z751,(R Z1630 u160 160),Z2656,Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u98 Z1936 98),(R u63 Z3029 63)⟩,⟨Z350,Z1210,(R u98 Z2154 98),Z3632⟩,⟨(R u91 Z558 91),(R u91 Z1424 91),Z2355,Z3936⟩,⟨Z784,(R u98 (R u65 Z1692 65) 98),(R u125 (R u117 Z2731 117) 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4138 u112 112) u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1046 u53 53),Z1997,(R (R Z3118 u123 123) u128 128)⟩,⟨Z399,Z1229,Z2205,Z3793⟩,⟨Z612,(R (R Z1469 u61 61) u157 157),(R Z2456 u176 176),(R Z3958 u121 121)⟩,⟨Z808,Z1746,(R u117 Z2782 117),(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4163,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),Z2031,(R u63 Z3243 63)⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2239,Z3896⟩,⟨(R (R Z670 u93 93) u109 109),Z1540,Z2595,Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),Z1796,(R Z2880 u184 184),(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1882,Z2965⟩,⟨Z335,(R (R Z1181 u95 95) u119 119),(R (R Z2111 u109 109) u121 121),Z3357⟩,⟨Z543,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2329,Z3922⟩,⟨(R Z771 u95 95),Z1646,Z2671,Z4013⟩⟩,⟨⟨⟨Z172,(R (R Z4124 u109 109) u112 112),Z172,Z172⟩,(R u82 Z999 82),(R u98 Z1943 98),Z3071⟩,⟨(R Z377 u136 136),Z1214,(R u98 Z2161 98),Z3639⟩,⟨(R Z588 u140 140),(R u91 Z1428 91),(R u63 Z2385 63),Z3940⟩,⟨Z789,(R u34 Z1723 34),(R u125 (R u117 Z2735 117) 125),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4145,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u117 Z1065 117),(R (R Z2009 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨Z403,Z1254,(R (R Z2221 u111 111) u123 123),Z3813⟩,⟨Z616,Z1500,Z2488,Z3963⟩,⟨Z815,Z1770,(R Z2805 u126 126),Z4065⟩⟩,⟨⟨⟨Z300,(R Z4167 u126 126),Z300,Z300⟩,(R u82 Z1119 82),Z2044,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z459,(R u82 Z1325 82),Z2243,(R Z3902 u93 93)⟩,⟨Z700,(R (R Z1551 u93 93) u126 126),(R Z2619 u179 179),(R Z3986 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2897,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z907 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z315,Z1133,(R Z2059 u112 112),(R u63 Z3269 63)⟩,⟨Z497,(R u82 Z1334 82),Z2258,(R Z3908 u109 109)⟩,⟨Z719,(R u63 Z1569 63),(R (R Z2642 u119 119) u123 123),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u34 Z1906 34),Z2989⟩,⟨Z343,Z1191,(R u34 Z2126 34),Z3496⟩,⟨(R u91 Z548 91),Z1411,Z2335,Z3928⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2682,Z4019⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4130 u109 109) u121 121),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z1958,Z3087⟩,⟨Z386,Z1222,(R Z2191 u171 171),Z3661⟩,⟨Z598,Z1436,(R u63 Z2396 63),Z3948⟩,⟨Z794,(R u98 Z1735 98),(R u125 (R u117 Z2746 117) 125),(R Z4053 u93 93)⟩⟩,⟨⟨⟨Z275,(R Z4151 u126 126),Z275,Z275⟩,(R u18 Z1083 18),Z2019,(R (R Z3201 u61 61) u190 190)⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2228,Z3849⟩,⟨Z628,Z1507,(R u34 (R u18 Z2560 18) 34),Z3970⟩,⟨(R Z828 u112 112),Z1781,(R u63 Z2824 63),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R u98 Z1839 98),(R Z2911 u128 128)⟩,⟨Z328,Z1158,Z2064,(R u63 Z3273 63)⟩,⟨(R Z510 u66 66),(R u91 Z1375 91),(R Z2270 u112 112),Z3914⟩,⟨Z723,Z1617,Z2647,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R u63 Z3019 63)⟩,⟨Z347,Z1199,(R u98 Z2148 98),Z3561⟩,⟨(R u91 Z555 91),(R Z1418 u27 27),Z2343,Z3932⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z2696,Z4023⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4134 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,Z1985,(R Z3094 u188 188)⟩,⟨Z392,Z1226,(R Z2196 u171 171),Z3745⟩,⟨Z607,Z1440,(R u63 Z2402 63),(R Z3952 u112 112)⟩,⟨Z804,(R u98 Z1740 98),Z2768,(R Z4057 u93 93)⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,(R u82 Z1103 82),Z2026,(R u63 Z3236 63)⟩,⟨(R u65 Z440 65),(R u18 Z1305 18),Z2233,Z3866⟩,⟨(R (R Z667 u93 93) u109 109),Z1515,(R u98 (R u82 Z2586 82) 98),Z3975⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2862,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,Z1852,(R (R Z2934 u61 61) u185 185)⟩,⟨Z332,(R (R Z1177 u95 95) u119 119),Z2076,Z3325⟩,⟨Z539,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z2299 u61 61) u173 173),Z3918⟩,⟨Z752,(R Z1631 u160 160),Z2664,Z4010⟩⟩,⟨⟨⟨Z139,(R Z4121 u121 121),Z139,Z139⟩,(R u18 Z986 18),(R u98 Z1937 98),(R u63 Z3030 63)⟩,⟨Z351,Z1211,(R u98 Z2157 98),Z3633⟩,⟨Z560,(R u91 Z1425 91),(R (R (R Z2376 u109 109) u112 112) u126 126),(R Z3937 u121 121)⟩,⟨Z785,(R u98 (R u65 Z1694 65) 98),(R u117 Z2732 117),Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4139 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨Z400,Z1231,Z2211,Z3794⟩,⟨Z613,(R (R Z1470 u61 61) u157 157),(R Z2458 u176 176),Z3959⟩,⟨Z809,Z1752,(R u117 Z2783 117),(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4164 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z2040,(R u63 Z3244 63)⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2240,Z3897⟩,⟨Z671,(R (R Z1548 u93 93) u126 126),Z2602,(R Z3980 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R Z2881 u184 184),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4107,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u91 Z951 91),(R u117 Z1888 117),Z2966⟩,⟨Z336,Z1182,(R Z2112 u109 109),Z3488⟩,⟨(R u91 Z544 91),Z1394,Z2330,(R Z3924 u93 93)⟩,⟨(R Z772 u111 111),Z1649,Z2678,Z4014⟩⟩,⟨⟨⟨Z175,(R Z4125 u109 109),Z175,Z175⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z3074⟩,⟨(R Z378 u136 136),Z1215,(R u98 Z2163 98),Z3641⟩,⟨(R Z590 u140 140),(R u91 Z1429 91),(R u63 Z2388 63),Z3942⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R u117 Z2736 117),Z4032⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4146,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u93 93),(R (R Z2010 u111 111) u119 119),Z3197⟩,⟨Z404,(R Z1259 u27 27),(R (R Z2222 u111 111) u123 123),Z3816⟩,⟨Z617,Z1501,(R Z2511 u53 53),(R Z3965 u93 93)⟩,⟨Z817,Z1777,(R u63 Z2811 63),Z4066⟩⟩,⟨⟨Z308,(R u82 Z1120 82),Z2047,(R u63 Z3265 63)⟩,⟨Z462,(R u82 Z1328 82),Z2247,Z3903⟩,⟨Z703,(R u63 Z1557 63),Z2624,Z3987⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),Z2898,(R Z4084 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z909 82),(R u98 Z1836 98),(R Z2908 u119 119)⟩,⟨Z317,(R Z1153 u151 151),(R Z2061 u112 112),(R u63 Z3270 63)⟩,⟨Z498,Z1337,Z2259,(R Z3909 u112 112)⟩,⟨Z720,(R u63 Z1573 63),(R Z2644 u123 123),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4113 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z963 91),(R u34 Z1910 34),Z3007⟩,⟨Z344,Z1192,(R u34 Z2131 34),Z3498⟩,⟨(R u91 Z550 91),Z1412,Z2337,Z3929⟩,⟨Z777,(R (R Z1657 u95 95) u128 128),Z2690,Z4020⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4131 u109 109),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1011 82),Z1961,Z3091⟩,⟨Z387,Z1223,(R Z2192 u171 171),Z3663⟩,⟨Z599,Z1437,(R u63 Z2398 63),Z3949⟩,⟨Z795,(R u98 Z1736 98),(R (R u117 Z2749 117) u119 119),(R Z4054 u93 93)⟩⟩,⟨⟨⟨Z276,(R Z4152 u126 126),Z276,Z276⟩,(R u18 Z1087 18),Z2020,(R u63 Z3233 63)⟩,⟨(R Z429 u137 137),(R u18 Z1297 18),Z2229,Z3854⟩,⟨Z634,Z1509,(R u34 (R u18 Z2561 18) 34),(R Z3971 u109 109)⟩,⟨(R Z829 u112 112),Z1789,(R u63 Z2826 63),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2916⟩,⟨Z329,Z1161,Z2065,(R u63 Z3274 63)⟩,⟨Z512,(R u91 Z1381 91),(R Z2271 u112 112),(R Z3915 u121 121)⟩,⟨Z724,(R Z1628 u160 160),Z2652,Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u34 Z1922 34),(R u63 Z3023 63)⟩,⟨Z348,Z1200,(R u98 Z2151 98),Z3582⟩,⟨Z556,(R u91 Z1421 91),Z2345,Z3933⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z2697,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4135 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1025,Z1988,(R Z3096 u188 188)⟩,⟨Z395,Z1227,Z2198,Z3756⟩,⟨Z610,Z1446,Z2446,Z3955⟩,⟨Z805,(R u98 Z1742 98),(R Z2776 u53 53),(R Z4058 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z4157 u126 126),Z287,Z287⟩,(R u82 Z1107 82),Z2028,(R u63 Z3241 63)⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2235,Z3868⟩,⟨(R (R Z668 u93 93) u109 109),Z1516,(R u98 (R u82 Z2587 82) 98),Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),Z1794,Z2863,(R Z4076 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4104 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z941 u27 27),(R Z1875 u53 53),(R (R Z2935 u61 61) u185 185)⟩,⟨Z333,(R (R Z1179 u95 95) u119 119),Z2083,Z3327⟩,⟨(R u91 Z541 91),(R (R u91 Z1391 91) u123 123),(R (R Z2300 u61 61) u173 173),Z3919⟩,⟨Z755,Z1643,Z2665,(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,(R u82 Z997 82),(R u98 Z1938 98),(R u63 Z3035 63)⟩,⟨Z352,Z1212,(R u98 Z2158 98),Z3635⟩,⟨Z565,(R u91 Z1426 91),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3938⟩,⟨Z786,(R u98 (R u65 Z1695 65) 98),(R u117 Z2733 117),Z4028⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4140 u112 112) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u117 Z1053 117),(R Z2006 u111 111),(R (R Z3120 u123 123) u128 128)⟩,⟨Z401,Z1234,(R (R Z2217 u111 111) u123 123),Z3799⟩,⟨Z614,(R (R Z1471 u61 61) u157 157),(R Z2459 u176 176),(R Z3960 u126 126)⟩,⟨Z811,Z1763,(R u117 Z2789 117),(R Z4063 u93 93)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4165 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),Z2041,(R u63 Z3245 63)⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2241,Z3899⟩,⟨Z674,(R (R Z1549 u93 93) u126 126),(R Z2615 u179 179),Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R Z2883 u184 184),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z952 91),(R u117 Z1894 117),Z2968⟩,⟨Z340,Z1184,(R (R Z2115 u109 109) u121 121),Z3489⟩,⟨Z545,Z1406,Z2331,Z3925⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1653 u95 95),Z2679,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z184,(R Z4126 u109 109),Z184,Z184⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z3075⟩,⟨Z380,Z1216,Z2166,Z3642⟩,⟨Z593,(R u91 Z1430 91),(R u63 Z2390 63),Z3943⟩,⟨Z791,(R u98 Z1730 98),(R u125 (R u117 Z2743 117) 125),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4147 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z2011,(R (R Z3198 u61 61) u190 190)⟩,⟨Z405,(R u91 Z1264 91),Z2223,Z3820⟩,⟨Z618,Z1502,(R Z2538 u121 121),Z3966⟩,⟨Z820,Z1778,(R u63 Z2814 63),Z4067⟩⟩,⟨⟨Z309,(R u82 Z1121 82),Z2053,(R u63 Z3266 63)⟩,⟨Z486,(R u82 Z1329 82),Z2252,Z3905⟩,⟨Z707,(R u63 Z1562 63),Z2630,Z3988⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2901,(R Z4085 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
