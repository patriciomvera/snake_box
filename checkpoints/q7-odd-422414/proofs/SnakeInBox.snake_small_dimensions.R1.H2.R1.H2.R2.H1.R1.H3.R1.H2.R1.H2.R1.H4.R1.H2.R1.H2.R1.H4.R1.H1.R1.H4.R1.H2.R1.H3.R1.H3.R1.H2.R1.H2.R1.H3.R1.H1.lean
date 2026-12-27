import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (lf 1008894837821472912) (lf 1663051) (lf 132506722107568)) (node (node (lf 112709673787531) (lf 11677646894) (lf 112709673787531) (lf 112709673787531)) (lf 129204361732267) (lf 132506252353741) (lf 1794235)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 11289920812058490978322) (lf 1008925627771322520) (lf 3326259)) (node (lf 102815008776339) (lf 4094124077) (lf 2007269) (lf 3539307))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 1482915) (lf 7315529805) (lf 1099011914909499570)) (node (node (lf 43432789794823) (lf 12483076154) (lf 43432789794823) (lf 43432789794823)) (lf 4094009357) (lf 133605361361107) (lf 3326211)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 7852171285) (lf 68725718605901) (lf 3547567)) (node (lf 6936696433977169445004) (lf 175925887434800) (lf 108807456308923179341512744) (lf 3309943))) (node (node (node (lf 40133852274697) (lf 136350046027806) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427527) (lf 1504246261309030414) (lf 991335)) (node (node (lf 113810124955783) (lf 16241279043) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417102) (lf 14832836821) (lf 3277083)) (node (node (lf 84628054252200188107210772) (lf 138554706460786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12349489302) (lf 139103322218653) (lf 3539279)) (node (lf 87971601793174) (lf 1876169) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 1335397) (lf 5033385995) (lf 5033385995)) (lf 15637749927) (lf 53331750412305) (lf 136905641107641)) (node (node (lf 6493974569610265067656) (lf 827478) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703085) (lf 53332287348809) (lf 3162407)) (node (lf 32437673631771) (lf 136901614280857) (lf 123709555343520) (lf 3490145)) (node (lf 2214830097) (lf 7047028807) (lf 132507057873069) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440800262) (lf 95667980976156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 99740291179273090748661770) (lf 7852679251)) (node (node (lf 112711552966797) (lf 15369355310) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 123709085524113) (lf 1711436585663037532)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1558296054712647754) (lf 3473723)) (node (lf 120409073901723) (lf 8389107765) (lf 6912794663) (lf 3285391))) (node (node (node (lf 9597689991) (lf 102265185058846) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 15906480331) (lf 68727329415221)) (node (node (lf 96216999387275) (lf 131953878499386) (lf 96216999387275) (lf 96216999387275)) (lf 12684992683) (lf 133055538421906) (lf 3547567)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 16443154611) (lf 68725987057741) (lf 3293509)) (node (lf 8117414155484147122316) (lf 1441184869865881632) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 113813078204559) (lf 843863)) (node (node (lf 7600770206283894702214) (lf 119860592590926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 792729753094504590) (lf 14832803989) (lf 3359007)) (node (lf 119307817394327) (lf 1515577) (lf 9298154428528259072156) (lf 3424599)) (node (lf 1318945) (lf 125358554317000) (lf 129207851638955) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 15704809578) (lf 13624254603) (lf 13624254603)) (lf 15637881001) (lf 62128917192777) (lf 136905573990584)) (node (node (lf 7674638256168252850312) (lf 16107044950) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849709) (lf 66526426882073) (lf 3195179)) (node (lf 32437673615379) (lf 33539064422427) (lf 133606435250403) (lf 3195235)) (node (lf 6509830161) (lf 7047159881) (lf 9298240007368016167116) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 10469687324) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 113813212455051) (lf 7718330419)) (node (node (lf 1171471) (lf 133052584837166) (lf 1171471) (lf 1171471)) (lf 8633913990596238000266) (lf 8855378520966094717072) (lf 16980549853)) (node (node (lf 86321931657363) (lf 15435874405) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 14832853203) (lf 3309885)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 11208351879) (lf 119857371365406) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 14027432077) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 13825065027) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 7852466261) (lf 3244303)) (node (node (lf 10268893331) (lf 131957099724906) (lf 10268893331) (lf 10268893331)) (lf 12685058197) (lf 123709890978005) (lf 3162443)) (node (lf 1288047087694594070) (lf 811075) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 13825761358) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825606697) (lf 114363102445710) (lf 8121131097)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768655502) (lf 5973401623) (lf 3490079)) (node (lf 6789122479188201341064) (lf 8120639529) (lf 1585320401323098144) (lf 3391835)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 62129722712141) (lf 9664503824))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 58827026571307) (lf 132505178595533) (lf 2072811)) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 136904298930389) (lf 3408175)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 1876069) (lf 3211625)) (node (lf 88521357598865) (lf 14564270279) (lf 1657386792527921232) (lf 119856968712216)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 434221) (lf 1053962173263995018) (lf 16443662515)) (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 4094009387) (lf 47834460741651) (lf 3195139)) (node (node (lf 117110136348821) (lf 16108003440) (lf 117110136348821) (lf 117110136348821)) (lf 7852171315) (lf 53332555817037) (lf 3440961)) (node (lf 51131384569877) (lf 1135011022429913260) (lf 127558852591782) (lf 3309941))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 11342766215) (lf 8707854109071898132620) (lf 139104933028021)) (node (node (lf 96217938911371) (lf 1876035) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 14564368595) (lf 3277077)) (node (node (lf 10671546515) (lf 133057014022256) (lf 10671546515) (lf 10671546515)) (lf 12416606359) (lf 139103322218709) (lf 3359055)) (node (lf 88521357582479) (lf 630857) (lf 1925227) (lf 3383707))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 7046766601) (lf 62127843434573) (lf 8120901689)) (node (node (lf 97317584773263) (lf 136353267253326) (lf 97317584773263) (lf 97317584773263)) (lf 3288719401) (lf 12617969311018801217558) (lf 3227941)) (node (lf 7969822190145161576584) (lf 16711622837) (lf 123709890961617) (lf 3318163)) (node (lf 53328528793617) (lf 113263121064070) (lf 110016382146554406048989228) (lf 131951059927056))) (node (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (lf 58827831861259) (lf 114912858284177) (lf 1990875)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 1080961229026328720) (lf 123709622395033) (lf 3162419)) (node (lf 102815008792731) (lf 12550758555) (lf 958565) (lf 3391851)) (node (lf 123705863938201) (lf 15638077641) (lf 132506789224625) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 1008894837687255184) (lf 58829979639883) (lf 1085497268139327664)) (node (node (lf 95118293049483) (lf 119858445107246) (lf 95118293049483) (lf 95118293049483)) (lf 102815948431499) (lf 123709085556881) (lf 1135040162709586106)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 1117012018828214424) (lf 3211577)) (node (lf 120407194820755) (lf 4094124061) (lf 1892455) (lf 3244397))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 1417385) (lf 7315628109) (lf 2007157)) (node (node (lf 43433863667727) (lf 15369453626) (lf 43433863667727) (lf 43433863667727)) (lf 7315365933) (lf 133604958691475) (lf 3350935)) (node (node (lf 17044108140551) (lf 16912449637) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 68725718605853) (lf 3178821)) (node (lf 8117288054694580748428) (lf 175925887434784) (lf 108807751456828358694338600) (lf 3342711))) (node (node (node (lf 9740205152083120300038) (lf 138549069316126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15503515783) (lf 1504245711217672206) (lf 991319)) (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 16443449557) (lf 3375389)) (node (node (lf 84628054252200188107210760) (lf 138555109113976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167016493206) (lf 139103053717661) (lf 3162451)) (node (lf 87971601793166) (lf 1745101) (lf 1630361895557480490) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 1876131) (lf 9597722763) (lf 9597722763)) (lf 12416589993) (lf 62127843434513) (lf 136904835801273)) (node (node (lf 7674566190327676371080) (lf 1876054) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703081) (lf 66526963769431) (lf 3211559)) (node (lf 50029859676187) (lf 136901614182553) (lf 1013430876934635680) (lf 3514795)) (node (lf 6509830173) (lf 4899528713) (lf 139104396091597) (lf 86871619387416)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 811043) (lf 99740291233316286277107722) (lf 7852679219)) (node (node (lf 918820095555379338) (lf 126455514972206) (lf 918820095555379338) (lf 918820095555379338)) (lf 129204361715851) (lf 132505178546321) (lf 1711436585663037500)) (node (node (lf 7748434236364146507923) (lf 133055940280416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16308986035) (lf 1558296054712647706) (lf 3506491)) (node (lf 8043492070650799079562) (lf 8389107757) (lf 128108608643271) (lf 3375473))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 1876141) (lf 13758980237) (lf 68727597867061)) (node (node (lf 113809185431691) (lf 133053390143546) (lf 113809185431691) (lf 113809185431691)) (lf 11611234445) (lf 1744981) (lf 3383707)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 53332555702301) (lf 3342661)) (node (lf 8117414157133615890572) (lf 581699) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 3825541159) (lf 114363102478534) (lf 1684412238985478230)) (node (node (lf 7600842263877932630150) (lf 123159127523406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96768768688294) (lf 16443416725) (lf 3408159)) (node (lf 119309428007063) (lf 3825639449) (lf 1843297) (lf 3473751)) (node (lf 18144022470681) (lf 1630279) (lf 1062978719843958954) (lf 9664380944))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 15637749897) (lf 62127843385361) (lf 1121530463204868280)) (node (node (lf 7674638256168252833928) (lf 16241279062) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 66526963769417) (lf 3244331)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 1053968771944571042) (lf 3309923)) (node (lf 88521357631641) (lf 7047028745) (lf 8855504637150434525356) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 129207314800843) (lf 7718199347)) (node (node (lf 25839664226311) (lf 136351119769646) (lf 25839664226311) (lf 25839664226311)) (lf 8633913991695749628042) (lf 8855446076609772716176) (lf 1139544861982818492)) (node (node (lf 99516339658901) (lf 15436914790) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 990912328639266970) (lf 3350935)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 127558852821190) (lf 3506545))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (lf 10847144904496058220550) (lf 15906611405) (lf 136905641320629)) (node (node (lf 96217938927759) (lf 704579) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 7852499029) (lf 3293455)) (node (node (lf 87421443301511) (lf 133056611369066) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 123709890977997) (lf 3195211)) (node (lf 1288047087694594062) (lf 598083) (lf 8855486620552901755048) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 704547) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670217) (lf 113813011087502) (lf 8121131065)) (node (node (lf 82209907429036952849072136) (lf 128656685744206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96218677297294) (lf 5839151175) (lf 3522847)) (node (lf 7969714099905612644488) (lf 8120639513) (lf 1585320401323032608) (lf 3473755)) (node (lf 18144022437905) (lf 127007486189767) (lf 62129722712109) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 16643981347) (lf 13624369291) (lf 13624369291)) (lf 58827831877675) (lf 114912858316945) (lf 2072795)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 123709622493337) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 12685107379) (lf 827491) (lf 3309929)) (node (lf 123705863954585) (lf 15638012103) (lf 1657386792527921200) (lf 123155503644696)))) (node (node (node (node (lf 1006706695) (lf 128653330300956) (lf 1006706695) (lf 1006706695)) (lf 10773348927599370633250) (lf 1679437) (lf 134706483716275)) (node (node (lf 25840603750411) (lf 12482953274) (lf 25840603750411) (lf 25840603750411)) (lf 3020251149) (lf 63228026216531) (lf 3227907)) (node (node (lf 954862087250813074) (lf 16241279077) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 68725987057755) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 1135011022429913244) (lf 127008761233574) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 128653464518686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15503532199) (lf 1695823) (lf 136905641074869)) (node (node (lf 113810124955787) (lf 15435874371) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 14832804051) (lf 3277079)) (node (node (lf 10671546503) (lf 136355548954736) (lf 10671546503) (lf 10671546503)) (lf 12416508055) (lf 123709890928797) (lf 3408207)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 15033172003) (lf 2885804043) (lf 2885804043)) (lf 11879653543) (lf 53331750412361) (lf 13872496542763149099064)) (node (node (lf 114910844559501) (lf 138552290541646) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 1777753) (lf 3260709)) (node (lf 7969822190145161560200) (lf 12416524441) (lf 123709823844560) (lf 3375457)) (node (lf 6509830175) (lf 126457260597382) (lf 110016824868412175078228012) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 102266258800686) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 90068884532266470469812234) (lf 132506252353743) (lf 1990843)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 1080961229026295952) (lf 136904298930329) (lf 3195187)) (node (lf 120407194837147) (lf 846779546229620890) (lf 1876195) (lf 3441003)) (node (lf 123705863938193) (lf 15638143177) (lf 132506990739664) (lf 128653061865496))))) (node (node (node (node (node (lf 548871) (lf 86871887822876) (lf 548871) (lf 548871)) (lf 319523) (lf 58829174300683) (lf 1990771)) (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498123) (lf 132505178579089) (lf 2072701)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 1794139) (lf 3359035)) (node (lf 102815008776331) (lf 8389107771) (lf 7047274567) (lf 3309933))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 1482921) (lf 14027432139) (lf 68727597867123)) (node (node (lf 81605370651179753903570950) (lf 126456320278586) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315234829) (lf 119860996235410) (lf 3482023)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 68725987057749) (lf 3195205)) (node (lf 8117414157133615939732) (lf 175925887369248) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 11677319203) (lf 84122371432583) (lf 84122371432583)) (lf 8486285992611741450374) (lf 114912858300615) (lf 942183)) (node (node (lf 113811198828687) (lf 16912449603) (lf 113811198828687) (lf 113811198828687)) (lf 1360112928808026126) (lf 14564368533) (lf 3391773)) (node (lf 84628054252200188107194376) (lf 12349390998) (lf 139103053652125) (lf 3342675)) (node (lf 87971601760398) (lf 1876173) (lf 130307900334283) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 11879653513) (lf 62128917192781) (lf 136905574121688)) (node (node (lf 7674638247921714299016) (lf 15435874390) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703057) (lf 53332287348761) (lf 3309863)) (node (lf 50029725442067) (lf 1116994424494424216) (lf 1859683) (lf 3539297)) (node (lf 2214797329) (lf 5973352521) (lf 139104396091565) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 120410416455883) (lf 64329148424243)) (node (node (lf 918828891648401546) (lf 128654538260526) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695816810658) (lf 132506252353681) (lf 1711436585662906428)) (node (node (lf 15944596496403) (lf 136354475212896) (lf 15944596496403) (lf 15944596496403)) (lf 16308920467) (lf 1558296054712582170) (lf 3522875)) (node (lf 8043618172539944263826) (lf 8389107741) (lf 128108608643239) (lf 3408241))) (node (node (node (lf 13355786375) (lf 113260301500446) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 87420906365063) (lf 136351925076026) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 6241820755) (lf 3178761)) (node (node (lf 10256777027746147745798) (lf 136354877866086) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12416622741) (lf 68725987057693) (lf 3293511)) (node (lf 1302559) (lf 614467) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 1335363) (lf 110511187435657) (lf 110511187435657)) (lf 2751782921) (lf 936862535504150670) (lf 2039929)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 5973401683) (lf 3440927)) (node (lf 119307817394325) (lf 8120639541) (lf 53332555800657) (lf 3539287)) (node (lf 18144022470673) (lf 47834058006599) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (lf 8560118009301034123400) (lf 62128917192721) (lf 136904768684216)) (node (node (lf 1204243) (lf 16643981398) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 53332287234073) (lf 3326251)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 1089997568963535010) (lf 3342691)) (node (lf 88521357631633) (lf 99135754527527676485877768) (lf 9298226494919463764140) (lf 113259898847256)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 368681) (lf 120410416439435) (lf 63228563054643)) (node (node (lf 25840603766799) (lf 138550143057966) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 1728595) (lf 3162371)) (node (node (lf 117108525703317) (lf 15705350250) (lf 117108525703317) (lf 117108525703317)) (lf 4094074931) (lf 1810525) (lf 3375425)) (node (lf 1286173) (lf 139100905971869) (lf 127558852821158) (lf 3539313))) (node (node (node (lf 11208417415) (lf 10604027934) (lf 11208417415) (lf 11208417415)) (lf 11745435815) (lf 14832738445) (lf 134706483601589)) (node (node (lf 113810124972175) (lf 14630469699) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 6241820693) (lf 3457297)) (node (node (lf 10671562903) (lf 136355146301546) (lf 10671562903) (lf 10671562903)) (lf 16443154581) (lf 139103322218715) (lf 3244363)) (node (lf 1288047087694561294) (lf 630851) (lf 9150634525732254580904) (lf 3506557))) (node (node (node (lf 1138699) (lf 1335382) (lf 1138699) (lf 1138699)) (lf 3825541129) (lf 1712209) (lf 8121032793)) (node (node (lf 82209907429036952849055752) (lf 131955220676686) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 5839151127) (lf 3178789)) (node (lf 7969822190145161576596) (lf 11511308765289616048152) (lf 1585320401054597152) (lf 3490139)) (node (lf 2214846489) (lf 113812943986823) (lf 68726792478765) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 16644333688) (lf 13624500363) (lf 13624500363)) (lf 32438747488267) (lf 123709085573321) (lf 2072763)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 136903762026649) (lf 3506479)) (node (lf 87421711769747) (lf 12550824107) (lf 860261) (lf 3342697)) (node (lf 123705863954577) (lf 13490512009) (lf 1657386792527724592) (lf 10201374744)))) (node (node (node (node (lf 1543577607) (lf 131951865233436) (lf 1543577607) (lf 1543577607)) (lf 1384611) (lf 6241755211) (lf 16309313747)) (node (node (lf 43432789794827) (lf 119859250413626) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 50033618214931) (lf 3260675)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 53332555816989) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 1135011022429847708) (lf 1908841) (lf 3211639))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (lf 11745419399) (lf 1504246261309063238) (lf 9298262528114529304756)) (node (node (lf 113811198697611) (lf 15704342595) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 16443416787) (lf 3424537)) (node (node (lf 711652314142883974) (lf 138554572243056) (lf 711652314142883974) (lf 711652314142883974)) (lf 12013854871) (lf 139103322218701) (lf 3457359)) (node (lf 720663361889681550) (lf 1679561) (lf 1630362445917470794) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 15033720928) (lf 5033287691) (lf 5033287691)) (lf 12416524455) (lf 62127843434569) (lf 136905641238745)) (node (node (lf 114910844559497) (lf 14630469718) (lf 114910844559497) (lf 114910844559497)) (lf 7583703087) (lf 53332287348821) (lf 3309861)) (node (lf 1269787) (lf 16711622825) (lf 123709823844512) (lf 3408225)) (node (lf 18143888220177) (lf 1646665) (lf 139104396091627) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 11677491246) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 123709085573265) (lf 1925339)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 1080961228892078224) (lf 136903761928345) (lf 3277107)) (node (lf 102814874558611) (lf 1548349) (lf 1908965) (lf 3457387)) (node (lf 123705863905425) (lf 15638012041) (lf 132506990739632) (lf 131951596797976))))) (node (node (node (node (node (lf 155659) (lf 10940022812) (lf 155659) (lf 155659)) (lf 352291) (lf 99739700883462732043010058) (lf 7852679267)) (node (node (lf 112710479126669) (lf 11677769774) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 132506252353737) (lf 68726792364093)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 16308936883) (lf 51133398278219) (lf 3391803)) (node (lf 120407194820747) (lf 68723570860061) (lf 7047274535) (lf 3342701))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (lf 1876137) (lf 14832738507) (lf 68727329415253)) (node (node (lf 87420906365067) (lf 128655343566906) (lf 87420906365067) (lf 87420906365067)) (lf 11879686315) (lf 133055135768722) (lf 3514795)) (node (node (lf 47830433718279) (lf 128658296356966) (lf 47830433718279) (lf 47830433718279)) (lf 12148170901) (lf 53332555767837) (lf 3260741)) (node (lf 8117414157133615939724) (lf 175925618933792) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 11678277678) (lf 92918464454791) (lf 92918464454791)) (lf 1384489) (lf 114912858267791) (lf 942167)) (node (node (lf 6420178585566483398790) (lf 13825130574) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218744414351) (lf 16443482325) (lf 3522845)) (node (lf 119307280507029) (lf 11946737814) (lf 9298167940976811344076) (lf 3359063)) (node (lf 87421510402190) (lf 1876181) (lf 15772442795) (lf 9664225296))) (node (node (node (lf 11476770955) (lf 15436374118) (lf 11476770955) (lf 11476770955)) (lf 15637815465) (lf 62127843418129) (lf 136905574121656)) (node (node (lf 7674638256168252850316) (lf 15704342614) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 48934106505241) (lf 3162411)) (node (lf 50031738724379) (lf 1531963) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 6509830169) (lf 7047094345) (lf 132507057627309) (lf 95667712540696)))) (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 129206509478091) (lf 7718330451)) (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633859947400709554314) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 10182981059645553156114) (lf 138553498501216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061900174174208146) (lf 1558295504352788506) (lf 3277117)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 10134610055) (lf 10603905054) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 15906513101) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 138550948364346) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 7852433491) (lf 3293453)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 16443187381) (lf 68725718556701) (lf 3408201)) (node (lf 17044242358287) (lf 680003) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 756688309946753158) (lf 13825064995) (lf 756688309946753158) (lf 756688309946753158)) (lf 7046766631) (lf 114363102478478) (lf 8121131113)) (node (node (lf 82208726765350394861289480) (lf 15369617486) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 96768768688270) (lf 5973401671) (lf 3473695)) (node (lf 101715631349897) (lf 3825541145) (lf 1585320401323098192) (lf 3359067)) (node (lf 2214846493) (lf 47834057990151) (lf 68727060930667) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 123709085573325) (lf 2072819)) (node (node (lf 1812111379) (lf 16912449622) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 66526963769369) (lf 3359023)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 1089999767986790562) (lf 3178857)) (node (lf 123705863954589) (lf 14027399367) (lf 1974385) (lf 10201251864)))) (node (node (node (node (lf 89070240874630) (lf 15369207836) (lf 89070240874630) (lf 89070240874630)) (lf 434217) (lf 129206509461643) (lf 16443662563)) (node (node (lf 43432789811215) (lf 12482797626) (lf 43432789811215) (lf 43432789811215)) (lf 3288703019) (lf 50033618231379) (lf 3187075)) (node (node (lf 117110136316053) (lf 16107044965) (lf 117110136316053) (lf 117110136316053)) (lf 3557187605) (lf 53332555817045) (lf 3408193)) (node (lf 51131384569883) (lf 139100905906333) (lf 1044962122311188646) (lf 3277173))) (node (node (node (lf 13355901063) (lf 15369224222) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 15906480269) (lf 139104933028053)) (node (node (lf 113811198713999) (lf 15033172035) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 7852433429) (lf 3522833)) (node (node (lf 10268893319) (lf 138554169589866) (lf 10268893319) (lf 10268893319)) (lf 12416606375) (lf 123709890977949) (lf 3342667)) (node (lf 1288046537603203086) (lf 696387) (lf 9150666052578913616040) (lf 3539325))) (node (node (node (lf 1812045835) (lf 14630469667) (lf 1812045835) (lf 1812045835)) (lf 7046897705) (lf 53331750412365) (lf 8121032761)) (node (node (lf 88520417992841) (lf 133054732320846) (lf 88520417992841) (lf 88520417992841)) (lf 3288719405) (lf 5839052823) (lf 3195173)) (node (lf 7969822186296669536392) (lf 12416622745) (lf 12986944727638820388896) (lf 3539291)) (node (lf 2214846481) (lf 127007486173319) (lf 68727060930637) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831894059) (lf 132505178595529) (lf 1990891)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328744) (lf 136904298930377) (lf 3522863)) (node (lf 87421711769739) (lf 12550824091) (lf 893029) (lf 3359083)) (node (lf 88521223381137) (lf 14564335817) (lf 1657386792259289136) (lf 15369175064)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 6241787981) (lf 16309313715)) (node (node (lf 25840603750407) (lf 123157785346106) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 17044108140563) (lf 16643981413) (lf 17044108140563) (lf 17044108140563)) (lf 4094074901) (lf 68725718605909) (lf 3522881)) (node (lf 121508719730829) (lf 4094107697) (lf 62129453998121) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 133051511095326) (lf 13745036271623) (lf 13745036271623)) (lf 15503581351) (lf 1504246261309063182) (lf 991347)) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 14295916693) (lf 3522841)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 12349489318) (lf 123709890863261) (lf 3490127)) (node (lf 720663361889681550) (lf 1745097) (lf 1630362445917470762) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 11342766217) (lf 62128917192783) (lf 136905641238713)) (node (node (lf 114910844690577) (lf 15033172054) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688721) (lf 48934106603545) (lf 3326245)) (node (lf 17044376608779) (lf 16711622809) (lf 123709823778976) (lf 3473761)) (node (lf 2214830105) (lf 5973286983) (lf 132507057873101) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 113261375242286) (lf 95117487743115) (lf 95117487743115)) (lf 96218878664843) (lf 132505178595473) (lf 1925307)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 1117015867454554312) (lf 3309875)) (node (lf 102814874558603) (lf 4094124085) (lf 1941733) (lf 3506539)) (node (lf 725166411895472272) (lf 8560262142083443769480) (lf 132506990543024) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a2edc5770bb5 0x10f24a2c2e505ba 0xfdc1e4494788be 0x114c1f7844e9293) (w 0x253632488ec9297 0x1c544a7c7b90d91 0x254e3dc871492a3 0x6c24aac9510749)) (q (w 0x11cc227495782e2 0x1c7a4adc0b712b3 0x257e1d3895d8d52 0x1b441d386a70e39) (w 0x1e963d387a492c3 0x1bba4b1c171113d 0x76c2aa49658f72 0x25a64a7875a92cf))) (q (q (w 0x25a44b3496b836a 0x1c163dc870492db 0x25be494846d0fa9 0x25c641e846d0f7d) (w 0x86c39487590db9 0x9741a049738776 0x25de4a986ee92eb 0x1e2a4bcc3490681)) (q (w 0x11e41e4497b8f72 0x190c49a447988e6 0x1b4e35486d292fb 0x1e2a144c28905a5) (w 0xb741d3497f92ca 0x23ec28e881c9303 0x1bcc3c886ce9307 0x261e1c1881c930b)))) (q (q (q (w 0x24324c4c6431275 0x4741a0498b8c86 0x263e32488a4931b 0x2646320864311c9) (w 0x25364c8894d1259 0x22024c8c1710365 0x265644989938c86 0x2ac03182fb0575)) (q (w 0x4c117806d017a 0x266613b82c0932f 0x1f3a4cdc8271052 0x7124cec1db03ae) (w 0x1ea437c499f83ea 0x1be610d83010daa 0x16d61f9858f0b69 0x17f24d0c3850741))) (q (q (w 0x14a4d1c601085e 0x26140d949a58056 0x26a63828714934f 0xb0a4d5c5dd0bf5) (w 0x6d436786a50de6 0x26be11f8594935b 0x26c61d289510369 0x1c9a4d9c4f90ac1)) (q (w 0x1ae61dd86b90f12 0x1c9e3d787b10eb9 0x7024dac47b0ac1 0x3140e149b7826a) (w 0x26ee42a80169373 0x1aac3d649bd8172 0x27061ad8150937f 0x1c744e1c7630ec1))))) (q (q (q (q (w 0xe944e3c553138b 0x1cf63c8873c9393 0x1c5435586ef0585 0x11024e5c3a50ddf) (w 0x1aae3ad86ab0e72 0x1cfa4e6c4870ac1 0x110439fc6f50ec6 0x26fc36449cf8586)) (q (w 0x27464b485528d93 0x274e3d787b10e2d 0x1d84353871d0749 0x275e3dc874e93ab) (w 0x1a9c38549d98eb6 0x27763d8870693b7 0x276c3aa49df8d96 0x216642c801693b7))) (q (q (w 0x5a4f0c9d70f59 0x217400b49e390f2 0x212e425801690bb 0xf224f2c17502ee) (w 0x158429e853908ea 0x11bc2af49e78aba 0x13e427983c90a7a 0x14e41e449e993ce)) (q (w 0x191c41749eb8a7a 0x1bca4f7c83f13db 0x2ec46546f38d4a 0x440c649f190ba) (w 0x11bc1e4418d831e 0xf244318016831f 0x27ce17f836c90c7 0x1d1a3a4c7a70e91)))) (q (q (q (w 0x190c4a149f58f72 0x1aa43ca49f791de 0x1c7e38f89f98bee 0xd1a4fdc6a90ded) (w 0x27d43ad49fd847e 0x1ebe3d887ae93ff 0x8ba353c6a70da1 0x254c3a346d184c2)) (q (w 0x1c0c3d586d68e8f 0x262c46f4a018436 0x280e1af83409317 0x614502c0bb0385) (w 0x282606282ce940f 0x21564718855045d 0x8ba505c7230775 0x22b243cc92510f2))) (q (q (w 0x2102506c89b0c86 0x1b7a507c82f0c86 0x70a351c21b0d46 0x4bc0e046df8172) (w 0x19a2509c1811423 0x18cc3684a158c5e 0x834334866d0b02 0x285e4b2875a8da3)) (q (w 0x28661068211068d 0x6240c2818110b1 0x287606281c69437 0x287e46f86471215) (w 0x1ce24dfc9bf0e71 0x288e3ad8a218f72 0x24f2512c7b10ea1 0x1992513c92f0b4a)))))) (q (q (q (q (q (w 0x1cf43674a298c5e 0x23a42d288e49457 0x112c03780c6945b 0x109c1e44a2f88a2) (w 0x11bc518c55f0896 0x28d611f85989467 0x1d451bc23f05a5 0x2f4228844f07b6)) (q (w 0xe141c188229473 0x22941c188189477 0x207c1c188aa947b 0x20241c68894947f) (w 0x19bc3238a3e9483 0xe0c1b38a3b1022 0x29164b081b49487 0x5a500ca0106a9))) (q (q (w 0x286400b4847908e 0x214642880169433 0x912523c5e70bf5 0x18641874245841a) (w 0x191447546198652 0x16043334a498c92 0xc241a04a4b8afa 0xfec3004a4d8262)) (q (w 0x1a943c74a4f87ee 0x2204271889294a3 0x243c29188f094a7 0xf0c2494a55902a) (w 0x1ee43bb4a57877e 0x296615382fc8f73 0xdba52dc3d708a1 0xe9a52ec38704ee)))) (q (q (q (w 0x1bbc1d34a5f85b6 0x298e4bf85f294c3 0x114c532c4250831 0x254c3bb4a6788a2) (w 0x29a613182f48eef 0x17b2535c9d30745 0x26a41b64a6d8afe 0x1ea434a4a6f8746)) (q (w 0x86c00486d514e3 0x29d616a85fe94e7 0xe9253bc2770589 0x2253cc2c112ee) (w 0xf6a34ac6970d2a 0x1ebc3c6469787de 0x29f601b845094f7 0x1a5e2298697089d))) (q (q (w 0x1bc253fc2a70521 0x1c1e3838a818f62 0x224a4d4c9a906dd 0xf22541c8ad04ee) (w 0x1aa43864a8588ee 0x1c362e6868e8d53 0x15b6109857b0ad9 0x712543c7050f59)) (q (w 0x104c2294a898182 0x1ce64bd87389517 0x1a963c786a50e35 0x298c160478f874e) (w 0x298e3c8877c92f7 0x1702546c25b059d 0x1ec43bc4a8f84ee 0x2a4e354836a9523))))) (q (q (q (q (w 0x1de24bfc97f0581 0x1ea43a147799502 0x1ea439847438e46 0xeec20387230e63) (w 0x2a5623d855a9503 0x2a5e44782db0fb1 0x2a5a54cc2bd05ba 0x173c3474a97928a)) (q (w 0x2a762e785f49537 0xf224bac9750489 0x13041e44a9f8a66 0x2a8e062844e9543) (w 0xf22552c22905f9 0x7bc2af4aa78986 0x2aae23d85fe9553 0x29d2556c4f70791))) (q (q (w 0x88c1b24a758b9a 0x19b4197863c955f 0x14c454f4ab18cca 0xbec11182f89567) (w 0xbee2ce866c85f3 0x9a42d94ab58692 0x19b255bc6650cd2 0x9fc17e826304ce)) (q (w 0xb4a55cc2d105a6 0x11d40c74abb8516 0x2af60628452831f 0x91237bc9f90ded) (w 0x25d41a349f984ba 0x1f963f2801692eb 0xeec0048a710e45 0x87610e80168e47)))) (q (q (q (w 0x2ac2538c4870791 0x70a55fc6650b02 0x10b42ae4ac1814e 0xf0c2818ac38ac2) (w 0xfdc2ae4ac5877a 0x59c4084ac78abe 0x7d40e14ac991ba 0x15ec2b54acb814e)) (q (w 0x2b361f883d88ad7 0x15524eac9d50aa1 0x1cc2294acf88da 0x2b4e3b1879295a3) (w 0x154256ac1f31425 0x6c256bc1b112d2 0xc141a04ad9824a 0x2b763d886ca95b7))) (q (q (w 0xdb456fc9df0365 0x1662570c38503ae 0xdba571c3f907de 0x58456c8ae593be) (w 0x2ba61c683a295cf 0x156c2ae81fb0921 0x17b2575c3c3077e 0x173c2de45ed8866)) (q (w 0xb41fa805295db 0x2bbe2d28600805b 0x1c8a3a8cadd0ea1 0xf2256ec49d092e) (w 0x2ab2578c4f909e6 0x12045384aad89e2 0x17ec15985ec94e3 0x1e443a945ed8c02))))))) (q (q (q (q (q (q (w 0x1df62e185090efa 0x293c2fe85e70791 0x2bd64b4855495e7 0x25c2308af78366) (w 0x2bee0b081b095f3 0x2bf6332858b0c41 0x3ac073802900a5 0x2c0628d850c95ff)) (q (w 0x28ba546ca8d05a5 0x113a581c4510062 0x1542582c07300d6 0xe9a583c50b13b2) (w 0x1c4c39b4b09928a 0x2c2e00484090d42 0x1d82586c1f10389 0x7c40de476195a6))) (q (q (w 0x288c21e4ad3814e 0x2bd40d84b0f8aaa 0x8ec2d485949623 0x2c5622d85549627) (w 0x222a58bc25b0489 0x1cac1dd4b198c92 0x2c6e4e9868e8e57 0x2c761c281e70746)) (q (w 0x6c258fc4550aa5 0x25745744b2192d2 0xcc2254b238eca 0x2c8c2a84b25889e) (w 0x2c9e1c3836c9647 0x153a58ccb191101 0x2c92594c5f10ec2 0x2c941ed4b2b88f6)))) (q (q (q (w 0x5c45884b2d8896 0x2cc61ae866c965f 0x912599c45f0be9 0x2cd619f8341006a) (w 0x154a59bc1f3104d 0x2cdc3f34b3993b2 0x165412e866c966f 0x8ec2ca4b3b8b5a)) (q (w 0x1a2259fc5ad167b 0xf625a0c5f114f6 0x2d0e2c985950072 0xf5c2cd4b458b3a) (w 0x2d262d28664968f 0x2cb25a5c03108a1 0xdc25a6c4550802 0x103c5964b4f82e2))) (q (q (w 0x16ca5a8c3c9031e 0x188c3464b5384c2 0x2d5e0fd87c296ab 0x158a5acc1710a19) (w 0x2d5e22a846316ae 0x154a394c7290775 0x76404b843f1446 0x1d0c1dd4b5b88c2)) (q (w 0x1aae35585548e87 0x1d525aec4f50cd1 0x254c3a747558ec6 0x157c26085608e9f) (w 0x254e2d285fa8ec7 0x6ca5afc06b0389 0x25c3e14b61812e 0x269612f89a496c7))))) (q (q (q (q (w 0xc3a2b5c2130ad5 0x160431e430f8422 0x15be109856e8c7b 0xa42146c20f0519) (w 0x83c1474291841e 0x16d62be85b4851f 0x17aa149c20f0525 0x15f42d945eb8afe)) (q (w 0x16de2be85b68b67 0x18622f4c57f0bd1 0x83c53f46198422 0x16862ba85a094ff) (w 0x1022205c3ad0815 0xeb42034409875a 0x9ee103827a880f 0x18b22d1c5750b45))) (q (q (w 0x824180462d8af2 0x17662bb85d88603 0x8ca24fc3af093d 0xeac1e84233840a) (w 0x82e105856687a3 0x1be22b3c0b91575 0x14ec57546f98412 0x2bae1d68b0a9577)) (q (w 0x28ca56ec3af15b9 0x2e455c4a33877a 0x1a7e34f80089573 0x22350c6a10011) (w 0x1a6c00446998d32 0x2634e80088d37 0x86a34ec6d50435 0x1b6410d46d58dae)))) (q (q (q (w 0x1b6636d821a8daf 0xeea10dc6dd0435 0x1cbc1f643bb8e4a 0x1b6e3ce864a87db) (w 0x192a36ec7a10c95 0x1ec4362464b8f46 0x1af63d386bc8d8b 0x1ada35ac7910d69)) (q (w 0x1c8435f46b78e42 0x1b1e39086c68d7f 0x1b82390c7a90ecd 0x1ea437346e18f52) (w 0x1c963d587688dcf 0x1ba237dc7ab0df5 0x1eac39946e98f56 0x1a663d586988e5f))) (q (q (w 0xeea36ac7ab0da9 0x1e7c34d43bb8f56 0x1b5e3cf86d68d37 0x1b62004c7890011) (w 0x1d6435746d98f12 0x1ace3ac86b28d5f 0x1a7a396c7590e59 0x1d64394469f8eb2)) (q (w 0x1bb638986ec8e53 0x1a82380c7130e01 0x83400b46a18e26 0x8861108016841b) (w 0x5a109c213002d 0x84400b420f841e 0x87e10f80168423 0x5a389c84d002d)))))) (q (q (q (q (q (w 0x209400b473390c2 0x1d9e43380168eb3 0x5a3b4c871002d 0x201c00b478990da) (w 0x1e7643a80168f23 0x5a3cfc869002d 0x3c11740178f82 0x4e009822e801f)) (q (w 0x82a00ac015045d 0x15ba105c5730762 0x9842da422f8af6 0x16d60058a388adf) (w 0x2be23d0c1cb15cd 0xf1451947a383b2 0x1ea60b38b268f4f 0x1eae009800f0421))) (q (q (w 0x1f9c413817115b1 0x1ec60e481f903de 0x17d23e0c3830745 0x1bfa403c3a50d4a) (w 0xd12412c3010d3e 0x5e40d2484d8462 0x219e51581b290c3 0x1bc20c48698886)) (q (w 0x2652436c4510896 0xacc5364871955a 0x143a43ac5fb0c02 0x25142fa4a2b8ea2) (w 0x28e622a847d1467 0x1432573c38b0d45 0x148c0b3868f13c2 0x21c455d49e1870e)))) (q (q (q (w 0x223c2e789e11012 0x220c43f840310f6 0x19ec33788950cf2 0x19dc44688890792) (w 0x2c2e3188b4895f3 0x18c0d14b27932a 0x84a5b2c1770386 0x2c9a5b3c13b0272)) (q (w 0xf2458c8af910e2 0x28e42254af99112 0x1ea44ca82ff15fa 0x1edc3d986a914a2) (w 0xe1c44785cf0d1e 0x1454593888d0802 0x202444a84bb098e 0xb541d24afd8a76))) (q (q (w 0x11ec2b085ff0392 0x173c3ab888f12ba 0x2bf44f0850d0b9a 0x14ec404838702ce) (w 0x2bf644a888d0a2a 0xe92364c6c90d1d 0x28e4593c3850d4a 0x223c2e7847d128a)) (q (w 0x156c2ae8a950392 0x21c444a888d15fa 0xf2458c867715f2 0x19ec43d866f1112) (w 0x10fa51cc6791106 0x2c0c2cc4af996c6 0x2c0e58d83a495fb 0x2d125abcb571011))))) (q (q (q (q (w 0x1e2c57685f10aca 0x173c39d8a211522 0x2d8e08384a4968b 0x69c07f83310235) (w 0x1db207fc1c10346 0x157a198c20b0d42 0x2da629f848303f6 0x25525b5ca7b0d15)) (q (w 0x5740d34b6d870a 0x2dc612886f896df 0xdba5b9c3190601 0x1a843a24adf95be) (w 0x3c4234745893e 0x10fa5bac013002a 0x2dde04b886790ce 0x219a5bcc00d0321))) (q (q (w 0x2be25bdc09708c6 0x2b6257cc4550906 0x97c0284b7d82c6 0x5c40e98b7a80a3) (w 0xc3409c834083a7 0x40c09d884684bf 0x24407f81c502ee 0x2d1457c843f104e)) (q (w 0x26541e18ac309f6 0x10c421684551632 0x21fc20189e11012 0x173c33d887b08de) (w 0x225451c8481111e 0x2be633b888d0cde 0x7e441381d30fcd 0x27844048af903de)))) (q (q (q (w 0x223c43f85cf0806 0x120c240846f0f86 0x21ec44a8677111a 0x2be651c866f0cf6) (w 0x1e840d985bb0d91 0x17b2364c3870396 0xb941d24b458b4a 0x209c05a87c303ba)) (q (w 0x21fc22780910d92 0x1edc4ae81670806 0x7761c385cf0d1e 0x2d1444785cf13c2) (w 0x14fc3f388811012 0x157c27d8515084e 0x225444688891586 0x7740d98b3696f7))) (q (q (w 0x173c34787b70da6 0x20244478167070e 0x222428a853f168a 0x22045bd81c9112a) (w 0x100c43f844f0122 0x25e259bc401111a 0xe8c09e897985fe 0x31c008838515c2)) (q (w 0x1b244048b690f86 0x1d2438a84d90a0e 0x4940d986cd129e 0x22040e4882702e2) (w 0x2c0a063c7e70122 0x17ec30085cd05aa 0x77444745078b4a 0x20241c285230a0e)))))))) (q (q (q (q (q (q (q (w 0x13ec3f380c703de 0xf2c59b855b09b6 0x2204227844b164a 0x2234200840310fe) (w 0x31e5bd81c9112a 0x202444785cf13c1 0x2234444853f168a 0x173c44741dd912a)) (q (w 0xe1429189e10a0e 0xd2c1a786f88d93 0x143c1d18273093a 0x289438a836f06da) (w 0x1b2c4a7817113ba 0x20240f787b1104e 0x22043f383850d92 0x31c0ee855b09f6))) (q (q (w 0x265457c8b7b0392 0x19bc33d889510f6 0x19dc4468605110e 0x220a063ca391632) (w 0x31e06381dd8cf2 0xe8a364c4f11615 0x26fc21e47b192ba 0x221e2e784030d12)) (q (w 0x142a4dfc6471101 0x25741d44a398ea2 0xf6c22843a98f6e 0x1064570c06f0016) (w 0x2c0e4df889095f3 0x18342854b37818e 0xe8a5bdc68d0f52 0x10f25bfc1b112a2)))) (q (q (q (w 0x26325c0c5f10e72 0x1ca43b94b8385fe 0x17643948784970b 0x2e1e05681c48bb3) (w 0x17c25c4c4550abd 0x16945a14b8b8b9e 0x148c0b38b7a971b 0x2e3e38f83a696f7)) (q (w 0x2e460b185230a15 0x6ac0d381010235 0x6de0db88269727 0x27525bac88916e9) (w 0x1d0c24f4b9583c6 0x1d0e1188594893f 0x150e2a185450791 0x1a222a2c1e70745))) (q (q (w 0xfbc2fd4b978b9e 0xfe42fe4b9987e6 0x3ec1984b9b8bfe 0x14242de80590042) (w 0x1ee421e843f0a1a 0x153c3ad8a2113ae 0xc1c1a040218806 0x10f402e840a8663)) (q (w 0x1a8c3ba45bd8882 0xe8c4e28550973b 0xe143d88764973f 0x2e86025826c8f63) (w 0x16525d1c1e70fcd 0x2e525d2c59b07e6 0x27440d84b958706 0xfdc1fd89aa974f))))) (q (q (q (q (w 0x2ea608483409357 0x2cda5d5ca710abd 0x21d25d6c55b090e 0x28ca5d7c3bd0b4e) (w 0x28e40d84a3394a2 0x2ec6351879a9473 0x199a5d9c3490745 0xe8c34683490c46)) (q (w 0x1d943ae895d0f5e 0x169428384550aa6 0x16f43988a0a8a0f 0x2e165c285a2976b) (w 0xe1c2a987270d1d 0xc8c18747278a5a 0x90c5dbc347068a 0x136c3344bb98276))) (q (q (w 0x2ef61a483a69777 0x164a5dfc5af0791 0x13742a74bc18b56 0xfc45a14bc38a4a) (w 0x25745de4bc58b26 0x13f427a83c8977b 0x2f260928b10978f 0x2d245e5c4c71561)) (q (w 0x10b44a44bcd8b4a 0x16bc55849498982 0x177c2fd4bcf877e 0x2f4e1318b7497a3) (w 0xe925eac3850745 0x16945e24bd7870a 0x18e41ac866697b3 0x2f7634f86e497b7)))) (q (q (q (w 0x19a25efc309068d 0x16b45984be186b2 0x17f4131866c97c7 0x5625f2c5dd0b62) (w 0xefc59b404b8096 0x2fa64ed850a97cf 0x2d5a593cb270bed 0x27525abc5150a46)) (q (w 0x5740de4beb870a 0x2f465388bd097db 0x2f825f7c6771605 0x29ac3464bf18c66) (w 0x117c2e78b2894d7 0x223c2d28b1897e7 0x22344ca859d17e6 0x825f9c51b09b6))) (q (q (w 0x8628d845f0b9e 0x79c5fac3850a0d 0x21ec333835f0fce 0x2654581867b0c2e) (w 0x2fe61fb8bae97ef 0x223c5e2851b17ed 0x181444684db0042 0x2c0c5f9887d108a)) (q (w 0x225444086491116 0x8621d888517de 0x275c4a384d30a11 0x117c2a7875b1442) (w 0x2c0c3378020908b 0xe1433d887a8043 0x1f9c0f38a6b17e7 0x19b4311834906be)))))) (q (q (q (q (q (w 0x146c4ca8b030cca 0x21142678b8097ef 0x1694447845f0b9e 0x222c28d84030b3a) (w 0x22544408bf70c92 0x84337888d132a 0x865f788851606 0x1552422c9c30efd)) (q (w 0xd7c3344b8183ce 0x2c0c01081dc97ef 0x77622f8b8a8043 0x2f4a5fdc08501c1) (w 0x2f4e2fd86010bc2 0x209c3f381d30f85 0x100c0f781f903f6 0x156c43d888d0a92))) (q (q (w 0xef433d86770ac2 0x2c620e9c505018e 0x2c0c01080c70b56 0x16144454b19932a) (w 0x173c44385931682 0x185c0e9888d07de 0x188c44a8be70cee 0x31c27b8b190cca)) (q (w 0x74e4ca80211606 0x220a443c7410881 0x290453541d383a6 0x2ff633c8b029483) (w 0x7ec52041d383a6 0x118c3e185610392 0x188c44a81d308aa 0x2c6433683490cca)))) (q (q (q (w 0x2c0c01080c709ee 0x72458441d3932a 0x18cc5e988749483 0x29c42d786650cda) (w 0x2f9c44481d3111e 0x2c0c06384f7077a 0x29020e9c9950042 0x29062ad855d0912)) (q (w 0x29042448a330e35 0x2fbc44685cf0ab6 0x2d5c58c866d0692 0x31c28a899509ee) (w 0x22544418b030042 0x13dc5d64a3383a6 0x19e45194a41818e 0x74c28a8a41111e))) (q (q (w 0x19bc4ca80211606 0xe1c5bd40219606 0x2d40f681c283a7 0x59c41388091467) (w 0x2212404c15d02e2 0x177c1e448279746 0x112c1f88b2c9483 0x2c6605584529613)) (q (w 0x10225abc4bd0791 0x912398ca0b0e62 0x19b25bdc5b10b4a 0x1d842fa4ba386be) (w 0x2f4e036844e975b 0x1a325ffc11d0369 0xb8c3514c018c4a 0xc4c37c42e185c2))))) (q (q (q (q (w 0x300e16a85f285c7 0x1d743d78bf30d1d 0x301644a888d0b9e 0x113c04880b5036d) (w 0x142c28684d50802 0x1edc3d686d313ae 0x21ec4048bf30d1e 0x21fc33c88830cf6)) (q (w 0x1e6431641b78042 0x173c0db47998e52 0x1f0c440888f111a 0x30142a7845508da) (w 0x2c0c442889517de 0x2026581866f111e 0x1f0a550c4271541 0x2d0422a846d036e))) (q (q (w 0x19a433686230b3a 0x19dc44685cf06be 0x223c44084e50fce 0x24422741b789b6) (w 0x224c0db88948f87 0x1f9e5d8862c836f 0x2212446c417089d 0x19bc4048b03036e)) (q (w 0x193452941b79606 0x6de0db88851012 0x17ea404c40f12b1 0x2fd4442488f8852) (w 0x2cfc1598b7494a7 0x268c31986170bf6 0xd7c1e4866708e2 0x2fe4529882709ea)))) (q (q (q (w 0x222c2d288890cee 0x220433d887b0c92 0x2c0c010887f112a 0x103c2254827836e) (w 0x21ee2388a84881f 0xf2423b85af10e9 0x2dd42388a469347 0x2f8c5f886771346)) (q (w 0x192444585a51616 0x21fc41388811112 0x224c0db8b030042 0x209e4af8764836f) (w 0x6da449c2630c01 0x6de4c98b030cde 0x21d24afc3850d19 0xfcc43a488f911e))) (q (q (w 0xef433c867710da 0x1d842aa499388ee 0x138c2aa4a478be2 0x9e613c85c294a7) (w 0x225428d8bfd1105 0x2d1a0dbc885036e 0xf5c2cc48838486 0xd8c33648858486)) (q (w 0xf4c5e048958b5a 0x16b41ae8666950b 0x2dd63378b02968f 0x1d842fb41b7836e) (w 0x2f062368acf1763 0x6fa5f7c3d508a1 0x2da443841bf82ea 0x21fc5f3818f0ac2))))))) (q (q (q (q (q (q (w 0x6dc0fd88890042 0x2ff627b899497e7 0x6dc4df8891018e 0x6dc5f3818f0ab6) (w 0x3016444802110fe 0x1582603c1390381 0x63c602853f10e2 0x8443f81b717ce)) (q (w 0x16ac57e48719112 0x19244ca888b07a6 0x2cdc43881ef1102 0x21fc0db8be7031e) (w 0x21c65f988890042 0x156a445c9db06dd 0x2f9c0c7854917fa 0x21c4444802110fe))) (q (q (w 0x26fc44880c7077a 0x26fc4488679036e 0x31e1f8886c8043 0xef41f889ab10d9) (w 0x865ba8020836f 0xf22438c6390d25 0x13dc4f54889898e 0x17ea4cac5610abe)) (q (w 0x164a4d5c3c90866 0x11bc55649bf8b4a 0x2cde261863c95fb 0x2eb45674b758cce) (w 0x2ec42aa4bad88da 0x2fce09a81c497cf 0x142a5fec42b0119 0x41c1064c0582ce)))) (q (q (q (w 0x146c5f54c09806a 0x1104267855497d7 0x30363a087651817 0x2752591c52d1645) (w 0x83a607c38d0a5a 0x271c5eb4c1180e2 0x9bc1674c138a36 0xb944138ace982b)) (q (w 0x306658d8bd6982f 0x196a60dc6a51539 0xd4c5cf45a18b42 0x5b4350465b89de) (w 0xe241d14c1d82d2 0xc743464c1f869a 0x1a72610c3890746 0x2f5a611c2d705b2))) (q (q (w 0x1a7a612c3851352 0xf22613c16b02de 0x156c614c53f0a76 0x2e5628e8b949857) (w 0x30b61bf834b0745 0x30be16b82d90435 0xb42618c51d160d 0xb6c6094c33815e)) (q (w 0xba41674c3583d2 0x30e605e8452986f 0x1be261dc4b90949 0x130454f4c3d81fa) (w 0xb4453f82d2953f 0x13c45e88aac987f 0x310e0f781c29883 0x12e45b14c4582f2))))) (q (q (q (q (w 0x311e23e855e96c7 0xb42624cb6915e1 0x4040d54c4b816e 0xff457f4101834e) (w 0x2972075c0eb04d6 0x58c0d94c4d82ce 0x31461be83a4989f 0xe1c52e8a871535)) (q (w 0x2f2e5e5866494bb 0x25fa37bc6f70585 0x123a4bfca9d04ee 0x26a41d24c53884a) (w 0x315608282109353 0x299655e8a6508a1 0x29ca55ec071187d 0x306c5eb4c578532))) (q (q (w 0x8fc1a24c1b85ca 0x144e216851298b3 0x316e107820d05a5 0x1f3a62ec11102a9) (w 0xb7416d890908fe 0x1de63bc85c098bf 0x89412e830f0681 0x155a630cbb7048a)) (q (w 0x199a2abca9d0ec2 0x2dac2f94c638652 0x19b4334859d0c46 0x3196525892096d7) (w 0xafa633c42d0925 0xc45db4c6992ee 0x1b41494c6198c2 0xc4019859a8527)))) (q (q (q (w 0x31b616d8bd698d7 0x31be09d81391375 0xd1419f813b18a9 0x31ce117859a98e3) (w 0x11dc43a83f308a1 0x31d62d2859488ef 0x31de2b0853b031d 0x157a63cc0c114b5)) (q (w 0x254c5844c7b9542 0x29065278a4098fb 0xf6a63fc4270831 0x104455643f387e6) (w 0x4340cd4c81889e 0x16bc2fd410d82ca 0x25ee16e897a82cb 0x320e47486491251))) (q (q (w 0x321604c80a30f7d 0x321441680950f91 0x321e23185f6990b 0x2912523c45f148d) (w 0x192441c4c8985ba 0x29442f94c8b905e 0x20f40b0881c991b 0x14b42a84c8f9152)) (q (w 0x1e3e16e878e9923 0x1da2649c64911a1 0x325648e8013001e 0x228c009800f1095) (w 0x326605f81c4992f 0x8341654c9b8266 0x3276009800f041e 0x327264bc015192d)))))) (q (q (q (q (q (w 0x4c3ac4c9d802a 0x10fa64fc837001e 0x5464f47398e72 0xea454d4c9f906e) (w 0xea61c681e10a46 0x17f4300842f14d9 0x2e405f822094db 0x9fc05f820e9943)) (q (w 0x328e17482cb05a2 0xf62652c3d70075 0x15a42cd4ca7974a 0x98c12e82ca9953) (w 0x32b60f88b869957 0x129255ecabd05a5 0x4241a34caf8976 0xb4c1408c3e9963))) (q (q (w 0x118423688d49967 0x146c28e8822996b 0x32e60f981c4996f 0x10fa65dca710c01) (w 0x17742fe4cbd9442 0x1a8c3b6820a997f 0x10f6201843c8edb 0x6aa660c403087d)) (q (w 0x330e29f855f0862 0x2fc05980b9002d 0x331e0d48202998b 0x2402664c0cb038d) (w 0x32de65b88130a5a 0x332e2ae8ac30a91 0x1dba666c631031d 0x33461198ccf8dc2)))) (q (q (q (w 0x16521bcc37905a5 0x15f45a14cd38b3a 0xefc2a44cd58782 0x32dc52a4549877a) (w 0x15262a48ac694ab 0x165265bc5cf1075 0x335e33f867b045e 0x336624184890791)) (q (w 0x336e017803505a1 0x337617682e9193d 0x15b62e586770ad9 0x199c33483fb16a5) (w 0xefc5a9866c8b97 0x2d4e2e5863d0986 0x283a66fc3c3091d 0x117c2a94ce186be))) (q (q (w 0xb44036829099c7 0x9741118cab19cb 0xbcc64f4cab84c6 0x29c45d74ce785e2) (w 0x191c41f4ce9877e 0x33b62d285fc99d7 0x2cc25f4c16717d1 0x16c44494cef8b62)) (q (w 0x2f8631c8be09127 0x33ae417866f19d5 0x1432678c4031061 0x122c1e44cf38806) (w 0x2f40618c5499eb 0x33de168833f068a 0x33e62ae84c71995 0x198c13483fb0b6d))))) (q (q (q (q (w 0x8cc10b830099f7 0x3e434f86e50dfe 0xb041b5836f003e 0x1c544b28705057e) (w 0xdba37fc2770742 0x259438282c100b2 0xe8437f871519fb 0x9dc67e46ff84ee)) (q (w 0x33fe13b85be99fb 0x1652680c51b1061 0x1cc0c94d038b5a 0x341e209844e9a0b) (w 0x342623e80b7089d 0xe6e1cd82290739 0x2cb41ed842710d9 0x150c1cb8692873b))) (q (q (w 0x138c27487f29a17 0x2004272890c89d3 0x13bc3f744e989d2 0x32c460344ef91be) (w 0xfe44444cb18272 0x34362b08ac30aba 0xfe42d985f9059d 0xefc1e184909a1f)) (q (w 0x2f2c558855b1a23 0x13a427788ec9a27 0x3456201893689df 0x1fea68bc329067d) (w 0x242a68cc90709ca 0xb2a68dc7ff09ca 0x4141874d1d80da 0x156a082c345067e)))) (q (q (q (w 0x17ac3494d1f88aa 0xb4229cc3c30a72 0x2bc44e64d1d9a3a 0x19dc41f4d21877a) (w 0x2902692c63f1a47 0x19b453686670986 0x99c13082d09483 0xfcc687845084c3)) (q (w 0x11de1de847687e7 0x349e1de84191295 0x29b2694c1e31825 0x14043324d2b8b62) (w 0xf042c083c70afa 0xeec00282329a5b 0x168c3b787710dc2 0x20ca002c575049e))) (q (q (w 0x26764ce87bf03d2 0x1552047c069011d 0x78c4e44d2f88be 0xf0c28049c98706) (w 0x1a45fe43bd877a 0x1eae00a87aa97fb 0x2f3a656c1331959 0x72c5be4bcf8782)) (q (w 0x6de1fb81b696fb 0x127a3d3c3c30f4d 0x345dc449f875e 0x1e662bc87989773) (w 0x3432398c3ad0e61 0x292c2e54d0d8afa 0x303e0f18c0e8b97 0x34aa685c22b1a15))))))))) (q (q (q (q (q (q (q (q (w 0x8ac57942238446 0x196e0f3865a95e7 0xea2532c0c514c9 0x2a341f943a985ca) (w 0x325e4518c9687e7 0x226a695c23d176d 0xd40e24d31931e 0x2de60058b78806b)) (q (w 0x1f7a699c9c30aa1 0xa4269ac8db08c2 0x34de1658d1d055a 0xc3a69cc13915b5) (w 0x15fc2fe4d3b8212 0x1ebc54d4d3d8afa 0x5d46034d3f8eba 0x350e11f85ca9a83))) (q (q (w 0x351609c830d068d 0x71c1a083291a75 0x351e69383da9a77 0x1d434b4a6594ca) (w 0x352e6a183449a93 0x16da6a6c5c7045d 0x522dbc595174a 0x2ea46034d399a72)) (q (w 0x5dc0e14d4f8272 0x2e765ce85a29aa3 0x354e638823d0419 0x355609c813b18b5) (w 0x232a6abc3330ccd 0x267a6acc7cf08c6 0x2f43ac499f8166 0x30c53e4d5b8186)))) (q (q (q (w 0x357e62a833e9abb 0x358633383290681 0xcfa6b1c307045d 0x350e18386331a86) (w 0x1e726b2c01518b5 0x24840078013002a 0x329e653859a9acf 0x1a5a5d4c1391751)) (q (w 0x28726b4c00b082e 0x3146a98d551752 0x35b659f82fc9ad7 0x2a8a6b7c61f045d) (w 0x35c62ca8ca70bf2 0x21d26b9c4030b85 0x18826bac5fb086e 0xff402946358c6a))) (q (q (w 0x17a404582ba87fb 0x4c00a82128117 0x1eaa6bbc57b001e 0x541064d798606) (w 0x1f6c23188d69af7 0x208429188fe9afb 0x360636c870e9aff 0x338a376c6ed0e55)) (q (w 0x29ec54e4d3f9a7e 0xbbc1674a7b9536 0xe44181837a9b07 0x361e0be837a9b0b) (w 0x2a726c4c0370689 0x19fc1174d8b8ec2 0x363e03587589b1b 0xd126c8c06b146d))))) (q (q (q (q (w 0x19b26c9c031005e 0x4f21fcc3f907ee 0xc0c31e4d9589f6 0x8f41694d978616) (w 0xdec08183409b33 0xbc6c74d9b8612 0x367613385b69b1f 0x35e26cfc23f067d)) (q (w 0x36861a083450476 0x20fc6d1c6771075 0x30fc03a8d709b4b 0x329c0628a3705a2) (w 0x35c61178bb9047e 0x369e1ac835d1aed 0x1f926d4c5cf0ff5 0xe826d5c1390276))) (q (q (w 0x135c0da4dad8dde 0xb044bb83a09b5f 0x54007820e92ef 0x4c00788509b63) (w 0xcfa6d9c8cf002a 0x5844094db5860a 0x9dc3bc89989b6f 0x36e631786668ef3)) (q (w 0x36ee465840311e1 0x235a6dbc1711b6d 0x3c42e4dbd8132 0x20126dfc013002a) (w 0x202a6e0c16702e2 0x49444d4dc382c6 0x26426e2c7e91052 0x5a6e3c2c1130a)))) (q (q (q (w 0x240c6df4dc98026 0x5400787669b7f 0x32526e5c9130026 0x1cfc21f4c95802a) (w 0x10042e0473f8582 0x373e04a8dc69b9b 0x25aa6e8c47f0c01 0x37566718dd38146)) (q (w 0xe926ebc0a30885 0x93c2d14dd985ba 0x28c4654ddb8b0e 0x377e05189ac9bbb) (w 0x29126f0c41d0e61 0xf226f1c2db012a 0x1c043cd4de5950a 0x1c0618c83010c5a))) (q (q (w 0x13ec3348d0d0cd9 0x2eea6f4c1f31bcf 0x15f43324bbb8c46 0x1a4467c4deb8b02) (w 0x2c6c4d046918aba 0x33e613182f69637 0x2bc26f6c5cf19fd 0x37be47188110a7e)) (q (w 0x360a6f8cd1d18e1 0x7cc4d94d838166 0x2abe1148aae9367 0x2372445c88b0a19) (w 0x27cc1a34df38c86 0x237433988ee93e7 0x20444e4851d0a5a 0x23ba6fac455034e)))))) (q (q (q (q (q (w 0x20444ae854317ae 0x14542a989c90eca 0x2540d949c991c6 0x9dc6e74df782e2) (w 0x2644048894a9b9f 0x100420186a7118e 0x37e61b7888b0e16 0x7026fdc095105d)) (q (w 0x14943944dfd98de 0x2b9e1c48ae69bff 0x326c700c1771375 0x381670081c29c07) (w 0x2152703c05b04f5 0x1caa704c2e705d6 0xb0a705c5290a4a 0x2c52703c2bf1c0e))) (q (q (w 0x14a46ff44eb89d6 0x37fe09b8344962b 0x18140824e0d8486 0x1894315876c9c1f) (w 0x95c5ce46258d16 0x26bc11f8d9c8edb 0xb0400f82329b3b 0xfa42aa4e11857e)) (q (w 0x16da709c4690be2 0x28ca70ac59504c2 0x117c5404e1782f2 0x384c28d85290a4a) (w 0x29444e18a9b153a 0x1c5c38d871d0f5e 0x26ea540c5cf074a 0x3ec24f417d82fa)))) (q (q (q (w 0x142434684af0c12 0x104c46e851b1602 0x2384234845f118e 0x1ebc38a89d70802) (w 0x5d450844138e2e 0x18263708e10893f 0x15a44754a118d3a 0x3866476894d0c7e)) (q (w 0x30fa70dc0b114b5 0x2cc0e14e1d8b6a 0x388614582ce9c3f 0x146c711c67911b9) (w 0x389e28d85529c4b 0x329a714c0bd059d 0x1a847054e2b98d6 0x38be0bb8ac09c5b))) (q (q (w 0x29ac3da86591a65 0x19445cf47b58d1a 0x113a328c7b50ca6 0x5b434a4653882a) (w 0x1ed62d2866682db 0x13dc2d984810bfd 0x2e7e3338669155a 0x340a699c4fb0cd1)) (q (w 0xab45364d03846e 0x12342ff4e3199da 0xba442a4e338f96 0x11f42b04e3585da) (w 0x3362624cc491c6f 0x2bc42b0855d0a76 0x1f2c4088e3996d2 0x76c0eb81cf11be))))) (q (q (q (q (w 0x7543f788e30392 0x5746218ac89c77 0x38fe1728c869c7b 0x7843f7849f1021) (w 0x2e43e589bb03ca 0x39060e480b3017e 0x6fa721c0711375 0xb5416741bf825e)) (q (w 0x2eee5dd868c9c8b 0x40c1678cdb1c85 0x1a3c2dd850c9c87 0x1fbc70188109c8f) (w 0x70c08181e503c2 0x380e72081c9038a 0x294446f8b891539 0x2c6c38d85150a36))) (q (q (w 0x39262e783851342 0x3052725c6c914e1 0x30560d9836f0122 0x389a726c6d30d52) (w 0x33642b04e2788da 0x2bc62378af09c9f 0x2a6c728c67711cd 0xe541cb88549ca7)) (q (w 0x253c3828c14872b 0x395e28e8c049cab 0xdb272cc5e510a9 0x4bc4de4e5b82c2) (w 0x15724dec1c10386 0x381272ecbab09e2 0x70a702c1bf1936 0x5d44dd4e439c86)))) (q (q (q (w 0x326c70289bd0172 0x390c0e249bd83d6 0x390e26281aa9c0b 0x15742af84f319b1) (w 0x398617787ca9cbf 0x252e4a58c67089d 0x319e1348cbf1955 0x396258fcb1f0bfd)) (q (w 0x11544a94c6798ce 0x136c34589670b9a 0x28b43da866d0c46 0x2d2265fc8e511d2) (w 0x1a2c4b3862309b6 0x33b430085cd08aa 0x396647288e9145a 0x19b4731c4c315e5))) (q (q (w 0x28b467687b51482 0x399647288e311d2 0x28cc65681751c01 0x7a440887ef0f96) (w 0x254a700c1e303ce 0x19b45e385df090a 0x160c47188e9145a 0x293c21983c88bbf)) (q (w 0x19dc4754e678bfe 0x10d407586029cd3 0x157c55684fb0866 0x1f2c0fa848d0ac2) (w 0xb5416e82db11d2 0x5a40b640eb91c6 0x5b62e785f282d3 0x23a2735c1690d39))))))) (q (q (q (q (q (q (w 0x2aae2e685cf1556 0x15824e6caad1399 0x14ec29f818f155a 0x158429f8aac9cdb) (w 0x178c1e4453f8abe 0x39c631b887a9cdf 0x39ce04f809b0d3d 0x17d42f983e70b45)) (q (w 0x157a73ac29f0546 0x399a73bc1f5091a 0x11ec3004e798982 0x1a4c31c811a9cf7) (w 0x330c218842f0202 0x157455684fb09e2 0x20442a081ef0a7e 0x330e471837d0706))) (q (q (w 0xb0273ec9eb0ab9 0x9bc6124985930a 0x389671286509cff 0x226c1c288df03b6) (w 0x39045f94e8191da 0x196c32887ef0392 0x237c33c88dd0a36 0x20bc476889b070a)) (q (w 0x38944764e819d02 0x226c477838503b6 0x100c4454e2591be 0x26dc463815d1d07) (w 0x19443f781c91c02 0x19e446e851b0cb6 0x237c33b88e704ee 0x2204476889b070a)))) (q (q (q (w 0x2b44dd465b9d02 0x20ba740c1bd15a6 0x196e4778e250cb6 0x196c712c63f11d5) (w 0x15a4653465b91da 0x3a1e58a8c2e9d0b 0x5ec744c1eb136d 0x146c29688dd1022)) (q (w 0x23ac31f88ec9d17 0x3a3e723836e9d1b 0x1c5c38289d70f5e 0x37e45a64e918e2a) (w 0x8fc7238b590aa6 0x33dc3ab87650f6e 0x2f5c1a482d51c9a 0x146c0b88e910746))) (q (q (w 0x19dc33c88e711ba 0x76c44d88ef070a 0x3a447284b4d91be 0x2d626fcc1710a36) (w 0x393447387570806 0x391e44d81710cee 0x146c6fc8bd705aa 0x76c44d88ef070a)) (q (w 0x388c5a688c711be 0x1f2c17785fe969b 0x23a422a84610b9a 0x1ebc67185530d1e) (w 0x3a4e38e89c30e2e 0x3a561ac835d10a9 0x2d625a6cb4d105d 0x1a3c20087ad13ae))))) (q (q (q (q (w 0x17fc2d785cd165a 0xb543e5847f1ba2 0x37e45fa8bd718da 0x237c0ed83850a36) (w 0x196c477889b1c46 0x3a5e5a68881105e 0x173c67e8a810b81 0xe9438a87b904ee)) (q (w 0x388a540c38505ba 0x23a416e83a51bf2 0x226c47783851d2e 0x220446f882f03b6) (w 0x3f43804df9969a 0x142c34684af01fb 0x277451287af06da 0x146c0b889910d96))) (q (q (w 0x18042f38bbe9d2f 0x121467a4bbf8bfe 0x388a74ccbbf19eb 0x37e446380a31d2e) (w 0x20bc0ed8b4d1102 0x226c477838511be 0x2d36302865b0c9a 0x270c58fc5cd163d)) (q (w 0x1fbc174871d163a 0xd241af8e950746 0x226c477838511be 0x136c5f84df98cb6) (w 0xba41768beb10aa 0x1882711c89b05aa 0xcc474bc33d16c6 0x9fc42a86d10c66)))) (q (q (q (w 0x388c6f88223059e 0x37e412f8d530172 0x146c5fa86770ad6 0x237c5a6867911ba) (w 0xcc644d865b11de 0x17646fcc27706d5 0x12c43cc82190632 0x1ebc347868d0842)) (q (w 0x1c5438b83e50e0a 0xe141d28c1317d6 0x2c7c34742198a36 0x1c5c38e87af1386) (w 0x21541838b348633 0x17fc30085e10b62 0x1a3461087e68963 0xf243ae84ab0f5e))) (q (q (w 0x1154242848b0aa6 0x1edc17f8a92890b 0x239c3478b3504ee 0x180425885cd0b62) (w 0xe8c24283490bfe 0xb6416b87cb0632 0x220410c82d505b6 0x237428d8bf50662)) (q (w 0x238c47088b30cf2 0x23bc1c288df10a6 0x181432d864d1136 0x3e417142198bde) (w 0x26ea171c36f06d6 0x97c7408177195a 0x1fbc3e5835f026a 0x78c0f381e91022)))))) (q (q (q (q (q (w 0x196c46f82190392 0x1ebc7294219969a 0x9fc42a43198e2e 0x354c6628235059e) (w 0xb946a1825f1be2 0xe8c5eb834905aa 0x23a444d83850632 0x19e446e851b0432)) (q (w 0x23bc46f865b169a 0x22045408e508633 0x226c47088b30632 0x86447488ef11be) (w 0xcc60bb8d528633 0x90c3d68b550b95 0x5dc1b689bb0e0a 0xd1474082ff02ba))) (q (q (w 0x4d4745825f0682 0x20443f787cb06be 0x7240f181e703d2 0x237c5a682190632) (w 0x196c44d88ef070a 0xc663228cbe8433 0x1c5c38e87af1386 0xb5417483a51d2a)) (q (w 0x226c477838511be 0x17bc10c88eb0cb6 0x270c3228e58890b 0x237c38b871d0f5e) (w 0x2a4e2f784b1870a 0xd2458fca491cc9 0x121454983a3166b 0x196c44d88ef070a)))) (q (q (q (w 0x17bc440821911d6 0x2a4e32288e4890b 0x354c2b38b4d847e 0xba41768e951a72) (w 0x864475865b11c6 0x15b40628c5296ab 0xb3c67685ff1736 0x15b614085e11b06)) (q (w 0x34e46508e211aa5 0x3a546f8823510aa 0x196c4718b550ada 0x23ac6b88a928adb) (w 0x1214417856d0432 0x19f446e44859102 0xb9c3e58e270adb 0x2d341654b5591be))) (q (q (w 0xa0438e89c316aa 0xe141a48e950746 0x23ac32d889b11de 0x121447488810432) (w 0x2d5608e8956969b 0x314e048826f146d 0x47417f89b106d6 0x239411f8c59067e)) (q (w 0xe9438a87050c8a 0x23ac44d88ef070a 0x336c4dd4ca18432 0x31640828d1d1b6a) (w 0xb5452488e5047e 0x220410c8b4d1942 0xb9c04280e6969b 0x204422a80b303da))))) (q (q (q (q (w 0x389c0e985530f96 0x1c144eb87af1386 0xe8c38a87170e3a 0x226c1c283491d2a) (w 0x146c10c88eb0cb6 0x35aa650c8ef11be 0x11544638aa3082e 0xe141d28c131d26)) (q (w 0x19f446e851b1136 0x23926b5c8ef11be 0x37c411f8d719492 0x23746508d6b05aa) (w 0x8645a6882f0cfa 0x2d3624288e91102 0x18a42ce82e10be5 0x1a2c70989af0e56))) (q (q (w 0x270c47285290a4a 0x292458e87af14a2 0x1fbc38b871b0e3a 0x22cc1a4835f0746) (w 0x226c1c2885311c2 0x16744d7462991d6 0x294447285f3163b 0xe141d2871b0c8a)) (q (w 0x8bc44088eb1136 0x2d3447385cf0432 0x328624288e911de 0xcfc68e8cdb18a9) (w 0x35c466dc23f18b2 0x196c46f86291ad7 0x173c10c822f1102 0xb544778b4d11ce)))) (q (q (q (w 0x121624288e91942 0xbc43e58df70ad9 0x20bc242865b1d2a 0xb541d28715129e) (w 0xc6444d88ef070a 0x1c5c38e87af1386 0xe1446f82d5074a 0x23ac32d889b11de)) (q (w 0xc66474882f0432 0x3a542f08ced1525 0x2c7c10c88eb0cb6 0x86432d88e90632) (w 0x3d42328aea8633 0x338c1b6809f0136 0x26444ab8c1316b2 0x1c144a7851b02e2))) (q (q (w 0x1c744e1871513ae 0x15b41c282dd074a 0x237c42985b90632 0x20bc242889b11de) (w 0x266404a87ca8633 0x12c44b282d505e2 0xd2474a83a30e2a 0x196c44d88ef070a)) (q (w 0x12c6474821911d6 0x29243d789c3197d 0x237c1d287170e3a 0xb5458f456d870a) (w 0x23bc258856d0c53 0x226c47382190cb6 0xc644738a81090a 0x226c47088b3105e)))))))) (q (q (q (q (q (q (q (w 0xc6624288ef11be 0x1f2c258c0b5089d 0x119423688c70826 0xe94609845508be) (w 0x23945fa88e905ba 0x19f446e851b1492 0x121446f8219070a 0x104e44d865b11de)) (q (w 0xcec1628091038d 0x28b40ae85950462 0x1c14322836f11ca 0xd241d1871512ca) (w 0x196c47788eb070a 0x239c13b8219045e 0x15b6242889b0826 0x28b43a1c743057d))) (q (q (w 0x1c54524896511ca 0x15b43148385074a 0x864117865b11de 0x226c20988e704ee) (w 0x104c4738a81090a 0x238445984850632 0xc6647788df1136 0x2cc0df83310379)) (q (w 0x177c6b841bf826a 0x2f14336433186be 0x8bc52488e5145a 0x2d4a198c35f0662) (w 0x2fb2209c5cb0652 0x1c14161836d0122 0x2eec2a7448592ca 0x117c242875b0f5a)))) (q (q (q (w 0x2204198838505ba 0xd1417f8231037e 0x4d474588c70682 0x1fbc3e58e0106be) (w 0x79c0f4882f1022 0xc640e481db03c6 0x226c477865b0432 0x314c1b741bf91be)) (q (w 0xdb210cc1711322 0x253c38289571706 0xc660b883a50e2a 0x23b4198c66f1c49) (w 0x23722b6c1bf090b 0x270c2a9851d0ce6 0x20441c183a30e3a 0x2e6c32f84551a16))) (q (q (w 0x38d463385fd0bfe 0x226c1a483591d2a 0x18a63378a488bbf 0x23a471a8bdb145a) (w 0x2a4e31488e48cb7 0x15b42ef865b19b6 0x177e0df88df11d2 0x8ba32dc1311375)) (q (w 0x8fc2db8aeb8cde 0x6fc338894d1956 0x2c7e44085df0bde 0x253466d8e191b39) (w 0x36725a6c5ef1102 0x25342f78cdb15d6 0x177c0df8b1f169a 0x2c742fb4aeb9102))))) (q (q (q (q (w 0x1c6c236822f14a2 0x38241d387cb0cde 0x11b44e44b1f85aa 0x1a4c05b87cb05ca) (w 0x2e94635865f194e 0xaa4337822f135e 0x2c7c16882cb1a6e 0xd6474a8a93047e)) (q (w 0x1f2a154c89b0692 0x382426d859d1782 0x17bc6a18a151b72 0x25246fa49c985aa) (w 0x1c403385b501be 0x19a462a80b7146e 0xc9401b83d905fa 0x2e942cd82290c72))) (q (q (w 0x27241178105167e 0x316466d833f05aa 0x19c41548a93047e 0x22042ef85ef15d6) (w 0x6fc46f889b11c6 0x9a61348b3c8553 0x7122efc671037d 0x254417813503d6)) (q (w 0x1c1417149c98122 0xe9437f871506a2 0x25745d94aeb84ee 0x11c3c0826d163f) (w 0x2b8c1ec856519fe 0x37442ca85990b9a 0x16a411d85fd0c02 0x169c2458600808f)))) (q (q (q (w 0x169e32b85f284db 0x294457586ff0ba6 0xb741d2871b0c7e 0x8bc302864a967b) (w 0x7c07c85950d42 0xafc1b7836b0462 0x1c544b2870519fa 0x9dc2c183a514f2)) (q (w 0x17940238854969b 0xb5416d8ced0f96 0x226c42988b3169a 0x239c2d28bdb0c9a) (w 0x2d0c7388d0a808f 0x21542f289531732 0x19bc1178b3f0b26 0x19c402383831022))) (q (q (w 0x238c54985a517b6 0x59c2034b539136 0x170c2e8845f1022 0x18442f985f7072a) (w 0x2d3436e859d0b5a 0x1a6c39a8a930b06 0xdac00f80f90d3e 0x33f452882bf06de)) (q (w 0x1c6c4b287050f72 0xdf41d28a790e2a 0xb7432688531166 0xe5644d88e704ee) (w 0xdac11882ff067d 0x1c544b28705057e 0x239c13b82dd074a 0x231a5acce951136)))))) (q (q (q (q (q (w 0x10bc2148091089e 0x17342f5897b148e 0x19a42a184db0d26 0x2f6c31c859d0b56) (w 0x19bc1178b3f10aa 0x3a545ac83831022 0x2a4c473827711c6 0x237c5a988e9072a)) (q (w 0x5c420345eb9136 0x1cd430880a50b86 0x1a7c34d86dd0d62 0x3e42e8845f08da) (w 0xdac2f985f7003e 0x33f452882bf06de 0x16744b287050f72 0x29e45a687150e36))) (q (q (w 0x160c13b82dd074a 0x104408089ba880f 0x1f2c22a843903ee 0x2b3c2aa85430112) (w 0xfc45e285010792 0x199c336863709b6 0x270c38a83a70692 0x90c15f86f512ca)) (q (w 0x238c2ca85930462 0x2d4c47482dd11be 0x2d46e3882e8203 0x231c3e584510122) (w 0x17dc22a845f08da 0x163c15f89650f16 0x19cc08288dd0462 0x16742d58d0b0cbe)))) (q (q (q (w 0x23a416e88df0202 0x226c337822916a6 0x17cc709876c8203 0x270c38a878b074e) (w 0x4122a1c6f512ca 0x16742f98795177a 0x150c15f82310b2a 0x19bc11781010b9a)) (q (w 0x101c1c1837f1022 0x160c2f58229052a 0x239c13b83951526 0x2d4c47482dd0bbe) (w 0x22cc154856d0c9a 0x237c44d885311c2 0x1ac4dd4101837e 0x35044db81c5195a))) (q (q (w 0x13f433641bf826a 0x1f2a154c35f0b56 0x20bc40887ef037e 0x76c0f181e703d2) (w 0x40646f81010392 0xcfa0dfc1711829 0x336a192c3250656 0x2f5c1d182d50692)) (q (w 0x18fc7344395870a 0x31470e440791da 0x39fc51b44fd88f6 0x150e080889b1c7a) (w 0x31bc653861f068d 0x13f42a180b9017e 0x19e446e8219105e 0x253c11f83850202))))) (q (q (q (q (w 0x226c1ca87150e0a 0x2abc4de8ac889fb 0x9bc148882f06de 0x336c1658d1d037e) (w 0x13f433c82d511ba 0x23ac11f88e319d2 0x1c1447684070c7e 0x25341ca8715129e)) (q (w 0x40444d88ef070a 0x7bc5c485f0837f 0x864408864f105e 0x237428a85230d16) (w 0x23a433c8a9b0b9e 0x239c31f88eb037e 0x1c143d78a51080e 0x1c5438b871b129e))) (q (q (w 0xe14080894d072a 0x2204476889b11de 0xb6c56587ca837f 0x2440e08a7918de) (w 0x5c44178e3d03de 0x40433c88dd1592 0x101e0ae889b070a 0x2bac16a82db1c65)) (q (w 0x238445985cd0baa 0x226c1c2810110a6 0x1eb43128cfe89fb 0x1c1416c82d714c6) (w 0xe141b78c250e12 0x23a427e840704ee 0x19dc4738277167a 0x214c47088b30c0a)))) (q (q (q (w 0x160c476889b070a 0x389447781bf129a 0x399c2b041bf91da 0x159c4dd44fd8ec6) (w 0x20bc0f78d411772 0x23740e982191022 0x1c144eb87af0cfa 0xe5438a8717129e)) (q (w 0x23ac52488e5047e 0x23bc1c281010cee 0x28c4c842199136 0x15b633b8d708a87) (w 0x176404c804101a5 0xb54463868b0f96 0x1ebc35a8455091a 0x1c6c4a985fd152a))) (q (q (w 0x145428f85210e2e 0xe8c3f782950bc2 0xd241af8e9514d6 0x3104332866d0c46) (w 0x15b433e85a511ba 0x238c47088b30bde 0x226c47783850202 0x86444085b9037e)) (q (w 0x16e60fd853e8adb 0x1f2c46385d188fa 0x5c40d98df70146 0x156407f45d991c6) (w 0x2ec0318d111a26 0x16740e18acb136e 0x11544dd8b2702ee 0x2ee40f7853f1a82))))))) (q (q (q (q (q (q (w 0x74c40885d9105e 0x1c14471867d11ba 0x23ac38b87af13ae 0x253c33b8a4911ca) (w 0x6fc16e8bd70e2a 0x22042b688e90202 0x74e44d88ef0432 0x1a2c71a85cf11d1)) (q (w 0x3d418c870106b2 0x147c4ab836d05aa 0x253c3828e550f5e 0xe1438a87171d22) (w 0x86644d81710c9a 0x13dc57e84291659 0x188c5cf8669155a 0x2aac67b868b046a))) (q (q (w 0xc4c61e456d91c6 0x9ce1b7836d04e6 0x27405080f70e89 0x1c2c353899112ae) (w 0x391c287851f04e6 0x1d5c2b688c70806 0x94472a8e4d0f5a 0xe8c1ca82d50692)) (q (w 0x22cc0b8821917ae 0xe14080885311c2 0x239c0df889b11de 0x37f207bc60503a6) (w 0x2b2471e81ef0172 0x2a7210cc89b02ba 0x120c47487cb05ca 0x157422a8aad0902)))) (q (q (q (w 0x148c40881ef0a7e 0x1c6c7488a510a2a 0x3a5a139c38511c6 0x215436881c70c66) (w 0x2e4167827f00e2 0x97c6f88d53046a 0xe5416a83490ad6 0x8641398bd70746)) (q (w 0x40434180f7105e 0x6fc44d88ef070a 0x3de46e81d311ce 0x20442ff85230e19) (w 0x23a43e585d9091a 0xb7416d86a70f5a 0x3094385870505aa 0x9ce1c2817106de))) (q (q (w 0x3ac61284070d05 0x220413b8273105e 0x40444d88dd01ee 0x74c47381bf11de) (w 0x1f2c22a85b881ef 0x173c2f982e50be2 0x23944d7859d145a 0x238c38d8a510c8a)) (q (w 0x239c0df88ef0202 0x3dc33c822f11d6 0xe546b8427383a6 0x5844088273072b) (w 0x220433c889b11de 0x314c472416181ee 0x1c1432281b306de 0xe52139c89b129e))))) (q (q (q (q (w 0xe140b082730e2a 0x19e4475889b11de 0xb420b0c0f71102 0x28b406285cf1806) (w 0x2ee44d78ca70b3a 0x191452888e5047e 0x239c0df88ef0e36 0xe540e9822f11d6)) (q (w 0x220433c8161105e 0x58607b889b11de 0x28b467682d51699 0x1a2c6f685cd11d2) (w 0xdac472860b0c22 0x1c143dc86450f5e 0x214c45987150e2e 0x226c13b864d070a))) (q (q (w 0xb7459a427391ce 0x9cc5eb83a305aa 0x226c477838511d6 0x58433c81d3037e) (w 0x23b419880f781ee 0x6fe33880f682c3 0x47461f8011176d 0x74e4c889570122)) (q (w 0x329c13780c5146d 0x330c10c8bb906de 0x239411f81d3105e 0x19bc475822f0c8a) (w 0x19c444d8705129e 0x40407b816111ba 0x1764521836e83a7 0x9dc382894f02e2)))) (q (q (q (w 0xdbc0488e3c8433 0x20bc0758cc31332 0x237438289650432 0x226c0e9888104ee) (w 0x3dc0b0867111ce 0x3ae07b86730202 0xe8c16a83491ad5 0x21c408241d3874a)) (q (w 0xe9c2f983490b9a 0x34dc32f86928433 0x28b410c82d519b6 0x239411f89af0b3a) (w 0xe0c40885411492 0x1e2c08081d306fa 0x3dc337822f1136 0x5840758715037e))) (q (q (w 0x18a402388e483a7 0x11e1d282dd11d2 0x63c42a80890871 0x1a4c31b86390792) (w 0x231c542854111c6 0x2cfc20084030b9a 0x1844472850f19fe 0x2a441b88a490c26)) (q (w 0x5c436589dd144a 0x330c408882f0bb2 0x8bc023837d0706 0x3dc46e810111d6) (w 0x226c0e9888104ee 0x3ac38a81bf11ce 0x19cc07b866f02c2 0x100c547404781ee)))))) (q (q (q (q (q (w 0x3ae11a81048113 0x157207bc2770e85 0x157c2418161955a 0x74e0fe8e5e837f) (w 0x1f2a10cce031cc1 0x37bc22781e1016a 0x23ac4c985031542 0x26d43b188ed0c7e)) (q (w 0x238c0e4847b0abe 0x11c0808e3b105e 0x10cc2138c7c84e7 0x11ec2af8273155a) (w 0x72408088e3136a 0x7943f74273808e 0x2eac3e584f30663 0x7244718e770aba))) (q (q (w 0x38121cace3b105e 0x20bc0e48e410432 0xd4c4bb42199c76 0x38f44db80910fde) (w 0x9dc201888b02ba 0x18fc475867711ce 0x226c1c281c90202 0x11c71d882f11ba)) (q (w 0x16946208bcc880f 0xe5447186771ae2 0x14fa21cc0470202 0x2b242b6c53b14e2) (w 0x239c13b84031116 0x220420388ed0872 0x238c1ca85150432 0xe1402381c90202)))) (q (q (q (w 0x9cc463889b11de 0x1c1c1b7427391ba 0x1fba21cc2771332 0xf242dcc1df1366) (w 0x14c4299881114e2 0x38ec1ca882f0a6e 0x123427e45d991c6 0x86444082db0f96)) (q (w 0xb540e488e3072a 0x40402385d904e6 0x204424385b88433 0xe54417854113d6) (w 0x40410c88e31c76 0x77c4084219808e 0x74c63787ef02ee 0x39043e581c50386))) (q (q (w 0x20bc0e488e31c06 0x19dc5dc42739c76 0x5dc4bf89bb11ce 0x20444db89c91a82) (w 0x226c0f281e10fde 0x115471d882f11de 0x9cc44081c90abe 0x239a1cac101008e)) (q (w 0xd4c724863f1cd2 0xe543e581d30fde 0x226c47188ed129a 0x40402381c911de) (w 0xe5646e821911d2 0x6fc27d83310f95 0x6fe0e4855d11c6 0x23b41ca86791c49))))) (q (w 0xb740808047037e 0x11c08082731102 0x231a139c21911d2 0x14ec2038561031e) (w 0x1fbc40888811bde 0x238c0f281e11c06 0x38ec41781c90202 0x1cac515008e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(16,1425454),(22,109412682498185),(26,752189109372567687),(35,12482953248),(37,65288783422205408773849233),(40,900811744359817350),(68,109411771653779054783848495),(69,343044507442768502263795587876567878074506),(71,918845935957803149),(99,70730204205267426326708425),(117,8929061902373264679081),(123,747785909949320968928634470447),(126,4427745561524495343667),(127,544757696257681158551681302668),(128,15033909334),(130,1089973376754548902),(134,703177750965524787600633831443),(176,9187505493132220924064),(178,1121528814205796553),(180,117570471193471488694116358),(182,13577366650333239771184),(190,6899789433930282745942),(198,981886983952629915),(199,1026944424327389391),(219,9335137988668561154249),(223,1121520017038032929),(233,1026944424863801489),(238,111225787599529900205940815),(261,194621209362531),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(268,16174760022),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(273,9298280541963685331113),(279,16242262243),(281,1324114368224616454),(290,1035923583082487942),(303,133603012108435),(304,128104850071694),(308,127008761127081),(310,1085494517279621265),(313,138553230573654),(316,13355924648406880313355),(317,10994736881380184383498),(324,1058448728514674830),(326,1053944579064430763),(327,1053937981860438154),(328,1053944578930204810),(329,1053944579064422543),(340,136904701452441),(368,15089945614031377539106),(369,6368958896100940945220405467365416),(380,131953275027600),(381,136903694680169),(384,1378164161628233746),(391,1089973376486105234),(396,55613945279942773631615007),(402,12685058214),(408,83568655343633),(444,842269348727054478),(458,547235390684058890695034142737),(461,138551150198940),(462,579425459774628589491826786438),(468,37783101309053011734274065),(477,14499591248083033849922),(478,123159866613912),(488,12027736546106405347334),(502,125732122559049518329413640),(505,70428415427167397363171462),(508,136903225057464),(510,1049431082355728518),(515,4422025845074074703284212695695407),(516,12175328513094859710474),(517,12175328519691929477130),(519,1058460275534569670),(521,5111783787408652626005323712716967),(540,32340979549718945017839630),(542,12322906976431257542726),(571,9298244509316563935374),(572,1026937277300465809),(578,16980574294),(591,720663362091032723),(600,936862535503831185),(628,1117015863091470423),(629,12987052816778052313120),(631,136354475475033),(643,616566985867709923647262523424),(649,8080619775119255486618),(668,626471413208890032881357258924),(671,9187505493131415257245),(673,86441553765684210439553055),(674,1441205211099496473),(676,9298172442926029996188),(683,2535581007247682056356713288040480),(691,1058442130840871051),(693,15705358563),(694,75264524628598619060306077),(695,136355079839911),(720,62481017768964913116192491671568973864),(721,13282196222757367775272),(723,13577348635934797013040),(729,1080992019110232232),(730,936862535369744523),(731,9150666051479267508390),(734,827043686533867342118183862342),(741,9187577558973266985127),(744,9187505493131348123793),(749,13429788191944845393964),(756,1135039063399416012),(758,76171219020335037466517712),(772,117579178250336761234669608),(780,134702658117778),(790,13724918087124272185396),(794,8966135550450710519986),(798,1135041812513849524),(805,1837534626316075094),(808,4612231007314788188192),(809,986402681496125579),(813,689133765377704022),(840,9039918025895102906524),(842,14351864145614343323654),(843,1035941727305842822),(844,14499438098204019736582),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,3023169),(851,3514655),(852,3547451),(853,29319698112943135964528654),(855,3318029),(857,3318031),(858,3481873),(859,3547409),(860,10219946622982417875010),(862,3449113),(863,3547417),(866,3416349),(867,3547421),(868,9187573055923462873301),(873,3547423),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,1765477032278147158),(879,788217906391629963),(880,3186983),(883,3186987),(884,3219755),(886,11031603362225638146114),(887,1445681871819423758),(889,3481903),(891,34155991687194967395319822),(892,34458075442046894512341010),(893,3219763),(895,18943669410322359421730862438394748962),(896,4427745561524495081490),(898,3383611),(899,2580783),(905,80273610948675),(911,1445717609772875824),(912,3187043),(913,2028448957264014187361744988487686),(914,3219811),(915,37782916796570231252451357),(916,14942313105852063088706),(917,15052993570294320398402),(918,3318087),(919,3219787),(920,262473514573395310948597170186),(921,80273610948709),(924,1661872248267030542),(926,3481935),(927,24181431311148993462222862),(931,2810177),(932,3449175),(935,2842945),(936,2842911),(938,3514715),(940,711649014735487006),(944,3023201),(945,123709354016928),(947,1035908187906162790),(948,1089951383434608754),(955,2974017),(956,32644945066125572801159182),(958,32342381650910976496189482),(964,1080944184179867760),(967,1661890388665163808),(968,702641815480746012),(972,297140974714950986839901093940),(974,1116972981198831736),(975,1053922586415644778),(976,26296350451642499535708185),(977,3579064710499651502097),(978,3449209),(979,1013423729370775712),(980,11585118278274758623261),(981,1026919683100868776),(983,3416445),(984,1589839391898402848),(986,1121530463808970936),(988,3383659),(992,1441184320109936669),(993,114363102478351),(1010,684627416971264024),(1011,2434178864865468816020628893401122),(1027,4169450593402606714912),(1028,1058459725644046478),(1042,282270278151781429998077952006),(1043,194067560792096),(1058,2974049),(1059,783706608773414958),(1061,837749804301860922),(1062,12349259815),(1064,927821796849270862),(1066,98967590600790),(1068,981864992377716826),(1070,1008886590141939808),(1072,66497856896837421320347796),(1073,7822338331537795268742),(1075,24181431311140196295327758),(1076,23879015370781403396653070),(1078,8634058125577939419334),(1082,9298244509318241714380),(1084,1135006073687965820),(1085,1085492868750647503),(1089,127008761307271),(1090,127558852665479),(1091,1945599024791339022),(1092,1103507267864068296),(1093,27808651491857247890653210),(1094,1058460275534053515),(1095,9298244509318241714379),(1097,1121528812326559913),(1098,1121523315305160857),(1186,95667176218673),(1187,12322934001327489499206),(1188,125359158403281),(1189,72543814313632103021019278),(1190,2031846),(1191,3383583),(1192,2629919),(1193,1121528814205984976),(1194,157783945510944),(1195,10551947470165694996502),(1196,932357836364718222),(1197,932357836364963985),(1198,3547457),(1199,1711436585662906427),(1200,157783677075488),(1201,8264979067335235330075),(1202,3383599),(1203,1585320401054597151),(1204,2892063),(1205,1589788262728384526),(1206,1292586425275514911),(1207,8855473062466563088465),(1208,8855148803293056737310),(1209,2028448957264014187371642338213922),(1210,1035925782508257414),(1212,10066796595),(1214,136355146186839),(1215,309519165923712734181814820878),(1216,1441214006924009504),(1217,8855419025868775497821),(1218,1292559484488859662),(1219,1080949679992578107),(1220,136355548889175),(1221,16644833376),(1222,12349489175),(1223,126456320155706),(1224,10551947470165694996494),(1225,1135040712935071945),(1226,9335174022963675136160),(1227,4868362681491353118093168675512459),(1228,11142315338119512449038),(1229,747772005199160331514836926478),(1230,123155906691105),(1231,1013406134097330321),(1232,1441220604195176496),(1233,623997044324487280414646984908),(1234,109962371203209),(1235,1364608281359892494),(1236,2213875027614258954266),(1237,72846340947973834312122568),(1238,14508844000472858901004302),(1239,127558852821167),(1240,2213825479221526577166),(1241,1013424278857834649),(1242,1085491219751624864),(1243,87971601793177),(1244,932341340871843994),(1245,80273610948694),(1247,1121528813870399686),(1248,6235720156976914792584),(1249,3514721),(1250,2892097),(1251,1445708812874547232),(1253,2213825487468333629454),(1254,75264524628598617919791264),(1255,24181431293134594952708110),(1256,1292586425543950368),(1257,3121473),(1258,3579082729847909646368),(1259,3383643),(1260,2892123),(1261,2842939),(1262,3416379),(1263,2580767),(1264,4612172457219889520669),(1265,1134987379708313724),(1266,6862904954082770862138),(1267,9335079445721628926112),(1268,9335079445721024561305),(1269,1139536065151606984),(1270,10604142622),(1271,16241639454),(1272,67705712620638843091812430),(1273,11585302958295141015578),(1274,3383639),(1275,16913465468),(1276,1035929630799093894),(1277,3547439),(1278,127005539819670),(1279,2892119),(1280,297135834677144667480610062360),(1281,136901144289430),(1282,932333094467485835),(1283,932347937941610635),(1284,932341891634380959),(1285,14315123807345938333762),(1286,16644522042),(1287,16644292638),(1288,50180425894263872336332128754988285986),(1289,842261101920067731),(1290,1139547611231617208),(1291,2892079),(1292,82473171107974),(1293,842260551895662682),(1294,932341340804694166),(1295,16242180192),(1296,3383631),(1297,2892111),(1298,3416411),(1299,9298280537558256320614),(1300,1139547611231748312),(1301,1292583126337929242),(1302,1121524407836917846),(1303,62871780463815627174445190),(1304,564568667813843078033297686688),(1305,932332544577454225),(1306,127558852591791),(1307,127005338452110),(1308,27808651527870649867649046),(1309,138548934582331),(1310,1035930179346415677),(1311,1089973374874959933),(1312,5111783787106310499644423416447148),(1314,2066251526631850164238),(1316,1982567),(1317,16711983288),(1318,102816686481555),(1319,132505715417264),(1320,3481969),(1321,12987052816778589241376),(1322,1135030266030686301),(1323,1080987070167130256),(1324,1080961228824969360),(1325,1040445877024571527),(1326,309519165923766777377276010522),(1327,1441182670238515217),(1328,2066251534878657216526),(1329,3481963),(1330,4746653365566657063391271668760710),(1331,8634058125027579117706),(1332,833263249520951440),(1333,4612208486565724749856),(1334,9298244509318241452204),(1335,2213875032012842336282),(1336,1085492869623087313),(1337,2028404384168011861222355525255174),(1338,132505110683697),(1339,11142315338119445266446),(1340,2213825487468602064910),(1341,37783101309053563100954672),(1342,936862532081139847),(1343,1053944579265749130),(1344,2535581007247792759327057645002784),(1345,9150422825756194070571),(1346,1121523315976560841),(1347,3121467),(1348,932333094467453063),(1349,1058466322848465038),(1350,96218677321870),(1352,3416427),(1354,1085491220020134095),(1355,131953073455153),(1356,131951059410991),(1357,14020088508102268911676),(1358,13577366650333239574576),(1359,8412728729038447386824),(1360,1026942225639629000),(1361,936862535503962271),(1362,1080963428250878096),(1363,1103507267595632840),(1364,1013430876397363357),(1366,1121521666642092236),(1368,76171514204269013838266580),(1369,1026944424931451080),(1370,136903694032953),(1371,75264635363109006095352008),(1372,616566683083077915697698963595),(1373,8855450584058294812829),(1374,8633913992245169840270),(1375,9298280542513307254996),(1376,720663361889640587),(1377,123709555318944),(1378,1117016416404635800),(1379,123709823721632),(1381,1013397337668722827),(1382,119310837670022),(1383,12987016787981636993041),(1384,932353984919879819),(1385,5866758253904959512715),(1386,1013412731167121555),(1387,29319845722898681519357974),(1388,10551929440923711389721),(1389,101167217688723),(1390,2028466291749516060052333485178886),(1391,18136064199188913963876366),(1392,8486439136441965019275),(1393,127007620407462),(1394,1292566082363932698),(1395,15089999657227509891106),(1396,1441220603993653277),(1398,13356005721448725102666),(1399,1121528813870252208),(1400,8412728726838752960665),(1401,8892375597952793968813),(1402,1292586425275514912),(1403,29319698112917294823981070),(1404,579425459663903088503338655944),(1405,10551803340134145040406),(1406,9187505493132019638479),(1407,515043509127709532471063355532),(1408,12765709902292852490266),(1409,16241770542),(1410,114363102093451),(1411,29319845736440270149648410),(1412,1035947225267167434),(1413,9187573055923462799573),(1414,716156463458951310),(1415,29319698112943136233275424),(1416,29319698112917294823981078),(1417,132506655146153),(1418,122408351372412926619615298),(1419,1035925232752582790),(1420,932356186828841099),(1421,37782916774041237999517744),(1422,127008761045097),(1423,238056683044896),(1424,1589788262728417302),(1425,4612122915973512822813),(1426,114363102478471),(1428,34156139369260889183813712),(1429,1085491219147604103),(1430,1035942277397692616),(1431,240187873930747283524966146070),(1432,136904768684201),(1433,13577312604388260962352),(1435,1135041812513890484),(1436,1562802403186180128),(1437,1121523315976634537),(1439,136904701657257),(1440,37783212016548400826384464),(1441,1044962122311254216),(1442,623997044324487282064988283088),(1443,136905574113449),(1444,1121530463808970968),(1445,936862535235461255),(1447,11584965138294637936671),(1448,71032878431577794735104200),(1450,10552217703737335218207),(1451,1103507267192979656),(1453,3579082724901046706193),(1454,1121530461929537689),(1455,720663361956790411),(1456,10551893412126692425745),(1457,119861331779735),(1458,8117288055794293702795),(1459,124805241299082),(1460,123708816728209),(1461,616559428347343398083389521968),(1462,1292601816491884576),(1463,8117414157133615824923),(1464,282280554205720108030715330578),(1465,1378165815056424978),(1466,76171514204269013099806900),(1467,24181431311140196295327761),(1468,981886983818403975),(1469,9187564044322335940742),(1470,10551947485558790660121),(1471,2213861508018545573910),(1472,1585320401054597145),(1474,2434149150677748508063339809095720),(1475,720663361621205127),(1477,13577366650333239771216),(1478,9187564043226314293448),(1479,4169432579003828797472),(1480,12765709898993713274909),(1481,544757697290793403921059741836),(1482,3579078226248215167005),(1483,14020088509751939129436),(1486,2434149150677748454006948261855266),(1488,70124486732194071539032209),(1489,136904768684185),(1490,127008761258150),(1491,29319845686869884500394006),(1492,101165741334675),(1493,8892357587952868163744),(1494,34156139337730741036646417),(1495,9298244509318174605513),(1496,1589832797848731696),(1498,454634856505781752285016908601761049657410),(1499,1089973375546343570),(1500,1089998115900219527),(1502,238056682946592),(1503,75264524628591471362441389),(1504,34155991763778151360233489),(1505,12987070831177098764368),(1506,1044962122311344334),(1507,1121521666105114777),(1508,240186967199489069562191888409),(1509,76171514204269013838307544),(1510,623997044361412295409798979800),(1511,9298280542513911234761),(1512,72846451646456524242059469),(1513,936862535503929483),(1514,1441220604195176480),(1515,1441220604195110944),(1516,9187564043226314383566),(1517,139104932921525),(1518,10883876259756947619846),(1519,102815478497427),(1520,139104932790453),(1521,136904701575337),(1522,9335174030111171870889),(1523,34155991763778153507848224),(1524,11621863147636018077725),(1525,37782510941183409924735008),(1527,936862535436583047),(1528,136905506881717),(1529,87971601784974),(1530,616566985867709923647262515232),(1531,136905573990553),(1532,9298244509318174679241),(1533,53199119357155448965939336),(1534,111611974123661),(1535,1288112508703596558),(1536,14020088512500852293692),(1538,12765561280206010277917),(1539,87971601793171),(1540,116009685147786),(1541,871610736541905742518072639502),(1542,130567567578587403869487118),(1543,563003285641232413),(1544,94018647244934),(1545,37782510941179011878223904),(1547,4169401058204483584017),(1548,37782916774041237999452192),(1549,37783101309046964621672465),(1550,123615100291544634567647238),(1551,1441220608355901472),(1552,14020966716625668972576),(1553,14315123789751940145186),(1554,4611951757196500664346),(1555,122407096840658888262115334),(1556,1026944424931295389),(1557,8412728726288929980573),(1558,1441184319908610073),(1559,14905419600110645796898),(1560,29319808829438021958082586),(1561,792729752825897095),(1562,37782510941179011878215697),(1563,1085463729074946190),(1564,932356186829086859),(1565,119861331779730),(1567,8633913992245169733770),(1568,75264524660127665212891353),(1569,1013397337870123150),(1570,1013412731167154318),(1571,1013430876330262673),(1572,68917073685200126589739153),(1573,932341891634348177),(1574,94905289007702009469853725),(1575,10551947455322220896270),(1576,175934544412704),(1578,98416425255046),(1579,16616688737389691836617105506075492358),(1580,127005942472854),(1581,788210208669253766),(1582,65288783381671362860073107),(1583,8265082711149895884847),(1584,73148498426724169733521551),(1585,1121523862913589427),(1586,15369437304),(1588,1445681871819456550),(1589,127008760782983),(1590,11806479189566281744401),(1591,87421308977238),(1592,101166211129482),(1593,1089999768187879590),(1594,1121528813870399654),(1595,68917073748281311054004381),(1596,1040445877024710791),(1597,68917073730262514229903520),(1599,1053963823470960778),(1600,616563056637849639414261727371),(1601,16108011632),(1602,927828394320977935),(1603,13577312602188029493265),(1604,34154220651136306408243214),(1605,15436333086),(1606,1914091971288039472),(1607,8855274911783164182555),(1608,12987070831177165439005),(1609,126457662333006),(1610,8929251051358054056050),(1611,837768498281513018),(1612,788217906391597191),(1613,788217906391621767),(1614,8412526042313250930856),(1615,810742502202261534),(1617,8892118868581690892434),(1618,69823103782471361639809159),(1619,1040455772562309254),(1620,1094503917571063974),(1621,1053944579802652841),(1622,87421443252359),(1623,121510666330258),(1624,91270203826323),(1625,6862977020473640075402),(1626,1080977166776803345),(1627,8633787863964255625246),(1628,1013397337601654926),(1629,8892375604000980631728),(1630,1860030631871332366),(1632,12322906976431257542670),(1634,788217355763310608),(1635,4543804501660713809402361021595788),(1636,510083890325488161882828259462),(1637,76170628652458287555674268),(1638,75264672270106852683555023),(1639,2957607),(1640,1625855543258439686),(1641,127008760971369),(1642,127008962789582),(1643,127558852501670),(1644,1026944424327389329),(1645,127005942481071),(1646,8892141388779454971934),(1647,8265100726655300206736),(1648,101715430023198),(1649,12987016787981905813536),(1650,70729023428980979902275750),(1651,8892141388778314014750),(1652,76171219020334487710736585),(1653,16979836958),(1654,1121528814205984944),(1655,136905372663977),(1656,8043492043707663343646),(1657,12765628834750780792858),(1658,1085492868750647441),(1660,1080965627274182828),(1661,131957033476281),(1663,13355929156955920621615),(1664,8043492053604476100638),(1665,1121523315976298665),(1666,8043694749126906568850),(1667,1058466322915647630),(1668,1013423729169260689),(1670,1103510016911671456),(1671,70428415436174596618125454),(1672,1080981022584717456),(1673,41875732786451682386022610691887317136),(1674,9298212923638247186507),(1675,134702523916454),(1676,8634085116382599127127),(1677,8929233021562488823895),(1678,96768768655499),(1679,123709823844433),(1680,8892357587951592669337),(1681,129203220398110),(1682,129203220455454),(1683,8634058125027780444298),(1684,37782510941179011878223901),(1685,8929061897423448850567),(1686,136904567423128),(1687,12987016787981637378080),(1688,15436562490),(1689,1121530462734844057),(1690,9298086833846011830353),(1691,8744810635517526139046),(1692,8412544054512267288723),(1693,74055635513298408805941390),(1694,16175112368),(1695,309519165923789313519502458912),(1696,87971601817747),(1698,133601804148883),(1699,579425459663898580501503492230),(1700,8486434613047034208390),(1701,9187577558970179903638),(1702,16242204843),(1703,101165808476307),(1704,720663362090942603),(1705,828758549375107210),(1706,788217356098846858),(1707,1121523863249158325),(1708,8265069165717538734161),(1709,7637740263321761865758),(1710,936862533691826311),(1711,828753601035845766),(1712,1121523862913589398),(1713,128658095644851),(1714,564555066033151200969620537478),(1715,1116991675178483832),(1716,1058472370161959051),(1718,75264487748621817326436496),(1719,15705333939),(1721,13355924648408021327914),(1722,9298244509318241714317),(1723,124806650757288),(1724,1026923531391565992),(1725,68915413320611904489603206),(1726,8929151952371149840465),(1727,9150566931049000927325),(1728,11695686131284848214050),(1729,1085463728873529489),(1730,842272647530389658),(1731,6936818042713054355603),(1732,109413756354695),(1733,13023964328121953026096),(1734,16242204859),(1735,5829869268257387700254),(1736,1040427732599791755),(1737,12349202567),(1738,75263934283211826116313222),(1739,1135041810500378803),(1740,96218677100679),(1741,846779546632274067),(1743,127005942497455),(1744,8523422685585539956886),(1745,133601266843678),(1746,86869069873182),(1747,136904432885932),(1748,8633760842366491402264),(1749,716155913770188824),(1750,2213861516815712436238),(1751,10551929462364255281166),(1752,8412526040113959207050),(1753,927840490828922958),(1754,101167217819795),(1755,981870484633411611),(1756,1139547611231748280),(1757,8265123242997524987979),(1758,8929151935873978343439),(1759,1008905284121591904),(1760,711654509138894875),(1761,6862891406993494630427),(1762,837756402310529047),(1764,564555065922452710034360025104),(1765,1035926881885814886),(1766,1630414672786972714),(1767,264946673646399610962649014289),(1768,1085495067438088337),(1769,13023757126250176700438),(1770,279803768724178316658479456278),(1771,12322780866295170981919),(1772,1441214007192444960),(1773,1621361843598065703),(1774,8265069139324829949967),(1775,23878056036510077672480790),(1776,262473514905463726972644950026),(1777,2066247023032222793745),(1778,75264155693717694021492940),(1779,1121520014622720153),(1780,1121520014622711961),(1781,16711983320),(1783,8302030247994227081244),(1785,14630723674),(1787,86441553675605619815735313),(1788,11585037196439035723823),(1789,711616023278788623),(1791,101166211080327),(1793,788217351735877649),(1794,6494042131852153700438),(1795,747805852612901954708832616486),(1797,123315045737123898500644930),(1798,127005942292615),(1799,837770697841623155),(1800,91284746525813397331984424),(1802,74962256293718159898493070),(1803,932347937874485393),(1805,1040445877024596103),(1807,788217906391629969),(1811,106390084321065885076029457),(1812,932341891634380939),(1813,1040455772562309263),(1814,20771215915288153484462596383238602758),(1815,720663362090967179),(1816,623997044324487282614945054891),(1819,1013428677307007121),(1820,8412728695499181465745),(1821,5771632671),(1823,1657386792259280913),(1824,788217355561517089),(1825,66498926925102680015872140),(1826,96218677100593),(1828,3245495055750191030120182066905136),(1829,75264598474125008059506897),(1831,8412728726289198088337),(1835,12765583798204147130397),(1837,11584825526706189361181),(1838,9187564041576979857568),(1841,9039990091185789468845),(1845,16616688732437931716369072554770653190),(1846,75264044999739703767072925),(1847,9335137999114659856584),(1848,76473745672688417816322255),(1849,122406174417886809864421391),(1850,911232676665532739478851264552),(1851,1085491220019667089),(1852,8892357585753643548848),(1853,1085495068646301872),(1854,9335079445721628868768),(1857,264946977058585754074440089626),(1858,8966176092742692946054),(1859,20771215915288153484462606280923930658),(1860,87421711761561),(1862,16644980822),(1863,63145348290970494991996903881989120026),(1868,75264524628591469214933137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220405a8407118d 0x40409a899f1972 0x101e0238e3b105e 0x1ebc33b8c0111d5) (w 0x2684724871711ce 0x1f2c20387ef06a6 0x86447481c9072a 0x1454023889b070a)) (q (w 0xd7c6f4439591ba 0x121e66c853e880f 0x77c3e588110a76 0x238c20387ef03ca) (w 0x13f671d882f0392 0x1fbc3e58cd91365 0x20441e481df03c2 0x238c29b85310a66))) (q (q (w 0x3812298ce3b105e 0xb5416e88811c82 0x13f44768531072a 0x40471d882f04e6) (w 0x86447480470392 0x6fc242421991de 0x6fe10c80470202 0x1fbc3e584891365)) (q (w 0x73c0ef81e1105e 0x6fc2a089eb1022 0x11c08088e30432 0x40652085fc808f) (w 0x6fe16d80990581 0x8663218647127d 0x9ce4a1851b11fd 0x16621cac64311b1)))) (q (q (q (w 0x190c3ee44858796 0x14c63218d6689fb 0x1e622dcc5a91ba1 0x2544d645d988ca) (w 0x17ae16880208bbf 0x2c1c2a884d51641 0x13342688a388be3 0x36bc22045f18be2)) (q (w 0xe3a308c6d31442 0x2f454646139b02 0x18a628d868c8c4b 0x203a32fc0951361) (w 0xabc676469b871a 0x30c16946b1856e 0x197e16d865e8da3 0x32d43e4845f0fb1))) (q (q (w 0x1c360b18ad68dbb 0x365a39ac5ad0b31 0xfec2804743898e 0x1d1633486670982) (w 0x11fc2d882f30c01 0x21c617382ce8edb 0x6d2476c2310909 0x25ee09289778146)) (q (w 0x26ce175823505a1 0x36c24dec63f1241 0xd8433449c98026 0x1a942f94a398c72) (w 0xbc417987aa9483 0x291e1a48a5e9487 0x3252386c51d0e19 0x26453c4a8d923a))))) (q (q (q (q (w 0xb745994a8f85b6 0x2aae106833e9527 0x2abe549876119c5 0x2b2622f8bb119c5) (w 0x1f3256bc4031601 0x210a575c7df0a36 0xe3449e4b019a02 0x149c3954b21903a)) (q (w 0x5c42f845278a56 0x17c62308c348a57 0x1f52593c64911ed 0x59c4074b338c92) (w 0x19244824b359192 0x2d365e38a38967b 0x4125a9c3131401 0x190c4104b598476))) (q (q (w 0x291e4ae8a469707 0x8c45c4c3490689 0x19b25ccc2c3074e 0x13f43e54b9b8b4a) (w 0x1a5412a869c89fb 0x2e7e56e84d884ab 0x2ec647e851d103d 0x4dc05882431949)) (q (w 0x5fc0be4bb3808a 0x2eee10c8e8c82fb 0x2c825f6c085034d 0x26ea600c3a31302) (w 0x2152601c79d0c86 0x2e0c40845318a62 0x3c00a8dc8982b 0xab61568cec987b)))) (q (q (q (w 0x314e005800d0325 0x56a1cbc39717d9 0x44c0a84bed978e 0x31f616d8dce98cf) (w 0x14aa555c2111555 0x2a0c49a4c958a36 0x328631f88d69507 0xb12025c35b0095)) (q (w 0x16e2652c207040a 0xc4461745b985e6 0x32d66cb86688623 0x32fe0f181e90f79) (w 0x19a2661cd251081 0x327a67bc3610c66 0x235267ec3930722 0x2152680c8d30b9e))) (q (q (w 0x191c4954d0b8722 0x20e2692ca4911ca 0x2b4a6a1c8410c82 0x4540aa4ad382ee) (w 0x78c4074d6b89ea 0x215c45a89729ae3 0x22fc4b94d8191e6 0x29b24b9c86b122e)) (q (w 0x23e215bc5fd056e 0x68a2fec9370a36 0x349215ac399056a 0x36c66768d9d8cde) (w 0x199a6e3c6330f69 0x186c3334dc98c66 0x2d3e13b8b4e9b9f 0x254a386c1d10e19)))))) (q (q (q (q (q (w 0xa9c4e44de98bc6 0x20ec6fb87d69bdb 0x9dc49a4df1914e 0x27446274df5915a) (w 0x313447f49d18a3a 0x22b449a89431042 0x22a413b89309bef 0x22bc4c888429bfb)) (q (w 0x226405188289c03 0x231c2968dd49c0b 0x47447488ef1022 0x382632289269bab) (w 0x23e26eacdd5105d 0x79c3f14df19be2 0x4944004e1383b6 0x117c57a4e198c86))) (q (q (w 0x30f63e98c3c95eb 0x387640184e511dd 0x23721cac395118d 0x19244974b27964e) (w 0x13943fc4e2191de 0x37ce6f988fe9c47 0x23a2712cd0111b5 0x1d4467949899312)) (q (w 0x132408d4e338366 0x1402264c1a1034e 0x38044804e358c76 0x22bc0b889009c03) (w 0x1f340b887c49c7b 0x39060da81b1012a 0x190631f86411255 0x1f6a723c645127d)))) (q (q (q (w 0x24da724c8d708c2 0x2d62726c8af04ee 0x391c4964b59844a 0x328446c492d8c82) (w 0x24e432289289943 0x234432288d69c8f 0x1d6c2308cbc9ca3 0x394e7048932997b)) (q (w 0x35ee009800f1af5 0x28c70281711191 0x172a72ac1b50362 0xdc56645cb8c5e) (w 0x2b6e0988ada9cb3 0x288416185890881 0x397e3ca878b13f6 0x2f02730c0390489))) (q (q (w 0x255c4094bc185be 0x99c2ca4e6595f6 0x269c1604e678476 0x249c32488e6934f) (w 0x39fe20b8aaa9cd3 0x23a2740c4151555 0x239a745c7fd09ca 0x5dc5024e8d9a32)) (q (w 0x20643248810940b 0x1fa4272889a9d23 0x1f8427288109d27 0x5dc6c98aaa9d2b) (w 0x2aaa74bc1c1038a 0x3a5e12f8e970276 0x3a6e05381870385 0x3a76555824318e1))))) (q (q (q (q (w 0x301a5c3c13b170d 0x4e410f4e9f8306 0x36f66de87da9d43 0x614751c0bb038d) (w 0x9ae13583fc9d4b 0x356a1fec66f1325 0x6ec6c74993818a 0x356e09a8daa8377)) (q (w 0x38ba674c3c119d1 0xf145e84d8f83da 0x35861ac8d6097a3 0x31225cec5751739) (w 0x7dc71c4c4983ee 0x197e0eb865e9b57 0x3a826f1c1d71bc5 0x85473a4e2f8276))) (q (q (w 0x2efe1158bbe842b 0x104a71cc22b1d31 0x34f408044139496 0x6ee08181ba8203) (w 0x2c6a690c3c11a41 0x34f473c4b1b870a 0x38e61788e389ceb 0x2742591c1e31645)) (q (w 0xefc66f41d183a2 0x4ec09c820e93a3 0x30c60b38c3099bf 0x241a73cc2a7051d) (w 0x49457d4e998b9e 0x3a9e6a78e9c9d43 0x140e2b087630a05 0x208a754c13b1511)))) (q (q (q (w 0x148c4054eab82ce 0x390c2ae4ead913a 0x7346274eaf8a76 0x1f6c47e881f012a) (w 0x2d645464c4f907e 0x15742798baa9d63 0x1584063850289e7 0x118c4bf40c7958a)) (q (w 0x29760b38a5c8a07 0x4c00a820d194d 0x59c47b4ac5801e 0x14d42af4bab9032) (w 0x3ace18482108a6b 0x227a75ac23f0b6d 0x35a244dc89b09c6 0x187c19f4eb7817a))) (q (q (w 0x3aee04b88d69d73 0x396a075c22501d5 0x148c52e4e5b870e 0x20a441d88051062) (w 0x1ffc0e5881e94bb 0x297652e883c8397 0x1be437180030465 0x33fa001c2090daa)) (q (w 0x92400185730aee 0xdbc162829f062a 0x1bcc13b8999169e 0x1b2c36789dd1522) (w 0x266c41d400382e2 0x92667282ca8413 0x21546b384e31b7d 0x138e44d88ac862b))))))) (q (q (q (q (q (q (w 0x15ce6e08db71061 0x266e05180030a85 0x25a671389691321 0xafa672c2351a39) (w 0x7a46624cff85ba 0x3af60f387e89acf 0x32c275fc1ed180d 0x284a4fccd4f13f2)) (q (w 0x2cc5864ec183e2 0x35a60558d68961b 0x2012761cd8f0f11 0x1e42762c18502fe) (w 0xe92763c18102f2 0x25744c04c6998d2 0x3b2e055888c9d93 0x2f9c3b286571d91))) (q (q (w 0x17da32bc2dd0aaa 0xb7432a86590f1e 0x4440fb81508cab 0x5dc09a87e08cb3) (w 0x142c25787308f1f 0x76c40244af8a1a 0x76c416450d83c6 0x3b360ed88389d93)) (q (w 0x273a3acc1db0eb1 0x28722c2c5850b0e 0x132c0d449cf8272 0x2f4e03a8bd29d9f) (w 0x24ba768c2010349 0xe143284ed38cde 0x33961768ce49dab 0x55a743cc1f1d0d)))) (q (q (q (w 0xdba1fac3f107ea 0x1ac34b4ed78706 0xfd41ed4ed980e6 0x7a40f387ba87eb) (w 0x3b7605a81c49db7 0xdb276fc1db106d 0x1c7438583a312f2 0x2edc0178c3e92f3)) (q (w 0x2c33c86810cfa 0x7bc0c84ee1801a 0x22e1cd808a9dc7 0x2ab21cdc2ff1bf1) (w 0x30c61f440d881a 0x7543f64ee5847a 0x3ba60c38ea29dcf 0x18d2775c0c518b5))) (q (q (w 0x46c0d44635860e 0xd1c09a83649ddb 0x87410682111556 0x15fc2fd43658442) (w 0xb743774eef8afa 0x2ec44646ef9302 0x3bc616e85f2911b 0x165a134c26916b1)) (q (w 0xb945c745978462 0x3bd616a82ca9de7 0x1eea77bc4631835 0x7943de4ef983c2) (w 0x3be43f04efb83be 0x1f640f287fc9df3 0x2a260998a889dfb 0x16de106821d0b6d))))) (q (q (q (q (w 0x2a6a53dc2e514f5 0x188c5354eff871a 0x3c0633686650692 0x88a781c5cf114d) (w 0x6143c4422384b6 0x10642294f058302 0x29ee1c68a7a9e0f 0xe82784c9190791)) (q (w 0x6145654f0b8d4a 0x3c3e22381c69e1b 0x3be2788ca370041 0x77c4054ef99df6) (w 0x3aac4804f138fd2 0x202c1d488a89d57 0x227445387c5115e 0x100c13b873e8753))) (q (q (w 0x34de69b85fe8e7f 0x3c560eb81cf0f79 0x1f7a285c1710a15 0x1d442854f17812e) (w 0x1ce454e475192ae 0x3b2676488ca8e73 0x1f2278cc1db120d 0x1f5a78dc8cb03d2)) (q (w 0x1d544bc4f1d83d2 0x3c860ed88309e3f 0x33ca78ccf191075 0x1d3c6794f2393ae) (w 0x1fec0ef881a8e9f 0x1fc40ef88129e4b 0x3ca670f80209e4f 0x222a795c1d50fc1)))) (q (q (q (w 0x100c796c167070e 0x3cc60f387fa9e5f 0x822a7c9d90a9d 0x9dc79749d985d2) (w 0x9dc1c28a8e9e67 0x3cde13b8a8e9e6b 0x154a78ecf1d120d 0x32f62308099197a)) (q (w 0x1f3a79cc6331691 0x3b6e76d87f303ca 0x3a0e49a8a831d05 0x150a790cf2111e1) (w 0x3cee0108715129e 0x2ada79ec0a30041 0x32dc41e4ab79bd6 0x3cae0e78f2a996f))) (q (q (w 0x5a74cce991211 0x173c0444f3f8132 0x232422f88fa8113 0x3d0e2018aec9e83) (w 0x3d1624481fd0ac1 0x222a798cf31120d 0x195a7a3c1670706 0x73c41946558caa)) (q (w 0xb42286c50d102a 0x78c409465785de 0x3d2e16e83a09e93 0x827a6cdc106d9) (w 0x77c4024f4f946a 0x236a795cf2b0fc6 0x73c411469b8d36 0x3d4e2318a7a9ea3)))))) (q (q (q (q (q (w 0x30ca7aac9d31bb1 0x363c3f242418482 0x8de11b87349867 0x2a6a39ace99121d) (w 0xa1c1074e999eaa 0xf141e385469eab 0x2d860eb8b609eaf 0x3d6616e8e050581)) (q (w 0x3d6e24481f50ac1 0x25c7aec2e51489 0x20140f087be9ebf 0x35c66b888ca9ec3) (w 0x3d8e48681db1081 0xd02678ccf11075 0x3c547b04f6596c6 0xd2417f8a6e9e2b))) (q (q (w 0x29be11f8c59068e 0x24aa6ccc02f1b31 0x10a457c492b9492 0x2be623d85ff165a) (w 0x10327b0c2cf0041 0x103623d8b091dde 0x3cb2584cf650c41 0xe46c44f2d8a46)) (q (w 0x100c13b8f2c9b13 0x2cb40058c7e9ecb 0x2acc2ad4c7f873a 0x20e43d088189ecf) (w 0x370a3d0c7f9114a 0x1f2a6e1c1b112ae 0x25c0da4dfb9bf6 0x3dae1518b9c9ed3)))) (q (q (q (w 0x6d27b6c5f70bea 0xb340104f6f812a 0x23f43398940859b 0x3dce1c6868c9ee3) (w 0x827bac6751281 0x1f40d14f77961a 0x167438f83a09ef3 0xb7433486650692)) (q (w 0x3dee6d5881e8e3f 0x25047bec6751155 0x19fc1118cd69eff 0x23b422042238b4a) (w 0x1c544b28a210586 0x1f6c6de81e5074e 0xba417884551122 0x1784676895305aa))) (q (q (w 0x1ffc46b8b43045e 0xcbc1af8a8d152a 0x33bc5e78bcd0692 0x169448e866d1692) (w 0x157c06c82f491db 0x2f6458982b3089e 0x254c5a2888f135e 0x13c4240822f1976)) (q (w 0x24744768aad1882 0x12046f448ed8b4a 0x29c42f289528903 0x2d246778637151a) (w 0x23b45ed8481155a 0x2f52240c91d0b4a 0x3492476c99112a2 0x16745c744818902))))) (q (q (q (q (w 0x37a633486650692 0x16740e683491de5 0x131c5e5881f0cd2 0x15744f387db0a76) (w 0x115457e847d031e 0x7362408939123a 0xb547c0ccdb0041 0x37647c2c3491f07)) (q (w 0x1c541c68ae91362 0x4945be8091129e 0x1ffc0e5844f11fa 0x13ec40f8aa1153e) (w 0x158429f894109ee 0x24740e689950abe 0x3e020e5c4811272 0xc620e6c2d505be))) (q (q (w 0x19d447e88ab147e 0x2bec45543198ce6 0x1c5451b894f06ea 0xe344d883a50122) (w 0xcfc16a83191282 0x316411f8cdb023a 0x1a044554319903e 0x3a847c0c8fd153f)) (q (w 0x347c2fb4b7d96fa 0x19b4627859d1566 0x1ffc15484fb03fa 0x1c6c4a78a5116fa) (w 0x224416e891d0e2a 0x23ac0e581c90632 0x120449c883f1a4a 0x3dd451f4319903e)))) (q (q (q (w 0x347e40f8c4f871a 0x253c1af8b7d0ffd 0x72c0e487150632 0x207c41f88eb1a4a) (w 0x37647c283a28633 0x347c18c8b7d874a 0x72c0e484811272 0xc6641f88eb1a4a)) (q (w 0x35b61538d4d1ad9 0x24411f8a3705a2 0x3e1632f89b10042 0xd246da8d9b0209) (w 0x24405e8a450ed2 0x3e1e11f86d1146e 0x30a467d84470ab5 0x26bc2cd8cdb05a2))) (q (q (w 0x3e1c6a68d6d150a 0x3e141be891d047e 0x12043ed893905ca 0x33c233807a9f0f) (w 0x8cc000803f01a6 0x1a7410d86e10d5e 0x1ad437982c10532 0x26b418d834f0d9e)) (q (w 0x224404a8de3036a 0x4941728f851f0e 0x7e40fd87ff0fb6 0x72c0e48319032a) (w 0x246c4758a491a4a 0x20fc240893910de 0x34c1f18440807f 0x294435a873d1eda)))))))) (q (q (q (q (q (q (q (w 0x197c367831b069e 0x28c092897b1ebe 0x18443c540cf85ba 0x19b42ce8e3f0f2a) (w 0x33c3ff835f09f6 0x193443787db1afa 0x235c05184811272 0x26c2067c83f007e)) (q (w 0x1ffc40f8125189e 0x72406781fd03f6 0x20fc01f88d70146 0x23ac240893905ba) (w 0x136424b840a8397 0x1cac2f984df0b76 0x110c22e84590b46 0x8cc00083cf0882))) (q (q (w 0x1a7439b87750dc2 0x1cf416082990d46 0xc6c3a48a510de6 0x291436686cf0496) (w 0x4944bd8ddf1362 0x280218cc2dd0146 0xe9c151824b0636 0x1c542f982c3074a)) (q (w 0x1b3c4a78a510de6 0x14f42b143cf85ba 0xcd466c83c90c7a 0x25dc08e81550996) (w 0x34cc336859d079e 0x1ffc154835f09f6 0x230448d891d0632 0x120449c864d10de)))) (q (q (q (w 0x20fc01f88d70146 0x72e2c181cb11d6 0x7540e78f7b0ffd 0x72e41f891d0396) (w 0x72c3ed81d7019d 0x33e2c1883f11d6 0x72e1ac8d170cd1 0xb2c6538281045d)) (q (w 0x166a205c2e70482 0x366401b8a7f0b8e 0x13ec181813d0016 0x72c62c8cdb067e) (w 0x8411f83591b6a 0xbac66d44df819e 0x8fc2058a8d06ba 0x316401b83d88817))) (q (q (w 0x2f8c1ae823709ee 0x36646c68ca68a7b 0x316466d8105054e 0x4943ff4105847e) (w 0x4141a4835f1ebe 0x102c3ed853d151a 0x120449c88eb09be 0x8401f88d7107e)) (q (w 0xb9c546403f819e 0x13ec44a8cdb0396 0x75c3ff87db06be 0x8411f803f03aa) (w 0xfe692883f019e 0x26bc2208dbd1121 0x19c438a822f1442 0x118c1728d13074e))))) (q (q (q (q (w 0x120449c891d019a 0x19b41a488d71a4a 0x3d6c5c383d8819f 0x79406744df83ea) (w 0xfc1e584df0fb6 0x33e336835f0ffe 0x259411785970585 0x26468987150ce2)) (q (w 0x137e06681e514be 0x3d6c2ae89eb1795 0xb7426f87db03ea 0x1ffc0678a351122) (w 0x2474336834906be 0x349401f84811272 0xe3438f40cf91ae 0x27ac6148941103e))) (q (q (w 0x1574686889108aa 0x24740fa899f0ac2 0x16ac01f84811272 0x7943ff44df9a4a) (w 0xb941a4835f171e 0x22446de86f68b2f 0x165c1a28c590462 0x165e6be87db05ca)) (q (w 0x24e4067859d09be 0x165a067cd250902 0x349424089390b3a 0x19c41178bc489bf) (w 0x137c6b08667166e 0xb0a2e3c0cf1a4a 0x8c411f88911b7a 0x36f424284408c23)))) (q (q (q (w 0x2ee2242c61111ae 0x8451a8acd19ae 0x25945108611090a 0x171c1a483a70e2a) (w 0x35f426f82e503ca 0x1ffc24089390fb6 0xfc69280cf09f6 0x32c411889ca89bf)) (q (w 0x25040ef8769071a 0x207c04880a705ba 0x2da40e28891132a 0x7d44cf8b870906) (w 0x13ec55687ff09be 0x120449c891d019e 0x125c38040cf807e 0x148c7b98c05021a))) (q (q (w 0x9dc49986711282 0x1b143d7836d06de 0x1c5438b870513ae 0x28fc51b88911bb2) (w 0x1c447e81df1156 0x3a6c40f815d030a 0x7d46c78acb014e 0x349424089390c9a)) (q (w 0x4ec09c876911d6 0x43601f81350ffe 0x294471f859d0909 0x1c5438d89651442) (w 0x1f6c1728d7d11ae 0x18c6c284c88907 0x3b1462281ef00da 0x2f5c1c688ab103e)))))) (q (q (q (q (q (w 0x4e43b48135035a 0x2d0a036c37d0276 0x2b0c21786930cba 0x34441fc83c913d6) (w 0x19d451f4485932a 0x19c4117848503de 0xd241be806d1282 0x247424183a71bb2)) (q (w 0x120449c82e51a4a 0x1ffc08687db03ca 0x1b601f80cf026a 0x2e468e8a59146d) (w 0x1b4010823f0a7a 0x1da46928481021a 0xfc067813b0272 0x2d408681c480db))) (q (q (w 0x33e01f806d03ea 0x28dc348871f1121 0x1c468f845515fa 0x1da46a88b05030e) (w 0x7140e1813b0272 0x34940368939123a 0x272a086c481007e 0x1ffc1188efb1a3e)) (q (w 0x1da41af8cb11a82 0x2ec06088911d4e 0xb940868091018a 0x349403680cf0fb6) (w 0x4362408939007e 0x59c242c67d11f9 0x22ac37f836d1266 0xd1c5ef834905fe)))) (q (q (q (w 0x1da44e58231068a 0x2ec0dc80c11122 0x21bc4608091018a 0x7241d287150e0a) (w 0x29ac37e8b7289bf 0x24c4a080090a46 0x24cc13a82c30ce2 0x1bfc1b6836f0462)) (q (w 0xd2445588fd068e 0x2ea40c081830212 0x3b409c81c702ba 0x1c144b2886f1182) (w 0x137c0e483a50e2a 0x4340f7881f1a3e 0x24e406787db05ca 0x34942c1806d0902))) (q (q (w 0x19fc6394093807e 0x2ee413ac24307ae 0x60453788aa8b8f 0x24c0e3802102ba) (w 0x347c26f81c90272 0xb9408681ef103e 0x120449c80cf0fb6 0xfc692858300da)) (q (w 0x34746b68a368127 0xd3c171463d847e 0x24cc37f82770ba6 0x17dc2f98455111a) (w 0x1a4643788c11236 0x250457e85231e01 0x19f4338888d11fa 0x347c40f81c9123a))))) (q (q (q (q (w 0x24c3b4810d03de 0xfc692806d0b8e 0x9dc1188c688d8b 0x1b1411789330b2a) (w 0x7cc3ff86910b3a 0x1c6c52887150e0a 0x18f444881c9074a 0x137c2e380930ed2)) (q (w 0x4340f7881f1a3e 0x160c49c87db05ca 0xfc692806d019e 0x148c77f406d8902) (w 0x19fc47e89411266 0x1b445586810cea 0x347c1d287170f5e 0x4340e481ef103e))) (q (q (w 0xfc06787db05ca 0xfe5dd84811272 0x1142036c67d1265 0x39d42b040938156) (w 0x346c1af8b9a819f 0xbec2fb410d9776 0xbee0d886cf14a2 0x242c240c51b1ee9)) (q (w 0x95c7b544df807e 0xe942fa85f70636 0x1d7c4ae8a51074e 0x22ac26f85530eca) (w 0x76443782fb02e2 0x2e6c49c846d039a 0xbee01f890b06be 0x113c52d84150ed1)))) (q (q (q (w 0x108c12c8b8489bf 0x17d42fb80d30aa6 0x253c52886b50eb6 0x11b40ec81b50d9e) (w 0x124c740851283b3 0x137c52b84a715c6 0x1c475d8d25007e 0x316419f813718aa)) (q (w 0x254010823f146e 0xbec47e81d90122 0x230448d87db039a 0x2e6c49c803f1216) (w 0x8ba0e6cd2506be 0x4dc62a8ca70516 0x8fc51b8c59067e 0x349446b80a30042))) (q (q (w 0x163c30c833e85f7 0x114c340866d0cd2 0x2562289cd25082a 0x18dc1cb83c900e6) (w 0x19a45f182a9151a 0x207c4a081f71472 0x247428a851d0a36 0xe5e1af803f1216)) (q (w 0x294416e816d1281 0xf243a988910c6e 0x10442848933146e 0x24742008e7f00ea) (w 0xb742fb416d8ed2 0x28dc3a9889114a2 0x24cc39882850a12 0x25045a085cf0bae))))))) (q (q (q (q (q (q (w 0xf2431d8637151a 0x5b4227845508e6 0x2f8c154859d0c46 0x246c48e866d0cd2) (w 0x10ec1af8b9b1272 0x2ecc3b4839700aa 0x2ecc3b4851311fa 0x734692835f099a)) (q (w 0x86468d84dd09a2 0x190c01f890b09c2 0x5b626d883f0c92 0xa1601f81db1215) (w 0xe5e1d28dd91f05 0x28e44558bd71281 0xb9c1758a8d1af2 0x8fc66d833f05aa))) (q (q (w 0x3db2239c91d06be 0x93c002831b08ca 0xb744d683cf1302 0x1c541cb84731122) (w 0x6d4367894f14a2 0x2e6c49c886f1236 0xfc485828506be 0x2440b682fa850b)) (q (w 0x20fc26d81cd050a 0x139427086430c92 0x3494268890b09ba 0x86401f8d1b06be) (w 0x154c21185f482db 0x736232875b0f16 0x2bec40f81f718b9 0x1a5450581cd129e)))) (q (q (q (w 0x246c142809f0136 0x22ac076886f1182 0x2e6c49c82dd149a 0x4c462c889103b6) (w 0x73601f890b06be 0x7343ed809503b1 0x4c462c889105ba 0xd7c5cd893902da)) (q (w 0x139426e84d11a4a 0x190c27082191a36 0x242c460891b0c92 0x5b641f84db007e) (w 0x24ca0e6c68111f9 0x8664a081d98ce2 0x19b433485af16ad 0xbee0518440850b))) (q (q (w 0x34921cbc16d11d5 0x316469243cf99b6 0xbf406f81c28847 0x340c6538aa30b4a) (w 0xa9c0388075135e 0x2e42b382d3045e 0x4ec6928769047e 0x11ce1e784230272)) (q (w 0x256c06e80df17d9 0x4f43da82fd0b6a 0x8bc1948327174a 0xa2c03a8b59061e) (w 0x28dc19f82a7050e 0x11cc1e7891d047e 0x349405e80110016 0x23f422a8b2e8a27))))) (q (q (q (q (w 0x35e4545844d1156 0x166c153822f0b92 0x364c1eb8d99046e 0x5b411f833f18aa) (w 0x247428988eb1a4a 0x11cc41f81db079e 0xf3e08e803f1216 0xdc6cc8d4d0b35)) (q (w 0x349411f833f18aa 0x6d4724896c8a27 0xa2c51b80910152 0x5b411f8ca7045e) (w 0x20fc0ed88eb1a4a 0x144c005803f1216 0x108c239811d079e 0xd6405b840a879f))) (q (q (w 0x1f6a205cd25079e 0x346c659840b182e 0xd64546834911d6 0xd7c3ff81e706ba) (w 0xf3c19b803f1216 0xba42f28db08847 0x11cc211893888e7 0xf3c1ae8359151a)) (q (w 0xb2c15689388847 0x29143ed82d505ca 0x32cc41f80910816 0xd1c08e8d251c5e) (w 0xd741ac8a8d0692 0xf3c1af87ff03ce 0x3492156c03f1216 0x108c156c2ad047e)))) (q (q (q (w 0x132440f44238cea 0x18c724820103a2 0xfc48580910152 0x441e7835f06b2) (w 0x28dc69241d1907e 0x1ac05c81d088e7 0x19cc47e8473017a 0xd64546842304fe)) (q (w 0x24aa0e8c3cf06ba 0x2a3413f82cb047e 0xabc1e7835d06b2 0xd64546842303a2) (w 0x24e20e8c3cf06ba 0x11ca211c46d186e 0xd741ac8a8d04fe 0x39141d34473879e))) (q (q (w 0x207c1be84c88a27 0x1ffc0f38ae90746 0x38b22e3c03f1216 0x154c08f812309da) (w 0x253c4e18f690aaa 0x20fc2e387150e3a 0x1f6c10088d71c92 0x2f403580630172)) (q (w 0x4402a84730152 0xd2443788c11236 0xd7c3ff81e706b2 0x250401f890b079e) (w 0x47c350406383a2 0x6d403084ed1c16 0x10fc2aa85530366 0x2bc46b8e49107e)))))) (q (q (q (q (q (w 0x246c00c80c3017e 0x242c0f3886f1182 0x28844a78091007e 0x2be38e89c30e2a) (w 0x20fc0da812511d5 0xf3c1af87ff03ce 0x253c048803f1216 0x346c47544738e2a)) (q (w 0x11cc4e78e490aaa 0xf3c1af87ff03ce 0x1c744e1803f1216 0x29542a944ed8ed2) (w 0x3140ba81831c92 0x1da4205847309da 0x79c38e89c3015e 0x242c1e7835f0ffe))) (q (q (w 0x18c0e88941007e 0x102e1848d86815f 0x102c3b480310595 0x207c455837d04fa) (w 0x2ba45ea83a305aa 0x2a341a480af074e 0x1ffc0f3835d06b2 0xfc48583cf06be)) (q (w 0x2be03181d11282 0x389c54e806d11f9 0xb5417387db0846 0xd741ac8a8d059e) (w 0xf3c1af87ff03ce 0x7444a0803f1216 0x270c38d8a51015e 0x30dc49c85130e3a)))) (q (q (q (w 0xd741ac8a8d0692 0xf3c1af87ff03ce 0x1b6057803f1216 0x1c141b582ff0559) (w 0x22ac1c28bd50e2a 0x18c036826f04fa 0x2a341a481d11282 0x1ffc0f3835d06b2)) (q (w 0xfc48583cf06be 0x1b613180ea80c7 0x6d2031c0631775 0x74604a80af930a) (w 0xab61ac8d170f69 0xb3e00580110279 0x79c41f81350ffd 0xf3e01f890b03b6))) (q (q (w 0xc6c1a782a31421 0x25744fd83a7074a 0x137c6c78bb08847 0x115422f80a711ae) (w 0x2b3c2aa85510fb6 0x1b92239c03f1216 0x7c70880a50d66 0xafc1608bad1526)) (q (w 0xe9c1a789fb0846 0x303c7ba40a592ba 0xfc485881f147e 0x10403d80d48847) (w 0x2f042368b9d0772 0x68419a87448083 0x7b403e84c9034e 0x6540bb80410fb6))))) (q (q (q (q (w 0xa6410d86af0846 0xc6c1a7837d014a 0x29441d383a50692 0x1d943af895d0d6e) (w 0x21bc48d82dd08e6 0xf3c03188911216 0x1ffc5dd8d251492 0x4e409d876900aa)) (q (w 0xfc4758d1b0c86 0x23f2020c83f026a 0x250428e807b8ce6 0x207c2118c0f13aa) (w 0x23ac68d83cf1216 0x29641f8135007e 0x223417a822f1ccd 0x392430089530566))) (q (q (w 0x18c01f890b08aa 0x8ec17a44238b4a 0xfc40b285990566 0x130c2808a4f07ee) (w 0xe9c1a487b51736 0x108c2aa876512ba 0x18c48580a51b1e 0x4e409d8769079e)) (q (w 0x4d401f88eb1a36 0x349402089390b4a 0x402052c83f1776 0x8bc19d85dd0bc2) (w 0x11fc1ec8b430b32 0x33b430087db0916 0x169405282d505b6 0x34945dd80411272)))) (q (q (q (w 0x18c448883f0276 0x235c6e985548083 0x242c3008dd108aa 0x4740318891007e) (w 0x6aa052c041079e 0xf240a484370866 0x113446b41018a02 0x8c44d68ddf0122)) (q (w 0x2ebc2c985990b8a 0x33d44a9810107e2 0x18ec19a8c0f103e 0x1ed45cd89410666) (w 0xbcc546835917b6 0x169405282d505e2 0x224401f890b123a 0x34941e7811d00c6))) (q (q (w 0x6b4475816d1776 0x2bd44bb40a58082 0x39cc07d84d88203 0xa8c7b6821b07c2) (w 0xc6c5f385f504ae 0xf4424c84d88293 0x27c39687291ce6 0xf2c5cf88fc82cb)) (q (w 0x1ffc098845109be 0x1dcc10a821b069e 0x524234846502ca 0xc6c048809f0136) (w 0xe9c1d281b1036a 0x257436989f514a2 0x246c3b2875b0ebe 0xb74321886f1182))))))))) (q (q (q (q (q (q (q (q (w 0x6b40b6810111ae 0x224408e83cf0082 0xcce01f890b00c6 0x3ee25680fb0e45) (w 0xf4646b83cb08a1 0x3b40b584df11f9 0xfde12582be82d7 0x8541c7821b06d2)) (q (w 0x39cc38787711c16 0x5ac00486990d42 0xe9c1d2831b032e 0x1d2c4ae89fb14a2) (w 0x3ec1e884d90e9a 0x6d4048809f0136 0x21bc460891b0362 0x40446b82dd0c86))) (q (q (w 0x15440318891023a 0xccc2aa846508d2 0xf3c02081ad02da 0xe3a07dc03f1216) (w 0x137c13b88fd0e1a 0xafc09886870bb6 0x95c12587ff0be6 0x1e1410a821b069e)) (q (w 0x2440b287110ee6 0x190c43788c11236 0x154408e810111ae 0xccc2aa846508d2) (w 0x242c02081ad02da 0x29443668749007e 0xe9c18d86cf0de6 0x3ec4a78715074a)))) (q (q (q (w 0xf3c031889105ba 0x176c13b838e8203 0x1e0c2f98b150a4e 0x2e7410d86a30e1e) (w 0x92c14c86d90dae 0xc6c08089ad015e 0x294438a83a7074a 0x119407d86cf129e)) (q (w 0xccc2aa855108d2 0x242c43788c11236 0x190c1e7811d007e 0xb7402081ad02da) (w 0x6d207dc0631122 0x29441d383a50292 0x1d7c4ae86d313ea 0x155458887650eb6))) (q (q (w 0x24e416e80fb08aa 0x3494321816d014a 0x230448d88eb1492 0x224401f890b10de) (w 0x6b41e7811d00c6 0x145c7b840a58082 0x1ee28b807a81f7 0x4fc72483d30a01)) (q (w 0xd542aa85990986 0x5b42d28b9b0f6a 0x23ac6928bbb0c86 0xd240d6803f1216) (w 0x6d44a7875b0462 0x92c18d86d50e06 0xa646f18095135a 0x197c1e782db03a2))))) (q (q (q (q (w 0x47402080a50fb6 0x246c43780631122 0x242c1cb8ace8203 0x253c3ad81ad007e) (w 0x2943ed8095036a 0xf3c08e80631122 0x40449c40418082 0x7412a40418082)) (q (w 0x6cc07980570542 0x2540da80d101a6 0x92c62b401d8636 0xb04079805f0046) (w 0x27ec0da81b30586 0x23aa02bc31b0da6 0x246c34e86950252 0xafa052c86f1182))) (q (q (w 0x224414c80d1909a 0x862069c04100c6 0x18c4488bd704ee 0x163c33a888e8203) (w 0x22ac33f83451cc2 0xafc22784510202 0x18c44882470496 0xe9c1a489fb0082)) (q (w 0x309c7c0410192ba 0x86c588813f82d2 0x34c08080a50d3a 0x28c04d88d708fe) (w 0x1f6c02b8091013e 0xe941a4831b003a 0x21bc460891b074e 0x27ec4ae80631122)))) (q (q (q (w 0x15543b286b70da6 0x374200ec03f1216 0xb546928bbb0b4a 0x18c44882db0fb6) (w 0x5141f180428293 0x4b41a583a3063e 0x243568c230d76 0x36bc01280610d2a)) (q (w 0xbec21f81b301e6 0x52446b80a312ee 0x288400e82db05b2 0x1d6c4ae86d30d7e) (w 0x230448d85550eca 0x224401f890b10de 0xe247bf401d80c6 0x288c221402586fe))) (q (q (w 0x8cc70585890aa2 0x57c03082c50c26 0x28c0b4869f00be 0x1b4c4bb80f313f6) (w 0x23aa021c6e10d46 0x30bc61180430256 0x230448d83a3004a 0x242c00e845b10de)) (q (w 0x25dc16b82d9007e 0x235c03188910da6 0x10e7058650804b 0x25042ff826d1cdd) (w 0x246c48e86410086 0x10e01f890b1182 0x1a7c02f884d0589 0x12ac02183550246)))))) (q (q (q (q (q (w 0x1a8c36a87290e06 0x21bc460891b185e 0xb5c16c82d50082 0xd2407980631122) (w 0x2bbc6924043873e 0x10c1a6893f00c3 0x27ec3698977004a 0x22440518e4908aa)) (q (w 0x235c22b845b00c6 0xb5401f890b003a 0x10e16a8060804b 0x12ac54687290621) (w 0x17942f183c90b52 0x48e2ff826d0c02 0x24b449f8e871282 0x943b285510086))) (q (q (w 0x21bc460891b123a 0x392422a80631122 0x7446b845708b6 0x9616a803f1216) (w 0x230448d891d0245 0xb54031889110de 0xd3431585a08247 0x382c58a86a30ee6)) (q (w 0x24fc2c181231282 0x21bc460891b125a 0xb642f7803f1216 0x48e031889105ae) (w 0x1e944e1855100c2 0x115401287190e3a 0x235c22b845b1c92 0xb5401f890b003a)))) (q (q (q (w 0x15440218122804b 0x1b344a787a50eb6 0x392422a80250366 0x116c03188910146) (w 0x242c00e88d708ae 0x1ec3954025807e 0xc6c01f890b0d46 0x230443783a7074a)) (q (w 0x2d3449f40439236 0xd3c1a88a8d0ffe 0x3df2030c91d048e 0xe9403080430702) (w 0x145c0b94043874e 0x1a84360872b0a4e 0x3cc011805f0012 0x6cc16182c11332))) (q (q (w 0x1c544a7896512ee 0x17942f189330086 0x21bc460891b0bba 0x2244051803f1216) (w 0x17c350400980c6 0xb0c16080f30046 0x253c4b289770366 0x2f5c54f40438146)) (q (w 0x146c47e80430e2a 0x246c00489411c16 0x18c448886f1182 0x7446b845708b6) (w 0x26012803f1216 0x242c28d8bd71f01 0xc1430c405f807e 0x19d42ff83411486))))) (q (q (q (q (w 0x17c4a040618d26 0xe941a4837d00c2 0x1454020891d074e 0x1cac70580fa80bf) (w 0x2402f87150086 0x115443788c11236 0x116c03188911c92 0x242c00e88d708ae)) (q (w 0xe9a004c025007e 0x27543b2895d00ae 0x28c01280090aa2 0x21bc460891b11ae) (w 0x18c448803f1216 0x86c09f81b08013 0x26c08080a50d3a 0x15c0698091013e))) (q (q (w 0x27541d383490636 0x25744fd86d30292 0x230448d85510eca 0x224401f890b10de) (w 0x2400e845500c6 0x178c1178de4804b 0x22ac5eb89410bba 0x2bbc26182b31b42)) (q (w 0x24744a987b51736 0x2eec1d383490082 0x20fc004801d08aa 0x2cfc54640439a4a) (w 0x17742f28bdb045e 0x2a3202fc9530b4a 0x188c3da835906ba 0x1a0445583850d16)))) (q (q (q (w 0xacc4a0851b11fa 0x254c577805f0b9a 0x1c5c3d78d251776 0x115401f890b0086) (w 0x52441f8025003a 0x261cb883f0012 0x8ec2d4835b1741 0x9631b8b48803b)) (q (w 0x136c01f810d11d5 0x257452f40439a4a 0x15543ed80618eca 0x9422a8cf50692) (w 0x34945dd805f1736 0x224401f890b123a 0x2bba03dc04300c6 0x2182052c9530566))) (q (q (w 0x2f543ed88ab03da 0x15543b2895d14be 0x1ac440f80a508aa 0xd242658a8d1646) (w 0x2d245e68d611562 0x24742d28b9b19de 0x18c448803f1216 0x250402180090082)) (q (w 0x1ee6928bbb00f6 0x3ce0bc81ed0381 0x14b43288507127d 0x349401f890b071a) (w 0xe9c3088b8881f7 0x15543b2895d13f6 0x10401f890b1c92 0x1f6c16d8d250086))))))) (q (q (q (q (q (q (w 0x3c3a080c0631122 0x2a3440f80a502f2 0x250411189bf01f6 0x358433f8675045e) (w 0x1040048d250b4a 0x36345ec40fb9776 0x34945dd807b01f6 0x4362f08cec81f7)) (q (w 0x166411d8a8d05e2 0x16945ec8acd045e 0xbc454641239776 0x169409185b91ba2) (w 0x2ef43da41239776 0x21ec2aa84c30eca 0x29a43da412d88aa 0x2bbc02f80a5166e))) (q (q (w 0x1f6c08082db025a 0x358407d8bb90246 0x1ec6928bbb0b4a 0x242c48e80090086) (w 0x1040318891007e 0x9dc5eb85da8013 0x22ac3c183b90087 0x368436b8b9d1422)) (q (w 0xd2418d82570546 0x25744fd83a7074a 0x2b3c5e08bad0eca 0x242c437891b123a) (w 0x24e416e8041007e 0x160c03188910012 0x3ba461a88fc80bf 0x34e451c82211282)))) (q (q (q (w 0x8ec12188ab151a 0x346c1af83451b42 0xfc485891d02da 0x136c02080631122) (w 0x24e4236805f11d6 0x193401f890b0012 0x28fc04889ca80f7 0x353c5d481eb038e)) (q (w 0x2449c82dd061e 0x8c41a080631122 0x1da207dc041068a 0x90c07d8a4d1d4a) (w 0x5b468d835f068a 0x35207dc041007e 0x9bc1f582bb00f2 0x95c1be8a111eda))) (q (q (w 0x29441d383a50636 0x17344ae89fb0d6e 0x2f045d687650ebe 0x1e614a846d159e) (w 0x8a403c80fb11d5 0x21bc48d864d00f6 0x24e416e803f1216 0xbe43ed85831122)) (q (w 0x3db203dc0630012 0xfa412b89650f16 0x21bc1a285970c22 0xc6c1a485830082) (w 0x1ec24183a5074e 0x1f6c2368655127e 0x24e416e803f1216 0x1ee03188910012))))) (q (q (q (q (w 0x195403d807900bd 0x246c3ed82f908da 0xb7401f890b10de 0x18c44880091272) (w 0x173c7ba405f8b06 0x224416e83671c0e 0x10c455884d00c6 0x1a8c1dc86e70f0e)) (q (w 0xa8c5088f6d0d3a 0x17d41a4831b04ae 0x27ec52883a7074a 0x15543b2875f12ba) (w 0x242c437891b17ce 0x24e416e8041007e 0x10e03188910012 0x19d449985cf1281))) (q (q (w 0x1e600489391d96 0x17cc03dc2571739 0x90c184876900f2 0xc6c06983450682) (w 0xb74020886f0692 0x115402f80631122 0x10c22f88d708d2 0x24e401f890b0b06)) (q (w 0x120447e40798012 0xfc4858d9b09be 0x49c25a872281a7 0x1ffc0a181450242) (w 0x9bc47580d306be 0xb0c15f809100b6 0x230448d8259049e 0x115449f82dd10de)))) (q (q (q (w 0x117c46b846508d2 0x1c6435e85830086 0x260438e89c30aa2 0x18c44880091272) (w 0x3dd206ac03f1216 0x21bc06a8b9d0712 0xdf42c1804308d2 0xfc48580091272)) (q (w 0x4063438f7481f7 0x168c14c86090edd 0x4042f980d501f6 0x260438e89c30aa2) (w 0x18c44882dd00f2 0x242c2c1804308d2 0xdf40048939007e 0x24413780d280f3))) (q (q (w 0xd1411882c3057e 0x270c1d385510692 0x1e43ca879312ba 0x18c44882dd0082) (w 0x10c22f88d708aa 0x24e401f890b0b06 0x2e7203cc37d0012 0x17cc6d08257052a)) (q (w 0xe9c08083490636 0x270c38a878b0aa2 0x247403c86f512ca 0x224416e804110de) (w 0x160c021846900c6 0x2449c803f1216 0x424519883e80f3 0x19c4499830f169e)))))) (q (q (q (q (q (w 0x34e17f88ab0452 0x23f406986391d61 0x173434986730682 0xe9c1a4807b0be6) (w 0x1bc44b289dd0e2a 0x24e416e804110de 0x160c03188910012 0x342069c93f00be)) (q (w 0x104338893304ee 0x22ac031889105ba 0x12d435c810e81a3 0x50c0a288eb0242) (w 0x9dc50882bf049a 0x1c6433886bd1266 0xd241af89810ffe 0x230448d80d301a2))) (q (q (w 0x18c44882dd10de 0x117c46b846508d2 0xfc48585830086 0x28fc1be80091272) (w 0x25041bf83810706 0x24fc03c88ab070a 0xfdc50840438a2a 0x34c13b81d881a7)) (q (w 0x1e544ae89fb074e 0xb74437891b0086 0x24e42c180631122 0x25041bf83810012) (w 0x10e03c88ab070a 0x27ec1d3834901a1 0x10c2a8876512ba 0x1e445583851282)))) (q (q (q (w 0x242c031889105ba 0x10e0048939007e 0x7644a08beb0909 0x24e416e803f1216) (w 0x224413b89330012 0x7c412407980c6 0x31a453c805901f2 0x230403c836f06d6)) (q (w 0x1c5438282dd10de 0x224400489391bb2 0x7c5ee40d180c6 0x29e4708805901f2) (w 0x1e41b7836b18d2 0x21bc46080d1042e 0x1c54382896505ba 0x224400489391bb2))) (q (q (w 0x146c0e6405980c6 0x16445586751282 0xfc485804313aa 0x2244004893905ba) (w 0x2eea004c58300c6 0x2600480438c9a 0x7c47538b5f136d 0xe5c4758d1b06be)) (q (w 0x2402f8041007e 0xe92004c043127e 0x10e4ae83a700ae 0x47c0a080ef0361) (w 0x25744fd8b9880af 0x17e0048d2480b3 0x3a240ba8cad0ed1 0x1ffc40f87db15a6))))) (q (q (q (q (w 0x79c0f181e9107e 0x242c020805f03b6 0x36c0d5403f807e 0x17e05c8c368083) (w 0x1e52031c38d1bb1 0x146c28440798086 0x1b4405e821081a3 0x3be1c9840a81ab)) (q (w 0x71a07cc23f0b35 0x11ec05240fb86f2 0x43e06f84928203 0x15443af8a5103b9) (w 0x19a433384db0b3a 0x16946208b48823f 0x48e16180208243 0x49e009800f1ac9))) (q (q (w 0xa4400580bd1a91 0x224c336413f851a 0xa8c14e836e828b 0x7d466c855e8293) (w 0x5960ea897a82bf 0x15720b5c3591d39 0x39f20b6c54103f6 0x17ea0b9c1f51eb6)) (q (w 0x1604538419794e2 0x2f9411741cd92a6 0x7662d88a291676 0x7760b88a2b1321) (w 0x7365a480250399 0x1cf42ad8455087d 0x6cc71986cf0a2a 0x3dc46942158806)))) (q (q (q (w 0x19d43388899045e 0x21fc52f871512ca 0x1f2478d82d505d2 0x179471c81cd19da) (w 0x7642d280251b66 0xd245a4862f0c72 0x2a1443140f79736 0x54009800f0bc6)) (q (w 0x21ec05289531aee 0x7642c0863901ee 0x194a012cb49004a 0x946ce40f78176) (w 0x2414322890a804b 0x39946e1889c839b 0x85e2c08e7083b3 0x866006813b176d))) (q (q (w 0x8865a183ef0b25 0x21c2111c2e50be9 0x73c40742298502 0x95626a81b0849b) (w 0x349212bcc590041 0x1ce212cc22f194e 0x239c477826d8806 0x26ea140c67f0cea)) (q (w 0xa366568d8f1d82 0x26ea148ce3b105d 0x20bc56a8cad1e1a 0x11c0f181cf11be) (w 0x1fbc146882e8533 0xa3646f81e703b6 0xa660ef82990fdd 0x11c5658c6f01e5)))))))) (q (q (q (q (q (q (w 0x3ce14882991022 0x11c07981790521 0x204414682991022 0x237a079c0470532) (w 0xa3607987cb03d2 0x4cc0e08179008d 0x75c41741338392 0x4ce07987cb0266)) (q (w 0x1f2c09981e11021 0x3cc3e5833101e6 0x348461484f28267 0x37bc0a38b648523) (w 0x14dc14088dc8533 0x23a423182990aba 0x220446382db0522 0x7044dd80910176))) (q (q (w 0x5f45098c451c06 0x75c3f78811105e 0x4cc02381e503c2 0x72407987cb051a) (w 0x4dc4e040f391c6 0x146c2a840498092 0x5f62018b5a8267 0x342a140c9610365)) (q (w 0x16a4300428d8726 0xa861958d568533 0xa8e1c685231d31 0x3d12159c51b19c5) (w 0x74c4f582c389f2 0xa460fc8290858b 0xbee3da8b371735 0xc161c983911939)))) (q (q (q (w 0x1caa188cab30ab9 0x1552195c4dd09c2 0xc7c539433189ca 0x504129801b053e) (w 0x6d40a183a700ae 0x11441f88aa08037 0x53c0274057889e 0x114412e80d70052)) (q (w 0x158433683ff0b32 0xa627b85ab07a6 0xe8a027cc6b146d 0x2a417e401b8036) (w 0xa1c054cd1d05a6 0x50e5ba866c81af 0x8da0a7c64711d1 0x206a11bcbe31cb2))) (q (q (w 0x157a129c9370a46 0x38dc23e80b700ae 0xa7e52e884284bb 0xc7e10f821d05ed) (w 0x38dc23e84f918f5 0xd2e33b8bba8667 0x20821a6ce3709f6 0x3cc1a8c643039e)) (q (w 0xe345418a7886b7 0x13ec32188210cf6 0xd6c33d89f7008e 0x2eec01084fb141e) (w 0x312416a89e9069a 0x2d40488e3709f6 0xccc23e844f04ba 0x23ec0b888a884bb))))) (q (q (q (q (w 0xda64ef8e5a869b 0x2a4a1bcc3fb0b65 0x2b1a1c7cdd90d4a 0x1164394439783de) (w 0xee609b865a873f 0x1021e7c45514b5 0x75c7b7404181be 0xf8e4a48e7487a3)) (q (w 0x4f21f5c6791611 0xc2c69243ef9a66 0x8de05e823707e3 0x2f417d810501ad) (w 0xefc1fd8cb481af 0xc0c18581430b66 0x1eaa1fbc339020b 0xfdc16582e91496))) (q (q (w 0xc0c185823701ae 0x35e143833d0672 0x2211bc2e90f55 0x263ca85f3029e) (w 0xfde117859b1a49 0x384c3f981d51065 0xffe323803e87f7 0x108e1d289d30c51)) (q (w 0xfda21bc2dd1539 0x191c46343f78cfe 0x3acc01b83f688b7 0x5821fbc30b067a) (w 0x5866148b6903f6 0x20f44218cb70be5 0x23e215808e88e7 0xaae07282ab051d)))) (q (q (q (w 0x4f217dc2fb1a49 0x19d417d4481978e 0xbee19c830b0606 0x120e3a18ecf1b2d) (w 0xb4a242c3930106 0x3bc224cc0bb050e 0x2422256c9090e6a 0x148c53d44b59d16)) (q (w 0x23bc40887cb11ba 0x11541ff8a2d11ce 0xce433487430ab6 0x2bf464044c38616) (w 0x2ec6228acb0986 0x15f433a8583030a 0xfc4185822f0b2a 0x3a62261c3f7067a))) (q (q (w 0x239c4778811071a 0x2c0c26fc3ff145a 0x13b617c8d8f14aa 0x1a420885e90576) (w 0x61405d81c30392 0x1fc10145138506 0x13b407245278106 0x9ac0e181c90406)) (q (w 0x144a276c1850016 0x149c03b86750726 0xa0c05d81850386 0x149c03b844509da) (w 0x19d43d582830986 0x166c2ca8b3f0afa 0x70c24c83f10b06 0xbec19e83030176)))))) (q (q (q (q (w 0x8bc1fb8185026a 0x2c12c43f18616 0xc2c19e83f707e2 0xb4c01042598cfe) (w 0x966340825887e3 0xfdc143833d05a5 0x130c33a80d68987 0x412261c02107ee)) (q (w 0x35c51b82c904ce 0xce4181830b0286 0xfdc14382fb067a 0xc2c1ff80f281af) (w 0x391c08f892e850f 0x47e0e68a491ca6 0xcf4133859b0209 0xce4185814305f6))) (q (q (w 0xa0c15d41cd8606 0x16b408f8e508577 0x10cc0e682bb0f56 0x19a42408e59086a) (w 0x2c18485150e86 0xa1c12c8a4b07ee 0xbec18183390286 0x47e1858675045e)) (q (w 0x19a40a684c50235 0xc2424181a9034e 0x16b4692414d8606 0xc0c18586750286) (w 0xffc6ea41a78672 0x20c0a641cd943e 0x69c3d581cd02fe 0xfdc181830b023e)))) (q (q (q (w 0xce4525825905f6 0x19fc33a82870986 0x47e59b83ee8107 0x17cc0a6cb210749) (w 0x1b3c4a78a510e2a 0x236c34d8b6a834f 0x69e0d3897711aa 0x25dc46d867f1a01)) (q (w 0x203c03188da839b 0x203437642bb91aa 0x173c2eb806304f6 0x17dc22e829d0aee) (w 0x4f40fe87de853b 0x17dc22a8563053a 0x28c057814d190e 0x253c52887150576))) (q (w 0xd9c0d381cd0d9e 0x53602a800b023a 0x2a6452581d30279 0x47c0a1859d029a) (w 0x14d8016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5821333838919515698717910129434638),(2,36271648864107700828045351),(4,1069653342810132788853028028448),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,29233222134314316329596796922178171858345584148490),(14,8892371071810292359313),(16,1425454),(18,1139547611097399374),(20,9187519003930297753801),(22,109412682498185),(26,752189109372567687),(31,1982578),(32,66498631664601462463430801),(33,8782530966338077492384473463119886),(35,1523798),(36,761196308224704647),(37,7969754636150751019153),(39,1040455770481967239),(40,900811744359817350),(43,8412710712440176369806),(44,15975555934168010719246),(47,8892118868581959327883),(48,1589801457941741585),(49,11806479219253095694365),(54,1089973376284745897),(60,7484456751704370585251849380814862),(61,297137347494716231541116469282),(65,75263897340200577886740631),(68,896306371543924372040243961903),(69,343044507442768501659332678069253290721418),(71,111611974221965),(73,936862535235281035),(82,1121528813870252205),(84,72542006312016154497171595),(87,14508844018487257410486286),(99,614088989948012804407853056152),(103,8892344074954157195424),(104,12765709902292852555850),(105,50180425894265383641185104880162127906),(106,62568515887658852229988495),(107,9298280512273180385431),(117,1089973376754507945),(119,842268249483878547),(121,704545),(123,986402681496264843),(124,127008761233583),(125,6899870504772298784910),(126,4427745561524495343667),(127,544757696257681158551681302668),(128,9187564043226247192749),(130,623997044287575755326850752680),(134,9187564045425672847533),(135,72543814259587258091184289),(143,343046002986575039370023325652475322712198),(144,75264635367615354703216865),(145,1360182748199043086),(147,8412526041763293757582),(150,338961285132428914893579722941799537704992),(153,12987070831177367224352),(159,8634112168222302503083),(161,9298280542513306992820),(162,9187564043775399035049),(164,1414190210337841178),(166,6957799545469982494073380040109901618877060424923603614821131901460545567),(167,16107069552),(175,8412728728488221335697),(176,9187505493130878361745),(178,10551929466763308425241),(180,117570471193471488694116358),(181,9187518979737753108618),(182,1139534415279661201),(185,9335079445721628532881),(190,32342344757422828875407377),(198,981886983952629915),(199,1026944424327389391),(203,8892393620598714802388),(219,9335137988668561154249),(221,85222285762590),(223,1360130521329647633),(229,136903694655654),(232,14508844018487257410486289),(233,1026944424863801489),(236,86446239720617418101612566),(238,27506087995559712257204238),(260,747786512751789650465547075598),(261,194621209362531),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,4564076983260720467581598351704078),(267,9335174032310597722319),(268,1089973375546417287),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,1044962122311278798),(273,1657386792527724561),(276,1058442131310518414),(279,16242262243),(281,1324114368224616454),(283,72846193157825370428661928),(288,1040428282691068039),(290,1035923583082487942),(292,8633913992795529773222),(294,927827290380050463),(297,9298212941231439978587),(298,10551929468961325047834),(299,127005942267950),(300,1121499123566239895),(302,68917073685209472639901841),(303,133603012108435),(304,128104850071694),(308,1089998118584795305),(309,128103306305670),(310,309519165923762285324668370958),(313,9298276025712023183453),(314,1089998117309735047),(316,13355924648406880313355),(317,10994736881380184383498),(320,2066251526631850197006),(322,75264524628593670587252920),(323,12550823969),(324,1058448728514674830),(326,851283145185796182),(327,1053937981860438154),(328,1085492869622636697),(329,1053944579064422543),(332,1085494517749383337),(335,5111761502069281994995005567393822),(336,136904768463029),(337,37783101309053011130318877),(340,136904701452441),(341,4746598883509989897574609851596936),(342,1121528813870031014),(345,106390084321065885076414496),(346,5111711970866114490478215791067284),(347,9298244509318241558704),(353,123708548259985),(354,1139536065151049873),(358,792727004046802990),(359,86871620378763),(368,15089945614031377539106),(369,6368958896100940945220405467365416),(380,131953275027600),(381,1121528810917224599),(384,1378164161628233746),(386,68915745429563624255717533),(391,1089973376486105234),(392,8412728727938734293152),(394,9150593965844059193433),(396,1338198536491371055321116644022857957934096409),(399,8855234388181939994758),(402,12685058214),(405,123314123386405015691821122),(408,12986944724889504055321),(409,68917073685223766291062929),(421,2031851),(422,8855419042361449373723),(424,1116978475333591071),(429,136349911097375),(434,1116980128561315974),(436,10588994080701652656157),(444,1080992019110371496),(455,34156139337725794039750688),(458,16644685902),(459,1013430875927601309),(461,11585361481450796834863),(462,579425459774628589491826786438),(463,1002765587665289297588608630850),(468,5111761502069281994993905250549816),(476,84122774093910),(477,14499591248083033849922),(478,123159866613912),(487,1040445322906624081),(488,1288055334031769617),(497,1085492869354692784),(501,9003105606939090288818),(502,125732122559049518329413640),(503,616567892340979451651708567686),(504,93469629595694),(505,70428415427167397363171462),(506,69520577260728968090386566),(507,102816350920842),(508,136903225057464),(509,123155906756641),(510,133606837706953),(511,1982551),(515,136904298455193),(516,12175328513094859710474),(517,846779545692643475),(518,75264524637605818181296335),(519,1058460275534569670),(521,623997044361407791257462661287),(529,37783211944481457986469920),(539,13577366650333239574575),(540,32340979549718945017839630),(542,12322906976431257542726),(557,13825368142),(569,911200040096166688525549699102),(571,9298244509316563935374),(572,1026937277300465809),(576,616563056342643159948204327046),(577,623995833443101097848047091852),(578,623995833406171577605074141323),(579,75264044999734752810606737),(588,7637794315864481456267),(591,720663362091032723),(598,911200040096166724809433808943),(599,470970237928200221631537325737655631298570),(600,936862535503831185),(602,1080987066072694873),(609,1121499123566174254),(612,465519862336850895076083253388),(623,41875732786449869033862350094085775392),(625,1117015865373171770),(628,1117015863091470423),(629,12987052816778052313120),(631,136354475475033),(633,8892357587952867737753),(638,16644177936),(641,2535581007247017824929279593553934),(643,616566985867709923647262523424),(645,12765561280206010277919),(646,123155906789409),(661,29319845736439718850330655),(664,136351522848936),(666,1139534415481405600),(668,626471413208890032881357258924),(670,9187519003930163273897),(671,9187505493131415257245),(673,86441553765684210439553055),(674,1441205211099496473),(676,9298172442926029996188),(679,1562802403186245712),(683,2535581007247682056356713288040480),(691,1058442130840871051),(693,15705358563),(694,75264524628598619060306077),(695,136355079839911),(697,981871590654828571),(706,31738103154494604124217358),(723,13577348635934797013040),(730,936862535369744523),(731,74962256293718157952106630),(734,827043686533867342118183862342),(741,76473745663680668939780263),(744,9187505493131348123793),(748,19940793260981850029514220887196844084),(751,14508844000472858901004305),(757,96768164479022),(758,76171219020335037466517712),(760,37782510941178462122401809),(766,9298212975316300472413),(777,2515266397298923014271456770277404),(780,134702658117778),(786,932341341543014539),(788,14020088509750865256508),(790,13724918087124272185396),(794,1094498968560877749),(805,1837534626316075094),(808,4612231007314788188192),(811,1085463728604979342),(812,55616380669045303061651592),(815,270241818246037521),(842,14351864145614343323654),(843,1035941727305842822),(848,15089733908562725388294),(849,15089887040847405711394),(851,3514655),(852,3547451),(853,29319698112943135964528654),(856,1121528813870096557),(862,3449113),(863,3547417),(867,3547421),(868,9187573055923462873301),(872,932341341542989959),(873,3547423),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,1765477032278147158),(878,1080977169931051089),(879,788217906391629963),(884,3219755),(887,4169216388078565064718),(889,3481903),(892,34458075442046894512341010),(893,3219763),(895,18943669410322359421730862438394748962),(898,3383611),(899,2580783),(905,80273610948675),(912,3187043),(914,3219811),(915,37782916796570231252451357),(916,14942313105852063088706),(917,15052993570294320398402),(919,3219787),(920,262473514573395310948597170186),(921,80273610948709),(922,9298240005718076661856),(926,3481935),(927,264946674421302480245042307086),(929,1135041811104358579),(930,9187577550176569983128),(931,2810177),(932,3449175),(935,11843291631065303212058),(936,27808651527885493341773846),(938,3514715),(940,5829828728713110102049),(944,3023201),(945,123709354016928),(947,1035908187906162790),(950,1121528812259319953),(955,2974017),(956,32644945066125572801159182),(958,32342381650910976496189482),(964,1080944184179867760),(967,5866762756404336099352),(968,702641815480746012),(972,297140974714950986839901093940),(974,1116972981198831736),(975,1053922586415644778),(976,4665414770292824302502204343287850),(977,3579064710499651502097),(979,1013423729370775712),(980,11585118278274758623261),(981,1026919683100868776),(983,3416445),(984,1589839391898402848),(986,1121530463808970936),(988,3383659),(992,1441184320109936669),(993,114363102478351),(1010,684627416971264024),(1011,2434178864865468816020628893401122),(1027,4169450593402606714912),(1028,1058459725644046478),(1043,194067560792096),(1058,2974049),(1059,783706608773414958),(1061,837749804301860922),(1064,927821796849270862),(1066,98967590600790),(1068,981864992377716826),(1070,1008886590141939808),(1073,7822338331537795268742),(1075,24181431311140196295327758),(1076,23879015370781403396653070),(1078,8634058125577939419334),(1082,9298244509318241714380),(1084,1135006073687965820),(1085,1085492868750647503),(1089,127008761307271),(1090,127558852665479),(1091,1945599024791339022),(1092,1103507267864068296),(1093,27808651491857247890653210),(1094,1058460275534192779),(1095,9298244509318241714379),(1098,1121523315305160857),(1101,1008908579233275962),(1142,37782289436121743336136718),(1174,16644980966),(1186,95667176218673),(1187,12322934001327489499206),(1188,125359158403281),(1189,72543814313632103021019278),(1190,2031846),(1191,3383583),(1192,2629919),(1193,1121528814205984976),(1194,157783945510944),(1195,10551947470165694996502),(1198,3547457),(1199,1711436585662906427),(1201,8264979067335235330075),(1202,3383599),(1203,1585320401054597151),(1204,2535581004225145997741678519263246),(1205,1589788262728384526),(1207,8855473062466563088465),(1208,8855148803293056737310),(1209,594245071879327059109264850984),(1210,1035925782508257414),(1212,15791088500028790276122),(1213,86441406191725022686732313),(1214,136355146186839),(1215,309519165923712734181814820878),(1216,1441214006924009504),(1217,8855419025868775497821),(1219,1080949679992578107),(1220,16644964464),(1221,16644833376),(1222,12349489175),(1223,126456320155706),(1224,10551947470165694996494),(1225,932341339932188702),(1226,9335174022963675136160),(1227,4868362681491353118093168675512459),(1228,11142315338119512449038),(1229,2312459644815663563120083462258719),(1230,123155906691105),(1231,1013406134097330321),(1232,1441220604195176496),(1233,623997044324487280414646984908),(1234,109962371203209),(1235,14508844018487257410519054),(1236,2213875027614258954266),(1237,72846340947973834312122568),(1238,14508844000472858901004302),(1239,127558852821167),(1240,2213825479221526577166),(1241,96218610016398),(1242,1085491219751624864),(1243,87971601793177),(1244,932341340871843994),(1245,80273610948694),(1246,16644874355),(1249,3514721),(1250,2892097),(1251,1445708812874547232),(1252,1026919682631098536),(1253,2213825487468333629454),(1254,75264524628598617919791264),(1256,1008923428546789520),(1258,3579082729847909646368),(1259,3383643),(1260,132503030833198),(1261,2842939),(1262,3416379),(1263,2580767),(1264,4612172457219889520669),(1265,1134987379708313724),(1266,6862904954082770862138),(1267,9335079445721628926112),(1269,1139536065151606984),(1270,10604142622),(1271,16241639454),(1272,67705712620638843091812430),(1273,11585302958295141015578),(1274,3383639),(1275,16913465468),(1276,8486285988213157945478),(1277,3547439),(1278,127005539819670),(1279,2892119),(1281,136901144289430),(1282,932333094467510411),(1283,932347937941610635),(1284,932341891634380959),(1285,14315123807345938333762),(1286,16644522042),(1287,16644292638),(1288,50180425894263872336332128754988285986),(1290,1139547611231617208),(1291,2892079),(1292,82473171107974),(1293,842260551895662682),(1294,932341340804694166),(1296,3383631),(1298,3416411),(1299,9298280537558256320614),(1300,1139547611231748312),(1301,1292583126337929242),(1303,62871780463815627174445190),(1304,564568667813843078033297686688),(1305,932332544577454225),(1306,127558852591791),(1307,127005338452110),(1309,138548934582331),(1310,1035930179346415677),(1312,1445717610041507888),(1313,8892357563211104788625),(1314,2066251526631850164238),(1315,1950160346631372817),(1316,1982567),(1317,16711983288),(1318,102816686481555),(1320,3481969),(1321,12987052816778589241376),(1322,1135030266030686301),(1323,1080987070167130256),(1325,1040445877024571527),(1326,4868357726708106529163214493966366),(1327,1441182670238515217),(1328,2066251534878657216526),(1329,3481963),(1330,4746653365566657063391271668760710),(1331,8634058125027579117706),(1332,833263249520951440),(1334,9298244509318241452204),(1335,69821923118743566596440090),(1336,1085492869623087313),(1338,132505110683697),(1339,11142315338119445266446),(1340,2213825487468602064910),(1342,936862532081139847),(1344,2535581007247792759327057645002784),(1345,9150639005139001606187),(1346,1121523315976560841),(1347,3121467),(1348,932333094467477639),(1349,1058466322848465038),(1351,2914855805465093472273),(1352,3416427),(1354,1085491220020134095),(1355,131953073455153),(1356,131951059410991),(1357,14020088508102268911676),(1358,13577366650333239574576),(1360,1026942225639629000),(1362,1080963428250878096),(1363,1103507267595632840),(1364,1013430876397363357),(1365,101164868780166),(1366,1121521666642092236),(1367,34156139337732942140399648),(1369,1026944424931451080),(1370,136903694032953),(1371,9187577558973267247304),(1372,616566683083077915697698963595),(1373,8855450584058294812829),(1374,8633913992245169840270),(1375,9298280542513307254996),(1376,720663361889640587),(1377,123709555318944),(1378,69823878815969223959216296),(1379,123709823721632),(1380,34155991763780352463994912),(1381,1013397337668722827),(1383,12987016787981636993041),(1384,932353984919879819),(1387,104576695564622343550132250),(1388,10551929440923711389721),(1389,101167217713299),(1390,2028466291749516060052333485178886),(1391,18136064199188913963876366),(1392,8486439136441965019275),(1393,127007620407462),(1394,1292566082363932698),(1395,15089999657227509891106),(1396,1441220603993653277),(1397,9298140877039728304144),(1398,13356005721448725102666),(1399,1121528813870252208),(1400,8412728726838752960665),(1401,8892375597952793968813),(1403,29319698112917294823981070),(1404,596757829582516451991310893232),(1405,10551803340134145040406),(1406,9187505493132019638479),(1407,515043509127709532471063355532),(1408,9298140884736309698590),(1410,114363102093451),(1411,29319845736440270149648410),(1412,73753441132045579616452786),(1413,9187573055923462799573),(1414,788217356233130129),(1415,29319698112943136233275424),(1416,29319698112917294823981078),(1417,132506655146153),(1419,1035925232752582790),(1420,932356186828841099),(1421,4612172457768638677040),(1422,127008761045097),(1423,238056683044896),(1426,114363102478471),(1427,15436824666),(1428,34156139369260889183813712),(1429,1085491219147604103),(1430,1035942277397692616),(1432,136904768684201),(1433,126453501583376),(1434,8043708243427744768027),(1436,1562802403186180128),(1438,126458870366295),(1439,136904701657257),(1441,1044962122311254216),(1442,623997044324487282064988283088),(1443,136905574113449),(1444,1121530463808970968),(1445,936862535235461255),(1447,94904624852840169098043423),(1448,71032878431577794735104200),(1449,297135834677140163880982691864),(1450,10552217703737335218207),(1454,1121530461929537689),(1456,1288072926217846801),(1457,119861331779735),(1458,8117288055794293702795),(1459,124805241299082),(1460,123708816728209),(1461,616559428347343398083389521968),(1462,1292601816491884576),(1463,8117414157133615824923),(1464,282280554205720108030715330578),(1467,24181431311140196295327761),(1468,981886983818403975),(1469,9187564044322335940742),(1470,1441278881935360032),(1471,2213861508018545573910),(1472,1585320401054597145),(1473,136349911539740),(1475,87971601719431),(1477,13577366650333239771216),(1478,9187564043226314293448),(1479,4169432579003828797472),(1480,12765709898993713274909),(1481,544757697290793403921059741836),(1482,3579078226248215167005),(1483,14020088509751939129436),(1485,1121528813870317752),(1489,136904768684185),(1490,127008761258150),(1491,29319845686869884500394006),(1493,8486484144393913065499),(1494,34156139337730741036646417),(1495,9298244509318174605513),(1498,454634856505781752285016908601761049657410),(1499,1089973375546343570),(1500,1089998115900219527),(1501,2031858),(1503,9187564032779745624237),(1504,34155991763778151293124625),(1505,12987070831177098764368),(1506,1044962122311344334),(1507,1121521666105114777),(1508,240186967199489069562191888409),(1511,9298280542513911234761),(1512,8892389116998885998797),(1513,114363102224523),(1514,1441220604195176480),(1515,1441220604195110944),(1516,9187564043226314383566),(1517,139104932921525),(1519,102815478497427),(1520,139104932790453),(1523,34155991763778153507848224),(1524,11621863147636018077725),(1525,37782510941183409924735008),(1527,936862535436583047),(1528,136905506881717),(1529,87971601784974),(1530,616566985867709923647262515232),(1531,136905573990553),(1532,9298244509318174679241),(1533,53199119357155448965939336),(1534,111611974123661),(1535,1288112508703596558),(1536,96723363809133159824875552),(1537,136349240868998),(1538,12765561280206010277917),(1539,87971601793171),(1540,116009685147786),(1541,871610736541905742518072639502),(1542,130567567578587403869487118),(1544,94018647244934),(1545,37782510941179011878223904),(1546,16644276252),(1548,37782916774041237999452192),(1549,37783101309046964621672465),(1550,123615100291544634567647238),(1551,1441220608355901472),(1552,14020966716625668972576),(1553,14315123789751940145186),(1554,4611951757196500664346),(1555,122407096840658888262115334),(1556,1026944424931295389),(1557,8412728726288929980573),(1558,1441184319908610073),(1560,29319808829438023770046493),(1561,48060594291948071934803992),(1562,37782510941179011878215697),(1564,932356186829086859),(1565,119861331779730),(1566,810742502202146832),(1567,8633913992245169733770),(1568,75264524660127665212891353),(1569,1013397337870123150),(1571,1013430876330262673),(1573,932341891634348177),(1574,94905289007702009469853725),(1576,175934544412704),(1577,981886983952621703),(1578,98416425255046),(1580,127005942472854),(1581,788210208669253766),(1583,8265082711149895884847),(1584,73148498426724169733521551),(1585,1121523862913589427),(1586,15369437304),(1587,55617266144289887205113992),(1588,2213825487468602114080),(1589,127008760782983),(1590,11806479189566281744401),(1591,87421308977238),(1592,101166211129482),(1593,1089999768187879590),(1594,1121528813870399654),(1595,68917073748281311054004381),(1596,1040445877024710791),(1597,68917073730262514229903520),(1598,32342123247850964247633937),(1599,70730646945145091490701512),(1601,16108011632),(1602,927828394320977935),(1603,13577312602188029493265),(1604,34154220651136306408243214),(1605,15436333086),(1606,1914091971288039472),(1607,8855274911783164182555),(1608,12987070831177165439005),(1609,126457662333006),(1610,37782510941182860168790047),(1611,837768498281513018),(1612,788217906391597191),(1613,788217906391621767),(1614,8412526042313250930856),(1615,810742502202261534),(1616,136355683876942),(1617,8892118868581690892434),(1618,166029410197518),(1619,1040455772562309254),(1620,1094503917571063974),(1621,1053944579802652841),(1622,87421443252359),(1623,121510666330258),(1624,91270203826323),(1625,6862977020473640075402),(1627,8855491084563197567006),(1628,1013397337601654926),(1629,8892375604000980631728),(1630,29319845682389375690997777),(1631,85771571437601),(1632,12322906976431257542670),(1633,136355213721630),(1634,788217355763310608),(1635,4543804501660713809402361021595788),(1636,510083890325488161882828259462),(1637,76170628652458287555674268),(1638,75264672270106852683555023),(1639,2957607),(1640,1625855543258439686),(1641,127008760971369),(1642,127008962789582),(1644,1026944424327389329),(1645,127005942481071),(1646,8892141388779454971934),(1647,94018915721354),(1648,101715430023198),(1649,12987016787981905813536),(1650,132502896582795),(1651,8892141388778314014750),(1652,9298244509318174744777),(1653,16979836958),(1654,1121528814205984944),(1655,136905372663977),(1656,8634058098081557733406),(1657,12765628834750780792858),(1658,1085492868750647441),(1659,1121529912375025817),(1660,1080965627274182828),(1661,131957033476281),(1662,6973711525362110013470),(1663,1360149213027319846),(1665,1121523315976298665),(1666,8043694749126906568850),(1667,1058466322915647630),(1668,1013423729169260689),(1671,70428415436174596618125454),(1672,1080981022584717456),(1674,9298212923638247186507),(1676,8634085116382599127127),(1678,96768768655499),(1680,1085491218744606873),(1681,129203220398110),(1682,1982694),(1683,8634058125027780444298),(1684,37782510941179011878223901),(1685,8929061897423448850567),(1686,136904567423128),(1687,12987016787981637378080),(1688,15436562490),(1689,1121530462734844057),(1690,9298086833846011830353),(1691,72846414644858892733243558),(1693,74055635513298408805941390),(1694,16175112368),(1695,309519165923789313519502458912),(1696,87971601817747),(1697,136354878177310),(1698,133601804148883),(1699,579425459663898580501503492230),(1701,9187577558970179903638),(1703,101165808476307),(1704,720663362090942603),(1705,828758549375107210),(1706,788217356098846858),(1708,8265069165717538734161),(1709,87421308977176),(1710,936862533691826311),(1711,828753601035845766),(1712,136904768397462),(1713,128658095644851),(1715,6457076578413041164321),(1716,1058472370161983627),(1717,75263491412736369298186390),(1719,15705333939),(1720,1008919576698273825),(1721,13355924648408021327914),(1722,9298244509318241714317),(1723,124806650757288),(1725,1026919682631073959),(1727,9150566931049000927325),(1728,539769061058762446553242501160),(1729,1085463728873529489),(1732,13356171399),(1733,13023964328121953026096),(1735,87421711687819),(1736,1040427732599791755),(1737,12349202567),(1738,75263934283211826116313222),(1739,1135041810500378803),(1742,2072806),(1743,127005942497455),(1745,133601266843678),(1746,86869069873182),(1747,136904432885932),(1748,8633760842366491402264),(1749,1026944420635943057),(1750,2213861516815712436238),(1751,10551929462364255281166),(1754,101167217819795),(1755,981870484633411611),(1756,1139547611231748280),(1757,8265123242997524987979),(1759,1008905284121591904),(1760,711654509138894875),(1762,837756402310529047),(1763,9187573055923462537397),(1764,1121529913448792245),(1765,1035926881885814886),(1766,1630414672786972714),(1767,9187573050975391776947),(1768,1085495067438088337),(1771,12322780866295170981919),(1772,1441214007192444960),(1773,1621361843598065703),(1774,8265069139324829949967),(1776,262473514905463726972644950026),(1777,252227419736555537),(1779,1121520014622720153),(1780,75264635254958283674746912),(1781,16711983320),(1782,1026919682966642856),(1784,5801348568476083368658189708288032),(1785,16644784218),(1786,9150639005135377129515),(1787,6369300612288459218998474782474287),(1788,11585037196439035723823),(1789,711647911733485583),(1790,8855491099955487432747),(1791,101166211080327),(1792,708177872841491411418101317646),(1794,7600896314764337471503),(1796,128658296430698),(1797,123315045737123898500644930),(1798,127005942292615),(1799,837770697841623155),(1801,86871619936289),(1802,74962256293718159898493070),(1803,932347937874485393),(1804,1116976276310319127),(1805,1040445877024596103),(1806,1134990677303369817),(1807,788217906391629969),(1808,16913318012),(1809,8486186877131357364311),(1810,9298240005716868702286),(1811,106390084321065885076029457),(1812,932341891634380939),(1813,1040455772562309263),(1816,623997044324487282614945054891),(1817,264946977058585738679398121486),(1818,75264672184532410771611800),(1819,1013428677307007121),(1820,1121528812594897041),(1822,9298140900131283918875),(1824,708167595791243854139286085654),(1825,66498926925102680015872140),(1827,133057014972528),(1829,75264598474125008059506897),(1830,9298212957725321977899),(1831,8412728726289198088337),(1832,133056343687246),(1833,133056612319338),(1834,5801308950768048777592174132060182),(1835,12765583798204147130397),(1836,119310837670039),(1838,9187564041576979857568),(1839,111527207249060129654824974),(1840,1035937327380496551),(1841,9039990091185789468845),(1843,127008761061545),(1844,15705358442),(1845,16616688732437931716369072554770653190),(1846,75264044999739703767072925),(1849,122406174417886809864421391),(1851,1085491220019667089),(1852,1053939631262097546),(1853,1085495068646301872),(1857,337598991677406690229001257338119525982234),(1858,8966176092742692946054),(1860,87421711761561),(1862,1053965468308422745),(1863,63145348290970494991996903881989120026),(1864,15436316700),(1865,837753100084912186),(1866,702645111263797276),(1867,8965946370125880074378),(1868,37783101309053561758670880),(1869,986376289995858059),(1870,1040432679663845514),(1871,120407261962387),(1872,86441406101644783734988825),(1873,932332544376094859),(1875,1040432679731060874),(1876,113810192195719),(1877,9298140883638609731611),(1878,8043618171438351753274),(1879,8301994203254759858316),(1881,102816350814342),(1882,9150666051479267565736),(1883,1058472370162229387),(1884,133605897994406),(1886,837753100084658209),(1887,716158662750658705),(1889,72541415948638605697663088),(1891,6899798441129537486876),(1892,1008919576832491553),(1894,1035914782559707169),(1896,4543804501660603142449817426493584),(1897,133606098829414),(1898,4612231007314788180000),(1899,1414162721406165018),(1900,1035941724151701638),(1901,123155504037921),(1902,932333094467453073),(1903,125904685375521),(1904,120408268652679),(1905,557138910998504083376164716682),(1906,8634008573885262413959),(1907,927825091356794911),(1909,7637740263871517638790),(1910,4462655056206179551408873255616652),(1911,16175112400),(1912,1657386792527921199),(1913,4169432579003828666385),(1914,96218677297201),(1915,37783101309046414865858577),(1916,85772108693537),(1918,1080947483117223969),(1921,8633913964753821999162),(1922,8855279415932480438384),(1923,70730204160229230425260170),(1924,1080980472493310064),(1925,202863922315312),(1928,127005002678318),(1929,837755302798901281),(1930,86871888756769),(1931,9297807599670978142223),(1932,1053965468711075873),(1934,1053965467771551777),(1935,12802715960087842914330),(1936,1008926173902356513),(1937,15237492540627860709402),(1938,1053928084913078305),(1939,981870490875019297),(1940,720663361889640494),(1941,86871888822305),(1942,4612095886679368613917),(1943,309517351981630540618521722909),(1944,1053965468308422689),(1945,309517351981630540618521763869),(1946,37782879822005744863281169),(1947,32341680530503392922173457),(1948,9187573055923462799541),(1949,97022716900882642953830431),(1950,95662813470735),(1951,44131105699797614385815567),(1952,8855419053355559501905),(1953,109412398870107956041179215),(1955,3394610777814538207261),(1956,981870487184031777),(1957,1441214007192518703),(1958,94906506713487256108621874),(1959,127558852591662),(1960,1134992876326101023),(1961,37783101309053563033591825),(1962,842269349062525062),(1963,1135033015212941530),(1964,747778050270980265728945807402),(1965,1013428676904345745),(1966,34154220583581761637851150),(1968,96768432914478),(1969,1117015863494377505),(1970,37782879876059936313434141),(1971,8412728727938734358728),(1977,1711436585662906397),(1979,716156463458951214),(1980,66496823744058005491163275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb745b5867f196d 0x20f44028843071a 0xa1c17d84c3029a 0x19a46cb84ab0e86) (w 0x2c12c8083023e 0xc2c184830307ee 0x19a46cb8abb0672 0xc0c184830b023e)) (q (w 0xbec1fb800b0672 0xdcc33a808304b2 0x47e58088328107 0x24220a6cedf1205) (w 0x362a0d3c6dd1ab2 0x15720e6c55305ba 0xc241f78d950e86 0x9641fb800b0672))) (q (q (w 0x6840a38668850f 0x26740bf807d0906 0x19d414383fb0a1a 0x72419c825907ee) (w 0x10c4226414786e6 0x260218008850f 0x238445988530b9a 0x16742d6899713de)) (q (w 0xffc0558a990122 0xdcc52483ff11ca 0x50c0a38a4b07ee 0x96401083030672) (w 0x19d406b80830616 0x105447b429d85f6 0x1f41378c2700ee 0x5743ea8a110436)))) (q (q (q (w 0x27c40c83890716 0x18c1d281b107a2 0x25744fd86d30086 0xb742e785f30f2a) (w 0x20e445d88651222 0x29247238e53125e 0xfdc08e8105048e 0xce40a1859d028e)) (q (w 0xc2c12c80210606 0x19d406b80830cfe 0x22082c29d05f6 0x23a44738dfb0b9e) (w 0x23bc47088b310a6 0x2654c83ff13de 0x12140e98a5509bd 0x12041e48669098e))) (q (q (w 0x2403f80770822 0x1eac09e837506ee 0x160c2d685ab0d02 0xc2433f829d020a) (w 0x20c17d83f70016 0x50c2ce81471496 0x8418183390616 0x2612c867501ae)) (q (w 0x1fe525835f1a59 0x20e483840310cd 0x3d3206bc51b02f9 0x20cc4788ea113be) (w 0x227c3f988df102a 0x232c7998814820b 0x227c4788907121e 0x20dc243414794aa))))) (q (q (q (q (w 0x19ec1ff417d83f6 0xb7458d884b048f 0x278c4dd88470b9e 0x363c5c387890f3e) (w 0xa3a12cc1fb1a82 0x218c20581610456 0x7ec2b084f716d2 0x11f446783c8851f)) (q (w 0xb7458d429d8912 0xaee48a88a30b9e 0x249415d807d051d 0x21b463f8aff07ae) (w 0x58411588cf19f2 0xa742b084f71e12 0x7ec5b4835f06ba 0xd2428a80210a76))) (q (q (w 0x7540928c88851f 0x3c2429f87f711c6 0x28c29d856109ee 0x15646f583c88577) (w 0x7ec5b482bb0912 0x8ac17b42bb8a76 0x67c27b816115fe 0xaec14e828f0ac2)) (q (w 0xd2412c817d0042 0x7ec5b4835f06ba 0x393a0bec53b0a2a 0x1924489419f9bd6) (w 0x15ec4718b4304b3 0x2b1c67d847d155a 0x2da40be855d0abe 0x9545c8417d83f6)))) (q (q (q (w 0x9564eb894f02c6 0x1a3c12a8677196d 0xffc38a87170f5e 0x13c40cb428f8a46) (w 0x2d242d288330b9a 0x188c14785070d1e 0x20dc41c8f73071a 0x1c5c12a87af1082)) (q (w 0x148c32186490e2a 0x2e6c7318a6c832f 0x2df441e85a50f6a 0xe9416a83ff0cee) (w 0x1b645be886a851f 0x188c31687b50f2e 0x1a3c15284b70af2 0x6740cd8f731842))) (q (q (w 0x58c12a86c30f5a 0x1a143218647051e 0xe9412883490a46 0x1f9a147cae9071a) (w 0x308416b829d896e 0x1eb4010819b1ee6 0x58c12a8cdb0d86 0xa3c420891f10e6)) (q (w 0xd2429186430c8e 0xe341d2825105aa 0xa9414e428f95d2 0x66c7b98c210d1e) (w 0x95436187ad033a 0x219441c891102c6 0x2ba41d28251051e 0x190c3248647071a)))))) (q (q (q (q (q (w 0xffa0cbc1970a46 0xc0d942558cee 0x392c052400382e2 0x118c220428f8456) (w 0x17cc1f3807a853b 0x9ec2e78437054b 0x1b8c37582330002 0xe2412586d50dae)) (q (w 0x26046ec80af135a 0x1c543678a5105ba 0x35da000c1b5129e 0x369c11d858d1b92) (w 0x19a2057cda71d72 0x3ae41ff42bb8c36 0x6c02d85be8593 0x1b4c35f87b9036a))) (q (q (w 0x15443b2875b12ba 0x225c424851b1d26 0x3bca02dc7e91142 0xbde61587c508aa) (w 0x173c02d889f02c2 0x16ac2d286631152 0xbee1a488a30b3a 0x378c010861f13f9)) (q (w 0x13dc45181610f8a 0x16c44f86170cca 0x371417d83490b9e 0x15a445382c906be) (w 0x190c456856507fe 0x22940cb880b1052 0x6a185c2470c92 0x5bc4ae86d30d7e)))) (q (q (q (w 0x3a4c2a98ba70eca 0xa3c22a889f0a36 0x228444b8849014a 0x244659401b8fd2) (w 0x1b4c4c081b50042 0x3bd4010437392ba 0x1f121bbc437153a 0x113c0b080911eba)) (q (w 0xddc2cc845507a6 0x2bb444c826f0802 0x1e043ca8f430b7e 0x16c167889f06e6) (w 0x6c45485cf0616 0xd241af8dc505f6 0x159445188290592 0x22b40578569114e))) (q (q (w 0x22940cb880b0c86 0xb261ff82470c92 0x173c02d817d113d 0x6c6f188a90f8a) (w 0x20a41a4835f1b8a 0x2bc2b488a70aca 0x65c4058643115a 0x841ff85050d0a)) (q (w 0x91c45282c9047e 0x11540e6401b8c92 0x174444f851b08a2 0x404880950f8a) (w 0x190c45688490c92 0x16e01088a31142 0x16c08e8dcf0681 0x229c32188ad1052))))) (q (q (q (q (w 0x192445283ff0ad2 0x3d0c021878080b7 0x212441488991c0a 0x16c16e88a1112e) (w 0xffc2b488a70aca 0x16e0108649114a 0xb543b28c850085 0x2bcc4b38cf510f6)) (q (w 0x115444f863109b6 0x29414787b51736 0x8400d805b1152 0xb2411f858d0b22) (w 0x22941ff80af052a 0x20a40cb880b0c92 0x225c32188ad1092 0x6e12388a31142))) (q (q (w 0x8845f880a5192d 0x16e58985a517b2 0x4b2057c3591b8d 0x2c2c5e38e9305b6) (w 0x21ec238889f0f8a 0x325c052828f08fe 0x26bc010805b015e 0x16e45185a51626)) (q (w 0x155c096c677114d 0x13640d78b0682fb 0x5f4232846915ba 0x10c4fa809f0136) (w 0x146c2a887650eb6 0xf2c45088971092 0x26bc01082dd0b26 0x190c456805b1152)))) (q (q (q (w 0x5f61ff8649114a 0x37143e280950001 0x5f444f84fb0ba2 0x2284424882909b6) (w 0x22b402d88a91146 0x26bc01083ff0c86 0x30aa0d7c649114a 0x3a4a0e6c665199a)) (q (w 0x73444f817d1746 0xffc4518829035e 0x229432188ad150a 0x3b4425417d8c92) (w 0x296c22786a10822 0x4048809f0136 0x212432184d10656 0x192445288a1112e))) (q (q (w 0x202478140018836 0x10c52880910be6 0x2f043b2875f0f8a 0x212416e80010aa2) (w 0x357a000c8a1112e 0x8fc62c85b51aba 0x192445280010042 0x1544048896a835f)) (q (w 0x325c6e28e931966 0xd641af823f0b6a 0xf2400081af0042 0x16c45488a31052) (w 0x22b459f8a8507fe 0x146c32488a50c86 0x1ca2000c59d113e 0x119423480010956))))))) (q (q (q (q (q (q (w 0x146c7498b2908aa 0x22a44508897113e 0x229432188ad00b6 0x62ce83ff0c92) (w 0x1dac00085d105ed 0x229c2e782fb0416 0xd7c3318dc50cee 0x228c41486470692)) (q (w 0x2a141ff805b1152 0x26bc2ce8643115a 0x28da000c649114a 0xcfc1538c55017a) (w 0xa540008cdb18b2 0x229411f859b07ae 0xfac5f840018c92 0x325c1ac83070c66))) (q (q (w 0x22b459f83ff0002 0x632488a50c86 0xc1c3198b0917e1 0x13ec33641af86b2) (w 0xacc44f41cd86be 0x10c3f48765039a 0x20a444c8e050632 0x228444b88ad1092)) (q (w 0xa5464b42a785ba 0x84153817d167e 0x229402d88a9135e 0x190c45681af0c92) (w 0x17ca0bec3ff0a0a 0x20a416e8e0500f2 0x1e645088971092 0x1a2426e84e10bb1)))) (q (q (q (w 0x227c28d81330aa6 0x2541c487c50ba2 0x10c4e187af16fa 0x1e543c9878d12ba) (w 0x192445286470be6 0x225c32188ad1092 0x22a416e88a31142 0x4b62e7812c852b)) (q (w 0x4b414a80010041 0x167402d88a91052 0x22b432488a502fa 0x32ca000c3ff0c86) (w 0x8fc653800b18d6 0x840968078852b 0x16b464b8001052a 0x22a40d7817d0b3a))) (q (q (w 0x202c456801b00b6 0x19241ff8247114a 0x60cb85050c86 0x16ec26c83cd0811) (w 0x18b4395868b09ce 0x142c287851f0a42 0x1cdc3cd8007093a 0x94414b86a30df2)) (q (w 0x1c545ea8bd7185a 0x253c51287af0e92 0x49456c86cb0d9a 0xe140b886430c8e) (w 0x5241288b52800f 0x1c543458bd517ae 0x190c365894f0f5e 0xe14324891110ca))))) (q (q (q (q (w 0x6c4c689568037 0x1fe41af8d330c46 0x21944a6836f000e 0x24140b889111176) (w 0xbfc3248385192a 0xc0437d87028037 0x4a4128831306aa 0x255c56c8bd517ae)) (q (w 0x1c2c38286a70e2a 0x5c432186470036 0x11541f6872a8037 0x5642b186a1007a) (w 0x147c290805d0b3a 0x143c0e684fb0a2a 0x13543fc83490a16 0x135c09484d10256))) (q (q (w 0x255c56c8bd5023a 0x1a9c3aa87151322 0xdb4385870513ba 0x244445d88650036) (w 0x253464a890502e2 0xdb200dc649070a 0x1b2c4ee836f000e 0x6c0fc87f915b2)) (q (w 0x24140cb83851d22 0x22ec4328171192a 0x1e32489111072 0x3144dc81030389) (w 0x63c5f78b508037 0x3adc1458a36807b 0x3b6202dc0c51aaa 0x28dc76c405d8016)))) (q (q (q (w 0x8d4124407980e2 0x1c4974129993a 0x1142003c649164e 0x2bea095c453084a) (w 0x39845a5412d86d2 0x6dc4f54149848a 0x3bbc4f385350abe 0x1834314415988f6)) (q (w 0x28943d7836d0a16 0x26440b886cb13ba 0x241a2417d8a36 0xa56773882c839b) (w 0x71a0e6c1cd067d 0x16c430042978182 0x24e0498a2e854f 0x2f42159c2390291))) (q (q (w 0x61476342c98786 0xa623a802885ef 0x3afa17dc35715b5 0x1e3c6ad430182ea) (w 0x76179801c8617 0x3cba02fc27f00bd 0x7f412e43198a46 0xd5669e83e284bb)) (q (w 0x2cb21b4ceef0bd9 0x6b472a437395c2 0xe2600689f886ef 0x1e21e6c23d1dc1) (w 0x2c049407980d6 0xf460628a648127 0x12c21f1c579095d 0x2c03c43eb88fa)))))) (q (q (q (q (q (w 0xb6c4aa81b280f3 0xb6c0e843ed812a 0xfde214841887df 0x102628786151ae5) (w 0x247220dc7791051 0x4943f844258cde 0x10ce78b88428853 0x2dda21ac0990fb1)) (q (w 0x10ec4788dbb02e2 0x120e003898e8883 0x19243b34485808e 0x110622087ce890f) (w 0x127600884810509 0x2c3a257c1c90905 0x146c3f844b189ca 0x15542a984e51c3a))) (q (q (w 0x130e75e889e896f 0x6aa26acecd1209 0x6360c9818d00ca 0x22ba0c9c2b50349) (w 0x210c49b89011336 0xd4c45642b591b6 0x304c3e644df8fd2 0x210a273c7c50fbe)) (q (w 0x13b641888291826 0x232c4838441113d 0x345448044419066 0x23c404188ca8a0b) (w 0x1b7427340839066 0xb943df44e78f9e 0x13b62768513907a 0x236a293cddd1065)))) (q (q (q (w 0x28c46a452d8a36 0xd843334535907a 0x202c1c688ae8aaf 0x6340d245599476) (w 0x69629688c8831b 0xb4a11bc2ed046d 0x7b45c340d581aa 0x16261c28c188a5b)) (q (w 0x4c462a828b01a9 0x163662c8d9f047e 0x11f41f58c7b1c6d 0x11ec5e9458f8a92) (w 0xa4444855a8b2f 0x11ec16481211882 0x25244d541218b4a 0xb7401042c98982))) (q (q (w 0x20540f087ce8b43 0x2ab433645a3997e 0x16ce22f88a88b53 0x2672153c2ed054d) (w 0xa2c05445b985ce 0x14fc24481608153 0xa2e1998d0882c3 0x257452885a70741)) (q (w 0xdba199c7b70f66 0x2a9a244c68f150e 0x5b62a0816d158e 0x2ba22d3c40d1ecd) (w 0x10f22e2c8051e56 0x134c24b876b073e 0x100c7a185090416 0x1ee42e285371062))))) (q (q (q (q (w 0x1eb44ae8a2113ae 0xd243118b970f6e 0x28a433686651086 0x20ac1ee82a90b56) (w 0x192428a8605106a 0x19ec414439f9b46 0x201420185cf13c2 0x27ac61488311086)) (q (w 0xe7a1eec8371566 0xe7e6d183dd09ee 0x72478a828b1e55 0x201452e81970042) (w 0x27ac61488311086 0x20b433d80291566 0x322c5078677073e 0xe7e41e8837105e))) (q (q (w 0xa3c1648b31193d 0x20dc1cf80af0b4a 0x38da1eeca0f13de 0x72478a8f2b09f6) (w 0x17161af8d32887b 0x205a1eec3dd1915 0x238a2e3c837039e 0x370440545d98c8e)) (q (w 0x58e6db889d02c6 0x1fe22edc647008d 0xe0c40745dd8c92 0x178e13b88d28bc3) (w 0xffa2f4c9b30041 0x73c40e45ed8cde 0x3c2c2fa45ef907a 0x88e23182228c03)))) (q (q (q (w 0x3832304c2dd0be9 0xb14486460d86be 0x7840f188010fba 0x2dc2308c92103be) (w 0xe9414d80f1062e 0x25740ce819b0746 0x7a43ee40f18d8e 0x7b43ee419b921a)) (q (w 0x18145e7419d9042 0x168c2e287ba8537 0x6543e880f103be 0x1a34311860b09fa) (w 0x275c35487ad0f52 0xc640b38cf30eae 0x1f7a078c38d0a46 0x1f1218bc3850cde))) (q (q (w 0x267218bc3170cf6 0x2bba305c1c90abe 0x130a217cced085e 0x1fca30ac3a71342) (w 0x2052314c7e103c6 0x30a4554462b83be 0x326c0978c108c5b 0x18de5868e1f1b06)) (q (w 0x18e623e847b1531 0x18ee3ec81d71079 0xa4231ec35f1bfd 0x7540eb87bb0fa6) (w 0x72475483fa8c83 0x19560b8850e8ca7 0x37b232dc13b052d 0x254021468586ae)))))))) (q (q (q (q (q (q (q (w 0x39e4155468785b6 0x19ec13a8d248557 0x17fc2f3841884eb 0x1a1a2f3c00b164a) (w 0x1f5445d88651222 0x724754899c8d0f 0x20040ea88408d13 0x32cc03f800e8d23)) (q (w 0x30c11e800b04ea 0x15644ea810480ff 0x19243d0469994aa 0x23234dc0470ab2) (w 0x1a6c2648bfd050e 0x804545839918a6 0x22146a98d891b72 0x99c131806d1366))) (q (q (w 0x30fc659800d00fe 0x1b44137800b04ea 0x1fe061823d05a2 0x1fc1ac8c63067d) (w 0x36c0d0408d847a 0x220c1bc428781be 0xa1c22685c90396 0x30c16886d105fa)) (q (w 0xc9c6c48325044a 0xa1e11e8359067e 0xa1c32b87451da1 0xc9c19483251966) (w 0x36245458c53067e 0x354c061823d187e 0x2c006807f06b2 0x4b43f1428784ea)))) (q (q (q (w 0x387474a84e51d26 0xa1c2ac8699020a 0xb4416a8047011a 0x4740068d530ca6) (w 0x2a2c19f82ff068a 0x30fc03f83591b12 0x30c005823d04ea 0x9d40618c3f0ce2)) (q (w 0x8f431e800b047a 0x2362138b2480ff 0x17fc521899d0909 0x236216808c820b) (w 0xf22096c259008d 0x55c1fc86690996 0x524095812d178e 0x1fc1af813704ea))) (q (q (w 0xe411c82430062 0x24ba015c63d0056 0x244448288a51502 0x320c73486491176) (w 0x5a456c4031808e 0x30b47358ad8825b 0x245c43588a9107a 0x22120abc7fd117e)) (q (w 0x4b461142598b4a 0x21dc4218803118a 0x4b65ea837f1246 0x9d4143c5ed008d) (w 0xc9c096898e864f 0xb6416b815704b2 0x644c083a70746 0x1fc0108275008e))))) (q (q (q (q (w 0x9644c7412d8056 0x6416b82dd02ae 0xca61e78be682af 0x221412c859d1152) (w 0x2440ab8649114a 0x3714414834f036a 0x11c3f4889f1d26 0xac03f802104ea)) (q (w 0x1674194412d825a 0x1fc01082dd110a 0x19bc00341578a96 0x55c33c81ad07fe) (w 0x9d402384e507fe 0x2a5c21c802082af 0x4ac70d80910186 0x23b2194c3d708de))) (q (q (w 0x19a4048863b0692 0x2ab4318845308fa 0xca41e4841910da 0x23ec49883d70016) (w 0x3252194c385035a 0xca4015890907f6 0x6b41a68327127a 0x90c1eb8ca90b56)) (q (w 0x22142be804707fe 0x96447d82751152 0x20f40608a66864f 0x32a412c800b064e) (w 0x11c1ff824307ae 0x2f243fe432784ea 0x8ba194c83d1212 0xd3e44186790cfa)))) (q (q (q (w 0x21b424980b108a5 0xac28083c30832 0x22142d583d70016 0x37c21bcc259069e) (w 0x39344a787b915da 0xe9453c83270e2a 0x2a5c33781a906fa 0xd0c01083070236)) (q (w 0x314c44185651a96 0x234278834f04ea 0x3a743d381ff0392 0x34005825919f6) (w 0x24470d865d0b8a 0x2c94215840114b6 0x32a41bc8aad15fa 0x22142be83d70486))) (q (q (w 0xde457e8a5b005e 0x90c65488850afa 0x12dc487437987ae 0x1b4c4e1812d17ae) (w 0x17dc3ca879312ba 0x11c442859d05ba 0xfec03f802104ea 0xca2096c34f0056)) (q (w 0x4b441e84b5069a 0x2c74e8a1507f6 0xde413a8047001a 0x4b612c834f0056) (w 0x16740968349171d 0xb740158653110a 0xcfa096c07f0042 0xde444182430576)))))) (q (q (q (q (q (w 0xca61e7812c8577 0x6d46f882771b89 0x24405882c10412 0x1c544a789650652) (w 0x31e415d83491302 0x9d416e812d08aa 0x841eb82431952 0xd3c015865300fe)) (q (w 0x21b2096c34f064e 0xc9a046c55b011a 0x14ec2ae81c9171e 0xa4c17c8a970116) (w 0x19a422983490186 0x11bc318866f0832 0x23422a847d031e 0xde40968bf1001e))) (q (q (w 0x16b41eb82431952 0x2c442857d0b3a 0xffc12c834f04ea 0xd02045c275008e) (w 0x34cc30c835f026e 0x1582046c00d06be 0x4b60c78047095e 0x2a842af81c90909)) (q (w 0x2c94045812d09ee 0x18c43178581031e 0x2c6938c7e825b 0x824257855e8413) (w 0x11c045803d0cde 0x182c241403d831e 0x13dc5a8866f18fe 0x2c40c780470116)))) (q (q (q (w 0x15042414209807a 0x15842ad81c903fe 0x63c01e80b10412 0xf6023808d0116) (w 0x2adc59586770831 0xf41df83c309e2 0xf6096808b0016 0x4b65ea895112ad)) (q (w 0x21e40ea81250692 0x292c41b866f11ea 0x89c11588a30fee 0x11c046803d045a) (w 0x2360068d2a807b 0xf4104c08b1a49 0x3aa4771865a807b 0xf6006800b007a))) (q (q (w 0x966023867907fd 0x29f201ec275007a 0x9d412c4293805e 0x24bc1c286fe8577) (w 0x39a445288bb10ca 0x3c2f382d50c92 0xd74302866f0cee 0x362410c834906b2)) (q (w 0x22c06084510072 0x8413a80471dde 0xe615d803d00fe 0x19bc33b83f70209) (w 0xd740a48bb7068e 0x34777808b06b2 0xf403f82750016 0xa4c59280390576))))) (q (q (q (q (w 0xe415983448073 0xf403f808b0526 0x257452f8b328073 0xe423f808b0eca) (w 0x1fc0108275008e 0x41601e802b0ca6 0x4142aa84e50bb9 0xe422a808b167a)) (q (w 0xac3298275008e 0x18c46924105807a 0x3b4a0a4c4db0cd2 0xffc32487d518da) (w 0x15543b2895d131e 0x4141a48149167a 0x34b4010865310f6 0x9d4023807f0056))) (q (q (w 0x22c01c845508fe 0x34ec3334039807a 0x30409d8c710b96 0x1a1c1d388390692) (w 0x15542ce876512ba 0xaf454b800b17ce 0x22c01c896f1252 0x11c0158e228183)) (q (w 0x31b2082c03d0116 0x3043b2892f12ba 0x1f5445281050aaa 0x9d4045803912de) (w 0x292433d80468183 0x2c9a060c0c10c92 0x24bc01881331a0e 0x270c2aa84550cde)))) (q (q (q (w 0x2604324871d020a 0xf413a8c83008e 0x304058808b0072 0x2de2082c3490412) (w 0x196c2968d891516 0x1fe445281571072 0xac64180470c92 0x2c401c803d0116)) (q (w 0x19bc018414984ea 0x4140a482751a4a 0xe401e808b0182 0x1fe01e807e8073) (w 0xe4482864911bd 0x22c03f8021007a 0xe401586528073 0xd5c633402b807a))) (q (q (w 0x54c26080408073 0xabc0718479022a 0x13fa01ecbfb010a 0x12c01d811507aa) (w 0xf400782390092 0x3aa4286814d0072 0x72434480b1008a 0x20ea01cc1370056)) (q (w 0x2c772403b8836 0x10616e8be6807b 0x158201cc0390ca5 0xd42022c50d0392) (w 0x11f4079804509f6 0x116795850d1e2a 0x10440408bd300ed 0xc42024c0ab160a))))))) (q (q (q (q (q (q (w 0x17145c1404b8586 0x7240e98ccb098e 0x3c5479585c7058a 0x191c408407f8a1a) (w 0x22e0f3830a8103 0x2a92058c0b90041 0x4ec3c840c1844a 0x271469741058272)) (q (w 0x2bc42ae41499302 0x19e401f41538abe 0x82674188ac82af 0xfa10cc677007d) (w 0x5d43ce42398cf6 0x1d3c57442b382ee 0xb06337803e8577 0xb0e6bd8d7718e9))) (q (q (w 0x1f7a0a2c5b10289 0x2f541d3893d05ca 0x1c4c540879e85f3 0xc2e4f187890e66) (w 0x3c63e680f10f79 0x2ee2188ce231209 0x329c019803701f6 0x30fa07dc23f01f2)) (q (w 0x3502193c213017e 0x7d470f432983de 0xd460f989b6869f 0x14e21bcca371299) (w 0x33640b68eaf010a 0x5b62a0855f16d2 0xf3e6908ab309e5 0x397429989cd1565)))) (q (q (q (w 0x33e067855e87ab 0x74c71b825d06a9 0x5dc36f425d83fa 0xf5e32b820286ab) (w 0x88202bc0570ac1 0x27f21fbc0a50b4a 0x4d462c43238646 0x1a5c03a8d2687ff)) (q (w 0x1694718441987b6 0x109e11f8bde8837 0x2bbc2d284470b25 0x99c12d85988857) (w 0x2bbc73d822084cf 0x312c1ec442d8b4a 0x9061208a35047e 0x367c66d8307046d))) (q (q (w 0x113635883988873 0x1a2c38d864f1919 0x120e61f802088df 0x1572249c2ff1b3d) (w 0xccc23744af8a82 0x32a401f4333874a 0x5dc0ba820e88df 0x2e1c6a08c32841f)) (q (w 0x1fcc3148e130392 0x19f463944c99db6 0x1f7404b88d88997 0x13fe23d844e89e7) (w 0x12a299c67b1775 0x18c4334404b89f6 0x13ec2b18ce119b2 0xe7e0e4839f141e))))) (q (q (q (q (w 0x12c0e7807f01e5 0xe7c0e78c1509f6 0x3cac78a85c70392 0x3ce4161404b8a1a) (w 0x13ec2b0407f814a 0x14342468f2b0392 0xd6c50741cf9e2a 0x1eea025c04b039e)) (q (w 0x1f8a0e7c7bf03aa 0x73e0e781e503ae 0xdb21adcc1b1269 0xdba1cfc171070a) (w 0xe140be4539870a 0x14ee79f885082fb 0xc3a21ac43511a9 0xc1c01f430f8c0a))) (q (q (w 0x1606319803e860f 0xfa2c9c621007d 0x181411745698ad2 0x166630d803e845f) (w 0xfa2d6c61d007d 0x185c01f45b18c3e 0x1726317803e8b8f 0xfa250c4a1007d)) (q (w 0x181425344a38946 0x12a630284a8894f 0xfa2e5c6050d05 0xc3401f45e78c62) (w 0x17b63028abe861b 0xfa2ffcb0b007d 0x97c01f460b8d92 0x185e3028bb884bf)))) (q (q (q (w 0x2eda1fec3fd007d 0x181463046198c0a 0x104e30284128c37 0x349230ec6051775) (w 0x1814496461f8c0a 0x18a63028e508c43 0xfa317c6051941 0x181407546319d2e)) (q (w 0x9a6302826881d7 0x1b2319c635007d 0x28a401f406d8c0a 0x2be057803e8c6b) (w 0xfa0a1c6050285 0x6bc01f428f851e 0xc5e18b803e835f 0x3ea046c6050119))) (q (q (w 0x351401f40fb8c0a 0x10e621c803e8c7b 0x132a327ce85007d 0x1fc01f44cb8c0a) (w 0x12e025803e80ff 0x48a01fccf7007d 0x261c4544123928a 0xc242ed830c8c0b)) (q (w 0x23e413b8cfe8613 0xc3a329c89d11f6 0x168a184cbe10612 0x7140e080b502ea) (w 0x100c204430f8392 0x197626d866a8813 0x59c29183871d1d 0xbac1738012870f)))))) (q (q (q (q (q (w 0x19be5f487a885cf 0x6ba08cc1190351 0x1a3a33bc0af0ad6 0x4744fe46798f5e) (w 0x19d633a82868cf7 0x1a0e4868e571041 0x8c411f86530041 0xa9615285f48ca7)) (q (w 0x36fc2fac1e70991 0xf2421880fe8d0f 0xabe15783988d13 0x1cfa01fc4fb007d) (w 0x31dc2ae468f8132 0x184630888208d33 0x1a6e40581e3113d 0x23fa34ec27f1c51))) (q (q (w 0x3ca34fc82102ce 0x190c7b146a38c8e 0x13240f3862a8d4b 0x1f740f088208c57) (w 0x376416e8a4083c3 0x98613081268d4f 0x2e405f8d6710b9 0x1ab6144822e8173)) (q (w 0x1abe00b81e910b9 0x1ace4548c311039 0x297a35ac57b19a9 0xcbc16146b78e8e) (w 0xbb41748b9b1692 0xbb6139890c85d3 0xd741ac8da71589 0x109c7aa432f8d6a)))) (q (q (q (w 0x9d451b849919be 0x8ba24cc0c5047e 0x2fc24c8ca70cfe 0x2f6414d46b5847e) (w 0x1ab407d429b971a 0x8424c86b5047e 0x12666c7886281f7 0x89c11c864710a9)) (q (w 0x30f2356c22b045a 0xb5416d8603091a 0x15f41158227045a 0x180e16e89190afe) (w 0x8ac113822d0a61 0xe1437f89148a63 0x8e443c82191146 0xd2442a8647084a))) (q (q (w 0x8430185311496 0x15f42bd8583135e 0x8ac11388b910be 0x19244714425845a) (w 0x8b421285319b96 0x4ca212c22b044e 0x136c2fa82d5104e 0x244c2f6835f19da)) (q (w 0x18fc322892118ca 0x240c2bf857d078e 0x8ac1138879084a 0x180e34088f5045a) (w 0x180c1a4863f18c9 0x37ac18a46038472 0x1c744e1855509b6 0xbbc3e981e917ae))))) (q (q (q (q (w 0x17ec69e845505aa 0x1094481857f0afa 0x8b4115822710f2 0x1fda18ac6031146) (w 0x1c741af89c31702 0x292c26d83490742 0x15f41e389bd0bda 0x21e41c284251206)) (q (w 0x17b6116822b044e 0x9dc4458b6f102d 0x245428d8d290806 0x55c10c88f51eae) (w 0xe1421289030bda 0x8b4115822710f2 0x11fc06f80db119e 0x34f422a82d505ea))) (q (q (w 0xe642bf857d0bf6 0x8ac11386031146 0x36e18a8021045a 0x36e06d85d90581) (w 0x14c218ac5d90431 0x26bc115822d044e 0x1262298c57d0af6 0x205c61e8d41170e)) (q (w 0x7240f181e9029a 0x245429880211502 0x228c33a8879062a 0x15c41e383c50782) (w 0x8ac11682271172 0x36c48c84251206 0x53616280db8d5a 0x2ac113c75910b9)))) (q (q (q (w 0x1a04254422b933a 0x127452b422d8472 0x283a162c0db0786 0xc56083813d0056) (w 0x129425e8bf7141d 0x55a1e0c1071876 0xc5618a83c113da 0x39041e0c1711455)) (q (w 0x255a1e2c7cd0f8a 0xac4a643c18782 0xee21e3c107027a 0x41c1e38137090e) (w 0x2b8c25083c88773 0x2a2c149812b045e 0x4ae06d802f0b36 0x12a41e1846f1e0d))) (q (q (w 0x84c017812b094a 0x302408383b90b36 0x36c29b81528257 0xa4c11584528527) (w 0x7240058415008a 0x1f456881a28527 0x724005822b133a 0x1cc0d1422b8096)) (q (w 0x157411543b980d2 0x129425484bf0392 0x8ae1498c3b195e 0x343c19d866b1299) (w 0x16d451b82d30c4a 0x129425e83bf1876 0x4ac0378075020e 0x204c13b8ed680df))))))))) (q (q (q (q (q (q (q (q (w 0x289428788f9113a 0x7640b186cb13ba 0xdf432f83c48527 0xa4c1dc81a903ee) (w 0x1a4039806f0042 0x125408e8401082e 0x32bc18a82cf0456 0x4ac11684a5097e)) (q (w 0x4309406f820e 0xfbc18d824b04e2 0x197c16d8de30bbe 0x21244538b190f8a) (w 0x84023889d1142 0x9dc1f740739872 0xb0449b42718042 0x30e4010827118da))) (q (q (w 0xdba149c94f0e2a 0x1f3413b8171062e 0x1b2c4ee82930fae 0x1cc61c80211c82) (w 0x1ce10c8b19032a 0x37dc1af85c50589 0x2c32180930582 0x1b2c4ee8c390042)) (q (w 0x12f4039821903b2 0x8b4023806f094a 0x41c167822b0952 0x2c6408e83150256) (w 0x191c0ab812b00de 0x2e083822d008e 0x13f410c8a8307dd 0x962037c0470c86)))) (q (q (q (w 0x3de2039c107045a 0x8e4023409383ee 0x1d4416082728257 0x74c47f8a0d1316) (w 0x36c25e849517ee 0x11f40fe85628457 0x2fdc7b1822a84e7 0x9cc3218239097a)) (q (w 0x12a4252812b1876 0x75c27e412b995e 0x30540fc818c8457 0x1c545be837d0706) (w 0x19c51b4273929e 0x24401081f90346 0x6d472081d902ba 0x9cc50641a38362))) (q (q (w 0x8b411581a31312 0x32bc61d8a950b8a 0x68e25284bd097e 0x295c2da806f0041) (w 0x3782037c99d077e 0x247c1e0827109c2 0x37cc27e898b0a16 0x1d2426c84e30c86)) (q (w 0x390436586cd144a 0x10e20ecc0470042 0x8fc1688ce50d0a 0x1bc0ec80bd146e) (w 0x1541e584950876 0x2fdc06d899d0956 0xf6c09581a30472 0x129425483bf097a))))) (q (q (q (q (w 0xc5408e80731876 0x2c0838037027a 0x300c1af8aaa80df 0x2c01b813d00de) (w 0x1444657400b820e 0x55a01bc1070ab6 0x30ec25c806f894e 0x309201bc107006e)) (q (w 0x28344fb8a830d3e 0x1ce25482c10c86 0x1ca095c6470941 0x72409584a90472) (w 0x12ec25c855d03de 0x41c116804680e7 0x289c62688fa8257 0xb0425087051152))) (q (q (w 0x20743238715045a 0xd245c783a71262 0x199433485830b3a 0x72425e8073156e) (w 0x12ec25c855d03de 0x19f425440738042 0x18e4039413d8432 0x11ec23a84550042)) (q (w 0x4fa039c0db031e 0x4fe168869d047e 0x1a5c03a8ab706f1 0x68e62d84b9097a) (w 0xbf470a806d0b59 0x8fc13f82d11572 0x316c11681a3146e 0x6e4095813d00e6)))) (q (q (q (w 0x11ec25c84bb0aba 0xdc23a847d031e 0x36c00581070276 0x31409f8a08806f) (w 0x1be03784a480e7 0xefc1e1810f0b69 0x1e40e1807300de 0x31462d805b045a)) (q (w 0x2c09d8037020e 0x270c25b84ac80f3 0x43e38d871d14a2 0x317c25a86b311f5) (w 0x37da09fc3a51bb2 0x1c142ce86430cca 0x4fc3158715021e 0x125425082c10ab2))) (q (q (w 0x8b422a80210256 0x11e425e84b9020e 0x4d401b8d8f0c56 0x191c06d80790016) (w 0x43e083813d0256 0x41c0878a5700dd 0x16543b3410f806e 0x79c020859d0c92)) (q (w 0x2d9c42e878909ca 0xdc0838c091ab6 0x84095800b0276 0x1154087813d80f2) (w 0x15544ff84d8821f 0xefc25e8ab6827f 0x63e0838b63094a 0x68e3f587f51501)))))) (q (q (q (q (q (w 0x13947468e931c3a 0x2a6462841b9896a 0x154452a8a330352 0x1d344fa895d0eb6) (w 0x72416081b909b2 0x32bc0e18069097e 0x113c1e584a9094a 0x47422880f7160a)) (q (w 0x4ac09a8037092a 0x41c11680bb0042 0x1e4005810f111a 0x17043bb8bd68373) (w 0x7241608735121e 0x113c25481c30802 0xb7405d80f7160a 0x8b444f82771212))) (q (q (w 0x241c03c8021020e 0x2c087888d0372 0x7b404741b9806e 0x113c01680e501d2) (w 0x11b400b80b508a2 0x8743c4831f027a 0x43c0dc885d043e 0x4d401b810700f2)) (q (w 0xcfa03cc00b0276 0x7b4082408f8692 0xb5400b819901d2 0xe9c2a28a5f0282) (w 0x257435f875b0aa2 0x112426c874d13ea 0x125408e83cb005a 0x3bac010821d026a)))) (q (q (q (w 0x23c0f3812b09ca 0x4ec6048d5b18aa 0x121a016c1070016 0x2d9c095802d0b36) (w 0x41c005813b1812 0x5c35b84d8805b 0x113c22580b50796 0x8424a811d005a)) (q (w 0x79c09584e51dd6 0x30246ad8c55011e 0xb6083800b0276 0x11fc2aa8061002d) (w 0x79c047802d08aa 0x356c62a802109ca 0x4ec0838eeb1812 0xb603c812b0016))) (q (q (w 0x13bc2728b490bb9 0x21ec2aa84b9097a 0x18606d81e908aa 0x13bc749854d17e9) (w 0x136425b8e1d06e6 0x12941e582c1077e 0x18407b84510952 0x1c5438e89f51386)) (q (w 0x7a411680bb092a 0x1a425f8cc680c3 0x113c2528caf0386 0x39605d80f7160a) (w 0xa1426f8bd713ed 0x191c06d83490582 0x39443d84710972 0x1841d383a506fa))))) (q (q (q (q (w 0x8b406681e905b6 0x2d243ea406181b6 0x12e425e864909fa 0x33606d847f10f6) (w 0x154452a8a3315d5 0x13a426c89f50eb6 0x12f40e483731692 0x70c1e582c1077e)) (q (w 0x11445b184a9094a 0x47406680f7160a 0x4d401b8107092a 0xb405d80790256) (w 0x12a40d740cd8016 0x28d420a856b129a 0x2d2427740e588a6 0x3941e583db027e))) (q (q (w 0x12f42da84550bf2 0x49c03783bf0972 0x16c672805f00e6 0x4740f480610042) (w 0x4ec09a8037092a 0x8b405d80790256 0x334083800b005a 0xf2c09f402d81b6)) (q (w 0xb5402d807280c3 0x257452f83a70042 0x243426c83530e9a 0x12e425e8b4909d2) (w 0x1a5c23f887b0f9e 0x4ac24a811d089e 0x1fcc21d89f100f2 0xb442e822d026a)))) (q (q (q (w 0x41c00580370276 0x2d244c5406f81b6 0x12941df84bd06e6 0x1e4222841516c6) (w 0x4ec083802d10ba 0x3b6a039c0370016 0x1cc227806f08fe 0x27c403c81350796)) (q (w 0x2c083813b005a 0x2cf2037c0370876 0x12e425e898b1692 0x27c4037845110f6) (w 0x4ec0958079005a 0xdc00581070876 0x1d84713400b81b6 0x7ac1aa402d953a))) (q (q (w 0xb6236802c806f 0x1be10c856b0b25 0x27aa039c0db0791 0x36c518407981b6) (w 0x39606d8a70819b 0x2d12074c0db1559 0x36c00a40f781b6 0x4e06d8012802b)) (q (w 0x268a007c0db001d 0x36c4ca410581b6 0x43e06d8bc6820f 0x2bf2095c0db1855) (w 0x36c3d5413d81b6 0x66606d8cd8827f 0x32ea0dcc0db10f5 0x36c73641d981b6))))))) (q (q (q (q (q (q (w 0x74e06d81d283d3 0x36aa10ec0db0a7d 0x36c4e4422b81b6 0x9c606d8ab2845b) (w 0x33d2139c0db1851 0x36c093428581b6 0x5ce06d8172824f 0xc120afc0db02bd)) (q (w 0x36c148429381b6 0xb1606d8dec8523 0x1742182c0db08f1 0x36c094431581b6) (w 0xc5e06d8d7a8253 0x169a18fc0db0901 0x36c164437981b6 0xee606d858e8593))) (q (q (w 0x4821dfc0db0b51 0x36c0b0412181b6 0x8de06d823682c3 0x15a145c0db0515) (w 0x36c161405781b6 0xf0606d862c8587 0x54a12ec0db04b9 0x36c1e7415381b6)) (q (w 0x5b606d816c878b 0x39721e3c0db07a9 0x36c21c43c981b6 0x1fe06d807e879f) (w 0xb9a1eac0db0ad9 0x36c34442e781b6 0xfbe06d869887b7 0xba2130c0db04c1)))) (q (q (q (w 0x44c0d040db81b6 0x68628983a48227 0xba61d783ad0ca9 0x3461d783ad01a1) (w 0x76c3e38161116d 0x724415804b03ae 0x105e16088c4882b 0x2032212c2191179)) (q (w 0x10e60ae81671886 0x22ca222c6491165 0x146c59c44498c86 0x115445b8edb01a2) (w 0xb0c03f828f1c72 0x2e6c67788c506be 0x169405785ff0c6a 0x230a225c157116a))) (q (q (w 0x225a225c44b0892 0xf0411c882b05d2 0x22dc406875519d2 0x170c28d85230efe) (w 0xebc1d883ad0efa 0x22f40ab88b5118a 0x22f443e82770432 0x11b611c88970432)) (q (w 0x22dc40683c11055 0x1ebc068838705d2 0x1c5438b870513ae 0x34dc1a482d50742) (w 0xe14236823f079e 0x231411c8baf112e 0x86445e8157116a 0x34428d854e8743))))) (q (q (q (q (w 0x22dc30580e488db 0x115422488c308da 0x55c45a88c50742 0xe86160844b09b6) (w 0xe84222c4451175 0x117c2fa84b08743 0x22fc1d683ab116e 0x772224c7eb0742)) (q (w 0x18f4048882b082a 0xebc1d68713187e 0x8e444b8157116a 0x9fc00944158056) (w 0x6bc20a80bd146e 0x105611f8157167e 0x166426c82610cb9 0x367c3a4811d060e))) (q (q (w 0x170c6d3877b18b2 0x2f451b826f04fe 0xebc1d883ad0756 0x1f1a130c6491176) (w 0x2dc41581dd03ae 0x1c4c61f863d0122 0x86445e841504c2 0x22d41d783ad047e)) (q (w 0xac11c889702ae 0x98645986491176 0x142f985cf082d 0x1ee44fd878b057e) (w 0xeb413b85c30f02 0xedc1d983b50762 0x22fc16e8239112e 0x98443e84250742)))) (q (q (q (w 0x22cc32188c30c92 0x2bb420b42619162 0x22fc1d883ad117a 0x1d4c53182190742) (w 0x23141378538857f 0x1aa40b882c1146e 0x1cf46eb887d0eae 0x55c45a82e90ea6)) (q (w 0xeac1308239112e 0x6f21d8c445075a 0x22cc22481eb026a 0x143c72b815d101a) (w 0x22dc4a3873b144a 0x225c1d783ad0756 0x9840ab88b50472 0xec441583a1117e))) (q (q (w 0x55c21c88b4837b 0xec44158239112e 0xafc28741bd837a 0x22d41d783ad037a) (w 0x1464341bd82ae 0x190c09187c7152e 0x22cc1aa8acb0c92 0x7046a0813b0e26)) (q (w 0xedc1d983b503de 0x28843c5874113f6 0x143c0b3880d02ba 0x2894174882b075e) (w 0x6f404884430e76 0xeac1d088bf04c2 0x225c0ab88b5075a 0x34420b41238472)))))) (q (q (q (q (q (w 0x55c45a8123116e 0x244221873b144a 0xeb41d58261037a 0x34432388b281a3) (w 0x2740b781b281a3 0x48e05681c6813b 0x14020b7cae50361 0x25c427641bd8bce)) (q (w 0x5be0b8816e84c3 0x4400683011991 0x1f0215fc13902ea 0xb0449e42e983be) (w 0xeae3dc8d728743 0x11a188c31111c9 0x1d0460543ad8c86 0xec66da8e0e875f))) (q (q (w 0x55a1d9c9fd0041 0x94417143b5829e 0x257435483a50746 0xb8e27c827284a3) (w 0xede46a8cc11261 0x22a4184866f1279 0xbfc1868eb30936 0x23ec008800d1406)) (q (w 0x126c3594309876a 0xc241868eb309b6 0x3447489891406 0x72409788fb0022) (w 0x3a244c1881d180e 0xc261da83511212 0xc240848a031311 0x8fc31e4109825e)))) (q (q (q (w 0x7b60f68e1e8613 0x105628d89c717a9 0x2a5c48484b517d5 0x350418081ef0392) (w 0x105e08483b511f6 0x1ebc10c83871261 0x1c5438b87550e0a 0x59c0ef82e912f2)) (q (w 0xd241c28417103a 0xb0412f8309127a 0x23ec08487fd0c8e 0x4e464188e9076a) (w 0x42412388a88213 0xb8c0a9410991d2 0x157c09e898882a7 0xd4c0928b7e848f))) (q (q (w 0x24f449d88e9070a 0x754123854103d2 0x20f411c834d1152 0x91e1f783b50212) (w 0xeda171c1611311 0x262410e821908aa 0x2d84367873d11f6 0xd3417187d9012e)) (q (w 0xed412388d50472 0x25e3fe8109107a 0x1420a9c15307dd 0x5441a1822b09f2) (w 0x444186800d02aa 0xd7c4c4400d8262 0x23a2006c097001a 0x20f41c28b7f024a))))) (q (q (q (q (w 0x22a41a683a10212 0x42441e83b50472 0x340fc87fd0392 0xe141d040518692) (w 0x846cf8c82812f 0x22a41a6809707da 0x724084883d076a 0x14400681fb0fb2)) (q (w 0x82006c239061a 0x25e1a480519b3e 0x54a006c14f0019 0x65c1d0415183f2) (w 0x4241da88fb0096 0x53c474800d103a 0x54e0ed8c94801b 0x282a0aac0d10d41))) (q (q (w 0x344395424781a2 0xba606883ba85c7 0x1e621a9c0d10d29 0x3445da43b581a2) (w 0xeee0688c1c876f 0x382a20bc0d10dfd 0x344540442581a2 0x110e0688e728873)) (q (w 0x10a0b4c0d102d1 0x344195404381a2 0xcae10c893081a3 0x11a222c0bd0f11) (w 0xa34023436786ce 0x58e0d68162851b 0xf22022c1ad0089 0x1c1b343d587aa)))) (q (q (q (w 0x22bc74c88a6800f 0xfb43eb43679152 0x1a042ed44499076 0x190478a444b82ae) (w 0xfb4419446d933a 0x1b417e43ed8f9e 0x11d630f815680db 0x143478a828b1e55)) (q (w 0x1924023428b8392 0x243c0ed884288f3 0xab611f82ac88fb 0x120672f85850bed) (w 0x156202bc0570abd 0xf1224cc18502ee 0x8ac40143c583e6 0x126e15a81d51ea2))) (q (q (w 0x127611f82ef1a6d 0x123424e849b0041 0x8642c188430472 0x77426988ee8937) (w 0x1f7c21981d710d2 0x22bc10c85050936 0x210c11c8e3d1202 0x5943f441dd91b6)) (q (w 0xea0b2c8991052 0x23201dccf1196e 0x23610c802f0cfe 0x8f404682890bb5) (w 0x101413c408d8432 0x242411587fc84f3 0x17bc31d81db03aa 0xd477541d5907a)))))))) (q (q (q (q (q (q (w 0xa260ed8828806b 0x34bc18d83e900f5 0x1c543ad83a5074e 0xc8e1918c5880f7) (w 0x50a14cc2f30531 0x118c39f42f39ac2 0xa26144889e880b 0xb12219c2730ab9)) (q (w 0x98e16882d304c6 0x38c073826500a5 0x9960f287c481cf 0x1ba049c1150125) (w 0x2dc01041158bce 0xbbe177802085a7 0x1e7a041c5270105 0x4be0e0812f1b1e))) (q (q (w 0x4bc0bb81750f3d 0x3c740f1881b195a 0x7242a58f191e62 0x78e64a8000825f) (w 0xe9213ec27d0041 0x1ec4099449b8702 0x78e0d681e2893b 0x12863da8e351735)) (q (w 0x1ac42ff84c11c85 0x105a042c0851c72 0xa9c01044a78692 0x12ae4b188f08953) (w 0x243a134c2691d69 0x14aa255c4ab184a 0x329a256c8f90bfa 0x98c62c400f801e)))) (q (q (q (w 0xffe1af83fe8963 0x135225ac35f19b5 0x135c35544b98c92 0xb5c12844bb89a2) (w 0x8fc19184b0897b 0x24432b84f28963 0x100c1e5886889a7 0xf2e117893501f2)) (q (w 0x5f6338817d1285 0x10ec11f84d30796 0x10245a743cb82e2 0x22b40b889351506) (w 0x2894548817d0042 0x28c2a186cb13ba 0x3d8c45683cb0042 0x6b431f88ff121a))) (q (q (w 0xf2e0b88a0c82fb 0x24d417684d31c65 0x8fc10c83ad0876 0xbb60be82c10796) (w 0x229a204c17d0581 0x3b52269c89f15ae 0x266c48389350bfa 0x289410c82b509a6)) (q (w 0x10241e581b30d96 0x6b417680210146 0x6ce0be843b0b06 0x6b40d986a501e5) (w 0x8dc68e82108367 0x4744fe8323061a 0x8fc00c80a1036a 0xdb407a8b7e8033))))) (q (q (q (q (w 0x9e400c83bb06a6 0x91c21287210416 0x1c143dc89c309d6 0xe8c38a871d129e) (w 0xf3c10c834911f2 0x23fc47988570b06 0x14a4292889d070a 0x5a41b740199202)) (q (w 0x1c141bb8a770046 0x307c38a894f12ca 0x1d9427582471b02 0x29e416c82d704a2) (w 0x28c10c88f904ee 0x149429480190042 0xb0448083850ca2 0x227447988570876))) (q (q (w 0x6cc4788f2111fe 0x29ba00cc1ad02fa 0xe140968023823a 0x6b41e781dd0692) (w 0x3d621d82c102e2 0x844cd83ad1269 0x8642c18a0d01ea 0x9ca07ac0190c3a)) (q (w 0x157c2b0854117f2 0x724236804b091a 0x6b430e821901ea 0x124a00ccdf30032) (w 0x2774096839f0692 0xe1401189570d96 0x3d6010802382e2 0x3862096c61d0581)))) (q (q (q (w 0x694328417d84ba 0x641ca41a591b6 0x77601189f68367 0x54c0b7817d1315) (w 0x31f427e89f7070a 0x774010897d04ee 0x6cc10c8a0d008e 0x4b66f9861d025a)) (q (w 0xa5476482910499 0xa44063416f835a 0x7240ed82191316 0x6b4236804508fe) (w 0x64096816f0c3a 0x253c5aa84b08033 0xe9c14087150122 0x1ec2fb404582e2))) (q (q (w 0x344325407b88be 0xe041bf807b05c2 0x1464528871516fa 0x2e9c58886cf129e) (w 0x117c0b8858312ae 0x4b62588020818f 0x236a0b7c2c1121d 0x474258417d8582)) (q (w 0xb044a141b38122 0x8de069898083bb 0x936234859f0081 0x2a0a0eec38503b9) (w 0xdbc048811d0962 0x253c382899112ae 0x5c40ee8b7d0e2a 0x8644c48a0d075a)))))) (q (q (q (q (q (w 0x666f9861d0032 0x7762ba85770be5 0x1a42061c0c30889 0x190c4c584fd0456) (w 0x76c0d6804b01e6 0xc9408941d783ae 0xb9c038807d059e 0xb4461f8a370962)) (q (w 0x18740eb4113847e 0x2dc08940198032 0x115c2948552816f 0x1ee3c5807a8227) (w 0x1ea0ebc2690041 0x364203dc7150936 0x9a4046821300e2 0x3e607c8020811b))) (q (q (w 0x76e51b8075187d 0x8ae11f83b11555 0x6600c861d02ad 0x8161028cff10d5) (w 0x7240a88c47039d 0x97628e8f4682a3 0x820b6c1fb02d9 0x644a6403d807a)) (q (w 0x15e42bb868a8033 0x1f7c71e87a284d3 0x29a213cc90f11b6 0x2f645778b9b01b6) (w 0x36e2d2822107ee 0x29542ac89d5028d 0x1fe0a2807e852b 0x1c5c52a85590cf1)))) (q (q (q (w 0xd2419686150356 0x5162c082a10cce 0x2e4c15382950041 0x8040a2844d0586) (w 0xb546ba80f7014a 0xf0c4a985cd15de 0x1694160821910ea 0x155a07bc07f09b6)) (q (w 0x171c5c641458b02 0x51416183630f6a 0x1fc26d827901ee 0x16940d680a5175e) (w 0x3de00c82c10432 0x16945a485c70441 0x51600c85db01ee 0x227444c80d7114d))) (q (q (w 0x257416a8bd70f8a 0x259c0398765085e 0x51426d8bf904f2 0x3dc22a89d10882) (w 0x176c10c81ad0582 0x2bc16140d78032 0x642ed80a50532 0xbc419740f781ae)) (q (w 0x15642838146828b 0x78c214422194aa 0x6a40ae80831622 0xae401082b50442) (w 0x33b453682b70482 0x136c02382c1028a 0x130427a84c50cce 0xa1424585e70bfe))))) (w 0x86406b80f708aa 0x640d685a50bb6 0x329402140838b06 0x4393f6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5829734127279257632800),(1,2312459644815663473041492838440974),(2,36271648864107700828045351),(3,9298194960921280340000),(4,136901748482199),(5,14161666199),(6,131956496031856),(7,69823804938906642385535142),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(12,16644522015),(13,932341340871843987),(14,1085494515131949201),(16,1425454),(17,69821923006170618342408223),(18,1139547611097399374),(20,1121523315909451977),(21,16711803015),(22,309519165923789312967666040849),(24,623994323983120713867791294496),(26,512560072930688757814973808778),(27,788217356501590155),(28,123159194951713),(29,326709956585003488761982289980815722135566),(30,1053956124741525550),(31,1121520014421336178),(32,34155991763778153507840032),(33,130869909538296972857040910),(34,571981192012026991612489105439),(35,1523798),(36,936862535705043083),(37,86871888511009),(39,1040455770481967239),(40,127005942497326),(43,1013424279260496014),(44,15975555934168010719246),(45,1058459723630895255),(46,126457729998987),(47,1085463729074856075),(48,492729455333725819393146093590),(49,11806479219253095694365),(54,72542412162906523291484275),(55,1099004767009914994),(57,14228750536),(60,139103322218696),(61,68457675951880885720917219554778955808),(63,9187564043225643221106),(64,10469924892),(65,596756922666759280339043221535),(66,616566985867926131068355354738),(68,896306371543924372040243961903),(69,5866762756401517568028),(70,5030631863957386383558136086806643),(71,11946737721),(73,66498779098929819039178891),(75,127005538852910),(78,10551947481160811274251),(82,1121528813870252205),(84,72544219934816898037104779),(87,1121528813870030962),(88,87420772114478),(91,4746655838121414866961046265110673),(92,8264929562377642434593),(96,131953543487632),(97,8855369496720516964464),(99,21101768088864359408823741430206935957172901896214),(102,68009899709672679297040544),(103,1085491219214500000),(104,15052993577442018517068),(105,50180425894265383641185104880162127906),(106,7637758287067730985106),(109,9187564043226314293392),(114,132506252378321),(115,515043508537341656271311437958),(116,136904298930380),(117,837770697506103411),(119,842268249483878547),(120,539789010548616072404778049552),(121,704545),(122,69820078178623266998190111),(124,127008761233454),(125,1040434328931033134),(126,4427745561524495343667),(127,544757696257681158551681302668),(128,9187564043226247192749),(130,76171514199766512648708300),(131,1139547610023592096),(132,131952066846832),(134,9187564045425672847533),(135,136903761952921),(137,12987070831176561827872),(138,9187514493733734596722),(140,66498779238556251163148428),(143,9298167939323516395550),(144,9187564045425673248975),(145,716157013214765191),(147,810744151738220686),(148,8633913994994620162220),(149,1013428677374443677),(150,127003660501038),(151,128649974784033),(153,12987070831177367224352),(158,1121520016837714127),(159,98968060395688),(161,9298280537012527595635),(163,5111746643766496111482519551737903),(164,34155733468823775514845216),(166,139103321661585),(167,16107069552),(168,8302025738897377697825),(169,4612122917624860860447),(170,1841990940500246534),(171,1794162),(172,1139543211977072800),(175,1013430876665798801),(176,1121520013012082833),(177,981886983817388059),(178,708163969013848118374596821039),(180,14351832620417824284678),(181,9187518979737753108618),(182,76473413581746696365514897),(183,123153624744032),(185,1139534415279677585),(190,113258020094030),(198,4462669911486872350414054800654482),(199,9187559539076394279063),(201,623988277582909994478114914452),(203,5829734127279257419805),(204,123709286916241),(205,1117015862554853409),(206,9150310227519171952656),(207,9187491977384999256209),(208,96722920717973624549802014),(209,3083235778920977693735357608362008),(210,623987673857604203093976121376),(211,1080987069696835665),(215,1121520566660407410),(217,127005337247759),(219,9335137988668561154249),(220,132505379938511),(221,85222285762590),(222,75264672184532410771374194),(223,1360130521329647633),(229,136903694655654),(230,136901748523174),(231,86871620321313),(232,14508844018487257410486289),(233,123709823328401),(234,131951999451169),(235,74962256293718160636272686),(236,1085495068646342832),(237,70730683757550851216162958),(238,202317723639856),(240,1116978479159509025),(241,4612122917624860639263),(244,9187491980133442781341),(246,788217356501598353),(258,1360219032015683619),(260,41210814413745933865844880046157168666),(261,194621209362531),(262,91819019944070),(263,770202957992124550),(264,98416089710726),(265,124804368777350),(266,4564076983260720467581598351704078),(267,9335174032310597722319),(268,1925234),(269,14905419600110310195234),(270,1121520016233332893),(271,95117554827398),(272,23021427558810024340741826355375743807255386382368),(273,1657386792527716369),(275,8264852994036614610977),(276,1058442131310518414),(277,69822329100298802758205555),(278,98967590625448),(279,15705333875),(281,1324114368224616454),(283,3568530311641554690154813519129202372821401632),(284,1532018),(290,1035923583082487942),(291,1747451636638908488),(292,8633913992795529773222),(294,34155733468820476375932960),(296,1072090532096617398152219410464),(297,9298212941231439978587),(298,1925207),(299,127005942267950),(300,1794234),(302,3579078218551633723421),(303,101165741269106),(304,5111761497232397998807281349951518),(305,833264898855452814),(306,837748699420696601),(307,127006882013353),(308,208915598712892),(309,128103306305670),(310,309519165923762285324668370958),(312,123709890977992),(313,123709890822301),(314,13893066887),(317,10994736881380184383498),(318,102815948431406),(320,2066251526631850197006),(323,2072762),(324,1008908581716049953),(325,932341340737601569),(326,103915124400214),(327,9187564043226246914162),(328,132506251927705),(329,6973711529761297465501),(331,932332544376094855),(333,76171514199764864320782451),(334,12322933991431280402446),(335,5111761502069281994995005567393822),(336,136904768463029),(337,37783101309053011130318877),(338,61146921975065661993044060364001869858),(340,136904701452441),(341,579418808948415062281202778248),(342,1121528813870031023),(343,1135011022429913265),(345,9150301219222755262584),(346,343043510197258061073494111458076421120032),(349,2535566147433517388745280015540250),(351,927837191421534355),(352,2072690),(353,9187564043223227007144),(354,98967926169768),(356,1085495068377948360),(358,792727004046802990),(359,86871620378763),(361,113809185431598),(368,15089945614031377539106),(369,1837523629186318408),(371,810745251450986635),(372,1769969634775760968),(375,132503030603822),(377,9298280537012527349875),(379,842260551895662620),(380,96723363809126562956509216),(381,12147957907),(384,87421711704209),(386,116562259992721),(387,12148170866),(388,1040427731861528690),(389,41875550224929795667250472380984057888),(390,12013690994),(391,8265073677565986758689),(392,1035951069798907993),(394,1121520016166199441),(395,98967590600871),(396,37782879876059936313393181),(399,75263639076759851607670918),(402,12685058214),(403,579424551788798115483334361226),(404,123705729720467),(405,131949046661226),(407,1121523314634203308),(408,12986944724889504055321),(409,37783396483989134968750112),(421,2031851),(422,8855419042361449373723),(423,1013406134097363089),(424,123705729695897),(426,788217906391654539),(429,5030616975427359413593165428686865),(434,1116980128561315974),(435,5111761502068100979982040536834080),(436,9298244509318241820880),(441,1035942277397676171),(444,616566985831266862540575596744),(451,940939013525403961419945697309),(452,1035923582545551507),(455,34156139337725794039750688),(458,16644685902),(459,1013430875927601309),(461,11585361481450796834863),(462,579425459774628589491826786438),(464,131949717766256),(468,5111761502069281994993905250549816),(469,15237492543926395592746),(470,1523833),(471,1069686582993754852333218693134),(473,127005539614766),(474,36272091640008665385730100),(475,55497419007053436558229603100800909382),(476,623989789920897730672067838097),(478,123159866613912),(479,1121523865665241272),(480,1013424278790725789),(482,1085491219952558233),(483,1121528813467689120),(484,1121528813467697312),(486,14698274951),(487,1085494516138762354),(488,579425459663898567308504809606),(490,1121528813467205789),(491,596754805238559823592804253838),(493,4462655062553777987662172801679512),(494,1013431425616298014),(497,57491484122092335728539755907505143818),(501,1013423729169129617),(502,554644895482819812788290191386),(503,1013428677307007133),(504,93469629595694),(505,70428415427167397363171462),(506,69520577260728968090386566),(508,136903225057464),(509,123155906756641),(510,132505044328562),(511,1121523312553615513),(514,2292177231887023076820097089806350),(515,136904298455193),(517,846779545692643475),(518,75264524637605818181296335),(519,1058460275534569670),(521,623997044287575753677247668339),(522,37782510941179011878289440),(523,2312459644814519774913871722438690),(524,579425459663898580503449682054),(525,76171514199766513923522731),(529,37783211944481457986469920),(531,1040434330005061779),(532,8043465012764586795031),(533,75264524642109966758838415),(534,9187564043226314449072),(535,1121528813870227632),(537,1013428676837245085),(538,8855364976076176875535),(539,13577366650333239574575),(540,309519165923802827065821356064),(542,9187491972433573019681),(545,14942074387581001416719),(548,579403696268572454282546380826),(549,219),(557,13825368142),(566,1085454381278830623),(567,1058472919313989746),(569,911200040096166688525549699102),(570,1884379),(571,9298244509316563935374),(572,1523815),(574,1135030262003892257),(576,34155954793723862473629710),(577,8633913987295756763182),(578,9298194960923160199200),(579,1035908187906162775),(580,37782916774041237999403034),(588,1134994527674785853),(590,37782510941183409924800544),(591,720663362091032723),(592,616566985868155836641396039832),(593,117112149532786),(595,3752528059347045175863702117015586),(596,1121528812326428718),(597,41875225666774143691723367617107591199),(598,5111746641948974820441273131073567),(599,1139534415279685789),(602,1121523312620855449),(603,871585958027008451779867836448),(604,1035951070201438241),(605,29319661219454985995214862),(606,8782565638935489725665730525216800),(609,1008908581313396769),(612,123155503128600),(613,1040451923734741107),(618,1035951070201561121),(623,1116994972370288697),(627,41875550200192758055287337251053502480),(628,1117015863091470423),(631,136354475475033),(638,16644177936),(639,1085491219147604110),(641,2535581007247017824929279593553934),(642,9298212975317508284491),(643,616566985867709923647262523424),(646,123155906789409),(649,1080950781651591198),(661,29319845736439718850330655),(662,87421711687815),(665,2031803),(666,8855364983772758269967),(669,62265066808017147323080719),(670,9187519003930163273897),(673,86441553765684210439553055),(676,9298172442926029996188),(684,138550948626493),(691,1058442130840871051),(692,129208120270962),(693,15705358563),(695,136355079839911),(697,981871590654828571),(708,4612172457768638611488),(710,71032915230467807507587206),(713,1099002567986659442),(715,1085491219147350155),(716,134705409581170),(720,11677868081),(721,123155772473377),(728,15235178610),(729,8855274878243026100282),(731,74962256293718157952106630),(732,8264938578374802260001),(734,827043686533867342118183862342),(738,136905574064281),(739,16443531378),(740,139104933027954),(741,1135035763589070963),(749,1523827),(752,927827290380279867),(753,8634004010904221769771),(755,136905641074802),(756,92918464495662),(757,96768164479022),(760,37782510941178462122401809),(766,9298212975316300472413),(767,9187564043225643262066),(768,4169450593402606780464),(770,1080966175620202557),(772,1657386792527724591),(773,9187564043226247241842),(774,136904701059207),(776,1139547055636545569),(779,1040433779175383155),(780,837760800223543411),(781,69520097600345405832421491),(782,2031731),(783,1884275),(784,16644882547),(788,126457662562382),(789,123155772538913),(791,136353267212366),(792,6789122482487205904498),(793,1017930627868434546),(795,8892118861434395500689),(798,91270136619122),(805,1837534626316075094),(807,8671010159418250674290),(808,4612231007314788188192),(809,747788327911663241658797187162),(812,55616380669045303061651592),(813,113810125045895),(826,253),(827,9187564044875044659314),(829,127005539819543),(833,856729468851143229779579912251),(835,8264952087524081336353),(839,264946674421302480245042307089),(843,1035941727305842822),(845,1008908581581832225),(846,932341891634405515),(847,9150566931048664883227),(849,942113),(851,4169450606596746240032),(855,8264798949741574537249),(856,1121528813870096557),(862,3449113),(873,3547423),(877,1765477032278147158),(879,788217906391629963),(884,3219755),(887,4169216388078565064718),(889,3481903),(898,3383611),(899,2580783),(914,3219811),(915,37782916796570231252451357),(919,3219787),(920,262473514573395310948597170186),(922,9298240005718076661856),(926,3481935),(927,264946674421302480245042307086),(945,123709354016928),(947,1035908187906162790),(950,1121528812259319953),(955,2974017),(964,1080944184179867760),(975,1053922586415644778),(980,11585118278274758623261),(983,3416445),(986,1121530463808970936),(988,3383659),(993,114363102478351),(1010,684627416971264024),(1027,4169450593402606714912),(1058,2974049),(1061,837749804301860922),(1064,927821796849270862),(1066,98967590600790),(1068,981864992377716826),(1070,1008886590141939808),(1082,9298244509318241714380),(1084,1135006073687965820),(1091,1945599024791339022),(1095,9298244509318241714379),(1098,1121523315305160857),(1101,1008908579233275962),(1189,72543814313632103021019278),(1190,2031846),(1191,3383583),(1198,3547457),(1199,1711436585662906427),(1202,3383599),(1203,1585320401054597151),(1204,2535581004225145997741678519263246),(1209,594245071879327059109264850984),(1210,1035925782508257414),(1213,86441406191725022686732313),(1214,136355146186839),(1215,309519165923712734181814820878),(1216,1441214006924009504),(1220,16644964464),(1221,16644833376),(1223,126456320155706),(1224,10551947470165694996494),(1225,932341339932188702),(1228,11142315338119512449038),(1229,2312459644815663563120083462258719),(1230,123155906691105),(1231,1013406134097330321),(1234,109962371203209),(1235,14508844018487257410519054),(1236,2213875027614258954266),(1238,14508844000472858901004302),(1239,127558852821167),(1240,2213825479221526577166),(1241,96218610016398),(1242,1085491219751624864),(1243,87971601793177),(1244,932341340871843994),(1245,80273610948694),(1249,3514721),(1253,2213825487468333629454),(1258,3579082729847909646368),(1259,3383643),(1260,132503030833198),(1261,2842939),(1262,3416379),(1265,1134987379708313724),(1266,6862904954082770862138),(1270,10604142622),(1273,11585302958295141015578),(1275,16913465468),(1277,3547439),(1281,136901144289430),(1282,932333094467510411),(1283,932347937941610635),(1286,16644522042),(1287,16644292638),(1291,2892079),(1292,82473171107974),(1293,842260551895662682),(1294,932341340804694166),(1296,3383631),(1305,932332544577454225),(1310,1035930179346415677),(1314,2066251526631850164238),(1315,1950160346631372817),(1318,102816686481555),(1320,3481969),(1321,12987052816778589241376),(1322,1135030266030686301),(1323,1080987070167130256),(1327,1441182670238515217),(1328,2066251534878657216526),(1331,8634058125027579117706),(1332,833263249520951440),(1338,132505110683697),(1339,11142315338119445266446),(1340,2213825487468602064910),(1346,1121523315976560841),(1348,932333094467477639),(1351,2914855805465093472273),(1352,3416427),(1354,1085491220020134095),(1356,131951059410991),(1357,14020088508102268911676),(1365,101164868780166),(1367,34156139337732942140399648),(1370,136903694032953),(1374,8633913992245169840270),(1376,720663361889640587),(1377,123709555318944),(1379,123709823721632),(1380,34155991763780352463994912),(1381,1013397337668722827),(1383,12987016787981636993041),(1391,18136064199188913963876366),(1395,15089999657227509891106),(1397,9298140877039728304144),(1398,13356005721448725102666),(1399,1121528813870252208),(1403,29319698112917294823981070),(1404,596757829582516451991310893232),(1410,114363102093451),(1416,29319698112917294823981078),(1417,132506655146153),(1419,1035925232752582790),(1422,127008761045097),(1423,238056683044896),(1427,15436824666),(1430,1035942277397692616),(1434,8043708243427744768027),(1439,136904701657257),(1443,136905574113449),(1444,1121530463808970968),(1454,1121530461929537689),(1458,8117288055794293702795),(1460,123708816728209),(1462,1292601816491884576),(1468,981886983818403975),(1469,9187564044322335940742),(1470,1441278881935360032),(1475,87971601719431),(1477,13577366650333239771216),(1480,12765709898993713274909),(1481,544757697290793403921059741836),(1482,3579078226248215167005),(1483,14020088509751939129436),(1485,1121528813870317752),(1490,127008761258150),(1493,8486484144393913065499),(1494,34156139337730741036646417),(1503,9187564032779745624237),(1505,12987070831177098764368),(1506,1044962122311344334),(1508,240186967199489069562191888409),(1513,114363102224523),(1515,1441220604195110944),(1517,139104932921525),(1525,37782510941183409924735008),(1529,87971601784974),(1530,616566985867709923647262515232),(1532,9298244509318174679241),(1535,1288112508703596558),(1536,96723363809133159824875552),(1538,12765561280206010277917),(1539,87971601793171),(1542,130567567578587403869487118),(1545,37782510941179011878223904),(1546,16644276252),(1549,37783101309046964621672465),(1552,14020966716625668972576),(1554,4611951757196500664346),(1558,1441184319908610073),(1562,37782510941179011878215697),(1581,788210208669253766),(1583,8265082711149895884847),(1588,2213825487468602114080),(1591,87421308977238),(1592,101166211129482),(1594,1121528813870399654),(1598,32342123247850964247633937),(1601,16108011632),(1602,927828394320977935),(1603,13577312602188029493265),(1605,15436333086),(1607,8855274911783164182555),(1608,12987070831177165439005),(1609,126457662333006),(1612,788217906391597191),(1613,788217906391621767),(1617,8892118868581690892434),(1619,1040455772562309254),(1621,1053944579802652841),(1624,91270203826323),(1627,8855491084563197567006),(1628,1013397337601654926),(1630,29319845682389375690997777),(1633,136355213721630),(1634,788217355763310608),(1639,2957607),(1640,1625855543258439686),(1641,127008760971369),(1646,8892141388779454971934),(1649,12987016787981905813536),(1650,132502896582795),(1651,8892141388778314014750),(1652,9298244509318174744777),(1653,16979836958),(1657,12765628834750780792858),(1662,6973711525362110013470),(1663,1360149213027319846),(1665,1121523315976298665),(1666,8043694749126906568850),(1668,1013423729169260689),(1672,1080981022584717456),(1676,8634085116382599127127),(1678,96768768655499),(1681,129203220398110),(1687,12987016787981637378080),(1688,15436562490),(1690,9298086833846011830353),(1695,309519165923789313519502458912),(1696,87971601817747),(1697,136354878177310),(1699,579425459663898580501503492230),(1703,101165808476307),(1704,720663362090942603),(1705,828758549375107210),(1706,788217356098846858),(1713,128658095644851),(1716,1058472370161983627),(1717,75263491412736369298186390),(1719,15705333939),(1720,1008919576698273825),(1723,124806650757288),(1727,9150566931049000927325),(1735,87421711687819),(1737,12349202567),(1742,2072806),(1746,86869069873182),(1747,136904432885932),(1748,8633760842366491402264),(1750,2213861516815712436238),(1751,10551929462364255281166),(1766,1630414672786972714),(1768,1085495067438088337),(1772,1441214007192444960),(1773,1621361843598065703),(1779,1121520014622720153),(1780,75264635254958283674746912),(1784,5801348568476083368658189708288032),(1785,16644784218),(1786,9150639005135377129515),(1787,6369300612288459218998474782474287),(1788,11585037196439035723823),(1789,711647911733485583),(1790,8855491099955487432747),(1792,708177872841491411418101317646),(1794,7600896314764337471503),(1796,128658296430698),(1799,837770697841623155),(1803,932347937874485393),(1806,1134990677303369817),(1808,16913318012),(1810,9298240005716868702286),(1813,1040455772562309263),(1820,1121528812594897041),(1822,9298140900131283918875),(1830,9298212957725321977899),(1835,12765583798204147130397),(1836,119310837670039),(1843,127008761061545),(1844,15705358442),(1851,1085491220019667089),(1852,1053939631262097546),(1860,87421711761561),(1862,1053965468308422745),(1864,15436316700),(1865,837753100084912186),(1868,37783101309053561758670880),(1869,986376289995858059),(1870,1040432679663845514),(1871,120407261962387),(1873,932332544376094859),(1875,1040432679731060874),(1876,113810192195719),(1877,9298140883638609731611),(1878,8043618171438351753274),(1881,102816350814342),(1883,1058472370162229387),(1889,72541415948638605697663088),(1892,1008919576832491553),(1899,1414162721406165018),(1901,123155504037921),(1902,932333094467453073),(1910,4462655056206179551408873255616652),(1912,1657386792527921199),(1915,37783101309046414865858577),(1916,85772108693537),(1918,1080947483117223969),(1922,8855279415932480438384),(1928,127005002678318),(1929,837755302798901281),(1930,86871888756769),(1932,1053965468711075873),(1935,12802715960087842914330),(1936,1008926173902356513),(1937,15237492540627860709402),(1938,1053928084913078305),(1939,981870490875019297),(1940,720663361889640494),(1941,86871888822305),(1942,4612095886679368613917),(1946,37782879822005744863281169),(1947,32341680530503392922173457),(1949,97022716900882642953830431),(1950,95662813470735),(1952,8855419053355559501905),(1953,109412398870107956041179215),(1956,981870487184031777),(1957,1441214007192518703),(1959,127558852591662),(1961,37783101309053563033591825),(1964,747778050270980265728945807402),(1965,1013428676904345745),(1968,96768432914478),(1970,37782879876059936313434141),(1979,716156463458951214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe140118f3b16f9 0x232c478890f1212 0x6cc57b40d7913e 0x16cc44c40f79622) (w 0x844cd832a828b 0x160c46a893d0046 0x10e410c88d28367 0x233446d80230042)) (q (w 0x3d040a281b308be 0x2b2458e8020828b 0x229c1708f590ad2 0x3d0c610838b04f6) (w 0x1ee43d78b7d013a 0x82c4ae89fb0da6 0x1ba43b2875b0eba 0x1b6c32585530e4a))) (q (q (w 0x2264454851b0002 0x6b44508849115e 0x2762c180190c9a 0x8e01185a11825) (w 0x134425d80f71e79 0x248c43b80c7008e 0x6cc0b8802311b6 0x8e00c864d013a)) (q (w 0xf7c1f48b8b0b79 0x6c204ec72f05d2 0x1344050824702d2 0x27436d83af09c2) (w 0x259c2a981130a4a 0x253c5108a511386 0x1c5438d871d12ba 0x240447d838516fa)))) (q (q (q (w 0x227442b88f31192 0x193406b81450046 0x20c2ed82c10b06 0x6b424240238032) (w 0x8e011861f0582 0x20e0ae819302c5 0x27611489b3024d 0x8a050c4791209)) (q (w 0xd74075402384b2 0x35e2f38b5c818f 0x3ae2af8ac70921 0x2af207bc12f120d) (w 0x26e4062801b006a 0xb616f802c8037 0xf5a01ac89d0f8a 0x249a089c021018a))) (q (q (w 0x4be47b8bab19e6 0x24dc40d87a911f1 0xf1c2a483dc828b 0xda20b4c3d50792) (w 0x10341bc855b0b5e 0x84c2db419388f6 0x6c611a8020835b 0x820d9c23d0041)) (q (w 0xaf406540bf817e 0x82e16580208197 0x82114c2bd05e9 0x2cc0104235847e) (w 0x8f616380208167 0x8205ec0bd0041 0xbac01040c5818a 0x90613f8020847f))))) (q (q (q (q (w 0x29a2122c2bd0489 0x159c0104247857a 0x9ee15e897484f3 0x186a13fcc5b0041) (w 0x326c0104285857a 0xa6666e8020852b 0x82153cca30041 0x331401042b79956)) (q (w 0xb1e68480208573 0x82165cd1d0041 0x287401042d19326 0xb7e6a9802085b3) (w 0x2dea170cd550041 0x267c01042e9857a 0xbb61e8802085d7 0x82178c3f30041))) (q (q (w 0xaf41c442f5935e 0xcae36f80208647 0x82196c3cd0041 0x339401043539d6e) (w 0xdb615e8b1686c7 0x821bbcd030041 0x49c01043798a7a 0x17e02f8020824f)) (q (w 0x82149c2930041 0x13c01043899372 0xe7e15e8e78809f 0x82094c1290041) (w 0x1634010405b80b6 0x35606a8020875f 0x822054c0a90041 0x18dc0104209857a)))) (q (q (q (w 0xc9e19380208763 0xaaa1aac3550041 0xd3c01042ab857a 0xeee2138020869f) (w 0x821e3c3cf0041 0x19ec0104037806e 0xb9e17380208797 0x821e6c69d0041)) (q (w 0x2af401040b98172 0x9261248020879f 0x8215ec2bd057d 0x7b401042bf8612) (w 0x1b6036802083db 0x82145c28b0041 0xffc01042ad855a 0x98e13180208613))) (q (q (w 0x821e8c5b90041 0x12d401043d79932 0x30e061802087bf 0x8204ec09d0041) (w 0x76c01040c7818e 0x8ae115802083b7 0x8200dc01b0041 0x2dc010408d811a)) (q (w 0x860228020816f 0x3a022c5af00e5 0x264240400f9aee 0xfce05c827e87d3) (w 0x12a1fbc49f0b45 0xffe0e484af0d46 0x3a40e78b691e55 0x5821ffc3ff09f6)))))) (q (q (q (q (q (w 0x7a40a841fb83f6 0x4f410e41518392 0xee209ec1ef07de 0x11433641e983ea) (w 0xec2022c10f01ae 0x127c3b343b183e2 0x18aa14ac1eb052a 0x22621d8c5a30762)) (q (w 0x20a21f7c8a90292 0x98441944098046 0x103628d8bf484c3 0x2e6c44a83610585) (w 0x544145410f821e 0x210c1c281a08517 0x2e41fb8eda8343 0x81205cc0b30392))) (q (q (w 0xe2c1524205840e 0x7bc10e42078b9e 0x118c2dd843e854b 0x88e0df82230132) (w 0x47a0f6c17b03d9 0xbe21b0cd3f02ae 0x2b0c248438b8e2a 0x35c0cf43f787f2)) (q (w 0x24dc11187de884b 0x1f7c0f28802884f 0x109627d8424887f 0x11063fe81df1039) (w 0x111606283cf05b1 0x1fa21e9c3d300e5 0xdc14a426584ca 0xa560f783d4806f)))) (q (q (q (w 0x33a226c9d9177d 0x3ca067c48d05de 0x7943fd42ef931e 0x13d42ff44578fae) (w 0x120622a81b9096e 0x84e109820d18e9 0x330a245c0191a85 0x16c09644938032)) (q (w 0x124e4a68493018a 0x124c0ebc22f03ad 0x645074493929a 0xdac2aa889e8937) (w 0x1c5438e87051386 0x6a417f837d074a 0x295c131811b00a2 0x37c101894b0182))) (q (q (w 0xe2416a84ef08aa 0x4d4137806717a6 0x120c1e781db0bd6 0x8d415f812d1e22) (w 0x124c10c849b018a 0x112c2e5436b929a 0x124e30f8218874b 0x121224fc3cd0251)) (q (w 0x12be30f82c102ae 0x278c42e8969002d 0xb4c04880c310b2 0x151c77640c3817a) (w 0xcf403782030bce 0xb9c1f8800b026a 0x1a420882d9055e 0x174195849f00ea))))) (q (q (q (q (w 0x6bc34b82ed0022 0xb0422582190ad6 0x187c25780c50056 0x13d40ad406986d6) (w 0xd7c08b80dd01be 0xb3c162806d060a 0x120c2f5824117a6 0x8d4063812d1e22)) (q (w 0x22bc000889c81bb 0x4fc2d883768003 0xb3c1af8051060e 0x4b478884830482) (w 0x176c03482350432 0x253c1c5411786d6 0xecc1a4811d036a 0x984061830d00a2))) (q (q (w 0x408b809105a6 0xb040ab80470056 0x30e034836b0bb6 0x80c08d82af0351) (w 0x37c52b80c11296 0x76c1c48bd300ce 0xf3c1f885eb0906 0x30c0628309057e)) (q (w 0x176c11a82c10432 0x272034c36b00d2 0xfec11382d305f6 0x712061c039133a) (w 0x37e05c805b80b6 0x1a40e483530186 0x6c02e832a8187 0x106453341178392)))) (q (q (q (w 0x49c1e883cd1ec2 0x17a43518157035e 0x45c2b5899d05a6 0x1a401c80c3129a) (w 0x2741ab83ae8187 0xe44ce83fb05a6 0x143201cc1c901be 0xe40e4899d016e)) (q (w 0x2de1e78388813b 0x8d401c809d0172 0xe603481c90186 0x16a034c28b0915) (w 0x351c533405b818a 0xcec1df894c8187 0x104416c83f105e2 0x1a5c176805d00ea))) (q (q (w 0xf425780c50896 0x1a206fc4930072 0xe424980df022e 0x6d44c8842880d3) (w 0x4fe12a804681bf 0xb5428982d30bd5 0x210c65b83850666 0x20a441e81d70582)) (q (w 0x1a411a80191082 0x7fc2b0415b827e 0x8ac1af86630256 0xbd416980bd088e) (w 0xf411780dd01f2 0xe40ad8029027e 0x225409340dd80d2 0xb3c120803f09f6))))))) (q (q (q (q (q (q (w 0x8d40968f110906 0xc3404b8020807f 0x24043ef89e305ca 0xf2c4d84021927a) (w 0x21643e6830d05ca 0x8407a838511f6 0x136c19081408043 0x1a2c09583b50fc6)) (q (w 0x147c1a4835f023a 0x1154233846b100a 0x1441d987af0d7a 0x306c0cb83850b12) (w 0x173c18687170e32 0x1efc28988311086 0x20ec41e82d10342 0x24416980bd0042))) (q (q (w 0x55c1608001007e 0x1934014804701ba 0xf4034803902b6 0x16c40284021827e) (w 0xbf473382b7012f 0x76c12082c700da 0x3141f884830bd6 0xe411a813f0042)) (q (w 0xa2c24d402180d2 0x2da01cc0210072 0x4fc01c806d818a 0x1a401081c9046a) (w 0x4c4ec849e8043 0x45201cc02106c6 0x12a400a40698946 0xc3403481b9089a)))) (q (q (q (w 0x1a610c81570cee 0xe403480071095 0xac10c81570cee 0x8430f82c10916) (w 0x2c3198072800f 0x1a5c16c841107fa 0x112c061803900ba 0x8410c803d0ad6)) (q (w 0x1e30f8007018a 0xb0c11789d90219 0x187415680c718ea 0x2e00382350042) (w 0x14544e185511315 0x44c1d381190e3a 0xb540dc832509de 0x165c0338389026a))) (q (q (w 0x76c22782630906 0xfc41e784450bd6 0x8d410c849b018a 0x1c00583c70692) (w 0x111c052403d8042 0x31d46d38f4f04c6 0xf1c01e85a5055a 0x8400382350016)) (q (w 0x2e23d8056800f 0xf60e4805b1a85 0x1c01e81170915 0xf742af403d8032) (w 0x16e351800680af 0x27423d8ce900ad 0x6410c82c10392 0x84003803d00b6))))) (q (q (q (q (w 0xf410c823500da 0x6602d80070392 0xa2c04e8069044d 0x55c33b80390036) (w 0x16c00c802b0432 0x1e01080070392 0x4ec091852d16f1 0x4e4186827a8033)) (q (w 0x21746c788148037 0x4e418740219db6 0xe60e48ea910ba 0x3aa201ec2b31d11) (w 0x34a01ec03d03d6 0x276c3414057985a 0x1334277803d1bee 0xf6321849b000e))) (q (q (w 0x4cc5f584bd0ec9 0x27dc6f98385007a 0x247c6fa82c102ae 0x11c4c58a0d0c86) (w 0xf6003834b0c3a 0x11543dc8dcd089d 0x29e440387150122 0x27dc1c285cf17ae)) (q (w 0x24ec30e82dd0582 0x29d4612405b926a 0xe146bf869f0912 0x55c1fe89f70782) (w 0x16c23d861d0582 0xeb4456834b1bea 0xf624d8007007a 0x130c34d89e51d11)))) (q (q (q (w 0x350450281ac80b7 0x4d476e405d9d52 0x19e0e485a30c56 0x19c6a08a0506c9) (w 0x862034c1c91d52 0x2fcc400406d8d46 0x20840f081df016a 0x72424d805d075a)) (q (w 0x18f202ec94d007a 0x9c41b2856f0b96 0x1d8c05d80cd0592 0x5640058ce90abe) (w 0xd2c02e847b136a 0xf40e48ea900d2 0x11a005c94d0936 0x1ca01ec8fb02a6))) (q (q (w 0x1341fa8305081e 0x4c432c81111ad6 0x7240158d69044e 0xfec1af899d0a1a) (w 0x1760a8843c809b 0x11a423289d707c5 0x1540b887150846 0x23e45eb83851826)) (q (w 0x241c49b879f0bfa 0x1ce18d820680d3 0x55c1438001008d 0xc2c42e40018bb6) (w 0x38f44798438813b 0x49403040b782e2 0x3874401845308aa 0x6a40fb8d05160a)))))) (q (q (q (q (q (w 0x125425284bf031a 0xf4a030c07d008e 0x2f618284510092 0x170c0498845096d) (w 0x11442008d0508aa 0x52c167409388a6 0x162c1a3833f0cca 0x164c2b280930b22)) (q (w 0x2c05e85e7008e 0x1bcc38a82368127 0xbfc1b887090e0a 0x1f7c28a80610126) (w 0x15641bf83810a56 0x11c048809506fa 0x26a443b89231202 0x12ac05b8c25134e))) (q (q (w 0x10ec034809d04ee 0xb742c1800b0056 0x41438157000e 0x18609f84af0bb6) (w 0xb8a034c4ad120d 0x146428b80d1049a 0xe0429581550436 0x27c04d844306fe)) (q (w 0x26a443b89231202 0x12ac05b8c25134e 0x3b4023806904ee 0x4143815700c2) (w 0x176c003813f05ba 0x22a4225803c80c3 0x18448482c1127a 0x33ac421403d8bb6)))) (q (q (q (w 0x20f4419883b0872 0x4fc01e8829106a 0xc5440d403d800e 0x4fc00580071be2) (w 0xc543ef4061807a 0x24dc4d48c7d0ab2 0x1c71e89011c9a 0x65c03040938016)) (q (w 0x55c023813f11f2 0x12cc1da40618bb6 0x1a2c20e831307ce 0x10dc20b86a70b82) (w 0x9dc2e78e991bf2 0x1ebc528820500c2 0x253c4b287050f72 0x2f5c38a87170e36))) (q (q (w 0xb043268093070a 0x55c2c1800b027e 0x401e85db095e 0x2072030c00705ba) (w 0x30940cb8a99062a 0x37f41a688fb127a 0x11c0ab800100c2 0x4fc00585db0582)) (q (w 0x27b4000c03d000e 0x8cc6678dda807b 0x93c1f3801f0b0e 0x1a9c4038a7918d2) (w 0xb044218cb7070a 0x20ec16e8277007a 0x19340008829107a 0x6003813f0016))))) (q (q (q (q (w 0x12e4079401f8d46 0xc340988a02807b 0xac00083fb044e 0x35c05e40618016) (w 0xd7c4ce80610156 0xf4005800107f6 0x402e8001003e 0x85c34940018016)) (q (w 0xc5c2f280a50d62 0x8bc63a8b3f003f 0x19cc0db82c90ce2 0x169421d802517b6) (w 0x22bc0f1889c80c3 0x223c2274093913e 0x2bac04fc47f0137 0xc2958c7d0122))) (q (q (w 0x1a4003890f1202 0x20c5e440038126 0x11fc26d87f10402 0x17fc27a84c508aa) (w 0x1454057810510ea 0x160c00188f117ea 0x8640ab82c10126 0x2c2d280470bb6)) (q (w 0x29e2041c4af0002 0x11c416a888f0f86 0xfb2055c5a5085e 0x20c23f840d02e2) (w 0xc1c280ab10ea 0xb04049806904ee 0x1694023821902ae 0x1c2ed84af0b06)))) (q (q (q (w 0x322c001c00b0002 0x20c4206884280d3 0x1a44f681570582 0x2c00188291066) (w 0x36411440038002 0x8bc73384ff0792 0x2bbc030888f06d2 0x187c2d281010242)) (q (w 0xc23d800b000e 0x64c24240618002 0xb04001800b0432 0x2d1a034c00100c2) (w 0x20e1618b130b8e 0x1840348101015e 0xe00080030016 0x12471c8015044d))) (q (q (w 0x112c02280d70cee 0xac26a804d0c8a 0x1db423f83fb06be 0xa840d54015933a) (w 0x43c1618335010e 0xaa45cd87b50592 0x1db400a85a5014a 0x14344ce835f08fe)) (q (w 0x724005800107f6 0x2c001805d0006 0xb0401880068003 0x212a001c61f0926) (w 0x15641b34015813a 0xd428d8d8f0063 0x1c45788a7113a 0x26a2022c44b0002)))))))) (q (q (q (q (q (q (q (w 0xbe2024c15d0932 0x174c4ae89fb00ae 0x1f7c5678bad0eca 0x200c5ca88231b1e) (w 0x12475181351c3a 0x248c4808e4d126e 0x1c16e844b10ee 0x1422024c001008a)) (q (w 0x119426684dd0e62 0x17f46098beb08d2 0x1ebc134843911f2 0x2f5c38a871713ae) (w 0xb740228049070a 0x112c02a80070876 0x13346484045808e 0x20743ab87651cae))) (q (q (w 0x2a6416b8d8f04a2 0x1261c289170c8e 0xc7421085d512e5 0x108c1f284dd0496) (w 0x2fac63484170b12 0x146c1c280491826 0x23ec49e8dfd1262 0x1c022886b1152)) (q (w 0x11c323844b0002 0x1261f38004808b 0x201c35385210a3e 0x9dc1c28c690b12) (w 0x241c478890f05ba 0x11444f89090e6a 0x193414380150896 0x1c09f80030b06)))) (q (q (q (w 0xc2022c00b0056 0xd444e83010a36 0x1c45788a704b2 0x11414380010212) (w 0x3a340994035827e 0x33fc32982771c9a 0x1c5438e89651386 0xd241af82311302)) (q (w 0x964323825f0c7a 0xa1c0848007006a 0xc09f8045008e 0x97a01ac00b0002) (w 0xb743238385094e 0x227c42d8907121e 0x4241438047006a 0xc2c1813f008a))) (q (q (w 0x7a001c001000e 0x31d459f8bdb0592 0x6dc1178d9d0b4a 0x10ec01282c10ce6) (w 0x7e09f800b0006 0x9600f813f0749 0x115423f8c350fa9 0x3884452876706e6)) (q (w 0x55c0158649164e 0x94023800707fa 0x6c0058003003e 0x2c0158001000e) (w 0x6f43da401b804a 0x257452f83491736 0x1f1474985510eca 0x156424c8a331d12))))) (q (q (q (q (w 0x2274425851b0a0e 0x7c0158007115e 0x401283fd02ae 0xd600580030036) (w 0x179c3b28a470f69 0x11fc0dc84810fbe 0xe1458f87b4808b 0x120402285e70eca)) (q (w 0x84c05d809b0372 0x4fc0158007006a 0x40128157003e 0xc00d80470b4a) (w 0x15641d140358016 0x1d94085895d02ea 0x120425185ff098a 0xd7418b80a50372))) (q (q (w 0x97c31e830d0692 0x6c02380350272 0x7c01281570cee 0x4fc00580010006) (w 0x2bba00fc0a10037 0x1ed2012c2d518be 0x105c08283490bce 0xb0448783850156)) (q (w 0x160c02380250c8e 0x216c4838277003e 0xc09f801b113e 0x12001c00b000e) (w 0x20641f3841f0a5e 0x1a9c403858918d2 0xe1413b813d05ba 0x192471088a50b9e)))) (q (q (q (w 0xb040238e691906 0x1934003861f0926 0x6e00180010016 0x2a541b6866318e1) (w 0xdcc1ce8af9111e 0x8640ab83fd165a 0x11ec30f802b0582 0xc00080070036)) (q (w 0x3ab4018401b8016 0xb0400388af027a 0x42ed81570432 0x31a200fc00b0006) (w 0x1a9c290851f0092 0x173c54d843704ee 0xb7441188131036 0x393475589a8804b))) (q (q (w 0x7c10c8157000e 0xc62ed82c10ab2 0x3014346849701f9 0xd647c814504a6) (w 0xd2417f8653067d 0xd420b8df9070e 0x294410280250062 0x259438289d70f5e)) (q (w 0x2df438a87170e36 0x160c326800705ba 0x7c10c8157008e 0x4160813d0ab2) (w 0x2c001801b0bb6 0x10041f58a988063 0x37f40b38f2d184a 0xc449e88fb103a)))))) (q (q (q (q (q (w 0x8640ab8007027a 0x2c2ed80010582 0x31d200fc01f0006 0x8a43da825b0b8e) (w 0x1fc1648e77048e 0x16940808aef0bb6 0x6c014801f08f6 0x400580070006)) (q (w 0x3b740458a328007 0x350450286af0072 0x7247548067032a 0x6e1af8de6800f) (w 0x72409e83b91df2 0xa63518002803f 0xa41608157003d 0xc0058001000e))) (q (q (w 0x338c33e811e8003 0x20e45be871d1386 0x20cc42183850c8a 0x1024011882d107a) (w 0xe10c86710002 0x1e000802313d9 0xd82005c0010045 0x20ec1608843070a)) (q (w 0x20a4416883d1066 0x1c00080030016 0x1e09a8f768007 0x7e00085e31131) (w 0x2cd400f85e11351 0x221a011c0011132 0x2c450c402980b2 0x1d6a018c12d017e)))) (q (q (q (w 0x37cc69789350756 0x38aa01cc3950c86 0x8d409683b30b62 0x3c441378038808b) (w 0x329c27480b10aca 0x11409d813506ca 0x86411a82bf02ae 0x11c0018001129a)) (q (w 0xd6413140398bb6 0x1d9c16f81b3017e 0x3a440f687d48093 0x173c22f87271836) (w 0x39a471088a511a2 0xb0402380010c92 0x13609f80030bb6 0x23441c2851b1a7d))) (q (q (w 0x39a47108b27114a 0x409f804d0c92 0x1362ed82c1008e 0x3c441208da7012d) (w 0x4ec65383270162 0xafc10c80558062 0x401c804d046a 0x324a01cc5db0006)) (q (w 0x133c1db404d8002 0x270c6978bc309c2 0x28841c7871d0bae 0x304c03d838517ae) (w 0x229443289110872 0x117c16086491c42 0x253432682dd009a 0x13601c85db008e))))) (q (q (q (q (w 0x2334469843902f9 0xe5202bc0011132 0x7c43e2405d8002 0x1640488099038a) (w 0xfbc26f8a530eca 0x11c00088ad1136 0x17422f800305ba 0x57476b40618072)) (q (w 0x2440e281c7033a 0x25943828999037e 0x21cc6fa893500f6 0x18410c82dd0c86) (w 0xc02385830bb6 0x18601c804d00ba 0x34c13b821912f9 0x3764102831b0702))) (q (q (w 0x1d942ba895d13f6 0x524697804109be 0x117c030813509d2 0x160c2ed800300ba) (w 0xe416e8047009a 0x176c10c80568083 0x3a243f440578072 0x1564198889d02f6)) (q (w 0x2abc1c789c30a36 0x229c21b85cf0f26 0xb0422f88af0432 0x27ec102807a80bb) (w 0x18616e87411442 0x18341c78da91005 0x61c0bd80150ab2 0xa404881c70306)))) (q (q (q (w 0x117c16e84e5099e 0x15c00182190582 0xe402680470082 0x393467f40158bb6) (w 0x25744fd823117ae 0x34bc1a48765068a 0xb7400a80678292 0xc02e82190582)) (q (w 0x176c01c804700ae 0x38740d18d18802b 0x363c2ac406989ca 0x29446ec8bd7084e) (w 0x1d943af895d13f6 0x4d418580691a5e 0xb0416e813b0272 0xc02e80610432))) (q (q (w 0x10402b864d0b06 0x176c01c804d008e 0x7140f884e68083 0x1a401480910132) (w 0xb0422f82dd099e 0x15c001805d0432 0x176c01c8001008e 0x1040338041002a)) (q (w 0x15c160805d0432 0xc01c804705ba 0xa64c480158bb6 0x14201cc0151905) (w 0x3c44120832f1ade 0x4ec3c48ca70162 0x4fc01c82350062 0xc08480010052))))))) (q (q (q (q (q (q (w 0x1646064029802a 0x23540d38a99086a 0x5401480470002 0x20742968ec28073) (w 0x24c46fe840304ba 0xe412c88fb0432 0x235408488a90bb6 0xa400180150002)) (q (w 0xcc450b81be8073 0x10646a81a70fb2 0x96447d840304b9 0x37f40208d8f103a) (w 0x1e243fe82191262 0x11c01c813b026a 0x22a408488d50052 0x176c0018001002a))) (q (q (w 0x16fa014c0a1002b 0x243c39a8bd70eee 0x3c4416a826f0582 0x2c416589070aca) (w 0x4ec42e864f194e 0x227c15f82350062 0x176c00a80030002 0x1ddc04440038052)) (q (w 0x5bc014c2dd17ae 0x55c4788219120e 0x4465889f0bb6 0xe00a89090006) (w 0x8c4382839b067d 0x105c63487150692 0x5613b82dd1bb2 0xb2c2f580bf0f11)))) (q (q (q (w 0xf0c1ed40398212 0x3ac1cb855f06a2 0x1060f7853702f6 0xd94026c13b07ad) (w 0x15e0f7832906aa 0xb3202ecef701e1 0x1c42a480e1134a 0xd3c0fa800700ca)) (q (w 0x11e43b340618162 0x7bc1948355009a 0x3a441c38e2080cf 0x1ebc1d48b271cd2) (w 0x1c5438b870513ae 0x6441a4834f0746 0x19c160855905be 0x187c10c84af08ea))) (q (q (w 0xb9c03040698006 0x234402e8c8280c3 0x11c7348e210c92 0x34c42b581af00c2) (w 0x12bc03380010582 0x187c23a894d0432 0x17446840618006 0x39a471082eb0c92)) (q (w 0x1a409c800d008e 0x19c1608d3100c2 0x86423a84af0002 0xd92030c0030c3e) (w 0x7d474f8e9b170e 0x5410c892680d3 0x19244528865147a 0x7ec023861f1906))))) (q (q (q (q (w 0x1ee001894d00c2 0x22943e2846307d1 0x249a043c0011132 0x10447b873f0926) (w 0x18454c80870132 0x234403d87d508c6 0x400184af08f2 0x376c1278cd0810f)) (q (w 0xa7464383e1004e 0x1c5438d8a2114a2 0x21c51e8dd91396 0x1f5404c8a990c9a) (w 0x253423c88d100f6 0x11e449480610002 0xf3c046864e804f 0xd3c059813b0272))) (q (q (w 0x8d4001800105d6 0x19d42ac4061804e 0x3a9a03dc00303f6 0x7cc1a88bf300d6) (w 0x1f1411188a6810f 0x190c231835a8117 0xe5450684fd13ee 0x187410c82c1008e)) (q (w 0x262424d800100c2 0xe0c0b68c1480c3 0xa400a89f706fa 0x37cc3218873126a) (w 0x40348047072a 0x126c30e8a0d0b06 0xd2c001802700c2 0xe0c0208c148053)))) (q (q (q (w 0x24d439f801511fe 0x190c231809910e6 0xa4023839509fa 0xb7430e8a0d0696) (w 0x9c2c180030002 0xa64c4849b00c2 0x380441881971009 0xfc08e8091036a)) (q (w 0x1c544a78047008a 0x40fd807b16fa 0xb0401481570432 0x10600180270bb6) (w 0x3242e385c5059d 0x11401f802f1c56 0x8d42ed82190082 0xc01480270002))) (q (q (w 0x229c0b18214805f 0x44148e05113a 0x20ec2a188f8807f 0x26a438a8277129e) (w 0x17da020c2dd1bb2 0x1c543c58981156a 0x1861608558808b 0x1fb43e4812503a1)) (q (w 0x88a00fc001003e 0x1b3c3a087950de6 0x5943e288a70086 0x7c0008c851142) (w 0x10c3a0829c80f7 0x36bc4bd87f50f76 0x2f5c16084268087 0x2944379873d0e2a)))))) (q (q (q (q (q (w 0x1ec02186cf129e 0x7e0008c85003e 0x10e1af81fd0849 0x253c0b285730081) (w 0x8c0308dd90e2a 0x11c00081fb0086 0xa410c825905ba 0x10601785db0006)) (q (w 0xfc02e81630891 0xb74011829f0ab2 0x416082b50082 0x9c2ed82190b06) (w 0xfe12c802f0006 0x10e15481f90865 0xb7403d8b6d01bd 0x20b202ec001190a))) (q (q (w 0xfc021805d0076 0xb7402382c1056a 0xc014821904b2 0x321401385830bb6) (w 0xee000802f0082 0x20c43df84051075 0x46428829105a 0x10401d84fb003e)) (q (w 0x11c10c825905ba 0xa4001802f0bb6 0x383c0488262803f 0xe140e582d51362) (w 0x24f408e8e590596 0x19cc26586190f12 0x22a40008157065a 0x7c11a883d001a)))) (q (q (q (w 0xbe01380290006 0x23ec07a86751279 0x20f44548027005e 0x7ec647402f803e) (w 0xe145478adf0fb2 0x8641608dfd127a 0x22a401480030bb6 0xbc29a883d11aa)) (q (w 0x157200fc001003e 0xbe0fa8f5b04e2 0x40c0c880711e21 0xbac1a780b302ae) (w 0x13dc138815e8077 0x37a2017c02f09e2 0x15842f3845505ba 0x7ec01d81f5033e))) (q (q (w 0xc2ed8029003e 0xd449b403f804e 0x29441028025002a 0x259438289d70f5e) (w 0x376438a87170e36 0x18428a807906ce 0x13c427b804702be 0xec0178219007e)) (q (w 0x1934013858303f6 0x176c00f80030052 0x404588988077 0x8d415f8054807f) (w 0x109a020c2190002 0xfc3048e2512be 0x1c5c38d87af14a2 0x19941a486231302))))) (q (q (q (q (w 0x16ac1fc89651442 0x115428a8273008a 0x40f7821d0aba 0x10410c82c11532) (w 0x9c014801f0bb6 0x11a021c03b0006 0x109c00a8025006a 0x1ebc5288205007e)) (q (w 0x25943828a2113ae 0x376438a87170e36 0xb0402185590046 0x10454c864d0b06) (w 0x176c12c82190052 0x8e00f803b004e 0x234c46d83850029 0x10e0008899109e))) (q (q (w 0x4ec12189f3007d 0x25943828a2114a2 0xe6438a871b043e 0xd245c9898106fa) (w 0x5740bb863102d6 0x9cc1e0843107b6 0x15600082bd03de 0x109c00a80350049)) (q (w 0x1ebc5288205007e 0x25943828a2113ae 0x376438a87170e36 0xb0402180550ab2) (w 0x13dc27d80e9008e 0x864020802309e2 0xc2ed803b04b2 0xa432680270b06)))) (q (q (q (w 0xc641d04015803e 0x1c44988f1104ee 0x191c0538acb0432 0x207447d80470f12) (w 0x7d40fd802f170e 0x344548029004e 0x5400088d50006 0xf3c03b4023803e)) (q (w 0x9e416282b103b6 0x1e241bc800f0162 0xc401c813b0182 0xa40138001046a) (w 0x7c00a8003001a 0xa94302400d8046 0x37f439f8a8f08aa 0x23ec2ed82191262))) (q (q (w 0x3454c843504b2 0x22a446a80230fb2 0x4014801f002a 0x83c31540038006) (w 0x2e40038f291e22 0xa003c1c9170e 0x363c1b2400d8d46 0x18442ac40158602)) (q (w 0x1bc44ee836f0c86 0x86407b827714ee 0xd946588231001a 0x2fcc0ae809100d6) (w 0x16c003862b136e 0x7245c3801501e6 0x1e001849b129a 0x2cc1708279079d))))))))) (q (q (q (q (q (q (q (w 0x7e175834f046a 0x32c2011c06d0005 0xd9416e8dad0462 0x24403583490ab2) (w 0xd445f98087029a 0x7c0e48b87002a 0xc24d894d000e 0x1a7c6bf8208804b)) (q (w 0x1564321839513ee 0x947898f270582 0x1a400f8023001a 0x45c38015000e) (w 0x253424d80f30392 0x190c0cd40078006 0x1c00180f3004b 0x3be409a8030804f))) (q (q (w 0x72411a80571962 0x27dc28189348053 0x190c27e8395141a 0x90c019846f0582) (w 0x24403580cb0c2e 0x3cc0e4835117e6 0x9c0148a990002 0x1c001849b129a)) (q (w 0x13f40f28800804f 0x1c01380338c86 0x1e4c4800301e6 0x9e09b81b30689) (w 0x67a01cc03d0005 0x13ec2e281d3098e 0xe401dc1611e56 0xe600180070392)))) (q (q (q (w 0x87427d835f07ed 0x44ce8f15039e 0xf600180070392 0x84400780a91ac5) (w 0x329c1e8823f0262 0xf7c12b8051004e 0xf401c8001046a 0x1c00183fb06be)) (q (w 0xcfc2d88ca6801f 0x34306835f0002 0x1c1fd803d0072 0x55c79040278006) (w 0x33fc3788a910112 0x3c6413b80270462 0x476482890046 0x34160847d001e))) (q (q (w 0xf401d800303aa 0x3e00180070392 0x2fcc6a7806b1555 0x82011c35f136e) (w 0x18ac0ca830103ce 0x7245c380230992 0x18c475382848043 0xd7c09a8bf305be)) (q (w 0x3b6c6a08e8902ee 0x860e480210b46 0x9ac278819901c5 0x39a013c6670cd2) (w 0x179c2e481990a92 0x29c5608065004e 0x5840178d4f1556 0x67a013cb870046))))) (q (q (q (q (w 0x1ba01cc5e70cc2 0x64201dc18f0672 0x7040e2806b0646 0x9c01c803b05d6) (w 0x840b0802f001a 0xc0e48007001e 0x41c2788198805f 0x105c792403982e6)) (q (w 0x3d2c38a8965040a 0x9c1a48f1305ba 0xe42ac86a30432 0x11040178583003e) (w 0x7245c381610046 0xc003800f0042 0x4ec6c981c4803f 0x10c407f81771556))) (q (q (w 0x6c1fc849104e6 0x8e10e8d110652 0x115c1c285cf0c01 0x115416082ef087e) (w 0x2a640118349043a 0x6c77e800d00ce 0x3c01080010392 0x86400f8003000e)) (q (w 0x87c1974027801a 0x21e2017c04d06aa 0x87c29d82c112fe 0x15044bf843e8073) (w 0x7246a88b650122 0x266438383708077 0xd1c0ae809105fe 0x4ec12181c1038a)))) (q (q (q (w 0x115c13b803b0072 0x3410c802f1532 0xd741ac811b004e 0x87422a8d110046) (w 0x99477e80010652 0x1c00780210036 0x3be4001801f0392 0x3c010801f0036)) (q (w 0xe00181c9000e 0x99c2cc8e590685 0xcbc16187b504b6 0x76403f8bc5015e) (w 0x176c305828f01ca 0x126c2d280010016 0x27b4003c003095e 0xb0420d820a8017))) (q (q (w 0x2bc69182350532 0x55c2068830801b 0x339c577848d1066 0x210c1c28a8f0f7e) (w 0x2bc00682770582 0x20a4416800b1b4a 0xc00084af000e 0x2e35180078936)) (q (w 0x267423683ff02d1 0xb0a006c1c90006 0x12e40578085003a 0x2c02583d507f6) (w 0x1c0e480f3001a 0x1f92003c0030936 0xfcc15c829103ca 0xc6a0835504fe)))))) (q (q (q (q (q (w 0x2e0e48007009a 0x2c00383b10005 0x2de41e28ef88017 0xc09d8b870382) (w 0x52006c0070392 0x1a3a007c0070032 0x118420a401585b6 0x27dc6f98a0d09fa)) (q (w 0xf1c1a4898b072a 0x25342ed82c10002 0x6e12c800f0006 0x236446d83850349) (w 0x32f200ec0011132 0x22bc3e284030a36 0x5200fc89d114e 0x240449b87df1a6a))) (q (q (w 0x17f479b8aea802b 0x23fc2f887dc8047 0x541c280230ca2 0x56000801d003e) (w 0x243c3e78f35120d 0x86400a889f1196 0xb04000800f0036 0x305200ac2590bb6)) (q (w 0x37cc50684ef172a 0x9244c5813505aa 0x8d410c8031054e 0x1c00185db057e) (w 0x22b432888ae8037 0x1414726825c8047 0x822013c8231202 0x194447f802f8d3e)))) (q (q (q (w 0x51c00e8023004e 0x156452a801b027e 0x41608259002a 0x24d200ac94d0bb6) (w 0xb6c04c86430e7e 0x11c1ca8df3141a 0x3c1e084fd08aa 0x33a40ab800100ae)) (q (w 0x176c00382190582 0x564a680150006 0x1ebc32183870069 0x283460a870513ae) (w 0x1c5c02389f71be6 0xf1c1a483a30e2a 0x542ac81570432 0xc4a685db0582))) (q (q (w 0x59c29182088037 0x37cc5068c150c86 0x6c023839513ee 0x8640ab80150ab2) (w 0x562ed80010582 0x964079800f0049 0x190c104401b802a 0x51c2ac8a551e92)) (q (w 0x26dc0ae82c10432 0x2c00d862b1ae2 0x96407981c90002 0x2e00a85db000e) (w 0x3cc148800f0065 0xc00a800b04b2 0x33c014894c801f 0x54003800b0392))))) (q (q (q (q (w 0x1ac065401b8006 0x3be409a83511972 0x2834321802e803b 0x39dc28a83951be6) (w 0x6c1438559003a 0x2c10c800f001a 0x400a80f304b2 0x2e2ed80070006)) (q (w 0x362968d8f090d 0x4a412f805f05bd 0xcba007c2d50692 0xf1c15f8235054e) (w 0x646c78212802b 0x66003800b0006 0x2c2ed80010029 0x275200ac003000e))) (q (q (w 0xe14188849d001e 0x388448280370a36 0x192400a88a5164e 0x19dc01082c1008e) (w 0x176c003821904b2 0x7a007c0030016 0x226469882c10032 0x842ed8219113e)) (q (w 0x3c15e82590016 0x1f5200dc0070002 0xe144688a8f001a 0x39a4710864904ee) (w 0x842ed8219008e 0xaf4143801b0016 0x360038001001e 0xcbc1de848f0149)))) (q (q (q (w 0x2d243da8bf906be 0x3400c80db0b8e 0x400782bd050e 0x176c00580070432) (w 0x4a006c2590006 0x3c7a007c05f06c6 0x2eac024812f0272 0x11c32488d1114a)) (q (w 0x156452a80210002 0x19dc007800d050e 0x2c2ed821904b2 0x5600a8003000e) (w 0x19244688f651149 0x2c9c7348e211d22 0x6610c8001008e 0x96400682870bb6))) (q (q (w 0x9c46d401b802a 0x51c00d8221115e 0x9640068287002a 0x1c10c80010042) (w 0x3600185db0016 0x3c8a00ac25f05bd 0x1c544688bab0a46 0x11e45938e691d22)) (q (w 0xd2414a85590746 0x86433b800f002a 0x341608e210002 0x2c2ed81571a62) (w 0x3be2000c0070006 0xa5400081c9019e 0x3c00a835f001a 0xc10c81570cee))))))) (q (q (q (q (q (q (w 0x600580070bb6 0xd74000828f0585 0x55c33b800f002a 0x176c00580070432) (w 0x176c00c800d0006 0x3414a8259050e 0x6001800b000e 0x19dc000828f0105)) (q (w 0x2c10c800d04b2 0xc0c000c0030bb6 0x1e1c880008007 0x2005c67f0001) (w 0x614000400d8312 0x560bf8000801f 0x200cc1790001 0xdec000401b8302))) (q (q (w 0x7e11c8000803b 0x2010c27d0001 0xa0c000402386ea 0x9e1c98000804b) (w 0x2014ca1b0001 0x33f4000402f949a 0xce17b80008063 0x201acf050001)) (q (w 0x3bc00040378816 0xee14980008073 0x201ec1cd0001 0x9d400040098012) (w 0x1061dd8000807f 0x2021c5330001 0x281c00040479c2e 0x12e07d80008093)))) (q (q (q (w 0xf2000ceb30001 0xf2026c35d0362 0x8411e822d06b2 0x187c00f4021809a) (w 0xec01382fc80a3 0x156209803c8077 0x1e0138007062d 0x1041a380d507b1)) (q (w 0x2e9407c804f00af 0x8400f800b045e 0x8d401e835904c6 0x26c202dc0510086) (w 0xec01881fb0d0e 0x2400e837d004e 0x2441af805b023a 0x84026820b05aa))) (q (q (w 0x8d401e835904c6 0x15a018c0510086 0x29442398a45023a 0xc479583a70e36) (w 0x3e417a8ba50b3a 0x7c005822f009e 0x2441af83490cea 0x98c010820b05aa)) (q (w 0x8d4021803d06b2 0xa044f6403180a2 0x7ec0e7403b8122 0xd2400f803b07f6) (w 0x8410582d506be 0xd64131803102ba 0x14411a8043007a 0x104225818a8077))))) (q (q (q (q (w 0xec79582810376 0xd24018815d00d6 0x82c16a809106be 0xf41ac82630042) (w 0xc602882350086 0x82c01889d90585 0xf41ac82630042 0x1440218235009a)) (q (w 0x8600f80510096 0xc61ae823b0079 0xb744e580730ddd 0x1b4c5ff80588077) (w 0x189c573868a8083 0x376c12780050eea 0xec778845d08b2 0x214c002c5cf086e))) (q (q (w 0x1edc0ee88e711de 0xb7432380410f2a 0x19d42c1864d0146 0x187c22d80210016) (w 0x19d400289428087 0x1edc49a8873123e 0x28c020863f0f2a 0x842c1862f05ba)) (q (w 0x10c31080430016 0xa6a002c9ed029e 0x14005822f0cea 0x3bc2002c61d0c3e) (w 0xec2e7823119a6 0x1e5447788e710a6 0x193401082dd0082 0x19d411786450c8e)))) (q (q (q (w 0x2e4201dc64711d2 0xe457680810c1e 0x115422782ab0802 0x275c3dc8a51086e) (w 0x215402987150e36 0xd241ac835f1302 0x23bc1178a850062 0x112c46e88e70cea)) (q (w 0xe601586471376 0xa3474c85230101 0x1822020c64706fa 0x33fc22a89650f16) (w 0x40c00e826f0556 0xd040178231134a 0x44dd8039007a 0x2543e58a850056))) (q (q (w 0x112c46e80410b9e 0x23a433a88ef11ce 0xc401d80910c8e 0x72017c021045e) (w 0x16745828595066e 0x294421b8ef108aa 0x2604009871b004a 0x173c018834906b2)) (q (w 0x50c001801c804b 0x3bc422a859d160a 0xe2e78675086e 0x10045cb860715d9) (w 0x1f446f80770a36 0x18c04081fb002a 0x1e344ae87b90f5e 0x8400187950f16)))))) (q (q (q (q (q (w 0x112c46e867511de 0xc7c02240038c8e 0x33fc1a0845512ca 0xc137802317a6) (w 0xf0c012803d0462 0x1040178011017a 0x239c16e844b11ba 0x2543e588e911de)) (q (w 0xac010803b0122 0xc4005822f0c8e 0x1f2a001c0050cea 0x5616a82db1ba2) (w 0x26b41a4811d05e5 0x27c6fd402394c2 0x8c400a80230122 0x19d400185a518ea))) (q (q (w 0x2c11786470042 0x8940a14003800a 0x1601e82e9048a 0x27b430e80030c3d) (w 0x112c46e40038d46 0x173c557851b002b 0x231c474800b11ce 0x8432388df11de)) (q (w 0x11c04040238cea 0xb474c87cb071a 0x23a428d800b11ce 0x191c47788dd11be) (w 0xc01086750896 0x191c4dd40238046 0xb6007801b004b 0x187a011c6a30045)))) (q (q (q (w 0x19d4117802f8536 0xc630e80230016 0xe6001864718dd 0x169419d84a10285) (w 0x80a01dcc75150a 0x11fc00e8013004e 0xdcc03a835906ba 0xec23b8697000a)) (q (w 0x2ec33a861d0012 0x8409a80390092 0x2c11780230006 0x1c01b40058062) (w 0x280c2158203073e 0xd1c106861d1626 0x70400080b504f6 0x8bc0028ea3038e))) (q (q (w 0x8c00180210016 0xc018865b0062 0x206415d892e8003 0x19143148e0911ee) (w 0xc401f8024800b 0xc000800f0036 0x1e05681c28003 0x70a004c0cb038d)) (q (w 0x22009c1f5016a 0x9b400a400983ea 0x23bc3e5809908c6 0x191c46388e911ce) (w 0x56117802f1532 0x2b2c33a861d0042 0xc000800b004a 0x301c09c8008803b))))) (q (q (q (q (w 0xc010801d0022 0xa8c47740098002 0x20447388dd11d2 0x2c4c11440118c8e) (w 0x4430f842d0202 0x8433a8013045e 0x4001813d0896 0x2600580090c3a)) (q (w 0x52003c1f5000d 0xa5c00386750016 0x84004861d0276 0x1e35180010006) (w 0x92004c0550681 0x3c00081f5170e 0x4600180070036 0x278c01a85231ea5))) (q (q (w 0xcc3cf8851002e 0x4e00d800f0052 0x6c0078e9d0011 0x88a004c003000e) (w 0x23a44b28a2114a2 0x1c6c46388e70f96 0xd2460086470e2a 0x64009813b0012)) (q (w 0x260108003000e 0x23c10985230009 0xcc108820d13c6 0x6c007815d0052) (w 0x3be433a8009001a 0x4400180070032 0x90c63a40058016 0x19d400480050c3e)))) (q (q (q (w 0x1c00c80111df2 0x1874005822f0006 0x142038002800b 0xd2002c61d0002) (w 0xcc3cf89e30546 0x84005802b0052 0x7a477c801b001e 0x400680050cea)) (q (w 0x2600180070032 0x2401582130c3d 0x1c002801b001e 0xb2004c61d0006) (w 0x400481f31512 0x7c0018007000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  intro h32 h59 h91 h96 h97 h107 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3938,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z828 u96 96),Z1852,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z277,(R Z4023 u107 107),Z277,Z277⟩,Z1053,Z2051,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1259 u27 27),(R Z2271 u107 107),Z3561⟩,⟨Z656,(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),Z3809⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z903 82),(R u34 Z1917 34),(R Z2962 u123 123)⟩,⟨⟨Z318,Z4057,Z318,Z318⟩,(R u18 Z1093 18),Z2096,Z3327⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,(R u18 Z1308 18),Z2337,Z3620⟩,⟨Z718,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2670,Z3856⟩⟩,⟨⟨⟨Z159,Z3979,Z159,Z159⟩,Z962,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z344,Z4097,Z344,Z344⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3446⟩,⟨⟨Z588,Z4166,Z588,Z588⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2371,Z3688⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4003,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1000 82),Z2020,Z3113⟩,⟨⟨Z400,(R Z4116 u107 107),Z400,Z400⟩,(R u32 Z1197 32),Z2228,Z3498⟩,⟨Z621,Z1436,(R (R Z2486 u111 111) u128 128),Z3762⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2783,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3943,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),Z1875,(R u59 Z2915 59)⟩,⟨⟨Z293,Z4027,Z293,Z293⟩,Z1064,Z2055,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1273 91),(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z660,(R u32 Z1513 32),(R u59 Z2614 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),(R u98 Z1937 98),Z2972⟩,⟨⟨Z329,Z4061,Z329,Z329⟩,(R u82 Z1107 82),(R (R Z2116 u97 97) u107 107),Z3339⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,(R u82 Z1323 82),Z2343,Z3639⟩,⟨Z722,(R (R u32 Z1632 32) u64 64),Z2680,Z3866⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u18 Z971 18),Z1997,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z348,Z4104,Z348,Z348⟩,(R Z1176 u95 95),(R u98 Z2161 98),Z3460⟩,⟨Z598,Z1394,Z2380,Z3719⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1011 82),Z2028,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4120 u107 107),Z404,Z404⟩,Z1212,Z2233,Z3519⟩,⟨Z630,Z1455,Z2525,Z3767⟩,⟨(R u32 Z797 32),(R u34 Z1813 34),Z2800,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3950 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),Z1882,(R u59 Z2927 59)⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,Z1074,Z2060,(R u125 Z3209 125)⟩,⟨⟨Z486,Z4141,Z486,Z486⟩,Z1288,(R u125 Z2308 125),Z3603⟩,⟨Z669,Z1532,Z2636,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u98 Z1944 98),Z2994⟩,⟨⟨Z333,Z4079,Z333,Z333⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3385⟩,⟨⟨(R u91 Z541 91),Z4158,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u82 Z1331 82),Z2356,Z3661⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2691,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),(R u59 Z3074 59)⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2180 59),Z3465⟩,⟨Z612,(R u32 Z1412 32),(R (R Z2458 u47 47) u64 64),Z3735⟩,⟨Z781,Z1769,Z2756,Z3910⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1027,Z2040,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,Z2261,Z3538⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2541,Z3794⟩,⟨Z808,(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u18 Z894 18),(R Z1903 u97 97),(R u125 Z2945 125)⟩,⟨⟨Z310,Z4053,Z310,Z310⟩,(R u18 Z1081 18),Z2068,Z3319⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,(R u18 Z1297 18),Z2331,Z3616⟩,⟨Z690,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z951 91),Z1955,Z3004⟩,⟨⟨Z340,Z4088,Z340,Z340⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3417⟩,⟨⟨(R u91 Z550 91),Z4162,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1370 91),Z2367,Z3680⟩,⟨Z755,(R u34 Z1719 34),Z2700,Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z986 18),Z2014,(R u59 Z3081 59)⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,(R u32 Z1187 32),(R Z2192 u47 47),Z3491⟩,⟨Z616,(R u91 Z1424 91),Z2472,Z3756⟩,⟨Z786,(R (R Z1794 u97 97) u107 107),Z2776,Z3914⟩⟩,⟨⟨⟨Z247,Z4016,Z247,Z247⟩,Z1043,Z2044,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1232 u96 96),Z2267,Z3553⟩,⟨Z647,(R u125 Z1493 125),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z816,(R u98 Z1837 98),Z2904,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z829 u96 96),Z1866,(R Z2911 u128 128)⟩,⟨⟨Z281,Z4024,Z281,Z281⟩,Z1057,Z2052,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1262 91),(R Z2273 u107 107),Z3582⟩,⟨Z657,(R u32 Z1503 32),Z2594,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z906 82),(R u34 Z1922 34),Z2965⟩,⟨⟨Z320,Z4058,Z320,Z320⟩,(R u18 Z1094 18),Z2100,Z3328⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,(R u82 Z1316 82),Z2339,Z3632⟩,⟨Z719,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2671,Z3857⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3980,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u91 Z963 91),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z345,Z4099,Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3451⟩,⟨⟨Z590,Z4167,Z590,Z590⟩,(R (R u91 Z1391 91) u123 123),Z2374,Z3697⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1007 82),Z2021,Z3117⟩,⟨⟨Z401,(R Z4117 u107 107),Z401,Z401⟩,(R u32 Z1200 32),Z2229,Z3500⟩,⟨Z622,Z1440,(R Z2487 u128 128),Z3763⟩,⟨(R u32 Z793 32),(R u34 Z1803 34),Z2793,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),Z1877,(R u59 Z2916 59)⟩,⟨⟨(R Z295 u66 66),Z4028,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1065,Z2056,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R u91 Z1274 91),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z666,(R u32 Z1515 32),Z2623,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z912 82),(R u98 Z1938 98),Z2978⟩,⟨⟨Z330,Z4062,Z330,Z330⟩,(R u82 Z1108 82),Z2117,Z3341⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R u82 Z1325 82),Z2344,Z3641⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2681,Z3868⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨Z349,Z4105,Z349,Z349⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3462⟩,⟨Z601,(R u32 Z1406 32),Z2435,Z3721⟩,⟨Z778,Z1746,(R Z2749 u119 119),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1012 82),Z2030,(R Z3121 u123 123)⟩,⟨⟨Z405,(R Z4121 u107 107),Z405,Z405⟩,Z1214,Z2240,Z3521⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),(R Z2537 u97 97),Z3773⟩,⟨Z804,(R u34 Z1815 34),Z2802,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),Z1892,(R u59 Z2928 59)⟩,⟨⟨Z306,Z4032,Z306,Z306⟩,Z1075,Z2063,(R Z3229 u128 128)⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,(R u18 Z1290 18),(R Z2324 u111 111),Z3613⟩,⟨Z670,Z1534,(R (R Z2641 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3972,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z941 u27 27),(R u98 Z1948 98),Z2995⟩,⟨⟨Z334,(R Z4081 u107 107),Z334,Z334⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3388⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,(R u82 Z1332 82),Z2357,Z3663⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1714 34),Z2696,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3995 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z982 18),(R (R Z2010 u111 111) u119 119),(R u59 Z3075 59)⟩,⟨⟨Z378,Z4109,Z378,Z378⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2184 59),Z3467⟩,⟨Z613,(R u32 Z1413 32),(R (R Z2459 u47 47) u64 64),Z3738⟩,⟨Z782,Z1778,Z2757,Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4013,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1032,Z2041,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2262,Z3540⟩,⟨Z643,(R u125 Z1480 125),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨Z810,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3956,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R Z900 u2 2) 18),Z1905,Z2947⟩,⟨⟨Z314,(R Z4054 u107 107),Z314,Z314⟩,(R u18 Z1082 18),Z2076,Z3321⟩,⟨⟨(R Z509 u66 66),Z4147,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),Z2332,Z3617⟩,⟨Z694,(R Z1549 u96 96),(R (R Z2646 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨Z139,Z3976,Z139,Z139⟩,(R u91 Z952 91),Z1958,Z3007⟩,⟨⟨Z341,Z4091,Z341,Z341⟩,Z1126,(R u98 Z2148 98),Z3427⟩,⟨⟨(R u91 Z555 91),Z4163,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1375 91),Z2368,Z3682⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2710,Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3999,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z997 82),Z2016,(R Z3097 u64 64)⟩,⟨⟨Z395,Z4113,Z395,Z395⟩,(R u32 Z1190 32),Z2223,Z3493⟩,⟨Z617,(R u91 Z1428 91),(R (R Z2482 u111 111) u128 128),Z3758⟩,⟨(R u32 Z787 32),(R (R Z1796 u97 97) u107 107),Z2778,Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4018,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1048,Z2045,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1233 u96 96),Z2268,Z3555⟩,⟨Z648,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3805⟩,⟨Z818,(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3940,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),Z1868,Z2912⟩,⟨⟨Z287,Z4025,Z287,Z287⟩,Z1059,Z2053,Z3177⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1264 91),Z2276,Z3589⟩,⟨Z658,(R u32 Z1504 32),(R u59 Z2602 59),Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z907 82),(R u98 Z1932 98),Z2966⟩,⟨⟨Z322,Z4059,Z322,Z322⟩,(R u18 Z1095 18),(R (R Z2112 u97 97) u107 107),Z3335⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R u82 Z1319 82),Z2341,Z3633⟩,⟨Z720,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2678,Z3860⟩⟩,⟨⟨⟨Z172,Z3981,Z172,Z172⟩,Z966,Z1985,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z346,Z4101,Z346,Z346⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3452⟩,⟨Z591,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2375,Z3706⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1740 98),Z2732,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1008 82),Z2025,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z402,(R Z4118 u107 107),Z402,Z402⟩,(R u32 Z1202 32),Z2230,Z3505⟩,⟨Z625,(R Z1446 u96 96),Z2488,Z3764⟩,⟨(R u32 Z794 32),(R u34 Z1810 34),Z2794,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),Z1880,Z2922⟩,⟨⟨(R Z296 u66 66),Z4029,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1071,Z2057,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R u91 Z1277 91),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z667,(R u32 Z1516 32),Z2624,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),(R u98 Z1942 98),Z2989⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3351⟩,⟨⟨(R Z536 u27 27),Z4156,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u82 Z1328 82),Z2345,Z3649⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2682,Z3873⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R u18 Z973 18),(R Z2006 u111 111),Z3071⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R Z1178 u119 119),(R u59 Z2173 59),Z3463⟩,⟨Z604,(R u32 Z1407 32),Z2446,Z3724⟩,⟨Z779,Z1751,Z2753,Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1021,Z2031,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4122 u107 107),Z406,Z406⟩,Z1215,Z2241,Z3525⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),(R Z2538 u97 97),Z3774⟩,⟨Z805,Z1824,Z2804,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z890 18),Z1893,Z2932⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,Z1076,Z2064,Z3317⟩,⟨⟨Z498,Z4144,Z498,Z498⟩,(R u18 Z1293 18),Z2329,Z3614⟩,⟨Z671,Z1545,(R (R Z2642 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3973,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z948 91),(R u98 Z1949 98),Z3001⟩,⟨⟨Z335,Z4083,Z335,Z335⟩,(R u82 Z1119 82),(R u34 Z2135 34),Z3395⟩,⟨⟨(R u91 Z544 91),Z4160,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u82 Z1334 82),Z2358,Z3665⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1715 34),Z2697,Z3878⟩⟩,⟨⟨⟨Z194,(R Z3996 u107 107),Z194,Z194⟩,(R u18 Z984 18),Z2011,(R u59 Z3079 59)⟩,⟨⟨Z379,Z4110,Z379,Z379⟩,Z1182,(R u59 Z2186 59),Z3488⟩,⟨Z614,(R Z1418 u27 27),(R (R Z2460 u47 47) u64 64),Z3739⟩,⟨(R u32 Z783 32),Z1779,Z2762,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4014,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1037,Z2042,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1229 u96 96),Z2265,Z3542⟩,⟨Z645,(R u125 Z1491 125),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨Z812,(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3957,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z901 82),(R u34 Z1910 34),(R u125 Z2955 125)⟩,⟨⟨Z315,Z4055,Z315,Z315⟩,(R u18 Z1083 18),Z2077,Z3323⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u18 Z1303 18),Z2333,Z3618⟩,⟨Z695,(R Z1550 u96 96),Z2647,Z3852⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u91 Z960 91),(R (R Z1979 u47 47) u55 55),Z3016⟩,⟨⟨Z342,Z4093,Z342,Z342⟩,Z1129,(R u98 Z2151 98),Z3434⟩,⟨⟨(R Z560 u107 107),Z4164,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u91 Z1381 91),Z2369,Z3684⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z998 82),Z2017,Z3111⟩,⟨⟨Z398,(R Z4114 u107 107),Z398,Z398⟩,(R u32 Z1191 32),Z2224,Z3495⟩,⟨Z618,(R u91 Z1429 91),(R (R Z2484 u111 111) u128 128),Z3759⟩,⟨Z788,Z1799,Z2781,Z3916⟩⟩,⟨⟨⟨Z275,Z4020,Z275,Z275⟩,Z1051,Z2046,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u96 96),Z2269,Z3559⟩,⟨Z650,Z1500,(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨Z821,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3942,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 (R u1 Z836 1) 18),Z1874,(R u59 Z2914 59)⟩,⟨⟨Z288,Z4026,Z288,Z288⟩,Z1063,Z2054,Z3197⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1265 91),Z2281,Z3591⟩,⟨Z659,Z1510,(R u59 Z2603 59),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z909 82),(R u98 Z1936 98),Z2971⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,(R u82 Z1103 82),(R (R Z2114 u97 97) u107 107),Z3337⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,(R u82 Z1322 82),Z2342,Z3637⟩,⟨Z721,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2679,Z3861⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,Z970,Z1991,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z347,(R Z4103 u107 107),Z347,Z347⟩,Z1167,(R u98 Z2160 98),Z3458⟩,⟨Z595,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2376,Z3716⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R u125 Z2744 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1009 82),Z2027,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z403,(R Z4119 u107 107),Z403,Z403⟩,Z1211,Z2232,Z3517⟩,⟨Z628,Z1447,Z2512,Z3765⟩,⟨(R u32 Z796 32),(R u34 Z1811 34),Z2795,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),Z1881,(R u59 Z2926 59)⟩,⟨⟨(R Z298 u66 66),Z4030,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1072,Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4140,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1286,(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z668,Z1525,Z2630,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3970 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z2992⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3378⟩,⟨⟨Z539,Z4157,Z539,Z539⟩,(R u82 Z1329 82),Z2348,Z3653⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),Z2690,Z3874⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3993,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),(R u59 Z3073 59)⟩,⟨⟨Z374,Z4107,Z374,Z374⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2178 59),Z3464⟩,⟨Z608,(R u32 Z1411 32),(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨(R u32 Z780 32),Z1764,Z2755,Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,Z2039,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z411 1),(R Z4123 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2242,Z3536⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),(R Z2539 u97 97),Z3793⟩,⟨Z807,(R u98 Z1826 98),Z2859,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3954,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z891 18),Z1894,(R u125 Z2943 125)⟩,⟨⟨Z309,Z4051,Z309,Z309⟩,(R u18 Z1077 18),Z2065,Z3318⟩,⟨⟨Z501,Z4145,Z501,Z501⟩,(R u18 Z1296 18),Z2330,Z3615⟩,⟨Z681,Z1546,(R Z2644 u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,(R u98 Z1950 98),Z3003⟩,⟨⟨Z336,Z4085,Z336,Z336⟩,(R u82 Z1120 82),(R u34 Z2137 34),Z3399⟩,⟨⟨(R u91 Z546 91),Z4161,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1369 91),Z2359,Z3670⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1716 34),Z2699,Z3879⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3997,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z985 18),Z2013,(R u59 Z3080 59)⟩,⟨⟨Z384,Z4111,Z384,Z384⟩,(R u32 Z1184 32),(R u59 Z2190 59),Z3489⟩,⟨Z615,(R u91 Z1423 91),(R Z2461 u64 64),Z3741⟩,⟨(R u32 Z785 32),Z1791,Z2767,Z3913⟩⟩,⟨⟨⟨Z244,Z4015,Z244,Z244⟩,Z1038,Z2043,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u96 96),Z2266,Z3543⟩,⟨Z646,(R u125 Z1492 125),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨Z814,(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z902 82),(R u34 Z1916 34),(R u125 Z2956 125)⟩,⟨⟨Z317,Z4056,Z317,Z317⟩,(R u18 Z1087 18),Z2088,Z3325⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,(R u18 Z1305 18),Z2335,Z3619⟩,⟨Z717,(R u32 Z1617 32),Z2666,Z3854⟩⟩,⟨⟨⟨Z146,Z3978,Z146,Z146⟩,(R u91 Z961 91),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3439⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2370,Z3686⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z999 82),Z2019,Z3112⟩,⟨⟨Z399,(R Z4115 u107 107),Z399,Z399⟩,Z1192,Z2227,Z3496⟩,⟨Z620,(R u91 Z1430 91),(R (R Z2485 u111 111) u128 128),Z3761⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),Z2782,Z3917⟩⟩,⟨⟨⟨Z276,Z4022,Z276,Z276⟩,Z1052,Z2047,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2270 u107 107),Z3560⟩,⟨Z652,(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨(R Z824 u96 96),Z1850,(R (R Z2909 u119 119) u128 128),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
