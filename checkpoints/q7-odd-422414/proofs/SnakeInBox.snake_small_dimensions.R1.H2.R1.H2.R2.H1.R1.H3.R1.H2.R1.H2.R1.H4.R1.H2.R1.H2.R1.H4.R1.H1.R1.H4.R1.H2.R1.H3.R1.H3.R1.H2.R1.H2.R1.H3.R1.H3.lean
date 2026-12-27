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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138550143057966) (lf 155655) (lf 155655)) (lf 7583703087) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 114910844559501) (lf 133056342933606) (lf 114910844559501) (lf 114910844559501)) (lf 1414163272303001642) (lf 123709890863261) (lf 3277117)) (node (lf 18144022470681) (lf 126457663258823) (lf 132506789404873) (lf 3285391)) (node (lf 12416524455) (lf 114912858300615) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 1876035) (lf 5033287691) (lf 5033287691)) (lf 1080961229026328744) (lf 66526963769417) (lf 3547567)) (node (lf 15944596496403) (lf 68723570860061) (lf 123709890961617) (lf 3162439)) (node (lf 53328528744465) (lf 14027399305) (lf 1630361895557480490) (lf 3449251)) (node (lf 90068884532266470469812234) (lf 53331750412305) (lf 68727597867061) (lf 14630469662))) (node (node (node (lf 95118293049483) (lf 138552290541646) (lf 95118293049483) (lf 95118293049483)) (lf 4094107701) (lf 1558296054712647706) (lf 3473695)) (node (lf 17044376608787) (lf 4094042145) (lf 1876069) (lf 3211609)) (node (lf 368681) (lf 129206509478091) (lf 110016824868412175078228012) (lf 9664225296)) (node (lf 4094009357) (lf 132506252353741) (lf 2039929) (lf 13825064995))) (node (node (node (lf 96216999387275) (lf 136354475212896) (lf 96216999387275) (lf 96216999387275)) (lf 1515699) (lf 68725718605853) (lf 3309867)) (node (lf 85835946946058649289785356) (lf 1679561) (lf 13208337187768711561254) (lf 3309923)) (node (lf 56628003266567) (lf 7315496973) (lf 1657386792527921200) (lf 12482723864)) (node (lf 1360113478899384334) (lf 14698586323) (lf 1121530463204868280) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 3288670225) (lf 16443482325) (lf 16980484317)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107379) (lf 9298167940976811344076) (lf 3408193)) (node (lf 18144022437905) (lf 4899528713) (lf 136905372803273) (lf 3482023)) (node (lf 15637815465) (lf 936862535504150670) (lf 63228563054643) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 15101272277) (lf 3326221)) (node (lf 46731190542357) (lf 8389107741) (lf 123709823844560) (lf 3162443)) (node (lf 10805805200) (lf 8560262142083443769480) (lf 130307900137643) (lf 3391869)) (node (lf 102815948431499) (lf 62128917192777) (lf 136905641320629) (lf 15435874334))) (node (node (node (lf 112710479126669) (lf 126458467762266) (lf 112710479126669) (lf 112710479126669)) (lf 7852236853) (lf 121510733439179) (lf 3195173)) (node (lf 50031738724379) (lf 175925618933792) (lf 958565) (lf 3473755)) (node (lf 1384611) (lf 120410416439435) (lf 132507057873069) (lf 9664503824)) (node (lf 11611234445) (lf 123709085524113) (lf 8121032793) (lf 15033172003))) (node (node (node (lf 95667176464522) (lf 15704342629) (lf 95667176464522) (lf 95667176464522)) (lf 1515577) (lf 123709890978005) (lf 3506479)) (node (lf 6936696433977169445004) (lf 1876173) (lf 127558852821190) (lf 3211625)) (node (lf 127005338443943) (lf 14832771277) (lf 132507057856689) (lf 1875992)) (node (lf 97318524477583) (lf 1744981) (lf 2072795) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 97318524526737) (lf 14564352199) (lf 3195139)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 846779546229620890) (lf 1843297) (lf 3522881)) (node (lf 53328528793617) (lf 7047159881) (lf 9150634525732254580904) (lf 3342709)) (node (lf 32438747504683) (lf 1712209) (lf 134706483716307) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (lf 16308936883) (lf 16711885001) (lf 3375385)) (node (lf 14228357269) (lf 139100906021037) (lf 123709555343520) (lf 3408207)) (node (lf 352291) (lf 58829979639883) (lf 62129722712141) (lf 3539325)) (node (lf 8633913991695816810658) (lf 132505178595533) (lf 136905641074869) (lf 16643981342))) (node (node (node (lf 25840603766799) (lf 136354072559706) (lf 25840603766799) (lf 25840603766799)) (lf 12685090997) (lf 1810525) (lf 3326245)) (node (lf 50029859659787) (lf 811075) (lf 2007269) (lf 3375457)) (node (lf 1482921) (lf 1679437) (lf 139104127393965) (lf 131951059927056)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 13872496542763149099064) (lf 15435874339))) (node (node (node (lf 44531361898509) (lf 16241279077) (lf 44531361898509) (lf 44531361898509)) (lf 8120639529) (lf 139103053766869) (lf 3277107)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 127008761233574) (lf 3391851)) (node (lf 1384489) (lf 14832738445) (lf 1085497268139327664) (lf 16241279000)) (node (lf 96768768688270) (lf 5704933397) (lf 1990843) (lf 123156980039726)))) (node (node (node (node (lf 13423149193) (lf 138550948364346) (lf 13423149193) (lf 13423149193)) (lf 132503030849681) (lf 14497235142) (lf 3326211)) (node (node (lf 5570256915) (lf 138555109113976) (lf 5570256915) (lf 5570256915)) (lf 4094124061) (lf 1585320401323098144) (lf 3227973)) (node (lf 53328528777241) (lf 15638012103) (lf 58830516477995) (lf 3277175)) (node (lf 58827831894059) (lf 53331750412361) (lf 2007157) (lf 11677319198))) (node (node (node (lf 9887797121270329483274) (lf 128656685744206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825639475) (lf 1794139) (lf 3522845)) (node (lf 10330573015638421438472) (lf 1135011022429913260) (lf 133606435250403) (lf 3162451)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 68727060930637) (lf 9663922192)) (node (lf 4094009387) (lf 114912858284177) (lf 991347) (lf 12482723875))) (node (node (node (lf 43432789794827) (lf 126458870415456) (lf 43432789794827) (lf 43432789794827)) (lf 16443220149) (lf 53332555816989) (lf 3326247)) (node (lf 119857237680266) (lf 630857) (lf 7047274535) (lf 3490145)) (node (lf 1876149) (lf 6241787981) (lf 9298226494919463764140) (lf 10469212184)) (node (lf 1433647) (lf 63228026200147) (lf 136904835801273) (lf 16107044899))) (node (node (node (lf 88520417992841) (lf 16912449637) (lf 88520417992841) (lf 88520417992841)) (lf 16711622825) (lf 139103053766813) (lf 3359035)) (node (lf 1288047087694594062) (lf 13893181639) (lf 62129454243881) (lf 3244397)) (node (lf 3825606697) (lf 1504246261309063238) (lf 1990771) (lf 10940022812)) (node (lf 3288719405) (lf 6241820693) (lf 1135040162709586106) (lf 128654538260526))))) (node (node (node (node (node (lf 286727) (lf 12482797626) (lf 286727) (lf 286727)) (lf 62125695688721) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 114910844690577) (lf 136354877866086) (lf 114910844690577) (lf 114910844690577)) (lf 1414163272303001626) (lf 139103322218653) (lf 3326269)) (node (lf 18144022470673) (lf 1646665) (lf 132506789404841) (lf 3375473)) (node (lf 11342766217) (lf 114912858300559) (lf 7718330451) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 15435874371) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328720) (lf 53332287234073) (lf 3383707)) (node (lf 29138736029715) (lf 8389107765) (lf 123709890961569) (lf 3211591)) (node (lf 6509830169) (lf 15638143177) (lf 15906726115) (lf 3187075)) (node (lf 102816082665643) (lf 62127843434513) (lf 112434528969722038816768052) (lf 15033171998))) (node (node (node (lf 112710479093899) (lf 123159932829786) (lf 112710479093899) (lf 112710479093899)) (lf 3825639445) (lf 1558296054712582170) (lf 3490079)) (node (lf 32437673631771) (lf 175925887434800) (lf 827491) (lf 3277145)) (node (lf 434217) (lf 113813212455051) (lf 110016824881924623227781164) (lf 113259361976336)) (node (lf 7315365933) (lf 123709085556881) (lf 8121131113) (lf 13825761358))) (node (node (node (lf 113809185431691) (lf 138553498501216) (lf 113809185431691) (lf 113809185431691)) (lf 1515687) (lf 68725987057749) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 128108608643271) (lf 3342691)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 1657386792527724592) (lf 13825064984)) (node (lf 1360112928808026126) (lf 16309199059) (lf 136904768684216) (lf 16644333688)))) (node (node (node (node (lf 1327242) (lf 12483076154) (lf 1327242) (lf 1327242)) (lf 7583703081) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107371) (lf 9298167940976811344028) (lf 3440961)) (node (lf 2214846489) (lf 5973352521) (lf 136905372803241) (lf 3506545)) (node (lf 15637881001) (lf 114363102478478) (lf 16443662563) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 16643981379) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 16711885013) (lf 3457297)) (node (lf 10182981059645284720658) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 3195211)) (node (lf 15033704604) (lf 1663051) (lf 1062978719843958954) (lf 3416479)) (node (lf 102816082649227) (lf 53331750363153) (lf 134706483601589) (lf 15704342558))) (node (node (node (lf 112711552966797) (lf 128657491050586) (lf 112711552966797) (lf 112711552966797)) (lf 7852171285) (lf 14832853203) (lf 3227941)) (node (lf 32437673615379) (lf 581699) (lf 1876195) (lf 3490139)) (node (lf 1417379) (lf 129206509461643) (lf 139104396091597) (lf 15369109520)) (node (lf 15906218155) (lf 132505178546321) (lf 8121032761) (lf 15033720928))) (node (node (node (lf 113259362508938) (lf 15705350250) (lf 113259362508938) (lf 113259362508938)) (lf 3825639449) (lf 123709890977997) (lf 3522863)) (node (lf 8117288054694580748428) (lf 1876181) (lf 127558852821158) (lf 3309929)) (node (lf 15503532199) (lf 15906513101) (lf 132506789224625) (lf 15435874328)) (node (lf 96218744414351) (lf 5973385299) (lf 2072763) (lf 11677491246)))) (node (node (node (node (lf 40133852209159) (lf 131953878499386) (lf 40133852209159) (lf 40133852209159)) (lf 132503030849709) (lf 1777875) (lf 3227907)) (node (node (lf 3422724115) (lf 138554572243056) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 53332555800657) (lf 3547567)) (node (lf 6509830175) (lf 99135754527527676485877768) (lf 9150666052578913616040) (lf 3162487)) (node (lf 58827026571307) (lf 53331750412365) (lf 134706483585203) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 13825253454) (lf 13624369291) (lf 13624369291)) (lf 16308986035) (lf 136904298930389) (lf 3424537)) (node (lf 14228553877) (lf 139100905971869) (lf 1013430876934635680) (lf 3457359)) (node (lf 417827) (lf 50033081278475) (lf 62129722712109) (lf 3383707)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 9298276040563618513108) (lf 16912449566))) (node (node (node (lf 43432789811215) (lf 138553095848026) (lf 43432789811215) (lf 43432789811215)) (lf 12416622741) (lf 53332555817045) (lf 3162407)) (node (lf 50031738740763) (lf 598083) (lf 1892455) (lf 3408225)) (node (lf 1876137) (lf 5436448843) (lf 9298240007368016167116) (lf 133050571571216)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 136905641238745) (lf 15436374118))) (node (node (node (lf 44533509398541) (lf 16242221170) (lf 44533509398541) (lf 44533509398541)) (lf 8120639513) (lf 121510733455517) (lf 3309875)) (node (lf 8117414157133615890572) (lf 43435608825863) (lf 1908841) (lf 3457387)) (node (lf 3288670247) (lf 15906480269) (lf 132506990543024) (lf 16643981336)) (node (lf 96768768655502) (lf 6241853525) (lf 1925339) (lf 11677769774)))) (node (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 1777753) (lf 3350935)) (node (lf 5570453523) (lf 8389107771) (lf 1585320401323032608) (lf 3260741)) (node (lf 2214830097) (lf 13490512009) (lf 1630362445917470794) (lf 3309943)) (node (lf 58827831861259) (lf 62127843434569) (lf 68727329415253) (lf 12482723870))) (node (node (node (lf 86321394720907) (lf 131955220676686) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 51133398212635) (lf 3359007)) (node (lf 10330573028833030774804) (lf 1135011022429913244) (lf 1053968771944571042) (lf 3277139)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 68727060930605) (lf 10939924496)) (node (lf 7315234859) (lf 132506252353743) (lf 991335) (lf 12483584058))) (node (node (node (lf 25840603750407) (lf 128657893703776) (lf 25840603750407) (lf 25840603750407)) (lf 16443154581) (lf 68725718605909) (lf 3162411)) (node (lf 119859250954395) (lf 696393) (lf 6913024071) (lf 3514795)) (node (lf 1026919682631073954) (lf 7315529805) (lf 9298240007367613317292) (lf 245784)) (node (lf 26941189349391) (lf 50033483997203) (lf 136905574121688) (lf 16107462768))) (node (node (node (lf 97317584773263) (lf 16913309820) (lf 97317584773263) (lf 97317584773263)) (lf 136351858458792) (lf 139103322218709) (lf 3391803)) (node (lf 157232310509582) (lf 127007486189767) (lf 62129453998121) (lf 3260781)) (node (lf 7046832169) (lf 1504246261309063182) (lf 7852679267) (lf 95667980976156)) (node (lf 3288719401) (lf 14564368595) (lf 2072701) (lf 131953073193006))))) (node (node (node (node (node (lf 548871) (lf 113262180548666) (lf 548871) (lf 548871)) (lf 3288702993) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1414163272302936090) (lf 139103053717661) (lf 3350935)) (node (lf 2214846493) (lf 5973286983) (lf 136904835915977) (lf 3408241)) (node (lf 15637749927) (lf 114912858267791) (lf 7718330419) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 15704342595) (lf 10403029131) (lf 10403029131)) (lf 1080961229026295952) (lf 66526963769369) (lf 3293449)) (node (lf 46730922074131) (lf 4094009373) (lf 123709890896033) (lf 3342663)) (node (lf 6509830161) (lf 14564270217) (lf 130307900334251) (lf 3219847)) (node (lf 96218878664843) (lf 62128917192781) (lf 139104933028083) (lf 827422))) (node (node (node (lf 112711552835723) (lf 14630559834) (lf 112711552835723) (lf 112711552835723)) (lf 7852204085) (lf 12765561280206010400794) (lf 3522847)) (node (lf 50029859676187) (lf 175925887434784) (lf 860261) (lf 3359067)) (node (lf 434221) (lf 120410282221707) (lf 139104396091627) (lf 119856431841296)) (node (lf 11879686315) (lf 132505178579089) (lf 8121131097) (lf 14630469667))) (node (node (node (lf 113811198713999) (lf 15435874405) (lf 113811198713999) (lf 113811198713999)) (lf 1466535) (lf 68725987057741) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 128108608643239) (lf 3359079)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 1657386792259289136) (lf 14630469656)) (node (lf 97318524510375) (lf 16309248211) (lf 2072819) (lf 16912449571)))) (node (node (node (node (lf 2617319431) (lf 15369453626) (lf 2617319431) (lf 2617319431)) (lf 7583703057) (lf 16443416725) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 138554169589866) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824107) (lf 9298167940976811278492) (lf 3473729)) (node (lf 53328528793625) (lf 7047094345) (lf 136904835670185) (lf 3539313)) (node (lf 15637749897) (lf 114363102445710) (lf 16443662547) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (lf 11289920812058490978322) (lf 15101272265) (lf 3424531)) (node (lf 10182981059645553156114) (lf 103916399665309) (lf 123709823844512) (lf 3342667)) (node (lf 15033704592) (lf 50033081294923) (lf 1941613) (lf 3473789)) (node (lf 129205167055019) (lf 62128917192721) (lf 139104933028053) (lf 16107044894))) (node (node (node (lf 1171471) (lf 131956025983066) (lf 1171471) (lf 1171471)) (lf 12685058227) (lf 14698569931) (lf 3260709)) (node (lf 50029859659795) (lf 614467) (lf 1908965) (lf 3539291)) (node (lf 1482915) (lf 981897982156300426) (lf 139104396091565) (lf 126453501706256)) (node (lf 12685025453) (lf 132506252353681) (lf 8120901689) (lf 1335397))) (node (node (node (lf 113261375774858) (lf 16107044965) (lf 113261375774858) (lf 113261375774858)) (lf 8120639541) (lf 139103322218715) (lf 3211569)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 1044962122311188646) (lf 3342697)) (node (lf 15503581351) (lf 14027432077) (lf 132506990739664) (lf 15704342552)) (node (lf 792729753094504590) (lf 6241820755) (lf 1990891) (lf 113261375242286)))) (node (node (node (node (lf 9740205152083120300038) (lf 133053390143546) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524493969) (lf 1777863) (lf 3260675)) (node (node (lf 5570207763) (lf 136355683172466) (lf 5570207763) (lf 5570207763)) (lf 4094124085) (lf 53332287299617) (lf 3178821)) (node (lf 18143888220177) (lf 14027399367) (lf 1925227) (lf 3211639)) (node (lf 58827831877675) (lf 62127843434573) (lf 16309313747) (lf 286750))) (node (node (node (lf 13624500363) (lf 15369617486) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105250) (lf 136904298930377) (lf 3522841)) (node (lf 48932092846101) (lf 139100905906333) (lf 1859683) (lf 3490127)) (node (lf 811043) (lf 58829174300683) (lf 68726792478797) (lf 9663873040)) (node (lf 1417261) (lf 123709085573321) (lf 9150688575524852891828) (lf 11677319203))) (node (node (node (lf 43433863553039) (lf 15033213024) (lf 43433863553039) (lf 43433863553039)) (lf 16443187381) (lf 53332555817037) (lf 3211559)) (node (lf 102814874558603) (lf 630851) (lf 7047274595) (lf 3440993)) (node (lf 1482925) (lf 6241755211) (lf 9298240007368016167084) (lf 136349106503696)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 82209907429036952849072140) (lf 16643981413) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11511308765289616048152) (lf 139103053766861) (lf 3326259)) (node (lf 18144022454287) (lf 56630151012359) (lf 66528037642343) (lf 3506539)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 132506722107568) (lf 16912449560)) (node (lf 96218677297294) (lf 7852466261) (lf 1925307) (lf 15369355310)))) (node (node (node (node (lf 1812062219) (lf 14630469699) (lf 1812062219) (lf 1812062219)) (lf 132503030800529) (lf 66526963769429) (lf 3482023)) (node (lf 10109185075051814354963) (lf 68723570860085) (lf 1585320401054597152) (lf 3293509)) (node (lf 6509830173) (lf 14564335817) (lf 1630362445917470762) (lf 3342711)) (node (lf 90067113590792198824411146) (lf 44535523123217) (lf 68727329415221) (lf 548894))) (node (node (node (lf 95117487743115) (lf 133054732320846) (lf 95117487743115) (lf 95117487743115)) (lf 3557187605) (lf 50033349713947) (lf 3408159)) (node (lf 10330573028833030774792) (lf 1135011022429847708) (lf 1089997568963535010) (lf 3293523)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 68726792233005) (lf 95667175669776)) (node (lf 4094042157) (lf 123709085573265) (lf 942183) (lf 548899))) (node (node (node (lf 43432789794823) (lf 131956428636256) (lf 43432789794823) (lf 43432789794823)) (lf 9002857885867424759956) (lf 68725718605901) (lf 3195179)) (node (lf 119859250946186) (lf 696397) (lf 6913024039) (lf 3539297)) (node (lf 1368103) (lf 5436448781) (lf 1974385) (lf 1335320)) (node (lf 1360113478899417126) (lf 63228026183699) (lf 136905574121656) (lf 16241279011))) (node (node (node (lf 114909770817679) (lf 128658296356966) (lf 114909770817679) (lf 114909770817679)) (lf 1531963) (lf 123709890928797) (lf 3506491)) (node (lf 157232243359758) (lf 15503794375) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 7046897705) (lf 1504246261309030414) (lf 7852679251) (lf 102265050841116)) (node (lf 62125695688745) (lf 14832804051) (lf 68726792364093) (lf 133052584837166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7583703085) (lf 14564368533) (lf 16980549853)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1414162721943142426) (lf 139103053652125) (lf 3375425)) (node (lf 53328528793629) (lf 7047028807) (lf 136904835915945) (lf 3457393)) (node (lf 12416589993) (lf 114363102478534) (lf 7718199347) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 16107044931) (lf 11476770955) (lf 11476770955)) (lf 1080961228892078224) (lf 12691900403601361141784) (lf 3293453)) (node (lf 29139004497941) (lf 8389107757) (lf 123709622460577) (lf 3424585)) (node (lf 123705863938193) (lf 15638012041) (lf 15906726059) (lf 3375485)) (node (lf 129204361732267) (lf 53331750395921) (lf 136905641320661) (lf 1875998))) (node (node (node (lf 95118293082253) (lf 15369715802) (lf 95118293082253) (lf 95118293082253)) (lf 4094074901) (lf 1558295504352788506) (lf 3178789)) (node (lf 50029725442067) (lf 175925887369248) (lf 893029) (lf 3391835)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 132507057873101) (lf 123154966773776)) (node (lf 12684992683) (lf 132506252353737) (lf 8121131065) (lf 14631067738))) (node (node (node (lf 113811198697611) (lf 15436914790) (lf 113811198697611) (lf 113811198697611)) (lf 12349489318) (lf 68725987057693) (lf 3457327)) (node (lf 85837127663781805736230924) (lf 1745101) (lf 128108608413863) (lf 3178857)) (node (lf 11745435815) (lf 15906480331) (lf 132507057856721) (lf 15033171992)) (node (lf 97318524510351) (lf 133055538430163) (lf 2072811) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 91882494582086001678942224) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 133057014022256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824091) (lf 9298154428528259072156) (lf 3506497)) (node (lf 2214846481) (lf 5436416009) (lf 8855486620552901755048) (lf 3309941)) (node (lf 1400875) (lf 113813011087502) (lf 16443662515) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 12550840499) (lf 16711950553) (lf 3277077)) (node (lf 12080873621) (lf 103916399599773) (lf 123709823778976) (lf 3359055)) (node (lf 319523) (lf 58829174317131) (lf 68727060930667) (lf 3506557)) (node (lf 129204361715851) (lf 123709085573325) (lf 139104933028021) (lf 16241279006))) (node (node (node (lf 17043571204103) (lf 133055537627226) (lf 17043571204103) (lf 17043571204103)) (lf 16443154611) (lf 990912328639266970) (lf 3309861)) (node (lf 32437673615371) (lf 680003) (lf 1941733) (lf 3318163)) (node (lf 1417385) (lf 1053962173263995018) (lf 132507057627309) (lf 128652524994576)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 66527500640313) (lf 1876131))) (node (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 3825541145) (lf 123709890977949) (lf 3162419)) (node (lf 8117414157133615939724) (lf 1630279) (lf 127558852591782) (lf 3359083)) (node (lf 1035923583082487970) (lf 15906611405) (lf 132506990739632) (lf 16107044888)) (node (lf 96768768688294) (lf 7852433491) (lf 1990875) (lf 119858445107246)))) (node (node (node (node (lf 11275468937) (lf 136351925076026) (lf 11275468937) (lf 11275468937)) (lf 132503030849705) (lf 1728711) (lf 3293443)) (node (node (lf 3422773267) (lf 138554706460786) (lf 3422773267) (lf 3422773267)) (lf 4094124077) (lf 1585320401323098192) (lf 3195205)) (node (lf 2214830105) (lf 14564270279) (lf 59930564976683) (lf 3252619)) (node (lf 32438747488267) (lf 44535523155985) (lf 1099011914909499570) (lf 1335326))) (node (node (node (lf 7453250302387237781643) (lf 126457662455886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 1117015867454554312) (lf 3391773)) (node (lf 48932092846089) (lf 851282596235411612) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 1368227) (lf 58829979607051) (lf 68726792478765) (lf 85771570872336)) (node (lf 3288703019) (lf 132505178595529) (lf 9298262528114529304756) (lf 11678277678))) (node (node (node (lf 25840603750411) (lf 15369764960) (lf 25840603750411) (lf 25840603750411)) (lf 12685058197) (lf 68725987057755) (lf 3309863)) (node (lf 120407060603019) (lf 696387) (lf 7047274567) (lf 3473761)) (node (lf 1876141) (lf 7315497035) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 8707709976289488486540) (lf 1728595) (lf 136905641107641) (lf 15704809578))) (node (node (node (lf 82209907429036952849072136) (lf 16644874360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711622837) (lf 121510733389981) (lf 3211577)) (node (lf 157232310509594) (lf 12027736542807803314182) (lf 62129454243913) (lf 3539307)) (node (lf 7046766631) (lf 1695823) (lf 1085497268139327664) (lf 10469228572)) (node (lf 1450033) (lf 5973385237) (lf 1794235) (lf 126455514972206)))) (node (node (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (lf 797232803100295312) (lf 53332287332377) (lf 3514795)) (node (lf 1220629) (lf 68723570860077) (lf 12986944727638820388896) (lf 3342661)) (node (lf 2214797329) (lf 15638077641) (lf 1630362445917274154) (lf 3424633)) (node (lf 90068884478223274941366282) (lf 62128917192783) (lf 68727597867093) (lf 13825064990))) (node (node (node (lf 112709673787531) (lf 136353267253326) (lf 112709673787531) (lf 112709673787531)) (lf 7852171315) (lf 1558296054712647754) (lf 3440927)) (node (lf 1269787) (lf 4094107697) (lf 1089999767986790562) (lf 3342675)) (node (lf 368675) (lf 120410416455883) (lf 110016382146554406048989228) (lf 102264245534736)) (node (lf 3288702989) (lf 132505178595473) (lf 205616728391782) (lf 1335363))) (node (node (node (lf 43433863667727) (lf 133055940280416) (lf 43433863667727) (lf 43433863667727)) (lf 12416606375) (lf 51133398229021) (lf 3244331)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 6912794663) (lf 3195235)) (node (lf 56628003282983) (lf 7315628109) (lf 1657386792527921232) (lf 11677319192)) (node (lf 1360113478899417102) (lf 12470512450370236071954) (lf 136905573990584) (lf 16241680498))) (node (node (node (lf 114910844559503) (lf 131956831289446) (lf 114910844559503) (lf 114910844559503)) (lf 33539064422427) (lf 139103322218701) (lf 3522875)) (node (lf 1318945) (lf 15503843527) (lf 136905372803303) (lf 3342701)) (node (lf 11879653543) (lf 1504245711217672206) (lf 7852679219) (lf 10469531676)) (node (lf 3288719377) (lf 16443416787) (lf 1711436585663037532) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150244dc3e50831 0x80439e489d898e 0xe7c1bc489f841a 0x22442dd887e9143) (w 0x229618e82ec9147 0x229e1c783150715 0x1b92454c89f0ac9 0x1ccc31d46e58e66)) (q (w 0x1a1a456c6871157 0x22b416348af8e66 0x22ce06980f69163 0x21443d888170226) (w 0x22de2dd876a916b 0x22e642c85bb10c1 0xe2a45dc02d00d1 0x1a4245ec0650766))) (q (q (w 0x230616488bf8c42 0x190c164861f0d1d 0x1c7e390871e9187 0x13a2462c0d31011) (w 0x1ccc33148c78972 0x232e089849c9193 0x233642480d3101d 0x3ec467c8ab0da1)) (q (w 0x19e6399867891a3 0x234e43f83ad0e99 0x23563d683ad0e71 0x51c34e86cf0c9d) (w 0x216246cc2df11af 0x22bc33148db8b76 0x144a46fc2c911bb 0xd8c45248e1830a)))) (q (q (q (w 0x16ec43e48e3871a 0x239e399870291cb 0x23a61d983b905d9 0x1be2475c6210c89) (w 0xb7c2a086990e2e 0x6b60d681f48a83 0xb22476c8c90e05 0x1c2432048ef8402)) (q (w 0xa643c648f18cce 0x203c2dd881691e7 0xeb4090849c91eb 0x23e606980f891ef) (w 0x22a2471c8e3071d 0x6640ef48fb89ea 0x23fe3cc879b11fb 0x2406089810f0e8d))) (q (q (w 0xb2424e85cf0ac9 0x173e34386d10e06 0xe32481c2ff1091 0x1c8c3374905877a) (w 0x19be0a3822d0c8e 0x241e18c84e70a21 0xb0a484c343070d 0xdac2b7490b8536)) (q (w 0x23c407c490d8aea 0x244633c8686921f 0x782489c5450ad9 0x3ec320861d0cce) (w 0x245e0b684ea922b 0x246616388ad01f5 0x1b4a48dc8d10935 0x12c248ec7290e56))))) (q (q (q (q (w 0x188c393491f8776 0x248e36d86d89243 0x249e24d89258d1e 0x1c243594929858e) (w 0x188c33181e08d67 0x24ae16386638d0e 0x24b631186af06f9 0xf1c258492f8da2)) (q (w 0x24ce36d86b49263 0x7841be89358cd2 0x24e6490863a926f 0x1a2249dc8cf0935) (w 0x126a49ec7290e56 0xb1a49fc61f0db2 0x250636c861f0d1e 0x1b444a1c7330d89))) (q (q (w 0x251e30f867c928b 0x18f44a4c72b0cf5 0x251e4a386ca9297 0x1c9a3e3c7c70015) (w 0x1f9c005494d9286 0x1f2e3e5800a929f 0x19323ddc7bb0015 0x2ac0a3862f0e02)) (q (w 0x11ec1da82ec8157 0x254625684b108fe 0xbb24a9c2ff070d 0x199a23fc47f08f6) (w 0xebc17649558c3a 0xbb43e7800a92af 0x18ee473863a8f9f 0x25662b286210e19)))) (q (q (q (w 0x188433546918d22 0x257623a82ec92b7 0x190a394c72b0e51 0x1c9432446438c3e) (w 0xb7a33bc1470cee 0x1f9c0ad495f8d2a 0x186c32847e790f6 0x90c46b461b828e)) (q (w 0x16942ef465185be 0x25862a5856c91af 0x1aba4b1c92d0d0d 0x1ccc35749219242) (w 0x1b1a4b3c6d112cb 0xf0425449698e56 0x16b4284847f05da 0x224a4b5c5df0bc6))) (q (q (w 0xe324b6c88509fe 0x16942ed496f85fe 0x25ce1be879e92e3 0xdf44bac6b30c81) (w 0x1ad407d897292ef 0x19a430e861f0c82 0xbc034461f8cce 0xbb2333c38d070e)) (q (w 0x1ad6257838706ca 0xd9423580db006d 0x25ce0b684ee81b7 0x1e4a4bcc16d03e9) (w 0x1e224bdc29b0532 0x20524bec80f0532 0x20024bfc78f0532 0x3ea4c0c77b0552)))))) (q (q (q (q (q (w 0x19dc13a49839186 0x1edc005427590ea 0x1ede3e1800a8cef 0x1f0e3c280c51085) (w 0x19c4c2c1ab03e1 0x5be09b816e930f 0x15cc2b7831f0a21 0x93c2c782349313)) (q (w 0x1ea406187888b1f 0x13442ee498b901e 0xc8c2ba498d899a 0xd8c1ea498f863a) (w 0x26461c6838f063a 0x210a4c9c61d0e0d 0x26563c2886308c2 0x156e267836b0ab5))) (q (q (w 0x265e17182e707a9 0xa124ccc7330ddd 0xb224cdc2a10332 0x198c164499d83fe) (w 0x23b64768560933f 0xe3c4d0c363069d 0x239c37749a3871a 0x87a4d2c51d0ac2)) (q (w 0x24f416249a7830e 0x26ae26785589353 0x191c4d6c7230c19 0x15ca4d7c147000e) (w 0x6640f149b183ee 0x77c46e82c69367 0x183c3068006936b 0x183e377851e8c1b)))) (q (q (q (w 0x183a377c7290e09 0x2444163460f8c46 0x26e60e281b2936f 0x19ec4ddc72b0cc9) (w 0x26f648882c48cf7 0x1ffa488c9110509 0xbb24dfc8170332 0x188433f49c1876e)) (q (w 0x4f426584bc8c43 0x19fe33c8726897b 0x1a32357c8e70d5d 0xb2430ec7070c3a) (w 0x2572473c5630e0f 0x23b40ef447188e2 0x1bce38486f291db 0x25760e381cd03e1))) (q (q (w 0x147a4e1c17f03e1 0x1cac37849c58332 0x1bc64dd86f0938f 0x1a5435cc7230d71) (w 0x1aa639186a89377 0xce616f83390d2a 0x23a4e4c3bb0951 0x7fc3a849cb864a)) (q (w 0x76410089cd8ff6 0x273644f89cc939f 0x176a4e8c52f0c09 0x14bc2b149d389e6) (w 0x275e17f838e93ab 0xbb24ecc2f905d9 0x11a425449db88d6 0xbe41c349dd8852))))) (q (q (q (q (w 0x27860aa822693bf 0x15b42b981890a21 0x279620282ec93c7 0x279e214842d05d9) (w 0x26c24f4c43505d9 0x53c13d49eb8a5a 0x27be1fe82ec93db 0x176c2f182550b6d)) (q (w 0x276e23489da93e3 0x88e112814f0445 0x89627985990bb5 0x9a44f9c4f30bc5) (w 0x177c0c5850e93eb 0xed44ab49f78bb6 0x27e61dd838692af 0x2a335c9590cd5))) (q (q (w 0x1c9c302475d8eba 0x26b434a46238c46 0x2a34ac2df000e 0xf1c17641498292) (w 0x176c26889f092b3 0x12c41b484ac935b 0x12bc18e84ac93f7 0x12ee26584ba93fb)) (q (w 0x12324a0c9410931 0x1272245c48b05ce 0x1b6c385448d875a 0x176c0c585de93ff) (w 0xda41b880889403 0x281646784989407 0x3e2503c72b0c79 0xccc34a4a099296)))) (q (q (q (w 0xc54277432d865a 0x252c1424a0b863e 0x283e15482c4941b 0x12a4256812707a5) (w 0x1562508c2e705c6 0x188c362455986de 0xdec4b384968c47 0x14bc28d4a13873e)) (q (w 0xc6e18d8018942b 0x1b1a50bc4ff0ae9 0x110c45986c7940e 0x10cc4f44a0781a6) (w 0x25661e0895893d3 0x286619880c50885 0x15d42b681d10ab1 0x17cc2f683e69437))) (q (q (w 0x287e467849c943b 0x14c1d08a2181f2 0x289606180f69447 0x40e39a81030eb1) (w 0x110a047c019011d 0x270c0fa4a2788ae 0xcc015838a9387 0x28ae4a284989453)) (q (w 0x227c1644a2d8882 0x186434286ac945f 0x1b62356c0070676 0xea42af46d993fe) (w 0x259c1bc49ff89ee 0x25d407d4a31893a 0x3da51ac37b1467 0xe7c2af4a1f943e))))))) (q (q (q (q (q (q (w 0x28e62dd87f6946f 0x140c2754a3b8ffe 0xe6424e4a3d82d6 0x29061cf87fa947f) (w 0x290e2d385bb0ffd 0x181234fc69f05bd 0x48c1628a45927a 0x13407d4a478536)) (q (w 0x292e2b385da9493 0x1b74526c8bf141d 0x2946150877a949f 0xa0a527ca4f0931) (w 0x1b6424b4a538542 0x1abc2af4a558abe 0x106252bc39f1142 0x9e42f14a598602))) (q (q (w 0x29761cf856294b7 0x12a252fc42f13ed 0x5bc1334a61885e 0x29964a2849a94c7) (w 0x299e1b7836b0951 0x141c27581810bc5 0x29ae0b584ea94d3 0x1a6416f4a6d8a0e)) (q (w 0x157c37785fe8d33 0x29c62e485c514df 0x238627488e109e1 0x176a539c5c70c01) (w 0xffc2ed4a7589fe 0x29e6368849a94ef 0x180a53dc0d3050d 0x6142874a7d9302)))) (q (q (q (w 0x2a06093873c94ff 0x12ca541c0d30885 0x2a161c883a31502 0xb7a543c4370831) (w 0x45c162469d8d3a 0x10bc52c4a8984e6 0x1a4c32280fa9517 0xdec4b3849a8c8b)) (q (w 0x259e1d0811100a6 0x12724ddc9bb05bd 0x1b6c365492f925e 0x1b6e45786c48d97) (w 0x1d7a457c42914b1 0xbfc20c4a8d84e6 0x2a4633f8602951f 0x29f2549c4ff0ad9))) (q (q (w 0x110436287330e4e 0x1b16400877b018a 0x3e2399c05301f1 0x624bbc05312ee) (w 0x4f425d41838306 0x8d609d82348977 0x16d22d9c4d10b65 0x13442db45b589a2)) (q (w 0x12fe09e84be8b6f 0x6ca0d8c1390361 0x133448341b38272 0x155e2678556920f) (w 0x144a287c4cd0a1d 0x133c2a94513899a 0x155626785548aa7 0x163a288c4cd0a21))))) (q (q (q (q (w 0x4e44dc458f8276 0x67e098819e9373 0xcf217bc2cb05ed 0xb3419d433d859a) (w 0x68609881a08677 0x168a27ec4c509f9 0x4cc11645a38992 0x58e0978162845b)) (q (w 0x14fa2a1c4c70a85 0xb3c1ef453f898e 0x676098819c87bf 0x12da0b2c12f02c9) (w 0x4cc33744b7826a 0x9d63f082748cdf 0x1ab2508c47d1421 0x120406d46ad859a))) (q (q (w 0xcb6166832c81b7 0x22ca4b5c98d12d5 0x185c0034a7d8212 0x186630c80068c2f) (w 0x1a308c611000d 0x185400346138c26 0x276316809c800f 0x51a30ac647028d)) (q (w 0x192c0a3462d8c92 0x192632681468c8f 0xb7a0a3c64f028d 0x1a6c16f464b8d2e) (w 0xc4e353831285bf 0x16fa326c7190b7d 0x1c6c2df464f8e2a 0x1a6e38e85be8d2f)))) (q (q (q (w 0x18da2dfc7130b7d 0x1c8431946378e56 0x276390809c8c67 0x18aa189c7210625) (w 0x1a4c31a462b8e12 0x18e634986388c6b 0x194a349c7230d41 0x1c8c32d46538e46)) (q (w 0x16fe39185be8cb7 0x1972350c7250dbd 0x1c94355465d8e4a 0x184639286108d4f) (w 0x192a316c7250c59 0x1c5c309464b8e4a 0x191e38b86468c27 0x1bea34cc7170d31))) (q (q (w 0x1c0400346ab8e02 0x19263808648800f 0x189216fc70105bd 0x1b3c31346258d9e) (w 0x1af636786bc8c4f 0x1a7230bc6cf0c2d 0x1a14314469d8d9e 0x196634286588c53)) (q (w 0x1a0a33ac6850ce9 0x1a1430c46838d0a 0x4de09b800a8c33 0x2a0a6c14d0015) (w 0x4e4005413d827a 0x4ee09d800a8273 0x2a0a5c14b0015 0x1f3400546858f7e)))))) (q (q (q (q (q (w 0x1b7e3cb800a8d9f 0x2a37dc7d30015 0x1f6c00547018fbe 0x1c4e3bc800a8e13) (w 0x2a38ac7e30015 0x1cec00547178fae 0x26004815a8017 0x56e26182d1096d)) (q (w 0x241a25bc4cb097d 0xdc406d44bf830a 0x1c660888a2281b7 0x15d238dc9690d61) (w 0x26ac0e8814f0a22 0x1c860648a528e3b 0x28ec391c2610bbd 0x165c3fa82ed0852))) (q (q (w 0x1fdc52185ed0976 0xbb41f187f505da 0x19fc30047258fea 0x1cee004813a8e57) (w 0x1dea3bcc2990589 0x114424084410192 0x1c8415089b68f2f 0x12042b9877b03ee)) (q (w 0x3fc1e084a906de 0x10bc3fa89fb13ee 0x17c411488010fd2 0x1c9425d85970bca) (w 0x1efe51d85ed0fde 0xa1422285170c09 0x1a2433c89430e52 0xa8406482c70d0e)))) (q (q (q (w 0x17c42b987e903ee 0x120423f877b1002 0xf04254845106de 0x1fd44fd89f701fe) (w 0xf5c2f687f90e4a 0x1fbc51d87bf085e 0x1efe1b78572888b 0x29623e6c2730591)) (q (w 0x19ca3e9c4a9075e 0xfc411683df0d7a 0x8f404989430f2e 0x18e431080e30e42) (w 0xa8430187310e4e 0x1144240877b0192 0x27ec3e980ff0fde 0x20042cc87250af2))) (q (q (w 0x1fa42228a3b0b4a 0x294430140938be2 0x24a11ec4510902 0x158a049ca3b085e) (w 0x24a1f8c2c70c3a 0x24e2f784450b1a 0xdfc222c97501f1 0x1e5e017834e8e4b)) (q (w 0x26aa3e9c38d070e 0x1f5e2b6857503a2 0x158a3edc6c7088d 0xe441de87df913e) (w 0x241e153861a8fc7 0x12c407f8a070f31 0x106417783790722 0x32422186c90d66))))) (q (q (q (q (w 0x100c23e83fd0ef6 0x26de19887e908a2 0x324302894d0885 0x29d2511c2a108c2) (w 0x22cc3cc4a3b8b4e 0xde435b88eb1487 0x3fc1f1841905de 0x10a425484ad0722)) (q (w 0x1fe43f68331136e 0x1fa43fa82ed0bda 0x26de2f787ef0be2 0xb1a528c3fd151d) (w 0x18741634a5383ee 0x227c3f18a958536 0x2a5e3fd852f077a 0x12a425689c901fe))) (q (q (w 0x10a440087f914a2 0xbb404985ed136e 0x17c43f485e50fea 0x29462308a18936f) (w 0x146c17784b511c1 0x1c0c4b2899906f2 0xe441e1889f0ac6 0x1c9c15486049533)) (q (w 0x14bc3cc8a191286 0x2a6e240877b08a2 0x260423086231431 0x239a311c5fb0ef6) (w 0x1cf444f82730746 0x239e07f81270ebe 0x1dea54eca45058d 0x18643714a85950a)))) (q (q (q (w 0x49c25746e382b6 0x180254fc4810786 0x188c3cc4aa18dde 0x2a8e14d88b08c47) (w 0xcac19889530fd9 0x2a9e05f80ee954b 0x19da504ca090509 0x11141bd4aa98012)) (q (w 0x1112555c053088b 0x2a92556c0530746 0x171c4854aaf86d2 0x1c9c2b9823d03ee) (w 0x1b344a187fb117e 0x2abc51184430a5e 0xda41b784510ffe 0x24c240877b0192))) (q (q (w 0x20042f687f9136e 0x8f62f887e90bca 0x34c557c1091559 0x14bc1988a989563) (w 0xf041d787fb0fda 0x1fe44db80930fea 0x2a662f288010bda 0x17b4559caa50ff1)) (q (w 0x3e255aca990126 0x1cf43cc8007009e 0x1dec1ef8a9f0d76 0x66c22d84610136) (w 0xa141418443088e 0x13e07f87b50fd6 0x13c0cdc0d30f31 0x1a1c45586791286)))))))) (q (q (q (q (q (q (q (w 0x1d7c14d8273058a 0x2a6425780ff156a 0x1fe42bc87ff047a 0x179440089b70bda) (w 0x1d7a027c5f10fd2 0x1fb419887991562 0xf041d7873d0ff6 0x1fa42f687f90786)) (q (w 0x286a11ec9b70be2 0x7dc54e4a9989fe 0x13fc2b685750a5a 0x1fec2978a22953b) (w 0x1fd42408a990ef6 0x2acc53088010ff2 0x17c43f4804f047a 0x26dc04985ed0bca))) (q (q (w 0x24e2f787ee809f 0x10cc51d404f809e 0x26de3948602847b 0xb12196c3dd0659) (w 0x25342204ab3917e 0x17fc4908378956b 0x1ffa490c52f0662 0x2ae63fe8ab78b72)) (q (w 0x1b1c2204abb809e 0x2afe2de87f6957b 0x2ad43014ac194ea 0x110255ac2a10192) (w 0x2b0e30187210b02 0x3dc562c8ad0589 0x1e643af8117158f 0x9a43f482a10192)))) (q (q (q (w 0x157c35783789593 0x188e29786229597 0x1fb456485f50ff2 0x1fd43fd89f7151e) (w 0xff456085df0ef6 0x1fbc23e847b1002 0x2aec02787fd08d2 0x1fd417684030812)) (q (w 0x2b3607b87989593 0x1bf2567c69d0dd5 0x19da37ec53f0d3a 0x272454b4ad1805e) (w 0x2ad62308ab4952f 0x2b4e29d853911b1 0x157a56ac7290c01 0x2a443904ad78a5e))) (q (q (w 0x2b6623085870afa 0x15fc36686210e41 0x1fa456c86c50882 0x1fec50886228d8b) (w 0x1fd417684330fda 0x17d436246239576 0x1e6423080c50552 0x2844311877b0ff2)) (q (w 0xbb4219804f0ffa 0x188e2fd8abb0fea 0x22ac3cc80d30e65 0x9a414d82c50d0e) (w 0x2afc07f84ff0bc6 0x13c3fe85f50fd2 0xf3439e84ad0fda 0x10cc56484a90c46))))) (q (q (q (q (w 0x1b1655d87f505da 0x9a456dc5990bbd 0x2b7e13184ea95bb 0x2b8e27f8ae18bc6) (w 0x12dc572c5bd0fee 0x13c3fe86230d8a 0x2aec3fa82ed0866 0xa0c2c384468c47)) (q (w 0xb1434386791286 0x1dec3cc80c50532 0x3fc02787fd1422 0x17ac3f48ac9095a) (w 0x1fb42f387f90662 0x20042d685df04d2 0x1fd417684330c46 0x20042d68ac11576))) (q (q (w 0x10cc02787fd0c46 0x188e55d87f505da 0x1fdc2798a77151d 0x1a344c985bd0aca) (w 0x10cc44f829b058e 0x32456146c581fe 0x1b143fd4a7788c2 0x2b061ff8a8e8d8b)) (q (w 0x16f413487f70bbe 0x1f8c38688bf0592 0x17d43fc852f113e 0xe4407f86c50fd2) (w 0x1b1621987fb077a 0x227c348c6910591 0x177c2ed826909e6 0x1fec36288010b5a)))) (q (q (q (w 0x1ff431189c9077a 0xe4425680ff009e 0xbb42198ac90952 0x1802311cabb0fea) (w 0x1ca414186c58afe 0xaa407b863d1292 0x14bc3bd87990186 0x13c3fe87fb1422)) (q (w 0x12b42fb87e901fe 0x2b243fa82ed0866 0x1fe42f488011576 0x2b9431187ef0be6) (w 0xbb455d84330ffa 0x1fbc2f984b70fea 0x200454b804f0c46 0x17dc2f487f90fd2))) (q (q (w 0x3fc31187ef0be6 0x10cc56484ad0952 0x188e3fa82ed1576 0x1f8e06284610881) (w 0x3fc44f87cd0ebd 0x2cc07947cd824e 0x2b0e2dc87fc952f 0xf7a564c10d0f31)) (q (w 0x1a9435f82f705b6 0x4400e80990c32 0x1afe450843f0886 0x2b9628d81bb0a85) (w 0x2502554c7f51551 0x26ec1ef4ae7823a 0x2ba600882f69377 0x2bae1cf837b1142)))))) (q (q (q (q (q (w 0x125a576c15d09d5 0x44c3cc4aef9246 0x1a92579c49915e3 0xf7400e80110c32) (w 0x110c450837b15d6 0xbb2352c39f087e 0x1bfa242c485090e 0xcc451844878c36)) (q (w 0x2aa2575c2ef0dff 0x48c1624af58436 0x20042f28ac295ef 0x14bc2ff4ac38ffe) (w 0xbbc1eb841895f3 0xf9c20c4afb887e 0xbf428084e895fb 0x2c0617e84e895ff))) (q (q (w 0x1fe2581c5e51001 0x29c4582c52f0bda 0x2adc3fe87ff1586 0x2bfa538c7fb073e) (w 0x2641ef4b078972 0x15cc18f856e9613 0xf7c35e86e09617 0x10fc28d809902b6)) (q (w 0x1c9c4a18999144e 0xcc458186bd8bfe 0x1ff429685ed0ff2 0x2c3e0fb82c8961b) (w 0x2c265138b09087d 0x2ba61bd8ae906f1 0xe4424a8b0f0ae5 0x1b2445f86b315d2)))) (q (q (q (w 0x1a8c35d8b090d9a 0x1af429a864b05be 0x2b0c19887eb0fe6 0x171458685ed0ff2) (w 0x107421085bb0b9a 0x29c43ff8ab70ffa 0xcc435f8a12883b 0x25944a185ed0ff2)) (q (w 0xe7c24b85bb0da2 0x1ff43ff87b50fd6 0x1b8a24ac41d156e 0x146c00e80110132) (w 0xde41bd8443087e 0x1b444b289431332 0x1fa229ac331092e 0x110c2f886bd8336))) (q (q (w 0x167c2ff46bf8ffa 0x56c3708ac30d3a 0x250c37987270a36 0x1fac3f986bf0d92) (w 0x1ff42f687f90ffe 0x14d41cc83930a5a 0x10743da87eb0a5a 0x16ec2f687f90662)) (q (w 0x14d655b87fd0ffe 0x1a8c1ef82db15d1 0x26400386110d76 0x110c21f801d0022) (w 0x25944a1837906f6 0x174216dc4970da2 0x1ffc2b684f3151a 0xfbc57986d50e3e))))) (q (q (q (q (w 0x110c21f80991376 0x1fe419887eb0fe6 0x1b444a187fd0bda 0xe641c98af10932) (w 0xcc429a82db0722 0x1fec2dd85ed0ff2 0x1ed43f5841d092a 0x26655b87fd0ffe)) (q (w 0x1ff404c84571605 0xd541bc4099956e 0x35c33b441d86b2 0xde4010833c892b) (w 0x17bc3fe402186fa 0x1fbc19ec7ff0b72 0xa6c30040998132 0xd7c1aa851a8a6b))) (q (q (w 0x1afe30d86ec8c23 0x1b86301891d0931 0x1b8e16289250931 0x29c614d8ab30db9) (w 0x2ace278831909d5 0x3da561c29915cd 0xc8c4894ae79276 0x25642574913863a)) (q (w 0x1dec4c08a8895e7 0x14bc3fc4a898ebe 0x227c3fb8563118e 0xf2418f831511f6) (w 0xb0a47dc04f0722 0x167c56982710416 0x9c630286030b42 0x157a2cfc7cd1511)))) (q (q (q (w 0x12b22d0c3950a72 0x188a3e6caf30852 0x2a2625483c70782 0x2c0e171831515f9) (w 0x2aee55d842d1261 0x2c2617182fd15f9 0x22fc164811f0ebd 0x1c3439e889f151a)) (q (w 0x23ee02788fb0792 0x3ec3bd80531501 0x10641eb87990fc6 0x250c2dd87f705fa) (w 0x3fc2cf86871156 0x1fbc3fd88fb0956 0x20043ff85ef1512 0x1fc455c804f085a))) (q (q (w 0xbf451c44ab8132 0x1fec47d84b08b3f 0x10b440087ff1262 0x2643f88ab9009e) (w 0xf942cf841891f7 0x2c1c51c459f8ffe 0xb8428087d69503 0x1ffc5408a39151b)) (q (w 0x23ec2528ab9009e 0x2a0604c87f10956 0x167c2478b0511cd 0x12ac47d8a810ff6) (w 0x13c17082e3085a 0x1fc440087ff1572 0x264c3ef44ab8132 0x1f7e10685648b3f))))))) (q (q (q (q (q (q (w 0x239e04c8abb0fe1 0x2aba47dc23304cd 0x1e643fc80c50662 0xf24463873d0ebe) (w 0x10b417e84b1063e 0x239c3fd85bb0fee 0x120c236877b0fde 0x13c25587ff13fa)) (q (w 0x239e04c87f11572 0x1fe402983311469 0xf24463873d0f32 0xbf42548391063e) (w 0x13c3ff85bb0fee 0x3fc04c87f11572 0x10b419e87ef11ce 0x2ae404c87f1009e))) (q (q (w 0x31455e80f6867b 0xbf420c83d70f32 0x13c3ff85bb0fee 0x128c22880ff1572) (w 0x1fbc241877b11ce 0x2643f8833d08da 0x186c38840998956 0x128e13482c4867b)) (q (w 0x11ce23b847305d9 0x177223bc50513e1 0xb1430182690b32 0x1b7436988bf0e52) (w 0x12ae54e83910936 0x12aa463c31913e1 0x17cc3f744ab89fe 0x28d656784fc91cf)))) (q (q (q (w 0xd9c4f88411089d 0x13a42b687d705ce 0x1812540c4b709fe 0xa8424d8a9d923a) (w 0x17a43f74ab988ce 0x2af654c87fa9577 0x2b3e3fa8391073e 0xc0c55c84730ef5)) (q (w 0x197c19a84fd033a 0x191c50a851d0dda 0x6f42ce857b0c36 0x158c2ff860502f6) (w 0x1fcc3fa852f0abe 0x264c36889990f6a 0x126c36987290dae 0x9a4164433588a2))) (q (q (w 0x61c57a83d0960b 0xbb257ac56f0ada 0x10ac1764b078a12 0x14142744b0d8862) (w 0x2c062828b00961f 0x27c2582c8bf1609 0x13fc53a8b118812 0x100c1b488a49627)) (q (w 0xb8c28489f0914b 0x2c5e2a3856c962b 0xa6c3018add0589 0x2c660c38aa895bb) (w 0x2642ef85990a69 0xb1229ac7050e52 0x14d41348b1b8536 0x28d229ac70d117e))))) (q (q (q (q (w 0x157c2b1831102f6 0x11942fb87e90a6a 0x1fcc24d849d08c6 0xe7c26985c10fd6) (w 0x2b820bdc0991002 0x1b5c4c9855f09e6 0x1fec1cf811302f6 0x1fec297809915c6)) (q (w 0x5ee04c880115c6 0x119c54084950ef5 0x1fd424e84990722 0xa6c16345359002) (w 0x1b74540c8bf146b 0x24343f481f70a6a 0x2c343af810d0bee 0x26440087f509fe))) (q (q (w 0x1fe425b817b0836 0xcac24a844e8a6b 0x13a417784111462 0x157c55c84f30ef6) (w 0x1b5c2fb89930fd2 0xe7c2978113093a 0x5ec20d85350ff6 0x2afc40087f9096e)) (q (w 0x1e643f887ef0ffa 0x98c276417b91ce 0x1fbc2f4817a8823 0x16bc13b85dc82f7) (w 0x44c19a87fa892b 0x17042698acf15c6 0x1fe425b87fd0132 0x14d63fe8abf1002)))) (q (q (q (w 0x1d7c08683351579 0x2642e084d3159e 0x1fd445288010ff2 0x4363fe8535157e) (w 0xbf419ac4110bc5 0x16f43fb8b0d0a0a 0x5ec086847108ea 0x2643fa88e7096e)) (q (w 0x1e643f887ef0ffa 0x5ee0268088821b 0x11d6171831f13e1 0x22fc29ac89f1469) (w 0x27c4279855f0e1a 0x1fa431182e70786 0x1fe429785f708ea 0x3fc3fd839111ce))) (q (q (w 0x1fd42568a890952 0x20043f7810d0132 0x1fdc2de87fc91cf 0x11a4235862308ee) (w 0x26408687ef11ce 0x196c0ce48e78fea 0x17a44734abd8c2a 0x264086842f0fde)) (q (w 0x106417788a0821b 0x2b3e1eb843d11cf 0x264c2ff82250abd 0x89636987290dae) (w 0x16da570c2770bbd 0x29a45544b1d84b2 0xb9c57a85230a92 0x29d44f885e30b62)))))) (q (q (q (q (q (w 0x3da291c7f509fe 0x44c5734b1f91d6 0x1fec1cf879901a6 0x2641bb8b090a46) (w 0x43440084570872 0x2afc2fa87e90fe2 0x16b42ed45238ffa 0x2c8e2838a5a9643)) (q (w 0x178a291c5e70a45 0x1514285856f030e 0xb8c1738622964b 0xc6427f8300964f) (w 0x1fa406989769653 0xf0c39e85f50f32 0x3fc22884a90722 0xd945304b2b93f6))) (q (q (w 0x251c2204b2d86c6 0x31456c8285165f 0x2984240877b0f32 0x1ff408680990722) (w 0x2a5654a85649663 0xc6c501802d00d9 0x7dc44f83c314c2 0x63c14d8b31152a)) (q (w 0x2cac2fa852b0fd2 0x13cc400850709c6 0x1fec4fd80ff05de 0x299c59683771652) (w 0x10e457e83190c46 0x2c9c3fa89f1021a 0x16da036c5230132 0x297c501c50f02a2)))) (q (q (q (w 0x2bf418c8b2900da 0x10e41bb87f513e2 0x148c5938099021a 0x266450a406d8bce) (w 0x29bc381857b0a47 0x1fec1cf852f0abe 0x13cc2de87f709fe 0x1fe419887fd0132)) (q (w 0x24fa594c10d08ae 0x17fc2ba872f0722 0x154e296855303a2 0xe7c29782250935) (w 0x48c2a98af50ff6 0x16c45918aa90ebe 0x1fdc17182e70b32 0x16f44f885db0bc6))) (q (q (w 0x1ff404c83770fea 0x2ca408684570ff2 0x89603687f11002 0x154e15982b51551) (w 0x6763cc80d30339 0x19dc07880410aad 0x106457e840105ce 0x146c2c18447017e)) (q (w 0xbbc38189431332 0x10e42968a570abe 0xe7c3fe87f90662 0x163c133493f8ff6) (w 0x16b42ea8afd09ce 0x154c49f85eb0c16 0x10e422884590ef6 0x1fdc28384ff09e6))))) (q (q (q (q (w 0x1a9249fc7fd0b7a 0x1c0c18289651286 0xcc452b855f14aa 0x2bc424d4af5873e) (w 0x10fa595c6b30dae 0x2bf2567c443159e 0x2ba4351864b07d2 0x25a43698497060a)) (q (w 0x2cac45082ef159e 0xe7c49f8af50a62 0x16f43fb84ff0ff6 0x1ed43f587f309e6) (w 0x1fe419887fd0872 0x8943f8810d00da 0x2b7c3fb42258132 0x12dc3fe85bd0bc6))) (q (q (w 0x896112809900da 0x2a12351c943159d 0x2b2a49fc45108c2 0x2bf453082ef0722) (w 0x13fc3fd852f1536 0x11dc4f8862309e6 0x1fe419884390fea 0x2c9c04c810d00da)) (q (w 0x1ff455f8801044a 0x259438188a888ef 0xe441e182ef06f2 0x188c23f8a6115fa) (w 0x13cc27f85050ff6 0x1fe419884390fea 0x894593810d00da 0x1ada454c09908ee)))) (q (q (q (w 0x1fec1bc889f1182 0x2a2407f83910786 0x11fc17789fb14c2 0x9a458484110c46) (w 0x10e43fa88a90bc6 0x1b43fc8331096e 0x11dc04c8225021a 0xcb2036c7fd157e)) (q (w 0x904056422587b2 0x31407a80bd0172 0x1c31780ad8f32 0xf641ee83090c06) (w 0x1a94008801d0afa 0x284c513843f06f2 0x1b7431a87b50fd6 0x1ca4368894312ca))) (q (q (w 0x115c1cf84970da6 0x10f45648acc81eb 0x11042fa86bc865b 0x23ac4a180f5065a) (w 0xe7c24b86dd0da2 0x106c59484ff0ff6 0x1d7c086845709a6 0x3d603680990ffa)) (q (w 0x18bc4af83090159 0xf74003860d0c06 0x4400e857d07b2 0xde41bd8a27087e) (w 0x18d44b289430e52 0x125c36e86d10da6 0x115c3da87eb0fe6 0x12dc20a84e8815b))))))))) (q (q (q (q (q (q (q (q (w 0x1fd4586856d0a8e 0xc261c8839f0ff6 0x2b620d80ad0ff9 0x4c17984fb0625) (w 0x197c30986990c8e 0xa1c29d829d033e 0x161c21e85ff0c06 0x1fcc2be83d907ba)) (q (w 0xccc19887b50fd6 0x67e14d89408027 0xd44009819b0881 0x1ff43af87f5161a) (w 0x1b7431086d50132 0x1b4c39486d11286 0x106c0868457092e 0x48451a401380da))) (q (q (w 0x15b40fb83c50e7a 0x4c3fd85470ade 0x1b7445f85f50fd2 0xcc43fc841b092e) (w 0x3d422b8309015a 0x1fd458683510ebe 0x4e086806d0132 0x185c29086610339)) (q (w 0x4400e83dd0b06 0x26641bc8443087e 0x14cc36889651286 0x1fac5098a55092e) (w 0x21a008c39f0f6a 0x1274026873d01fe 0x248c0c1837b11ee 0x1c0c38584f112ca)))) (q (q (q (w 0xdac52b855f05de 0x154c305852d06e6 0x4422884590ef6 0xe7c2f387f9096e) (w 0x174c27f85070ff6 0x200420d810d09e6 0x1fd458687f10026 0x2643fe875f0862)) (q (w 0x179c400401180da 0x2b2451840ad8026 0x106c3af84e905de 0xe7c4b087fa81eb) (w 0x2b425b80f50722 0x1fc400988010022 0x1fd404c806d161a 0xcc42f387f88023))) (q (q (w 0x4c400810d0022 0x463fe8abf0fe2 0x42009c959162d 0x4604c806d085e) (w 0xe442b9406d8bda 0x3d62d48ae0815b 0xe842b9821b0e79 0x26a4301410d8722)) (q (w 0xb6c27f8a40833b 0xa763da87eb0fee 0xe7c179c52f14a9 0x250c0cd84428613) (w 0x153c08684970da2 0x1fa42cb82311552 0x12ec20d84130be2 0x1fd4586829d09a6))))) (q (q (q (q (w 0x174c19880110af2 0x13cc18487fb0a16 0x2643fc841b08ae 0x1b7458285dc853b) (w 0x48c55484990b52 0x15d40fb821b043a 0xe7c1d087fb0e7a 0x1ed43f582db0722)) (q (w 0xb6e04c80110af2 0x125c26a85230da1 0x67a184c39f0612 0x24343f481f70246) (w 0x1fd458680110be2 0x106c22b80990ebe 0x1d7c16d83090ff6 0xb6e198841b08ae))) (q (q (w 0x1fe2184c21b0aed 0x12aa14ec29d05b6 0xc7454642db8536 0x1b414e88008627) (w 0x249424e429d8fe2 0x442f2829c865b 0x1c0c4b286a2853b 0xcc41cf852f0abe)) (q (w 0x48c24d433388ae 0x153c369875f021a 0xf8c21f82ed12d2 0xddc3fa8a5907ae) (w 0x142c28480f51552 0x4419987fb09fe 0x115c3fc83310132 0x17c43f4410d89e6)))) (q (q (q (w 0x48c0ce83338536 0x178c2cc82690ebe 0x115c04c80110bb6 0xa742f28801021a) (w 0x43603687f10022 0x127214ec9230de9 0x43404944118246 0xe7c56b40938022)) (q (w 0x15d42a48b18821b 0x2ac439e443d8ada 0xcc409387990ebe 0x12a43f487f9091e) (w 0xb842f885ed0962 0x1fba23bc439009e 0xc7c23b44ab9136 0x264593804f086a))) (q (q (w 0x10d425580110126 0x44049804f0632 0x135c3fb44ab8132 0x14bc49084e914de) (w 0x162c23b87f9062a 0x16644008b270bda 0x13c21a84ab0bb6 0x11de04c80930022)) (q (w 0x1fba27dc4b91601 0x26040ce447788ee 0x11dc2f780108a47 0x3fc093852288ef) (w 0xe441d1873d0962 0x176c2cc880108ee 0x10d425585e304d2 0x2640088093009e)))))) (q (q (q (q (q (w 0x12ae07f8a2e88ef 0x178c2d4843d0fad 0x1fec4ac85090bb6 0xb8459387f508ee) (w 0x24c008804f086a 0xc7c530443d8132 0x2640498011009e 0x12b41e484aa88ef)) (q (w 0x167c34644ab8952 0x14bc25484ab0792 0x178c134806d0ff2 0x26421a893f08ee) (w 0x44049804f08a2 0x1b621e88010fde 0x11de02784351511 0x11dc3fd85ef00d9))) (q (q (w 0x24c008843d08a2 0x4600885e50132 0x1cf436b89930fbd 0x1fec1c883b3092e) (w 0xbfc27f8341070e 0x1fd42de87f7161a 0x1fb4279841b0ffa 0xa8453b406d8022)) (q (w 0x26629a87e88127 0x1fdc17f89090ced 0x160c50a443d8b7a 0x13fc55287fb087e) (w 0x1b443fb89431332 0x1ff409184990b7a 0x11de3f787f91002 0xe441d882f30ff5)))) (q (q (q (w 0x1fd4586875f08ee 0x200420d80110fda 0x11de03687f909e6 0x254c3fd839105e5) (w 0xcfc2de87f709fe 0x443f687f5161a 0x1fe423b84f30836 0x1ff440087f100da)) (q (w 0xbce4a98abe80db 0xcfe3fa8b0d0682 0x48445f85f50131 0x125c3fd873d0dba) (w 0xcfc1c883b10766 0x106c3fa8b0d0ebe 0xbb204cc0110fda 0x2643fe433f8a8e))) (q (q (w 0x11de17f84e88133 0x1ff400887ed157e 0x1b44008099096e 0x161c516406d8fe2) (w 0x1dec3f480c90506 0x154c09085eb0c42 0x182c39e86dd0526 0x22941d9836b092e)) (q (w 0x1fdc283843d0722 0x1fc400887ed0b7a 0x2c343fe806d0836 0x2662e9875f0fea) (w 0x11dc090c5e7096d 0x12ae3fe85bd0fee 0x1b400887ed0132 0x265a036c06d1576))))) (q (q (q (q (w 0xd2c1c3838f00c6 0x29d413184f1096e 0x2bf41ff86770bbe 0x16f43fb8a8f05fe) (w 0x16c42ef40998ffa 0x83c316866c8a47 0xb8c2d689f6841f 0x14ee1ff82ec8a6b)) (q (w 0xcea2cfc0630ced 0x5ba19dc95f0d52 0xbb2309c50b09fe 0x82430d462f8b5a) (w 0x1fb421c80988cbf 0x246a036c06d0022 0xe3c0918391009a 0xd243af8799070e))) (q (q (w 0x16f43fb82ff0cee 0x1b43f780110fda 0xe32036c7fd0fe2 0x198617f895315a2) (w 0x19b617182f915f9 0x186a351c02d0715 0x2ada352c2070416 0x19ba036c7fd00da)) (q (w 0xcac1c546a98472 0x1a7438785a28d7b 0x1ed647588b28e1f 0x181439888eb1599) (w 0x1fa457883330336 0x14bc2f787ef0be2 0x20043fd85ed0ff2 0xcf619e85a28337)))) (q (q (q (w 0x92612483f50e1d 0xe2a3efc319070d 0x9242ff48a98696 0x66c3f842498c0a) (w 0x66e03685e500da 0x254c47bc3670ad9 0x2502484c3b109fe 0xccc302852d1362)) (q (w 0x48c24c86d30e52 0x1fd4586875f0762 0x1fc440080110fda 0xe1a199c19b00da) (w 0xec44e049218682 0x2a3c2c88476927f 0x165a4b0c4ff14ea 0xf8c2d385df04c2))) (q (q (w 0xedc28487d69303 0x281447c49a985da 0x18c39e87990222 0x17bc1c587ef009a) (w 0x26a41d886770686 0x1fa42f684bb1302 0x25843f887f50be2 0x1fb4036819b0666)) (q (w 0xedc4ef43338022 0x26c28b82869363 0xfac18589bb0492 0x1b4422084430936) (w 0x22ac4a489690e52 0x44406988f90c7a 0x134031873d0f32 0xd442f7838b0fde))))))) (q (q (q (q (q (q (w 0x19dc3f489a90686 0x1fcc3fa85f11302 0x258425d85790fd6 0x20043ff85ed0ff2) (w 0xa1e00887ed0836 0xa1c1d889811351 0x1fd44b085ed0976 0x106c3ff80110fda)) (q (w 0x1ffc03687f10666 0x230436e42878336 0xfae0c385748667 0xa1e03685e5050d) (w 0x170417082e7086d 0x1e5c1c64677850e 0x28e439ec2ff12a6 0x1b42f785ed0cee))) (q (q (w 0x19de14380110fda 0x17bc3f48a430fdd 0x1d7c47581230be2 0x19dc1c884970dba) (w 0x19de20d806d0fe2 0x2a3c33083e3127d 0x443f68a390fea 0x1c761b3871c8f2f)) (q (w 0x278a3f4c8f70fad 0x19dc3cb471d8e3a 0x1b6143819b00da 0x12720cdc36513dd) (w 0x19841c8855f0db2 0x2922143c47709e6 0x1134386838f11d6 0x106c24984190abe)))) (q (q (q (w 0xbfc23b828709e6 0x443f6806d0fe2 0x1fec29785bd0fee 0x115c3f785f30ff2) (w 0x11da143c7f100da 0x1ffc3fb849389fe 0x443f685b90b7a 0x1fbc2f984b7050e)) (q (w 0x1ff43f8806d08ae 0x1fbc2f787991002 0x1fc4036880108ae 0x182c1b5843c850f) (w 0x2c342e985070aa6 0x1ffc3fb80990956 0x1ff43fa85b90b7a 0x10f61fd83e68133))) (q (q (w 0x114400880990fd9 0x1fbc22c877b050e 0x2382036c7f100da 0x1b204cc4e90646) (w 0x2c3a036c2870bd2 0x9e42ee44ab85f6 0x179403645538a0e 0x1b642b2406d850e)) (q (w 0x1fc4578806c850f 0x12c454f89e680db 0x443f68b2712ae 0x198603681270fea) (w 0x19de036842f156d 0x19dc3fe842d009d 0x255c3bdc4a900da 0x443f6806d164e))))) (q (q (q (q (w 0x279c25847978fea 0x1fbe2bc866c8f33 0x120431182f90ccd 0x1b459389570f2e) (w 0x19843fa80110fda 0x123c1b282f28cc3 0x255c33b84a90cc2 0x443f687f5164e)) (q (w 0x251c14242f380da 0xe1c22484188f2f 0x1fb4593895705f2 0x11ac31187f50022) (w 0x255c33b84a900da 0x443f687f5164e 0x12a2179c06d05e6 0x2c9c4ab848f085a))) (q (q (w 0x19843fa80110fda 0xbcc3fe804f05c2 0xbcc3fe85ef00da 0xbce33b87fc809f) (w 0xb8418b89130fa5 0x12a43f7847e862f 0x2c9c4ab87fd05e6 0x13c3fa80110fda)) (q (w 0xbce02785e500da 0x13c179846d0ef5 0x1fb40368b2712ae 0x177a008c7f50022) (w 0x1024176404f8b5e 0xbb41b7856c80db 0x188e27f84e885e7 0x27c2330c3af13d1)))) (q (q (q (w 0x10142db46778bde 0x12723f7c5dd0ef7 0x62428947f1850e 0x13cc2b247f38646) (w 0x1fde22b819e8feb 0x180a3fcc4571281 0x2aa3fdc2c50b8e 0x2d41fb8243012a)) (q (w 0x38c2208179037e 0x250c16282c701ca 0x1b7436888bf0c72 0xfdc32840ab8532) (w 0x38c0bc81bf06ba 0x119c52740b581ca 0x90e1778962837f 0x28d21aec299058d))) (q (q (w 0x18121fbc457124e 0x63c0f846398542 0x291451a4651850a 0x230630e89d49003) (w 0x23de21282730dc5 0x1862489c8dd03bd 0xb124a3c0cb019e 0x180a136c26d0546)) (q (w 0x258615182c5048a 0x258e0fc81fb0c29 0x270614d89111469 0x277e06680d10c2d) (w 0x27be240847d05d9 0x11645614a058952 0xa5413582c4945f 0x7e40fd81469463)))))) (q (q (q (q (q (w 0x1a7c102865e9473 0x4940ff83f68cbf 0x290e10981f09483 0x19ba524c067071d) (w 0x26e40fa4a4f8136 0x4c4f449b983e6 0x251421f4a558866 0x266a542c49914ef)) (q (w 0x31407c4a898192 0x266c33f89d09537 0xac227467f8542 0xd241c3838f114a) (w 0x2aa658885da954b 0x280e4f88a0313ed 0xf42335c66b03c1 0x24441634ab186c6))) (q (q (w 0x26864d0838c956f 0x28d255dc1b9135d 0x7d2460c20d1182 0x1d9255fc139026e) (w 0xefc3a34ac38246 0x2b2610081ff10ba 0xbb2566c2ff09e1 0x57c4d74acf85fa)) (q (w 0x1b6424f416182c2 0x119c33f449f93aa 0x26be101873e8cff 0x13cc2cc8aa10ac1) (w 0x21da550c5e30bbe 0x196c30a4ad1931a 0x2bc61b483d495d3 0x132c266847710cd)))) (q (q (q (w 0x237646e81dc95eb 0x1482582c3430715 0xbfc2774b0f8656 0x2c5e0ff8a349623) (w 0x13c235ec3910d79 0x13fc2754b19896e 0xcfe4c7833e964f 0x177a594c1d70011)) (q (w 0x2840714b2b8812 0x14242b640a1818e 0x23b610088ec818f 0x2cc602a805f0e71) (w 0x2cc43cf80510e85 0x2cce1d185649663 0x1e0259ac9930ac1 0x2cde402879f0186))) (q (q (w 0x204c3d680c30f19 0x1c1e10087069673 0x2cee43980090e01 0x2cf640680090f75) (w 0x7ba59fc71b06f5 0x2d060048139026e 0x7c40f7802b026d 0x1e9c00486de9687)) (q (w 0x2d1e357837a968b 0x15bc2ba836b1355 0x2d2e25c84ea9693 0x2d360c3818103dd) (w 0x2d3e1d083ad1075 0x2d4622b84590f25 0x2d4e42884250ec9 0x1df25aac9590ae9))))) (q (q (q (q (w 0xde25abc80908b2 0xcc41bd4b598662 0x2d761d0849c96b7 0x2d443c1846710a5) (w 0x12b44fd848e96a3 0x2d8632986e696bf 0x123a5b1c28b1699 0x26525b2c2e105c6)) (q (w 0x2d944fe499596a2 0x2d9e29787aa96a3 0x13aa5b4c0610dbd 0x2dae2fa85f1096e) (w 0xf0e1e183c905d9 0x2db610b82131689 0x12f629585ed0979 0x17742ef832314fd))) (q (q (w 0xb8c53f85e296df 0x2dc65b785b7080a 0x99a5b9c2e707a1 0x18c36f4b7583ca) (w 0x2de61cf849a96ef 0x2dee0f9802d0365 0x61c0c0814f169a 0x86c10e8b4496fb)) (q (w 0xb8c4ac8a8c96ff 0x2e0627f856e951b 0x1062597c0c9165d 0x16f43d744e389c6) (w 0x2e162858a5a9707 0x22941f5c50b07d5 0x25642544b878f4e 0x2b862d78ae09713)))) (q (q (q (w 0x2e0a5c5cb85168a 0x2e0e27f87a90bca 0x17725c6c2510bb9 0x12545a28b870c0e) (w 0x1ea25c3cb831716 0x12dc2758b8f8b7a 0x5fc2f287af0bce 0x2e4e2a58b0c9723)) (q (w 0x2d143d38b910ade 0x182a5c8cb831716 0x2e4c5c6c5af171a 0x2e2c5c18b871722) (w 0xcc43d04b838f4e 0x2e2e1988442970f 0x8b25c8c3cb05d9 0x195c33981650286))) (q (q (w 0xa1400780970c2e 0x19e40ee81df0502 0x66416186871192 0x77c00e82848287) (w 0x1a1c00ec8c90cf2 0x50e0cc82c30286 0x147200ec1990039 0x115c3d046738332)) (q (w 0x2e5e01980dc972b 0x2e661de80650715 0xaee15d81550579 0xaf624282b50c15) (w 0x1d6a5cdc31f0a25 0x164c11a4b9d884a 0x15ac0f84593849e 0xf4a5cfc31f0a1e)))))))) (q (q (q (q (q (q (q (w 0x2e8625482e305ce 0x22324f8caa913e2 0x93c1334ba38662 0x106418c8a58974b) (w 0x2ea601681ee974f 0x12a25d5c23504cd 0x155c3054bad8722 0x7ca5d7c2e708f6)) (q (w 0xf345984ba99752 0x17b43d74bb18776 0xcfa5dac5b91767 0x178c5a485dd080a) (w 0x2eac1448266867f 0x6240c281f2880b 0x2ee608e83f6976f 0x178a5ddc50b1691))) (q (q (w 0x5925dec4190632 0x1ba4329864b000a 0x13140bb84fd0dce 0x1ce409287a2800b) (w 0x16c417646e79202 0x8a42cc825c9203 0x38c1418603013e 0xa8431b89490e52)) (q (w 0x2efe1cf849c813f 0x24a614c811d1251 0x29fa2acc4cf0ab1 0x1942cf4a7f899a) (w 0x2f061db80c68b3f 0x2c52581c31d1605 0xc7418b4b1585ca 0x2ef62188bbc862f)))) (q (q (q (w 0x14d24ddc2cf1375 0x1324387453585d6 0xcee166833a8e1f 0xaf25b7c98d16dd) (w 0x53c5dd42bd82ae 0x2b4e2638ad29777 0x19b20b0c12f02c1 0x17a433b4bc38862)) (q (w 0x2b661508ad88cef 0x2aa47bc12311ed 0x72c2ab40ab8192 0x2f1e154819c978b) (w 0x12625e4c1c311b1 0x72c0d94bcb9246 0x14a62948035179b 0x2f360f78ba91799))) (q (q (w 0x288a5e7c2e11355 0x133c2b74bd18662 0x2f3c2884bd3899a 0x2f5639489d0979f) (w 0x5b45b74bd78da6 0x1bfe1cf86fe96df 0x144a5ecc0311685 0x12a25edc4eb1566)) (q (w 0xb8c17383fd07a6 0x1afe35f84fc97bb 0x17725efc40d0165 0xe8c4184be184b2) (w 0x19c36f4be38e8e 0x2f9e2f684ba97cb 0x1f5a5f4c3310a41 0x165a1b9c56d06e6))))) (q (q (q (q (w 0x2ea403545ab8b56 0x69c0f74beb83e6 0xc9e193801897db 0x279a5f7c0650111) (w 0x2409e4bf18902 0x8bc39d4bf38996 0x2fde1ff85b697eb 0x2fe63c8846110a1)) (q (w 0x280a340c6490d01 0xc7c3ef4bfb8812 0x2f5c5bc47df8a1e 0x274437789d497af) (w 0x2ff610c81f08ddf 0x2ffe156822f0521 0x1a7a600c6d913a9 0xac36f4c038d4a))) (q (q (w 0x301e0158978980b 0x302618f831d0bc5 0x16de119822f0b6d 0x15825ffc0d517fd) (w 0x2f3c5a44c0b8a5a 0x30360b68266979f 0x1ebc607c5ed0f55 0x304e3bd85e29823)) (q (w 0x305613b827917e5 0x1d7260bc0630251 0x1eda60cc7690012 0x1e0a60dc8350012) (w 0x3e447c8c1d8186 0x20c41988842983f 0x30760698c1c9843 0x7ba611c331140d)))) (q (q (q (w 0x15441e4c25831e 0x30a600487ca984f 0x30ae06480d30eed 0x23e2616c0c50ef9) (w 0x2a617c1df11e2 0x215c6144c318012 0x219c00486fa9853 0x77c49a837a9867)) (q (w 0x30d60288c2e926b 0x30de18c83231135 0x30e618a831d1135 0x30ee5bc805f11a1) (w 0x2aea61ec05f06fd 0x7e0f081dd003e 0x15c255dc201058d 0x5dc27e4c3f877e))) (q (q (w 0x17c4184c4189b2 0x311602f89149887 0x311e0ff80511305 0x8b42d186750e21) (w 0x13342ed45a3847e 0x8c594467589a2 0x242c4464711805a 0x2916522890a9653)) (q (w 0x31263b5810b0f51 0x110a4f6c15513d9 0x22ac31847978f2e 0x312e22880ee8c63) (w 0x34c626c05101f1 0x30d60cc8c34989f 0x2bda628c4630d39 0xa8c4834af784e6)))))) (q (q (q (q (q (w 0x1194231869e920f 0x10862108a3e98a7 0x2eaa51fc46518a1 0x3c0b24c518af2) (w 0x127262ac1dd03be 0x315e1d4855f0622 0x2ede2758bb717b5 0x1194231839f0671)) (q (w 0x27444ea8c5708ae 0x1a3c39489931246 0x14bc16386890d1a 0x31661958a828673) (w 0x316e30a865318a9 0x150262ec04d1369 0x6bc0f8454186be 0x2616030898498bf))) (q (q (w 0x7c2630c4570935 0x2b543444c6380ce 0x31961a4813695ab 0x67439785cd1795) (w 0x17143714bcb8c06 0xe2a2e2cbcb0b8e 0x18322e3c0630692 0x13fc2ee46e3819e)) (q (w 0x18144f582c69797 0x2e040e58b4893d7 0x319e1e685729693 0x2a0a634c93f0ae5) (w 0x15d2635c2c50db6 0x8345994c6d879a 0x31c60fb81f098df 0x31ce30285170885)))) (q (q (q (w 0x7ca63ac23d12b1 0x252c07e4c77809a 0xeb46304c79850a 0x19f432180f698c3) (w 0x31ee15080c30506 0x31f6069845715cd 0x286263fc3a51805 0x12a2640c7330d8e)) (q (w 0x30c1414c8392ae 0x2d562848b54990b 0x321e57984330959 0xe2a644c40701e5) (w 0xbb2578c8a715e2 0x322e2b9898f06de 0x24c2371c0cb0dc5 0x12044f44c8d93d2))) (q (q (w 0x24fa647c4af0962 0x7dc0f04c918b5a 0x16c02b86169927 0x322e2018c8a992b) (w 0x77a64bc47f0959 0xb7c3264c9991e2 0x192c36084268c9b 0x7419c851e8d83)) (q (w 0x1a1c4cc81990a5e 0x7614d8201058e 0x15cc2ba854f160d 0x2c1e1e28b908673) (w 0x6641404b918672 0x51411f86fd1937 0x180c1ad83f50e1e 0xc2c33c87290c0a))))) (q (q (q (q (w 0xfdc3fb86870d12 0xfd622b829b058e 0xa1414080970d51 0x327627989168d53) (w 0x5b41338ba90275 0x2bb657681dc993f 0x1a1c650c8ab1165 0x177a652c2c71947)) (q (w 0x12542d7850f0646 0x62e0c58a6a994f 0x150a535c39f0ac9 0xf2c2ba4487890e) (w 0x172c2b045438a02 0x93412882669953 0x32ae1348c9e849b 0x293a656c05f11f1))) (q (q (w 0xcc44e242398472 0x32be0b38baa938b 0x1582576c19915d9 0x27a42564cb189aa) (w 0x11f44ac8c8e9967 0x23f433d8284996b 0xcfc2b7467b8332 0x226422b8850867f)) (q (w 0x32e617784ee996f 0x32ee07d88f103c5 0x7fc65ec0511229 0x33060f98010997f) (w 0xaaa661c3a70d3d 0x19c4e146818d02 0x331e01380f0998b 0x2462664c4570c05)))) (q (q (q (w 0xaa43c04ccb80a2 0x333e2cc89b6999b 0x33460ea81cd1701 0x1d42665c1ff1995) (w 0x2d3e5a78743073e 0x277a669c50709dd 0x10242db4cd580b6 0x142c10e857499af)) (q (w 0x8440f84cd9877e 0x32e266ec1a319b7 0x9bc0a34cdf82ba 0x338e02f80fa99c3) (w 0x339610a816703e5 0x339e3b985b90ee1 0x4e2674c5b910ed 0x18742b04ceb8012))) (q (q (w 0x7fc02a89b499db 0x29761008a5c99df 0x1bea678c13704cd 0x33d63808cf38b7a) (w 0x216267bcb8f0f5d 0x1b645bc4cf98b7a 0xcc43924cfb94ba 0x2de436c8a3699fb)) (q (w 0xe7c1438b7899ff 0x340e15489189a03 0x1d12682c331144d 0x1eca683c75708ae) (w 0xaa44494b95972a 0x3144264d098f1a 0x23ac54d4d0b8f1a 0x20bc06487809a1b))))))) (q (q (q (q (q (q (w 0x34460b58baa9a1f 0xb1c0edc1db0509 0x178a689c68f0cfa 0x16e43aa4d1589fe) (w 0x177a68cc7531a2f 0x16b42ef49019202 0x34760ff8c349a37 0x222a678c13b19e1)) (q (w 0x16e441e4d1f937e 0x348e22b85c49a43 0x2182692c5b70bbd 0x49439b4d278b72) (w 0x8942204d29823a 0x2ed43d842258886 0xabc1568b449a57 0x20e4297883a9a5b))) (q (q (w 0x34c600487129a5f 0x34ce3d885bb0f51 0x236269ac0090e11 0x34de42287c5103a) (w 0x34e644684571095 0x34ee15c81d301d5 0x2a0a69ec5a91795 0x66453d4d3f8e36)) (q (w 0x35062a58a9294f7 0x111a6a1c4591431 0x33aa19bc0d1066e 0x34343664d45838a) (w 0x351e6a181071a1b 0x313e3cf8c4f0e85 0x352622c893b1535 0x1e443d880c31335)))) (q (q (q (w 0x221a4cdc8171132 0x29426a5c8130332 0x17c3cd4d0d9a1a 0x26bc4094d4d900a) (w 0x353e2de887c935f 0x27426a8c1071449 0x48c3ad4d538e4e 0x243e34d558226)) (q (w 0x34d64378d349aaf 0x205a6abc8471aad 0x1d2c6184d59884a 0x35666ac87609863) (w 0x1e326adc4670f21 0x22626aec89308ce 0x5405c4d5b9ab6 0x358669788409abf))) (q (q (w 0x358e4208d2f0c09 0x359607c86c71715 0x3a4077840b0165 0x3dc02f8b3681d3) (w 0x115c503440b81f6 0x2cde6ab87e7167a 0x359e40c80d310a5 0x2226b4c3690911)) (q (w 0x34c39f4d6b807a 0x3ec07b80510e8a 0x16e42dd88809adb 0x266e4cd888a9adf) (w 0x113a6b8c5bd1129 0xe843a94d7381ae 0x313c4174d75907a 0x31ec3c84d77900a))))) (q (q (q (q (w 0x213263dc8171132 0x223a6bcc81311f2 0x6644464d7b8b72 0x31944a94d7d9032) (w 0x2644708b9b1612 0x134c17f8af508ee 0x54468848e197b6 0x35bc6b8888298cb)) (q (w 0x35c626684e89a23 0x22426bdcd7b1121 0x348441f4d7f8b72 0x36062de887e9a43) (w 0x16f441e4d83911e 0x22226c3c8371b0b 0x16f44424d899a9e 0x363600481369b17))) (q (q (w 0x17c6a680d3105d 0x238a6c7c0fb01ee 0x2d5c4034d9185fe 0x15cc1b387d296af) (w 0x201a6c9c2ff12a6 0xdf26cac77d018a 0x25940f08d9789be 0x3666386870312b6)) (q (w 0x27526cdc23514c5 0x22cc3c14d9d875a 0x6242754d9f944a 0x243c0ef4da182d6) (w 0x34c63c38d30921f 0x33c26d1c5bb10cd 0x27444264da58692 0x21242dd88509b4f)))) (q (q (q (w 0x22c19080189b53 0x309c3a94085810a 0x6360c683268117 0x2a32190c6750ced) (w 0xba4009432785ca 0x19de5e989888027 0x1afa23ac2e508e9 0xfec5ee46bf898a)) (q (w 0x2a360988abc9313 0x2d5237ec4c70df9 0x131c2a04abd85c6 0x2d560878cca8a83) (w 0x121a5eec10f188d 0x55c19c4487898e 0x2e460ab8b908673 0xcfa5b8c98d16e1))) (q (q (w 0xc7423a433f97a6 0x291614d8a4488eb 0x2e42613cbd31915 0x4740df4b918436) (w 0x41e0838d48837f 0x2dca623c3a106f5 0x116439b4b7385c6 0x72c6754c8b8e8a)) (q (w 0x1d542dd874c9997 0x36ae297885a9a93 0x17bc3cd8a890f41 0x3243c94a898be2) (w 0x11f464484ac9b5b 0x1d1408487649913 0x42439b4daf8f42 0x40e081875a8e6f)))))) (q (q (q (q (q (w 0x36c63d981010f25 0x36ce3d681010f19 0x1cda6dac1011449 0x23a39bc1030202) (w 0x12ba047c4b11396 0x5b45ed49cb88da 0x19de5e786769b6f 0x1dba5e7c5bb1109)) (q (w 0x36c43ba4db39b66 0x13e427b88d89b63 0x12f40f3838a91b3 0x32be0a88cae83cf) (w 0x11dc566818511c1 0x27e04f863c830b 0x27e2470c2a11909 0xc9c1764c8585fe))) (q (q (w 0x36e62f9846908d6 0xcac1988c85189d 0x118433e87970c86 0x6641508a891856) (w 0x1ddc3d987ab0f42 0x40b24a898f36 0x4cc316866f0caa 0x130c26386728003)) (q (w 0x6f411d81730002 0x23f453d828503c6 0x1aac33840018332 0xd84125822d0a7e) (w 0x28430286030322 0x118414280e501c6 0x1e2c3b682a111c2 0x255400040a1911a)))) (q (q (q (w 0x18f43208949138e 0x23fc3d5400181a6 0x116022837481c7 0x40c3bb81150e71) (w 0x2dec0f740e58e6e 0x2de44a28b8a8207 0x1e8208ac0c908b2 0x1e22099cc2b183a)) (q (w 0x32b20b9c7a9144a 0x33aa125c05f0002 0x233c47c43618346 0x59c5d444c398c2) (w 0x18b60308c5e8a7f 0x7260f881c90109 0x234044803b0255 0x19be10081dc8cab))) (q (q (w 0x3442339c1230ec1 0x7442ad46ab8be2 0x19c0f884bd0716 0x2efa2adc1af0696) (w 0x17bc42447379246 0x1dac14d88f708ae 0x344447a85bb110a 0x237416348cf8d56)) (q (w 0x238645f88ee91bb 0x2382454c0631151 0x12743f886dd0b96 0x1c1c2b248e18402) (w 0x173610085c90b9a 0x1c1e46785e51add 0x110c22083ef0675 0xb242e585648677))))) (q (q (q (q (w 0x4740898776919f 0x23fe089879e823b 0x222a328c6210ca1 0x746888b7b8bda) (w 0x313e43a882b1132 0x24de26b84d9126d 0x205c62785e51a21 0x1c1c35588910ffe)) (q (w 0x1b7447588b4989f 0x1af45734c5f8932 0x205c3d880d3140e 0xa5446c46bd90a2) (w 0x264c1638565052e 0x32162f2889891b3 0x19c6b7c6bd08ae 0x214468886ab189e))) (q (q (w 0xe7c5734c4f8e0e 0x1a1c46c86409b77 0x28c460148d99156 0x1a1c46c87730846) (w 0x21d441587e11156 0x22d441f839f1106 0x114c22a839f143e 0x313c41f80d31b76)) (q (w 0x224435588170f62 0x34442f7870710a2 0x2d62601c7070e2a 0x44c3d8471b8e36) (w 0x300e3838c03189f 0x1a8a6dec40d01e1 0x1845fe46a3806a 0x370610980089b7f)))) (q (q (q (w 0x17126e1c5bb1091 0x371e22b8dc58536 0x278a29fc2170a7d 0xe1c17082e906ce) (w 0x59c0f747d38fa6 0x24fc1c349e3842e 0xd361c1834c9b93 0x1e9a2a2c5450979)) (q (w 0xefc2e34dcb8226 0x22641a585448b8f 0x243c1fa888b031e 0x157402881ff186a) (w 0x34c08988751056 0x18c6b745458f62 0x1ec408985450eaa 0x151640b88510af2))) (q (q (w 0x6f40fd823b149d 0x23f41428a7b088e 0x21d44458d1f0662 0x1ffc02f881701a6) (w 0x25244b489550bda 0x20fc656863d0c82 0x21442f888170a8a 0x1c543d881131806)) (q (w 0x34442bc87070ffe 0x1af20decd110bde 0x8ee3d8811300ce 0x63c3998dbf0ea9) (w 0xcc4366879711d6 0x20fc5bd80d31716 0x44c42884570476 0x179444c829b0f62)))))))))) (q (q (q (q (w 0x17bc6018707102e 0x1c540de8d110be2 0x61c1b041bd8e0e 0xe3211dc1f303ea) (w 0x7dc5d44361805e 0x16ae11885aa8a8b 0x19d235ec5a714bd 0x10b433647ff885e)) (q (w 0x293e23a83d28cdb 0x1c7638e84cd0fd1 0x15b25bdc21b1ad5 0x198a6b5c4cd099e) (w 0x262331c8ef0402 0x4f456640999ae2 0x15826b8c1371adf 0x23044034dcd8402))) (q (q (w 0x26e4018844e9b9f 0x374e1f18a8e9ba3 0x30920c5c18b18c9 0x63c3074c2583ee) (w 0x319610686908c1f 0x10bc216887705d9 0x112622483889bab 0x375e4a983650e79)) (q (w 0x23025fdcbfb13ed 0x47c3b74dd98746 0x5245ed4ddb8ea2 0x8343774ddd826e) (w 0x2f565ea86888ddf 0x226a6efc2a913a1 0x16640ce4acf959e 0x37862f185db04d2)))) (q (w 0x2062224c4490831 0x1df440888131bbe 0x378e0bf8bba9bbf 0x10bc51d83e31515) (w 0x1bcb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(2,36271648864107700828045351),(3,14794586003383372562438),(4,1026919682631073931),(5,9664806928),(8,1425454),(9,8892389116998885998797),(14,2535581007247792759327057645002784),(15,3367548648892260790728930442054176270729756678),(16,827043686533867342118183862342),(34,71334740861516989502693515),(39,1139547609419415733),(54,1103507267864068296),(66,6494010606653822582924),(69,8929151952371149299727),(71,68009751991583458383241356),(73,940939013525403965817992208413),(76,9150666051479267909830),(78,15532527832722422530067),(79,47689867897405986416921665534679031834),(80,2329628210755845754353800604291128457927768055806217674778),(85,7159938205905548295119050396401693),(86,132506990280785),(90,212523165492200682788326650029407069528578917757329434),(99,1121528814205796553),(109,68010231737543660301041803),(113,91282533294896190184472590),(114,10470162465),(116,6936786507619185672332),(122,136905506881717),(129,8633913992795529773222),(131,3579078221848289452046),(134,111225787599529900205940815),(138,279806791223248854758038175773),(142,10469777441),(144,16980525283),(153,119857236893723),(155,1368202),(156,1400970),(157,1466506),(158,1859722),(161,18943669410322359421730862438394748962),(163,14905419600110310195234),(164,1384586),(165,1417354),(166,1482890),(173,194621209362531),(176,2089335797133173826439968242941962),(177,1324083581899038726),(178,1324114368224616454),(183,126455515512999),(185,10552573523844911292448),(189,7674638247921580048399),(193,13423141001),(194,9150675063626660593871),(197,1089998118584795305),(198,1908873),(205,1026942225236975816),(206,4612208486565724749856),(207,37782510945687009552105504),(208,10994736881380184383498),(214,1058448728514674830),(216,1053944579064430763),(217,1053944578930204810),(222,16644882529),(223,563003285641297949),(228,53199193202684587280572558),(237,94902890714776554564698127),(243,584378731421040985658298343599),(263,2271877479334687806636249575604240),(273,131953275027600),(274,57491443542417847953778846112267059206),(278,1378164161628233746),(282,133053390684339),(284,34458075581661781965504552),(285,68915671633582329186009230),(286,9187573055923462873301),(289,1445764887162249230),(292,517249969341432039186687935647780430217282),(293,2312459644815663563120083462258719),(294,12685058214),(310,1441220608355901472),(312,517282369375258677201055587897399556145186),(314,74957828291418468139728920),(323,1589832797848731696),(334,2974049),(349,138551150198940),(350,9335151509361906786461),(365,616566985867709923647262515232),(367,14794739153262386675778),(377,72846340947973834312122568),(379,1468229558448218118),(388,8892393620597372199057),(393,9298244509318174679241),(395,9335137988668561154249),(397,13356040329),(400,1121523865262686420),(403,9298244509318174744777),(406,1445708812606111776),(409,194067560792096),(410,9187523510829668040902),(411,12765628834200420605963),(412,9187564032779745624237),(413,470970237928200221631537325737655631298570),(414,2434178864865468816020628893401122),(415,76171514199765411257778348),(422,8043721780623295242378),(430,1441184319573065757),(432,936862535571259531),(441,9298244509318241714317),(481,1026944424327389329),(495,1522279351851835410),(501,1121528812326559913),(504,4169450593402606714912),(506,1393959929388056814236432653625223710675165216),(507,37782510941179011878223904),(514,1089975026021990566),(517,86445796998759650079014943),(520,1585320401054597145),(526,1504253408134668358),(528,12987052816778052313120),(542,133055538471123),(546,24181431311140196295327758),(548,66801232180504429300596878),(568,1139536064883155144),(569,1026942225773822109),(570,1135044011537080521),(571,127558852821199),(575,1139536065151606984),(578,1139536064882999453),(579,307042983687456028022492430370),(581,1135030266232520860),(582,12987016787981636993041),(585,1121528813870399695),(586,139104932921525),(591,2535581007247682056356713288040480),(593,175934276075552),(597,1121523315976560841),(603,16242262243),(605,15705358563),(606,1062978720112394410),(607,136355079839911),(609,2535581004225145997741678519263246),(625,1049465722005815506),(637,1121529913650503881),(638,13282196222757367775272),(647,1080992019110232232),(648,1117020816129196200),(649,1117024664621220008),(657,1121515068766748853),(660,130305752514731),(666,9335174029561080512725),(669,1103507267192979656),(671,132502896582795),(672,307042076882487431396084695084),(673,1085494517279621265),(674,96218408640561),(681,136905574113449),(682,1135039063399415980),(683,1080994218401956012),(684,1135037413930541228),(685,76171182131349388753494155),(711,16443195571),(713,134704335896755),(719,113809185431598),(720,13577366650333038239821),(721,4427745561524495081490),(725,1094498968560877749),(729,1135043461982863572),(730,1117027414004367540),(731,1135041810500378803),(735,213863065600102),(738,4612231007314788188192),(739,1085487920612253835),(742,4464621021529240887328),(743,124523824041332732282142752),(774,14351864145614343323654),(775,1860080661596823626),(776,1630361895557636173),(777,1121528814004191399),(778,14315123789751604543522),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3023169),(783,11179654694176389595150),(784,3547451),(785,1121528813870399686),(786,3318025),(787,3318029),(788,3350797),(789,3481873),(790,1058442681200550027),(791,9335174032309725266120),(792,2351385),(793,3449113),(794,3547417),(795,3416349),(796,14020088505352482938909),(797,3023135),(801,3514655),(802,238046415151118),(803,14647165183078376472610),(804,14794739135668052885538),(805,14499591248083033849922),(806,297140067577936480091343749186),(807,215512333041766),(808,130872714015405558066536474),(809,3186983),(810,67707520536667155497836680),(812,3350823),(813,3186987),(814,3219755),(815,2028448957264014187371642673709073),(816,9187505493132019638479),(817,4169216388078565064718),(819,936862535235518608),(821,34155991687194967395319822),(822,1089994819513213129),(823,1360149213027319846),(825,102261091418145),(826,16711983320),(827,623996742093032377854448730280),(828,3383611),(829,32340979549718945017839630),(831,309519165923789295375412863002),(832,2515266397298923014271456770277404),(833,3350845),(834,1130563),(840,4169432579003828797472),(841,3187015),(842,2028448957264014187361744988487686),(843,222109402808422),(844,14647165200672710262850),(845,224308426063974),(846,14942313105852063088706),(847,15052993570294320398402),(848,3219811),(849,114363102224523),(850,15089945614031377539106),(851,3219787),(852,6368958896100940945220405467365416),(853,16644882619),(854,262466865186225991416331452422),(855,3023183),(857,3481935),(858,564568667813843078033297686688),(860,3187027),(862,616567590663134074276434059464),(863,297137347494716228791800496162),(864,297135835857880420980431011864),(866,14020088509201847386163),(867,2842911),(869,3514715),(871,1130597),(876,3023201),(877,2842945),(879,1130526),(880,37783211944482009621430304),(881,117570471193471488694116358),(882,3383655),(883,15033565217),(887,37783101309053563100954641),(888,2973999),(889,3481963),(893,15436169318),(894,277331515939597768003812868140),(895,279806791223248859707182989344),(896,16241475698),(899,136354877874273),(900,16107257968),(903,297140974714950986839901093940),(904,584376614251204040031361687691),(905,10470113308),(906,16644128888),(907,15704604778),(908,3579064710499651502097),(909,12802522322347705884742),(910,623996742093032377856596467912),(911,3449209),(912,11585118278274758623261),(913,136905573990579),(914,23879015370781403396653070),(916,3416445),(917,1418702609883955260),(921,10551893412126692425745),(923,15827815375332908326944),(925,1026919683100868776),(926,8634116677870720508108),(942,1130520),(956,1441184320109936669),(957,1135041812513890484),(971,27808651491857247890653210),(972,1026944424058912928),(986,1950108670390173727),(987,13825556558),(989,12483379258),(991,1085489020191482032),(993,8265123215508995563547),(995,14630862938),(997,15033516128),(998,1085492869623152800),(999,116561924391050),(1001,614091105900292572028834799814),(1003,9298244509318241714380),(1005,1292583126337929242),(1007,8855486620551492485288),(1009,12765709898993713274909),(1011,1135006073687965820),(1012,9298244509318241714379),(1015,76171514204269013099806900),(1016,34155991763778153507848224),(1017,1117024664621359281),(1018,1657452763560935472),(1019,37782510941183409924735008),(1020,37782510941183409991843872),(1021,114859759342613425759420448),(1023,16711983329),(1024,37782916774041237999452192),(1101,133605361385670),(1102,13429788191944845393964),(1103,95667176218673),(1104,12322934001327489499206),(1105,136355549855856),(1106,125359158403281),(1107,113813011112078),(1108,1058460275534078091),(1109,3383583),(1110,2629919),(1111,8486515700934635012296),(1112,157783945510944),(1113,1288079525166710815),(1114,10552654622728702066785),(1115,15436029976),(1116,136354878718048),(1117,95668988412047),(1118,932357836364963985),(1119,3547457),(1120,37783101309046964621672465),(1121,157783677075488),(1122,8264979067335235330075),(1123,623997044361353740367232049351),(1124,3383599),(1125,1585320401054597151),(1126,8486484160886587252763),(1127,111232981865750740873904160),(1128,194065950040078),(1129,8855473062466563088465),(1130,1080943081916342302),(1131,1139547611231617208),(1132,3200310760734831579685125968665057646197620768),(1133,126458870571104),(1134,2213825487468602114080),(1135,166579770097696),(1136,36574175444400738629181472),(1137,8412692695292820635790),(1138,128658296479850),(1139,100953275877079429279244362),(1140,1026937277300465809),(1141,3547423),(1142,4169450606595873783822),(1143,1441214006924009504),(1144,2482463),(1145,1080949679992578107),(1146,136354878406714),(1147,544988887400284185),(1148,10551947470165694996494),(1149,133603213639846),(1150,11142315338119512449038),(1151,113256207859745),(1152,75264044959197960802336949),(1153,981898531575742554),(1154,1013423728900579470),(1155,15089999657227509891106),(1156,1121528813870244045),(1157,1441220604195176496),(1158,132506722082992),(1159,14508844018487257410519054),(1160,1445688469694529562),(1161,1445681871819456526),(1162,1771099121151472033806),(1163,127558852821167),(1164,270242368069033998),(1165,3579082725447983947790),(1166,3121505),(1167,1085491219751624864),(1168,1058460275534569670),(1169,3514721),(1170,2892097),(1171,1445708812874547232),(1172,3579082725449796026397),(1173,2213825487468333629454),(1174,1860030631871299598),(1175,29319698112943135964528654),(1176,1085491219751575712),(1177,3514703),(1178,24181431311148993462222862),(1179,31738103154494604124217358),(1180,3121439),(1181,1292586425543950368),(1182,3121473),(1183,1085492868750647503),(1184,3579082729847909646368),(1185,3383643),(1186,2892123),(1187,123615100291544634567647238),(1188,3416379),(1189,2580767),(1190,3121499),(1191,16912564348),(1192,9335079445721628926112),(1193,127007553347786),(1194,3481903),(1195,1026944424327389391),(1196,1085492869623087313),(1197,3547439),(1198,103915594293390),(1199,14315123807345938333762),(1200,14020966716625668972576),(1201,14315123789751940145186),(1202,3383631),(1203,3579082724901046706193),(1204,3416411),(1205,9335174030110500782264),(1206,9298280537558256320614),(1207,127007553347726),(1208,1139547611231748312),(1209,127558852591791),(1210,2744607),(1211,24181431293125797785845777),(1212,127005338452110),(1213,138548934582331),(1214,1035930179346415677),(1215,1089973374874959933),(1216,1121529913046401237),(1217,252227969559552014),(1218,842269899086766219),(1219,932347939015483531),(1220,8855450582408893153424),(1221,1035930179346415643),(1222,16711983288),(1223,132505715417264),(1224,72543814295617704243101838),(1225,3481969),(1226,1135030266030686301),(1227,1080987070167130256),(1228,3383659),(1229,777502516148493539412450148399),(1230,1441182670238515217),(1231,2066251534878657216526),(1232,70730204160228680669446282),(1233,8634058125027579117706),(1234,34156139382775536758947882),(1235,833263249520951440),(1236,623997044324487280414646984908),(1237,1135037413930401964),(1238,9298280542513307254996),(1239,8855274904080005603375),(1240,132505044336841),(1241,11142315338119445266446),(1242,2213825487468602064910),(1243,1878069771875614780),(1244,8633913992245169733770),(1245,34458075586179676921987090),(1246,173177108365344),(1247,9150422825756194070571),(1248,4611951757196500664346),(1249,96218677321870),(1250,109411771653779054783848495),(1251,3416427),(1252,1085491220020134095),(1253,1139534415481405600),(1254,131953073455153),(1255,131951059410991),(1256,14020088508102268911676),(1257,136905573990505),(1258,13577366650333239574576),(1259,127007486197902),(1260,1026937277166223559),(1261,1026944424931451080),(1262,123709756711120),(1263,122407096840658888262115334),(1264,1080963428250878096),(1265,132502896591017),(1266,1103507267595632840),(1267,125359426838732),(1268,1121521666642092236),(1269,940931152814725640233459089440),(1270,16644513965),(1271,1026944424931295389),(1272,41875732786451682386022610691887317136),(1273,136903694680169),(1274,136903694032953),(1275,75264635363109006095352008),(1276,1085491219147604166),(1277,123709555318944),(1278,123709823721632),(1279,13577312604388663763017),(1280,136905573990569),(1281,5111783787408652626005325860470984),(1282,8412728726288929980573),(1283,3394610777814538125343),(1284,18136064199188913963876366),(1285,127007620407462),(1286,1292566082363932698),(1287,1441220603993653277),(1288,8855450584058294812829),(1289,34155733486843123370377230),(1290,13356005721448725102666),(1291,1121528813870252208),(1292,104576031414278396255133725),(1293,76171219020335037466517712),(1294,15772319955),(1295,3579064711049474465818),(1296,29319698112917294823981070),(1297,4612172457219889520669),(1298,1288061931168718877),(1299,12765709902292852490266),(1300,114363102093451),(1301,1562802403186245664),(1302,29319845736440270149648410),(1303,3579078226248215167005),(1304,1441184319908610073),(1305,184170345390094),(1306,1441220604195110944),(1307,13577312604388730871887),(1308,14905419600110645796898),(1309,9187573055923462799573),(1310,132506655146153),(1311,122408351372412926619615298),(1312,37782510941179011878215697),(1313,1085463729074946190),(1314,4612172457768638677040),(1315,37782916796576828322414617),(1316,932356186829086859),(1317,9187577559523492823249),(1318,1950127361886519325),(1319,623997044361407779714067169424),(1320,104576695564619044209549341),(1321,175933739204640),(1322,75264524660127665212891353),(1323,34156139369260888311283782),(1324,1035946675645563080),(1325,136904768684201),(1326,13577312604388260962351),(1327,75264635363109006095425736),(1328,136904298954960),(1329,1035929081311772840),(1330,1562802403186180128),(1331,130307229155533),(1332,1121523315976634537),(1333,13577312602189237706800),(1334,136904701657257),(1335,37783212016548400826384464),(1336,1589839391898402848),(1337,14020088512500382269497),(1338,1121530463808970968),(1339,1589821252104241226),(1340,1855536378965262368),(1341,94904624852840169098043423),(1342,10551947470165627838481),(1343,1080992019110232231),(1344,1950127362087976992),(1345,12765561280205473407007),(1346,29319845736440270149992480),(1347,9150593983438795636934),(1348,23021360656574428748874877627561491745181159129118),(1349,9187514500330804592840),(1350,247605539200129040543652315146),(1351,127008090243279),(1352,1418702609883824188),(1353,1121528814205984976),(1354,37783101295536165739692064),(1355,66498742345067554189582476),(1356,623997044324487282064988283088),(1357,10551947455322220896270),(1358,1589839395187032124),(1359,123708816728209),(1360,616559428347343398083389521968),(1361,1292601816491884576),(1362,68916852369334729495330955),(1363,8117414157133615824923),(1364,76171514204269013838307544),(1365,24181431311140196295327761),(1366,34155069322960886986653713),(1367,34155069322960336895287313),(1368,8265082710607321956496),(1369,127008761258150),(1370,4612208486017445355549),(1371,2213875027614258954266),(1372,37782916796570231252451357),(1373,1441214007192444960),(1374,9187564041576979701936),(1375,11745214602),(1376,1103508916796039375),(1377,119853277724705),(1378,157783945576480),(1379,270246766115545114),(1380,8265082711149895884847),(1381,34156139369251542462447686),(1382,127008761307302),(1383,73450766964291902237212876),(1384,15369437304),(1385,2535581007851665260734022372622370),(1386,1445724207648178236),(1387,13577366650333239771216),(1388,4612203982417885093917),(1389,136903694680181),(1390,940931153109909574209830871072),(1391,127558852821177),(1392,139104932790453),(1393,1121528813870399704),(1394,7383693401798483610300883088785451),(1395,3579082725447983947802),(1396,11031603344631304355874),(1397,492732477980334266989899538464),(1398,747785909949320968928634470447),(1399,1932097572630626384),(1400,72543814313632103021019278),(1401,8892357587952868163744),(1402,15369625702),(1403,1441218407722090521),(1404,14020088509751939129436),(1405,12766119727110164136007),(1406,1089990971088339142),(1407,132506655146185),(1408,136904701657289),(1409,133055538405577),(1410,936862535705018507),(1411,1085492868750647441),(1412,1089998118048170185),(1413,132506990485680),(1414,136904500256972),(1415,1630414672719790122),(1416,127558852665510),(1417,623997044361412295409798979800),(1418,9298280542513911234761),(1419,11806479189566281744401),(1420,1089999768187879590),(1421,1441220604195176480),(1422,1135041812513849533),(1423,238046415151130),(1424,1139547610493419733),(1425,136904701575337),(1426,9335174030111171870889),(1427,1121528813870399654),(1428,96723363782084074471358512),(1429,1121517817747382456),(1430,136904298832075),(1431,11621863147636018077725),(1432,113259361722383),(1433,13577312602188029493265),(1434,1914091971288039472),(1435,41875103893086548683103082899711459359),(1436,1080966175620202523),(1437,1089970077414260850),(1438,837768498281513018),(1439,1562793056464879630),(1440,8412526042313250930856),(1441,96768768688283),(1442,98967590600734),(1443,1661872248267030542),(1444,623997044324487282614945054891),(1445,1094503917638443174),(1446,101716571013289),(1447,1080977169931051089),(1448,9298172442926029996188),(1449,1117012560865607769),(1450,32988503203857),(1451,8265123232005697019962),(1452,12322906976431257542726),(1453,12322906976431257542670),(1454,12986944725439192760337),(1455,76170628652458287555674268),(1456,2957607),(1457,851283146326794409),(1458,1135028616763613340),(1459,1053911039865626654),(1460,96216999387166),(1461,127558852501670),(1462,1085466478122491934),(1463,9187577558970179903655),(1464,623997044361407791257462669479),(1465,1008923428546789520),(1466,828760199850746027),(1467,113809185431582),(1468,12987016787981905813536),(1469,72845455256518530608226440),(1470,1053944579802652841),(1471,1085466478122246174),(1472,1121528814205984944),(1473,1139547611097038878),(1474,136905372663977),(1475,981843547941068830),(1476,8892357587952868196564),(1477,12765628834750780792858),(1478,9335174027362191507637),(1479,15435980830),(1480,1121528812594897041),(1481,9335174030111306186969),(1482,1135026959375114270),(1483,119860392050843),(1484,1013423729169260689),(1485,1117024664621293736),(1486,66526963769374),(1487,70428415436174596618125454),(1488,72543851202621599353782416),(1489,9298212923638247186507),(1490,134702523916454),(1491,1049465171511754958),(1492,96768768655499),(1493,1089973376754548902),(1494,123709823844433),(1495,626471413208890032881357258924),(1496,1085491219280551951),(1497,15771516958),(1498,15771574302),(1499,74962256293718159898493070),(1500,37782510941179011878223901),(1501,9298280541963685331113),(1502,136903292166328),(1503,12987016787981637378080),(1504,1121528814205788361),(1505,1121529362753642697),(1506,1080994218401956011),(1507,4612208486565456117789),(1508,18112759891526742782501747786997104674),(1509,1121530463808970936),(1510,8744810635517526139046),(1511,138553901154425),(1512,37782916841612276182507549),(1513,16175112368),(1514,11843372707404541820988),(1515,309519165923789313519502458912),(1516,96768768565387),(1517,9150666051479267508390),(1518,30789479948305),(1519,16443146389),(1520,1121523863249158325),(1521,8265069165717538734161),(1522,113811198697502),(1523,16309338339),(1524,13355924648408021327914),(1525,927838292006977680),(1526,1058442681200779430),(1527,62871780364736984255660168),(1528,1026944424931434653),(1529,124806650757288),(1530,1026923531391565992),(1531,1135041812513841332),(1532,9150566931049000927325),(1533,5111783787408652626005326196048072),(1534,1085463728873414798),(1535,842272647530389643),(1536,13023964328121953026096),(1537,136355549855841),(1538,10403045406),(1539,1040427732599791755),(1540,136903225057464),(1541,1657454962584387632),(1542,127005942497455),(1543,16308322334),(1544,7651278878),(1545,76171514217785310546690228),(1546,136904432885932),(1547,932333644021883019),(1548,98967590600728),(1549,927840490828922958),(1550,981870484633411611),(1551,86446239585456102966550542),(1552,8265123242997524987979),(1553,32342160285471893740584991),(1554,96218407903275),(1555,1085489020795486384),(1556,1008905284121591904),(1557,85768014356507),(1558,6862891406993494630427),(1559,225322920576877649162462814222),(1560,810742502202146832),(1561,1035926881885814886),(1562,264946673646399610962649014289),(1563,133606300934345),(1564,133605361328329),(1565,34155733486838173420224543),(1566,12322780866295170981919),(1567,8892393620597305114769),(1568,1621361843598065703),(1569,8265069139324829949967),(1570,2914801762269296590879),(1571,12322861933837510909966),(1572,15435874337),(1573,6936696433977169379421),(1574,10551749296938616569873),(1575,136347495702561),(1576,837770697841623155),(1577,123315045737123898500644930),(1578,91284746525813397331984424),(1579,111234162421339913628229664),(1580,12766061180315008196639),(1581,50180425894263872336332128754988285986),(1582,5276039047450007519264),(1583,614084152805446894347713445920),(1584,106390084321065885076029457),(1585,932341891634380939),(1586,4169432579003828666385),(1587,1085497267669303441),(1588,8892393618398617657520),(1589,227808473021294574721170669599),(1590,1085495068646047889),(1591,1657386792259280913),(1592,96218677100593),(1593,7708172341677700124820318760296474),(1594,75264598474125008059506897),(1595,96768768655375),(1596,2213875024314985824270),(1597,623996740063539188493866762271),(1598,37782510941179011878092831),(1599,18777373921608059924081185396179214370),(1600,2170445636063934371261629612638225),(1601,8412728728488490205391),(1602,136355750314104),(1603,9187564041576979857568),(1604,8301994203254759858316),(1605,8043483056850581823504),(1606,75264524628598617919791264),(1607,9187505493131415257245),(1608,76473745672688417816322255),(1609,1360184397399375886),(1610,122406174417886809864421391),(1611,9335079445721628868768),(1612,1292559484488859662),(1613,11585037196439035723823),(1614,127008761045097),(1615,127005942481071),(1616,1860036677842763807),(1617,1445705512124678175),(1618,3357577669831595130911),(1619,76473745650164369412497576),(1620,13577348635934797013040),(1621,127005405601849),(1622,86441553765684210439553055),(1623,1089973376754507945),(1624,13577312604388663779376),(1625,9187505493132220924064),(1626,75264524628598619060306077),(1627,9298276025712023183453),(1628,127558852329543),(1629,1734183115005916078094),(1630,1771099121151472033809),(1631,211690075355078673),(1632,96768164479022),(1633,1010189298781407367250458460177),(1634,932341341543014539),(1635,66497856824778177679360139),(1636,14020088509750865256508),(1637,1067478468093370536),(1638,927827293534535741),(1639,1878135743177261116),(1640,1121528813870096557),(1641,1121523314097201318),(1642,1002758937318736161087940681743),(1643,1135041811104358579),(1644,1121528812259319953),(1645,788225053955334286),(1646,842269349196734606),(1647,127558851551271),(1648,122105197386626057571155993),(1649,1288072927291637791),(1650,96218610016398),(1651,16644980760),(1652,16644874355),(1653,1026919682631098536),(1654,1445717610041507888),(1655,2914855805465093472273),(1656,1507466),(1657,15436169331),(1658,16242229386),(1659,16242229278),(1660,126458870521952),(1661,34156139337732942140399648),(1662,264946674384368444856428871694),(1663,34156139369260889183739936),(1664,34155991763780352463994912),(1665,4611902208803768344590),(1666,104576695564622343550132250),(1667,9298140877039728304144),(1668,1135039057962598461),(1669,8855419025868774957083),(1670,309517351944682983435171766286),(1671,8043708243427744768027),(1672,16644980966),(1673,129357276573792385525563407),(1674,1121528813870317752),(1675,136349106462736),(1676,136355683368976),(1677,1139547609419653304),(1678,32342123247850964247633937),(1679,9150639005139001606187),(1680,136355683876942),(1681,4612231007314721079328),(1682,76171514087164425658630323),(1683,136354475171936),(1684,85771571437601),(1685,16644923422),(1686,851283145185796126),(1687,8855491110951476633678),(1688,810742502202245148),(1689,16644882462),(1690,1080962878159519856),(1691,539769061058762446553242501160),(1692,9298212975316300472413),(1693,5111711970866114490478215791067284),(1694,9187573055923462537397),(1695,12359732910583863271455),(1696,9335174030110903369933),(1697,104576031436796394391986205),(1698,1026919682966642856),(1699,32342344752912628957028366),(1700,136354878062608),(1701,8855491099955487432747),(1702,927843781712404495),(1703,128658296430698),(1704,1288082823701585949),(1705,15200680128819680215100),(1706,794657),(1707,981883686357368922),(1708,1116994968679555130),(1709,9298275991627162722397),(1710,9298239962829606887517),(1711,46528334626506628647488815721619783686),(1712,9298240005716868702286),(1713,940910601039015841510602686524),(1714,264946977058585738679398121486),(1715,9298140900131283918875),(1716,9298167940976811344081),(1717,16175112400),(1718,86446239720610822038487071),(1719,127007485902986),(1720,15503843466),(1721,8117553796212875042955),(1722,8929151952371149709393),(1723,708167596529302821601418797088),(1724,708174246064032542235635736590),(1725,136355684155504),(1726,9298212957725321977899),(1727,136355548913776),(1728,131956831314032),(1729,133057014972528),(1730,133054732230734),(1731,133056343687246),(1732,133056612319338),(1733,138553901154419),(1734,1026919682631073959),(1735,86446239810705904330080287),(1736,8523422702080093708430),(1737,72846414748459278496555184),(1738,8043618171433854951451),(1739,12322888955985366671374),(1740,111527207249060129654824974),(1741,73148498426729669305155752),(1742,111225787599529899735777297),(1743,10552519480646496944159),(1744,127008761061545),(1745,15436914809),(1746,120410416439480),(1747,940906973449409311594649436220),(1748,136354878668890),(1749,8634085101539662078048),(1750,9297861642867312123931),(1751,119856431841313),(1752,138548935098401),(1753,131951865233441),(1754,1288061931101593625),(1755,9150666051479267565736),(1756,76171219006822039359824091),(1757,34155733486838172413583386),(1758,74054823978158554413744268),(1759,1085463728873414795),(1760,72846193157824270782759051),(1761,126458467917914),(1762,4612231007314788180000),(1763,4612231007314721071136),(1764,8892357580805170086086),(1765,15368724513),(1766,1657386792527921199),(1767,4422025845073779622935226843660305),(1768,38884381549102805915778324874065657998),(1769,1094501717541298383),(1770,1013429227398725752),(1771,8634116679520659046607),(1772,37783101309046414865858577),(1773,131951059927073),(1774,1117024664487215242),(1775,940910601039015830519781490746),(1776,75264192533107112520679456),(1777,9298280541963685273767),(1778,75264598474121708517834952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x379e1fe84090b2d 0xff42048a8f14bd 0x10626f4c42f0cea 0xaa43774deb862a) (w 0x37b643782ec8ddf 0x4230ec61d0585 0x45c3be4def92f2 0x1c6c5c54df18ec2)) (q (w 0x201c40288110e37 0x21045c588529be7 0x163420c4df5911a 0x37de18f83150bb6) (w 0x89a6d6cdad10a5 0x26f41424df9839e 0x369e6d3884a937b 0x24d619881991269))) (q (q (w 0x25a46fa84411b4d 0x2f342b94dfb8e52 0x1aec0bc86489bfb 0x28d44b081b70992) (w 0xb1430183ef07be 0x212c6568838836f 0x270434381991156 0x14bc5e84649858e)) (q (w 0x1e0c5c5878a8d77 0x25a414282a10f02 0x30746cf863d1292 0x1ddc35d87ac97a3) (w 0x37fe3d0879f0f56 0xa0c098809b036d 0x25244bd82851bf6 0x18f445586870e52)))) (q (q (q (w 0x1edc61187c6836f 0x1ede2f686df0e2e 0x250c45f87270ff5 0x30ac5c582a10d9a) (w 0x1e7c3d587770f62 0x27aa3fdc5ed0f42 0x1a1c31e872912f6 0x28442549eb9156)) (q (w 0x28660e80110332 0x1ca40508dbf0251 0x18f40c786371292 0x15e43fd8d9f17a2) (w 0x3fc3db85ed0bca 0x2e4409440a18aba 0x379407a850b0012 0x17b42f28d6b1436))) (q (q (w 0x308c4294dfb894a 0x38063d9888d1082 0x2d942f68dfb0142 0x114407f87b70bca) (w 0x6de0db8d9e8143 0x30742f2857908a2 0x380407f85ed1bfe 0x17942f684510142)) (q (w 0x3dc3cd40a181fe 0x1b3447580ff0be2 0x20443be80c51432 0x2843cd8807100a) (w 0x2862f885ed08a2 0x664359837d1071 0x2a246b68bd10c82 0x17c42f685e51762))))) (q (q (q (q (w 0x6da544c3cd0722 0x38046ff81b7983a 0x1d8c35d87649bf7 0x37fc0808db30eda) (w 0x1df40628df28203 0x28d235dc79b100e 0x7bc3438db383ee 0x44455818f02da)) (q (w 0x1fec5448d9f17a2 0x17b42f883910d76 0x36b44bb87568ff7 0x3943fd87b31082) (w 0x1aec2f283cd1bca 0x1fee2f685f10722 0x1e043c1871b0f15 0x36c46ff8c1d0202))) (q (q (w 0xbbc35d87fb1bf6 0xe441fe8a590832 0x2d9405084b116be 0x17b42f2857908a2) (w 0x376439c40a18be2 0x1aee3cf87ab0f5a 0x211c41a8c2310d5 0x2a2606984408ff7)) (q (w 0x3fc0938aad0ead 0x2d96029875696bf 0x12c41c883c306f6 0x110c36486b316be) (w 0x214c449833101a6 0x21ec3d9888d1082 0x20fc2dd883696bf 0x22cc3638a8897a3)))) (q (q (q (w 0xf5c6998da90d8f 0xc6428485010832 0x12946b58a1b13de 0x2e2a280c45101fe) (w 0x34c1988053167e 0x20d43d3886b0e96 0xe444ac83cd108e 0x36b428084b09b5b)) (q (w 0x1d2a280c47d08a2 0x37b441a886b1bb2 0x9cc5224dad940a 0x1d0c41f8763041a) (w 0x9c26f2cd2f1076 0x21a444588870536 0xcc439486870faa 0x281c31e88ab059e))) (q (q (w 0x2132138c8b30d8e 0x376642587451bb2 0x3292138cde504e2 0x20bc3a1829b041a) (w 0x8345944df39076 0xcc434388870e9e 0x9a44598a071156 0xf5c3634b29977a)) (q (w 0x37642f685e51652 0x36b418182711be6 0x3fc25281270d76 0x1404240847d08a2) (w 0x2ca62f285ed0142 0x1aec6d6c11f0eb5 0x17b43d383c30e72 0x14c6a446bb88fa)))))) (q (q (q (q (q (w 0x2a2436688eb01fa 0x9c42748daf01a6 0x10646f283d70b2a 0xc0c18f83151bee) (w 0x354a07ec5ed07a6 0x34c5c589430536 0x211c41a886b10de 0x12c435d80fd0786)) (q (w 0x120423e84511652 0x17942f680a10a02 0x1794228850116be 0x3f6050847d0bda) (w 0xc9c50d850911e9 0x20344f7847d12b2 0x12065a389d484e3 0x1cfc10680530746))) (q (q (w 0x13a447a4501824e 0xc546fb84190b2a 0x204c28084b1063e 0x20644f7833104e2) (w 0x1e6c40388051022 0x179405080fd101a 0x306a050c5f10bda 0x107c109870f046e)) (q (w 0xfd43fb80110846 0x9a42b9819d03ee 0x177c1a8836906de 0x2e9c1fe858d0912) (w 0x20fc6f082db0a16 0x20bc3b1829b11ee 0x114441888331036 0x157405085e50af2)))) (q (q (q (w 0x9c614d88f681fb 0x140642d888b0eda 0x2d622cacb731ad1 0xcc44b2894315f6) (w 0x1ec4138875a8d77 0x371442848f78f46 0x23dc57dcc231086 0x2ca637385ed0a02)) (q (w 0x1e8c3d2879d07e9 0x260c3d043f58d8e 0x441348b3107ea 0xce410985df03ee) (w 0x241eb83fd0b1a 0x2a6428580f5174e 0x1edc07e8b290b82 0x15742bc84510dce))) (q (q (w 0x2842ca8d6b1436 0x311a1fac5ed0bca 0x1d5c19880531a7e 0x1ecc446884110a6) (w 0x179422883f510c6 0x20c21fac0a10bda 0x44c42d459591fe 0x1c6e069871a8d8f)) (q (w 0x2d1447fc3fd1721 0x2a6428580f5174e 0x35ac50d845111ee 0x1d92594c5ed0bca) (w 0x9c6421885104e2 0x2bee2f68afb0a01 0x3d45d388ff0011 0x3f457d8a990a16))))) (q (q (q (q (w 0x35ac50d84510f6e 0xfd459485ed0bca 0x42c3b347b78142 0x28459487b71aaa) (w 0x165407e47b787ea 0x140447b82710e36 0x106452c82ef14ea 0xf2c24483fd0812)) (q (w 0x11443db839106d2 0xfd405085ed0bca 0xcc40898a0681fb 0x1ecc446884110a6) (w 0x17b422880fd10c6 0x29e207ec5e50142 0x4943a142718d76 0x1aec6a943f59062))) (q (q (w 0x1c6e3da87308a03 0x1e7c417829b1ac6 0x2a0c4a689d08f6f 0x216c61087a30536) (w 0x1eb247bc85d1086 0x23fe138839f1846 0x2de4297829b1539 0x36ea47fc8ff109a)) (q (w 0x1eac425888701a6 0x23dc2f287b711fe 0xe7c28048ff8bda 0x140614d81130f5a) (w 0x1404363c6c70f55 0x23dc47f85951586 0x28407e85ed08a2 0x9c408987b28a03)))) (q (q (q (w 0x21044298893073e 0x11442808863111a 0x3f42f280a10bda 0xe84092827081fb) (w 0x9cc38f85d08a03 0x2a6424c8c5f0daa 0x26ec5d3841f07de 0x2e2c21f80cd07ae)) (q (w 0xe4c198880b0af2 0xe4450d84f30732 0x20443cd811304e2 0x2844048807100a) (w 0x17b42f2880d08a2 0x17462f880fd0ec2 0xff407a8b911679 0x356454c850b174e))) (q (q (w 0x17444a186d10932 0x44c13883911436 0x140439f880d0f36 0x201c40285ed1022) (w 0x3f42f884511012 0x338a280c5e50142 0x1b5600885d191d6 0x1c9c4ea82c113a1)) (q (w 0xe7c13886bb0e06 0x204440c85011026 0x3f44048807100a 0x17b42f284510142) (w 0x1ca463940a18be2 0x2c6c34386891286 0x27bc1398d0f137a 0x10b414d883f0ec6))))))) (q (q (q (q (q (q (w 0x210441a882f085e 0x3f622888311072 0x22fc6d9835d0f25 0x7dc6158b8b0d9a) (w 0x4410c874484e3 0xa6c4f586490e66 0x7dc3d08853183a 0x4410c874e86bb)) (q (w 0xa6c4f586490e66 0x30ac13887ab111a 0x309c4f781f706ba 0x1144250842d1ad6) (w 0x1b340fb8a8084e3 0x1e8c1b48a83184e 0x218c421885b1842 0x100c22882710912))) (q (q (w 0x17942f680a101fa 0x18e449e8b1a84e3 0x27bc29782730f06 0x214c42688510eca) (w 0x308c6ff435d908e 0x27bc3fd87a68a03 0x31aa280c4510a02 0x1ecc4f7897b04e6)) (q (w 0x140443d88990eea 0x11441ae84510662 0x22344f781b686bb 0x10b41ae886b0f56) (w 0x17942bc8451085e 0x218a0dbc0a10bda 0x9c40db835d91ee 0x17b42f2845101fa)))) (q (q (q (w 0x45c3c040fd8142 0x20d421689ef0ec6 0x30ac3cb41b79062 0x4143c142718662) (w 0x6644bd82710f42 0x1eac082878a84e3 0x39410c801104e2 0x10b46b58c2713de)) (q (w 0x42138c4510942 0x309c3cb82190332 0x1b9c1b4829b01a6 0x210c42d8c210f46) (w 0x1144138848910c6 0x1d620dbc1b70806 0x4046ff82718216 0x42c3b441019b62))) (q (q (w 0x4044f784a18f4e 0x3f40db835d085a 0x2842f685e508a2 0x324150879681fb) (w 0x9bc3ba41018662 0x37d413f851f090e 0x22fc4a189990592 0x1b743688297052a)) (q (w 0x223420d84991282 0x14dc19e41b78fca 0x5e43ec886d07de 0x2c6c4e88cc90c0a) (w 0x10fc3fb829b12c2 0x250c36e88bf0662 0x126436987290da2 0xcf614d8da68543))))) (q (q (q (q (w 0xe7c1aecaef0e5d 0x1fda1f7c84d067a 0x1244420882f0b2a 0x7dc6aa819e890f) (w 0x44c0db419f8836 0x223442987b30662 0x309c0fb8487033e 0x106c2f684510aba)) (q (w 0x1244244836906a2 0x179407e80a10806 0x21042ca87b6833f 0xa866e382a0836f) (w 0x23ac15088b30f55 0x2742150c4990dba 0x44c3d6839f06ba 0x251424b435d8536))) (q (q (w 0x125e1cf8a83090f 0xfbc150835d0d8d 0xcc424b42a18922 0x223442988930f66) (w 0x11440cf81b70542 0x106c2f685e50af2 0x3f607e84910142 0x9cc52886db0591)) (q (w 0x205c3b08df10efa 0x67e406842f13de 0x420dbc323086d 0x363c59b82a18426) (w 0x174c25d85970462 0xf5c47581b71532 0x44c24c8a850dba 0x6240fb819f1012)))) (q (q (q (w 0x114450d8c270646 0x203445284030836 0x204440383310142 0x179440c88050bda) (w 0x67e2f880fd0f36 0x1df46ef894d14a1 0x7c20dbc8191022 0x13436881f70c1e)) (q (w 0x284c5bc849f0022 0x2024089839f19f6 0x204c29781b717e2 0x106c228879b033e) (w 0x179440c880d0142 0x17b440888070662 0x2862f880fd100a 0x40207ec8e51115))) (q (q (w 0x16a453a419f8332 0xd765618842836f 0x4434388ab1959 0x7dc10c8a3507df) (w 0xe8449d8732886f 0x127e1b487be892f 0x27da280c05f0021 0x25345c545378cea)) (q (w 0x2d9c3d6459593a2 0x1a1c26b892c8c1f 0x44c5328a828c73 0x9c608282708c93) (w 0x217235dcda310ed 0xe7c42646c79b56 0xcc450a471f905e 0x210c65687a28f6f)))))) (q (q (q (q (q (w 0x44c5158a828f7f 0x17362e688e08ff7 0x4743c281050f45 0x238610c81f2823b) (w 0x23963cf839f0f59 0x11fa47bcac51449 0x31464048ff885a 0x1d6c08b8776925b)) (q (w 0x3334420427184e2 0x22be1fe88ae929b 0x1a22377c3a30ddd 0x24f455d49bd999e) (w 0x27de69785fe93d7 0x2cf24b1c96112c5 0x3a2509c21b043a 0xb044ea4a2b825a))) (q (q (w 0x2664491870316f2 0x1472160c39f0dea 0x29e642088391a5e 0x1eb20b4c16919a5) (w 0x2a063d987ab0f6e 0x2742363c6c710c5 0x6ac09c49eb93d6 0xff42018a589507)) (q (w 0x2a7659881de950b 0x2b1617482eb0911 0x77a577c4090a6d 0x4f257dc2011a9a) (w 0x8344c14b29835e 0x18cc3454b3780a6 0x2d1e62788608d17 0x1e7a5afcb870f55)))) (q (q (q (w 0x2cfc21f4b679306 0x128c46b4b3f8662 0x296454283e68947 0x2fc45844b878142) (w 0x31ec3d84b8b93de 0x13fc2a68c12989f 0x2a2a609cb811796 0x217c1eb8a611606)) (q (w 0x28646a1844708a2 0x213c41e8331018a 0x181c2ed4a199a22 0x286458f86cc98bf) (w 0x286642780c5020a 0x2c4c58fc9db170d 0x21cc2178a61162a 0x182c1598b3a970f))) (q (q (w 0x28065008a4b057a 0x154635c1f10021 0x104c2cb4055809a 0x31ee4ed84a898e7) (w 0x30b607b88b31859 0x123e5c4849f091d 0x3ea640c05301f5 0x18c6b84ccd80a2)) (q (w 0x17a444b4ccf93ae 0x119c69fc84f19a7 0xaa43014d4388b2 0x354e2f588969a93) (w 0x29d468a825517ed 0x368e12d85de9ad3 0x11fc6d3c46d1605 0x36ae43984ad0962))))) (q (q (q (q (w 0x21cc5c5c46f1715 0x36ce078878e9b63 0x36ee20f84230d3d 0x371e44b85eb1029) (w 0x13fc2fa8de316d5 0x78466f837c9bb3 0x1a1c66fc8c912ca 0x1d4c045811f0592)) (q (w 0x84c10d83910ffa 0x15245c08a9303ee 0x1dc441e8adf096e 0x9a412a8b3b1392) (w 0x178c53a8b851626 0x22e21784ff10e6 0x2a4a56fc3c11a81 0x16b459d89590a9a))) (q (q (w 0x2b7c4f48a75170a 0x21cc27f808b092a 0x2984063847e8117 0x9dc59d854d10e6) (w 0x31e2178b8512d6 0x12942d68a010251 0x31c1e683c712b2 0x31e21788731b56)) (q (w 0x22b647c88ad1635 0xa8c1048a8d0a3d 0xb244ce83370bfa 0x22fc4b489c7058a) (w 0x2cfc1bd86b70d62 0xcde02988ad0662 0x205419b85f51111 0x1ebc4388053115a)))) (q (q (q (w 0x9a413b8b3b036a 0x1f3442785df01fe 0x22bc1eb83e107fe 0x2564545883d0ea6) (w 0x21cc1c883bb079a 0x31c58a8897170a 0xe2a045c08b085e 0x25a4221832b182e)) (q (w 0x31407b87010c7a 0x3fc3c7884f0f5e 0x12c4502845113b6 0x2c540458b8714c2) (w 0x22e439842f018e 0x31e09480630e01 0xe3419bc3bd0251 0x2fea2fec0c705fe))) (q (q (w 0x2f0a457c87308fe 0x298445782f90892 0x31c2fe8337085e 0x2a8c40a40c78116) (w 0xcde05f80d501ee 0x13e427b826b15a5 0x1a1c2b285630592 0x112632088ab1326)) (q (w 0xdc66281cf1675 0x14400889870356 0x112453e80fb102a 0x1c046b9884f066e) (w 0x225c20c83850702 0xfa429a85b107fe 0xed44ab84a514be 0x1f7441488730722)))))))) (q (q (q (q (q (q (q (w 0x8343b880ff085e 0x22c44781270ea6 0x11bc5e143379102 0x10bc4398a61140a) (w 0x9a427986908703 0x2a3c1ff85df0bb6 0xe041c88957066e 0x31c0938753041a)) (q (w 0x22c447887301fe 0x255a063c42f0f5e 0x12b425883b51bd2 0x22c439842f018e) (w 0x7dc64f8010818f 0x17dc40a433784d2 0x354c4bf4381909e 0x2aec19b82c48893))) (q (q (w 0x36c43c74337858e 0x17f607f8105095a 0x225c6d88d030f1d 0x20f402f8dab095a) (w 0x22c4478201018e 0x25ae3d7842f0bfa 0x904152826f0c35 0x1dc402f89191306)) (q (w 0x21c46d882a58f1e 0x804063883d0fba 0x170434d808b111e 0x1ebc21785fd09a6) (w 0x1f7443882a49403 0x223c10080c7107a 0x134c2e0869b0116 0xa963d7842f0bfa)))) (q (q (q (w 0x186c62a81b9058d 0x9ac13788bf12b6 0x80463786910e1a 0x9a45ee4a7d8cb2) (w 0x1d4c53e84f30bc6 0xe4415281270ee2 0x17f44b58a0114c2 0x1f74438842f0d36)) (q (w 0x1ebc045888f0b82 0xa9626980c7107a 0x10bc48b812113e1 0x1c344758c808243) (w 0x1d4c09084f318de 0x1ebc045888f10e6 0xa9400880c7107a 0x8445fa858e8243))) (q (q (w 0x5b464f85df04ce 0x2ea438045fd9646 0x84413b8b3a92d7 0x2c8c4b581210bfa) (w 0x440b68873085e 0x2e942ef4121854a 0x42c3b842a584ee 0x2eaa090c7af0242)) (q (w 0x280c53f85af0bd6 0x178c2ef88731812 0xc642258afc8bfb 0x17f453088af0897) (w 0x177c2f18ba707fe 0x48421780c70116 0x31c2258ba68bfb 0x48421788af05c6))))) (q (q (q (q (w 0x181c554444b8116 0x10bc439844b0bb6 0xf2459b87528897 0xb2431c8690915f) (w 0xf0c3a98053041a 0x22bc5458a5f07fe 0x42c2258a610722 0x22042fe82690ee2)) (q (w 0x1ebc063883d0242 0x22e045888f10e6 0x260a063ccb906f9 0x6ac0fb8979009a) (w 0x440b687011752 0x22543b8827317ba 0x1ebc045810f1a22 0x40a090c08b1a32))) (q (q (w 0x5b42f3844b93da 0x7dc0088897193e 0x1a1c164899d1636 0x1ebc0878d111156) (w 0x22543b88273102a 0xd244eb45fd8116 0x20f4026884f0c73 0x320407d88b30e02)) (q (w 0x344409088150bfa 0x1ebc0458d19021e 0x804636888e8243 0x20f402f899f03ee) (w 0x42c09082ff097e 0x57444a82730f5e 0x22c688816d0ffa 0x17c482883c897f)))) (q (q (q (w 0x18c1c645fd809a 0x94148897e915f 0xa4c0468089024e 0xa44093897e920b) (w 0x2414011802b011e 0xf3416281830526 0x63c44786870a86 0x32ec0fb82011156)) (q (w 0x1c042fe899f01f6 0x5ac3fe84bf04ca 0x484688815d02da 0x1dc413987af0216) (w 0x1122047c08b112a 0x5ae3c782c5141e 0x3e454d80c30701 0x1e3c0b586871156))) (q (q (w 0x225413987af0216 0x36c43e6416b8116 0x3444439816b024e 0x60e3b881210116) (w 0x34440938db1095d 0x1dc40b5808b0242 0xe0645580fa82d7 0x1a1c477896b0021)) (q (w 0x223c0b5807f0702 0x42c090804d0306 0x22543b882730f5e 0x330203fc08f0116) (w 0x1a1c16488ef03ee 0x42c0c1888f0702 0x22543b882730f5e 0x5ae03f808f0116)))))) (q (q (q (q (q (w 0x17c2fe82ff1079 0x2f6c59484b68307 0x33944bc81f30432 0x1fc0b581830022) (w 0x1ebc0458d11011e 0x309c258407f8242 0x17c4b7883c8117 0x2c34480408f809a)) (q (w 0x63432a87008243 0x4aa0b5c57500fe 0x15920c1c089008e 0x3dc320899313e6) (w 0x126c1af85628703 0x11261d286d10e06 0x334a25fca7f0bc5 0x63c0ee84d9152a))) (q (q (w 0xec1a483a5006e 0x1e3c427895f0d36 0x36d445986e3128e 0x1343ee882910e2) (w 0x20f4028875300b6 0x44c07b80bf00be 0x213a2a1c07f10be 0x126c22a85fd8bee)) (q (w 0x217c1d2870b1246 0x179c444490180fe 0x158c29c8531112e 0x1fc42f83a51202) (w 0x183406685fc8a73 0x150c40a853912be 0x22ac46480f70e02 0x44c3ee882910e2)))) (q (q (q (w 0x1dc42e0807f10be 0x14e63d7805700b6 0x51c0e189f30ac1 0x1a74134826b04de) (w 0x1c0c22488ef1576 0x1f7441488710d0e 0x3ea2a1c07f10be 0x1dc42a188ab0a72)) (q (w 0x217c3d781130836 0x10943b8454380fe 0x217c2a185fd912a 0x17f442f454380fe) (w 0x142429d490180fe 0xdf229dc5e30bbe 0x153c022490580be 0x16bc0da8b3a808b))) (q (q (w 0x241c2ef861b112e 0xb1c134826b04de 0x25be3ee88710592 0x86c41e83bf02d5) (w 0x2cec3a9804d00be 0x9a413b8bdd1306 0x5ae03f885f0226 0x86c17685b11675)) (q (w 0xefc1c586550686 0x21cc026805f107a 0x86c32a499f8f5e 0x16c41df80631676) (w 0xd4429d82ed174e 0x22ac343896f0d3e 0x21c4439899f01f6 0x217c3d781131052))))) (q (q (q (q (w 0x34543b88b8500fe 0x27ce2f185090bbe 0x1a1c03b896f1985 0x2dc32088ab0c56) (w 0x1d4c0288bdd01f6 0x5ac2f1818d13e6 0x217c3d781130e02 0x24043b8841b170a)) (q (w 0x20a403f8543111e 0x115424d454390e2 0x25bc21349f38726 0x21c416f869f0d86) (w 0xb7e2e0841b1052 0x2e9c59d8213130d 0x28d440a85b10e02 0x14ec17685ad112e))) (q (q (w 0x177c28482df06a2 0xb241348d150bc6 0x3ea16fc41b10e6 0x1ebc03f885f0226) (w 0x44c16f86871156 0x443d7807f10be 0x1fc42f85fd0a86 0x109e134898285bf)) (q (w 0x17f603f885f0226 0x178a361c26f120d 0xe3426982f90a1e 0x20f434e80650d2e) (w 0x21c41c8839f074a 0x217c2e0888f1052 0x2f242b1496f80fe 0x9ac13789930892)))) (q (q (q (w 0x260c48c86411156 0x21c4500c11301f6 0x1fc42f87dd1052 0x29f63d782df111e) (w 0x29f41d6896f0ea5 0x17f420d807f10be 0x4416f888f1202 0x17f63b887af0a86)) (q (w 0x177c3c78bdf01d5 0x126c20d84511a86 0x1b446ba812d093a 0x22ac6df80670046) (w 0x44c07d81371686 0x13403f885f0f5e 0x197c16f490183e2 0x126c178841f06aa))) (q (q (w 0x1b44623837d093a 0x1dc432088ab0d66 0x1f74414887101f6 0x1ebc440807f10be) (w 0x1b9c6ba883d05bf 0x4dc6df80670ea6 0x59c64f807f10be 0x240411b81f1009a)) (q (w 0x152c0568a1e8cbf 0x113c42785f901a6 0x21cc5868413093e 0x1fc42f8113102a) (w 0x127c6a18db2815b 0x225c176829b0dc2 0x9642d7825b0b62 0x178c2ef85090b32))))))) (q (q (q (q (q (q (w 0x44c40a8873015a 0x3542056c07f10be 0x1e3c6a180c3013e 0x225c176849f01e2) (w 0x9642d7825b0b62 0x106c2f185df0a12 0x20543d78113015a 0x6bc0138031006a)) (q (w 0x217c43981370356 0x4da04fc65f00fe 0x197c04f8b3b034a 0x127204fc96b02ce) (w 0x18ac3688077016e 0x1904455820d166e 0x3ec3a98d75107a 0x217c026806100ce))) (q (q (w 0x136c308407780fe 0x1a9446c40ad883a 0x1b4424d80ad1b76 0x190445589c70d66) (w 0x2b61cf841f0c7a 0x1c0c1bc84d7146d 0x147c37a89991266 0x251c34f8531065e)) (q (w 0x2b407d80f700ba 0x2b620f8423073e 0x2b441e87df0bc5 0x1f7441488710836) (w 0x223c440807f10be 0x2b611b8035031e 0x1f7c05bc4150bc5 0x7c401a8259871e)))) (q (q (q (w 0x223c03b8ba902ce 0x1fc42f8d550e02 0x327c04f87af0ee2 0xa0414d8cd284b7) (w 0x1740038671045a 0x23ac310884f01f6 0x287c36e80d30196 0x96c41e839f1196)) (q (w 0x222459d8237015a 0x6ac0d781a5102a 0x2ea40b381f1031e 0x1dc00d87dd1052) (w 0x1fc42f8d550e02 0x223c64f87af0ee2 0xd8c1e7409f813e 0x96e01a89d6815b))) (q (q (w 0x177a197c06712f2 0x8d41c7824f082a 0x99c0fa81ab006a 0x204113441d80ce) (w 0x135e01b838b039e 0xd0c5e18b0d097d 0x19c43984d71b4a 0x12fe04f81e502ce)) (q (w 0x36941a18bc30241 0x2e7c05b412190e6 0x2cec090838b071e 0x7940b380670426) (w 0x48604f832f083a 0x48425f803304b1 0x19c197841d02ce 0x10544b941218e02))))) (q (q (q (q (w 0xa920f2c4ff1a2a 0x12dc2788259882a 0x25e40d581af046a 0x99c0f2888f00ee) (w 0x217c3d7811302da 0x1de380877100fe 0x18940f2c0911abd 0x70c27b81470c2e)) (q (w 0x1594120826f00ba 0xb2407d8c810ac6 0x23ac31a8993058e 0x232c36e86d7117e) (w 0xcbe1cf8113143e 0x1e3c01d8da301e1 0x3dc14980df017e 0x22fc4758b3b058e))) (q (q (w 0x1d4c38684510422 0x62402985651a02 0x108c2f18a0109e6 0xe7c197841b083e) (w 0x7dc3ee882910e2 0x217c3d78113013e 0x1dc400d883d00fe 0x1dc44081210e02)) (q (w 0x14c11b82de81bf 0x85c3a98d751676 0x37c44782190426 0x27c090883d00ee) (w 0x1fc42f87af0226 0x41c074878e80ef 0x1840118d75025a 0x9dc03f885f009a)))) (q (q (q (w 0x7d204fc7af00ee 0x27a06fc07704c6 0x213c06f80670056 0x2cec38081a50bd2) (w 0x27e03b827904ee 0x19c0b68a190f5d 0x17a406f81ef1112 0x9dc59d81a50bce)) (q (w 0x3e206fc07704f2 0x37c3c741218186 0x1c0404f81cd056a 0x1dc13c82771676) (w 0x1cc03885fc813f 0x18a405380e70072 0x126c1ad8dbb0e1e 0x18dc39489230c0a))) (q (q (w 0x107c0ce86890d1e 0x6fc2338a0f0846 0x48c41488710552 0x223a038c07f10be) (w 0x1d4a039c3ad1486 0x1fc42f807319b6 0x9e413b8b3b034a 0x734078407380ee)) (q (w 0x98c1f081ed0166 0x35c02081a50832 0xc0417188c6814f 0x35c01b8349014e) (w 0x106c2288457109e 0x48c439849d0936 0x1e3c020807f10be 0x6c0d2897900e2)))))) (q (q (q (q (q (w 0x1dc40da809f112e 0x9dc59d85c104d2 0x1c6039807704f2 0x1b7445f8c710591) (w 0x1dc4091826900e2 0x2cec0d2807f10be 0x1c603b827904ee 0xb143c7829301d1)) (q (w 0x217c3b88123141e 0x22ac640407380fe 0x1cc06fc687014f 0x1d4c096883d0f5e) (w 0x184033802b0046 0x48c13b826900e2 0x1fc42f80770ee2 0x1c6380809f112e))) (q (q (w 0x260a039c187195d 0x1ebc6aa877104e6 0x13444a807f10be 0x5b40f781f712f2) (w 0x260a03bc0711a22 0x1fc42f87af1aaa 0x14c10c8752813f 0x9cc4c18db7107a)) (q (w 0x1cc25b81f713ae 0xd43d787711aaa 0xb40d581af1752 0x22540b680770e02) (w 0x1fc42f80711a22 0x1de64c80fa80e3 0x1d4c3d780e780a2 0x7dc0c780710ffa)))) (q (q (q (w 0x9dc5d28bca837f 0x20f402f809e85bf 0xd43b889d704e6 0x1ff416f88950e02) (w 0x10dc427432f80e2 0x179c2f9883d112e 0x105440a81b111c6 0x298c152822f0856)) (q (w 0x8841978d1104ee 0x7dc03888731676 0x6fe0df87af038a 0x61c5d5828d04cd) (w 0x1da0dfc1bf02a2 0x7dc3d781bf009a 0x6fe0c780710ffa 0x2eaa0e2c02d0e01))) (q (q (w 0x2e0438081a913da 0xcbe4398b3b1996 0x3421282730179 0x225432981650ee2) (w 0x21c411b82df0c2a 0x134c03f885f0fba 0x10761be883c801b 0x15c461f82ef0722)) (q (w 0x140c25b852509de 0x6fc006832f147a 0x15bc5c9833e801b 0x53c2858279170a) (w 0x22242a38b0c865f 0x14b4665851d054a 0x107221bc18f10e6 0x10dc2b98391077e))))) (q (q (q (q (w 0x344426f84dd065e 0x1d4c447800d1102 0x7fc10081fb03f2 0x18cc4aa86b303be) (w 0x18f431f8641138e 0x1ff443980fb1976 0x360df818f00e2 0x1c2c29c84f70ac9)) (q (w 0x1ff410089230da2 0x108c2a141bf80e2 0xfa40dfc1bf093a 0xecc44782ed0402) (w 0x1a8c4538391077e 0x344438080350ee2 0x1fc42f88731102 0x17c41e80510ea6))) (q (q (w 0xcbe3d780710ffa 0x20f4197825b0e01 0x714006825b80be 0x3603887fd0f5e) (w 0x1ebc65d804d04b5 0x1c43fe800d02ba 0x44c3d7400d831e 0x340e2c07f10be)) (q (w 0x96e0ba81dc801b 0x98c34b89df0701 0x61456685c1161a 0xd241a5884f096e) (w 0x20a443984d313ae 0x13438081c50fba 0x1ebc02f883d00b6 0x1c43fe888f0402)))) (q (q (q (w 0x22040df8d10865f 0xbb410083e9065e 0xefc1dc83b3111e 0x1fc42f88730722) (w 0x17c41e8771038a 0x6fe3d780710ffa 0x217c211841f0a85 0xcbe03887fd00fe)) (q (w 0x6e413f80c10d01 0x7744ea8241003e 0x256c4c982c9058e 0x1b5c26c84f9117e) (w 0x127450f87f10dba 0x18940f28c94803f 0xa9c6e340c180b6 0x9bc0608147052e))) (q (q (w 0xb2416380f70482 0x21c445f88eb0c6a 0x1c43fe87dd1052 0x1dc4197806f038a) (w 0x32c428e40c18f5e 0x34fa0c9c1930a66 0x20a443889df147e 0x24434a41e58fba)) (q (w 0x1a2c05d409187f2 0x9ac670427f91de 0x21c40f2809104fe 0x1c0400d87dd1052) (w 0x30436e849900b6 0x1c43fe8201065e 0x1fc42f87af0ee2 0x29405c4091838a))))))))) (q (q (q (q (q (q (q (q (w 0x189464a869d002a 0xb24135826f028e 0x18fc45586330d0e 0x1c340c9809101ee) (w 0xea41d280c10dee 0x21c4100832f003e 0x1fc42f87dd1052 0x16c3b8806f038a)) (q (w 0x1c040df88a91112 0x1c43fe805f107a 0x5ac2ef40158f5e 0x105432a899f03ee) (w 0x33641c68bc30032 0x344400a888f0b8e 0x134380807f1102 0x1c43fe805f107a))) (q (q (w 0x6fc04781bf0f5e 0x563d780710ffa 0x12744478201065d 0xbfc1c68391077e) (w 0x1ff403f885f00c6 0x1b443b8870100e2 0x71400a80fb1156 0x107c326401f8f5e)) (q (w 0xd542128423011f 0x2461bd849d0936 0x28e2047c425011d 0x27c052c0bb048e) (w 0x1f7434b827315ee 0x18fc31980710ffa 0xe641c9808f0d0e 0x1acc45586d10122)))) (q (q (q (w 0x543d780fb0c82 0x134c00f883d038a 0x20a403f885f0ee2 0x114c69f40b990e2) (w 0x2e434e8a3f0183 0xe641c9808f0932 0x134c00f883d0122 0x1fc42f882910e2)) (q (w 0x1b4432086b30ee2 0x71400a80fb1156 0x118c69f401f8f5e 0x22ac368849908a6) (w 0x217c3d7801501f6 0x1da047c1c500fe 0x28e40a389190372 0xb12048c26b04de))) (q (q (w 0x21c4048809f014a 0x1dc403887fd0fba 0x22ac343863f0c66 0x1ebc0e2801501f6) (w 0x177c2d68896813f 0xd0c20a845705da 0x171c1c588af109e 0x2f4447806304d2)) (q (w 0xe6418783a9107a 0x23c04f869d0606 0x127424c839106b2 0x217c414887110e6) (w 0x18cc3b8870100fe 0x3ec45586d10c7e 0x34443d781c5002a 0x314c301408f803e))))) (q (q (q (q (w 0xd4417685ad112e 0x186c34e85090b32 0x24415f85e30bbe 0x21c4439826904d6) (w 0x18f439487dd1052 0x106c0e2801501f6 0x1fc42f841f0846 0x80444781f903f6)) (q (w 0x1ebc3b8808f065e 0x7c68880710ffa 0x15d40c686548123 0xe441c9883d00c6) (w 0x20f204fc07f10be 0xd54427837b0b8e 0x217c04f849b08aa 0x1904359870100fe))) (q (q (w 0x5407d88ab0da2 0x80444781f7038a 0x1ebc3b8808f065e 0x75a04fc0710ffa) (w 0x225c59d854d007a 0x36ec30d8907046e 0x2441628293013e 0x7ec0fc888f170a)) (q (w 0x106c19781f70402 0x1a1c00f8d11011e 0x1dc400a80fb1156 0x1f7441488710e02) (w 0x1c43fe807f10be 0x363d7800d038a 0xeac51f80c10d3d 0x1dc4197849d0932)))) (q (q (q (w 0x186c03f885f1052 0x24540ba8241028e 0x39c0dc87dd17ba 0x1b444388b5503fe) (w 0x1d4c02880fb1156 0x71403887fd001a 0x150c24e40158f5e 0x5416c82dd074e)) (q (w 0x14407d88ab0da2 0x1ebc006875303fe 0x1ff403f885f038a 0x22ac671400d80e2) (w 0x7e0c1808c802b 0x29d2038c5090ae9 0x74450b407f8b5a 0xcb44ce408d9526))) (q (q (w 0x2462a48b80811f 0x27e0cc8a351139 0x316a052c17d0d7d 0x20407940b984b6) (w 0x3061928018817b 0x2aea0b5c39f125d 0xd8c1a641838552 0x6fe22b843e8327)) (q (w 0xdf20e2c06119b9 0x5b427841e58d5e 0x96e1dd808c848f 0x126436b89930219) (w 0x177c2ee841b09e6 0x9fe14e87b6821b 0x1d4214ec2ef1209 0x295453a42d980a6)))))) (q (q (q (q (q (w 0x78400842dd89fe 0xc960048abe861f 0xcb619281a71485 0x1d1c42d8c350f45) (w 0xd36026867a865f 0xda1a8c3eb0bc5 0xd2451486a300ce 0x70c0dd828486b3)) (q (w 0x120c09384ac8703 0xeae2ea8baa874f 0x25621d9c931192d 0x12da1f4ca9309a2) (w 0x142c4b88a69164a 0x10764ba837e87f3 0x153415e85ad1721 0x34c3ed88f8886f))) (q (q (w 0x29d403f83e8897f 0x12a41c8837a87d3 0x359432084510d66 0x182a26bc33101f2) (w 0x2bb441c45259496 0x17ac2f38805096e 0x1fb44ce86871192 0x1d0c1fa81f70426)) (q (w 0x15345c883e91702 0xfe427f807f1836 0x9a453a85a50b5e 0x12ac3e743f59a2a) (w 0x2a4c5f980090a96 0x16bc1fa893f011a 0x29d403f83f909a2 0xfe62de8c3287eb)))) (q (q (q (w 0xfac2d785339676 0x15b42f185db0a9a 0x16f459d43eb92e2 0x150e61985e50a73) (w 0x15c61f5850b0a9a 0x150e1f5850b0a85 0xbb41a1860706e9 0x22ac62645a58b5a)) (q (w 0x1a1c3d4874d1316 0x39400682c90b7a 0x177c15e85eb04d2 0x73c10d81f70b4a) (w 0x15cc2f282130022 0x14242b885430296 0xfd45708d6b07d6 0x21642de885e839f))) (q (q (w 0x1a3c491849b07d7 0xe442f282c50a87 0x73c1df83bb0dce 0x24fa2b8c29307ea) (w 0x7dc5e985a59a36 0xefc1dd86e7058e 0x126c36e88bf0526 0xeec1df86e70722)) (q (w 0x17f442b85a48bfb 0x73c1dd857104d2 0x25fc2de897c8ae3 0x17f62de880e8b4b) (w 0x150c13485a50589 0x17942d685eb0bbe 0x1b9c1c88157127e 0x128a2a1c3bf0776))))) (q (q (q (q (w 0x17ac59e85390532 0x34c424d86dd117e 0xe442a18c331852 0x128e1df83bb0dce) (w 0x24fc24285ad0a49 0x15c42518675076e 0xede5c283f5039e 0x128e6cf8c2d100d)) (q (w 0x32421dbcae1076d 0x22ac6cf453989a2 0x1e8c22c87a08a87 0xb1434385430eee) (w 0x17ac29982b516ae 0x1b9c5c285e90bca 0x9a414983bf0776 0x14e429285df04a2))) (q (q (w 0x73c1fa83b708a2 0x20dc2f28d84839f 0x1a421dbc3f5039e 0x80441d43f58402) (w 0x120619884808a4b 0x1262299c3bf0ae5 0xcc44b3454388ae 0x169646180f88ae3)) (q (w 0x15d2303c68711dd 0x4543d545038a06 0x1e6c3d187ad0f42 0x2f82308c7770f3e) (w 0x17c489462584a2 0x126a314c20111de 0x13cc6374633875a 0x19361068d9c8c6b)))) (q (q (q (w 0x194e5e5877b1a29 0xab615782ad1681 0x25407b86310175 0xe5434f409587be) (w 0x10bc58f40bb8736 0x1e400b43df94c2 0xca4277838d0302 0x141417d84b10bc6)) (q (w 0xcc45554017886a 0x1d44443883b169e 0x416082877880f3 0x6060b685f11b05) (w 0x34d217dc0d50e11 0x9440f78b4d039a 0x13be2f88d7a8653 0x2ea40fa8061044d))) (q (q (w 0x9e469a46318356 0x362277c4ef04ee 0xca414882fb0056 0x98c43785f70476) (w 0x13bc0d1815504c2 0x8ee3f785e281b3 0x5a6591841502d1 0x376c198841d1901)) (q (w 0xbbc426883b0ea2 0x17dc026806700c2 0x12dc6c1897909e2 0x1c240d585f5110e) (w 0x60406c88fb0f5a 0x2134069881281b3 0xbee18e83d48303 0xc762f485e7069d))))))) (q (q (q (q (q (q (w 0xb34168851b1049 0xd3e2de800c8653 0x2efa1e7ca11079d 0xbc0c9441d9ab2) (w 0x2f604180bc8327 0x1cca277c10f1999 0x33d232ac20d1162 0x1a2e096865f80c2)) (q (w 0x296234ac2651751 0x17842db8bf705c6 0x9841178ba90312 0x1a5e119826500ce) (w 0x1dec34a81890bb9 0x98411782330d2e 0x1bbc39c416982d2 0x1ecc3bb87ab0f3e))) (q (q (w 0x15945a78be28d2b 0x1a5407d86411326 0x17dc07484f3132a 0x3642fa812d16d6) (w 0x194c31881f7039a 0x8c015804d193e 0x3a603086e700ce 0x143c17183231a49)) (q (w 0xc8e11782330476 0x263439d463184c2 0x3a431881ef0426 0x984117823302d2) (w 0x1cea074c1ab04ca 0x278c0f781698426 0x2e842db4631845e 0x18c421785df19ae)))) (q (q (q (w 0x9940d58261131a 0x3a6030806701d2 0x1e8a34ac9cf1539 0x1a5e6aa87670216) (w 0x1b86163893d1991 0x29ba377c20113a9 0x1ecc3bb84610c1e 0x32ca380c7a10f5a)) (q (w 0x1cce4f78a9f024e 0x1eb43d9860f0ac1 0x255c33085348ea7 0x8bc3298cf68cc3) (w 0x1dc62f5823304c2 0x2d523c7c1ab0c61 0x22143c4874d0552 0x86c3eec34f0f9f))) (q (q (w 0x18c1df80888437 0x1f3c5d3803d0032 0x177c5fb821b069e 0x142c39d85090ee2) (w 0x17ac32980110476 0x26343c78233045e 0x86e132813b04c2 0x2c341738b910fb9)) (q (w 0x142c39d87710436 0x17ac32980110476 0x8cc09d898d0f1e 0x86e117826504c2) (w 0x194e66b8dbd0b6d 0x2c341738b911455 0x10432985df085e 0x1cec14784050436))))) (q (q (q (q (w 0x8cc2f5823b0a16 0x4ec130898d045e 0x7d4008421b84ca 0x6ac13281f4851f) (w 0x17ac07444058276 0xf9a202c13b080a 0x1014008477187fe 0x7b40c48322880b)) (q (w 0x8cc11d80e912f2 0x86c1328261045e 0x12ca074c13b0356 0x10c01d8b0d149e) (w 0x9c406a89ef01de 0x3fc4c6850d03db 0xc8c28281ec8967 0x8cc2f5823b0966))) (q (q (w 0x86c4c6813b045e 0x7b634b826101fe 0x21243d48d470f11 0x2132259c34f1b12) (w 0x1f763d688871aca 0x1e8c42d8d651085 0x1e8a3efc7dd1a02 0x1f7c02f87ad1a02)) (q (w 0x360c08688848fbf 0x4361f5834f1b12 0x9940c484f10645 0x984119823b0436) (w 0x6a40eb43eb845e 0x4360868d868353 0xfac0d4873b0a0e 0x2c3420a837106de)))) (q (q (q (w 0x4ec2288cd70bbe 0x98411d81ed131a 0x17ac25b821b045e 0x101c05941a98466) (w 0x8bc32980f10bbe 0x177c1ff841883af 0x75c0218b0d05da 0xc040d4898d01aa)) (q (w 0x8ec09d850d0a0e 0x98411782330bd6 0x2fdc3bd841886e3 0xdc42fb8995021a) (w 0x7b4283850d0602 0x8bc130823b0436 0x1f0a086c2330bd6 0x1c021b8cd0b1876))) (q (q (w 0x1f721f5c7a311ca 0x17c1b887df0402 0x27dc49c80f686e3 0x20bc3c08841018a) (w 0x16644ca83eb06e2 0x13cc20a85df0bee 0xdc625b823b09e2 0xdc406a804103ad)) (q (w 0x6a4086873b0646 0x4ec132822f0466 0x1014130898d0436 0x1062fa85eb03da) (w 0x158406acd09058d 0x190445589930d0e 0x21044a68aa0821b 0x4360868ce31076)))))) (q (q (q (q (q (w 0x338c42085f51a5d 0x15941c88a608353 0x22ac4c9868701aa 0x35608681a90c82) (w 0x298420c83910539 0x149467186410d66 0x2fdc11d84f301aa 0x183a06ac42f0bbe)) (q (w 0xaa41008aa10bea 0x3543d687770f66 0x335c0f6821b080a 0x8bc020842f0bbe) (w 0x16dc50882610466 0x86c130842f0bbe 0x177a020c5eb0082 0x346a06ac43d0ee2))) (q (q (w 0x10bc2ef410d8866 0x10614480408353 0x30f20f6cb950f45 0x215a14ecce312ea) (w 0x2f8c42e43719b96 0xc7c05643eb969e 0x126c1008c00815b 0x36246c18859110a)) (q (w 0x335c2564405869e 0x1a5c13081a9085e 0x12da21ec0ff0bd6 0x143656689d70696) (w 0x216446984570809 0x10161a788851092 0x1f3c33689ef03ad 0xd3c56687a9080a)))) (q (q (q (w 0x8c03182890bee 0x263409d82650056 0x12dc0088261087a 0x3a402085f50466) (w 0x21220ebc21b0bd6 0x63c4ef80370692 0x1d3462d81470076 0x1e2415182a7017e)) (q (w 0xb1c07b84ef00b6 0x256c47586450306 0x14bc2b0870d117e 0x208c3e888650402) (w 0x360c6c488850f52 0x4ec1918171069e 0x98411d84f3087a 0x17d41198011045e))) (q (q (w 0x86c2f580e90082 0x9940eb850d03ae 0x10611980410276 0x216201ec03d0109) (w 0x361c042c34f0966 0x216c198844481d3 0x75e22b857082e3 0x218c418819f0f09)) (q (w 0x2654404884310b6 0x34c00080f8833f 0x86e10880108003 0x8ce0ab8c750119) (w 0x292191c3a306f9 0x34f2202c561061a 0x31cc07a443d84ee 0x31ca259c2310b52))))) (q (q (q (q (w 0x59c08145718ba6 0xd8c1c645b79682 0x39c3d94363871e 0x11fa329cd7d0eae) (w 0x25444e584af062e 0x3322380c3bb1ad6 0xa0c2c0ca890b02 0x18f44a489690e52)) (q (w 0x1cee22b88f901a6 0x37223bdc4e714fd 0xf8c3e1c93f06c2 0x2e223e7c2ff151e) (w 0x99a3eec2ed131e 0x142c2ba47df8082 0xddc58681ce8aeb 0x1fbe2678cca8fdb))) (q (q (w 0x352a3fec8af0ccd 0xb9c00948158402 0x20a62148dd48027 0x2af200bc3b5002d) (w 0x1184080483d85ca 0x213e1718de88203 0x3762219c4331641 0x53c01e485f8bd6)) (q (w 0x21c66b58a1a807b 0x1af2439c6751551 0x11b46dc46bd85c6 0x125e08884969103) (w 0xf3a444c2e31509 0x19d450143cf85c6 0x7260a781c8911f 0x27a44bc67517f5)))) (q (q (q (w 0x132419d409f8376 0x15bc272852a8677 0x1524521802f097a 0x139610981a703de) (w 0x1af2295c5c10e0d 0x43c59b454985d6 0x1c1e0aa8c128d7b 0xf3a44ec277194d)) (q (w 0x8440e443cf85ce 0x7fc45880f88393 0x106c5df48a980a2 0x39e0ff80e69163) (w 0x1062461c1f718ed 0x1bc40f145918b22 0x16245f446f18a3e 0x24b44454589888e))) (q (q (w 0x1e443aa885117f2 0x16e43d848c79132 0x10fc05f8c4a91b3 0xc643bd48e5888e) (w 0x23ee5b287b28ef7 0x2aaa480c52f1571 0xddc4218c2101a6 0x24b60ab89e89227)) (q (w 0x24b42ef85a712b1 0x7342b981570782 0x163c531492d83aa 0xf22c7ccd1029e) (w 0x101c07580dd0056 0x74c0e682ed07a2 0x14cc1e28157114a 0x3fc37381d5039a)))))))) (q (q (q (q (q (w 0xb1c0ff8746807b 0x19e44918687093a 0x290442543c58cfa 0x326c446874f10b6) (w 0x201c0ff87f88a67 0x14cc40488190e7e 0x10ac5c843c5878a 0x17b42f7803d078a)) (q (w 0x15cc1c882290526 0x24b415d81d5039a 0x298c0aa8d9b0022 0x177c20d8cd1029e) (w 0x298c14485090b1e 0x15ba01eccd1029e 0xf601e81d5039a 0xf415885e51b35))) (q (q (w 0xf6668814f02aa 0x15c2158c9130e8d 0x33442f684bb04ca 0xf40e381ef0ade) (w 0x29621e2c1cd03aa 0x169c63485df0b1a 0x33440ab83c50bbe 0xf160e681d51616)) (q (w 0x17dc06a8a8b01d1 0x1345858cf1130e 0x53c15681c71486 0xf42fa81cd02ae) (w 0x3a61e28cd103aa 0x64e25e85f30325 0x361c05980eb0109 0x19c452868b16e6)))) (q (q (q (w 0x5546788dbf17b2 0x64c02681d302ae 0xf452183c50ae6 0x73466881c703aa) (w 0x14ec20c41d3885e 0x14ce1dd83c10602 0x2c7415a8085076d 0x74c29985df16e6)) (q (w 0x290c02683c50326 0x75458581570ae6 0x334401e81cd038e 0x2140308cf0810b) (w 0x21601e81c71486 0x2141bb81cf0bf1 0xf140c980e903a6 0x33440ea8a430ae6))) (q (q (w 0x2160e681c7007a 0x113a0c9c06719e9 0x127c2ef81d38826 0xf445588bd9163a) (w 0x197c2f4806b16e6 0x290c0e685731616 0x14ce66881c703aa 0xbc586853b089d)) (q (w 0xf34237806b17b2 0x17a415d85330782 0x290c0e6857302ae 0x3a40c981c703aa) (w 0x71c01e8a43078a 0x202201ec08519a2 0x34ec076406b8ce6 0x214c1258818810b))))) (q (q (q (q (w 0x3a642087b3111a 0x3b63b08273102d 0x1d120c9ccdd0021 0x71e39f875707ee) (w 0x1e843cd83f70f65 0x20bc06988048577 0x1e442643c58f3e 0x30745068c1e80f3)) (q (w 0x307c6ca80f88a67 0x163601580dc8adf 0x20644468331097d 0x163e42087b310a6) (w 0x20c442d82b11011 0x68c0fa42b18f46 0x197e0268b310022 0x64a339cba310a5))) (q (q (w 0x197e026865f00be 0x47607f80ef0239 0x34c5e88cfd01f9 0x32b431d8a5c8d17) (w 0x210c0b888308ff3 0x4b407941718f46 0x63c02a492d8166 0x18f44e38be880ab)) (q (w 0x1d1c5a781c6925f 0x1ed63da86f6838f 0x1e6c607819917d1 0x363a499c79f0f42) (w 0x150c49cc6dd11d6 0x1ce249ec8071ab2 0xaec4b3c7ad041a 0x25ae62187a28577)))) (q (q (q (w 0x20ea4b7c4571081 0x29424bfc7ad00be 0x20624c7ca0f0db6 0x25ee4bd877d0552) (w 0x1636011858d01e1 0x37024b7c96f105d 0x99409d8ba90a7e 0x5a610b8168933f)) (q (w 0x15942b0839f1ac1 0x200614d88009397 0x12a218dc31b0111 0xb7452a801700da) (w 0x4e27f83bb0026 0x5e20188a505e5 0x34a43c2811b0e8d 0x46e4f485e280db))) (q (q (w 0x204a16ec40315dd 0x85c2ba42f3873e 0x12741cc8c528807 0xa6c6f045758932) (w 0x1d6c13987b093bf 0x2d618580b493ef 0xbe449f83611361 0x84410a8b449403)) (q (w 0x323c1e487329407 0x264c65482c28793 0x1cb6398872d117e 0xf3e1e183cd079d) (w 0x120c1d389fd13c9 0x74f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473041492838440974),(2,36271648864107700828045351),(3,14794586003383372562438),(4,1026919682631073931),(5,9664806928),(6,1982578),(8,1425454),(9,75264524660127115457077455),(10,1860030079967690783),(11,8892375604000712237256),(14,2535581007247792759327057645002784),(15,67707520536682548861976712),(16,827043686533867342118183862342),(30,1121528811051483309),(32,16711639219),(34,72845898136035275971076235),(39,1139547609419415733),(42,792676968012324879),(53,123157785034785),(54,123155772473377),(56,1121528812326690992),(57,1089973376284745897),(59,1771099123350495289358),(60,39881586497198852799296118438804840474),(63,9335174030110903435477),(66,623988277582909994478114914452),(69,8892344074954157195424),(70,1121528813870252205),(71,29319698112930490037305361),(72,9187564045425672847533),(73,940939013525403965817992208413),(74,56162195234510349339464749287590805529),(76,9150666051479267909830),(78,15532527832722422530067),(79,7383589410300383433029353218596896),(80,133605495619790),(82,297137347494716231541116469282),(83,1860030078961049617),(85,7159938205905548295119050396401693),(86,8855486617253091852491),(90,25942769225122153660669548427196984680334556897306),(91,136904768544952),(92,50180425894265383641185104880162127906),(93,123314603015258981840576578),(94,66498631664601462463430801),(96,14563999881),(99,100953866267494516076961806),(106,1121529362753675448),(108,131953946124400),(109,68010231737543660301041803),(111,1445698913242963985),(113,91282533294896190184472590),(114,10470162465),(115,211692274378334225),(116,41875428490876228158232383766902726688),(118,136351924568121),(122,136905506881717),(126,136355147202666),(128,37782879876059936313393181),(129,8633913992795529773222),(130,1441184320109928477),(131,3579078221848289452046),(134,1139547610023633080),(138,279806791223248854758038175773),(141,9187523509180333392056),(142,8265132240304329556001),(144,10551803340134145040398),(153,119857236893723),(155,1368202),(156,1400970),(157,1466506),(158,1859722),(161,18943669410322359421730862438394748962),(163,14905419600110310195234),(164,1384586),(165,1417354),(166,1482890),(173,194621209362531),(176,2089335797133173826439968242941962),(177,1324083581899038726),(178,1324114368224616454),(180,8892357563211104788655),(181,34155733468823776454246414),(183,126455515512999),(184,4746638510286148389512016805707790),(185,10552573523844911292448),(189,7674638247921580048399),(192,8855419042361449373723),(193,11806479219253095694365),(194,9150675063626660593871),(197,1089998118584795305),(198,1908873),(201,842268247806033966),(205,1026942225236975816),(206,4612208486565724749856),(207,5111746643766496111482519551737903),(208,10994736881380184383498),(212,136905574064312),(214,1058448728514674830),(216,1053944579064430763),(217,1053944578930204810),(219,9187573055923462799541),(222,16644882529),(223,12765709902292852555850),(226,842269349196734603),(227,41875550200192758055287337251053502480),(228,788225053284245646),(231,9335174030109896728654),(233,990912329109029018),(235,37782879903088132489469969),(237,94902890714776554564698127),(242,1661872248266997774),(243,584378731421040985658298343599),(246,1135030266030170142),(263,2271877479334687806636249575604240),(269,97318390079534),(273,131953275027600),(274,57491443542417847953778846112267059206),(278,1378164161628233746),(281,9187573055923462873261),(282,133053390684339),(284,34458075581661781965504552),(285,9298280542513306992820),(286,9187573055923462873301),(289,1445764887162249230),(291,127008761233583),(292,517249969341432039186687935647780430217282),(293,2312459644815663563120083462258719),(294,12685058214),(300,136902553804966),(301,9187564043226247192749),(310,1441220608355901472),(312,1277985),(314,74957828291418468139728920),(319,106692315775975040398090319),(323,1589832797848731696),(327,93469629595694),(334,2914918868504595922975),(336,132503030833198),(338,136903694655654),(342,68915745429563624255717533),(344,4746638510286148794871171936550944),(349,5111761497232397935731046902661150),(350,9335151509361906786461),(352,898782251622495135889449672765),(364,8855085735304879136783),(365,616566985867709923647262515232),(366,9187559539076595622088),(367,1121528813870031014),(377,8855274878243026100282),(379,1468229558448218118),(381,8855446081008154804368),(388,8892393620597372199057),(391,1360182748199043086),(393,9298244509318174679241),(395,9335137988668561154249),(397,62871485216827956612153484),(398,139101912785034),(400,1121523865262686420),(401,12322933991431280402446),(402,8412526041763293757582),(403,9298244509318174744777),(404,199027308986435),(406,72846451628415734097707150),(407,4746638487916962420415619037257760),(409,194067560792096),(410,9187523510829668040902),(411,1441278881935360032),(412,9187564032779745624237),(413,57491484122092335728539755907505143818),(414,940906974040123966614305194043),(415,76171514199765411257778348),(422,43223045924703183296651290),(423,1982567),(424,9187564043775399035049),(428,8080610766818475344011),(430,123159932780577),(432,936862535571259531),(433,113813212414094),(440,15369764897),(441,9298244509318241714317),(448,1414190210337841178),(467,626471714997582534824546246801),(469,75264672265605999217770662),(473,9335137994166656237728),(475,1139547611097399374),(481,1026944424327389329),(482,981897980947316763),(484,9187505493128194007185),(487,68917073725759464559321233),(495,75264118800228996578132168),(500,76473745654671270729228504),(501,1080987069696835665),(503,97022716900882642953830431),(504,4169450593402606714912),(506,4169432579003828789280),(507,37782510941179011878223904),(508,1035926881885814899),(513,1121528812326477993),(514,500915584819737903047902408737638804979746),(517,86445796998759650079014943),(520,1585320401054597145),(526,871584747920421576047277326368),(528,12987052816778052313120),(531,833192321490345998),(537,1139547610493493461),(539,76473745654651475627057297),(542,1121529914053157045),(546,24181431311140196295327758),(548,15200626076826045120544),(549,74962034730104752231014566),(568,1139536064883155144),(569,1026942225773822109),(570,1135044011537080521),(571,127558852821199),(575,1139536065151606984),(576,309519165923762285324668370958),(578,1139536064882999453),(579,1562802403186245712),(581,1135030266232520860),(582,12987016787981636993041),(583,5111763976136230234897721209520284),(585,1121528813870399695),(586,139104932921525),(587,3579082724898160984081),(591,132505983885488),(592,1876001),(593,10552519497145680920607),(597,1121523315976560841),(601,136905506963637),(603,16242262243),(605,15705358563),(606,1062978720112394410),(607,27506087995559712257204238),(609,2535581004225145997741678519263246),(619,4564076983260720467581598351704078),(625,1049465722005815506),(626,1085496714558021771),(631,157233317142545),(637,1121529913650503881),(638,13282196222757367775272),(640,95662813470735),(641,1085494517749383337),(646,8929264576999940276363),(647,1080992019110232232),(648,1117020816129196200),(649,1117024664621220008),(657,1121515068766748853),(658,1080977165501472815),(660,130305752514731),(661,15436030049),(665,539789007449265794708884676622),(666,9335174029561080512725),(667,9187577558973267247304),(668,9335174032310597722319),(669,75264524628593670587252920),(671,132502896582795),(672,307042076882487431396084695084),(673,12987070831177367224352),(674,96218408640561),(676,9187573055373639950549),(681,136905574113449),(682,1135039063399415980),(683,1080994218401956012),(684,1135037413930541228),(685,76171182131349388753494155),(695,86446239720617418101612558),(696,9187573051525080752306),(698,8276094665860160089353458796740640),(704,517286689366230118061172669833153459150879),(708,60154584807748857885839356254906302490),(710,544759510679549845812714528907),(711,5111746641952664570096724385988622),(712,1103515514604028102),(713,134704335896755),(714,309519165923766794971609792538),(719,113809185431598),(720,13577366650333038239821),(721,4427745561524495081490),(722,2066251526631850197006),(725,1094498968560877749),(729,1135043461982863572),(730,1117027414004367540),(731,70730573000521916825854124),(735,213863065600102),(738,4612231007314788188192),(739,1085487920612253835),(742,4464621025927287398432),(743,124523824041332732282142752),(744,1950102072515100703),(766,126456320385082),(771,1855545172642095136),(774,14351864145614343323654),(775,1080992561818869790),(776,4868357728522676066395152535781406),(777,1121528814004191399),(778,14315123789751604543522),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,202863922315312),(783,11179654694176389595150),(784,3547451),(785,1121528813870399686),(786,136904768463029),(787,3318029),(788,34155069241904340769439775),(789,3481873),(790,1058442681200550027),(791,9335174032309725266120),(792,72846193189350567685996710),(793,12987016787981905428497),(794,1657452763560927249),(795,3416349),(796,1040451924338524299),(797,3023135),(801,3514655),(802,238046415151118),(803,14647165183078376472610),(804,29319845736435871566487583),(805,14499591248083033849922),(806,13577366650333239713809),(807,215512333041766),(808,130872714015405558066536474),(809,623992508823116496295116005408),(810,34155069259910492203466769),(812,3350823),(813,3186987),(814,3219755),(815,62266579571650970171727887),(816,626472924366146538419389079759),(817,4169216388078565064718),(819,936862535235518608),(821,34155991687194967395319822),(822,1089994819513213129),(823,1360149213027319846),(825,9298212975317508284491),(826,16711983320),(827,623996742093032377854448730280),(828,3383611),(829,32340979549718945017839630),(831,309519165923789295375412863002),(832,2515266397298923014271456770277404),(833,3350845),(834,1130563),(837,41210814522694327659505008208381206542),(840,4169432579003828797472),(841,3187015),(842,11142914397690499817514),(843,1835041),(844,14647165200672710262850),(845,224308426063974),(846,14942313105852063088706),(847,15052993570294320398402),(848,3219811),(849,114363102224523),(850,15089945614031377539106),(851,3219787),(852,6368958896100940945220405467365416),(853,16644882619),(854,262466865186225991416331452422),(855,3023183),(857,3481935),(858,564568667813843078033297686688),(860,3187027),(861,16644882661),(862,508950192360513553),(863,297137347494716228791800496162),(864,297135835857880420980431011864),(865,123617277192007762168791065),(866,14020088509201847386163),(867,9298240005718076661856),(869,3514715),(871,1130597),(874,1950154301464903711),(876,3023201),(877,2842945),(879,1130526),(880,37783211944481457986469920),(881,117570471193471488694116358),(882,3383655),(883,15033565217),(887,13577366650333239574575),(888,32644945066118975328665614),(889,3481963),(893,15436169318),(894,277331515939597768003812868140),(895,279806791223248859707182989344),(896,1139543211977072800),(899,75264561580636857687212205),(900,16107257968),(903,297140974714950986839901093940),(904,584376614251204040031361687691),(905,10470113308),(906,16644128888),(907,15704604778),(908,3579064710499651502097),(909,1715921489766907935),(910,623996742093032377856596467912),(911,8855419053355559501905),(912,11585118278274758623261),(913,136905573990579),(914,23879015370781403396653070),(916,3416445),(917,1418702609883955260),(918,14056963981851245379632),(921,9187505493130878361745),(923,15827815375332908326944),(925,2535585955985303143781221217329166),(926,8634116677870720508108),(937,111230473644551594096066590),(942,1130520),(952,134706416533715),(956,1441184320109936669),(957,131957033328807),(967,72846193189350567685963915),(971,27808651491857247890653210),(972,1026944424058912928),(986,1634856696474239007),(987,109412398870107956041179215),(989,12483379258),(991,708169410360348741612343779360),(993,8892357580805170053259),(995,14630862938),(997,15033516128),(998,1085492869623152800),(999,73451135912689123112640651),(1001,614091105900292572028834799814),(1003,9298244509318241714380),(1005,1292583126337929242),(1006,72846193360509895997751472),(1007,136901748523174),(1009,12765709898993713274909),(1011,1135006073687965820),(1012,9298244509318241714379),(1014,9335174030110702035148),(1015,130304208887976),(1016,34155991763778153507848224),(1017,1117024664621359281),(1018,1657452763560935472),(1019,37782510941183409924735008),(1020,2292179709580933188938399540838431),(1021,29319845736440269612998687),(1022,936862535235518603),(1023,16711983329),(1024,4612172457768638611488),(1034,8855491099951259574315),(1044,123709622419576),(1054,1121528813467541680),(1063,9187559536327816552655),(1071,1121528813870080169),(1080,9298244509318241820880),(1081,9298280542513307295960),(1088,8892371100401353335003),(1092,126458669998286),(1095,623997044361407791259610415304),(1099,623997044361407791259945992392),(1101,133605361385670),(1102,9335174029561080225960),(1103,95667176218673),(1104,12322934001327489499206),(1105,136355549855856),(1106,125359158403281),(1107,113813011112078),(1108,2213820975621899239441),(1109,3383583),(1110,37782289436121743336136718),(1111,936862535235281035),(1112,12987485171139580911648),(1113,1288079525166710815),(1114,10552654622728702066785),(1115,15436029976),(1116,136354878718048),(1117,95668988412047),(1118,932357836364963985),(1119,3547457),(1120,37783101309046964621672465),(1121,96218407903247),(1122,8264979067335235330075),(1123,41875712484228386209494762579682394143),(1124,3383599),(1125,1585320401054597151),(1126,8486484160886587252763),(1127,111232981865750740873904160),(1128,194065950040078),(1129,8855473062466563088465),(1130,1080943081916342302),(1131,1139547611231617208),(1132,16643940382),(1133,126458870571104),(1134,2213825487468602114080),(1135,166579770097696),(1136,1085463728604979342),(1137,8412692695292820635790),(1138,856711332602670283501880361034),(1139,100953275877079429279244362),(1140,1026937277300465809),(1141,3547423),(1142,4169450606595873783822),(1143,1441214006924009504),(1144,2482463),(1145,1080949679992578107),(1146,136354878406714),(1147,2213875032011634368541),(1148,10551947470165694996494),(1149,1134986279256711183),(1150,11142315338119512449038),(1151,1139536065151607001),(1152,309519165923789306921090285597),(1153,981898531575742554),(1154,12322785372643577421855),(1155,15089999657227509891106),(1156,1121528813870244045),(1157,1441220604195176496),(1158,132506722082992),(1159,14508844018487257410519054),(1160,1445688469694529562),(1161,37222805712219426084036016719066816529),(1162,1771099121151472033806),(1163,127558852821167),(1164,270242368069033998),(1165,3579082725447983947790),(1166,3121505),(1167,1085491219751624864),(1168,1058460275534569670),(1169,3514721),(1170,2892097),(1171,1445708812874547232),(1172,3579082725449796026397),(1173,2213825487468333629454),(1174,554663636342195430708795801740),(1175,10588913037351588585514),(1176,1085491219751575712),(1177,896342038729865167671090602014),(1178,264946674421302480245042307086),(1179,31738103154494604124217358),(1180,106695747289250943006408735),(1181,1292586425543950368),(1182,41210489944713503972482092364768477215),(1183,1085492868750647503),(1184,3579082729847909646368),(1185,3383643),(1186,2892123),(1187,123615100291544634567647238),(1188,3416379),(1189,2580767),(1190,1135020366264647741),(1191,16912564348),(1192,9335079445721628926112),(1193,127007553347786),(1194,3481903),(1195,1026944424327389391),(1196,1085492869623087313),(1197,3547439),(1198,103915594293390),(1199,14315123807345938333762),(1200,14020966716625668972576),(1201,64475265903537215234865248325052153888),(1202,3383631),(1203,131951059410974),(1204,3416411),(1205,1008919572671488015),(1206,9298280537558256320614),(1207,9298140911124588765262),(1208,1139547611231748312),(1209,127558852591791),(1210,2744607),(1211,24181431293125797785845777),(1212,127005338452110),(1213,138550948626493),(1214,1035930179346415677),(1215,1080977167783157775),(1216,1121529913046401237),(1217,252227969559552014),(1218,842269899086766219),(1219,932347939015483531),(1220,8855450582408893153424),(1221,1035930179346415643),(1222,16711983288),(1223,309517351944682996629378424861),(1224,72543814295617704243101838),(1225,3481969),(1226,1135030266030686301),(1227,1080987070167130256),(1228,3383659),(1229,777502516148493539412450148399),(1230,1441182670238515217),(1231,1085492866602918063),(1232,70730204160228680669446282),(1233,8634058125027579117706),(1234,34156139382775536758947882),(1235,833263249520951440),(1236,623997044324487280414646984908),(1237,1135037413930401964),(1238,9298280542513307254996),(1239,8855274904080005603375),(1240,132505044336841),(1241,11142315338119445266446),(1242,2213825487468602064910),(1243,1878069771875614780),(1244,8633913992245169733770),(1245,34458075586179676921987090),(1246,1445790178949693500),(1247,9150422825756194070571),(1248,4611951757196500664346),(1249,96218677321870),(1250,109411771653779054783848495),(1251,3416427),(1252,1085491220020134095),(1253,7464550728467797728579036809797680),(1254,131953073455153),(1255,131951059410991),(1256,14020088508102268911676),(1257,136905573990505),(1258,13577366650333239574576),(1259,127007486197902),(1260,1026937277166223559),(1261,1026944424931451080),(1262,123709756711120),(1263,75264192533107112520671264),(1264,1080963428250878096),(1265,132502896591017),(1267,125359426838732),(1268,1121521666642092236),(1269,37783101309053561758670880),(1270,16644513965),(1271,1026944424931295389),(1272,41875732786451682386022610691887317136),(1273,12986944727088460570656),(1274,136903694032953),(1275,16643465246),(1276,1085491219147604166),(1277,123709555318944),(1279,13577312604388663763017),(1280,8892357580805170077835),(1281,810745251450986526),(1282,8412728726288929980573),(1283,3394610777814538125343),(1284,18136064199188913963876366),(1285,127007620407462),(1286,1292566082363932698),(1288,8855450584058294812829),(1289,8892168412026620747834),(1290,13356005721448725102666),(1291,1121528813870252208),(1294,15772319955),(1295,3579064711049474465818),(1296,29319698112917294823981070),(1297,4612172457219889520669),(1298,1288061931168718877),(1299,12765709902292852490266),(1300,114363102093451),(1301,67706782684925203500368012),(1302,29319845736440270149648410),(1303,3579078226248215167005),(1304,1441184319908610073),(1305,184170345390094),(1306,1441220604195110944),(1307,13577312604388730871887),(1308,14905419600110645796898),(1309,9187573055923462799573),(1310,132506655146153),(1311,122408351372412926619615298),(1313,1085463729074946190),(1314,4612172457768638677040),(1315,37782916796576828322414617),(1316,932356186829086859),(1318,1950127361886519325),(1319,623997044361407779714067169424),(1321,175933739204640),(1323,34156139369260888311283782),(1324,1035946675645563080),(1325,136904768684201),(1326,13577312604388260962351),(1327,75264635363109006095425736),(1328,136904298954960),(1329,1035929081311772840),(1330,1562802403186180128),(1331,130307229155533),(1333,13577312602189237706800),(1334,136904701657257),(1336,1589839391898402848),(1337,14020088512500382269497),(1338,1121530463808970968),(1339,1589821252104241226),(1340,896344759624742151614636867626),(1341,94904624852840169098043423),(1343,1080992019110232231),(1344,896344759624742092240539213854),(1345,12550791339),(1347,9150593983438795636934),(1348,12765561280206010277919),(1349,9187514500330804592840),(1351,127008090243279),(1352,1418702609883824188),(1353,1121528814205984976),(1354,37783101295536165739692064),(1355,66498742345067554189582476),(1356,623997044324487282064988283088),(1359,123708816728209),(1362,68916852369334729495330955),(1363,8117414157133615824923),(1365,24181431311140196295327761),(1366,34155069322960886986653713),(1367,34155069322960336895287313),(1369,127008761258150),(1370,4612208486017445355549),(1371,2213875027614258954266),(1373,1441214007192444960),(1375,11745214602),(1376,1103508916796039375),(1377,119853277724705),(1378,1135033015212941530),(1379,270246766115545114),(1380,8265082711149895884847),(1381,34156139369251542462447686),(1382,127008761307302),(1383,73450766964291902237212876),(1384,15369437304),(1386,1445724207648178236),(1387,13577366650333239771216),(1388,4612203982417885093917),(1389,136903694680181),(1390,940931153109909574209830871072),(1391,9335174030110903509197),(1392,139104932790453),(1393,1121528813870399704),(1394,7383693401798483610300883088785451),(1395,3579082725447983947802),(1396,11031603344631304355874),(1397,492732477980334266989899538464),(1400,72543814313632103021019278),(1401,8892357587952868163744),(1402,15369625702),(1404,14020088509751939129436),(1405,91281500277194528016162858),(1406,1089990971088339142),(1407,132506655146185),(1408,136904701657289),(1409,133055538405577),(1410,936862535705018507),(1411,1085492868750647441),(1412,1089998118048170185),(1414,136904500256972),(1415,1630414672719790122),(1416,127558852665510),(1417,623997044361412295409798979800),(1418,9298280542513911234761),(1419,11806479189566281744401),(1420,1089999768187879590),(1421,1441220604195176480),(1423,69521647356570215791575240),(1425,136904701575337),(1427,1121528813870399654),(1428,129207851409579),(1429,1121517817747382456),(1430,136904298832075),(1431,11621863147636018077725),(1432,113259361722383),(1433,13577312602188029493265),(1434,1914091971288039472),(1436,1080966175620202523),(1438,837768498281513018),(1440,8412526042313250930856),(1442,98967590600734),(1443,136354475212833),(1444,623997044324487282614945054891),(1445,1094503917638443174),(1448,9298172442926029996188),(1449,1117012560865607769),(1450,32988503203857),(1452,12322906976431257542726),(1453,12322906976431257542670),(1454,12986944725439192760337),(1455,1053962164874338334),(1456,2957607),(1457,851283146326794409),(1459,7600409869928817229838),(1460,96216999387166),(1461,127558852501670),(1462,1085466478122491934),(1463,9187577558970179903655),(1464,623997044361407791257462669479),(1465,1008923428546789520),(1466,828760199850746027),(1467,113809185431582),(1468,12987016787981905813536),(1469,72845455256518530608226440),(1470,1053944579802652841),(1471,1085466478122246174),(1472,1121528814205984944),(1473,1139547611097038878),(1474,136905372663977),(1476,8892357587952868196564),(1477,8929264588548772438173),(1478,9335174027362191507637),(1479,15435980830),(1480,1121528812594897041),(1482,1135026959375114270),(1483,119860392050843),(1484,1013423729169260689),(1485,1117024664621293736),(1486,66526963769374),(1487,70428415436174596618125454),(1491,1049465171511754958),(1492,96768768655499),(1494,123709823844433),(1495,626471413208890032881357258924),(1496,1085491219280551951),(1497,15771516958),(1498,15771574302),(1499,74962256293718159898493070),(1500,37782510941179011878223901),(1501,9298280541963685331113),(1502,136903292166328),(1503,12987016787981637378080),(1504,1121528814205788361),(1505,1121529362753642697),(1506,1080994218401956011),(1507,4612208486565456117789),(1510,8744810635517526139046),(1511,138553901154425),(1512,136354878570574),(1513,16175112368),(1514,11843372707404541820988),(1515,309519165923789313519502458912),(1518,30789479948305),(1522,113811198697502),(1523,16309338339),(1524,13355924648408021327914),(1525,927838292006977680),(1526,1058442681200779430),(1527,62871780364736984255660168),(1528,1026944424931434653),(1529,124806650757288),(1530,1026923531391565992),(1532,9150566931049000927325),(1534,1085463728873414798),(1535,842272647530389643),(1537,136355549855841),(1538,10403045406),(1539,1040427732599791755),(1541,1657454962584387632),(1542,127005942497455),(1543,16308322334),(1544,7651278878),(1546,136904432885932),(1548,98967590600728),(1549,927840490828922958),(1550,981870484633411611),(1552,8265123242997524987979),(1553,32342160285471893740584991),(1554,96218407903275),(1556,1008905284121591904),(1557,85768014356507),(1559,225322920576877649162462814222),(1560,810742502202146832),(1561,1035926881885814886),(1562,264946673646399610962649014289),(1563,133606300934345),(1564,133605361328329),(1566,12322780866295170981919),(1568,1621361843598065703),(1570,2914801762269296590879),(1571,12322861933837510909966),(1572,15435874337),(1575,76171477058537498595442720),(1576,837770697841623155),(1577,123315045737123898500644930),(1578,91284746525813397331984424),(1579,111234162421339913628229664),(1580,12766061180315008196639),(1582,5276039047450007519264),(1583,1139547610493460696),(1584,106390084321065885076029457),(1585,932341891634380939),(1586,4169432579003828666385),(1587,1085497267669303441),(1589,96768432914478),(1591,1657386792259280913),(1596,2213875024314985824270),(1597,8412728727938734358728),(1598,37782510941179011878092831),(1599,18777373921608059924081185396179214370),(1600,1288072926284996625),(1601,8412728728488490205391),(1602,136355750314104),(1603,9187564041576979857568),(1604,8301994203254759858316),(1605,8043483056850581823504),(1606,75264524628598617919791264),(1609,1360184397399375886),(1610,122406174417886809864421391),(1613,11585037196439035723823),(1614,127008761045097),(1615,127005942481071),(1616,1860036677842763807),(1617,1445705512124678175),(1618,3357577669831595130911),(1621,127005405601849),(1622,86441553765684210439553055),(1623,1089973376754507945),(1626,75264524628598619060306077),(1627,9298276025712023183453),(1628,127558852329543),(1629,1734183115005916078094),(1630,1771099121151472033809),(1631,211690075355078673),(1632,96768164479022),(1634,932341341543014539),(1635,66497856824778177679360139),(1636,14020088509750865256508),(1639,127007486197905),(1640,1121528813870096557),(1642,1002758937318736161087940681743),(1647,1022608598670017849016742961166),(1649,1288072927291637791),(1650,96218610016398),(1651,16644980760),(1652,16644874355),(1653,1026919682631098536),(1654,1445717610041507888),(1655,2914855805465093472273),(1656,1507466),(1657,15436169331),(1659,16242229278),(1660,126458870521952),(1661,34156139337732942140399648),(1663,34156139369260889183739936),(1664,34155991763780352463994912),(1666,104576695564622343550132250),(1667,9298140877039728304144),(1670,309517351944682983435171766286),(1671,8043708243427744768027),(1672,16644980966),(1673,129357276573792385525563407),(1674,1121528813870317752),(1675,136349106462736),(1678,32342123247850964247633937),(1679,9150639005139001606187),(1680,136355683876942),(1681,4612231007314721079328),(1683,136354475171936),(1685,16644923422),(1686,851283145185796126),(1689,16644882462),(1691,539769061058762446553242501160),(1692,9298212975316300472413),(1696,9335174030110903369933),(1698,1026919682966642856),(1700,1711436585662906397),(1701,8855491099955487432747),(1702,927843781712404495),(1703,128658296430698),(1706,794657),(1707,981883686357368922),(1709,9298275991627162722397),(1710,9298239962829606887517),(1712,9298240005716868702286),(1713,940910601039015841510602686524),(1714,264946977058585738679398121486),(1715,9298140900131283918875),(1716,76171514204273961841918163),(1718,86446239720610822038487071),(1719,127007485902986),(1720,15503843466),(1721,8117553796212875042955),(1723,708167596529302821601418797088),(1724,708174246064032542235635736590),(1726,9298212957725321977899),(1727,136355548913776),(1728,131956831314032),(1731,133056343687246),(1733,138553901154419),(1734,1026919682631073959),(1735,86446239810705904330080287),(1736,8523422702080093708430),(1737,72846414748459278496555184),(1738,8043618171433854951451),(1739,12322888955985366671374),(1740,111527207249060129654824974),(1744,127008761061545),(1747,9335142496116747673801),(1748,136354878668890),(1750,2214838289),(1751,119856431841313),(1755,9150666051479267565736),(1757,123314123386405014953541657),(1759,1085463728873414795),(1761,126458467917914),(1762,4612231007314788180000),(1764,8892357580805170086086),(1766,1657386792527921199),(1767,4422025845073779622935226843660305),(1768,38884381549102805915778324874065657998),(1769,1094501717541298383),(1771,8634116679520659046607),(1773,131951059927073),(1774,1117024664487215242),(1776,75264192533107112520679456),(1779,1094498969097773234),(1781,118761350373577),(1782,1080980472493310064),(1783,127005002678318),(1788,1080961228623446157),(1790,72846414644858892733243558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e644f383bd079d 0x2dfc09443cf953e 0x15c42598a0513f6 0x1ea43d385bd0f5e) (w 0x379c1a745718976 0x15c44f482ed0952 0x15c625d87a90f4e 0x247a4f2c42f18f5)) (q (w 0x19e464d49fb885e 0xb1c00882290d0e 0x15b40fb8b6d0ae2 0x27ec07f87ab0ae6) (w 0x1e6c14d84bb0966 0x1ebc2f287b30be2 0x21c45304571971e 0x102439149fb8ad2))) (q (q (w 0x298421783391bce 0x15c44fd8bbb168a 0x2e3c3d785e50966 0x182425445718976) (w 0xb8c5e084351352 0x7a416f443585c2 0x232447e801116da 0x1340fb8a350d0e)) (q (w 0x217c0f4821e8e47 0x13fc391879b16d6 0x3fc03d8b830f66 0x15643f484af0716) (w 0x13fc549808d1706 0x1e9c21a8571142e 0x156453044358f56 0x15c6549808d1706)))) (q (q (q (w 0x18262b6860910e1 0x2984304850907bd 0x10d63d384350ae2 0x26d22b8c0a10bf1) (w 0x1ce40cc81ff1b5a 0x1345f28b770022 0x217e6d687388e47 0x8fc30185e50f65)) (q (w 0x25c0038671045a 0x19e43948281050a 0x23743438689001e 0x6640ff82c7136a) (w 0x1eac2bc87950f3a 0x379c4cf860e800f 0x66c0fb88010b56 0x7c43d982ed0976))) (q (q (w 0x17941a182ff05f2 0x441c5838d0d46 0x1e9c39c885f000e 0x114400d87ab0e46) (w 0x303c3918d90800f 0x1e9c21784291a66 0x254a116c5f10f36 0x2a3c1fe895706c2)) (q (w 0x12f4003423f85fe 0x27bc176897b06de 0x1e6c3fe82f908fe 0x1e9c4ab823f0be2) (w 0xbc5bb8be51176 0xd944ec40078dbe 0x1e9c4ab838b071a 0x1e6c4bd872286c3))))) (q (q (q (q (w 0x11fc2f687ab0be2 0x1e9c4ed80a113de 0xd86427836086cb 0xed4452819b151d) (w 0x34cc17f89d7071a 0x1a1b0c7a706c2 0xd841b282e3085a 0x166407f8bc6800f)) (q (w 0x178c2ed879904d2 0x30dc56787771a66 0x11bc3d9842d1872 0x11b44ed846b08d2) (w 0x11443d380070142 0x5c52d8b44800f 0x1c21e84ff0466 0x5c58943618f4e))) (q (q (w 0x17d43d5436589fe 0x1ca404989d10f36 0x1a1c34486791286 0xd943d68271066e) (w 0x1e8422883610f5e 0x27bc3bb82a913b6 0xd863d3847f0f66 0x284116823f1ae1)) (q (w 0xaa41b088d90f5e 0x1ddc23f87b313b6 0x254a116c7a713de 0x66e1fe819b12ae) (w 0x8fe217891f163d 0x17b41b0c22d19ed 0x8b411f84a5086a 0x1c1168d330f4e)))) (q (q (q (w 0x299c2ab422d86c2 0x1ccc15b423f8bce 0x182c12885eb044e 0xade0c484cd0baa) (w 0x62426683c3044d 0x11fc15b810d0952 0xade28284ff099a 0x245a1b0c3e71515)) (q (w 0x12dc1b0816d0756 0xb9c2da83af05c2 0x17ac041822302aa 0x179430584ad0bd2) (w 0x7340e885e70952 0x1eac49a87a086c3 0xc7c3178b9a86df 0xbb21d5c157029e))) (q (q (w 0x34421dac1571606 0x88c48b83b50866 0x17a430583610756 0x20c2f285e7096e) (w 0x7340e884a9095a 0x2cc430f81e08447 0x13a427582ef02ba 0xeec21980111a22)) (q (w 0x88c5c4856b0426 0x179c25b815703ee 0x20c07f83910bca 0x2bf2111c4a9095a) (w 0x11ec0ab847f0632 0xd86111846d0bca 0x317a1d5c34f1091 0x34421b0c22306c2)))))) (q (q (q (q (q (w 0x55c23f846d1612 0x88e2f2822306c2 0xed6241878708fd 0x1e02216cc1d1b29) (w 0x66441c44358532 0x11ee087865488d3 0x12963a8810f0c89 0x158a2abc61d0ac5)) (q (w 0x106c2a145ab8402 0xe340178d708b6b 0x2d424c461d92a6 0x1b4416382c50936) (w 0x18f445586370d0e 0x17bc05040b58532 0x18be2bc8b148c3f 0xd4e1a9835b0a35))) (q (q (w 0xd6e5c0836b142d 0x1c6176893f00e1 0x41228dc4d90149 0x22a2082c2991222) (w 0x249419b4655821e 0xb24485806a8ce3 0x1c8e548828480d7 0x21f2399c1170ed5)) (q (w 0xaa44f587998be6 0x12c407f8789110a 0x176a3d3c86713d2 0x1ccc18f8183137a) (w 0x221415484510f4e 0x27a4237878908da 0xc7e43389db08d6 0x24c428480ff1bc1)))) (q (q (q (w 0x27a4154831f10fe 0x11ac4ed88850f12 0x1144433846d08de 0x42c0878734863f) (w 0xbfc1a58a488e67 0x34c22347a79ae2 0x213e02886448f5f 0x217e44282a90f11)) (q (w 0x2212485c2690fbd 0x219442c880f003a 0x328c58d49119046 0x267e1f2834e924b) (w 0x1fc24dec93f0fa5 0x16e400649d98402 0xfc351803693f7 0xfe0318a290686))) (q (q (w 0x27824fec5bd0f11 0x23043d649e182a2 0x28662f7800c941f 0x3250dc5ed0019) (w 0x17940064a418be2 0xe4453083ea9497 0x2956106874e94a3 0xbb418a859115fd)) (q (w 0x25c417684fb0fae 0xd6c5868a3b14ea 0x2c9a18ac4ff17a6 0xbb227dcd8d17e6) (w 0xbfc30e459186c6 0x374a534c0a114b7 0x284534893f114a 0x29f621784b094df))))) (q (q (q (q (w 0x29621a8c50b06a1 0x25641e3850b87c6 0x10ac28543c7885e 0x37ac52c450b85c6) (w 0x2a364608734950b 0x1b3c342801d0e2d 0x1642367c94f0e12 0xf8c2c8c2ff15ea)) (q (w 0x138c4c04a91951e 0x6ac4bc44e387c6 0x1340f480c69303 0x7a63578b32818f) (w 0x4c409a8be90fa9 0xa1e143849a826b 0x25244dd809b0505 0x18f4178845d08b6))) (q (q (w 0x23e43458d65097e 0xcc405087cd01fe 0x1c5204dc0d306ee 0x32dc6b2468b80ce) (w 0x21443d88861168e 0xf3e09383ce8d5f 0x11ec2ca875517f2 0xa6c357809b1122)) (q (w 0x205c44c885101a6 0x1ec42f885e50bde 0x222c441887710ea 0x2254345883f009a) (w 0x63c4df81f703e2 0x25243438285058e 0x9f4445863d1156 0x34443d8857901ee)))) (q (q (q (w 0x34c2f788508137 0x26c14d8c848d17 0x2eba04dc7b10d16 0xf0c1d38c89008e) (w 0x11e24184af153e 0x321c2358c8d13b5 0x93c3ef8234874f 0x345453185df02de)) (q (w 0x9cc212808e846b 0x22c257408f8246 0x14422b891a8117 0x10964a58120849f) (w 0x11ae1c780351345 0x289a345c4ff1691 0x22b2357ca350db6 0xebc49046db80a6))) (q (q (w 0x8fc15b85129107 0x8fe2f482231612 0x8fe11f842f0fe5 0x31e59984f3018d) (w 0x6ca084c1091901 0x7a419142b78296 0x327c118816883d3 0x334415c4513981a)) (q (w 0x225645b87728fe7 0x16e43b9491b885e 0x254c1a1875c9297 0x1d8c4ab89e71236) (w 0x27ea48dc4290ed2 0x268e21787730bda 0x1dcc4ddc5f113f5 0x16e450c49bf885e))))))) (q (q (q (q (q (q (w 0x2a6e2178773144f 0x10bc3b985e513f5 0x2a7e1e78734953b 0x6640808cef0eb2) (w 0x268c3b6891b0ed2 0x22fc52941018536 0x110c29686cd0ae6 0xa6c2308a230192)) (q (w 0x1b6c13485128193 0x3243ac875b153e 0x3fc2fc81010022 0xcc44df87610f9a) (w 0x1db448d8a9b0eca 0x256454e87751346 0x27ea080c7690852 0x1da44ac810114d2))) (q (q (w 0x2a6c21787730852 0x1cb453985568203 0x1cd41d1829b041a 0x14bc5118759079e) (w 0x2a743ba81010ede 0x1d8454d87650662 0x10bc3b98769137e 0x40648d89a30eda)) (q (w 0x180434685c31669 0x1dcc08088b68887 0xf8c5424101885e 0x155e4e484a91712) (w 0x28022e1ca010eb9 0x155c1a748b785c6 0x246e3b581010ed2 0x246c58f861f1629)))) (q (q (q (w 0x246e44a81010ed2 0x170e3b482e30b85 0x2cb41c5807b0251 0x27bc48f82ed091e) (w 0x4042e189e51392 0x22543b4891b0776 0x9845f38de6891f 0x272424784090bbe)) (q (w 0xd3c44a81011236 0xeec52d44098ed6 0x170e44d8a6e891f 0xff42e1888115f9) (w 0x252a2e1c4a90832 0x276c534800d1626 0x1da425485c305fa 0x30322e1c1010812))) (q (q (w 0x17d43b048818452 0x123c3b1875b0db6 0x170c1e687350812 0x40425680ff0eea) (w 0x12dc1318b269137 0x345458982691136 0x404204876919ce 0x12dc571894a9137)) (q (w 0x17cc00681010812 0x1d6a44dc89b0eca 0x1adc07f88eb1902 0x1d940508b59095a) (w 0x1d8c080876d0bde 0xf8c20c82ef0bda 0xf344ac87351136 0x102424785c30722))))) (q (q (q (q (w 0x1794204c1010ed2 0x226e1a7876a8b87 0x17a4204491b8b86 0x2e2403f894a9347) (w 0x10243b48b0908fe 0x268c006891b0202 0x17943ba44098b86 0x15942418bac8b87)) (q (w 0x40414c82bf0eb2 0x12b215fc4090ede 0x1da407f82711716 0x2b044f8491b8202) (w 0x2a5427989ad0bb6 0x1cd4254820d0722 0x28943ac83cf1716 0xa6c19b86871156))) (q (q (w 0x1dbc08087690eea 0x16e43b9875b0812 0x342de876b1236 0x1d7c61a87649297) (w 0x13cc21989170642 0x8343ad81010aca 0x42190c4090ede 0x22fc42782c91956)) (q (w 0x1db425b83210e1a 0x12a42f3820d0722 0x1da41e784830e6a 0x246c3ad84090ede) (w 0x2c8c5708c190446 0x22ac51242238202 0x1d6414c83370d0e 0x1dcc48d894b0446)))) (q (q (q (w 0x1dbc2de85b90ed6 0x1d84006875b0812 0x1cd43b483ce8447 0xc86138875b021e) (w 0xbb44ed836914d1 0x11444ef84e30a0a 0x246e2f787648867 0xf0c3b187350db6)) (q (w 0x178c2d382691906 0xc843ad87690bb6 0x40425487610446 0xf0c10687349297) (w 0x252c27984e3152a 0x1dd421984a90722 0xc843b087690bca 0x404204876f0446))) (q (q (w 0x14bc25c876c8867 0x7dc0c485611b6e 0x1d743468ba91326 0x1dbc14d833702da) (w 0xc8420485c309e6 0x62621987610446 0x246a219c5e50445 0x26643b687630f6e)) (q (w 0x1a1c5a58b11096a 0xa6c19b816d122e 0x1d840c484330eea 0x10243b782230642) (w 0x138e45987648313 0x338c3b18a8f07ca 0x1dd451a86871156 0x6243af82010866)))))) (q (q (q (q (q (w 0x88c19087610eb6 0x62608084090ede 0xc843b084e30eb5 0x10ce11185ef1156) (w 0x235c15f84f50ee5 0x2aec164877504d2 0x10cc3438703146a 0x88c19087610402)) (q (w 0x1dac08084090ede 0x62444a42bf8312 0x114456e85c28867 0x1c9c21985491906) (w 0x102408087690d0e 0x62419082230ec2 0x1d9462c838a8867 0x11443ae85ef00ce))) (q (q (w 0x1da42a48c8312ae 0x102411187610eb6 0xafc00881890202 0x2a3215fc4331286) (w 0x12a43ba83910786 0x17b43b6861f0bca 0x16ec3b98549057e 0x1dbc19087610ed2)) (q (w 0x6243b581010812 0x17d43b641898446 0xafe39489d10447 0x2a3a190c5f10311) (w 0x1654111419b8336 0x1da4584819b0ec6 0x624204876f0202 0x1dd444d876508a2)))) (q (q (q (w 0x1a1c19b419b8642 0x1dac111c0f71156 0x66c2378271069e 0x1d6c204876f0642) (w 0xcdc15f86888337 0x226c3ba84510ede 0x624204846f04e2 0x16e44d68772857f)) (q (w 0x27bc23e8afd0632 0xafc3b280c50eb2 0x1d6c0808769001a 0x226a0cdc3210336) (w 0xaa43ac83211716 0x17ac3b487750336 0x17ac0c4419b8312 0x9a40b687de857f))) (q (q (w 0x22fc42782c90022 0x10ce10689d50e1a 0xfc410089810021 0x1f43ac82a90eba) (w 0x14bc2198735079e 0x1dac3b985f50eda 0xc84006834f0b72 0x12a4256839101fe)) (q (w 0x1dbc0c4875b0ed2 0x66c15f87750812 0x1cb422141018202 0x369c1e94189858e) (w 0x257a0cdc369149e 0x1d9a15fc45308aa 0x17cc58c43219aaa 0x1d54029883e87a7))))) (q (q (q (q (w 0xecc47f87cc8813 0x10ce1dd838a8767 0x144417183191379 0x11f62f5880c8887) (w 0x138e0508c3713b5 0x2e6a1a7c5f1069d 0x13d6274838d0ad6 0x14462f889791a21)) (q (w 0x1aaa2cac71500ce 0x31a2e1c715180e 0x3ec32089930d66 0x21dc3c788910746) (w 0x43c0fb804d02da 0x31e3d880610eaa 0x30341268b6304f5 0x5b40f780c70522))) (q (q (w 0x170c2ca883f0a22 0x31e54186ab0e2a 0x6de04681b709f5 0x283a288c0610021) (w 0x1ecc39c879b023e 0x373c42645958eb6 0x170e4298daf0e8a 0x1cd22f2c60f0f65)) (q (w 0x1d6a2f6c7390216 0x17b62f6811f021e 0x17be069829b0505 0x1cea2f8c21317d9) (w 0x24ec64046ab8536 0x17a42ad472d8742 0xd242398d728e6b 0x240408c83208eb3)))) (q (q (q (w 0x1cd443e87590f12 0x17dc2f4880f110a 0x229c1c888e907c2 0x219c5cc88590716) (w 0x171c43f834900c6 0x21fc33f87988233 0x17a444285f7101e 0x21641de89dc8cff)) (q (w 0x46400885c70cfe 0x19fe5ce87b08233 0x321f2c3e50019 0x16a400642318462) (w 0x165e2cb800c8b53 0x16ca25cc4b90019 0x15e425b45b38af2 0x162e2c5800c896f))) (q (q (w 0x321f3c57907cd 0x15e42fc43e387c6 0x169e2d3800c8bf3 0x2bf239ac5791359) (w 0x28ec006475f8af2 0x8f611e800c8f1f 0x2c223ccc5791625 0x15e423a48958af2)) (q (w 0x226e2bc8b0288eb 0x2f0a07ac0f50019 0x15e444748ff8af2 0x21ce2bc8872911f) (w 0x3248dc57916e1 0x15e468848d791ae 0x6162bc81849297 0x34824c0c5791b0d)))))))) (q (q (q (q (q (q (q (w 0x15e465749a38af2 0x19b62bc866c935b 0x62a2a4c5490019 0x284006418b8af2) (w 0x225e2bc88968143 0x1c1a4dec5791ad1 0x15e403947078af2 0x25c64b8800c80e7)) (q (w 0x8ea21ec43d0019 0x15e406a423b8af2 0x8ce119800c81ab 0x14323e7c7cf0019) (w 0x15e43b8450d8af2 0x12ce259800c8ee3 0x32003c0070019 0x187c00649339266))) (q (q (w 0xeae2bc83aa8c3f 0x321b2c57906c9 0xf1c006409b8136 0x26fe548800c878f) (w 0x3211ac5790469 0x142c0064315862a 0x8fe2bc823e8a17 0x324eec5791715)) (q (w 0x155c00645138a26 0x66e2bc819a8aaf 0x321e9c57907a5 0x6dc00644e389c6) (w 0x6de44f830e801b 0x19ba187c8f31025 0x201c426884b0332 0x227e4c483e68af3)))) (q (q (q (w 0x1d7a2c4c3310b11 0x106c2f048f38ba6 0x85410880089313 0x1c865978720842b) (w 0x12640fb86510db9 0xc466346519282 0x31243da851e93bf 0x212440787a90662)) (q (w 0x1cac14047b58b7a 0xa022bdc5850af6 0x266431087270d8a 0xa6c2bd851d0dee) (w 0x17dc2f4880f110a 0x1ed44c042818b7a 0x15f42ff451d831e 0xf7c42c8457087e))) (q (q (w 0x26ac44282e106d6 0x1b2c393851d0bd6 0xcc428f86f51332 0x16f44a582811092) (w 0x149c4c081cb099e 0x2962140c52d031e 0xa046a7451d87ce 0xa946db42818a4e)) (q (w 0x7cc20a87ef0ad2 0x5b448b82470316 0x72c0d8802d096e 0x17ac2bdc2810a4e) (w 0x188c20a87348d8b 0x12dc2dc888b09fe 0x1b144d5855505ce 0x4e429382810396))))) (q (q (q (q (w 0x57446f81dc8d8b 0x7dc2b4826916d6 0x442d9808904ba 0x9c0c78a610252) (w 0x6ac146828b005a 0x133c57980ff0fde 0x15641b584a90182 0x155414084b7147a)) (q (w 0x17ac4d582e70162 0x2c629381cb0af6 0x16e44d188c70f61 0x17ac08e812b010e) (w 0x12dc51e80190bee 0x9dc20a8234810f 0x21a060ca3d0c46 0xb401380310162))) (q (q (w 0x3041b585590516 0x26ac1708a3d0fde 0x6ac0e585eb0aaa 0x149c25b82810af6) (w 0x1ec402f86f0810f 0x16e44d188510662 0x94c133815d0022 0x1fbc060808701e2)) (q (w 0x6ac2ac8555147a 0x17ac2fb828b051a 0x14b401880270af6 0x149c25b81cb031e) (w 0x9e09c86c50502 0x147c37b82711499 0x2044402877d0662 0x265420a84a8810f)))) (q (q (q (w 0x7dc2b48a4512e6 0x2c6296816d179a 0x7dc1388c2b1381 0xdac2aa80b10cee) (w 0x94c4ef80871356 0x2df43f782510ab2 0x72c0d981b11496 0x149c0138a411432)) (q (w 0x1de2043c52d031e 0x147c37b88bf04e2 0x223442086730f26 0x63c29680871032) (w 0x156412989df1432 0x1fbc12881b31496 0x149c0e581b116fa 0x370a043c0271482))) (q (q (w 0x26ac1b585550162 0x277c043880710a6 0x6cc525855904a6 0x6c45be87ef04a2) (w 0x286452085270396 0x8c45ba40b1804e 0x14fc28987ef0cee 0x29040d881b3099e)) (q (w 0x72c2938a4b0aaa 0x2c601380b10183 0x9c05882690181 0x30413480868163) (w 0x9c50c80b110a2 0x10f425d84b2810f 0x21c20187ef0163 0x6c44d5855506d6)))))) (q (q (q (q (q (w 0x149c0138a411496 0x1ca430240278396 0xec43518138810f 0x72c29380271356) (w 0x14a401689d68183 0x3042f581b3004e 0x252a016c5270396 0x292c2a5802d0fda)) (q (w 0xb601384cf0182 0xdac2f586a30365 0x9c0168bc50aaa 0x7ba013c5270396) (w 0x374077402d844e 0x5b42bc80108183 0x16e442840dd82ba 0x63e2f48a4b023b))) (q (q (w 0x1d120d5c4050ac5 0x47c42187830792 0x211c07f8ac3022e 0x54444e41178eca) (w 0x6c62de8a4a823f 0x6ce0f78ba90271 0x84411f83eb0d21 0x240c27981b303ee)) (q (w 0x9dc6ab811709d6 0x2134134818b031e 0x292c25b84f10bd6 0x17a40d888490bce) (w 0x66431487a08397 0x240c41781cb0022 0x2134403884b09e2 0x17ac0d8884904d2)))) (q (q (q (w 0x45c2f38a4b096e 0x420e5c5e9031e 0x3740b688c90c0e 0x17ac13481170396) (w 0x21240c7884d0bce 0x23ca0e5c5e90362 0x2efc42142118ef6 0x178c417841b085e)) (q (w 0x182c2d6821108ee 0x6ac3c1852d090a 0x28c414982970532 0x1d9408b88ef1576) (w 0x1a1c38182011602 0x19a446480111246 0x292c25b80dd02da 0x179c42687c5108e))) (q (q (w 0x63c2e085eb100e 0x72c2f481b11092 0x13c412c8c5081bb 0x6c442481cb01ba) (w 0x12dc2f485eb031e 0x31fa06ec5e71496 0x154415e41178752 0x72e0918320831f)) (q (w 0x443a6832b1179 0x80410688370ff6 0x1e24517811508b2 0x47c13c8c33031e) (w 0x21fc3d4885905da 0x6c4433887d101e 0x10c420d80dd0d2e 0x175c2f3842b085e))))) (q (q (q (q (w 0x72c61441158bd6 0x17ac08f8c508363 0x13c208ac1151496 0x292c25b8115082a) (w 0x73415c41158bce 0x18741f18956839b 0x8c623780a08423 0x182a11ac3cb0611)) (q (w 0x142411a423f876a 0x9462a68437046b 0x1a5a12cc1a518c5 0x33b212ec2710906) (w 0x1a02140cabb0402 0x27640e1817d0482 0xe7c52e88ef1576 0x1b5c4c986dd117e))) (q (q (w 0x95427d428b977e 0x85c1098d1514ea 0xa3665b8860842f 0xc2645f872715b9) (w 0xa6c14c823f10f5 0x133c26882e50526 0x15dc1e68c30847f 0x54c0ac81f703fe)) (q (w 0x21bc26784cd02ae 0x286c43543218402 0x17c11f80d30cf6 0x11dc5208835101a) (w 0x133426588770b72 0x443ff8321108e 0x2d1426684cb122e 0x8fe0ac815702a6)))) (q (q (q (w 0x8fe11f87ff0d75 0x8fa190c1bb0341 0x8fe3ff8877144e 0x1334265891707f1) (w 0xdae0ac815702a6 0x72c0fb83330a85 0x219c39a8b810836 0xbac2dc85bd10ee)) (q (w 0x8fc42b84cf099a 0x5640ab81530fce 0x2b42199c5f7108e 0x290419982690b72) (w 0xed62de8a188667 0x4941fb884715ea 0x7dc10c874b07a2 0xb942b68bd30722))) (q (q (w 0x215c26784cd05d2 0x55c0a987e7047e 0xf2e199880d02b2 0x1a3c49184110ed1) (w 0x263420d82690586 0x13341758ce90e6a 0x1f9c14d823f10ae 0xfe60ac815702a6)) (q (w 0x6643cb8aa70f0d 0x21ac22b8bb90662 0x286450d8847158a 0xa6c11f885707f2) (w 0x5640ab81530fce 0xefc0418081106a 0x2f4c1c881f7043e 0xae426784cd0ada))))))) (q (q (q (q (q (q (w 0x55c0a98333101a 0x2061e5801102b2 0x1da40ae812311b9 0x7dc2de886709d6) (w 0x179c435819917a6 0x215c26684cb0022 0x2bd2041c081047e 0x2f4c10c83d10b7a)) (q (w 0xba417280830ada 0x20e11f84cf099a 0x106c12e8aeb1069 0x219c53a8af509d2) (w 0x132c2dc85bd10ee 0x211c1c884cd09a2 0x1e1c23c860910d6 0xa4c14c860b0bce))) (q (q (w 0x133c26684d10106 0x292c040823f10ae 0x206040847d0102 0x106c0e582ef0dfd) (w 0x2bd433a84e9106a 0x16e42de887710ce 0x8fc42b84cd0996 0x374435808110de)) (q (w 0x20e0408a4b0bce 0x20d434781230e6d 0x11dc20d82c30ed2 0x2b44433873504d2) (w 0x286c2dc85bd10ee 0xbac26580110402 0x21bc11f8857099a 0x20c3f3829b0102)))) (q (q (q (w 0x20340ab815902a6 0x48c1b58a1a8247 0x126413489888247 0x1cbc45f89231636) (w 0x115c25089d10e62 0x134435d8a19108e 0x21bc11f8857099a 0x20c3f3829b0102)) (q (w 0x20340ab815902a6 0x245c1b5812310d6 0x7212ec4cd0996 0x21ac12e801106e2) (w 0x203404187e70246 0x5640a988210982 0x21bc11f885702ae 0x11f443d40838102))) (q (q (w 0x2efc36b89930dde 0x21ac25086750836 0x11dc41a839f0bea 0x16e42de887710ce) (w 0x215c26684cb1482 0x21bc041827d047e 0x2902040c0110102 0x206041808106d6)) (q (w 0x2354041ca4b0575 0x16f452083e31b92 0x1b7c0178417133e 0x2043d48739024a) (w 0x26f44cb8a1c8247 0x23c3d884910bce 0x254c1c887390eb6 0x104c00886df005e))))) (q (q (q (q (w 0x19aa0a9cbe50246 0x11dc0ae87ad09e6 0x12da0abcacd0926 0x23c3d8815702a6) (w 0xbc4a983910eb6 0x1ce40ff81230dbe 0x23e0268be50022 0xf9452087cf0105)) (q (w 0x104c4a98391011e 0xbc39c81250246 0x842041c0810dbe 0x1a047c08105fe) (w 0x34cc530822d116e 0x1b7c4ab8a5b0102 0x296c3d485bd0102 0x27da003c08112ae))) (q (q (w 0x1ec2091c2690352 0x48c2dc869113a6 0xe441de85ed12ce 0xff44e487ad0952) (w 0x104c00383e307fe 0x143413185de800f 0x29d41ea80630247 0x16e43d487b114b6)) (q (w 0x48c29b41538b7a 0xf8c1ff81528247 0x1b7c00382e305ce 0x29dc24d41538826) (w 0x56604087c282af 0x84604088e9115d 0x84446a8a4b0b29 0xd2c1f387ab1482)))) (q (q (q (w 0x56400387a30692 0x84620b86df02a6 0x1c3d18083071d 0xe22003c4170422) (w 0x844003806311d2 0x20420b86df02a6 0xffc29b894a800f 0x80451a408387c6)) (q (w 0x37245258709129e 0x1a1c52083e30f76 0x42c07d88ab0b7a 0x167c6b8875d0df6) (w 0x2041c7804d00c6 0x158429781a082a7 0x203c30a84d90cb6 0x4be0978a351016))) (q (q (w 0x221425e84d91815 0xe442b142118ca6 0x3f425e83870a5a 0x84446b88f511fa) (w 0x6c0ba81b9025e 0x245403b82690482 0x23bc55d88bb00d2 0x25544c981d9139e)) (q (w 0x3ec45586870c82 0x52c016412f809a 0x19c09b81390292 0x255c34b812e805b) (w 0xe1c0408a411b92 0x235c449412f8022 0x260c451829b04d2 0x4bc6ed88131232)))))) (q (q (q (q (q (w 0x372400889cf009a 0x2c42097c0811482 0x5746a589930fea 0x3ec48a80770c82) (w 0x296c50d86970722 0x134520812f011e 0xb400889cf0826 0x2046e4800702a6)) (q (w 0x17cc0cc8d4e811f 0x242c097c5bd101e 0x5741e9894b1306 0x12c20dcc91500ee) (w 0x20407f86e712ae 0x273c047875f0372 0x104c6e4802d0022 0x204026800702a6))) (q (q (w 0x179c2fa897a805b 0x25443f18898811f 0x6a4094879110a2 0x260c149826901e2) (w 0x25a420983d71232 0x20400380fb0c7a 0xff401580230b72 0x54c1f0840107fe)) (q (w 0xb41f1804d000e 0x14ec566894a8353 0x260c0478269096e 0x4b41ea80eb1232) (w 0x24540ae83e30352 0x10041fe802b0046 0x54c01682e305ce 0x1c52480110826)))) (q (q (q (w 0x23e1c38081009a 0x39607f80eb01c9 0x2b240ff8c8b0935 0xe1c096839101d6) (w 0x22ac4e786d113f2 0x4407280fb011e 0x54c524802b0046 0x10041f0804d000e)) (q (w 0x260a016c02d07fa 0x7bc134808f83ee 0x1a42f680e599e2 0x13401681370272) (w 0xb61c7800702a6 0x35b40a9c0d30fb5 0xd3c0d4c7450e7e 0xcac005874d0692))) (q (q (w 0x29043ef894a8373 0x16f447e880e8423 0x233c28d423f9a9e 0x24fc1818d4b0aca) (w 0xe4411f83e305da 0x1f1a11fc0810262 0xd2c1a387bb097e 0x32f40ae8211047e)) (q (w 0x9a419583d701ce 0x25544c98bdd0482 0x1d40e088ab0d0e 0x14427786410c56) (w 0x6e45aa81ff0722 0x282c4df407587ae 0x345a073c4d30a1a 0x98c0d48a4101aa))))) (q (q (q (q (w 0xd24073815d197e 0xcac1eb80751ae2 0xb41b1838d0bda 0x22ca03ac0070826) (w 0x1224496415382a6 0x292c1f1811b0966 0x23ac25185bd11ea 0x6a604085ed0d9a)) (q (w 0x3c4096840112ad 0x10fc216845111ca 0x6e604083d7088e 0x54c0dc81a9101d) (w 0x170a0d4c5ed07ae 0x29041f1893f1496 0xe4442588490b7a 0x12cc6c641b98102))) (q (q (w 0x203c2de88f512ba 0xf5c2f681530352 0x272469341a98102 0xff42f08227037a) (w 0xa443af877112ba 0xd8c0dc81a91482 0xe346628b9f0052 0x7d413282630976)) (q (w 0xd4019897903e2 0x104c55f83490696 0xb419580750022 0x3940344033800e) (w 0x13401781370272 0xb400385ed0066 0xf8c1b380708067 0x80438485bd0ae6)))) (q (q (q (w 0xe0c2cf898303ee 0x1c604086fb009a 0xe3447485bd07c5 0x1c40408d710df6) (w 0x5343ae827b0216 0xb400381491ae2 0x20a038c2690066 0x23a41df83b901ce)) (q (w 0x18c1318413071a 0x1c604080710066 0x8444248153101d 0x104c1eb80e70b7a) (w 0x6f467c407587c6 0x612041ca7f0bc2 0x104c03a80830246 0x1a5c1f184b707fe))) (q (q (w 0xef447483bf0772 0x1c41958007071a 0xd2c1a4803300c6 0x1c46788081005a) (w 0x341c24d4007882e 0x54c40c402d8e8e 0x9a4133403390a6 0x275436c8c6080e3)) (q (w 0x12ec2cb4075875a 0x20417640839436 0x39e040847e81cb 0x11c2091c0810d69) (w 0x2044ab41398102 0x6a604089e68293 0x238a0dcc08112b1 0x20452f41bd8102))))))))) (q (q (q (q (q (q (q (q (w 0x84604089e88383 0x2211fc0811531 0x2044d440098102 0x996040879884bb) (w 0x1f32133c0811619 0x204452427b8102 0xba6040847285cb 0x1212175c0811409)) (q (w 0x20455242ed8102 0xd1e04083c28667 0x24fa1a7c0811711 0x2045a0436b8102) (w 0xe0e0408bf486e3 0x33aa1c4c0810e21 0x2044ed43b98102 0xf2e0408bf08787))) (q (q (w 0xcb21fcc08113dd 0x204583432d8102 0xc96040832487fb 0x14ea200c081163d) (w 0x20415644058102 0x10460408d44855b 0x23a21efc08107bd 0x2042db44378102)) (q (w 0x11c60408d8c88df 0x1982239c0810c61 0x2043f6447d8102 0x121604089e488ff) (w 0x46a00bc081002d 0x204009411b8102 0xf2604083c88027 0xf3a0b4c08102d1)))) (q (q (q (w 0x2041b243cf8102 0x122604084fa86cb 0xf1a249c0811905 0x20402343c78102) (w 0xe9e04083a6808f 0xeca250c081190d 0x2042ab43b38102 0x130604087dc897b)) (q (w 0x138a221c0810885 0x2044ee44cb8102 0x133e0408512899b 0x32d2006c0810019) (w 0x2043ac44d18102 0x856040821489c7 0xb12040c081042d 0x17ac4014217920e))) (q (q (w 0x20b4290819909d7 0xb3433289c7142a 0x16e441544ef85a2 0x13bc47e84ea89f7) (w 0x13644dd80048a27 0x28544cc87030ac2 0x200c289882d0a5e 0xb3427788fd03c2)) (q (w 0xb5c16982d505a2 0xb5e0038a8e85ab 0x144e48484ef84ce 0x146e16782cd0f5d) (w 0x6fe16782cd037d 0xb5a28fca4b1059 0x220c0d44527885e 0x14ee28d879c8a53))))) (q (q (q (q (w 0x208a2a8c5bb1055 0x115c53245578b76 0xe4440f86e7037e 0x122400682331722) (w 0x1e3c4b88b85105a 0x286440e84ff087a 0xb3c16681568467 0x156622b851e82af)) (q (w 0x207c3a0812502ae 0x286440e81b907fa 0x156440e41258722 0x72c0ab45599432) (w 0x286440e84910ab2 0xb34165837882af 0x1ac44b4853a8923 0x206c52088030922))) (q (q (w 0x20740ab881f0776 0x1e72248c3911432 0x207422b85c50226 0x1dfa2acc29b1432) (w 0xc9c1fc80ff0192 0x156440f84a90962 0x200c50d8a4b105a 0x286440e82cd1482)) (q (w 0x8ce24882331056 0x29043ce851b1005 0xb3429086f50d96 0x209450c881d05a2) (w 0x20943f581991436 0x124652088031436 0x14ee34389430a75 0x37f413481f70586)))) (q (q (q (w 0xa6c248816d099e 0x20744168a411006 0x207a161ca1b1432 0xe4411981570852) (w 0x121a092c2c3024a 0x4920abc1bf08ae 0x16d456e41259496 0x290440181cb0467)) (q (w 0x1b4439385571056 0x115c3668943117e 0x2074525882d037e 0x6fe40f81251432) (w 0x1b344a180ff0611 0x1144050843f123e 0xb3c166842f097a 0x6fc0928a19103a))) (q (q (w 0x200c2a88a4b105a 0x49652081251046 0xb344128a150a3d 0x286c092882705a2) (w 0x1e7428d86c90de6 0x286440e8a411006 0x6fe2de8822824b 0x4920e5c4eb1059)) (q (w 0xb340a942c3837e 0x207c3ce8113059e 0xc242f9881c8613 0xb944a943099006) (w 0x17d4184448785ae 0x55c0a981ca8613 0x1ff41998391103a 0xb5c17f86850836)))))) (q (q (q (q (q (w 0x44c16782cd000e 0xb0c0ec881f0f3a 0x72e10082d482af 0x14b40ae8c931701) (w 0x271c4138329164e 0x1ac40e5882b12b6 0x30f402f85b90d6e 0x209425b81571036)) (q (w 0x49416682cb0612 0x15920abc2c30f3a 0x271c3818521184a 0x22841cf86b112ca) (w 0x2c9c17f88271036 0xb3416585b91056 0x91c0b6881f05a2 0x145425b891709e6))) (q (q (w 0xb0c0ab87eb024a 0xb2446180fa8397 0x206a167c8bf11d6 0x25e4026806706fe) (w 0x6be16682cb035e 0x1d0216ac16d1add 0xc26026882711c2 0x206c1bf88a100a6)) (q (w 0xb2c35b81af05aa 0x5b43ce881f059a 0x209416181570fd6 0xe8418441af8396) (w 0xb2c1bc837f1142 0x29453542d5859a 0xa5c1648237104e 0x7dc20888e1058e)))) (q (q (q (w 0x7cc3a0880300e6 0x1340298979035a 0x1e7408982d30f7a 0x22fc0e5882509a6) (w 0x16e44b28703035e 0x1fac161816d05aa 0x3ec092881f02ae 0x23ac40f879d0226)) (q (w 0x143409e41ad835e 0x206c07d804d159a 0x5b40d788eb035a 0x44c09281570fd6) (w 0x44e161881f0f3a 0x1e7416682cb0539 0xb5c21481bc82af 0x10bc27d41ad85fe))) (q (q (w 0x4940ab881b05ae 0x133413841578226 0x3fc092842f095a 0x49427d81af8226) (w 0x4940df87eb02ae 0x6f627d812482af 0x8340f9807d0e81 0x3144134869103ee)) (q (w 0x12b4152839101fe 0x39c41381150952 0x245c5598b2709e6 0x44c09285e7096e) (w 0xcda03ec15702da 0x285437b88bf035e 0x209425b8b27104e 0x5b409282d1059a))))) (q (q (q (q (w 0x14ec19b41cb82ae 0x305411d41af835e 0x2c9c2f884ff05be 0x17cc40e81af104e) (w 0x1f4416829b0396 0x5b440181bd024a 0x1f609281bf02ae 0x7dc2668a510901)) (q (w 0x209c3bf865f038a 0x13fc15480091752 0x1a1459182a5103a 0x20b45b588250396) (w 0x17d4217879d0bee 0x16f4411816d0bd6 0x6f40ab8113024a 0x2b32089c81b00fa))) (q (q (w 0x16f441181af82da 0x17d425b8157024a 0x1f6089812500fa 0x44e02c80d101f1) (w 0x15ca092c34714c1 0xf3c2f6415787fa 0x3da0dec69704e2 0x235415d41bf941a)) (q (w 0x72e06981be838b 0x3da154c8f10add 0xaee03e80fb19aa 0x1642161ca4b1125) (w 0xb2e26982d70856 0x1cd2166c2130671 0xbea168ca1716e6 0xe1c20c80630352)))) (q (q (q (w 0x26844eb42d3871e 0xbee17f809885ab 0xb1c16281790d51 0x221a0bcc8bf0c42) (w 0x2c6a184c83b16b6 0x2fa2194c457124e 0x185a1bcc33115ca 0x1f430c437f80fa)) (q (w 0xe3e03e8698870f 0x257a248c07d0d39 0x1f434f44eb80fa 0x143603e864a89f7) (w 0x92228dc07d0c19 0x1f4387424980fa 0x148603e89468a3f 0x50a0b0c07d02c1))) (q (q (w 0x1f437e414380fa 0x154603e8a3e8a77 0x722abc07d18a5 0x1f464a401d80fa) (w 0x15a603e86e28ab3 0x36ea2a0c07d0a81 0x1f4360457780fa 0x2ee03e80ba8af3)) (q (w 0x15d208bc07d022d 0x1f405a457580fa 0x1f603e82be816b 0x1c2215fca1b110d) (w 0x444396457b80ce 0x134626884a08223 0xf1a23ec3bb08f9 0x27ac40843c78776))))))) (q (q (q (q (q (q (w 0x1d3a2c8c8131032 0xcca2cac7ab1152 0xbfc16b815907f6 0x1ce40ff80e282b3) (w 0x1c27140e38022 0x42199c3491362 0x262c03383fb8caa 0x165e1a4838b0f52)) (q (w 0x126c36e88eb02e5 0xeec42c846700da 0xccc3c485970722 0x203c3a688850536) (w 0x5642e38a190b7a 0x275c097406d8bee 0xd243cd8159956e 0xcce01580bf1432))) (q (q (w 0xd2445481590e7d 0xccc01580bf1432 0x5664bd806d139e 0x353c3a688c11109) (w 0xe442fe8d810b7a 0x444bc83590ab6 0xc40368a1902b2 0x462012c0250056)) (q (w 0x229c07289fd0b7a 0x28641a488bd12f2 0x4660158031017e 0x203c44282011381) (w 0x16f44eb8d81025e 0x286401580bf0692 0x9408c801100da 0xbfc1e9402584e2)))) (q (q (q (w 0x24ac4da812f02ba 0x19c00889cf1432 0x9c4036804d00c6 0x262c454411992f6) (w 0x16f44eb874d0f52 0x89c5d4412f92f6 0x5b45db8a6d034a 0x1cc113415992f2)) (q (w 0x2de13b80b68667 0x2ea42378a7f1296 0x318a199c1a50666 0xccc01b89c31bf2) (w 0xd2452488a702b2 0xde50c85f3096e 0xd2401b812f0021 0x464138806d1432))) (q (q (w 0x46431c4037804a 0xb746018cf8825f 0xef421b83e1089e 0xd2409788a70716) (w 0x9408c806d1432 0xbe41694025806e 0x1c1a484e305c2 0x17a42fb806d004a)) (q (w 0x1ecc0c18776804b 0x1b61eb84be806f 0x4661eb83e50b1d 0x4be3398d670e49) (w 0x7ba0acc16d05bd 0x9e43f3821304c6 0x22142dd889904ee 0x60c0d2894e8307))))) (q (q (q (q (w 0x16ec44c82790fce 0x2ef41e84183910a 0x153c08c84c10672 0xe24026861f0a16) (w 0x6f45218dbf04b2 0x240d28213007a 0x2c40c18cf10a7e 0x22142dd88991482)) (q (w 0x2e9c2c98a62807b 0x4665c285e30bbe 0x60e6cc89370ac9 0x69627e84910dd5) (w 0xb4627f808105a1 0xb4e074810b0ee9 0xb760b682191bf9 0xf3416e82d30021))) (q (q (w 0x286c26987b31482 0x1ae404a877485a7 0x133c275841b04d2 0xe5c00883ed09ae) (w 0x3a46b284bf073a 0x1d5c47d810f1556 0x286c446867305a6 0x214c40c887909a6)) (q (w 0x21043d98a411ace 0x43e64d8010812b 0xa7e14f83810c09 0x23e2169c52f19fd) (w 0x29216ec4571276 0xb245df82410622 0xb7e34386d1058e 0xcce27f8707067d)))) (q (q (q (w 0x9a44bc804d0b49 0x1cc0fb8c510822 0x285c41d407382da 0x23ba19fc1f70402) (w 0x874281434984d2 0x13f42a08a36843b 0xb7a1acc20b040e 0xb1c2b285630386)) (q (w 0x22ac001868706b2 0x1a4c37480f905ee 0x13ac28684570876 0xdec5ad89f30936) (w 0x1adc36e870d06fa 0xe7c211841f0c8a 0x2d642a085628007 0xaaa0e1c6b70e1a))) (q (q (w 0xb1c164826b1166 0x70e0e188bf11d6 0x3342b2863b01ed 0x4fc0a0838709fa) (w 0x1a0c37482f70386 0x1f42bb850d0d26 0x107c22b845908aa 0x17402c839f0846)) (q (w 0x2514112413f8006 0x27431f41418936 0x108c2a0409d8146 0x2efc24d8a5d083e) (w 0x17c32286dd0e1a 0x213c36e40a3873e 0x8962dc8b468387 0x205a155c1010ecd)))))) (q (q (q (q (q (w 0x341c3a342f78b72 0xe061d1893486b3 0x7cc0fa81870821 0x7ce20d82d6830f) (w 0x2a1a0fac9751209 0x169c041439787ae 0x1c20c408387c6 0x864008400785f2)) (q (w 0x5c64b5817087cb 0x2cc044802b01e1 0x95453a43ed8032 0x68c00844119a2a) (w 0x10ee14b82c68347 0x40a260ca710a85 0x13cc4ec44e383ee 0x140e521801089fb))) (q (q (w 0x36da2b1c8c51085 0x2704431418b8316 0xa64111458f8ac6 0x782111c78510ba) (w 0x10220f1c1e3102a 0x1c922c9c04d11c2 0x222c123833105de 0x1aac44c4597896e)) (q (w 0x164c2cb85b38bce 0x16d6069837702da 0x222c68f858914f5 0x1626008881701a6) (w 0x25244b489c70b66 0x4402f8cad0c7a 0x21845a388170b6a 0x7ba2d9c5b910a2)))) (q (q (q (w 0x8642dacba9056e 0x286c40881d70e7e 0x158c0698d6702da 0x359402688e08b6f) (w 0x286c24b88110e7e 0x202440c816d08ae 0x16940fb85b48b87 0xd6461145b584d2)) (q (w 0x13402988e10e9e 0x5b42678a1b0b6a 0x16cc52585b70b86 0x16d62d98a4a86b3) (w 0x158c069893d1acd 0x341440845b786ee 0x34e46e245c39012 0x170c125885b1116))) (q (q (w 0x18f44b48a1b01d2 0x17c2da85b701f2 0xddc26983590022 0x3ea1acc1bd0b66) (w 0x148456345b580ba 0x248c21085570b6a 0xb14343868f1156 0x21143e284cf04d2)) (q (w 0x214c403829b10a2 0x1a1c4558d8e8b6f 0x108469b826d0b87 0x7ec0fc81790dba) (w 0x286c4258199136a 0x11942db801100be 0x214c14d85c508c6 0x201c42283771496))))) (q (q (q (q (w 0xd64421835d10a2 0x164c2cb426d8b66 0x16e41bb85e702da 0x271c2f3858886b3) (w 0x32b431e894912d2 0x34c2dc83590022 0x151438a435985ee 0xd760b685931232)) (q (w 0x1ca41e780930f21 0x18f468b894912d2 0xd740088cad0caa 0xddc2dc88990536) (w 0x9b417b835901a6 0x14c0474359837a 0xf3c4f6873f0206 0x1df2047c26902da))) (q (q (w 0x133c134808f131e 0x2f7439f408f9022 0x34343be83cf01da 0x2064047801100be) (w 0xd6450d88111496 0x9a4492408f84da 0xddc52584cf012a 0x22b41398100812b)) (q (w 0x92c4458a4b01d2 0x23c04a801100be 0xd6450d837709a6 0x112c267408f84da) (w 0xc4c1fc409582da 0xf3425784b10906 0x23c07f873304e2 0x23e13683591436)))) (q (q (q (w 0x1d12074c10b0ec9 0x128c1e787650212 0x9a458d86871156 0x292c42980e9099e) (w 0x201c13688510b72 0xf3c3a24103811e 0x17c0cc853319de 0x214c14d81030022)) (q (w 0x212c07488071496 0x9b442885b91436 0x9a4440408f811e 0x18f44a489250bde) (w 0x5b40d940e99166 0x2d445941038432 0x268a085c0d308b2 0x1ec06041b3811e))) (q (q (w 0x375c27a88af0092 0xefc17f873d1b26 0xa4c0fb8ab68183 0x345c1df80c11b26) (w 0x347c08587911a3a 0x21d43f088611116 0x34c00884b70b72 0x6cc0d78a3d05ee)) (q (w 0x199a060c5e7096e 0x6b417f8d9300f6 0x6bc06087010776 0x3062f384b70366) (w 0x1cec2a189231a25 0x3a414d841b0022 0x205c44c82d701a6 0x6cc085c5b910c2)))))))) (q (q (q (q (q (q (w 0x3060d9848f0182 0x292a0d7c0e90021 0x4dc56641b38182 0x21044b785c484db) (w 0x664139810486b3 0xf3c41c87810202 0x1d0c1ac88311436 0x20fc07480111152)) (q (w 0x20141e288410536 0x4160d980c1011e 0xd66033846b12f1 0x22bc3dd444b8f76) (w 0x123c404446b877e 0x1cfc42786dd0a86 0x106c225801108d6 0x286c40c82d705fe))) (q (q (w 0x6ce06081b3020a 0xd6612383590279 0xcac026806d150d 0x254c1c682e105ce) (w 0xcba036c2ff0e7a 0xe441df8a1f1592 0xb5c20d80d300da 0xbfc1ac8011091e)) (q (w 0x6cc06081051436 0x10b44bd8ac68183 0x6ce17f8358820b 0xb86417811d1436) (w 0x1d121acc7fd0f8d 0xe441df849d0386 0x123c20d884306b2 0xb8400882d705fe)))) (q (q (q (w 0x6f4060808f105e 0x3065948978811f 0x70e0c585e7096d 0x15940ef81bb05bd) (w 0x8043fc899312aa 0x190445587e1073e 0x17c65685b91afe 0x268c26981c30022)) (q (w 0x16e444c41c39a4e 0xe7c16e42e181d2 0x17c2dc8d7f1132 0xe341708010871b) (w 0x70c693808f1346 0x70e04782f7023a 0x292023c5e7008d 0xa544c98c6f060e))) (q (q (w 0x11ec32085a5052e 0x23e410683a312ee 0x1f8406984090eaa 0x1a1c45584a285c3) (w 0xf3c3c88299066e 0x16e4269889105c2 0x70c04782f71346 0x49c023411d823a)) (q (w 0x70e0268a20808f 0x21843aa8991075a 0x19406042e18836 0x6ac229854080cb) (w 0xea436e870d0932 0xc1e1008a210c8a 0xd2e4eb834b0279 0x1a1c1838295066d))))) (q (q (q (q (w 0x30bc2d288ab0322 0x8041a5804d11f2 0x145417080650022 0x42c20d84b70bf6) (w 0xb5c17f818501a6 0x35fc3f0885110c2 0x47404784d30b72 0xd2c0c2406585ee)) (q (w 0x20a444184b68217 0x16e416b82ff030a 0x474047806505c3 0xb5c17f852880cb) (w 0xc1e22f86ac823b 0x1921a5c0630e11 0x3a41614065837a 0x221c269824b0022))) (q (q (w 0x20ec409884d1436 0x1b72161c065011e 0x3b420e82cf859e 0xe7c2e6801102da) (w 0xe3640288171012 0xb7e1cf82df0ac9 0xa5416f86a50d35 0x264c3438337052e)) (q (w 0x134c45986411156 0x21d43f0883f10c2 0x2ea428a82b68813 0x28dc0b6854103de) (w 0x172400881f7040e 0x173463e85cf08a6 0xe7c5bc8bbf0842 0x22ac36886411326)))) (q (q (q (w 0x292c43142b79166 0x1a1c15b83370536 0xe3420488b31156 0x51c2298490856f) (w 0xa6c52588408813 0x10766508687066e 0x2efa15bc38d056e 0x1d945a98273059e)) (q (w 0x1734008816d10a2 0x20bc42888430e3e 0xb0c032808f056e 0x1cfc1e78104856f) (w 0xb0c52580ed0d7a 0x260a167c065056e 0x1d5a076c20101da 0xcdc556897b079e))) (q (q (w 0xb0c0748a4b0ce6 0x34c03282b71436 0x9cc3b6438d859e 0x4412588ef1116) (w 0x134c4558687071a 0xb3c0328a1b0586 0xcda167c2cf1166 0x1074402438d9946)) (q (w 0xb3e03282c3059e 0x14bc5d481f70311 0x292c42987c70536 0x212c428880702da) (w 0x11c3a2441d9436 0x10b42e588531666 0x18a438682930536 0x66432289b5121e)))))) (q (q (q (q (w 0x1074008820100be 0x20bc40388511096 0x286c04782c3059e 0x287a023c065056e) (w 0x26425c806d0722 0x217416b82ff0836 0x1eea15bc8130302 0x442e683910ffa)) (q (w 0xbfc04c84b90366 0xb0e40b880905ae 0x286a167ca4b1131 0xbec16b441d80ca) (w 0x80405c88ee85f7 0xa540d980111a3e 0x25543438337052e 0x21d426986411156))) (q (q (w 0xb0c43088b50fc2 0x23c0328047056e 0x3c43c24421883a 0xa4c14c8b970052) (w 0x13455b89d705aa 0x10dc0008199080e 0x1734172832f10b6 0x1b400883910402)) (q (w 0x108416b82ff0366 0xadc16180d3083a 0x11c032808f09a6 0x6000801080db) (w 0x221c0d681b3009a 0x3c650d84d31026 0x6cc02680ed0021 0xb3a076ca1b035a)))) (q (q (w 0x169215bc38d0536 0x44080820104e6 0xadc0d681b3009a 0x286c07880ed01a6) (w 0x11c032808f00da 0x17341c8835880db 0x1bdc58740ed8022 0x1340a4864512a6)) (q (w 0x3b442181ad0852 0x212c0d980110332 0xbfc04c84b50972 0x201c428884d05ae) (w 0x11c032808f00da 0x8f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3529421553706876940811869727481870),(1,1338198536491371080083545055883648822577143822),(2,36271648864107700828045351),(3,14497210569),(4,98967590600843),(5,9664806928),(6,75264524642104469267742834),(8,1425454),(9,9187564045425673248975),(10,1860030079967690783),(11,1085495068377948360),(14,309519165923802827065821356064),(15,67707520536682548861976712),(16,827043686533867342118183862342),(18,14698537099),(19,1941675),(22,871585958248666644077842006032),(25,623987673119747942697870295071),(27,96723363430807151021654046),(30,76171219020333934397325426),(31,936862535705043083),(32,16711639219),(34,72845898136035275971076235),(35,9150625511933110124575),(39,1139547609419415733),(42,792676968012324879),(53,11806925115753614475312),(56,11946737721),(57,4685697186546342847647642420502554),(58,309519165923789312967666040849),(59,1771099123350495289358),(60,39881586497198852799296118438804840474),(62,14315123814493904920648),(63,9335174030110903435477),(64,9187564043225642967215),(65,1121522765348094066),(66,623988277582909994478114914452),(67,1878069771338743868),(69,1085491219214500000),(70,1121528813870252205),(72,9187564045425672847533),(73,940939013525403965817992208413),(74,614091105900297058034128380018),(77,74962034928227397545713696),(78,86743453062096001437999123),(79,7383589410300383433029353218596896),(80,121510666289266),(81,20605326109424016363190445529840738329),(82,297137347494716231541116469282),(83,1860030078961049617),(85,7159938205905548295119050396401693),(86,8855486617253091852491),(88,1121528814071357554),(90,5821299173575732080023232848306202),(91,136904768544949),(92,50180425894265383641185104880162127906),(93,15053052125886106181711),(94,66498631664601462463430801),(96,1058472921260220558),(99,136351992635512),(100,596749967690269139897831129117),(106,1121516168144158835),(108,131953946124400),(109,68010231737543660301041803),(110,16980508762),(111,1445698913242963985),(113,91282533294896196626923534),(114,14228750536),(115,139103322218696),(116,69821923006170618342408223),(122,136903694655602),(126,136355147202666),(128,1843224),(129,132506654728337),(130,76170370253893071727231007),(131,3579078221848289452046),(132,1288072926217838609),(133,74962256311735309334331507),(134,1139547610023633080),(135,11585338963452659982386),(136,436899746691670033),(137,10551947481160811274251),(138,1139547611030298790),(139,279804675603033005058632851490),(140,616566985831226322995627098286),(141,1121523865665241272),(142,129208120254671),(143,1139547611030405301),(144,10551803340134145040398),(145,68009899709672679297040544),(146,1121520017039065233),(151,41875428490870181241535359303859560462),(153,119857236893723),(154,1630431714076123171),(155,1368202),(156,139103053766856),(157,1466506),(158,1859722),(159,10962522410937311888049353462788049042969142222873),(160,1282428977981034861928598644399261375155879942),(161,2312459644814519774913871722438690),(163,14905419600110310195234),(164,123709286916303),(165,1417354),(166,1482890),(169,3357676757270472687647),(171,1085497266796888209),(172,1121528813870031023),(173,194621209362531),(176,255045873156951779398740230154),(177,1324083581899038726),(178,1324114368224616454),(180,1085466478256726191),(181,34155733468823776454246414),(183,126455515512999),(184,4746638510286148389512017812389914),(185,10552573523844911292448),(188,1072090532096617398152219410464),(189,7674638247921580048399),(192,8855419042361449373723),(193,34155954793723862473629710),(194,9150666051479267827827),(195,833264898855452814),(196,37783396483989134968750112),(197,74962256293718160636764275),(198,1908873),(199,9335151492319476555933),(201,842268247806033966),(205,616566683415326498249984049267),(206,4612208486565724749856),(207,5111746643766496111482519551737903),(208,10994736881380184383498),(209,102815948431406),(210,297137347494842347175700660264),(212,15101272268),(213,61146921975065661993044060364001869858),(214,127008694198414),(215,69820078178623266998190111),(216,1008905284121591841),(217,1053969321029132463),(219,11142617126028152455182),(220,132506252378321),(222,33),(223,2213875024315052974106),(224,9187577558973267321032),(225,43222677115934042470211610),(226,623994323392626701139043418142),(227,41875550200192758055287337251053502480),(228,788225053284245646),(229,3357577669831192477727),(230,1135011022429913265),(231,9335174030109896728654),(233,990912329109029018),(235,37782879903088132489469969),(237,94902890714776554564698127),(241,91282754872004453815599118),(242,1661872248266997774),(243,584378731421040985658298343599),(244,34155991682703462462791694),(246,1135030266030170142),(249,15503843417),(250,10588791429714879569951),(263,2271877479334687806636249575604240),(264,136904298930380),(266,810745251450986635),(267,1012731670813146644380595273760),(269,97318390079534),(270,1085494517749325969),(273,4868350300880152462382576836010010),(274,136354475171873),(278,123709890822174),(280,1013431426018943090),(281,63145470000320874737957369572219117600),(282,9187564045973415370897),(284,34458075581661781965504552),(285,9298280537012527595635),(286,9187564043226247241842),(287,76171514199766513923891408),(289,1445764887162249230),(291,127008761233583),(292,63140865398124028221031242144504447048),(293,2312459644815663563120083462258719),(294,12685058214),(295,309514329630138458708266704913),(296,9335174030107010637969),(300,932341891634405515),(301,9187564043226247192749),(302,76171514199766512648708300),(306,76171514199764863985320051),(307,16711885004),(310,127008761307274),(312,1277985),(314,74957828291418468139728920),(317,132506252443808),(319,106692315775975040398090319),(320,4169450606596746240032),(323,34155991763780352531103776),(325,168798831366707087146609856049046196846620),(326,9298276029017134923869),(327,93469629595694),(334,2914918868504595922975),(335,114859537981668596111482906),(336,132503030833198),(338,136903694655654),(340,91584174453979592094113806),(341,786456),(342,6973711529761297465501),(344,4746638510286148794871171936550944),(349,122414291183444772698456095),(350,9335151509361906786461),(351,131949046661226),(352,898782251622495135889449672765),(357,1121523314701435022),(358,9187564032779745616045),(359,136347764326514),(360,41875732783973081929155758403452272755),(361,309519165923820841466545692704),(363,15503917263),(364,8855085735304879136783),(365,616566985867709923647262515232),(366,309514329630138465305336471566),(367,560846487607681651636061299322229667151904),(368,9150666051479200718963),(372,121510733349021),(373,1013428677374443677),(374,139103053611165),(377,8855274878243026100282),(379,136351925035066),(381,1117024664487215311),(387,17614157433571938891911315331521527814),(388,827016490425814930981164548110),(391,1080966175620202557),(393,9298244509318174679241),(394,1121528813869990002),(395,9335137988668561154249),(397,62871485216827956612153484),(398,139101912785034),(399,75264118786715999410110511),(400,10994750418568285085706),(401,12322933991431280402446),(402,810744151738220686),(403,9298244509318174744777),(404,37782510941179011878289440),(406,8892389088408227872910),(409,76171514199764861501964403),(410,9187523510829668040902),(411,1441278881935360032),(412,9187564032779745624237),(413,57491484122092335728539755907505143818),(414,940906974040123966614305194043),(415,75264155603634697363922991),(419,123709286916241),(420,1441253593167814688),(421,1080977719754350704),(422,43223045924703183296651290),(423,1085491220020134100),(424,1121528812863619241),(425,1630361895557537869),(429,1121528813870227632),(430,5030634338627616747930532385652767),(432,9335174021313803460781),(433,113813212414094),(434,76171514199764863985188979),(437,132505379938511),(439,4746623613293050548598511870656526),(440,810744701695393960),(441,9298244509318241714317),(444,7383693401798483610300884095459404),(447,1823976541990764550),(448,2292177231887023076820097089806350),(449,102816351092904),(451,1841990940500246534),(452,71333560143779537324466315),(455,1787984033285242952),(459,9150593983438124531795),(467,1121528813467689120),(469,126458467868762),(473,139104395993248),(474,1794151),(475,1139547611097399374),(476,98967590625448),(481,123709890977992),(482,981897980947316763),(483,9187564042676491395186),(484,1121520013012082833),(485,123709890961565),(487,15100780689),(489,1040451923734741107),(495,9187514500330670375112),(497,14295916658),(498,132503030603822),(499,119860996235379),(500,76473745654671270729228504),(501,1080987069696835665),(502,2453370565849502339234351908438441602134933643),(503,97022716900882642953830431),(504,4169450593402606714912),(506,4169432579003828789280),(507,37782510941179011878223904),(508,123709890822301),(509,783659322591887377),(510,132505379938449),(512,8486515705333084176584),(513,1121528812326477993),(514,9187564034978970435768),(516,16617317571327355797035062049118683170),(517,86445796998759650079014943),(520,1121528813870317749),(530,11621714496409299034126),(531,833192321490345998),(534,981886983817388059),(537,1085491219147604110),(538,927827290380279867),(539,116562259992721),(541,1441184319573172256),(542,1121528813870030962),(545,614091105900306089425457766568),(546,24181431311140196295327758),(548,15200626076826045120544),(564,8634004010904221769771),(567,8633913994994620162220),(568,98967590600871),(569,8892172915076358291622),(570,1135044009322422387),(571,127558852821199),(573,4169319978016350355473),(574,9335174024063186772175),(575,1139547611097325772),(576,309519165923762285324668370958),(578,1121520016971923656),(579,127008425763018),(580,9187564043223227007144),(581,1135030266232520860),(582,12987016787981636993041),(583,132506655137999),(585,1013430876934668495),(586,139104932921525),(587,3579082724898160984081),(591,132505983885488),(592,1121528813467697312),(594,15975961310915394265102),(597,1121523315976560841),(601,136904365744242),(603,15705333875),(604,129208120270962),(605,15705358563),(606,8892366595152122937458),(607,27506087995559712257204238),(608,37782510941183409924800544),(609,2535581004225145997741678519263246),(613,1049462423068196978),(614,1040455223813054579),(615,1085494516138762354),(616,1121528813467205789),(619,4564076983260720467581598351704078),(625,8633913992245572583473),(626,1085496714558021771),(629,1747451636638908488),(631,136904701501644),(637,1837523629186318408),(638,70424098393610355520954400),(640,95662813470735),(641,1085462629361762350),(645,1121522765348323442),(646,1769969634775760968),(647,1080992019110232232),(648,79724190720046),(649,136905372786895),(653,1751918947952836614),(654,69521278381151396480745587),(655,36272091640008665385730100),(656,15089702383366206349318),(657,1121515068766748853),(658,1080977165501472815),(659,136904701649103),(661,15436030049),(666,9335174029561080512725),(667,9187577558973267247304),(668,9335174032310597722319),(669,33853944816845430664527916),(671,132502896582795),(673,12987070831177367224352),(676,9187559539076864057458),(680,14942425704640249831496),(681,136905574113449),(682,1135039063399415980),(683,15053106169082507141192),(684,14942074387581001416719),(685,76171182131349388753494155),(689,8265123232001669980187),(692,14351832620417824284678),(695,86446239720617418101612558),(696,9298212976973084999866),(698,1010265462141132823407404638240),(699,15052993577442018426905),(700,36271464338120168576712728),(701,1080977721767616624),(704,517286689366230118061172669833153459150879),(709,16443531378),(710,544759510679549845812714528907),(711,41875225666774143691723367617107591199),(712,5111761502068100979982040536834080),(714,70727473587163584075661338),(719,113809185431598),(720,13577366650333038239821),(721,4427745561524495081490),(722,2066251526631850197006),(723,136905641074802),(724,136905640812658),(725,1657386792527724591),(730,1288072926284996615),(735,213863065600102),(737,97024340732333909608759327),(738,4612231007314788188192),(742,4464621025927287398432),(744,1950102072515100703),(754,1135039063197065246),(758,1179681),(759,11585118278274758623263),(760,1085496714558021798),(764,1135035763589070963),(766,126456320385082),(772,1085496168627806416),(775,1080992561818869790),(776,4868357728522676066395152535781406),(777,1121528814004191399),(781,15089887040847405711394),(784,3547451),(785,1121528813870399686),(786,136904768463029),(787,3318029),(790,1058442681200550027),(791,9298280541962477576307),(793,12987016787981905428497),(794,1657452763560927249),(795,3416349),(801,3514655),(802,238046415151118),(803,14647165183078376472610),(804,29319845736435871566487583),(806,13577366650333239713809),(807,215512333041766),(808,3549773284930045095102916887576602),(810,270241818246070289),(812,3350823),(814,3219755),(817,4169216388078565064718),(819,936862535235518608),(821,34155991687194967395319822),(822,1013429776818970739),(823,1360149213027319846),(824,1589897669638586400),(825,9298212975317508284491),(828,3383611),(831,136345952133150),(837,76171514199766513923522731),(840,4169432579003828797472),(842,11142914397690499817514),(843,1835041),(845,224308426063974),(848,3219811),(849,114363102224523),(850,15089945614031377539106),(851,3219787),(852,6368958896100940945220405467365416),(855,309514329630111443708645998618),(857,3481935),(862,508950192360513553),(863,297137347494716228791800496162),(865,123617277192007762168791065),(867,9298240005718076661856),(871,623994323982706312874562019360),(874,1950154301464903711),(877,309512515798592608351102951441),(879,1130526),(880,37783211944481457986469920),(882,3383655),(887,13577366650333239574575),(893,15436169318),(900,16107257968),(905,10470113308),(906,16644128888),(907,15704604778),(908,3579064710499651502097),(909,1715921489766907935),(910,623996742093032377856596467912),(911,8855419053355559501905),(912,37782326473739374294351901),(913,37783211921946417352228890),(916,3416445),(922,9298280537014675341427),(925,2535585955985303143781221217329166),(926,8634116677870720508108),(937,111230473644551594096066590),(943,981903480251269235),(952,134704805863539),(956,1441184320109936669),(967,9187564043225643262066),(971,27808651491857247890653210),(979,129208120107183),(987,109412398870107956041179215),(989,12483379258),(991,708169410360348741612343779360),(995,14630862938),(997,15033516128),(1001,614091105900292572028834799814),(1003,9298244509318241714380),(1007,136901748523174),(1012,9298244509318241714379),(1016,34155991763778153507848224),(1017,76171514199764861837590708),(1019,37782510941183409924735008),(1022,936862535235518603),(1024,4612172457768638611488),(1054,1121528813467541680),(1063,1950084479322415121),(1071,1135033560404377661),(1080,9298244509318241820880),(1081,9298280537015010918515),(1092,126458669998286),(1095,623997044287575771271648575603),(1098,1040451375187173491),(1099,623997044287575774020696080499),(1101,119860794826867),(1103,72543851193611650849702003),(1105,136355549855856),(1107,113813011112078),(1108,2213820975621899239441),(1109,3383583),(1110,37782289436121743336136718),(1112,12987485171139580911648),(1113,1288079525166710815),(1116,136354878718048),(1119,3547457),(1120,37783101309046964621672465),(1124,3383599),(1125,1585320401054597151),(1126,8486484160886587252763),(1128,194065950040078),(1129,8855473062466563088465),(1132,16643940382),(1133,126458870571104),(1134,2213825487468602114080),(1139,100953275877079429279244362),(1141,3547423),(1142,4169450606595873783822),(1143,1441214006924009504),(1144,2482463),(1146,136354878406714),(1147,2213875032011634368541),(1148,10551947470165694996494),(1150,11142315338119512449038),(1151,1121516167875862643),(1152,309519165923789306921090285597),(1154,12322785372643577421855),(1155,15089999657227509891106),(1158,132506722082992),(1159,14508844018487257410519054),(1160,5111736740245000817941403268407328),(1161,37222805712219426084036016719066816529),(1162,1771099121151472033806),(1163,127558852821167),(1164,270242368069033998),(1165,623997044287575753677314777203),(1166,3121505),(1168,1058460275534569670),(1169,3514721),(1170,4612095878432829997087),(1172,3579082725449796026397),(1173,2213825487468333629454),(1174,554663636342195430708795801740),(1175,10588913037351588585514),(1176,1085491219751575712),(1177,896334482500680606894753439774),(1180,106695747289250943006408735),(1184,3579082729847909646368),(1185,3383643),(1188,3416379),(1189,16644882547),(1190,1135020366264647741),(1191,16912564348),(1193,127007553347786),(1197,3547439),(1200,14020966716625668972576),(1201,64475265903537215234865248325052153888),(1202,3383631),(1203,131951059410974),(1204,3416411),(1205,1008919572671488015),(1206,9298280537558256320614),(1207,9298140911124588765262),(1209,127558852591791),(1211,24181431293125797785845777),(1212,127005338452110),(1213,138550948626493),(1214,1035930179346415677),(1215,1080977167783157775),(1216,126457662562382),(1217,252227969559552014),(1218,842269899086766219),(1219,932347939015483531),(1221,1035930179346415643),(1225,3481969),(1226,1135030266030686301),(1227,1080987070167130256),(1228,3383659),(1229,777502516148493539412450148399),(1230,1441182670238515217),(1233,136353267212366),(1234,34156139382775536758947882),(1235,833263249520951440),(1238,837770697506103411),(1239,8855274904080005603375),(1241,11142315338119445266446),(1242,2213825487468602064910),(1243,1878069771875614780),(1244,8633913992245169733770),(1246,76171514199764863649734771),(1248,4611951757196500664346),(1250,109411771653779054783848495),(1251,3416427),(1252,1085491220020134095),(1253,7464550728467797728579036809797680),(1254,131953073455153),(1255,131951059410991),(1256,14020088508102268911676),(1260,34155991763778153507840032),(1263,8117414163180929843339),(1264,131953543487632),(1265,132502896591017),(1274,136903694032953),(1275,16643465246),(1279,13577312604388663763017),(1281,810745251450986526),(1283,3394610777814538125343),(1284,18136064199188913963876366),(1288,8855450584058294812829),(1289,8892168412026620747834),(1291,1121528813870252208),(1292,1794162),(1293,1925234),(1295,3579064711049474465818),(1296,29319698112917294823981070),(1297,4612172457219889520669),(1298,1288061931168718877),(1300,114363102093451),(1301,67706782684925203500368012),(1302,29319845736440270149648410),(1303,3579078226248215167005),(1304,1441184319908610073),(1305,184170345390094),(1306,1441220604195110944),(1308,14905419600110645796898),(1310,132506655146153),(1312,1532018),(1315,37782916796576828322414617),(1317,2072690),(1320,9187559533578030284881),(1322,1053921485226065969),(1323,34156139369260888311283782),(1324,1035946675645563080),(1328,136904298954960),(1331,130307229155533),(1334,136904701657257),(1338,1121530463808970968),(1340,896344759624742151614636867626),(1341,94904624852840169098043423),(1342,136904298856608),(1344,896344759624742092240539213854),(1345,12550791339),(1346,1035946675645587662),(1348,12765561280206010277919),(1349,9187514500330804592840),(1353,1121528814205984976),(1355,66498742345067554189582476),(1365,24181431311140196295327761),(1367,34155069322960336895287313),(1370,4612208486017445355549),(1371,2213875027614258954266),(1373,1441214007192444960),(1375,11745214602),(1379,270246766115545114),(1381,34156139369251542462447686),(1382,127008761307302),(1386,1445724207648178236),(1387,13577366650333239771216),(1388,4612203982417885093917),(1389,136903694680181),(1391,9335174030110903509197),(1392,139104932790453),(1395,3579082725447983947802),(1396,11031603344631304355874),(1400,72543814313632103021019278),(1404,14020088509751939129436),(1405,91281500277194528016162858),(1407,132506655146185),(1408,136904701657289),(1410,936862535705018507),(1419,11806479189566281744401),(1421,1441220604195176480),(1425,136904701575337),(1427,1121528813870399654),(1429,1121517817747382456),(1430,136904298832075),(1432,113259361722383),(1433,13577312602188029493265),(1436,1080966175620202523),(1438,837768498281513018),(1442,98967590600734),(1448,9298172442926029996188),(1452,12322906976431257542726),(1453,12322906976431257542670),(1454,12986944725439192760337),(1455,1053962164874338334),(1456,2957607),(1459,7600409869928817229838),(1460,96216999387166),(1462,1085466478122491934),(1463,9187577558970179903655),(1465,1008923428546789520),(1467,113809185431582),(1468,12987016787981905813536),(1469,72845455256518530608226440),(1471,1085466478122246174),(1473,1139547611097038878),(1474,136905372663977),(1478,9335174027362191507637),(1479,15435980830),(1480,1121528812594897041),(1482,1135026959375114270),(1483,119860392050843),(1484,1013423729169260689),(1491,1049465171511754958),(1492,96768768655499),(1496,1085491219280551951),(1497,15771516958),(1498,15771574302),(1501,9298280541963685331113),(1503,12987016787981637378080),(1510,8744810635517526139046),(1511,138553901154425),(1512,136354878570574),(1514,11843372707404541820988),(1515,309519165923789313519502458912),(1518,30789479948305),(1522,113811198697502),(1525,927838292006977680),(1527,62871780364736984255660168),(1529,124806650757288),(1534,1085463728873414798),(1535,842272647530389643),(1537,136355549855841),(1538,10403045406),(1544,7651278878),(1549,927840490828922958),(1552,8265123242997524987979),(1553,32342160285471893740584991),(1556,1008905284121591904),(1559,225322920576877649162462814222),(1560,810742502202146832),(1561,1035926881885814886),(1566,12322780866295170981919),(1568,1621361843598065703),(1570,2914801762269296590879),(1571,12322861933837510909966),(1575,76171477058537498595442720),(1576,837770697841623155),(1578,91284746525813397331984424),(1579,111234162421339913628229664),(1582,5276039047450007519264),(1584,106390084321065885076029457),(1586,4169432579003828666385),(1587,1085497267669303441),(1589,96768432914478),(1591,1657386792259280913),(1596,2213875024314985824270),(1598,37782510941179011878092831),(1600,1288072926284996625),(1613,11585037196439035723823),(1614,127008761045097),(1615,127005942481071),(1616,1860036677842763807),(1617,1445705512124678175),(1618,3357577669831595130911),(1622,86441553765684210439553055),(1628,127558852329543),(1629,1734183115005916078094),(1630,1771099121151472033809),(1632,96768164479022),(1636,14020088509750865256508),(1639,127007486197905),(1640,1121528813870096557),(1647,1022608598670017849016742961166),(1649,1288072927291637791),(1650,96218610016398),(1655,2914855805465093472273),(1656,1507466),(1657,15436169331),(1660,126458870521952),(1661,34156139337732942140399648),(1664,34155991763780352463994912),(1670,309517351944682983435171766286),(1671,8043708243427744768027),(1674,1121528813870317752),(1675,136349106462736),(1678,32342123247850964247633937),(1679,9150639005139001606187),(1681,4612231007314721079328),(1685,16644923422),(1686,851283145185796126),(1689,16644882462),(1691,539769061058762446553242501160),(1692,9298212975316300472413),(1696,9335174030110903369933),(1700,1711436585662906397),(1701,8855491099955487432747),(1702,927843781712404495),(1703,128658296430698),(1707,981883686357368922),(1709,9298275991627162722397),(1710,9298239962829606887517),(1712,9298240005716868702286),(1713,940910601039015841510602686524),(1714,264946977058585738679398121486),(1715,9298140900131283918875),(1718,86446239720610822038487071),(1720,15503843466),(1721,8117553796212875042955),(1723,708167596529302821601418797088),(1724,708174246064032542235635736590),(1726,9298212957725321977899),(1727,136355548913776),(1728,131956831314032),(1733,138553901154419),(1735,86446239810705904330080287),(1737,72846414748459278496555184),(1739,12322888955985366671374),(1744,127008761061545),(1748,136354878668890),(1759,1085463728873414795),(1762,4612231007314788180000),(1766,1657386792527921199),(1768,38884381549102805915778324874065657998),(1771,8634116679520659046607),(1774,1117024664487215242),(1782,1080980472493310064),(1783,127005002678318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19626284c70ac1 0x17cc023c1bd008d 0xe4c232849a80db 0x2662bb8574811f) (w 0x3b6047826b0c36 0x1c0c16f40f184ea 0xade0c5801084eb 0x9d6343843b04e9)) (q (w 0x22a20e1c3910385 0x1d0c42082c38536 0x12dc57f813885ab 0xd7468f872285bf) (w 0x1e4462780c30afe 0x25ec172c5b91132 0x1b402382f705be 0x91c28042df88a2))) (q (q (w 0xbf406180b50242 0x21d43f088610f22 0x2262090c5b91346 0x1e441cf81391202) (w 0x35fc09088611116 0xb7c17b85b91346 0x11c228806d096e 0x1b425b8afe8243)) (q (w 0xb7e12380108273 0x222c44c82fd003a 0x16e46bf887510c2 0xba409c82f7096e) (w 0x1b4023812108f2 0x17a40234121844a 0xb946ad88608273 0xbdc09c897b0b72)))) (q (q (q (w 0x18418d413980da 0xec51e82470432 0x18142e88730844b 0x26d40fb85730a5a) (w 0x8940088d1f00be 0xe441d08d170e2a 0x226414d89a30936 0x89625b85e90b72)) (q (w 0x7dc2bf8c9f021d 0x2c6c51a860304d2 0x1b4c45f86210e52 0xa6c44582250dba) (w 0x43e2f485b91132 0x1a1c36880ed1635 0xe441bd8965044b 0xcac3b980190112))) (q (q (w 0x21d46b9802f0052 0x234446542e58fc2 0x15441cc87730aee 0x2411b8a390c36) (w 0x113407283fd008a 0x7e438a82e507c2 0x26d468b81f703f6 0x4468f805f19de)) (q (w 0xa6c087846506ba 0x21d43f088611132 0x28f42f485b91346 0x26e2087c2f7096e) (w 0x4e211bc979006a 0x11c0368121021e 0x43e03684b715fe 0x80413a88c903bd))))) (q (q (q (q (w 0x21844488d1f00be 0x443f0883f102e 0x12dc269818b0b72 0x2892087c10f00da) (w 0x30e0618467016a 0x1c52087c1bd021d 0x9b2090c047004a 0x16e40904139804a)) (q (w 0x11c50c810f0243 0x9409e8138821f 0x9b61b3857283bf 0x266a081c1030021) (w 0x345c0938791084a 0x4468f805f19de 0x9ec44c829b06ba 0x12dc57f83c30bd2))) (q (q (w 0xb962dc88171346 0x26d414d85e91131 0x4468f805f0402 0x205c17288910316) (w 0x11c25b85b91346 0x11c50c806d021e 0x11c50c8121037a 0x1b622a84fa808f)) (q (w 0x250c39485810bdd 0xa6c34386890cf2 0xd4c298855e821f 0x62e56a82c48243) (w 0x11c4a542e58a5a 0xfe41e5800685ef 0xc6e02388f485fb 0x3192197c0d31b51)))) (q (q (q (w 0x17c0c14353875a 0xbdc16743598402 0x2f3c17b8a4a859f 0x2862167c047059e) (w 0xbdc50d435d85ee 0xa6c69188da871b 0x107638e8432880f 0x9cc1e786db0e99)) (q (w 0x129c06482ab0f12 0x1e22064c4bd04f6 0x11ec511874d079e 0x28406488a30a5e) (w 0x212414d83770662 0x19c00040c98b76 0xbe420e86fb009a 0x642483bb0fa6))) (q (q (w 0x2e640f88035157d 0x8043a680110b3e 0x14bc0c481f7041a 0x3245e880011146) (w 0x16ec42484071a46 0xa6c2fd80fd0136 0xb3c023831b065e 0x61ae82f7071a)) (q (w 0x201ac0b501f1 0x269c68a4001837a 0x2a4c2a3826705a2 0x1c62023c08d142e) (w 0x218c42087571ace 0x28d4640873e8137 0xfea05ac8bf11d6 0x210c2b180e90536)))))) (q (q (q (q (q (w 0x32601688cb1012 0x22fc05a8a351009 0x106c04d80c90dba 0x2dcc1ad873503ee) (w 0x11c1c8847507a2 0x11e00084ff0bce 0x151c24482670821 0x2d60468a93043a)) (q (w 0x2e1405e80910911 0x95420681050fe6 0x10ac68a8a7504d2 0x2d423a83fd06ca) (w 0x11e02380010bce 0x2d6133807f01c9 0x2cc454b82a903c1 0x33441098011025a))) (q (q (w 0x7dc0bf8b8d08e2 0x35042a5836906da 0x2c0405a82e706b6 0x4593815d09fe) (w 0x2d602384b70bf2 0x23410e84950911 0x10ac03f40bd89fe 0x67a03fc0bd07fa)) (q (w 0x2f64ca897b1282 0x326420805f025d 0x11c05a807f0bf1 0xd4400640478002) (w 0x26544bd8086801b 0x94c03580f30d12 0x16a431285dd04d2 0x100c05e801080d7)))) (q (q (q (w 0x1ac3f98489152e 0xdcc11f808d025a 0x2a4c2968a1703ee 0x292c50d87d705ce) (w 0x26c006841b09fe 0x4525800d0836 0x35dc640802c80d7 0x1a1c34788ab1246)) (q (w 0x7dc04082c90022 0x292c68a8269062a 0x4023806b0722 0x20140eb8810805b) (w 0x7dc51a873f100e 0x39436e835b117e 0x106c189809b1196 0xe445b982b1005a))) (q (q (w 0x11c50d8a4b00d6 0x10f4244402d8002 0x4023808d043a 0x10ac3c7406b805a) (w 0x11c016806b07fa 0x2594191402d8002 0x1ae0c08078808f 0x1e63af84e718a1)) (q (w 0x42ef804f0b5a 0x2b840b68186809f 0x34c222804d0103 0x1cfc3a287430662) (w 0x1a441a989cd14aa 0x4279804f04d2 0x2cc44c1404f80d6 0x9a448b8011139a))))) (q (q (q (q (w 0xac402785e3096e 0x401683eb0bce 0x1fc40c08a20809f 0x19143868c6e80d7) (w 0x1ac418874710ba 0xfac00889cd1662 0x1ac5b7811480d7 0xb427985d30bb2)) (q (w 0x1ae027841b0002 0x4436e8b310c89 0x12dc15889171196 0x13c20d806b0bce) (w 0x602027c02d07d6 0x314403982690d22 0x5b45f581f713c2 0x2134127889280d7))) (q (q (w 0x1c0c053896e810f 0x71c0438565050e 0xb41f58011139a 0xb41f5806b0137) (w 0x11ea035c4f3009e 0x1d1c431885d0536 0x2d640488310ac6 0x1ae016804f00d6)) (q (w 0x2784026842718a1 0x245c5f580c103ee 0x1448a40bd82da 0x126c1af831107e6) (w 0x1b7438685ab1196 0x2cc40e38645010e 0x170400889cd0136 0xb41f580b509a6)))) (q (q (q (w 0x12dc48b40878002 0x1ac04380bd0137 0x306a027c02d009e 0x184384814b073e) (w 0x2b840b68c510102 0x25242c38a7a80d7 0x32b4198863d097e 0x20ec409888712fe)) (q (w 0x16b42ea80788103 0x10d400f81d1057a 0x6644878ab7009a 0x20141e28c1b1072) (w 0x14141c8839f0402 0x1ac0c685e70022 0xb40278ae10a0e 0x442f380810002))) (q (q (w 0x13c016871f00d6 0xaf200fc0010a0e 0x1cc6288bcd0baa 0x14142f3816d0446) (w 0x1ce2838c291012 0x1e632386f9013d 0x9bc13586870ac2 0x19142d288ab0e1a)) (q (w 0x25ac3df8201121e 0xaac0da80730022 0x141c2798ae11852 0x20c442a87c91012) (w 0x21741ca885d0ac6 0xb4000801f1062 0x1ce0b68114803f 0xe7c040c5e70101))))))) (q (q (q (q (q (q (w 0x5ec48740878e3e 0x179c41c8199031a 0x1e040c780490442 0xf1419f8267145e) (w 0xe4438f8087100a 0x174c20d85070a0a 0x12600080730022 0x9bc13580790355)) (q (w 0x16944c986870322 0x80432088ab121e 0x217415588f9072a 0x215441888430ac6) (w 0x1e64b588090f92 0x170403980110092 0x4027802d09a6 0x20438f401f803e))) (q (q (w 0x23bc65188048093 0x440248081873e 0x4591871f00d6 0x21e2f3809a80d7) (w 0x444b582010b49 0x1ac2b1885d010e 0x178c134804f005a 0x102200fc001003e)) (q (w 0x1ae55b89410322 0x13ec1ec84531459 0x9ac03582970c36 0xf143b1808104de) (w 0x80441988050f82 0x1241cf83a50752 0x4403c841b0e3e 0xb426985c100e6)))) (q (q (q (w 0x260a00fc001003e 0x134030814b09c6 0x5b4628818704d2 0xc14540498bce) (w 0x202c3dc88130ec2 0x179c184406180be 0x16b42ef826907ea 0x1acc1be82ef0ebe)) (q (w 0x41c0308cad0c82 0x17c2fd84d30b82 0x28c0cc807680c3 0x1d9442681b50402) (w 0x17c03088071aae 0x1865708b230bf6 0x9ac143861b00d9 0x6d4211841f04de))) (q (q (w 0x306c4ec83f50402 0x20cc41d87c10ec6 0x2b845918061105e 0x23ac4778d7880c3) (w 0x17c48286b7117e 0x20ec2e188ee80d7 0x16b43af82ef00d6 0x13cc2f185db04d2)) (q (w 0x179c0b8406180c2 0x44030806b8ac6 0x232a030cae10092 0x44035841b1272) (w 0x272030c06100e6 0x3dc35283dd0456 0x115403e84fb0a36 0x16402e8141027e))))) (q (q (q (q (w 0xe2118003083e 0x18202cc1a70771 0x4016804f003e 0x3a4280873a803f) (w 0xe7c44988130536 0xa6c0878336809f 0x20ec402884112de 0x13e38f804f00c3)) (q (w 0xa6c07483ef066d 0x20c4421886310ba 0x15dc3b0406b9012 0x202c2b285a10d4a) (w 0x82c164406d8f72 0x1b418880a50d7e 0xa9c3dc84d30b82 0x9dc02c406d866e))) (q (q (w 0x7dc4088c9f03de 0x13cc283856515ae 0x1340b5405982da 0x25cc25b82ef0182) (w 0x1b540368059122e 0x22fc4c9872912c2 0x126c36e86d70da6 0x201c40c881308ae)) (q (w 0xb74074850080db 0x1dd203cc84d1126 0x21e43f28a1f0006 0x34c26985c101d2) (w 0x22ac3f282748103 0x441008cad07ee 0x20626985c10102 0x15dc07b85b50a41)))) (q (q (q (w 0x23c42287c50eca 0x1a3c45589231196 0x214c14d83370d0e 0x1b603680790102) (w 0x13c0368061105d 0xb4000801f00d6 0x13e1798804803f 0x3a4008824b057d)) (q (w 0x186269883b1126 0x4400e8a1b1071 0xe7c419884101d2 0x18638f804f00c2) (w 0x12e46808c9d0021 0x68440886a515f6 0x44c3db8961054e 0x23ac4cc8729066e))) (q (q (w 0x1b4c0ad88bf12b6 0x1a8432e86dd0da2 0x115c327869b0936 0x1ee440c88051026) (w 0x134c00085c11016 0x21e4211807c80db 0x31f450f8ae70eea 0x1b426985bf01a6)) (q (w 0x82036c0010b82 0x1434182831115ae 0x23c231864f0d4e 0x264c49188cb0936) (w 0x1a1c346868f12ca 0x214c426829b066e 0x1b44038845105e 0x134c2e0806b00c2)))))) (q (q (q (q (q (w 0x4016801f1496 0x126c48e833c803f 0xe3c37c83788043 0x18f42298583138e) (w 0xcc44598a0702a6 0x15742de8d4f10ca 0x182a016c3930732 0xdc401385af0566)) (q (w 0x4410c8ce517fa 0x13402f878904a2 0x111422884590e9a 0x353c19886491556) (w 0x260401680d30b7a 0x42fd85e70bfa 0xcb4316814c805b 0x1d3400889ad0bf2))) (q (q (w 0x125c02f81f704d2 0x16f44c08a351636 0x115c39d810f009a 0x17f40698d8b0536) (w 0x3d459e402d805a 0x2e441b84061970a 0x146c4b1406b8806 0xbd43948687122a)) (q (w 0xa7431e88ab09be 0x359406880cd1b1e 0xcc403580111a9a 0x286c05888111426) (w 0x202c1c883a10e7e 0x115c402880f0f72 0x1b6525850b1032 0x1aa03ccd4d0c89)))) (q (q (q (w 0x1cfc1fe806b8432 0x286c058881103ae 0x126c36e80790022 0x115c402850b00da) (w 0x24ba036ca4b1032 0x35f40648cad09b6 0x2104446803d0022 0x1e65258a1b110a)) (q (w 0x1ac20182cd1861 0xa7c076406b8162 0x252439486d104de 0x22ac3ea88690eda) (w 0x32b44568d650c7a 0x125c035801100be 0x1f650d845701a6 0x20620182cd1835))) (q (q (w 0x26e00881990395 0xa6c03e88390102 0x31f203eca1b0162 0x1e4285807d0722) (w 0x400f802d00da 0xb400f83aa805b 0x24ac35b8d9680db 0x1aa03cc05f0c8a)) (q (w 0x1aa03ec3910742 0x28d2035c74507fa 0x214216408181be 0x28c469b4085817e) (w 0xbc420f83550d0e 0x288422284971156 0x2cc04280f912ee 0x4b404082050412))))) (q (q (q (q (w 0x1f4035806f00a6 0x2c442988070eca 0x3b43b2406b8002 0x21642287c50103) (w 0x1b7404285c31635 0x26d40fd81f902f2 0x1ac008805f0332 0x211442480a10a16)) (q (w 0x292c429829b105e 0x1b450d884b100e 0xb60168001003e 0x31f2035c5e71b15) (w 0x1ac6c0806d873e 0x1d7a042c9810bfa 0x15e418183010a6a 0x1b445df841b0006))) (q (q (w 0x192422984551942 0x21943e8839f0662 0x17042de8d811a9e 0x115c324400381a6) (w 0xc442839f0662 0x17f42de8d811a9e 0x7c04289810002 0xe00f83ab005a)) (q (w 0x20146a682010305 0xc50d40859026 0x126c26a827e813b 0x292c40c845705a6) (w 0x2014409804f1022 0x1acc473409f901e 0x22cc019864107ae 0x32843688bbf0836)))) (q (q (q (w 0x221a019c6731126 0xcc22b806d1846 0x2742019c09f1496 0x21044b7829b0e36) (w 0xcc52588391076 0xb400f809d013e 0x91428f40338006 0x1a1c3008c571636)) (q (w 0x190445587291326 0xa6c07d88d10c7a 0x1b9428c84e080db 0x2b2c386870302f2) (w 0x13dc17889ff02c6 0x15a41bf84eb0cae 0xfc4103820b06b2 0x1b204ec0cb019e))) (q (q (w 0x1b44040405d80ba 0x1f1407b8ac71156 0x17404e829b108a 0x118c1f8820b040e) (w 0xa6c010852f08ca 0x201c2e08a4b10a6 0x211438f882f109a 0x286c42588490f8a)) (q (w 0xb400180330002 0x33e450d4003803e 0x244a010c003003e 0x186c10784fb073a) (w 0x117422d8195194a 0x308c0df826b04de 0x210c42a87c9124a 0x20240ec87670536)))))))) (q (q (q (q (q (q (q (w 0x26c2ae885b0ac6 0x202452588630536 0xb642d88431062 0x32942f7820b0471) (w 0x54c31e81951292 0xa6c4598925037e 0x215452588630067 0xb442e8c211086)) (q (w 0x158c010885b19f2 0xe00f80031012 0x7e1b2843104c9 0x8605b82630475) (w 0x12dc2748b270bd2 0x17cc000802d89fe 0x17cc001405d9432 0x16417781e480db))) (q (q (w 0x1c3202cc917048e 0x4437780818c8a 0x1144227405980b2 0x13cc20b803105a6) (w 0x91c4bc82371372 0x3534008816d122e 0x17a440c8059009a 0x40368811096e)) (q (w 0x1740278813100a 0xc60018a190006 0x400185f30059 0x7dc1318332805b) (w 0xd43c6404f91ba 0xa02ecb3900b3 0x25ec338409b8bd2 0x27622882e916f2)))) (q (q (q (w 0x17c10080810ac9 0x113c02682368103 0x7dc06b82e91232 0xa6c0618ba90f1a) (w 0x1f64436896d0e12 0x27e0b6850509a6 0x28e1cf8a3306f9 0x1344bc82371ba1)) (q (w 0x105c04f809d0146 0x12dc0b6824705de 0x17204ec0010a0a 0x21b43ec845105d2) (w 0x2ce46ae805880bb 0xfb202cc86d0fb2 0xdd42aa81d502aa 0xbc22783e11bda))) (q (q (w 0x6401d80d70112 0xee20b84f0805f 0x113c01d815d1975 0x1c2406b802f015a) (w 0x7dc4e7805d00b2 0x25b46a5829b136a 0x141425b8a6d09a6 0x274008805f0002)) (q (w 0xc4016809b00da 0xe7c040402f8006 0x13cc04e8011005e 0x26c01680310006) (w 0x22ac112402f80da 0x26d40fd81f919c6 0x352c449876f0536 0xee02f87d910da))))) (q (q (q (q (w 0x2efc177841b0669 0x191435b86dd120a 0x4402f803b073e 0x1b401784b7122e) (w 0xb401880010136 0x118c2ce8116805f 0x358c3008ad71396 0x245c394899309e6)) (q (w 0xcdc00886890d1a 0x210414d801d0a5e 0x17cc25b88390bd2 0xbc3e0883b1066) (w 0x28640188003005a 0x262c01a402f8006 0xc643287d10f12 0x36fc10c802702ad))) (q (q (w 0x16f4013c74d0df6 0xd622888890222 0xee1f0842b14b1 0x3bc07582570165) (w 0x1e2202cc0d70086 0x16202ec03108ce 0x9c072806f025a 0x18ba02cc6fb0076)) (q (w 0x14c02e406d8862 0xec4428059004e 0x17f401a85bd0002 0xc01785e900da) (w 0x104c08c40278002 0xd9c13b814d1ae6 0x2e440ab8bbb1866 0x26d4174874d03ee)))) (q (q (q (w 0x66414d805d19de 0x17cc2de8d4f110a 0x17c036803b01ca 0x17f400080270022) (w 0x9e001802f0bd2 0x3941a281d3111d 0x62a01ac0d70076 0x1a943b5859d04d6)) (q (w 0xd601a83030aae 0xd202cc2791359 0x2f5c1f8878908a2 0x221414d852f1202) (w 0x1bec2f98d4f0bd2 0x219400185fd0002 0x36041cf85bd0fa2 0xbc4c08027005e))) (q (q (w 0x2ea013c0031432 0x167456b85610d4a 0x245c30084f30b36 0x17cc42d84b70d8e) (w 0x1ca441888550f92 0xcdc34689930d12 0xc2f488630536 0x9c016885d1012)) (q (w 0x23f42f9885a805f 0xbc008896b0402 0xa6c19b86871192 0xb442e85e910c6) (w 0x33e401388090006 0xe0018a19004e 0x9e2f18405174d 0x2ad4230857f0e41)))))) (q (q (q (q (q (w 0x12742a1871e805b 0x5742798cb8805f 0x1cfc0f08b330646 0x14ea01ac813135e) (w 0x204a02ec51f028a 0x201c39f881918c2 0x1cfc10180748103 0x23fc1654089900e)) (q (w 0xf2c49883f88137 0x2d44116409d84f6 0x27e26884a1074e 0x1214254850910e1) (w 0x3772051c3bb085e 0x59c00840a5827a 0x2ce0d38010815b 0x42034c1d900d1))) (q (q (w 0x76410f40b583de 0x2ee0b68010816f 0x4205ec1eb0021 0x764333406780ce) (w 0x30e4c380108183 0x42064c1d902dd 0x2db400840cb957e 0x3465d48010819f)) (q (w 0x184a06bcbe50021 0x2fbc00840e983b2 0x3ce48b801081d7 0x4207cc1e70021) (w 0x156c00840fd93c6 0x41e0e48010820b 0x42088c53f0021 0xc940084113865a)))) (q (q (q (w 0x4661568010822f 0x4206cc0d90021 0x11bc008412f89ca 0x4fe2398010827b) (w 0x420a0c1d90ff9 0x2da40084145930a 0x54e0b48010829b 0x420aaca030021)) (q (w 0x31c00841638f4e 0x59e2678010818f 0x6da0b4c5f10021 0x2a0c008416b83b2) (w 0x5be328801082db 0x420b8c2150021 0x764071417b84b2 0xf601e801081c7))) (q (q (w 0x420acc1590021 0x254008417f830e 0x1ce0398010812b 0x42043c0870021) (w 0x1f400840498092 0x61e2bd801080fb 0x4202cc0590021 0x6cc008418d97d6)) (q (w 0x63e050827a8023 0x1d32016cad90059 0x14d40724191879a 0xf220cfc8ff04ce) (w 0x3e42b941a1824e 0x3e62a383b10682 0x248c34387270465 0x3920d3c67d0cf2))))) (q (q (q (q (w 0xee133862f0076 0x12a20d9c04d0135 0xc3cd41b781ce 0x7160e287a2838f) (w 0x3720e4c45705b5 0xa9c0d541cb8872 0xd8c27741d18a5e 0x28640f641d385fe)) (q (w 0x2aaa0eccbd703ab 0x1ecc42087570ce6 0x22a0f2c7b31ace 0x34ca045c3cd07ca) (w 0x300c45c41e78002 0x7be0008d2a83d7 0x7bc0f8c4b7056d 0x77c00841ef83d6))) (q (q (w 0x7ac0f780119436 0x179c0828cf283d7 0x10dc10d80ea820b 0xbb40258a97025a) (w 0x23fc0cf801905ce 0xad42f4811f00b2 0x1d3405586328097 0xc4026810702de)) (q (w 0x4ac4be878908b2 0x1ea44668c330096 0x203c3e8886510b2 0x3742f48d810b7a) (w 0xc60f58059023e 0x12e2fc80250195 0x167c3a688d31181 0x203c44288590096)))) (q (q (q (w 0xc46a78d810b7a 0x2ae50d8031820a 0x7dc0b880750e7d 0x41e0bd813c81d7) (w 0x206440480eb100d 0x1e4a075c8111026 0x3ba095c9951252 0xa43248451025a)) (q (w 0x24b2014c32b172e 0x2bc44cb83d506da 0x4ac01488a70716 0xa64298757075a) (w 0x4ae425864d0e89 0x27441ab830b0675 0x1fdc1fb86e11002 0x4ac22b80d30d5e))) (q (q (w 0x1a344a187291326 0x28d414d86870d12 0x71400d83770052 0x270428b88008053) (w 0x224c0c084570d5e 0x7140148887109a 0x218c14d8ca48053 0x71407580291086)) (q (w 0x41c0fb81cd02e2 0x28642598a4b0196 0x7ac01880ab0976 0x1f2c261800a8053) (w 0x1340c387c7129e 0x7143dd80670b3e 0xa42cf80671432 0x28d2005c0311496))))))) (q (q (q (q (q (q (w 0x12dc5664029821e 0xc40b1800a8063 0x2c008800b0176 0x41450d400b837a) (w 0xc741b081068063 0x45c1c58b2d0422 0xc4005811f08fa 0xc602c80310096)) (q (w 0x10bc47f847d036d 0xc40338cf28097 0x1a8c06d40319296 0x32c249814901ca) (w 0xc42178549000e 0x22b2055c00b03ce 0x4ec09b807180e2 0x1f1c06b87bb129e))) (q (q (w 0x19c0268a191496 0x6f401880ab01b7 0xc408e800a8063 0x259c2cf8cc08157) (w 0x183c14d818903ee 0x1eb40f88a4b0f66 0x2ec00087b10f36 0x2c29380ab0062)) (q (w 0x2362005c1bd0062 0x148c07240318002 0x9dc055c06d04ce 0x3ae07c85e70226) (w 0x4dc4a780710f8d 0x19c02680d70276 0x3ac2f985e70bfa 0x1c6005803100b2)))) (q (q (q (w 0x2c23f841506c5 0xc423f800a81af 0x15b42ec8cf081d7 0x19c075854b0762) (w 0xc400581cf01ae 0x9467940d786ee 0x1c406b85f901d7 0x24150810680e3)) (q (w 0x32a06bc00b0222 0x286c05880d701b6 0x1c6005807103ce 0x122425b82a10121) (w 0xc40ac8059164e 0x4403880bb0016 0x35c2005c1bd00e2 0x1eb42e683910282))) (q (q (w 0xebc060401185fe 0x1e8c0d681a916ee 0x1ec417f82d70022 0x1ecc5ca8dc48023) (w 0x1ec42dc81df1496 0x1c600081e70f36 0x44038848f0f45 0x6f400081e70016)) (q (w 0x115c0d382848023 0x221422b802880e3 0x36042de82011092 0x2e3c67c800b0be6) (w 0x202014c5fd0bce 0x13403186450dba 0xa60148a1a8103 0xd040408ccf00d1))))) (q (q (q (q (w 0x1e6c40484ef0136 0x179c01480110016 0x3bc4bd40818be6 0x4b401589190526) (w 0x333c243836d00d2 0x13427783411242 0x2c100809b05fe 0x17cc2f380290022)) (q (w 0xa6c0d9873a80d3 0x1a442e8893109a 0x17cc2f380290022 0x7cc3fb40698102) (w 0x1e8c3d087b30402 0x17cc04080690f5a 0x286c014800b0bce 0x17cc008804b0053))) (q (q (w 0x22a41de874c80d3 0x233444b829b14c2 0x16f4217866d110a 0x17cc03485fd0022) (w 0x286c5c780290016 0x1a4293801080d3 0x2212014c1bd0052 0x16f44884069803a)) (q (w 0xa400581cb1a9e 0x29ea040c0250e12 0x19942ac89490456 0x23bc13780b9028e) (w 0x2adc14a82971946 0x21244668c2f0ed6 0x8040cc87d110ca 0xa46c08d4f0b7a)))) (q (q (q (w 0x2e3c04085fd0016 0x292a048ca190103 0x7f40a3409b8102 0x5844d981dd0ab2) (w 0x136426e89a48173 0x1262065c2010cde 0x248c39480d78492 0x1c2c38283a9074a)) (q (w 0xaea06dc561050e 0x112406b40ef9156 0x51c07786d10e4e 0xa8c06d84f909ee) (w 0x14bc22b8591054e 0x201c1008a4b1032 0x2044409880f1012 0x442e087b91016))) (q (q (w 0x250c19d40d78016 0x1a1c37083a9074a 0xa6c1fb801b01a6 0x1c5c69c884b146a) (w 0x2a2206dc85b111a 0x13ec4b4845307b6 0x1fc407b83a90c7a 0x57c30d87750aee)) (q (w 0x19bc05c853109b2 0x21e43f2801b0196 0x22ca05cc2010332 0xa5c05c86690c86) (w 0x359c4298ab7052a 0x2e600581990402 0xa6c26486e11089 0x80436780b9003a)))))) (q (q (q (q (q (w 0x219403440b98016 0x36c0cc858f0172 0x2c1bb82010136 0xa4040809101ae) (w 0x1c614d807080d3 0x21340c08a4b1126 0x35c034885d1a96 0xa4008800b0122)) (q (w 0x292c3d940698102 0x1eb43d187ab003a 0x204034879b0f4a 0x742034c00b0052) (w 0x190c07d40818482 0x57402681e30cd2 0x12dc2558acd0596 0xa4034800b0022))) (q (q (w 0x1eea04dca4b0123 0x206404481d300c6 0x20444048a190136 0x24403480290022) (w 0x106c0e140898016 0xbfc16b81d30282 0x32e36787ca8173 0x34c6b388450039)) (q (w 0x32c0cc858f0172 0x804008837701b6 0x22404d8a190016 0x22601480690122) (w 0x2c01281810171 0x22442e87090022 0x375c305408980d2 0x23b414983910a5a)))) (q (q (q (w 0x174c02688dd0fe2 0x4e40ae84f30836 0x2b3423b82d703a6 0x1ecc5258201096e) (w 0x1e8c3d5801d0332 0x2243cd87a50f5a 0x2c014801100d2 0x440e5804a80d3)) (q (w 0x1a4008852700d2 0x442938d808113 0x28d4442409180d2 0x26e45586870b7a) (w 0x225c53083bd1ad9 0x44005842f0cda 0x17f407582010136 0x24404480690016))) (q (q (w 0x22603480110a4e 0x26dc6be40919432 0x164455d8ab70d12 0xbf42cc897b085a) (w 0x1c249853708a2 0x804008842f0a92 0x1a40448a4b0016 0x352204dc0910052)) (q (w 0x11443c687270b32 0x124c1e786790a6e 0x15243a88285000e 0x224c68e829b085e) (w 0x352c4438181109a 0x2c048809b1026 0xa403480891496 0x1a400885270022))))) (q (q (q (q (w 0x442938b8e8113 0x3102034c08900d2 0x3c26c816516c2 0x26d446e8177061a) (w 0x183c14d828107e2 0x6640348a4b0f66 0x1e6c3d687ab0402 0xa400885c10112)) (q (w 0x28d2007c1bd0016 0x1cec08781a703b6 0x233442c884908ae 0x17f4035829b0b7a) (w 0xa6008800b0be6 0xec43a6803f0df5 0x353c424847f1a3a 0x2c2fe85e90b7a))) (q (q (w 0x1a60148011001e 0x2164424819900e1 0x353c4078885119a 0xa403480eb0b7a) (w 0x182a014c0110016 0x15340468cd10a72 0x12dc5938a6d08e2 0x17a418b80170bce)) (q (w 0x13fc1bb81cf092a 0x442898028802f 0x1a650d8029801e 0x169c2ef82610105) (w 0x122a035c25d04ce 0xce402281cd1456 0x1b742a1841b00c2 0x1cfc1c5884f0046)))) (q (q (q (w 0xec401f83431452 0x201c3dd806b05ce 0x286405888091032 0x1a4014800b1496) (w 0x1d5a011c00f0022 0x253c4468d1d007e 0x1444da404590a6 0xfc19c874503ee)) (q (w 0x212c3e38d570332 0x1652028c3b105ce 0xe2a030c717007e 0x270402681f704da) (w 0xec403081991412 0xae451540718536 0x144021803f029e 0x2fc069842d0f8e))) (q (q (w 0xec4022829b00e2 0x2864058802300d6 0x2c0088a4b00d2 0x3c2898029001e) (w 0xa65c780238022 0x7fc62e40439436 0xfc1a187390716 0x20c035836b0dbe)) (q (w 0x1e840d38c9b0452 0x1ecc50c81ed0536 0x1eac0cc80291496 0x44007800b0086) (w 0x144c01187a30f36 0x18ba011c00f0022 0xddc2178485076e 0x1ec05b40298776))))))))) (q (q (q (q (q (q (q (q (w 0xb417587888087 0x2124442842f00da 0xeec02585fd0b7a 0x4400780230052) (w 0x10cc02184a08053 0x1fa443884b71b42 0x96c0098a17002e 0x44005802909fe)) (q (w 0x4e00780230776 0x10b401f86550e7d 0x1c17587bb12f6 0x28c1dd842f00d6) (w 0x292c01180111436 0x5e007800b0026 0x10cc0fb834d00c1 0x2cb424f897b085a))) (q (q (w 0x2984035800705d6 0x286c0518017085e 0xeec008800b1496 0x2e009800f0046) (w 0x122451e858b0aa5 0x4c005825b087a 0x2e00780230022 0x10bc53080070459)) (q (w 0x8c00783bb0016 0x7b2003c1bd0022 0x248c5bc800b8be6 0x16f43d483370d1e) (w 0x1eb43d187b30536 0x1c0e380030f3e 0x14aa007ca1b0bce 0xaf2008c7b1056e)))) (q (q (q (w 0x18442ea8a570a5a 0xbbc5a28c510662 0xa9427980dd0bd2 0x21c16f80731602) (w 0x1e7c2de87a90176 0x4402c87ab0f5a 0x12dc00380030f46 0x34436f4011801e)) (q (w 0x7dc2de87a90176 0x1ecc307829b07e2 0x1e7c1cf81c70022 0x3c00187ad0f46) (w 0x9bc62a4011800e 0x15dc002865907ea 0x13f4100841f0846 0x2714177853109da))) (q (q (w 0x5742f487a116b2 0x25944cc875b0cde 0x16f43d482751192 0x1734100801d0f66) (w 0x1eac1cf80110332 0x1e943cf87ad0f46 0x12dc0e380030f2a 0xa008c007001e)) (q (w 0xa6c0ec4003800e 0x1e8c3d58a4b0f66 0xc3cd879f0f5a 0x3e0088007001e) (w 0x4600384691009 0x343c0088435156d 0x1d32009c007100a 0x2a40704017879e))))) (q (q (q (q (w 0x48418184fb0072 0x189c279850f0b0a 0x51c30d85e30506 0x18dc4a489c71326) (w 0x654134826b04de 0x6fc563863d0c82 0x262c4be878902e6 0x1ea4217806f079e)) (q (w 0x3c43287d1101e 0x264c31a85e2803b 0x42435e864104d2 0x21f400d801d0e9a) (w 0x16f43d488370df6 0x10bc02c81010be6 0x8e00780071296 0xa6c3c4847b002d))) (q (q (w 0x2abc3a64017805a 0x179c43e8331003a 0x40400d8017110a 0x20dc42488cd0df6) (w 0x8c2de87a9101e 0x252c007800700b2 0x8e50c801d9b02 0xa62a480a10249)) (q (w 0x204410680530901 0x1e6c40288070e7e 0x230441c4039800e 0xcc4019403f8e86) (w 0x1d143a4874f01a6 0x37c3d540338e72 0xcc10688c1146a 0x29440f28039007e)))) (q (q (q (w 0x1c05080291496 0x8c00e800f1436 0xb6426b403383ce 0x213441d842f0052) (w 0xcc3d688870302 0x1c00781e71436 0x178a00ec023003a 0x29c27986870692)) (q (w 0xd1c386874d0aca 0x8041c883e10c8a 0x10bc5308a8500be 0x36044c087a9063e) (w 0x1c007894b0b7a 0xe8c0424023803a 0x204c402880f0e7e 0x2982019c01d000e))) (q (q (w 0x8c50c4043950a 0x178c1f38ba68047 0x169444282690a6a 0x804217801700be) (w 0x26044078849119a 0x7400385bd1b02 0xa40194017801e 0x79c011800f000e)) (q (w 0x3c00380288067 0x11601181e7002e 0x12e00383c505a9 0x23343a682c31109) (w 0x2944525804b0306 0x79c00b80330142 0x11459889cf0046 0x1e2025c007003a)))))) (q (q (q (q (q (w 0x20ec43f88930536 0x284528804b1496 0x79c00b8033000e 0x7402289cf0046) (w 0x29445988182802f 0x16f410080a10052 0x5c3d4879f0f5a 0x1c007802303ce)) (q (w 0x14440bf4017803a 0xa9462880490dbe 0x6844bd8a4b022a 0x7600b800f0176) (w 0x7dc14d860f0311 0x292c05280d10f66 0x1e6c2dc8bb50176 0x5c00087b10f5a))) (q (q (w 0x1ddc14c81428047 0xa63ca83cf13ee 0xa459883810e71 0x28641008c110f42) (w 0x1eb43cd879f0b72 0x134c00780070f62 0x8e0118001002e 0x5545a280b30169)) (q (w 0xcdc34388ab0ade 0x13402c81a1003a 0x10bc1528c5102fe 0x8c2f980170176) (w 0x11c39c4029801e 0x260c5b382ef0d0e 0x227c0fb84190592 0x1c2f98029031a)))) (q (q (q (w 0x31440bf804d04d2 0x3c011842f054a 0x1c4a014c0170176 0x14440a687bb11ee) (w 0x8c00781a1003a 0x2d9c0f48738803b 0x740c681f71306 0x3cc16f84f305de)) (q (w 0x5fc0268029096e 0x10bc1528c5104d2 0x2ec0078023000e 0x169c207401d802e) (w 0x2984057834707c6 0x1c21780a101ea 0x740118a190342 0x6bc3a24029801e))) (q (q (w 0x2a043d040339902 0x1a1c45589990066 0xe414d803f066e 0x294435081e502b6) (w 0x134c00380a10c9e 0x8c50c8a1b0b82 0xa400b801d1496 0xa62f3897a803b)) (q (w 0x15bc4558687066e 0xce003879b1a9a 0x1e045448307088d 0x15bc02f805b105e) (w 0x179c3d94039800e 0xe43d08777005a 0x250c141822b0b0e 0x4c40cb88ab0cf2))))) (q (q (q (q (w 0x80455d8ab70d0e 0xcc01481330a2a 0x1792014c1a10be6 0xfc434388ab0816) (w 0xe442f4897b1576 0x68400383c314c2 0x74100800f0046 0x204421684d68067)) (q (w 0x1c3cd8d4d100e 0x1eac656884a8073 0x2adc34381991156 0x135a01fc2011576) (w 0x1ddc3c5878300be 0xe4099803f0532 0x12dc58080330026 0x5c0d082010052))) (q (q (w 0x3c011842f003a 0x320447880348027 0x1cfc32286b70e1a 0x2cc400b879b100a) (w 0x66c2564029800e 0x1592019c42f14fa 0x1a1c38188ef13ea 0xbbc1be8d76806b)) (q (w 0xe60038b310ebe 0x1eac3a780a71071 0x259401c88fd0be6 0x294401a88ab1192) (w 0xcc09484cd1422 0x4c4e78b310052 0x8c00b8007085e 0x29e2009c00f003a)))) (q (q (q (w 0x266449980150022 0x56c1008391006a 0x286c05086a114c2 0x10bc50c864f1496) (w 0x170400b84d3000e 0x4c007801d0046 0x3144026817e8023 0xa940fb89190027)) (q (w 0x224c20a80d10536 0x28642f483d30e12 0x4405d87ad1026 0x135a00ec0170046) (w 0x45444382a50026 0x6bc44985e71496 0x2ec00e884d0302 0x204c0078023002e))) (q (q (w 0x443d680071076 0x2ce41878c788027 0x204c011800f0342 0x352c003897f0f5a) (w 0x7600980110be6 0x1a5433486431901 0x17cc6a5801d0ea2 0x4400987ad1076)) (q (w 0x10bc007401d800e 0x39c09240298046 0x24c1348893021a 0x684187878d058a) (w 0x18f439489691292 0x204c65688ab0d0e 0x135c4438a1b112a 0x4c4bf883b0302))))))) (q (q (q (q (q (q (w 0x8c3d6884d000e 0x7400b800f0022 0x179c44940178052 0x1a1c00b89cf146a) (w 0x32b426b88ab110e 0xa400e884d0302 0x20ec3d6801312fe 0x3c00380111026)) (q (w 0x7542e2400f837a 0x1e6c3d887b30536 0x16e452580010f46 0x3c04e80118f62) (w 0x49c00840138002 0x632008c0010026 0x2ec00382c903ee 0x5e33f8b5c8027))) (q (q (w 0x1b7c4ef858d1bdd 0x33c1fc824d04a6 0x292c50c8095064e 0x1e8c0188bb302ce) (w 0x4c3478923002e 0x1e7c00780bb13ee 0x79c0088739000e 0x232407140138002)) (q (w 0x27dc4ce8bb50d0e 0x4439c80131662 0x4600380010f62 0x63a009c103001d) (w 0x16e400b87a31432 0x3c00981290e72 0x79c003879f0f62 0x27dc3bc868f1246)))) (q (q (q (w 0x400887770f36 0xa1450c81328027 0x16e433c8c110332 0x4c4fb87790d0e) (w 0x1ec400887770532 0x60de80010f36 0x4650c80a10979 0x120c009c50910e5)) (q (w 0x1c53083df0462 0x319a00bc42f001e 0x4a401d83e514ce 0x3c00383a70bd2) (w 0x5a00ec001085e 0x17a400e803b0782 0x76000800f000e 0x9dc43e812f0011))) (q (q (w 0x14c01384d70df6 0x68400b874d0782 0x3c2178b85000e 0xf942a68c668013) (w 0xecc57081291866 0x243c4802d110a 0x203c00e8849119a 0x2e1400389810b7a)) (q (w 0x3c0018001085e 0x3c003842f0022 0x4a004c0030002 0x6e41a783df08da) (w 0x10bc007800707c2 0x4c18f80428027 0x642009c42f000e 0x1b444283df162e))))) (q (q (q (q (w 0x22ac43e86870bce 0x21244668cad09ae 0x16f402f880f0026 0x10bc00780071302) (w 0x3c000842f0022 0x2600180070012 0x5e44b28055188d 0x1b44137826b041e)) (q (w 0xca41fb81b50dba 0x33c09e829b0936 0xf45ca807d0f42 0x142c50c8b5f0162) (w 0x15742de8a1b1496 0x1e7c3d287950f36 0x3c3ad87a9000e 0x12f2008c0090002))) (q (q (w 0x286c50c8a4b0ae2 0x16f4217800f000e 0x1ea400080110f46 0xed43d440118012) (w 0xe4c02e40138012 0x291c0ce8423083e 0x7614d84c10652 0x108c20f853d0a3d)) (q (w 0x7e44a088010dc2 0x14b40ab40238536 0x28d4302873903ee 0x1b4c45f8729162e) (w 0x9ac01180ed0dba 0x157428a801d04de 0x7614d87a50f2a 0x13040ce841f0b45)))) (q (q (q (w 0x8c35440278536 0x25c013826f04d6 0x2d7c0cc8c9b0f2e 0x2e540d3801d0f56) (w 0x1ecc14d80130f42 0x1e8c2de8a4b0a16 0x1e7c3d2879b0b82 0x443ad87a9000e)) (q (w 0x4600780010012 0x8d4134859905c9 0xa6c09485e30bb6 0xf7c00b84cb168a) (w 0x12f407a809f0f66 0x2e145c78a4b078e 0x3c0038011085e 0x2600080090f36))) (q (q (w 0x2fca008c90d0235 0x2ec02c84b702d2 0x3c27f80f302b2 0x5e04780988027) (w 0x2e141f4854d0911 0x13fc24a8adf0422 0x3ec0fa8742803b 0x9a420c82ef17ba)) (q (w 0x26f41c883cd1762 0x7c2178a611a2a 0xc00e8013000e 0x7600780010012) (w 0x8f40dc842f0019 0x240008003003a 0x17a41b74003801e 0x2cc41c881ff0bce)))))) (q (q (q (q (q (w 0x2e0c03f808d0e72 0x1c3cf879b001e 0x2c9c0ae804e801b 0xa6c3d584b70332) (w 0x2c16d401d8f66 0x2c6a005c7b30f46 0x2ec413484190486 0x298468a89bd0722)) (q (w 0x7400f800b085e 0x3c009800d0f66 0x1e7c3cd80010012 0x2d2005c0070006) (w 0x2ec0678a4b0d16 0x1e82006c43d1766 0xf343d18a190392 0x33bc39c8b7f142e))) (q (q (w 0x66452587b30536 0x2c608843d001a 0x24001879b0f3e 0x6f4000800f000e) (w 0x2001c27d0003 0x17d40004007845e 0x2e2f580008013 0x2006c2910001)) (q (w 0x2904000400f8bee 0x760d180008027 0x200fc2890001 0x30c0004023855e) (w 0xa61c18000804f 0x2016cbff0001 0x34b400040318326 0xd608c80008067)))) (q (q (q (w 0x201cc0d90001 0x104000403b8fbe 0xfe09f8000807b 0x2020c1450001) (w 0x5b40004043818e 0xe00183208003 0xea022c94b0025 0xb1a023c279015a)) (q (w 0xb40fb885f17aa 0x9dc6788001004e 0xc2013c00b110a 0x83403a402d8b3e) (w 0x9c619802d0e9a 0x353c424888508ae 0x2c00480470b7a 0xec458240278072))) (q (q (w 0x140c23882770156 0x19c0058047051e 0xee413b803a805b 0x76023801d017a) (w 0x16f4000802d0df5 0x1140de8027005b 0x10fa013ccf9001e 0x1b443db89430b06)) (q (w 0x115c5eb8b790582 0x353c42488850662 0xe400585bd1302 0xc60048027001e) (w 0x1d341f280410df5 0x1ea4424888503ae 0x2c2de89811a9e 0x9c004800f0062))))) (q (q (q (q (w 0x9e00981bd19f2 0xc607f808b0bd9 0x70201cc3e71509 0x226c542803907fe) (w 0xc643af4039885e 0xf7c53082e310e6 0x5fa01cc42f0072 0x16c420c8263070a)) (q (w 0x223c3b88a610bc6 0x23fc0e088970a1e 0x2c0238013085e 0xd401182268083) (w 0x3c02080268093 0x10544e44041808a 0x407e84430c12 0x9c1dd800f0fa6))) (q (q (w 0x12c01680128097 0xe2016c0090082 0x4c01cc00f0016 0x1060168027008a) (w 0x4a42ed856b0069 0x147425083cd07fe 0x1b420083df1516 0x11c009802d085e)) (q (w 0x34013800f0016 0xd602080450002 0x8440728b2b0951 0x52c1c4854f0ace) (w 0x97c41e8c6b0022 0xfc0a98029003e 0x11c0008035000e 0x1e0138041008a)))) (q (q (q (w 0x1b4545826301a9 0x135c026828e8023 0x10bc3d488490022 0xb42de8d4f1302) (w 0x4c000800b001e 0x2fc02280410062 0x60138009000e 0x1e00985b90085)) (q (w 0x1eac3d080750e71 0x1eb43d989670f46 0x6840d889188023 0xa4c01180490066) (w 0x7dc026803d001a 0x5fc00e8047016a 0x1c05d803b04ee 0x260c3a9400d8002))) (q (q (w 0x9c4164868d1326 0x12dc07984f3001a 0x9a400580130012 0x7405a81f7009a) (w 0x1c01d827702fe 0x1b7a006c0010176 0x17b200fc04d0b4a 0x9a400f86970342)) (q (w 0x2fc00e80b503ee 0x9dc0bf800d0056 0x405d80070076 0x9c42d28c04803f) (w 0x9a400680bf003e 0x7405a81f7009a 0x1c01d827702fe 0x1222006c0010176)))))))) (q (q (q (q (w 0x7405a800d0542 0x11c01d827702fe 0x600080070176 0xe0dd8ae90005) (w 0x337a003c1d30309 0x23bc1fa868709e6 0xc0d5400d8402 0x260c15182a702ea)) (q (w 0x1c3448c8c4500ee 0xe02f82010c8a 0x6840ae8b3102d5 0x69200ec0010076) (w 0xfcc298817d0622 0x127424d85ab0aca 0xe7c36e870d001a 0x222c43a88610c8a))) (q (q (w 0x134c100805f0b72 0x22c42f1401f9346 0x19ac33484f31246 0x9a401d815d03c2) (w 0x80402f839f001a 0x24ac0408662801b 0x241c0c540238402 0xec2cd86ed04d2)) (q (w 0x5740028c4102ee 0x37341cd83950046 0x218c322870d0b56 0x1f2442a86c710b6) (w 0x17c26985c1001a 0x166c23185fe801b 0x315c01183a5000a 0x1c3439889cb0b56)))) (q (q (w 0x1102013c6450dba 0x2be41c3857d019a 0x20bc017896f0aee 0x16ac1d28763001e) (w 0x1b3436e870d0e62 0x3584013805b00ae 0x149441c88331062 0x170426987c11082)) (q (w 0x106c56d8af88053 0x1ca4007802f12de 0x20438587051246 0x22fc19b88ef04d2) (w 0x1f0426985c10052 0x20c400085251082 0x24000800d1072 0xd8016))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1393959929221781625258362668188496309191434250),(2,36271648864107700828045351),(3,8855477611153213997171),(4,235),(5,253),(6,5050914272351854069989426608734239),(7,219),(8,623994323983093688968673493022),(9,114),(10,1860030079967690783),(11,1010265462141132823406800273433),(14,91283086872876388252360817),(15,41210814525175652147217863213714767903),(16,9298280537013534122099),(17,500916415729224516758209513113119705268238),(18,14698537099),(19,849337062040681744411147489616399914474857646090858040594423634714638),(27,96723363430807151021654046),(28,9187559539076864000115),(29,16711614630),(50,202317723639856),(54,1135044011469906035),(71,12987070831176561827872),(96,936862535235272751),(100,126455112851503),(116,1121528814004133935),(118,479138343840596640478122039811007288967193),(120,32155801483845605906637766829781402243802780155936),(133,74962256311735309334331507),(145,68009899709672679297040544),(154,1630431714076123171),(156,127008761405647),(194,9150666051479267827827),(208,136904298438801),(214,127008694198414),(222,33),(233,136904701501582),(246,1135030266030170142),(267,1012731670813146644380595273760),(285,9298280537012527595635),(326,9298276029017134923869),(363,15503917263),(368,9150666051479200718963),(373,1013428677374443677),(381,1117024664487215311),(411,1441278881935360032),(421,1080977719754350704),(459,9150593983438124531795),(487,15100780689),(495,9187514500330670375112),(582,12987016787981636993041),(594,15975961310915394265102),(603,15705333875),(614,1040455223813054579),(619,4564076983260720467581598351704078),(649,136905372786895),(667,9187577558973267247304),(673,12987070831177367224352),(698,1010265462141132823407404638240),(699,15052993577442018426905),(781,15089887040847405711394),(785,1121528813870399686),(802,238046415151118),(825,9298212975317508284491),(865,123617277192007762168791065),(887,13577366650333239574575),(893,15436169318),(906,16644128888),(907,15704604778),(916,3416445),(926,8634116677870720508108),(1063,1950084479322415121),(1081,9298280537015010918515),(1109,3383583),(1119,3547457),(1132,16643940382),(1143,1441214006924009504),(1151,1121516167875862643),(1155,15089999657227509891106),(1162,1771099121151472033806),(1164,270242368069033998),(1165,623997044287575753677314777203),(1169,3514721),(1185,3383643),(1189,16644882547),(1190,1135020366264647741),(1193,127007553347786),(1197,3547439),(1215,1080977167783157775),(1216,126457662562382),(1217,252227969559552014),(1225,3481969),(1233,136353267212366),(1255,131951059410991),(1320,9187559533578030284881),(1328,136904298954960),(1382,127008761307302),(1404,14020088509751939129436),(1407,132506655146185),(1408,136904701657289),(1427,1121528813870399654),(1453,12322906976431257542670),(1467,113809185431582),(1469,72845455256518530608226440),(1479,15435980830),(1518,30789479948305),(1561,1035926881885814886),(1566,12322780866295170981919),(1568,1621361843598065703),(1570,2914801762269296590879),(1630,1771099121151472033809),(1636,14020088509750865256508),(1661,34156139337732942140399648),(1670,309517351944682983435171766286),(1675,136349106462736),(1703,128658296430698),(1712,9298240005716868702286),(1727,136355548913776),(1728,131956831314032),(1737,72846414748459278496555184),(1766,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522499 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x221442c852f004d 0x17c6a785bd0fa2 0x170400689810402 0x3600580090002) (w 0x4006801f1295 0x15dc3b7400d8012 0x2174047886d0aea 0x1674664884c803f)) (q (w 0x7c483861b001e 0x1f6443686dd0e62 0x7ec0fc885d1126 0x9e41d86450002) (w 0xb24483826f0edd 0x7c00a8687058e 0x401386450dba 0x224c41d87d910da))) (q (q (w 0x4005800d12fe 0x3141758792801b 0x214c1bd84d70722 0x191435b800f0ce6) (w 0x7e000805f111a 0x170438b801b0005 0x13cc4398a608007 0x6e3778dcd0722)) (q (w 0x191438680030a5e 0x4217801f00be 0xc09a87c48007 0x134c25b8b01001e) (w 0x191438680650dee 0xe000820100be 0x1bb42cd89070c01 0xe546208177000a)))) (q (q (q (w 0x1bbc0118dcd0736 0x2c00140058a5e 0x6a001c009001a 0x6844a6401b885e) (w 0x22fc42783370e86 0x20e46b0801b0e1a 0x400580031082 0x3401c800d0012)) (q (w 0x2c00288988007 0x1cc444587e110ea 0x17c32285b90e1a 0x2400084d31346) (w 0xe001894b0006 0x2944002c6b716b5 0x1e340d084cd094a 0x224c007884d1a1a))) (q (q (w 0x35fc443883b0016 0x34001897f1b02 0x7b2001c0090002 0x1ecc2978cfb001e) (w 0x1eac3cf87a30016 0x400187ad0012 0x23bc134801c801b 0x1c3445f895b006e)) (q (w 0x2c3d9852f0036 0xc3d680090f56 0xc46c800d0002 0x2c9c01086228007) (w 0x2425b800b09fe 0x3b410b400d8006 0x7600b81f903f6 0x7416486c3058d))))) (q (q (q (q (w 0x22ac34386d1002e 0x1f4402f80fb0ed6 0x1b4400e401790ca 0x216200ac0150d0e) (w 0x26042de8885002e 0x21244278004802f 0xe441e6800f0e9a 0x353c2de806d07be)) (q (w 0x2604000800900be 0x4006800b002e 0x5d407840038006 0x1dca002c241054e) (w 0x218443a87e1002a 0xc2dc800b1132 0x144c140158002 0x1b4400a8c451232))) (q (q (w 0x402f80fb1156 0x226443088750fc2 0x1600580030b72 0xbbc278815d1979) (w 0x213c0ff86b7187a 0x34343c883cf0eaa 0x226444588510662 0x2400784b70b72)) (q (w 0xc000805f000a 0x252c00189a30016 0x3446c40038006 0xe0018b8f0006) (w 0x4566815d1229 0x12dc0008201000b 0x141a589ce801b 0x12dc000800d03a6)))) (q (q (q (w 0x1402681d2800b 0xc28980030012 0x106c2cc8536800b 0x216422b854315f2) (w 0x1ca44c989230036 0x14bc344868d0d1e 0x322006c87f110a 0x9a401d891b02a2)) (q (w 0x2c43f800d11de 0x23fc42480091a9e 0x16f400086fb004a 0x2dea006c0050006) (w 0x2f743a6400f877e 0x3e37d800f002b 0x6400780630029 0x9a413c82771866))) (q (q (w 0x8ea007c0010df6 0xec07480c902a2 0x23fc006800b001e 0x16f400286fb004a) (w 0x345a002c0030002 0x1c5436e848d00c6 0x42c16b86450836 0x16e46bf82e110c2)) (q (w 0x42a006c0050006 0xc002800d009a 0x3425b8184801b 0x144a580050006) (w 0x21442a18898801b 0xe5c21f400f90c2 0x254c39e832b05ce 0x213c4a18d17077e)))))) (q (q (q (w 0x3c14686dd0da2 0x12dc57f82ff0016 0x16e442882d70836 0x48c03d80c0801f) (w 0xeec0d684291b26 0xb5c09c8aff001e 0x400484b705fe 0x252c001800d000a)) (q (w 0x2ddc0084001800a 0x4e4003842f0016 0x12dc00082d705f6 0x2362002c0030012) (w 0x1400080030a26 0x4c0de8001171e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h32 h59 h75 h91 h96 h97 h107 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4033,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1191 32),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z395,Z4155,Z395,Z395⟩,(R (R Z1469 u31 31) u61 61),Z2370,Z3602⟩,⟨Z778,(R (R Z1795 u67 67) u97 97),Z2679,Z3823⟩,⟨(R u82 Z998 82),Z1985,Z2922,Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4088,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1230 u96 96),Z2240,Z3339⟩,⟨Z460,Z1510,Z2472,Z3642⟩,⟨Z795,(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨Z1048,Z2020,Z2978,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z281,Z4113,Z281,Z281⟩,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3464⟩,⟨Z619,(R u32 Z1620 32),Z2541,Z3726⟩,⟨(R u18 Z890 18),Z1881,Z2778,Z3904⟩,⟨(R u18 Z1093 18),Z2051,Z3071,Z3993⟩⟩,⟨⟨⟨Z329,Z4139,Z329,Z329⟩,(R u91 (R u75 Z1370 75) 91),Z2339,Z3524⟩,⟨Z692,(R u98 Z1735 98),(R Z2617 u55 55),Z3773⟩,⟨Z936,(R u34 Z1924 34),(R (R Z2881 u55 55) u64 64),(R Z3924 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2091 107),(R Z3121 u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1199 32),(R u98 Z2160 98),(R u125 Z3211 125)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,(R u125 Z1480 125),Z2376,Z3615⟩,⟨Z782,(R u34 Z1803 34),Z2690,Z3830⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z2932,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,(R u107 Z2250 107),Z3380⟩,⟨Z472,(R u32 Z1516 32),(R (R Z2482 u111 111) u128 128),Z3661⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1850,Z2736,Z3874⟩,⟨Z1057,Z2028,Z2995,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,(R u18 Z1306 18),Z2307,Z3489⟩,⟨Z628,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u82 Z901 82),Z1893,Z2783,Z3910⟩,⟨(R u82 Z1108 82),Z2055,(R u59 Z3079 59),Z3999⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4143,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,Z1394,Z2356,Z3542⟩,⟨Z718,(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨Z950,(R u98 Z1942 98),Z2898,(R Z3933 u76 76)⟩,⟨Z1161,Z2117,(R u127 (R u125 Z3153 125) 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1211,(R u107 Z2198 107),Z3319⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1494 u95 95),Z2435,Z3619⟩,⟨Z786,(R u34 Z1813 34),Z2697,Z3849⟩,⟨Z1025,Z2011,Z2946,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1265 91),(R u107 Z2257 107),Z3432⟩,⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z1535,(R (R Z2486 u111 111) u128 128),Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2756,Z3879⟩,⟨Z1071,Z2040,Z3007,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z308,Z4131,Z308,Z308⟩,(R u82 Z1325 82),Z2329,Z3496⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u82 Z907 82),Z1905,Z2799,Z3914⟩,⟨(R u82 Z1115 82),Z2059,(R Z3097 u64 64),Z4005⟩⟩,⟨⟨⟨Z357,Z4147,Z357,Z357⟩,(R u32 Z1412 32),Z2361,Z3559⟩,⟨Z722,Z1752,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z970,(R u98 Z1949 98),(R Z2908 u119 119),(R Z3937 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2126 34),(R u127 (R u125 Z3163 125) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4064,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1218,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3327⟩,⟨⟨(R u1 Z424 1),Z4167,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1503 32),(R (R Z2458 u47 47) u64 64),Z3635⟩,⟨Z790,(R u98 Z1828 98),Z2719,Z3855⟩,⟨Z1038,Z2016,Z2965,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4109,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1290 18),Z2276,Z3458⟩,⟨(R Z587 u11 11),(R Z1548 u96 96),Z2525,Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z2767,(R Z3897 u79 79)⟩,⟨(R u18 Z1081 18),Z2044,(R u63 (R u59 Z3019 59) 63),Z3985⟩⟩,⟨⟨⟨Z315,Z4135,Z315,Z315⟩,(R u82 Z1332 82),Z2333,Z3506⟩,⟨(R (R Z666 u73 73) u79 79),(R u34 Z1719 34),(R u59 Z2603 59),Z3762⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2804,(R Z3918 u76 76)⟩,⟨Z1129,Z2070,Z3117,Z4009⟩⟩,⟨⟨⟨Z384,Z4151,Z384,Z384⟩,(R u91 Z1429 91),Z2365,Z3589⟩,⟨(R (R Z748 u31 31) u47 47),(R u107 Z1777 107),Z2654,Z3813⟩,⟨(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),Z2912,Z3942⟩,⟨(R u32 Z1184 32),(R u34 Z2135 34),(R u125 Z3175 125),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4051,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1192,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z399,Z4156,Z399,Z399⟩,(R (R Z1470 u31 31) u61 61),Z2371,Z3604⟩,⟨Z779,Z1799,Z2680,Z3826⟩,⟨(R u82 Z999 82),Z1988,(R u59 Z2926 59),Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4091,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1232 u96 96),Z2241,Z3341⟩,⟨Z462,(R u32 Z1513 32),Z2474,Z3644⟩,⟨(R u32 Z796 32),(R u98 Z1839 98),(R u125 Z2731 125),Z3866⟩,⟨Z1051,Z2021,Z2989,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z282,Z4124,Z282,Z282⟩,(R u18 Z1302 18),(R (R Z2300 u47 47) u61 61),Z3465⟩,⟨Z621,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3729⟩,⟨(R u18 Z891 18),Z1882,Z2779,Z3906⟩,⟨(R u18 Z1094 18),Z2052,(R u59 Z3073 59),Z3994⟩⟩,⟨⟨⟨Z330,Z4140,Z330,Z330⟩,(R u91 (R u75 Z1375 75) 91),Z2341,Z3536⟩,⟨Z694,(R u98 Z1736 98),Z2623,Z3774⟩,⟨(R Z938 u27 27),(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),(R Z3928 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2093 107),(R (R Z3122 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4057,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,(R u32 Z1200 32),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,(R u125 Z1482 125),Z2378,Z3616⟩,⟨(R u32 Z783 32),(R u34 Z1810 34),Z2691,Z3831⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),(R u125 Z2943 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4099,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,(R u107 Z2252 107),Z3395⟩,⟨(R Z483 u2 2),Z1525,(R Z2483 u111 111),Z3663⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1852,(R Z2749 u119 119),Z3875⟩,⟨Z1063,Z2029,Z3001,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z293,Z4128,Z293,Z293⟩,(R u18 Z1308 18),(R u125 Z2308 125),Z3491⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨(R u82 Z902 82),Z1894,Z2793,Z3911⟩,⟨(R u82 Z1109 82),Z2056,(R u59 Z3080 59),Z4000⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4144,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,(R u32 Z1406 32),Z2357,Z3543⟩,⟨Z719,(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨(R u91 Z952 91),(R u98 Z1943 98),Z2904,(R Z3934 u76 76)⟩,⟨Z1167,(R u34 Z2119 34),(R u127 (R u125 Z3154 125) 127),Z4020⟩⟩⟩,⟨⟨⟨⟨Z150,Z4061,Z150,Z150⟩,Z1212,(R u107 (R u75 Z2200 75) 107),Z3321⟩,⟨⟨(R u1 Z414 1),Z4164,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,Z2446,Z3620⟩,⟨(R u32 Z787 32),Z1824,Z2699,Z3850⟩,⟨Z1027,Z2013,Z2948,Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1274 91),Z2261,Z3434⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1545,(R Z2487 u128 128),Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,Z2757,Z3881⟩,⟨Z1074,Z2041,Z3012,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z309,Z4132,Z309,Z309⟩,(R u82 Z1328 82),Z2330,Z3498⟩,⟨Z634,(R u34 Z1714 34),Z2594,Z3759⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z2800,Z3915⟩,⟨(R u82 Z1119 82),Z2060,Z3111,Z4006⟩⟩,⟨⟨⟨Z369,Z4148,Z369,Z369⟩,(R u32 Z1413 32),Z2362,Z3560⟩,⟨Z723,Z1753,Z2647,Z3806⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),(R Z3938 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),(R u127 (R u125 Z3164 125) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨Z194,Z4079,Z194,Z194⟩,Z1224,Z2223,Z3328⟩,⟨(R u1 Z426 1),(R u32 Z1504 32),(R (R Z2459 u47 47) u64 64),Z3637⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3856⟩,⟨Z1043,Z2017,Z2971,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z275,Z4110,Z275,Z275⟩,(R u18 Z1293 18),Z2285,Z3460⟩,⟨(R Z588 u11 11),(R Z1549 u96 96),(R Z2537 u97 97),Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2768,Z3899⟩,⟨(R u18 Z1083 18),Z2045,(R u63 (R u59 Z3023 59) 63),Z3986⟩⟩,⟨⟨⟨Z317,Z4136,Z317,Z317⟩,(R u82 Z1334 82),Z2335,Z3517⟩,⟨(R (R Z667 u73 73) u79 79),(R u34 Z1720 34),(R u59 Z2608 59),Z3763⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z2805,(R (R Z3919 u76 76) u79 79)⟩,⟨Z1132,Z2071,(R (R Z3118 u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨Z387,Z4152,Z387,Z387⟩,(R (R Z1446 u76 76) u96 96),Z2367,Z3591⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),Z1778,Z2666,Z3814⟩,⟨(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),(R u59 Z2914 59),Z3943⟩,⟨(R u32 Z1187 32),(R u98 Z2145 98),Z3177,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4053,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1196 32),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,(R (R Z1471 u31 31) u61 61),Z2374,Z3613⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),Z2681,Z3827⟩,⟨(R u82 Z1000 82),Z1991,(R u59 Z2927 59),Z3952⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4093,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1233 u96 96),Z2242,Z3357⟩,⟨Z463,(R u32 Z1514 32),Z2476,Z3651⟩,⟨(R u32 Z797 32),(R u98 Z1840 98),Z2733,Z3868⟩,⟨Z1052,Z2025,Z2992,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z283,Z4125,Z283,Z283⟩,(R u18 Z1303 18),(R Z2301 u61 61),Z3467⟩,⟨Z622,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R u18 Z894 18),Z1887,Z2781,Z3908⟩,⟨(R u82 Z1103 82),Z2053,(R u59 Z3074 59),Z3997⟩⟩,⟨⟨⟨Z336,Z4141,Z336,Z336⟩,(R u91 (R u75 Z1381 75) 91),Z2343,Z3538⟩,⟨Z695,(R u98 Z1737 98),Z2624,Z3784⟩,⟨(R Z941 u27 27),(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),(R Z3930 u76 76)⟩,⟨Z1156,(R u107 Z2102 107),(R u127 (R u125 Z3151 125) 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4058,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1202 32),(R u98 Z2163 98),Z3317⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R u125 Z1491 125),Z2379,Z3617⟩,⟨Z784,(R u34 Z1811 34),Z2693,Z3832⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R u125 Z2944 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4101,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1259 u27 27),(R u107 Z2254 107),Z3405⟩,⟨(R Z484 u2 2),Z1532,(R (R Z2484 u111 111) u128 128),Z3670⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1854,Z2753,Z3877⟩,⟨Z1064,Z2031,Z3003,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z300,Z4129,Z300,Z300⟩,(R u82 Z1319 82),(R u125 Z2319 125),Z3493⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3741⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),Z2794,Z3912⟩,⟨(R u82 Z1113 82),Z2057,(R u59 Z3081 59),Z4003⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u79 79),Z4145,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,(R u32 Z1407 32),Z2358,Z3546⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3800⟩,⟨(R u91 Z961 91),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),(R Z3935 u76 76)⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),(R u127 (R u125 Z3161 125) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4062,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1214,(R u107 (R u75 Z2205 75) 107),Z3323⟩,⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1501 32),Z2453,Z3632⟩,⟨Z788,(R u98 Z1826 98),Z2700,Z3852⟩,⟨Z1032,Z2014,(R u125 Z2955 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1286 u73 73),Z2266,Z3439⟩,⟨Z581,Z1546,Z2488,Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z2761,(R Z3895 u76 76)⟩,⟨Z1076,Z2042,Z3015,Z3981⟩⟩,⟨⟨⟨Z310,Z4133,Z310,Z310⟩,(R u82 Z1329 82),Z2331,Z3500⟩,⟨Z652,(R u34 Z1715 34),(R u59 Z2596 59),Z3760⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2801,Z3916⟩,⟨(R u82 Z1120 82),Z2063,Z3112,Z4007⟩⟩,⟨⟨⟨Z377,Z4149,Z377,Z377⟩,(R Z1418 u27 27),Z2363,Z3561⟩,⟨Z726,Z1765,Z2652,Z3808⟩,⟨(R u18 Z972 18),Z1955,(R (R Z2910 u119 119) u128 128),(R Z3939 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),(R u127 (R u125 Z3165 125) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4083,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1227,Z2235,Z3335⟩,⟨(R Z429 u11 11),Z1507,(R (R Z2460 u47 47) u64 64),Z3639⟩,⟨(R u32 Z793 32),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3857⟩,⟨Z1044,Z2018,Z2972,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z276,Z4111,Z276,Z276⟩,(R u18 Z1296 18),Z2294,Z3462⟩,⟨(R Z590 u11 11),(R Z1550 u96 96),(R Z2538 u97 97),Z3704⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z2773,Z3900⟩,⟨(R u18 Z1087 18),Z2046,(R u63 (R u59 Z3029 59) 63),Z3989⟩⟩,⟨⟨⟨Z318,Z4137,Z318,Z318⟩,Z1337,Z2337,Z3519⟩,⟨(R (R Z670 u73 73) u79 79),(R u34 Z1723 34),(R u59 Z2609 59),Z3764⟩,⟨Z917,(R u34 Z1918 34),Z2859,(R Z3921 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2083,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨Z388,Z4153,Z388,Z388⟩,Z1447,Z2368,Z3595⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u107 Z1780 107),Z2671,Z3816⟩,⟨(R u18 Z985 18),(R (R Z1983 u47 47) u55 55),(R u59 Z2915 59),Z3945⟩,⟨Z1189,(R u98 Z2148 98),Z3197,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1197 32),(R u98 Z2158 98),(R u125 Z3209 125)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,(R (R Z1473 u31 31) u61 61),Z2375,Z3614⟩,⟨Z781,(R u34 Z1802 34),Z2682,Z3829⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),(R u59 Z2928 59),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4095,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1234 u96 96),(R Z2247 u43 43),Z3378⟩,⟨Z471,(R u32 Z1515 32),Z2479,Z3654⟩,⟨Z818,(R u98 Z1841 98),(R u125 Z2735 125),Z3873⟩,⟨Z1053,Z2026,Z2994,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z625,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z2782,Z3909⟩,⟨(R u82 Z1107 82),Z2054,(R u59 Z3075 59),Z3998⟩⟩,⟨⟨⟨Z342,Z4142,Z342,Z342⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2345,Z3540⟩,⟨Z697,(R u98 Z1739 98),Z2630,Z3793⟩,⟨(R u91 Z948 91),(R u98 Z1937 98),Z2897,(R Z3931 u76 76)⟩,⟨Z1158,(R (R Z2115 u73 73) u97 97),(R u127 (R u125 Z3152 125) 127),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1205,Z2166,Z3318⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,(R u125 Z1492 125),Z2380,Z3618⟩,⟨(R u32 Z785 32),(R u34 Z1812 34),Z2696,Z3848⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),(R u125 Z2945 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u91 Z1262 91),(R u107 Z2255 107),Z3417⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z1534,(R (R Z2485 u111 111) u128 128),Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2755,Z3878⟩,⟨Z1065,Z2039,Z3004,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z305,Z4130,Z305,Z305⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3495⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),Z2795,Z3913⟩,⟨(R u82 Z1114 82),Z2058,Z3091,Z4004⟩⟩,⟨⟨⟨Z353,Z4146,Z353,Z353⟩,(R u32 Z1411 32),Z2359,Z3553⟩,⟨Z721,Z1746,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨(R Z966 u67 67),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R Z3936 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z4063,(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,Z1215,(R u107 (R u75 Z2211 75) 107),Z3325⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1502 32),(R (R Z2456 u47 47) u64 64),Z3633⟩,⟨(R u32 Z789 32),(R u98 Z1827 98),Z2710,Z3854⟩,⟨Z1037,Z2015,(R Z2962 u123 123),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z244,Z4108,Z244,Z244⟩,Z1288,(R Z2275 u76 76),Z3452⟩,⟨Z585,(R Z1547 u96 96),Z2512,Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z2762,Z3896⟩,⟨(R u18 Z1077 18),Z2043,Z3016,Z3982⟩⟩,⟨⟨⟨Z314,Z4134,Z314,Z314⟩,(R u82 Z1331 82),Z2332,Z3505⟩,⟨Z653,(R u34 Z1716 34),(R u59 Z2602 59),Z3761⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z2802,Z3917⟩,⟨Z1126,Z2064,Z3113,Z4008⟩⟩,⟨⟨⟨Z378,Z4150,Z378,Z378⟩,(R u91 Z1424 91),Z2364,Z3582⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R Z1770 u43 43),Z2653,Z3809⟩,⟨(R u18 Z974 18),Z1958,(R Z2911 u128 128),(R Z3940 u79 79)⟩,⟨Z1182,(R u34 Z2132 34),(R u127 (R u125 Z3166 125) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4085,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1229 u96 96),Z2236,Z3337⟩,⟨Z459,Z1509,(R Z2461 u64 64),Z3641⟩,⟨(R u32 Z794 32),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z1046,Z2019,Z2977,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z277,Z4112,Z277,Z277⟩,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3463⟩,⟨Z618,(R u32 Z1617 32),(R Z2539 u97 97),Z3706⟩,⟨(R u18 Z886 18),Z1880,Z2776,Z3902⟩,⟨(R u18 Z1088 18),Z2047,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z3991⟩⟩,⟨⟨⟨Z320,Z4138,Z320,Z320⟩,(R u91 Z1369 91),Z2338,Z3521⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),(R u59 Z2614 59),Z3767⟩,⟨Z924,(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64),(R Z3922 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2088 u43 43),(R (R Z3120 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨Z389,Z4154,Z389,Z389⟩,Z1455,Z2369,Z3596⟩,⟨Z777,(R u107 Z1789 107),Z2678,Z3817⟩,⟨(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),(R u59 Z2916 59),Z3947⟩,⟨(R u32 Z1190 32),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
