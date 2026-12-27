import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136351119769646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 129206509461643) (lf 66528306077753)) (node (node (lf 936836693155217544) (lf 123159127523406) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416622125) (lf 5973385299) (lf 3473719)) (node (lf 119309428007061) (lf 12282388631) (lf 68725987057741) (lf 3252619)) (node (lf 35736342749213) (lf 106115288670369) (lf 130307900334251) (lf 126454307012636))) (node (node (node (lf 581639) (lf 12214829110) (lf 581639) (lf 581639)) (lf 7046766631) (lf 1504246261309063238) (lf 8389501021)) (node (node (lf 14161207443) (lf 14362312790) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 1761367) (lf 3162439)) (node (lf 102815008792731) (lf 136902151184567) (lf 123709890961617) (lf 10939924496)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 1974385) (lf 123155906297886))) (node (node (node (lf 352267) (lf 13087801408) (lf 352267) (lf 352267)) (lf 129204361732267) (lf 62128917192777) (lf 3547567)) (node (node (lf 47830836387863) (lf 1015909) (lf 47830836387863) (lf 47830836387863)) (lf 133603213615283) (lf 53332287348761) (lf 3490135)) (node (lf 33537051025429) (lf 103916399648923) (lf 958565) (lf 9664692240)) (node (lf 123705863938193) (lf 118211393167559) (lf 7718199347) (lf 1335363))) (node (node (node (lf 2080514059) (lf 15033983072) (lf 2080514059) (lf 2080514059)) (lf 12684992683) (lf 132505178546321) (lf 3326245)) (node (node (lf 118208171532435) (lf 16644014200) (lf 118208171532435) (lf 118208171532435)) (lf 12685058227) (lf 123709622395033) (lf 3457383)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 62129454243913) (lf 131951596797976)) (node (lf 1466531) (lf 15638012103) (lf 134706483601589) (lf 1015843)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 6241787981) (lf 1693419987324829752)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 7852466261) (lf 3375425)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 15101305037) (lf 3473785)) (node (lf 53328528793625) (lf 106115489988768) (lf 129758144512170) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 113262180548666) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 13960339654) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 1540278906820018198) (lf 3359055)) (node (lf 102814874558603) (lf 106115288604825) (lf 123709823778976) (lf 105562780467216)) (node (lf 106113677910173) (lf 1679561) (lf 1657386792527724592) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 15369502784) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 114912858316945) (lf 3244315)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3408225)) (node (lf 103914654638235) (lf 103366643826842) (lf 2007269) (lf 95667712540696)) (node (lf 123708011454617) (lf 118211393151111) (lf 16309313747) (lf 14362632278))) (node (node (node (lf 5301985297) (lf 15436636262) (lf 5301985297) (lf 5301985297)) (lf 11879686285) (lf 8855446076609772716176) (lf 3162411)) (node (lf 7896026205551489900690) (lf 12416622741) (lf 9150562459341049888920) (lf 3342697)) (node (lf 2080595991) (lf 106115557138589) (lf 108807751488355205353373736) (lf 86871887822876)) (node (lf 1384611) (lf 14027399305) (lf 2040051) (lf 105564793733166)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 15906480331) (lf 1024059)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 14564368595) (lf 3506497)) (node (lf 1269787) (lf 66524279136297) (lf 123709890928797) (lf 3187075)) (node (lf 18143888220177) (lf 614467) (lf 68727060930637) (lf 95668115193886))) (node (node (node (lf 84122371432583) (lf 15369453626) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 62127843434573) (lf 3260675)) (node (node (lf 99516339626131) (lf 15436914790) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 14430134423) (lf 3539279)) (node (lf 10671579283) (lf 9150449853405433594024) (lf 106994141370980030466244642) (lf 117657408552976)) (node (lf 123705863954585) (lf 1876173) (lf 132507057660081) (lf 10604216350))) (node (node (node (lf 24740957921293) (lf 133053792796736) (lf 24740957921293) (lf 24740957921293)) (lf 8633859947400709554314) (lf 132506252353743) (lf 3440927)) (node (node (lf 87421443301523) (lf 133056611369066) (lf 87421443301523) (lf 87421443301523)) (lf 3825639475) (lf 123709622509769) (lf 3514795)) (node (lf 103914386186381) (lf 35738222026781) (lf 1612345848116297766) (lf 10201096216)) (node (lf 8265006124671624773776) (lf 1646665) (lf 1099011914909499570) (lf 15436374118))) (node (node (node (lf 5301854215) (lf 16107724912) (lf 5301854215) (lf 5301854215)) (lf 1433647) (lf 14430150867) (lf 3457327)) (node (lf 1253401) (lf 9002857885867424759956) (lf 14161633435) (lf 3441009)) (node (lf 87971601793174) (lf 1581121) (lf 136905372803241) (lf 102265050841116)) (node (lf 1482921) (lf 1663051) (lf 1990887) (lf 117659421818926)))) (node (node (node (node (lf 73735) (lf 128655075131446) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 14027432077) (lf 1702428836518248506)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 16443449557) (lf 3227973)) (node (lf 32437673615371) (lf 66524816023577) (lf 1585320401323098192) (lf 3383707)) (node (lf 53328528777233) (lf 1663171) (lf 132507057873069) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3350935)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 53332287348821) (lf 3342675)) (node (lf 12550627475) (lf 4094124059) (lf 1876069) (lf 128652524994576)) (node (lf 88521223381137) (lf 47834058006599) (lf 132506722107568) (lf 12215148598))) (node (node (node (lf 112710479126669) (lf 13826023502) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 123709085556881) (lf 3178789)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 4094074901) (lf 136904298930389) (lf 3309923)) (node (lf 121506572181645) (lf 68723839311925) (lf 15504007335) (lf 123155503644696)) (node (lf 417827) (lf 7047159881) (lf 68727597867093) (lf 16241279011))) (node (node (node (lf 114908697043081) (lf 16644595832) (lf 114908697043081) (lf 114908697043081)) (lf 11812593834) (lf 14430134419) (lf 3309875)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 14094516378) (lf 3539313)) (node (lf 10671571094) (lf 1441187618644951072) (lf 7315742819) (lf 113260167282716)) (node (lf 1876149) (lf 15772262603) (lf 1892535) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 11677958190) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 15772246155) (lf 1693419988130267224)) (node (node (lf 936845489248239752) (lf 15369617486) (lf 936845489248239752) (lf 936845489248239752)) (lf 62125695688749) (lf 6241820755) (lf 3506487)) (node (lf 119309428007049) (lf 828762948696850582) (lf 53332555702301) (lf 3375481)) (node (lf 53328528793629) (lf 869298094524989600) (lf 130307900137643) (lf 128653330300956))) (node (node (node (lf 10134560903) (lf 105565599039546) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 114363102478534) (lf 8389369917)) (node (node (lf 12013756563) (lf 15369764960) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 1540279456911474758) (lf 3211591)) (node (lf 10671595675) (lf 106115288703129) (lf 123709890961569) (lf 95667175669776)) (node (lf 53330676293649) (lf 1646787) (lf 62129454063665) (lf 10604027934))) (node (node (node (lf 614411) (lf 113262583201856) (lf 614411) (lf 614411)) (lf 102815948431499) (lf 62128917192721) (lf 3490073)) (node (node (lf 47832447000599) (lf 1876092) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 66526426882121) (lf 3539287)) (node (lf 51129237069845) (lf 103916399583387) (lf 1876195) (lf 85772107743256)) (node (lf 123708011454621) (lf 127007486189767) (lf 16443662563) (lf 1597603))) (node (node (node (lf 2080514055) (lf 1876035) (lf 2080514055) (lf 2080514055)) (lf 11611234445) (lf 132506252353681) (lf 3211559)) (node (lf 100615985488007) (lf 12148170901) (lf 136904298930329) (lf 3506535)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 66527500755017) (lf 133051108442136)) (node (lf 1859747) (lf 13490512009) (lf 1117027414004498644) (lf 1335420)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 7315628109) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 133054732320846) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 7852499029) (lf 3408193)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 15101304989) (lf 3506553)) (node (lf 35736342749201) (lf 106115221553312) (lf 129758144315562) (lf 10469998620))) (node (node (node (lf 13355901063) (lf 117660227125306) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 13893189830) (lf 3187075)) (node (node (lf 29139004497941) (lf 133055940280416) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 119311441748119) (lf 3440975)) (node (lf 10537361547) (lf 136902151184553) (lf 123709555343520) (lf 9664225296)) (node (lf 123705863954589) (lf 1745097) (lf 1657386792259289136) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 126456722931776) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 123709085573321) (lf 3391773)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3440993)) (node (lf 121506840682651) (lf 103366643761306) (lf 1892455) (lf 100065759117336)) (node (lf 123708011454609) (lf 127007486173319) (lf 16309313715) (lf 15033720928))) (node (node (node (lf 3154370571) (lf 15704342595) (lf 3154370571) (lf 3154370571)) (lf 15906250925) (lf 1728595) (lf 3309867)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 14832787659) (lf 3244397)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 136905372803303) (lf 10940022812)) (node (lf 1417379) (lf 15638143177) (lf 2040039) (lf 11677491246)))) (node (node (node (node (lf 1597587) (lf 12214640694) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 13758980237) (lf 942187)) (node (node (lf 3422773267) (lf 14362124374) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 14832804051) (lf 3522881)) (node (lf 17044376608787) (lf 66524279136281) (lf 123709890863261) (lf 3219847)) (node (lf 35736342732825) (lf 680003) (lf 68727060930605) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 126456320278586) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 44535523155985) (lf 3285391)) (node (node (lf 99516339658901) (lf 15704342629) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 14430036119) (lf 3162451)) (node (lf 102815008776331) (lf 9150418326558640242840) (lf 133606435250403) (lf 123154966773776)) (node (lf 106113677910161) (lf 1876181) (lf 132506990739664) (lf 11677319203))) (node (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (lf 8633913991695749628042) (lf 123709085573265) (lf 3473695)) (node (node (lf 100615582834835) (lf 136355146301546) (lf 100615582834835) (lf 100615582834835)) (lf 4094074931) (lf 123709622509721) (lf 3539297)) (node (lf 121506572230797) (lf 68723839311931) (lf 1612345848116068390) (lf 13087473688)) (node (lf 8265006124671490523280) (lf 7047028807) (lf 2007157) (lf 15704342563))) (node (node (node (lf 5301985311) (lf 16241279043) (lf 5301985311) (lf 5301985311)) (lf 1360113478899417126) (lf 16309199059) (lf 3506479)) (node (lf 84628054252200188107210772) (lf 1499191) (lf 14765670602) (lf 3457393)) (node (lf 87971601793174) (lf 1441187618913452080) (lf 132506789159081) (lf 105563585773596)) (node (lf 1876137) (lf 12175328511995280900106) (lf 1990871) (lf 123156980039726)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 15906611405) (lf 8389566573)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 14564368533) (lf 3260741)) (node (lf 10404224881745549475850) (lf 106115288719541) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 53330676293661) (lf 1728707) (lf 132507057627309) (lf 13087522846))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 53331750412305) (lf 3449251)) (node (node (lf 17044108140563) (lf 16242221170) (lf 17044108140563) (lf 17044108140563)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3359063)) (node (lf 12550627467) (lf 3959840811) (lf 827491) (lf 131951059927056)) (node (lf 106113677893785) (lf 56630687948871) (lf 1990771) (lf 12482723875))) (node (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 132505178579089) (lf 3195173)) (node (node (lf 100615582834823) (lf 16107143280) (lf 100615582834823) (lf 100615582834823)) (lf 7852236853) (lf 123709622493337) (lf 3342691)) (node (lf 121508719730837) (lf 68723839311917) (lf 15503777959) (lf 15369175064)) (node (lf 811043) (lf 7047028745) (lf 68727597867061) (lf 16241680498))) (node (node (node (lf 114910844559501) (lf 1015875) (lf 114910844559501) (lf 114910844559501)) (lf 11812593830) (lf 16309182611) (lf 3326259)) (node (lf 101715094462601) (lf 1396146674501730326) (lf 1810525) (lf 3277173)) (node (lf 1318945) (lf 106115557171377) (lf 7315742763) (lf 117658213859356)) (node (lf 1026919682631073954) (lf 13758980235) (lf 1761463) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 8634004080183119200394) (lf 1693419988130267192)) (node (node (lf 936845490254913672) (lf 126457662455886) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416622121) (lf 7852433491) (lf 3522871)) (node (lf 6789122479188201341064) (lf 1515577) (lf 68725987057693) (lf 3424633)) (node (lf 18144022437905) (lf 106115490054320) (lf 129207851638955) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 114363102478534) (lf 68727329366077)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 1540279456911474710) (lf 3162443)) (node (lf 102814874558611) (lf 136902151184565) (lf 123709823844560) (lf 100065222246416)) (node (lf 88521357631641) (lf 1679555) (lf 1657386792527921232) (lf 15369224222))) (node (node (node (lf 10403029131) (lf 117660629778496) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 123709085573325) (lf 3522841)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 66526426882073) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 1908965) (lf 86871619387416)) (node (lf 106113677861009) (lf 113812943986823) (lf 16443662547) (lf 13825761358))) (node (node (node (lf 3154370577) (lf 1876163) (lf 3154370577) (lf 3154370577)) (lf 15906218155) (lf 8265082710607389065360) (lf 3309863)) (node (lf 118208171532423) (lf 16443154611) (lf 136903761928345) (lf 3539303)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 66527500754985) (lf 136349643374616)) (node (lf 434221) (lf 14564335817) (lf 1103514964915290292) (lf 100067235512366)))) (node (node (node (node (lf 1335435) (lf 113261912113206) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 14027432139) (lf 1024115)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 6241820693) (lf 3440961)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 14832803997) (lf 3539321)) (node (lf 53328528793617) (lf 1597507) (lf 129207784521898) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 1712209) (lf 3195139)) (node (node (lf 46731190542357) (lf 136354475212896) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 14430134471) (lf 3457359)) (node (lf 12550643867) (lf 136902151184537) (lf 1013430876934635680) (lf 13087408144)) (node (lf 88521357598865) (lf 1876169) (lf 132507057856721) (lf 133051511095326))) (node (node (node (lf 13624500363) (lf 128655746220096) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 132505178595529) (lf 3522845)) (node (node (lf 47832447049751) (lf 15436054630) (lf 47832447049751) (lf 47832447049751)) (lf 8929061901273685835922) (lf 123709622509781) (lf 3473761)) (node (lf 86322065875085) (lf 102816283967642) (lf 57731273252903) (lf 102264782405656)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 16309182643) (lf 1876003))) (node (node (node (lf 5301985291) (lf 15705071722) (lf 5301985291) (lf 5301985291)) (lf 12684992653) (lf 47834460741651) (lf 3359023)) (node (lf 7896026205551489900678) (lf 12685058197) (lf 14832787611) (lf 3285391)) (node (lf 88521357615255) (lf 851282596235411612) (lf 132506789404841) (lf 95667980976156)) (node (lf 1482915) (lf 14564270217) (lf 2040023) (lf 13087653934)))) (node (node (node (node (lf 873787397950750854) (lf 15369420854) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 14832771277) (lf 942139)) (node (node (lf 5570256915) (lf 15369683030) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 14295916693) (lf 3547567)) (node (lf 17044376608779) (lf 35737953542169) (lf 1008927826794610844) (lf 3391869)) (node (lf 53328528777241) (lf 811075) (lf 110016824868412175078228012) (lf 102265185058846))) (node (node (node (lf 110510650499207) (lf 128655343566906) (lf 110510650499207) (lf 110510650499207)) (lf 12416524425) (lf 53331750412361) (lf 3293443)) (node (node (lf 117108525703317) (lf 15705350250) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3277139)) (node (lf 10671579275) (lf 1531963) (lf 8634112179769926238370) (lf 15369109520)) (node (lf 123705863954577) (lf 1026937276964864194) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 86321394720907) (lf 12885917760) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 132505178595473) (lf 3490079)) (node (node (lf 87421443301511) (lf 15704490090) (lf 87421443301511) (lf 87421443301511)) (lf 7852171315) (lf 119311441666201) (lf 3162467)) (node (lf 121508719763613) (lf 68723570860061) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 319523) (lf 7047094345) (lf 68727597867123) (lf 15704809578))) (node (node (node (lf 1187857) (lf 16241942642) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 14295916691) (lf 3522863)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 14765670554) (lf 3482023)) (node (lf 10738720922) (lf 1441187618913452064) (lf 9150634525732254580904) (lf 10469531676)) (node (lf 1482925) (lf 13893214411) (lf 1990839) (lf 11677769774)))) (node (node (node (node (lf 188423) (lf 133053121708086) (lf 188423) (lf 188423)) (lf 1384489) (lf 14832738445) (lf 8389566557)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16443482325) (lf 3293509)) (node (lf 87421711769747) (lf 106115288719529) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 35736342700049) (lf 1859779) (lf 1067481769849749676) (lf 113260301500446))) (node (node (node (lf 110512261177481) (lf 12483264570) (lf 110512261177481) (lf 110512261177481)) (lf 90068884532266470469812234) (lf 62127843434513) (lf 3482023)) (node (node (lf 47830433718291) (lf 16643981413) (lf 47830433718291) (lf 47830433718291)) (lf 102816619602099) (lf 53332287348809) (lf 3424599)) (node (lf 6862900449933387776138) (lf 3959840795) (lf 860261) (lf 133050571571216)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 7852679219) (lf 12483584058))) (node (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 132506252353737) (lf 3260709)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 7852171285) (lf 136903762026649) (lf 3359079)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 1908841) (lf 126454038577176)) (node (lf 1368227) (lf 14027399367) (lf 112434676543674628493180980) (lf 16643981347))) (node (node (node (lf 114910844690577) (lf 1597564) (lf 114910844690577) (lf 114910844690577)) (lf 11745444006) (lf 8929188018558074372242) (lf 3359031)) (node (lf 119309428007063) (lf 1396146124410372118) (lf 68725987057749) (lf 3309941)) (node (lf 18144022470681) (lf 106115557171361) (lf 7181459499) (lf 123155772080156)) (node (lf 1368103) (lf 15772278987) (lf 1117025763931635894) (lf 131953073193006))))) (node (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 6241755211) (lf 1693419988130136120)) (node (node (lf 7674638256168252833928) (lf 128656685744206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 6241853525) (lf 3350935)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 15101305045) (lf 3449251)) (node (lf 35736342749209) (lf 106115490054304) (lf 129758144512202) (lf 133051376877596))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 13960339658) (lf 14020088509751603462204)) (node (node (lf 14161436819) (lf 128657893703776) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 1540279456911376406) (lf 3342667)) (node (lf 10537361555) (lf 136901614280857) (lf 123709823844512) (lf 102264245534736)) (node (lf 88521357631633) (lf 1745091) (lf 1657386792527921200) (lf 126454441230366))) (node (node (node (lf 11476770955) (lf 123158187999296) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 132505178595533) (lf 3162395)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 133603213598867) (lf 53332287332377) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 1941733) (lf 10939990040)) (node (lf 123705863905425) (lf 127008023109831) (lf 16443662515) (lf 14362001443))) (node (node (node (lf 5301854225) (lf 15435874371) (lf 5301854225) (lf 5301854225)) (lf 12685025453) (lf 8855378520966094717072) (lf 3326247)) (node (lf 118209782210711) (lf 12685090997) (lf 9150593986187843240136) (lf 3211625)) (node (lf 1302559) (lf 103916399599773) (lf 108807456308923179341512744) (lf 10201563160)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1117027413064843444) (lf 102266258800686)))) (node (node (node (node (lf 1597579) (lf 117659958689846) (lf 1597579) (lf 1597579)) (lf 96218610196615) (lf 14832738507) (lf 1024107)) (node (node (lf 3422740499) (lf 13825441870) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 7852433429) (lf 3473729)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 14832738461) (lf 3162491)) (node (lf 53330676293663) (lf 581699) (lf 1941613) (lf 10940039198))) (node (node (node (lf 891803995751907463) (lf 12483076154) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416589993) (lf 53331750412365) (lf 3227907)) (node (node (lf 86321931657363) (lf 15033401440) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 118211661586583) (lf 3490127)) (node (lf 102815008776339) (lf 136901614182553) (lf 1859683) (lf 113259361976336)) (node (lf 106113677910169) (lf 1745101) (lf 132507057856689) (lf 136350046027806))) (node (node (node (lf 909820593553113227) (lf 131954281152576) (lf 909820593553113227) (lf 909820593553113227)) (lf 6862972516324592599178) (lf 114912858284177) (lf 3359007)) (node (node (lf 47832446984199) (lf 131957099724906) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 119311441764505) (lf 3490145)) (node (lf 103914386186389) (lf 1548349) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 8264866511433774596240) (lf 8486466154191170060422) (lf 133605898215603) (lf 1876131))) (node (node (node (lf 3154370567) (lf 16107044931) (lf 3154370567) (lf 3154370567)) (lf 15906349229) (lf 12470512450370236071954) (lf 3440943)) (node (lf 7896026205551422750854) (lf 16443220149) (lf 14832722075) (lf 3375473)) (node (lf 87971601793174) (lf 864795044384964764) (lf 136905372803273) (lf 100066027552796)) (node (lf 1417385) (lf 8560262142083443769480) (lf 2039991) (lf 113261375242286)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 15906513101) (lf 876603)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 14832836821) (lf 3178821)) (node (lf 32437673631771) (lf 66524816023605) (lf 1843297) (lf 3416479)) (node (lf 35736342732817) (lf 1630403) (lf 132507057873101) (lf 105563719991326))) (node (node (node (lf 92919001325703) (lf 131953878499386) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 62127843434569) (lf 3326211)) (node (node (lf 954862087519248530) (lf 16108003440) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827363070096) (lf 1777753) (lf 3293523)) (node (lf 12550660251) (lf 4094124083) (lf 8929260084949279064226) (lf 126453501706256)) (node (lf 123708011454623) (lf 1630279) (lf 132506990543024) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 13825065027) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 132506252353741) (lf 3522847)) (node (node (lf 100615985504407) (lf 133057014022256) (lf 100615985504407) (lf 100615985504407)) (lf 7852204085) (lf 136903762043033) (lf 3260771)) (node (lf 103914386137229) (lf 35738221977629) (lf 15504007367) (lf 117657945423896)) (node (lf 352291) (lf 5436416009) (lf 66528306159669) (lf 16107462768))) (node (node (node (lf 97316510998665) (lf 16643981379) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688294) (lf 16309215443) (lf 3277107)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 14765605018) (lf 3506545)) (node (lf 10738720918) (lf 1441187618913386528) (lf 1925227) (lf 13087506460)) (node (lf 1876141) (lf 129206509478091) (lf 1892567) (lf 15369355310)))) (node (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 3288670247) (lf 1695823) (lf 8389566525)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 14832803989) (lf 3342661)) (node (lf 87421711769739) (lf 106115288719513) (lf 1585320401054597152) (lf 86871082516496)) (node (lf 53328528744465) (lf 696397) (lf 1080994217999302828) (lf 117658348077086))) (node (node (node (lf 221195) (lf 12885450816) (lf 221195) (lf 221195)) (lf 102816082665643) (lf 62128917192781) (lf 3514795)) (node (node (lf 30238650343447) (lf 16644874360) (lf 30238650343447) (lf 30238650343447)) (lf 102816485367955) (lf 66526963769431) (lf 3473751)) (node (lf 1286173) (lf 103916399648939) (lf 893029) (lf 136349106503696)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 64329148424243) (lf 12886237248))) (node (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 123709085524113) (lf 3309861)) (node (node (lf 100615985488019) (lf 16241361010) (lf 100615985488019) (lf 100615985488019)) (lf 12416622771) (lf 136904298930377) (lf 3424615)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 66528037642343) (lf 128653061865496)) (node (lf 1400995) (lf 14564270279) (lf 136905641320661) (lf 16644333688))) (node (node (node (lf 792721505079361672) (lf 117661569302606) (lf 792721505079361672) (lf 792721505079361672)) (lf 1450033) (lf 1744981) (lf 3424567)) (node (lf 101715094446217) (lf 100617327796375) (lf 53332555767837) (lf 3342709)) (node (lf 18144022470673) (lf 106115557105825) (lf 130307900334283) (lf 15369207836)) (node (lf 30239724216359) (lf 13893197963) (lf 2039929) (lf 133052584837166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x238e14582910fd1 0x238c39182890e51 0x239621c842091c7 0x109a473c3e50769) (w 0xf7421348e9885a 0x238c2d548eb8856 0x23be38c86dc91db 0x1a24327c7190c9d)) (q (w 0x19ba479c16b11e3 0x157c45648f58e0e 0x132c3ae48f7914a 0x1a2247dc55f11f3) (w 0x132c3b048fd8e32 0x109a47fc8d91152 0x18f438449018892 0x1a4a384c6e10c0a))) (q (q (w 0x240e1bc86938c82 0x23e646588f91149 0x1a34482c7070e09 0x1bc2484c605120f) (w 0x2436382890b8e0e 0x19b226ac4d50769 0x1c1c365490f8e32 0x147c489c7051223)) (q (w 0x147a48bc607122b 0x157c3014919831e 0x247632786c69237 0x1c0a48fc7190e05) (w 0x246c2a7892191de 0x1b1432f49238abe 0x197e1d081e70d3a 0x19b2492c63d0dc1)))) (q (q (q (w 0x247c33e466d91fa 0x24a61fe84f2924f 0x239a495c3c90855 0x1c64377492d881a) (w 0x112422783b4925f 0x246c31f870a9263 0x190432b49338d82 0x1a6438086ea8caf)) (q (w 0x9f22cac3a10b2a 0x80c13946998492 0x24d621684288dd7 0x5d249bc28906f1) (w 0x1e5249cc177013a 0x5da49dc7910492 0x157c476493d81aa 0x63c0c5873291db))) (q (q (w 0x7841638014927f 0x250e0da81769283 0xbda4a2c0e702f1 0xbac2f34947861e) (w 0x169449786dc85d7 0x252614b82788dbb 0x5da4a5c2df0591 0x724293494d836e)) (q (w 0x14a4248892c929f 0x254627b84f50a4e 0x254e42a83631079 0x14aa4aac32303f5) (w 0x3640bb495789c2 0x21743e4801492b3 0x257636886ce92b7 0x1bd4356495f8d22))))) (q (q (q (q (w 0x258e156838a92c3 0x1aba4b2c45d0a55 0x18ec33f46af8da2 0x259e48e851c8c77) (w 0x25a6093812b0029 0x25ae3f1887d0029 0x1efe42087bf0029 0x1f2e3e588610029)) (q (w 0x1ef641387bd0029 0x108a4b6c44b0769 0x14244b643c7878e 0x25be135838892db) (w 0x13524aac32912a9 0x18f433844cf899e 0x19c60d7817489ab 0x4f24b8c4450769))) (q (q (w 0x524b9c00f0026 0x25d61da87cf8f9e 0x25de09881350029 0x25e61cc839b09e5) (w 0xbea33ec7190cf9 0x241c303497b924e 0x25fe33e868892fb 0x18fc341498185f6)) (q (w 0x261632a82fb1307 0x19444c3c7070d79 0x1aea4c5c4a71313 0x263e381898d8e32) (w 0xbf24c8c63b0ca1 0x524c9c6551306 0x4123dcc80b0f72 0x19d24cac31f01ae)))) (q (q (q (w 0x261c35546418c82 0xa4c1c44675894e 0x203c187889e932f 0x12fc40f4999908a) (w 0x1b1a4cdc811101e 0x1c5c38a499d931a 0x195631f86548e2b 0x22b247ec8fd0d75)) (q (w 0x267e4088847061e 0x18fe31f86cf0a39 0x1fc41af829903f5 0x99c41588950f92) (w 0x268e09981749343 0xd8446187e312a9 0x200c14981fa934b 0x19da4d3c8c30fc6))) (q (q (w 0x18ce32e82bb0c66 0x269e4d382991005 0x1f2644a87c903f5 0x7ea4d4c6970741) (w 0x19823f1c8c30fc6 0x13da31cc1e70c72 0x3440b9466187fe 0xd2a4d6c12f1357)) (q (w 0x257c1bb49af8276 0x26ce09b81789363 0x162a4dac13302f1 0x39c0bb49b78492) (w 0x26e638c86a881cf 0xf0421449bb8d8e 0x226c2b588968783 0x19fe47a867e8ad7)))))) (q (q (q (q (q (w 0x2da47ac2a70711 0x26f6176849f02b6 0x26f21e7c397079d 0x43429380998132) (w 0x53c05b49bd821e 0x5cc24d82ed0136 0xe1c06b8995137a 0x1e2a04dc31f0392)) (q (w 0x200a4cac35306a2 0x23524dec76d06ba 0x154a4dfc78306ba 0x1fb400a49c18abe) (w 0x1f1400a49c38f6a 0x91c13c47c590b2 0x8660ee8218938b 0x16dc2da83e70ae9))) (q (q (w 0x83414c827a938f 0xd7c15e83469393 0xeb41d984e69397 0xf941f585b889cf) (w 0x273e31e86f2939b 0x27463f884bf1001 0x274e130826f0b15 0x27562a384170b3d)) (q (w 0x275e0f781f50665 0xcc24ecc28706f1 0xd1a4edc1ef03ea 0x5ca4eec23b0572) (w 0xb9c1b649df823a 0x278e381860893c3 0x23222cec5470b39 0x22724f2c5f70be6)))) (q (q (q (w 0x27964f288970be2 0x279e16f82e70691 0x9e24f4c13702e9 0x1c4431449eb847e) (w 0x79c000865913db 0x27c6265860693df 0x27ce469830f1099 0x27d62f485ed1139)) (q (w 0x27d446e85f3113d 0x203c2fa889c93ef 0x17ec2f9881c93f3 0x18a400049f993f2) (w 0xf741e746298c56 0x48c0d481748c57 0x27f6015842893f7 0x18224ffc1310f95))) (q (q (w 0x109a500c2fb124e 0x1452315c42b0c56 0xd3c1ba4a038926 0x7740ef827c940b) (w 0xc341878764940f 0x1f9418787e89413 0x283609b84f49417 0xed2507c3f50855)) (q (w 0x108c2cf8a11889a 0x13dc25684710836 0xc4c30344ad89f2 0x27c618989f09427) (w 0x24aa50ac0e102f1 0x37c0bc4a1787fa 0x286e10185549433 0x14da50ec5570855))))) (q (q (q (q (w 0x1a0250fc1e30a86 0x12c2c64a218c7a 0x163c2c44a238092 0xc4c0d78758944b) (w 0x289e45682f3133e 0x12b2514c3fd0855 0xff42c6858704ca 0x12b62fb85f3143e)) (q (w 0x1822515c30f06f1 0x24bc3544a2d9226 0x18f631e868e925f 0x9e2517c02d04f5) (w 0x18f43794a318492 0x1bce05081788c7b 0x14da519c30f0f2d 0x14da51ac5eb0bd2))) (q (q (w 0x13e251bc5f50bf2 0x5ca51cc13908f2 0x25fc17c4a3b8142 0x1cca51fc375147b) (w 0x13d2520c7a100ca 0x99c13c4a438272 0x8a413c4a4584c2 0x8a4014821a948f)) (q (w 0x1b82524c27904fa 0x6bc3ab46e19442 0x288617989990626 0x10a2525c2ab00fd) (w 0x4dc1a64a4d889a 0xe641cd84f8949f 0x1ace38886b294a3 0x223a352c7110d49)))) (q (q (q (w 0x141c4b64a538baa 0x2956293852b12db 0x13e252bc4510a49 0x28141a44a5987fa) (w 0x1ff4143873a94b7 0x214a39dc2710512 0x11dc27c4a5d8626 0x29860f7836e94bf)) (q (w 0xed236fc7070dbd 0xd543b94a638a12 0x25ee4bd860486ab 0x1aa2532c4970769) (w 0x5e248fc607123e 0x7d415b4a678262 0x16dc119857494d3 0x13441da4a6b8b66))) (q (q (w 0x137c1da4a6d899a 0x298e2838a6294df 0xd32538c4c50c0d 0x1b8417d4a738572) (w 0x112c4b846e18aa6 0x2754137896e8897 0x25c6228842292df 0x1d1e3a987470029)) (q (w 0xe223a9c63b05f1 0x1a5a4eac38b05ce 0x27b61d0800113da 0x252c16482e1070d) (w 0x29d617785e69297 0x5253bc4930a4d 0x8bc19941e983d2 0xed253cc389070e))))))) (q (q (q (q (q (q (w 0xf9c1da4a7b88ba 0x29fe09a817494fb 0x2a0629584150a4d 0x2a0e1d483af09d2) (w 0x2a160ba809d1299 0xd2a543c2c50699 0x99c1c34a8986c2 0xf942934a8b8716)) (q (w 0x6d40ba4a8d8a52 0x14d62a18534951f 0xf60f9803d0769 0x147a4d8c9b10a35) (w 0x1b4437b4a918886 0x2a4e0d889ac8def 0x146a54ac3fd0845 0x25fc1bc4a978982))) (q (q (w 0x1c9254dc2f91533 0x2a7e3f28a9d80ca 0x16f4319c63303cd 0x26242524aa185aa) (w 0x103c27a4aa382d6 0x3040b54aa589f2 0x72c22c8528954f 0x17cc2fb85369553)) (q (w 0x13cc02584048a6f 0xd741ba4aab89ea 0x25f64be8374955b 0xd32557c1370691) (w 0x2ac609b84f90b0a 0x1462559c2ad0b69 0x267428f4ab59376 0xe1a55cc4a7156f)))) (q (q (q (w 0x136c1da4abb8376 0x15742dc4abd89c2 0xc641bc860904fe 0x136626c8a6e957f) (w 0xd1a22bc45714f5 0x147a172c2e505de 0x45c0b54a6f923a 0x132c48a860894f7)) (q (w 0x13044c549158abe 0x1d0a560caa70182 0x9f2561c71b02fe 0x6b40bb4a47948e) (w 0x1bde37b86ce958b 0x15862b084410b49 0x69c563c12102e9 0x2b2e09181749593))) (q (q (w 0x100c2c64acd834e 0x2b460d6816e959f 0x2b4e28f89bb0841 0xbe44c1c9830d81) (w 0xae417c4ad5894e 0x26464c882f895af 0x244428d4ad982d6 0x29bc0b549118d7a)) (q (w 0x2b6e21c85a494df 0x3344c5c98b02d5 0x2b7e1268a8695bb 0xe2a570c4cb0a35) (w 0x6cc0b74ae38556 0x2b9e21d872295cb 0x1db2114c2290431 0x8841044ae98306))))) (q (q (q (q (w 0x1b4437185550a9e 0x1ae423784a30d82 0x18dc36286870cca 0x32c06380010c6a) (w 0x1f9a063c7b30fd6 0x82609c80cb8c22 0x2aea110c9410195 0x1a7c1d0466586c6)) (q (w 0x4b4574816a8d3f 0x2ba428d4abb8222 0x1632574c4fb0a1a 0x109a575c2650a5e) (w 0x1b742a74aed88a2 0x2bbe2af84390dbb 0x14aa578c6d10d81 0x19c3c84af3838e))) (q (q (w 0x6c457bc72315eb 0x1fbc2938af9838e 0x25564aa838a95f7 0x334574891d02d5) (w 0x17d42f487e513a2 0x1fcc0c185f30fe2 0x25a43c885070eda 0x13e44bb84f30222)) (q (w 0x16924b4c7ed0f6a 0x1ff42af891b121a 0x1a4c556490d8ff2 0x282c3b689778da6) (w 0x6bc0d2851b0fd2 0x5d257ec17302f6 0x1a543424aff82f6 0x127411085d08d0b)))) (q (q (q (w 0x2bec3a442218fda 0x274426287f31603 0x82427a4b03896e 0x1ed43f680150442) (w 0x25a42bf84031006 0x10ac1db86dc8413 0x8862af8427085a 0x8843f783bb15dd)) (q (w 0x2432110c7f30ffa 0x1fa486c7fd0872 0x1d243918037038a 0x60c56082ad00ce) (w 0x1e443b6805f06de 0xc1a38137025a 0x1ed40fd81110fe2 0x24342cc80cb0fee))) (q (q (w 0x200c400858f13a2 0xde3fc87f10776 0x108426280c30ce9 0x149457d842d0e92) (w 0x1fbc1dd80370fe6 0x13d41f8858307fa 0x126424e85c709e6 0x1fe41d785d30bc2)) (q (w 0x17cc3f885f50fca 0x146201bc5e91002 0x2bf22f0c5a50dee 0x8dc1c5467581aa) (w 0xe1a486c2ad0b72 0x2bac2cf49698392 0x1fe42c787f70442 0x16341a2824e8443)))))) (q (q (q (q (q (w 0x3345374ac18b96 0x18443f38ab10f22 0x247455d4aeb8332 0x2ac43c880cd15d2) (w 0x2b042e886110fce 0x1fcc4e882210b32 0x13e427985071006 0x1f9400183af0f6a)) (q (w 0x20042f987f10bea 0x88610480370bd2 0x10e4472892f0b49 0x2b060bd8528925f) (w 0x19442d2816b085a 0x1af438c87070dde 0x13145804aef8d76 0x2bbc2534afb896e))) (q (q (w 0x7d42cf4aef819a 0x2bbc3c881370592 0x141c27a811115f6 0x1ff42af892f0fe6) (w 0xebc2c787f70f6a 0x17a440085f50fca 0x1fc43f783bb0ba2 0x2aec27a42c98be6)) (q (w 0x1c1c363865115d2 0x129c35d86bd0e32 0x2444253492f819a 0x1db43a480c3032a) (w 0x13d427d850d0cea 0x1f944978791026e 0x20043f889d10196 0x282c15683848ceb)))) (q (q (q (w 0x1b4434182f9060a 0x1e4406684a70d82 0xb0409b834103f6 0xae43f287f70f6a) (w 0x141c27a8afb0196 0x166440186750fe6 0x17443f783bb0592 0x8841f8857f07fa)) (q (w 0x17a43f88801006e 0x82400285f50be6 0x16a201bc5f10ff2 0x4b43b642098872) (w 0x29bc30881830fce 0x13ca110c111019a 0xdc1da841b0822 0x5aa01bc7f70fda))) (q (q (w 0x4dc3c842c9819a 0x71c3a4492f8fce 0x1b5438886969577 0x10dc2ec85310742) (w 0x1b8c2d2891b0a9e 0x1c6436886ef0e06 0x157c25186bb0d82 0x11cc1da44378776)) (q (w 0x1aee2af854e8d2f 0x10c435e890b0b49 0x157c1dd84370946 0x1d241588954886f) (w 0x6340c487e90e46 0x1fdc3da817b031e 0x1b2c4c384a48d7b 0x242e2cb86968d83))))) (q (q (q (q (w 0x10da4aac401084d 0x109c40187ef1606 0x1fac208841b082e 0x163c2bb87f50f66) (w 0x1ff440087f10ff2 0xc4c0e48748886f 0x1a5a574c7e51416 0x16ec3f687f7086e)) (q (w 0x17cc2f8803708d6 0x1fdc01b890b0bd2 0x23a428c40378fda 0x242e1fb8426886f) (w 0xc40404afd8896 0x2bf657e83b49603 0x13ca581c9bd0fd1 0x1462582c3f90a12))) (q (q (w 0xe82583c4a7133a 0xc643a4469d8d3a 0xc640c983749613 0x2c3648986029617) (w 0x1c8a587c1830a35 0x63c0c687e90562 0x2c4e09d84f89623 0x2ae255acab511c9)) (q (w 0xbe258ac0c10312 0x186c4914b17819a 0x1ff42af84390dba 0x25dc28d46dd8ff2) (w 0x25de06b81769247 0x2c663fc86bb0ff9 0x2c6e304890706e9 0x60c063804315a5)))) (q (q (q (w 0x1434583876d019a 0x31e1dd847f09f6 0x1af458881ef138d 0x186c4994b1d8fee) (w 0xeec0668aef094e 0x4dc06549338abe 0x2bec08889330f22 0x1f943fe850709ea)) (q (w 0x200c2f488010bea 0x1fe42f987f10fde 0x1844066892e9267 0x1ab437a86bf094e) (w 0x13d457d83f10842 0x29ac216850709e6 0x1fdc3f783bb1266 0x1fc42fa87e50ff2))) (q (q (w 0x200c2f488010be6 0x125c29546ad806e 0x141c49446f58a52 0xd22356c6ad125f) (w 0x2bbe090893386c6 0x1fbc1dd84391569 0x13d41f883fd09f6 0x1b744014ab589f2)) (q (w 0xeec2f489d11002 0x2c7e3fc85f30fe2 0x28c40186750029 0x2c7c29785d11446) (w 0x2ad43f687b50776 0x1fc42f489d10ffa 0x2ad62fa87f90be6 0x1b44385861b1235)))))))) (q (q (q (q (q (q (q (w 0x1b3e2f085190d9e 0x13ec2138803085a 0x2ad43f7892907fa 0x20043fc87fd0abe) (w 0x17a435687f313a2 0x88427a4ab58be6 0x2ac406540c7818e 0x14bc2e580c70f22)) (q (w 0x1fc42f489d10b76 0x31e2fa87e50be6 0x2c7e051809f02e5 0x5ec58e80150f22) (w 0x1341f88ad30cea 0x31c2c485870ba2 0x27442fa87ed0f6a 0x17cc3f883bb0bd2))) (q (q (w 0x44457540c78ff2 0x13e4391876d0b96 0xff422a850d0b0e 0x200c06387ef1252) (w 0x274455a8a6b085a 0xdc3fb86ad0fe6 0x1fc42fa87e50bd2 0x2c141da40c78be6)) (q (w 0x19d63fb87ed018e 0x109c3f783bb0db9 0x13cc401852f082a 0x1fc43fc83f90b0e) (w 0x103420a84f28d5b 0x1fcc4e886ad14d6 0x1fdc06383b50cea 0x20042f980370fda)))) (q (q (q (w 0xeec21040c78bd2 0x1aac49487ef0ceb 0x2ba430287050e0e 0x12742928527085a) (w 0x1ff42af85d30932 0x2be427446ad8ff2 0x10343f785290a4a 0x1ab41da8afd081e)) (q (w 0x1fc42fa87ed0fee 0x161c1f885e91002 0xdc2f980c70b86 0x2bec48f84208d5b) (w 0x1fbc29383bb15d2 0x115c2288499093a 0x1fdc3568a6b085a 0x1fc42fa87f90fda))) (q (q (w 0xfc42e985e91002 0x17cc06385c30b0e 0xeec47246ad806e 0x1b741fe87ee8dbb) (w 0x246c38287070d56 0x1462382c3f10ba6 0x48c363876d0a0a 0x88435487910e32)) (q (w 0x1fbc1dd84f50842 0x127440183fd07e2 0x29ac216840d076a 0x1fcc4e887050ffa) (w 0x31c2e185870d5a 0x1fe401b87ed0fee 0x20043f885f50fca 0x31e2f885f30bd2))))) (q (q (q (q (w 0x2bd2110c30d06f1 0xe7450f45c3826e 0x14d60f185348d53 0x17922f1c5490bc5) (w 0x78416545e58a92 0x93e0ef824e8597 0x11f2128c1df04a1 0x77410d447d8736)) (q (w 0xb360f082cc8437 0xbaa1e6c3970799 0x15242f342eb8a92 0x94e0ef82528bcf) (w 0x24b2202c3990809 0x151c2cf46ad8732 0x15d62a285748b3f 0x28da382c1e31469))) (q (q (w 0x127453a470783c6 0x14de0f185368e33 0x17722b3c53d0acd 0xe441f945dd8a82) (w 0x75e0eb823c87e7 0xaea11ec53d0ad1 0xe4c23742bb83b2 0x7560ea820a88df)) (q (w 0xef2105c38f077d 0x76c29843bd871e 0x14c6510889e877f 0x252a2b4ca071491) (w 0x294425647b583c2 0x15062a08aa0895b 0x231ac6350001 0x18b400046378c6e)))) (q (q (q (w 0x18be31780008c5b 0x79a000c6310001 0x196c0f346318cb2 0x79e32e81e68cb3) (w 0x18621d0c69b0741 0x1c5c32546198e1e 0x190e36886428c97 0x1932322c6950c89)) (q (w 0x1c4436a464d8d2a 0x197638886a08cb7 0x19a2323c7110c8d 0x1c4430c46698e22) (w 0x18b6389862c8c33 0x18ba32cc7130cb1 0x1bb436b462f8e02 0x637680008d2b))) (q (q (w 0xe820f3c6ed03cd 0x1b1435b43a18dda 0x18d636286348d37 0x199a34ec6c50d39) (w 0x1a1c33d46678d0e 0x18de34386368cf7 0x520eec1dd0029 0x78c00a41ed83da)) (q (w 0x77e0ef801483c7 0x520f0c1e10029 0x1f0400a41eb83d6 0x1a863c780148d0f) (w 0x5235bc7d10029 0x1f5c00a46c58fb6 0x1b563b580148da3 0x5236bc7df0029)))))) (q (q (q (q (q (w 0x1c8400a46ed8faa 0x1e00381fa802b 0x7ea006c00d03f5 0x1f0c0fd40118022) (w 0x14ec1ca83be83f7 0x14ee43287ce877f 0x1c12380c39d0a69 0xe743834705873a)) (q (w 0x1c3e2a487188e0f 0x78a29bc39d0a6d 0xe3434341e3873a 0x7ee43281fa8d0f) (w 0x1ada350c79b0d41 0x21d436246b790d2 0x1b4643886d08d8b 0x1b5a36ac7770da9))) (q (q (w 0x21b437646d790f2 0x5639680148ddb 0x1a5a2a0c1d90a81 0x1c4606387f70fda) (w 0x1a7626184bb0d39 0x1724389c3f90b0d 0x1c5e06380370e22 0x9ac0f785750b71)) (q (w 0x1c0f047198b3a 0xd441ba4721801a 0x1dae18c837886a3 0x158e2b185650cbd) (w 0x9423c7c04904a1 0x1f061a6834904c2 0x1f0e1bb863d0b51 0x19e23e7c1cb15ed)))) (q (q (q (w 0x183c40147d18c6a 0x181c4c784a48fab 0x1f6e1fa84268faf 0x1fea3efc68505f1) (w 0x167238bc7170faa 0x1f562d985b904d6 0x18e2434c1210691 0x26f41bb487186b6)) (q (w 0x47c0ba491f91c6 0x252e1b58388925b 0x14a2503c0d71299 0x144c22c8a1f8382) (w 0xde448386089443 0x4400389c2920f 0x183c3fd4a35801a 0x44423584f4946f))) (q (q (w 0xdd2524caa7094a 0x2e42544a758d26 0x1f5e06187d69543 0xd8c0b1807b0711) (w 0x2bae132859e956b 0x2be62c38af78b1a 0x5da57ec0c30949 0xc4c3eb4b218172)) (q (w 0x1f3e0db87ce8faf 0x159e32c86e70acd 0x200a373c3fd09ed 0x1c5c591c7ff0c1a) (w 0x2c9e1db8a28964b 0x18041c5827f0b55 0x1bbc3818609060a 0x129a300c7030c06))))) (q (q (q (q (w 0xd841c44b299642 0xff457c4b2b854e 0xde431e85aa95f3 0x238c3b58748965b) (w 0x5ec0e181bd0fd2 0x1fdc51a476b8382 0x2cbe0d08374946b 0x2c0e0d281af1605)) (q (w 0x28d2598c2b10711 0x16d2599c3290646 0x1b6259ac5b707ce 0xac42dc469b8d36) (w 0x2ce62998586966f 0x180c30482d70bb9 0x1024203842085af 0x10c00e86369677))) (q (q (w 0x2442374b3d8842 0x1ae259fc4a3094e 0x129c048846f167a 0xf441d040918946) (w 0x2cfc23586b5018e 0x1ffc3f587f50946 0x1c4e2cb87129683 0xfca5a1c2b10715)) (q (w 0x146a5a2c4210086 0x5ca5a3c37512be 0x100c27b4b49826e 0x2cf43534b4b8276) (w 0x1b0428d4b3d968a 0x2d362f88b228d83 0x2d3e3f386111005 0x60c2fa8add0fc9)))) (q (q (q (w 0x4b409b876d0f22 0x1fe41dd84f50222 0x27445918b4d169e 0x121448d4b4f8fe2) (w 0x263448280910946 0x146436386cb1372 0xd225a8c3bb0872 0x2b9c5694b53825a)) (q (w 0x2b9e0ba817b034e 0x146c58e85990d79 0x33425389870d96 0x1f941dd8ae70f22) (w 0x13ec5a887fd0bea 0x27442dd8b4d0ff2 0x1fac3d988010fe2 0x145409684f907e2))) (q (q (w 0x1fec06383a90756 0x145c5a78b230c1e 0x1af640186110fce 0x1db43c88505161d) (w 0x212573c12d026e 0xdd41b9817b04fe 0x1fa450586070c3e 0x263438186c30d26)) (q (w 0x16640df805e9417 0xac459a80850106 0x10ec39180351416 0x108438887fd085a) (w 0x17d41f883f90dba 0x20045a589c309ee 0x1afc4b08b2308f6 0x1f9c573860f0ff6))))))) (q (q (q (q (q (q (w 0x261c36588030c22 0xeec35e846b0946 0x27443f88b4d0ff2 0xd41b18a0a8107) (w 0x106c01b89c30a2a 0xd241a68587049a 0x17d428b85cd0b92 0x183c3fd86110fce)) (q (w 0x13ec28c842d1006 0x10ec39189870d96 0x13ec27584ed0a32 0x128c4c386cb0106) (w 0x1af4235847308f6 0x2c8c5a687f90776 0xd64e887f11002 0xd2c01bc2e10595))) (q (q (w 0x2c8a35ec34d0107 0xd601a8a0b8be6 0xbe24b3c96702d5 0xae416287e50626) (w 0x2b9e094834a858b 0x11f2587c0af0151 0x2c1458ec4f7014a 0x2d361d7850907f2)) (q (w 0x14a25a7c7cf0fd1 0xeec2514b5188ae 0x247e48f87e896ab 0x26f63b689bd1615) (w 0x30c3fc83bb094d 0x2c2e2fa87e50be2 0x1db43f48197123d 0x26f455d491f8e46)))) (q (q (q (w 0x167a55dc7e9123e 0x1dac55d4b57848a 0x13b42c085d08ed7 0x28d41af8349068e) (w 0x181c3f485d3055a 0x1a1438189bd058a 0x129c361898d0d26 0x16cc18980c30b32)) (q (w 0x13841f589cd0e92 0x2d44295850b096e 0x11741d587f70fda 0xb162fa87e50e2e) (w 0x30c1bc88fd094d 0x13844e6874904fe 0xfae22e852515f6 0x18dc25d86b908dd))) (q (q (w 0x44c25384a900e2 0x12ee16480cd022a 0x6c43a484c51615 0x193c4c684bb0f22) (w 0x142c3b68aad0d12 0x107c3d987eb07d6 0x2ba40bd87e50e2e 0x1fcc3ff85f51002)) (q (w 0xeec1628b4f006a 0x1fc440085f10ff2 0x18443f3860f0ff6 0x1fcc401860d0ffe) (w 0x1a4c4de42c5806a 0x138430487490e1a 0x18f447643eb896e 0x12ee216845f123e))))) (q (q (q (q (w 0x14ac2708b0907d5 0x17c43fc855f0976 0x1c5c4008a8d0a16 0x161a1f5c7e90ffa) (w 0x1ffa25dc58d16ae 0x1fcc401860d07d6 0x43a1f5c2c5006a 0x2661c3810d0132)) (q (w 0x18f61b082450695 0x2bd23d9cb330131 0x1314300898d1652 0x170c31e87b30e92) (w 0x10b422f83e90e46 0x1fcc54688010a56 0xc4c4f145c3806a 0x17d458587e5131a))) (q (q (w 0x170c25b84e10e92 0x17c43fc83bb0abe 0x1fec3f8880107d6 0x1c5c30887e70c1e) (w 0x1fcc401860d0ffe 0xfae16287fd006a 0x10c621885910b49 0x1a745a085d91235)) (q (w 0x2c641df86d90862 0x17c43fc83bb0abe 0x26344778905139e 0x1dac344868d0d1e) (w 0x1fc440087eb0fea 0x18343ff860f0ff6 0x1ff401a87f31006 0xfac3e783eb058a)))) (q (q (q (w 0x149a01ac0350fe6 0xd2162cb51099a 0x11ac55040359416 0x143c28683b487d7) (w 0x163420d8aea8863 0x1a944d4450d8b0e 0x165c2c34591968a 0x1a762b783b48b87)) (q (w 0x137627284dd0769 0xfca272c32d0715 0x105447346a58d4e 0x165c2d946d9892e) (w 0x1c8e1178a348e2f 0xdd23b5cb1d09e5 0x28c16547b386a6 0x1a9a3e7c3470696))) (q (q (w 0xbbc2f247e78c6e 0x1fd612f82b28bcb 0x1c5a3fdc3ab1649 0x257c28f471788ae) (w 0x23b605f816a91cf 0xd2a48fc4150769 0x1f9c1f9495f826e 0x10c00e839f08da)) (q (w 0x263447280910946 0x146458386c71372 0x166439140438872 0x2c8a1f9c5b30b72) (w 0xe1201ac0350bd2 0x196c318472386c2 0xebc3b5465b877e 0x109a3f3caf90a1a)))))) (q (q (q (q (q (w 0x124449449bd87fa 0x93e132824e93c7 0x1f9a505c4c115f9 0x9c08547e787fa) (w 0x13da013c3cf0056 0x125c4f14a358862 0x2a861e1842293c7 0x146a2e1c3f70b85)) (q (w 0x8042a849139226 0x16fc17c45658aca 0xc8619083868b7f 0x2d02207c40f14c9) (w 0x10b421f8423076e 0x246c30d85d90bc2 0x1b1c365898d120a 0xff421b83fd0abe))) (q (q (w 0x1ff42dd80350fde 0x13e221bca370ff2 0x24022f0c47b0272 0x10442d947f987ee) (w 0x24062238a108ffb 0x18a631880930c51 0x1c623f4c9b10fd1 0xbbc1c347198822)) (q (w 0x1f524d8c5e705d6 0x1c6453547fd8ffa 0x28460d483888e33 0x1f52532c56d1565) (w 0x10a23eac42907c2 0x170c3884ab388aa 0x1fbc51b80c70b92 0x20044018437006a)))) (q (q (q (w 0x17cc3f885e913a2 0x1fbc52680c78be2 0x20044018437006a 0x17cc4e885f10fe2) (w 0x1c463f98b230bd2 0x43408382e907e5 0x6bc58187e887e7 0x9fc3c8874907e6)) (q (w 0x16e405c80cd0186 0xf841f183df094e 0x1b1c4c68711076e 0x31c22687e50a36) (w 0x200c21b80350fde 0x1fc42f489d11002 0x2c8c2fa85f10be6 0x24e43c843e38fe6))) (q (q (w 0x10042dc89c31622 0x10a421383e1078a 0x31c22683e302f6 0x200c21b80350fde) (w 0x1fc42f489d11002 0x1fcc59185f10be6 0x31c1d4844d0faa 0xd43f78803086e)) (q (w 0x17cc4e887f10be2 0x2c8c2f488010fe6 0xf8e37b851e818f 0x12fc28f43f38b4a) (w 0x147c1db8934886f 0xf2c21545a5894e 0x1d261e584288e23 0x28da065c12d0195))))) (q (q (q (q (w 0x200c27b87e987fa 0x1db406580350fde 0x13ec3f988030a0a 0x2c3428f40c7818e) (w 0x1db61e284288197 0x2a4437bc6f70b55 0x25041a447f38886 0x112c3f48426926b)) (q (w 0xd43f780c70ff6 0xd640187ed0fee 0x1aa2063c0df02e5 0x2e44d943c38786) (w 0x1fb634282fa8fd3 0xe123f7c44509b1 0x4040b247f784fe 0x270e07281788ff7))) (q (q (w 0x274630783fd1031 0x201251bc11d0f71 0x248a548c611026e 0xc6440f49238a0a) (w 0x2ba6124834c9577 0x77a3f2c0690fc9 0xa7c13d4aeb8092 0x28de08f8a3695eb)) (q (w 0x203257dc24d0699 0x1cc3c94afd80e6 0x132c18c8b469607 0x2c2e30788189613) (w 0xc5e18b835906e9 0x2c3614082850c61 0x2c4628985110769 0xd3258cc13709f1)))) (q (q (q (w 0x1ee258ec34b05c2 0x2c8e40a8011001a 0x2c8a592c12d0695 0x19c4064b23800e) (w 0x2cce15182789653 0x16325a0c2490695 0x3440bc4b4f8d52 0x86c13e4b578262)) (q (w 0xb413e4b59948e 0x13dc05284f296b7 0x2d760d58174814b 0x17442fe4b5f8242) (w 0xb041a345358a6a 0x2c8e40a8b2296c3 0xe2a5b1c4530a51 0x2d9e1558b658652))) (q (q (w 0x5dc06881350f71 0xc8c1c34b6982ea 0x252a5b6c36916d7 0xda41c3494b854a) (w 0xdac1b48b2296df 0xa242af890696e3 0x156e2ad821a920f 0x248630489210aa5)) (q (w 0x12ce01584b301d5 0x1b3a5b9c9051235 0x14cc57b46cf8abe 0x6cc1c54af79672) (w 0x2dd610882769673 0x2dde1a580a3068d 0x57c0b0826d00b9 0xc8c1948b2296f3))))))))) (q (q (q (q (q (q (q (q (w 0x2df60cc876896f7 0x271a5bfc44d0845 0x299a5c0c1ef052e 0xb841b74a6781c2) (w 0xde25c2c2671707 0x27c0f049819302 0x13dc249891e970f 0x91c35e491f89f2)) (q (w 0x2e2e15082789713 0x2e360ef81dd04f9 0x2e3e1cb83990855 0x5c24c0c30d1301) (w 0x11543994b91823e 0x27fe09a89fe9727 0x161a5cac41b0b3d 0x5ca127c58d049e))) (q (q (w 0xf7448f4b9781c2 0x16325ccc42b084e 0x8ec5394b9b87fa 0x18c2539c27305fa) (w 0xa2411046318cd2 0x19a633682728443 0x19b6344867d05ed 0x1bca5cec26f0b3d)) (q (w 0x124c27b46f38262 0x3aa5cfcb1308fa 0x11f25d0c0030016 0x80c4524ba38926) (w 0xf161e28a4c974b 0x112a3eac44d0fa9 0x2e9e2958a4d8a22 0x16325d4c3e1079d)))) (q (q (q (w 0x1c7a208c5890822 0x1cba5d5c06900e6 0x2eb65d5879d00ca 0x1e821f9c43907e5) (w 0x2e944084baf80e6 0x2ec606684a4974b 0x211c3cb818d0e51 0xfe428484f69767)) (q (w 0x20b430888ae976b 0x2ee6282851a976f 0x210a5ddc5990b11 0x2e741a54bbd8512) (w 0x1e5a5cec4110b12 0x21425dfc84300e6 0x1b125e0c73d053e 0x2f0e45d800d000e))) (q (q (w 0x2f1614c8293000d 0x2f1e14c82930e41 0x20c400680070f79 0x26ae09889aa9793) (w 0x1c0ef81dd04ed 0x9e25e5c1fb001a 0x445e44bcd8686 0x2f3e099834a9793)) (q (w 0x1a825e5c0111795 0x443d28007001a 0x443df4bd18f4a 0x2f4e4248007001a) (w 0x16d42dc84170b39 0x344097817897ab 0x244e489860697af 0x2f6609781330f7d))))) (q (q (q (q (w 0x13e2522ca450695 0xeec4224bdb814e 0xb9c1a34bdd9096 0x8bc115827697bf) (w 0x291611f8a4497c3 0x2f7a5f1c22b04f5 0x6c40bb4bdf85be 0x2f9e22b85b897cb)) (q (w 0x144c294841902c9 0x2e5e0978b9697d3 0x101627c8aa50809 0x29444e18a6703bd) (w 0xd22533c247026e 0x2e1c0bc4aa58596 0x2fb64f38aa497d7 0x222a5f7c1371385))) (q (q (w 0x106402f4a5394a6 0xe1a5f8c07f010a 0x83c13d4bf386be 0x85e10b827c97eb) (w 0x5740b0841d00b9 0x2fe6124858c97ef 0x14d25fdc0290d31 0x28ec20245358be2)) (q (w 0xcac1c54a3b8016 0x2ffe27685d097fb 0x300622c845f0769 0x2eea601c02904f5) (w 0x10e428e4c058482 0x30262af85a6980f 0xed2605c6150f59 0x9fc481446188c2)))) (q (q (q (w 0x303609684f49207 0x1f5a607c6110f61 0x114c21347d7898a 0x304e60787949823) (w 0x1d3260ac29304f1 0x1d2a60bc83b098a 0x1d6260cc81f098a 0x22b260dc4bf098a)) (q (w 0x306e60d87650982 0x307644884cb0ead 0xe2a60fc4cb0e89 0x307444f4c21863a) (w 0x13043af4c1d9836 0x13044554c23914e 0x90413c4c258ec6 0x30a61258278984f))) (q (q (w 0x30ae1d48abd12c9 0x9ea616c5f10f59 0x1f52617c233045a 0x15c45ea47d58752) (w 0x23b60be88ec9863 0x2ae2619c2bf0691 0x13ec27a4c358776 0x1c7c0d187a0986f)) (q (w 0xaac591493f927e 0x142c4a84c39854a 0x30f654f87929877 0x43a61fca6d0a55) (w 0x2ca43924c418166 0x310e21c851e9653 0xc9e26e83271881 0x311606880d50f71)))))) (q (q (q (q (q (w 0x1c1a382c5430e09 0x150c29b47078a86 0x127624e85e48a6f 0x2eca2f2c31f16f5) (w 0x6ec5b6493f927e 0x2d9e0e28b6696db 0x103a2adc02d0ab5 0x35c622440f8732)) (q (w 0x1c86008872096f7 0x2aaa5d9c0d51589 0x130458a4aab92f2 0x247e528891e962b) (w 0x30c251dc1311475 0x7e419341ef83de 0x158e29e8562864f 0x3a6074800501d9))) (q (q (w 0x2e02076c1fb0e41 0x2c5c4472183ee 0x2ad60df8ab49703 0x179a584c1a11611) (w 0x60c3c54b8986be 0x20c45e44c31915e 0xc002813c9063 0x2f261fe8c10827b)) (q (w 0xda4058811d17ed 0xff45cc40b18016 0x223c21d874097ef 0x1c7421d87789823) (w 0x16761d4859c988b 0x16d2623c1fd04f5 0x2332624c5450a8e 0x862625c88f0776)))) (q (q (q (w 0x271a626c1f10bf2 0x15d2627c215041a 0x474063459d8b3a 0x314e0ca877298a3) (w 0x31563d081cb0e3d 0x315e466855f11c1 0x2e325b7c1a916dd 0x23aa62cc0df01c6)) (q (w 0x10442cf48eb87fa 0x157c4694c5b8b12 0x445c64c5d918a 0x7ec5e28c5f801a) (w 0x1802630c2930532 0x4436b4601931a 0x318e45f8007001a 0x100600184010c55))) (q (q (w 0x2522632c2a11461 0x11440e74949847e 0xd7c5e54c6788aa 0x2741a44c6986c2) (w 0x1e3e3c7834898d7 0x22fc45d85d51185 0x25ac2ea8bc298db 0x1c00680110dae)) (q (w 0x440f145d598da 0x31b62a18007001a 0x3b2637c23b068d 0x440ee4c71857a) (w 0x28be517842a98e7 0x181260ccc19101d 0x2f6c1a44c758abe 0xe9425d4bdb8272))))) (q (q (q (q (w 0x18da63bc39d0732 0x13da63cc1150226 0x7141c34c7b825a 0xd7c1558bd098fb) (w 0x31fe1c3838b06c2 0x1e5c0bd81990e3e 0x100c5894c818336 0xd2c1b38c709907)) (q (w 0x9ac2c44c85869a 0x83413d4c8798b6 0x16762ce8bd49913 0x1ea261bc46b186d) (w 0x18343d64c8b8c1e 0x16e2646c7b10bea 0xa645ba4c8f88a2 0x320419487449923))) (q (q (w 0x2f441b18769032a 0x1e7a640c36106be 0x1e72649c4bf0be6 0x24ec13c4c958776) (w 0xab45ea83350f22 0x1e461b0835f17a2 0x1eba49dc5cb0699 0x1c1402880530ac6)) (q (w 0xeec3ce84550e3e 0x5140a382dd091e 0x15442aa893b0222 0x1e343cc852f0b02) (w 0x2420a2c5f10f4e 0xd0c48f40918776 0x1e7422683fd0b1a 0x1ebc2ec8c930122)))) (q (q (q (w 0x17cc3cf81450bd2 0x17c43d387910406 0x163c313860d0f5a 0x1e643d285b517aa) (w 0x32343c9834f0f1a 0xd841af8bd1055a 0x26344dc86d30c9a 0x1b2438a86c711de)) (q (w 0x1414640842d0a3a 0xd8c3b487b10f42 0x247c1a1858a828b 0x1764048879d07fa) (w 0x17cc3cf84bf0c06 0x183430787ad0f52 0x15b42d687af0f4e 0x5142ae85730ae2))) (q (q (w 0x1b2c4dc898d120a 0x1e94216851d0d8e 0xd7c5e8878d0f32 0x1da43d8850506c2) (w 0x5163d08c8106c6 0x26f43ce843b0121 0xc4c3a281c50e3e 0x1ea431386090bb2)) (q (w 0x26e44c68715120a 0x1b1c36486cb0c1e 0x17cc3cf84bf0a36 0x1eb43d3878d0f32) (w 0x163c1c587af0c1a 0x157411b85710ada 0xd3c0a285b90b6e 0x1ec42828c8d0f26))))))) (q (q (q (q (q (q (w 0x2f4415683630ed2 0x1e84640836106be 0x12fc2f487ae828b 0x17cc3cf83bb0086) (w 0x1e64306860f0f5a 0x17a43d642dd8f1a 0x26f43d445638c1a 0x12fc367860f085a)) (q (w 0x18343d685f30f3e 0xb743ce85630f5e 0x1da43d887a10a0a 0x1e9c0a287ab06c6) (w 0xb763068c2c828b 0x2620a2c7b1028a 0x7241c585270462 0x16061248c908ac7))) (q (q (w 0x127624e85230c15 0xc4c26280c31401 0x2f7c5f08c6c8a47 0x1240268a5e8b5b) (w 0x109627584248c4f 0x1d6c00680110e8d 0x1bb2326c75b000e 0x22d4008800d000e)) (q (w 0x4400381de8d93 0x3400387c48e2b 0x20323c8c8830022 0x1f1249dc8850406) (w 0x18544684a0180d2 0x184c41c4be18c2e 0x2f2a5f0cbe1106a 0x1a44454c819892)))) (q (q (q (w 0x20d2649c73d1923 0x1d5a64bc6150c26 0x1b8264cc0cd017e 0x1c3e546e18406) (w 0x17264dc00d0022 0x1160b28161008a 0x32643a580c1101d 0x6140c4873280bb)) (q (w 0x327e0068014993b 0x1ada64dc8a31935 0x22c40068011000e 0x2f0e0088bc29163) (w 0x328640f82031195 0x1cf4651c0650f59 0x329e22a85b8994b 0xbea654c28706ed))) (q (q (w 0x6cc1c44cab819a 0x32be1248a46995b 0x2202658c2130d31 0x2ebc4404cb380e6) (w 0x32d61448376975f 0x9e265bc0d502f1 0x18344554cb9990e 0x19ec37f4cbb915e)) (q (w 0x1cec471884e8cf7 0x144c42e8abc8dff 0x1cee26988950ef6 0x238e3ae81870f4d) (w 0x88265ec29f0711 0xe2251ec30d147a 0x6c44ab4cbf854a 0x330e13c80349983))))) (q (q (q (q (w 0x1e7a662c1b702e9 0x1fc4663c73100ca 0x5be06a816e9993 0x26f232dc5db0cb5) (w 0xd644384ccb885a 0x5d408f895a90e3 0x9cc02081d6999b 0x140427e869e83af)) (q (w 0x333e0fe869889fb 0x334618883090c71 0x256a669c0730f3d 0x4b43734cd5824a) (w 0x181431285a68dcf 0x16a4310851c8b4f 0x1a444ae868f139e 0x26be12689ae8c4b))) (q (q (w 0x290a2bfc57f084d 0xffc5cc4cd788f6 0x1656205859499b3 0x13e266dc3fd0149) (w 0x161623d85d10b0a 0x21fa66ec3fd15d9 0x4445cc4cdf9732 0xa7414b87c899c3)) (q (w 0x165c1fb858a99c7 0x339e13f827899cb 0x162a674c5db0c09 0x3002675c59707f2) (w 0x33b629585270a22 0x1dec677ca21157a 0x62c0c088910e62 0x217444a817b031e)))) (q (q (q (w 0x2892678c1870eae 0x3444ef4a258a5e 0x33ce1b587c893bf 0xdac67ac3290f91) (w 0x6ec5b683890716 0x846108827a99ef 0x29523edc4450fb5 0x1f2252ac1c9157a)) (q (w 0x33dc5b682990526 0x9d60fe827499ef 0x2dba679c36919e5 0x17a44cc4b6f864a) (w 0x33ee1ee85b899f3 0x2af220bc4171379 0x2af42934cfd888a 0x34062dd89e499ff))) (q (q (w 0x340e327833d02d5 0x5ac32883370ea5 0x3416600852c8ea7 0x3332683c1a51595) (w 0x2b2a684c9df127a 0x6946844d0b82f6 0x14a426d8c009a13 0xc8c4b44d0d8a4e)) (q (w 0x2d960d78b6492d3 0x227248ac4391229 0x1cc43f4d0f8bd2 0x15541e9823c9a23) (w 0x106c1da423d8aa2 0x1cc220dc5b7139a 0xac465349cd80ca 0x8f61df823c9a27)))))) (q (q (q (q (q (w 0x21fa68ac325070d 0x144c26c4d1780d2 0x228268cc5290a56 0x177268dc82b0c22) (w 0x32b43984d1d8df6 0x1bc0358634995b 0x348602e879e9a3f 0x106a5b1c1cb16c5)) (q (w 0x5ec4bb441b892e 0x16340248b9892ef 0x109c4de87189a47 0x349e5d48a949a4b) (w 0x1a722c5c2410b15 0x166e2db85b90b36 0x1f22230c45b08c1 0x226234ec2af0552))) (q (q (w 0x11544de4d298c1e 0x313e62782769a57 0x181430484890bb9 0x287e2858a1e8913) (w 0x3332696cabd0a49 0x13642934d2f98a2 0x34360e38d0c9a63 0x2382699c60d1139)) (q (w 0xdd269ac8d30c1e 0x1f4415d4d37861e 0x2c2e58588208fa3 0x213269cc61d12f9) (w 0xa1c5154d3b8c1e 0x34fe03287b09a7b 0x2142573c24715cd 0x183439e4d418c1a)))) (q (q (q (w 0x12fc21d888c9a87 0x27aa6a2c51b0a3a 0x9841b749eb852a 0x46a6a3c349069a) (w 0x24c317c62f0c92 0x3526039888e8c93 0x23526a5c60d11b9 0x183c4534d4d8c26)) (q (w 0xe3c1c984a89a9f 0x354e12480349aa3 0x7660ec80930fa1 0x355606689910591) (w 0x9e2324c03f0c91 0xd743bc4d57852a 0x356e03980349ab3 0xeec50d4d5d8492))) (q (q (w 0x358614d8bf49abf 0xd326b1ca450069 0x2e0e124834b1706 0xee425e84351571) (w 0x146c25f873e8773 0x311421b4d459a8a 0x304421b4c458f12 0x3514622850511c2)) (q (w 0x3116033873c9823 0x25ac6a2c60d0d89 0x359e30688ae9acb 0x222a6b4c0671115) (w 0x18343d84d6b80e6 0x23826b7c7ad1adb 0x30c51f4d4b9a96 0x1641da4d71861a))))) (q (q (q (q (w 0x2bf657e87929ae7 0x2aee5048abb0e95 0x28265048a5d0e9d 0x128402e80c30e89) (w 0x35d61228bba94bb 0x1d8a6bbc60d0ecd 0x18346b54d798c1a 0x35f603987549af7)) (q (w 0x1ec26bfc0730f59 0x1f8a6c0c88f00e6 0x3438a4d838c1a 0x19439e471583f6) (w 0xaa415780ec9b0b 0xabe16a81d88553 0x2f0a3c7c78f068d 0x1cc3c84bc39176))) (q (q (w 0x1cfc18787249b0f 0x362e03987aa9b13 0x2f42104c2890411 0xa245df4d8d80e6) (w 0x10e437b8c069b1f 0x1e141ae88da8def 0x140c27f869e8f0b 0x364e03987949b23)) (q (w 0x18444474d959052 0x365c0398c0e9b2f 0x36664788aac981f 0x2d1a607cc0f1b29) (w 0x15026cdc4bf061e 0x1cc4144d9d812e 0x364e6c980349b3f 0x32aa6d0c0731b2d)))) (q (q (q (w 0x1640404da392fe 0xde2224c4dd0892 0x34e26d2c18f1b46 0x90c1a54d398c46) (w 0x33560948cd48487 0x1e161ba89370f09 0x1f126d3c60f110d 0x20826d4c13b0272)) (q (w 0x4464f4dab819a 0x14143c34c9f800e 0x350e6a187409b5b 0x36be46d8611106d) (w 0x367a6cbcd971051 0x68c38e4da19b42 0x322c3d84db18336 0x27764ee89469917))) (q (q (w 0x36ce4dc898d0121 0x36d646d860f119d 0x36de18784bf0c11 0x127e24b849f020d) (w 0x248a6dcc2c10691 0xd943e449238336 0x36f603487409b77 0xc3c4464dbf911e)) (q (w 0x2d40874dc1901a 0x2d1e25f8b469b87 0x3400380110da9 0x2b4608f8ad09b8b) (w 0x26346d984830945 0x157c02185ab0dde 0x10e1dd84bf0872 0x2f562da826f17a9)))))))) (q (q (q (q (q (q (q (w 0x21526e3c1830ee5 0x18444114dc98c1e 0x373609487be9b97 0x1dc26e7c25f0e29) (w 0x184c44c4dd18306 0x18346a64dd3913a 0x234430788de9a9b 0x19439c48d19a9a)) (q (w 0x20dc63a883a9bab 0x185c4694c759066 0x185c3ca4dd79076 0x63438e4dd98f52) (w 0x362c4444ddb8306 0x20ec30888e09b17 0x377e30888349bbb 0x378630b860f1079))) (q (q (w 0x22826c9cd931051 0x183c3644de39a52 0x229c30b882c9bcb 0x7c40fa82b49bcf) (w 0x2d0e0e28b429bd3 0x2df66ed8b7d0e3d 0x1f8a53dc18314f5 0x237a418c8310c22)) (q (w 0x37b630a8deb8c22 0x20f46f7c60d1071 0x19c3d84df19bda 0x223c6fac7411be7) (w 0x37e60bf877c9bef 0x1d026fdc2dd0f61 0xd8465f4dfd9a7e 0x63c0c4874e997f)))) (q (q (q (w 0x63c0d087449bff 0x380e09089e69c03 0x38160c481830e85 0x38143a281950ed1) (w 0xe1415881ce9c0b 0xeec4634e07870e 0x1d54265888c918f 0x382e60587949c13)) (q (w 0x1cc2706c1b315c5 0x327a707c757033e 0x6546e24e118e6a 0x157c4254e138c9a) (w 0x385e28287889c2b 0x1de63bc8505111d 0x38663b384c11141 0x2f0a70bce1711c1))) (q (q (w 0x6fc1c54e1b8c1a 0x382421c88fe9c3b 0x23fe28b851b0a3a 0x387e0c6819f0e89) (w 0x387c38f81890e35 0x388618e89629c3f 0x1dfa711c1210695 0x384e709864d032a)) (q (w 0x2152712c0731085 0xda45e14dcb9b96 0x377e6f08dde9c4f 0x37b62fa8ded1bdd) (w 0x1b4c32b80c11491 0x292628f86c7131a 0x2352545c1bf1515 0x29242168de1137a))))) (q (q (q (q (w 0xff46704a498312 0x378432b88d5154e 0x292427d851b0da6 0x21f43d881891a92) (w 0x2cc2524cded1186 0x13045244aa7837e 0x35ac30a8d9e9493 0x367e200824e99c3)) (q (w 0x17e43838be107fa 0x35226f6c4a104e2 0x2d4c7034d7b9af6 0x31c438a831b06be) (w 0x161c2c685470b32 0x145c38388d107fa 0x17d45248d7b01e2 0x234438387e69493))) (q (q (w 0x12846bd8a4916a7 0x377c46a4a498bea 0x37b46704de19bc2 0x15cc6924ce18bea) (w 0xd8c63381cf166e 0x17e41c583850bde 0x2d4c18e81f3055a 0x35ec25080f10a2e)) (q (w 0x73e6708a490bea 0x2926413861110f9 0x25aa59bc1bf1295 0x1f8a5a9c7bd0c22) (w 0x1946a14ce19c36 0x222c21d873c9a4b 0x35ee69988a09a87 0x37b646d860d11ad)))) (q (q (q (w 0x37be445860d111d 0x10fc22084c70d3d 0x11061a78160887f 0x37be6f784391bd9) (w 0x27e4703c60d1141 0x73e0e782f30bf6 0x31ca70dc24d0b19 0x31ce00681fb000e)) (q (w 0x302a714c1bf02c1 0x3232605c7950bea 0x18443b341cf839e 0x18443934e2b8e9a) (w 0x1cd45b68c9e9c5b 0x292a64fc18d1bb6 0xa2c2d54ddb8072 0x37c2717c55f0886))) (q (q (w 0x17ec6cf4e318bea 0x1fca6cfc5f907fa 0xaac6e247f38516 0x35ac30a8d949c67) (w 0x17e435482711b3e 0x2f862fa8be10bea 0x302a6cfce2f0f5d 0x183c3af4be197c2)) (q (w 0x1d9c2fa8d789817 0x2e8c64141cf839e 0x2b8a71ac8d11696 0x77c2c64e37838a) (w 0x2d0c2fa8d249c73 0x371271dc1cf063e 0xd7c1c24dc58efe 0x321a15ac2b519c2)))))) (q (q (q (q (q (w 0x31f2391c723048a 0x1c8c67082b506be 0x2f841388e3b11a2 0x17d435481cf063e) (w 0x280c27c42b58bf2 0x1c8e1fe831f89ee 0x280e6df860d1b09 0xebc1fc850d0ed5)) (q (w 0x23443f38a028a1b 0x17ec15a8b671c76 0x17e40e785f50d52 0xd8c0dd8382839f) (w 0xd7c1b08e32856b 0x19943bf83870716 0x73e0e78c8c8ed7 0x280e39b80691109))) (q (q (w 0x236a5f0cc231131 0x236c62b87410fe6 0x25ac30786ec8fe7 0x12e025862a9847) (w 0x338247ac36b11e9 0x9c437f4c7d854a 0x29761798a5c8dff 0x24b2643c1a513bd)) (q (w 0xec438b4c8d834e 0x31ae04f8c6a8e2f 0x30aa058c1f50161 0xca42b143a38746) (w 0x30ae0058e348ac7 0x16524e3cc49138d 0x6e467745958a7e 0x1dae0e2876a99df)))) (q (q (q (w 0x166a51aca511469 0x6dc542459b83ee 0xe961d28716950b 0xe8a058c1a90161) (w 0x30ac6f843a3875a 0x106e624841a8e2f 0x2e7a286c7130a19 0xc041a68d65009a)) (q (w 0x37c071816d0bea 0x73a180ce31039e 0xc0671883011366 0x16241a3854701d9) (w 0x17ec18049cb9396 0xd7c1568ce08603 0x30ae59583870716 0x2b1c6e28e131771))) (q (q (w 0x3074303870b12ba 0x17943f18c630baa 0x30ac182831d0636 0x73c2fa85ef05e6) (w 0x38c41808b2b0a2e 0x39e0e7830101ce 0xc0607180df03bd 0x22244428a531235)) (q (w 0x294e18081788bab 0x1aa463b8b9d049a 0x39c2fc8e310bea 0x4dc2fa88d1039e) (w 0x1c52073c1cf1c62 0xaac610426584ca 0x39c0db8cba9843 0x39c65d4c2b8bea))))) (q (q (q (q (w 0x23443f38bac81cf 0xedc54a4c778e0e 0x32943068dfc9c67 0x30ac07381cb194b) (w 0x32543d340e78bea 0x20cc1dd88289857 0x37f61dd888c992b 0x13a271ac0e713d1)) (q (w 0x2a0c233852b0dea 0x38f660b882a9c77 0x338271ace351be1 0x27a46f84e3f86be) (w 0xb8462683029c83 0x390e0c2871c989b 0x1e2a561cac30e89 0x31da722c7b102fa))) (q (q (w 0xc6c63e4c779c6a 0x31f661083870712 0x308463e83611c7d 0x2f0a610c0e718ee) (w 0x2c9263bc36106be 0x30846f84b2586c6 0x31f655e852a9843 0x343428385091802)) (q (w 0x391e1b483829c7f 0x329218dc31b19c1 0x2cac18d838b0562 0x39c71a8c211c42) (w 0x2b0c0be8e4281cf 0x39e0738df09843 0x329629384db16a1 0x316a71acd5110b5)))) (q (q (q (w 0x13143af4e4384de 0x17d40734e499132 0x392e14c803481cf 0x322401a4e4d81ce) (w 0x782644ce4d01ce 0x9244e54e4d8586 0x20ac25f882c9397 0xa4c4e58df09057)) (q (w 0x37c24e5c6a9070a 0x272c1c08e4f9462 0x234407380351912 0x19c3a043818bf2) (w 0xd841248c5a9397 0x1aa44688df11913 0xe0407380350bf2 0x31244e48c689ca3))) (q (q (w 0xdfc72880e7006a 0x16744e3437f8702 0xdfe1bf8df08703 0xa4c14c831b070d) (w 0xc6c64488d08637 0xc74670431b8d52 0x27541c4838b06c2 0x12fc5b9431b8636)) (q (w 0x17e418d80348b3b 0x1e8218dc0e706fe 0x271e5be87331bf2 0x1e9a18dc31b1be1) (w 0x32024e4c78102fa 0x388401a82a113aa 0x9bc1308c4e96e7 0x7dc1538389006a))))))) (q (q (q (q (q (q (w 0x39c1bf831b16e6 0x2334308883281cf 0x22bc25f88a08637 0x39e2fa80e686ff) (w 0x236a4cbc36b132d 0x18344704b738c1a 0x31a60be877c989f 0x309a073c5fb01cd)) (q (w 0x19c3d64c278526 0x1d8c0be87869903 0x353e6a788ae9913 0x2b0c3b481910e3d) (w 0x5f45e84ac39842 0x2b0c152864d1b8a 0x318c25f8c9a8c9b 0x185441d4c218f92))) (q (q (w 0x10e455c4c6391ba 0x3886415883a9bf3 0xe2a728c0670e4d 0xaac1c14e538532) (w 0x395e11f87149cab 0x241a72cc1df18b5 0x1b443a38e5b8632 0x1ade38b86b70f7e)) (q (w 0x1b466ff8e010f2d 0xd26a2c7171a89 0x39c28b8c1d0d6e 0x39760cf87288d6f) (w 0x397e0bd89e90da1 0x227235bc0e70d6e 0x21cc44588c90086 0x1f9c6f6860d0fb2)))) (q (q (q (w 0xd2413082510aee 0x1fcc37f8139069a 0x10e01a800b0d52 0x8641a481f114c1) (w 0x4bc0638303034e 0x35fa06fc2c301be 0x24146c085d50c1a 0x290c27d851b0d96)) (q (w 0x1aa446887e70142 0x1fce6c782728433 0x24144ae8c430ba9 0x1fcc33786730bab) (w 0x8ec10c830303fa 0x37b409c87e7069a 0x39c02180df11a2 0x1adc01a82c30d52))) (q (q (w 0x31a021c517183a 0x10c0bd86d1025e 0x1822021c0e70d6e 0x1a4c48289371c2a) (w 0x397c28f86d30d96 0x37b446887e71bde 0x37c40218305006a 0x1aa428b8c1d01ce)) (q (w 0x31e0d087468087 0x25aa06fc2491739 0x234210cc7171a8a 0xb0c09c834d0492) (w 0x17d46f880430432 0x350442a40438bf6 0x1ade02684268433 0x1a423a3c1ad1359))))) (q (q (q (q (w 0xd3c1bb868d0baa 0x234409c87e70692 0x1aa438b8d650586 0x39c10c82890bf6) (w 0x17ec38b45d5806a 0x35944d68d6e8fe7 0x17540bd818f0fe6 0x37b407382190086)) (q (w 0x23445118b9c8087 0x37a10cc6a9048e 0x8646b288d10272 0xdfa021c0430d52) (w 0xbcc2fd89f90c1a 0x17d402184bf0a2e 0xff431540439be2 0x10e2fa804281bf))) (q (q (w 0x373210ccb8f1719 0x1e5c0c18773024a 0xb0c0ef45d597b2 0x1b523f9c34b0692) (w 0xdda36ac12f0242 0x13ec36046698cd2 0x1b0627c84f708d6 0x1d3a1f1c3e30b55)) (q (w 0xff412749f99cba 0x35c0ca874e94c3 0x5ec08f81770ee6 0x2f666e38796973b) (w 0xd32567c24b159d 0x35fe1248d418586 0x29440f081df0699 0x66c0c787689b1f)))) (q (q (q (w 0x63c3ce4bd997b2 0x6843a14dc79086 0x25dc5ce811f0336 0x37360c786a0973b) (w 0x37b65ec85d5024a 0x31a6e6cdcd0f7d 0x2e7409887bf12ee 0x3732063c17b02ea)) (q (w 0xf32093c12b024e 0x100c469497787ba 0x17d446e8b9f0c26 0x1a925cecddd0016) (w 0x301c36e86371676 0x37c446806d0776 0x1a2434889b912ba 0x19a42bb8377040a))) (q (q (w 0x1f7440082510512 0x22444f88cb10ee 0x2261a6823b0dae 0x234c30985f511b9) (w 0xd3413080891afe 0x21e43f982c3069e 0x39c4298b9d0dae 0x1b72044c04311b2)) (q (w 0xff44468c071376 0x13d427c84fb07e2 0x2246eb8c6308f6 0x236444f8b9d0dae) (w 0x2262fd80431196 0x10c09c813b0dad 0x17d463140898112 0x1b5a044c0430112)))))) (q (q (q (q (q (w 0x1cfc3d78c51191a 0x66c0d1818f0f12 0x10c429808902f6 0xeec445404381ce) (w 0x37e4f38c4c8113 0xd342c6839903c1 0x23220f0cd7f0492 0x83413b40898112)) (q (w 0x16643904205853a 0x1340058b9e841b 0x184e52887f30696 0xc0a352cbdd1085) (w 0xed459a8229045e 0x9842c18ce103e6 0x28423a834d01be 0x2d2c3f98d8f0586))) (q (q (w 0x37c452884f509ee 0x8a635488d10e26 0x1a943068b090ec5 0xc0406984a71b02) (w 0x56c1b744758172 0xd3413080a901be 0x34cc6c040a98586 0x146c363898d08ea)) (q (w 0x2a40698c1d0602 0xff41a782c3069a 0x13e43f985fb1b1e 0x37c44688a511906) (w 0x10c11484fb006a 0x222054c0e70a2e 0xedc5bf8c4b0c1a 0x35ec25f89110946)))) (q (q (q (w 0x14542a38a350bf6 0x11ac27584930b0e 0x145c11484fb0152 0x1aa402188d10e26) (w 0x22456781e08113 0x2263548df111a2 0x3252054c9010845 0x222069cc4b0c22)) (q (w 0x14143b940898bea 0x4e46b2422990aa 0x234435480891446 0x25e471c40899be2) (w 0x108e48186d28603 0x22223ac6170f79 0x68438d40898bea 0x66c36a44938346))) (q (q (w 0x37b228ac5d50266 0x254a094cbd90252 0x17ec19a86130c1a 0x63c6b745d590a2) (w 0x17560638bd90baa 0x1754411861510a1 0x382a309c0e70112 0x31c2ea8613031e)) (q (w 0x49c2fa80e70112 0x22407380c717b2 0x1dcc0cc87288113 0x63c42440c79b62) (w 0x38c0bc41278f4a 0xff448f8a9481c7 0x184e1e586a88bab 0x1d5236ac3cb1451))))) (q (q (q (q (w 0x8bc72b46dd830e 0xdca390c27b04fa 0x1a4c37787030b4e 0x2e7a2d3c6e511de) (w 0x19823c4c00b0276 0x15143fe4661826a 0x151c2d947198e32 0x4ec27b45458a8a)) (q (w 0xf841e643fb87f6 0x1ff623c8a4287c3 0x20061cc83f514d9 0x2cb23c4c3ff0f11) (w 0xfdc53648cb8522 0x165c53649038732 0xf1c4b88a6b072e 0xf1e52b84d11206))) (q (q (w 0x52481ca5d1a41 0x65c38d49119402 0x26ee06c8ac492e3 0x28061d784731555) (w 0x28d60c9819d0e39 0x1d0a521c70f070d 0x7ac72c497192e2 0x29765d0817894af)) (q (w 0x149252bc1e314ad 0x8ac1c54425884a 0x2cd630788a09557 0x278259dc1b10a4d) (w 0x27861c5838913ae 0x2d2e1c489fb06d9 0x161a5bfc133151d 0x197a5cec5430a8e)))) (q (q (q (w 0x1460a3805100a6 0x201a029ca3512e1 0x60438e41479412 0x2bd401a465f8316) (w 0x1d6464e87a08e3b 0x371c44049719c3e 0x229c0c7884c946b 0x34525cfc7a915eb)) (q (w 0x5f43cb4ba186d2 0x1d0a5eec7730e9e 0x6743994c4d830e 0x2ff2249c4930eb2) (w 0x117c2954c51855a 0x31360c08c4c98c7 0x394a64ac29917f9 0x265c6368c9d8652))) (q (q (w 0x2bca670c1bb16da 0x62c3974af388be 0x1e8268ac8430f3a 0x2f64423877d0302) (w 0x26164c2816a97b3 0x34863ce84390f55 0x211a1b9c28906e5 0x318a249c49313f2)) (q (w 0x1aec3d349f98396 0x1f7e68187de98c7 0x2ff2681cabb06f1 0x64c3b44d658556) (w 0x2f765ee8c4d0e8a 0x2152626cd59111d 0x1c926acc78b0302 0x3b26c0c7370406)))))))))) (q (q (q (q (q (q (w 0x24d26c7c2c1047e 0x363c1a4493595ce 0x25043e04d8f8696 0x317e0038c5e9b8f) (w 0x250409281df068d 0xad2092cae7126a 0x91c0ef42b58652 0x2b9e7178816926b)) (q (w 0x373622f81b50a55 0x1c7a2bcc5791811 0xde26ebc769032e 0x63c3d74ce799ce) (w 0x63c3c94ded915a 0x197c6eb4def9022 0xbfe17f827c8cbf 0x314447a8ba11785))) (q (q (w 0x314603987fe9743 0x240e02e89030f25 0x1b0a6ebc9890951 0x1cc3cd47ed8fda) (w 0x132434f4e0b90b2 0x3843624e15898e 0x6a4496817701ca 0x311662287ac9c3f)) (q (w 0x1cf2717c41b0a55 0x4b46424e3980fe 0x394e4de888a990b 0x1236246808b13d9) (w 0x5aa4f6c8e713b1 0x22e05d80f30116 0x2ecc0b9811d0d89 0x1e1c0d1873d15a2)))) (q (q (q (w 0x1eb40d087630336 0x1b1205dc17b031e 0x2ec06880d5191a 0x1eb43b187870e7a) (w 0x63c0d0819b0346 0x2b460bd892c8177 0x395e06a80d10d89 0xda40a88a4b1785)) (q (w 0x29fc72b415186d6 0x342c3c381950ec6 0xaac5e14a4b82f6 0x3e4059807f1516) (w 0xc8c5e140f781ee 0xa94155810f1517 0x20403f81650db2 0x396643a88bb01ee))) (q (q (w 0xb3417884990bc5 0xc8c193810f025a 0x54443a82ab1786 0x1e1c0a6805900ae) (w 0x2a2e1948a8a9cbb 0x396402b8e5d0706 0x1b1406d802302a2 0x1d8c428809d0256)) (q (w 0xe2a011c7870e7a 0xb3206dc0571516 0x178c178809f0ed6 0x31040e78e29092e) (w 0x2f0c0598369064e 0xa7c15580770ffe 0x15c02c8a8b01b6 0x2f0a06dc78710ea))))) (q (q (q (q (w 0x5741b583691bb6 0x8c3c380db01ee 0x6340c187630e7a 0x5ec52587ad0312) (w 0x2f0a011c0bb10a2 0x252c54580b315c6 0x57401c8e2681b7 0x252c54580db020a)) (q (w 0x3de72a8bc281b7 0x4ae54580b302ae 0xe403b8e471785 0x2a2c06d812b020a) (w 0x60c39e87871296 0x5ec0b987ad031a 0x36e01180bb10a2 0x41401c8b6d1785))) (q (q (w 0x2cc07b412b9516 0x3de545812b029e 0x4ae08386d9010d 0x1cf43c38b3701ed) (w 0x21440bd818d0306 0x2ee06d80230176 0x2ec06dc1770f59 0x36a05dc02302f6)) (q (w 0x8c05d87630312 0x2534455402382f6 0x27e458840bb8046 0x54c04040f78a4e) (w 0x1ec0b2414f8a42 0x53a0a9c52902a3 0x37c20a7cb1107da 0x1b640e7c491181a)))) (q (q (q (w 0x22ac0bd80f71802 0xb3645d88750046 0xb34178c50b0a51 0xb3601188ab02f6) (w 0x5ec01182f11155 0x300c1b48c60892f 0x316424d80eb008a 0x112c542894d125a)) (q (w 0x1164cb86d9088a 0x265c5b78c951785 0xf940228e3a8a43 0x22ac0bd85211c3e) (w 0x1cf40c287ad0046 0x125c2d08763059a 0x1eb2022c8bb10ea 0x1cf43b181851c3e))) (q (q (w 0x48c5bc4521859a 0x13a424dc49b125a 0x8c455817b1506 0x1b643b181850f5a) (w 0x125c1f288bb10ea 0x13a629082cd0e7a 0x8c45587ef1925 0x1ffc45d8875092e)) (q (w 0x11627482cd008a 0xb145a88a830935 0x235c5d088751176 0x1eb401188ab008a) (w 0x1d8c166873d030a 0x8c455850b02f6 0x8c28588aa808b 0x22ac0bd80450a4e)))))) (q (q (q (w 0x39043d640458046 0x1160bd80451912 0xb1639e80690ffd 0x2ec06c87171cad) (w 0x4cc57d40bb808a 0x14a42228c9281b3 0x5fc3c3815b059b 0x1cf455e87ff020a)) (q (w 0xaac2b182990462 0x1eb402288751176 0x22ac1c3838b0176 0x37c20adc17b0046) (w 0xe1c0ad844598ee 0x5fc3c3415b82f6 0xdec1528be90e7a 0x22ec55e8a8b02f6))) (q (q (w 0x40401188ab10ea 0x4ac6864497808a 0xdac3c3817f0e7a 0x40c24b838904da) (w 0x5ec43a88bb0202 0x2ec3d680231156 0x40e022815b1516 0x324a24bc3611be1)) (q (w 0x5fc3c385110896 0xa4c15287ff0e7a 0x149c29584970712 0x22ec0ad8a8b0206) (w 0x8c455817b10ea 0x40e05d87ad008a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,133048558166049),(19,569517707961641409315949715604),(26,1425454),(27,1089975025887764626),(30,7822338328240803946633),(33,9150666050926625734753),(34,1089977222897221665),(37,8486466158036507517062),(40,212523165492193875645485026686786584676457498682802193),(41,702645114417717281),(46,963870386016215063),(65,73146911988722182323912850),(68,9150620989088540336225),(69,708186330525489717430808944659),(72,465561775529117575319551556915063255744546),(76,66801121396443998319747208),(77,8301904128513366237320),(82,14765605011),(84,72846193301955953345216706),(88,7121258451406152687760),(93,1089977223366983713),(99,864776900026572833),(101,36574286156395326617550880),(105,1035941176475836487),(108,1058448728715944075),(109,1089959080821145630),(111,467997858884264306003884032134),(113,100615985512583),(115,16644579511),(116,963870386419859607),(118,1026919683100868776),(123,564568667961353972528924827793),(129,1089977222763003937),(146,73449401725068867697614982),(147,1031429878388105249),(148,58035339135439730027274273),(149,310374242490502703344517289643383903584392),(158,837756402579759239),(162,8265010643666361106462),(163,9150449851754151936057),(167,4624946529451417572206228924489873),(168,544756790596415182150296567953),(169,557139515535272925129518252177),(183,720663361889706119),(231,1089992070667083933),(234,10847144907794660253702),(235,747805852612901954708832616486),(236,282270278373146871828672757766),(238,873790146729820294),(239,873792345753075846),(240,581900129672843494267743715462),(241,124804368777350),(243,14794739135668052885538),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(247,1121528814071316649),(253,107214464712872),(258,1085468127255675049),(260,111225344855148633803726895),(261,12027736546106405347334),(262,9150670557278186627245),(264,127005405601961),(267,127005338452103),(268,932341339932147846),(269,1035927981128999046),(272,96718234826095207838384153),(276,864776896872423488),(286,59822521789457141373682874577469112358),(289,846779545893945483),(295,8670987639222433071242),(296,1053937981860438154),(297,1053944579064422538),(306,1067478468093370536),(314,96768768688167),(340,8892357563211104788625),(343,289712426013869455805281026054),(346,7121285482350571135129),(349,11289920815357093109778),(354,1089966776999886927),(356,10551929453568162258970),(357,1089971177462849682),(358,599230989208968094268661841967),(363,931043344219167655751412547668),(366,127004197232670),(370,134702725243050),(373,136355885252793),(376,123709018079389),(383,824257149844930711),(384,71032730821583759226257542),(395,11806479223652350337056),(397,15436562534),(399,1008918480274292890),(400,1121502422705299616),(403,616555801939071663091001532552),(424,11806208973589243494429),(426,7084252354570109820987),(441,11806425149670160793647),(447,1008923972597653593),(448,74962293200719305290121384),(464,14794739153262386675778),(465,1085491218744606873),(466,8892389116998885998797),(476,3579060206902842753046),(478,12027664488512367419398),(479,194621209395299),(480,118211460325577),(481,1089995918286594247),(482,132505044328583),(483,5030634339837354449519372133859535),(486,1035941177416278150),(487,1035945575462789254),(496,1049465170840576134),(497,34155991763778153507848224),(501,1540347081171591238),(505,34156139369260888915304480),(509,120960037904523),(512,1058472370632253579),(514,1053957775351300234),(519,1026942225639629000),(520,129207784546474),(523,130307900170445),(525,8892326058356624605360),(529,1589867979603378208),(530,8302007726701247324358),(536,1026942224498704541),(539,12987052816778589241376),(543,1010193227901060130431339872281),(544,8117288054694580748349),(546,1089977225380692082),(548,41376846295523685244065113952146825352),(549,8412728724089973891266),(555,8892357587952331268290),(560,8892357580805304238225),(567,1522279351851835410),(570,837749804301860971),(574,1089988771796639890),(580,931043344219167655751412285492),(582,16617236399593237087901235419493253126),(585,1008911879848984609),(590,616567288136508743590943850657),(591,8154420235271450837128),(598,1058471271187734682),(601,896316391606640786),(605,8855495625551522644155),(615,8412692696941886718105),(618,3481903),(620,9187505493132019597506),(622,9187505488733100589209),(626,1121502421899804825),(627,1117018616703426774),(638,123315045737123898500644930),(646,1090000317608280269),(650,58035339139943329654644769),(657,4464580488031405129753),(664,74961296747737513472761911),(666,5030641769895663112414069523923122),(667,1859799),(669,125903880405126),(672,4316799350066922192914),(674,16175112400),(685,109413622153383),(688,13577312604388663763017),(689,1013428676367556761),(690,13208413748962376736809),(691,2271889873848535090615370251567138),(692,1035927981598785687),(693,9187528005075795230806),(698,1117020816129196200),(700,111225640025577310462435376),(703,1067482319538487503),(704,8671010152272834715817),(706,73753441172555982942978195),(709,1062978718233125037),(712,55497419007051623021921723318199173186),(714,307042076882487431396084695084),(717,75264524556531677361733805),(718,127243907148985244444270679),(719,131957301805228),(722,871613158451873708387380494358),(723,888878731603387024313852297264),(726,8375664084311025746090),(735,93696068076206599713513494),(737,1085496717980852429),(746,8670996649171406602394),(750,13724936101522781667380),(752,133604220297363),(754,869296444452053046),(755,136355885252788),(768,849285203524070375709834149968),(777,1089995918286577799),(780,1751968432419323962),(786,97020909219052508233990176),(787,133605092581515),(788,16616688715106468934918845048620662790),(789,1035945575932575878),(790,14499438098204019736582),(791,163425615864559321056148537350),(792,11031603344631304355874),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,1058452027854921882),(799,1932097572630560800),(800,3547439),(801,3514649),(802,3547417),(803,3186971),(804,19949416075656206263476230),(805,3416349),(806,477899263356943538126392066081),(807,3383583),(810,3514655),(811,3547423),(812,14499591230488700059682),(813,20771641895413779856041442210100871202),(814,3187015),(815,711654512695713825),(816,120960171892875),(818,869297544769020057),(819,3350823),(820,19647258394225192691089440),(822,1445686270402904102),(824,106113543651481),(826,12322888959833724805194),(829,3055923),(830,3383607),(831,2548015),(834,3547447),(835,80273610948675),(841,3547457),(842,3285347),(843,8966144556550051135682),(844,129205167055014),(845,2908499),(846,8892294512816187121750),(847,15052993570294320398402),(848,711649014735487006),(850,8486466157489234174016),(852,16242229475),(854,1026940026280878283),(855,3514703),(857,3187027),(859,114363102224523),(861,13208413754460270772294),(862,8929066404872709161106),(864,61056435924611024069853206),(866,1089951383434608754),(868,1053941280395296874),(871,309521583996816496009782427728),(872,864778000075071521),(874,129208120107143),(875,1116972981198831736),(876,1026942225639678146),(878,7600743148397011410975),(879,3449191),(880,31435871654542306642878486),(883,1058466872604188829),(885,11142297321521979711530),(886,1053922586415644778),(889,14161272979),(890,123709354016928),(891,34155991763780352463994912),(895,1080969473349263407),(896,15705358563),(898,2040035),(899,1859767),(900,1616858794464968760),(903,136355885326525),(904,127007486197895),(905,132506923581645),(906,1026919682631098536),(907,16242098315),(908,74962293200719307437859016),(910,106114013339694),(912,8412557572458780418214),(913,8670978634773165211802),(925,8302030247994227081244),(931,842260551761551505),(932,127007553347719),(937,151046518514938761147261861910),(950,114363102470279),(956,927827291655610446),(962,96722920708922994317451296),(964,1089988771460898955),(967,8633923006042299809964),(968,927840490828922958),(985,11806479192865622130720),(986,7121280982050149761170),(988,819735405792378934),(990,837749804301860922),(991,864771402066083904),(992,8633918497494601515146),(993,34156139261156903793066016),(994,927821796849270862),(996,963869287847886934),(997,1008886590141939808),(999,8929070911221921120426),(1000,2312358120432819174024336059219974),(1002,132506856317129),(1003,4464634531228745654297),(1005,15101190349),(1007,1072180897788982561040507330582),(1009,98967590600828),(1010,819750794995089425),(1011,8929305124793776521423),(1012,12550660119),(1014,1544765462204956694),(1017,58639839069354975732777094),(1018,7084346957107501006992),(1019,106115490054193),(1020,129206509478033),(1021,544759208448090440205664985228),(1022,120960708993171),(1024,8412728726839155613899),(1045,8265105217604838694970),(1048,102266662387880),(1076,846779546229530781),(1080,123617277192009961460531234),(1112,1035926881885814886),(1123,8855473044873370263623),(1125,34155991687204313848086545),(1128,1982698),(1137,8486213926217247629345),(1138,12322934001327489499206),(1139,1445708812606111776),(1140,13893189713),(1141,15772278985),(1142,10551785325185745502233),(1143,3383655),(1144,2629919),(1145,1445673074652561430),(1146,1085473624679514269),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,69518842983037269615321177),(1150,2810177),(1151,871584749913088801011032358944),(1152,8892357580805304344770),(1153,963870386419859479),(1154,3449209),(1155,299615645461891771489036132384),(1156,1445722008624889912),(1157,129206576603341),(1158,1085481872358973600),(1159,3383599),(1160,7600716163088030679087),(1161,36574286124867380446691360),(1162,299615645461932311582263738393),(1163,36574286124865180886564896),(1164,12986944725439260139551),(1165,13872496542763753201752),(1166,2892063),(1167,1026935627563204762),(1168,36573843430029008950460454),(1169,4612122915974116999197),(1170,3481959),(1171,3088695),(1172,129207381934287),(1173,118211393175687),(1174,87971601817739),(1175,1058469621786099919),(1176,8412670175645416308881),(1177,869297544366366874),(1178,7158178969948368552070),(1179,11806425149669892284448),(1180,10738720915),(1181,8486430115490425069607),(1182,87971601784967),(1183,1008911880251637793),(1184,8965991420966902775942),(1185,123705729663121),(1186,118209782210714),(1187,11437526296992653131814),(1188,132503701938349),(1191,1013430876934512793),(1192,8412728728487013384346),(1193,851266649557827642),(1194,129206576603275),(1195,1013424278857842841),(1196,118208238706841),(1197,963850593868234838),(1198,3514721),(1199,103366643761311),(1200,3481935),(1201,1085473625417785504),(1202,1085491219751575712),(1203,29319845686869884500394006),(1204,1013416031648391321),(1205,80273610948732),(1206,8412728729037776216258),(1207,1080994216724144288),(1208,1008893188151312417),(1209,878304192523108507),(1210,64080595611984007657504902),(1211,1035942827086372998),(1212,1802435),(1213,36574286156372784414244886),(1214,36574286084320138514333728),(1215,2629943),(1216,19647073926779507122053142),(1217,2810167),(1218,16926990787607296603275286),(1219,3449175),(1220,2810143),(1221,26599578080260235488083990),(1222,3383639),(1223,3088727),(1224,1292563883072307222),(1225,1292563332980850710),(1226,85766269542459),(1227,869290946961080477),(1228,9150548936445525671993),(1229,9150593984536427307062),(1230,2892119),(1231,9150593972441799458873),(1232,64684652643872754857623598),(1233,102815075917963),(1234,7121294495598213537916),(1235,869293696008290350),(1236,14315123807345938333762),(1237,87971601784979),(1238,842261101920067731),(1239,129205234262155),(1240,1117027411990945952),(1241,12550660246),(1242,102815008735371),(1243,1062978718233223343),(1244,3383631),(1245,118208171548817),(1246,15772287183),(1247,1053928081825734717),(1248,13208413754460270542886),(1249,118208171556999),(1250,102816149790859),(1251,1008893188419747873),(1252,8486213928416270622745),(1253,79173159346207),(1254,963849490866233375),(1255,3481969),(1256,932356735510749238),(1257,129206173802669),(1258,106115020226720),(1259,1116994424628682904),(1260,11806208971939372072977),(1261,1116998273120780461),(1262,767579650770084912868771586086),(1263,720663362091032723),(1264,614076597019353569527541760152),(1265,129207180632271),(1266,7651246166),(1267,102816753819802),(1268,12550668447),(1269,102816082665617),(1270,240186966941167111731060932625),(1271,2028404384168011861222355525255174),(1272,13872496542762679066649),(1273,9150639008432972570679),(1274,16711041110),(1275,8053997654),(1276,1013428676904624273),(1277,12953313437),(1278,114363102060679),(1279,1008893738108371040),(1280,1094503367077175502),(1281,1035941173657387055),(1282,1441255788969918496),(1283,1013416031312666777),(1284,1116998270905163831),(1285,12618009843415447429145),(1286,120960373448863),(1287,13893214406),(1288,869298093987979421),(1289,13872496542762075086873),(1290,118208171557011),(1291,129207046365319),(1292,100615985512595),(1293,13208332681418425950255),(1294,127008828416202),(1295,123709018054801),(1296,123708816728209),(1297,129207784136843),(1298,129204025663587),(1299,74961665682618988334882871),(1300,15772278982),(1301,11806461178466844147744),(1302,1589837195895308344),(1303,932356185352691847),(1304,129205167063215),(1305,7084261359569871495198),(1306,8265069192108837552161),(1307,6715331001493094449206),(1308,118211057508499),(1309,1053955573241077907),(1310,279794095952431733781381193750),(1311,19647258430258388293386262),(1312,1008893187614048303),(1313,9150688563977631760544),(1314,102816082665626),(1315,11745444009),(1316,1597626),(1318,68917073748277462763585693),(1319,102816283967647),(1320,1597594),(1321,7158160953350030573706),(1322,68917073685224318328905881),(1323,8855495607955443761286),(1324,129206710821018),(1325,96720965453179301778620448),(1326,7896026206101379940491),(1327,133605092835482),(1328,8670987641971212140682),(1329,1026944424931295426),(1330,1085497268072095913),(1331,968376735967305887),(1332,8855301946026721869968),(1333,74962293209726508034818248),(1334,8412728726839155589314),(1335,29319698112917294823981078),(1336,13872496542762007986201),(1337,6288294749438710112992674367979542),(1338,1950094376806318112),(1339,1013428677710078112),(1340,74960522106096258303393944),(1341,10551974491763392094230),(1342,8597209675625951494338),(1343,10738720907),(1344,123709555318944),(1345,9150598488137598763160),(1347,1094477526070542490),(1348,869297544030929050),(1349,8929093428119875035250),(1350,123709823721632),(1351,123705729695889),(1352,819742553758736438),(1353,1013412731167121555),(1354,129206576603334),(1355,12986944727638752886809),(1356,1400655221998616608),(1357,19647110851799450076315670),(1358,819734300642893855),(1359,819750799357165599),(1360,1040445877025063113),(1361,26599578134303431016529942),(1362,73146948904729977818398866),(1363,1085473625686122641),(1364,1013430876196315281),(1365,869291496448516256),(1366,11806479192865420607517),(1367,103366643826847),(1368,8670992147220174094495),(1369,132505044304017),(1370,66498631687124958158471313),(1371,1544788004408262688),(1372,29319698144468883111936022),(1373,1116992773347090489),(1374,8412728726838417309849),(1375,7626978365443625745080110658355225),(1376,123709823778849),(1377,711654513233231905),(1378,87421443293329),(1379,102815075917981),(1380,102815008792721),(1381,10738720925),(1382,10671595665),(1383,129207784300683),(1384,87421711638561),(1385,29319698112943136233275424),(1386,26599578080273431238426646),(1387,1396214294534086678),(1388,16926990841650492131721238),(1389,13577312604388730871887),(1390,26599578080272879938953242),(1391,8966176068551893532811),(1392,12987052816778924392473),(1394,869282149592907921),(1395,7464496241572475404430595062095889),(1396,1058448728716075162),(1397,873792346357121158),(1398,132506252337354),(1399,869297544366383261),(1400,3514711),(1401,1013428676904296593),(1402,8634085138372831223839),(1403,8966198612941531087050),(1404,1080993118353481932),(1406,927841589400092719),(1407,10671570977),(1408,7674566194725924208775),(1409,819741998902067247),(1410,129207717478605),(1411,29319845722928921377816598),(1412,4464548965583463874585),(1413,15704965174),(1414,117269494144196338226946082),(1415,63475173277808086433841299),(1416,8412728729037172129949),(1417,115462278439051),(1418,3579060207452397232153),(1419,11437373169657520209951),(1420,115462278439071),(1421,36573843362462369485094944),(1422,102816485294234),(1423,98417029406867),(1424,10738720791),(1425,819754099772031030),(1426,106115422830749),(1427,15772278855),(1428,927841588460568607),(1429,1085473625619144864),(1430,34155991687204313848217632),(1431,11806353092076122865689),(1432,1085473625686147217),(1433,132502896590993),(1434,14362173526),(1435,106114483200145),(1436,869295894964723857),(1437,1013430876934234265),(1438,55497418957532510145617503549334413330),(1439,103375628089503363965288518),(1440,1058449279075868826),(1441,1085473625417654417),(1442,100957481266335730660638790),(1443,299610809352780439751368310816),(1444,102815075917974),(1445,58337533795945979126743199),(1446,1090000317541171405),(1447,1090000317876617386),(1449,102264380407942),(1450,12618036865563303231567),(1451,10671562899),(1452,1035927981598785670),(1453,109413152407687),(1454,123705729720474),(1455,123707608785053),(1456,1094478076094881962),(1457,1013430876330533009),(1458,869291496448450713),(1459,106114214731921),(1460,6715335506192099229750),(1461,869298094323531929),(1462,106115020071065),(1464,7121294492848293650486),(1465,16107069552),(1466,1040428282691272873),(1467,103366643761299),(1469,716156463526002742),(1470,711654512695975969),(1471,1013412731167056011),(1472,8929066404873044705419),(1473,71031476294353117611524250),(1474,864795044317896860),(1475,873796744135131270),(1476,9150688559029829476539),(1477,132504104591530),(1478,873794544776331398),(1479,1695939),(1480,720663362091008139),(1481,8892339564757392293904),(1482,131957301944492),(1483,968376734960574611),(1484,1026934528051527834),(1485,129207784562858),(1486,15772459210),(1487,8634085138376321482785),(1489,1089992620221554834),(1490,8486511180284925698087),(1491,564568668145920500156685615261),(1492,1049465171377447046),(1493,86871082917935),(1494,113260302041135),(1495,1008919576832639023),(1496,12617969311018801094687),(1497,87421443252359),(1498,129207717437594),(1499,15033909344),(1500,12987070831177165439005),(1501,1085496717980573866),(1502,7600923311624432263215),(1503,927847086958313519),(1504,8929021365024385925136),(1505,1089970077414260850),(1506,8412584591307564245127),(1507,564559297937638673671957897362),(1508,129207717453969),(1509,8412526042313250930856),(1510,851283145722814619),(1511,846779545692659851),(1512,810742502202261534),(1513,864790096045736000),(1514,1085496168627544240),(1515,102815008759955),(1516,1008911880251736097),(1517,111063292403859),(1518,864778000343957537),(1519,102816753819818),(1520,8634085150470546735193),(1521,101716638163113),(1522,123705729687702),(1523,72846340947976033335263408),(1525,7158142932354115649670),(1526,73146948904731627220058258),(1527,118210050646151),(1528,53199082463666751790989448),(1529,869297544769216672),(1530,96768768680071),(1531,1058471270650757274),(1532,1058470170803527855),(1533,1058448728514551943),(1534,1121502421899878560),(1535,9003105606939358675099),(1536,8412728724089973784721),(1537,96768768532615),(1538,1085496717980590253),(1539,12987016787981905813536),(1540,13577348635934797389872),(1541,128653062021144),(1542,120960373448861),(1543,113262181204015),(1544,871584748658485019619367772192),(1545,12483543070),(1546,106114617548970),(1547,9150422813659485626426),(1548,9150548930945954291766),(1549,1117015863091470423),(1550,1117015867252736089),(1551,5829855740962542395422),(1552,74961665921321318558793817),(1553,128652659474566),(1554,8929233021562488823895),(1555,129205569708205),(1556,129204428857483),(1557,8486430102296889712670),(1558,127004197142558),(1559,15637799081),(1560,1008892086759727135),(1561,846779546430816403),(1562,255044967790932805512935505942),(1563,10335526995),(1564,7121262966551994310710),(1565,8412728714191080497306),(1566,819750800297426998),(1567,68917073721255315042222240),(1568,65288783476248604570755208),(1569,12987016787981637378080),(1570,1089957980906864719),(1571,11812593703),(1572,16175112368),(1573,1035941172315086919),(1574,927827290380312637),(1575,16643981427),(1576,1089966774986334239),(1577,7084252339176946802713),(1578,7121168378859754864656),(1579,1117019159747502185),(1581,1080993118353195178),(1582,9150639029324163661929),(1583,8412589094907057373352),(1584,1026926829993599151),(1585,886434587192676242981432901662),(1586,1085496715766096047),(1587,72845492303137862524829848),(1588,8264843959342521901081),(1589,103366643605651),(1590,124806650757288),(1591,103366643826731),(1592,8412557571359201657000),(1593,1026919682631073959),(1594,931005871798895159290219675704),(1595,8929093430319905046642),(1596,123615100178952994481725446),(1597,120959836577949),(1598,68917073689727917956006041),(1599,58337570707439728022659102),(1600,1089957978893312017),(1601,129206710657163),(1602,8412557571358597644445),(1603,87421711753363),(1605,15704768542),(1606,87421711687819),(1607,1085495068646301872),(1608,1089984367172116497),(1609,1089984369185931311),(1611,15704998003),(1612,963853886832238615),(1613,1008905284121591904),(1614,869290946692645017),(1615,477896845173195353846318374943),(1616,9150620988537844391975),(1617,1089957978893049873),(1618,72846193360509894789431449),(1619,1085495067438088337),(1620,11806208974138395328529),(1621,11437373169657520111647),(1622,64684652639368610373615632),(1623,129205167055017),(1624,1058448729051619463),(1625,1008919572671488031),(1626,11806425149670160719904),(1627,87421510426759),(1628,1080993118353219754),(1629,16242180192),(1630,869298093920878737),(1631,869297544030847121),(1632,1013424278857834649),(1633,11812552750),(1634,123708011438234),(1635,963857191340261423),(1636,963865988373282902),(1637,15772278865),(1638,64683435023644910116978774),(1639,129205167054887),(1640,123617129618052973334986786),(1641,963857187447889967),(1642,7896048723000072126550),(1643,133605428256915),(1644,1026934527514329227),(1645,129207381909651),(1646,132506923573455),(1647,68916667834331198338547790),(1648,1022423230030520473),(1649,8892294512816187367510),(1650,1085496716705767594),(1651,11806704430571753766944),(1652,13872514559910437388341),(1653,132506923409578),(1654,68917073725751215135105169),(1655,8412728714190879137937),(1656,963817603619627039),(1657,7896075762190894997590),(1658,64684652625860011387723862),(1659,7896075754493575372886),(1660,8966081495708430155833),(1661,1085495067035623600),(1662,68917073730263064254103705),(1663,68917073743771113484451993),(1664,16308289622),(1665,96723215973969593341706272),(1666,564568668109027014758045581457),(1667,10671595673),(1668,963857741969039446),(1669,10671595553),(1670,8412728728487013326993),(1671,136903559888982),(1672,963883575726694431),(1673,1085495067438227601),(1674,7600923336367873310753),(1675,963883575726694417),(1676,75264044999732556069077149),(1677,14362820694),(1678,14757953769650516557876),(1679,14942159963120948469778),(1680,8855364983771751915550),(1681,71032804635584404366311563),(1682,133050571022367),(1683,71032989121043388664766598),(1684,128657222770774),(1685,132506923425937),(1686,68917073743773313179074713),(1687,64684283578377000633548886),(1688,75264044999739153810210976),(1689,133055269281878),(1690,16644915320),(1691,11806461178467179749408),(1692,37783396393906147640672288),(1693,128655746375744),(1694,96718529974000387191210001),(1695,86869740478481),(1696,842273747041992851),(1697,8929151952371149709393),(1698,1089988767366824061),(1699,7084391996402779259034),(1700,113258019545119),(1701,16644980856),(1702,1917043),(1703,15705309280),(1704,188022327369750),(1705,129205167022126),(1706,26296202859679909463449626),(1707,96218878656657),(1708,864776898683871263),(1709,11677589535),(1710,1058448728245526559),(1711,108202661326189092844003375),(1712,96218610016391),(1713,102815948292142),(1714,1121502421430042769),(1715,15033327712),(1716,1089984367171985425),(1717,1089984367172116511),(1718,10604142622),(1719,16241639454),(1720,26296534923593984359268377),(1721,68916594038347704447410317),(1722,1085496717980688557),(1723,10201489432),(1724,133051108532248),(1725,16242098262),(1726,927825089276403736),(1727,8670811988390866796691),(1728,8486322008206566809616),(1729,98967590600819),(1730,1089950282311655455),(1731,7600869300870536618015),(1732,9150404794861318774800),(1733,1080977170870698031),(1734,6641602578040926887983),(1735,73450656103665879947215002),(1736,123314123386407213708361757),(1737,927843789497942074),(1738,927843788423381039),(1739,13825949774),(1740,10588994084000590200861),(1741,299610809352780439751368302624),(1742,4316911943906366947368),(1743,7464540800160039567491540285898769),(1744,113262180294687),(1745,11843201539279130247199),(1746,240186664156269352916145717279),(1747,128656685899854),(1748,927844337978490958),(1749,819723307741077527),(1750,8928926761944420720733),(1751,16107651184),(1752,702640713217089569),(1753,68623707732133345900019043124610875426),(1754,16108044400),(1755,113643491624268673533354039),(1756,1094478076094881946),(1757,64684505060910222651138134),(1758,79173159346223),(1759,113259362353199),(1760,9150512902143969075257),(1761,65289853400915678606860424),(1762,810742502202245148),(1763,601709588411321238805166506118),(1764,12885778496),(1765,12886425664),(1766,1013428676904345745),(1767,1026919682966642856),(1768,6862891410292029530143),(1769,133056612188246),(1770,1053921484755820575),(1771,1292580927314640918),(1772,128655343992862),(1774,16644522104),(1775,15704998013),(1776,1917114),(1777,15705227350),(1778,1053941280395296893),(1779,128657894359136),(1780,1080963428250927248),(1781,16241279035),(1782,9150593953745940783137),(1783,8264961087019841667105),(1784,1982650),(1785,86869740740625),(1786,86871083286607),(1787,113260302041212),(1788,279803768576640410460558196758),(1789,15503441950),(1790,9150512868060786516039),(1791,864774697848676383),(1792,711652310518341665),(1793,842274847291859101),(1794,711654513232846881),(1795,14362239062),(1796,9150512885652569923662),(1797,113262785183791),(1798,869295894494961809),(1799,7895891089862395871265),(1800,810742502202146832),(1801,54408008319310178454085665),(1802,123314123386405014953541657),(1803,1116978477548707933),(1804,963853891463290969),(1805,1058470170803527819),(1806,869295894964707473),(1808,9150593984536695742522),(1809,846779545692659869),(1810,927847080649941023),(1813,12483493912),(1814,102264246083600),(1815,72846082662024456953004192),(1816,1523895),(1817,129206576603207),(1818,188030850195478),(1819,869295894494912657),(1820,73146506061251926152855568),(1821,5030631860934444735308793803636880),(1822,9150548933144977547322),(1823,8412728714191080464529),(1824,16241655967),(1825,8855504637700055998634),(1826,711654511353274393),(1828,8634040080387332194393),(1829,106114751733806),(1830,7158178974346951868550),(1831,133056678985903),(1832,837748700830187551),(1833,1090000316399501390),(1835,8928940288138948984946),(1837,299615645461891771488432029721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c1528d850ffd 0x11454580bb0f5a 0x1e1c0bf8e3882b7 0x56c1c4826d06d6) (w 0x1140bd8a8b01f6 0x3ee08180bb0f5a 0x5fc39e82ab0889 0xe1c05d87ad0f0e)) (q (w 0x2ee0bd80fb0716 0x2af43ff85130599 0x2db45e185630532 0xe1c13380bb19de) (w 0x21d445d80fb0716 0x11401188ab02f6 0x2ee2858786808b 0x5da07dc17b14fd))) (q (q (w 0x5ec07d81039cae 0x604677878682b7 0x21d445d815b0f5a 0x11442880231156) (w 0x9b65a688d082b7 0x1cf40c58aff0f59 0xb36022885102b6 0x47408f893d0d89)) (q (w 0x5ec0cb8787059a 0x56c39e818b0f5a 0x2c4208ec04510a2 0x2ea0adc5271b9a) (w 0x214408e87630326 0x2ee01188ab008a 0x47e02a811f02bd 0x2ec29481cf1801)))) (q (q (q (w 0x1eb439e878702b6 0x1d8c0c3819d0326 0x22ac0228851023a 0x21d445d817b0046) (w 0x11621c88e68047 0x2ee2ee867b0575 0x47634f83d505ad 0x32d20adcabd0a59)) (q (w 0x18644d4415f86ba 0xf941ef8a94839f 0xb5e09b84f6859b 0xd321eac98d0949) (w 0xbfa161c2c3013a 0x11cc50642ff848e 0x2914523800c888b 0x300c0bc4497848e))) (q (q (w 0x13a65ef87ce8937 0x240a13ec27d0069 0x14d2290c0b902ee 0x51a29ac5d10e0e) (w 0x2dc08341479576 0x2fc0c38980816f 0x178e6e088428bbb 0x186626280c10949)) (q (w 0x33e2120c2411aad 0x1a7e6bd867b8bea 0x14743698693155a 0x10c43bd88a10336) (w 0xeac27d889510ba 0x25a43ab470786e2 0x6640c888451122 0x3354619476b832e))))) (q (q (q (q (w 0x2d7c3cf47ef92b6 0x1d1c4ad48e78ef6 0x256a3a3cbb3191a 0x1e7c5498bb316fe) (w 0x27a468d494b9122 0x53c07b494d82f6 0x279c44a885d02a6 0x25343cf817d0ef6)) (q (w 0xc8c3ab89d505d2 0x5ec68d835f070e 0x1dec701879e81ef 0x3dc44881950312) (w 0xd7c1c383230eae 0x1e7a07bcd1b02f6 0x654448817d198a 0x1d5c1c483630ef6))) (q (q (w 0x1f24155838b0652 0x5ec68d8cbf01ee 0x4cc02f807e829f 0x22443cf8a83029e) (w 0x1dec3ab819502fa 0xe2c1b18329046a 0x1f241558bfd0712 0x5ec68d8cbf01ee)) (q (w 0x6044a5875681ef 0x211468d81930336 0x2d7c68d414f81ee 0x8d60a7877b02a7) (w 0x211411a8cf10f3d 0x1d1c3cf423581ee 0x22440d0818f0eae 0x21140a7877b046a)))) (q (q (q (w 0x333207bc0f71a36 0x6343cf817b190e 0x383c39881990ef6 0x1e7c49e80f71122) (w 0x5ec4488e0f031a 0x24f20a7c0f70e62 0x1fec332423582f6 0x14a420c8d1b06c6)) (q (w 0x225442e8abd0e76 0x1cee09f814f02f6 0x62c4228cf71991 0x3dc39882350f3e) (w 0x5fc49e879e846b 0x1cc40bd82350ef6 0x54c3cf423581ee 0x1d5c0c881850ef6))) (q (q (w 0x53c07b8731046a 0x644697877a82a7 0x3dc398809b0eae 0xe2c1188153029e) (w 0x158a04dc17b063a 0x6143bd87570e76 0x1cc404d879f02fe 0x1d5a04dc14f01ee)) (q (w 0x5fc0c8879f140e 0x1cc404d8cf30ef6 0x39a04dc14f01ee 0x26e0bd809b0642) (w 0x6143bd8e230f3d 0xc943ab8dcf0322 0x3dc3988895065a 0xe241c3822f1a36)))))) (q (q (q (q (q (w 0x2f3c4ad423582f6 0x346c0a9817b135a 0x1dec66a834a863b 0x373c18e879f02fe) (w 0x3dc398889514f2 0x8bc04d8d1b02a6 0x8d40bd8389070e 0x5cc05880ea846b)) (q (w 0x1dec0c28cd50f3e 0x8d4191876b0eae 0x3dc398817b070e 0x26e04d8d1b02a6) (w 0x26b4058c9a312b5 0x5fc0c8879f0eae 0x346c04d83630ef6 0x54c07b873102f6))) (q (q (w 0xe8c5888ca48137 0x65c0c588e682a7 0x53c04d8d1b108a 0xd204dc0f70e62) (w 0x4b468d40f797ea 0x8d61948664829f 0x33ba18ec3671b75 0x35ca190c89510ba)) (q (w 0x116c043436787de 0x168c28f445b80b2 0x1a24363860906f2 0x158e328864f120a) (w 0x2414303861d1141 0x227c4cc83790d1a 0x10b4040805909ba 0x225442e851f0a36)))) (q (q (q (w 0xc8444881b90136 0x346c11a88450072 0x112443f45a384fe 0x1a4c49b80731332) (w 0x225442e85a30da6 0x211401c81b90136 0x1fc43cf8d1b046a 0x17a455244498536)) (q (w 0x32d449b834f1332 0x168e4228d1b0136 0x147c21683670101 0xac2d1869112ba) (w 0x43405a80af01de 0x8cc3f88449021e 0x225442e829b045e 0xc8444881b90136))) (q (q (w 0x346c11a803903e2 0x2bc2d14367829e 0x26c49b8305021e 0x3e411c4449908a) (w 0xf9c1ee820f005e 0x2d405783b503d2 0xb6c2de81d8841f 0xbe417d803f003e)) (q (w 0xdd444f8a6f122e 0x41c182832f0172 0x112401a820f021e 0x26c44a885b10ba) (w 0x1a4c0f88335101e 0x10b448c86d30d0a 0x83e68d8235108a 0x266405a844106e9))))) (q (q (q (q (w 0x1b641f284dd076a 0x24643698693041e 0x1fc216805500b2 0x225442e8367010a) (w 0xc8444881b90136 0x346c11a88450072 0x2812107c79f029e 0x1b6426e81611332)) (q (w 0x211404d889510ba 0x1cc3908034865f 0x1a4c197810f0456 0x246405a887f0da6) (w 0x214216846108aa 0x83c44d869d08b6 0x22440dc889510ba 0x211401c81f10642))) (q (q (w 0x1e7c0a78d1b046a 0xfc1698628841f 0x1a1417c82fb003e 0x13ec28e89670da6) (w 0xdd41a7825b02c2 0x7c324432f86f2 0x19f40b582f905f6 0x10b419786890c9e)) (q (w 0xc1411780b9010a 0x1f1c449810f020e 0xcd4407809b10b6 0xc8444881b9027e) (w 0x8d44228039043a 0x12dc3cf814f1a36 0xf740174235841e 0x15402c81e9076a)))) (q (q (q (w 0x3e4117822b00fe 0x2bc05a80390372 0x8e402c8a7c805f 0x24c4688422b80fe) (w 0x8ac14d87f10473 0xbc08680ef0052 0xe40dc889510ba 0x2d410784b70f3e)) (q (w 0xfba017c235015e 0x4340f483b50056 0x8bc119805500b2 0x2bc01780850102) (w 0x83c25b8235016a 0xe40dc889510ba 0x363c6e9402f9a12 0x2d0468d831d112a))) (q (q (w 0x53c68d802f063a 0x2bc121895a841f 0xbc18e805702ba 0x8ae0dc814f1a36) (w 0x1b6428d84230109 0x1fba11ac4fb096e 0x1f24059815d00aa 0xbc18e81b9029e)) (q (w 0x1f22115c22b1a36 0x53c0ae805713ce 0x346c017831d0372 0x21144cc82348487) (w 0xc9c1218c410cca 0x57420e80570f92 0x26c44a885d02c2 0x346c017831d1122))))))) (q (q (q (q (q (q (w 0xc40dc8321029e 0x8e4040414f8456 0x2d405987c900ae 0x1e7c44a885d029e) (w 0x1fc468d802f0e8e 0x8ac01881b9041e 0xeac1f280b6805f 0x53e0178756816f)) (q (w 0x30520aeca5d04a1 0xd843e44161847e 0x264447641b986be 0x1d5c407879f1206) (w 0x8ae4af8cc6841f 0x177211ac26b1461 0x6e41c342398512 0x9ae0d98e0d0487))) (q (q (w 0x26c3ab87e91301 0x2ecc05843218512 0x24da193cbd7035a 0x1b4c2f486931332) (w 0x1e2433084fb0a3a 0x4dc0bc80d512b6 0x1cc4221806910fe 0xdc41908bd7064e)) (q (w 0x1fc440782030136 0x1a1453943219a36 0x1414450432f8c82 0x110c19786d30a3a) (w 0x2e40d987310516 0x27ec0bc81750ef6 0x90a197c09b026e 0xcbc42242438556)))) (q (q (q (w 0x203c1018d1b0642 0x79415d43218fe2 0x243c33e81d705ee 0x79614489370d12) (w 0x15ec2aa85610779 0x16ec5a7432f8afa 0xcbc44c81e507fa 0x18b433586790d46)) (q (w 0xbec11d80c51a3e 0x19f447789cf04e6 0x24dc344868f121e 0x152c04d885b0f8e) (w 0x21fc037806b0406 0x343a062c28900e6 0x3144cc832f9c0e 0x1e7c4078335108a))) (q (q (w 0x31668d87f10642 0x27da121c2430715 0x7143ab83131c0e 0x10fc28e43678486) (w 0x257445085051772 0x261417d8c790d06 0x1dec3ab890306ce 0x31412181bf038a)) (q (w 0xc843cf8cc700de 0x216c3e388931a36 0x1fc440782030136 0x90e0e58242818b) (w 0x331c190c1371989 0x1d5a1b3c7f10486 0x5d405c81b11302 0x7921dec09b02f2))))) (q (q (q (q (w 0x79631a866b0cf2 0xa2466381370779 0x2e44c043bd908a 0xc9c0bb83dd8eae) (w 0x241a193c09b036a 0x12dc271889f1332 0x1d5c22981c70a56 0x1e7c039823910fe)) (q (w 0x211414483bd064e 0x346c062889106ce 0x1fc440782030136 0x225c2f88d32818b) (w 0x225c2f88d7a8473 0x53a062c0c5064f 0xb2a0a7c77b061a 0x13845794367814e))) (q (q (w 0xf964e687f0877b 0xf9e13f828b1959 0x4dc096820f0ef5 0x2a241a381110572) (w 0x83e68d80c5060a 0x331a1f7c32319e9 0x2c2211c1af038a 0x32fc6638b77127a)) (q (w 0xfbc68d87f10846 0x91469440b1818a 0xfbc4508d1b0162 0x80c19340b1818a) (w 0x240a211c7f1101e 0xbdc17d82b9155e 0x203c139866f0c76 0x346c06283050fe2)))) (q (q (q (w 0x181221fc4230162 0x1c0c2af8c090c36 0x1a0433e889f139e 0x1f2444b82f70656) (w 0x2f7c2f8820f0572 0xc1440784e9068e 0x2c468d88a1018a 0x83e21f823b0846)) (q (w 0x183c21689bd1131 0x1a0c282895d0a3a 0xbec43f88910ef6 0x240c66981cb037e) (w 0xa2c1f383890e62 0x2c4211820f04fe 0xc143f8880f0136 0x1812058c8a1018a))) (q (q (w 0x249438185510cb6 0x240a107c6810cfa 0x83c17d80b91692 0x183c2f888970abe) (w 0x1f1c4498d7b0c1a 0xfbc4508305101e 0x2ff444f821d06c2 0xdec68d81b906fa)) (q (w 0xbea145c0c50162 0x302437c86850a42 0x17c41418593112e 0x1fc44078d7b0516) (w 0xd841f788a1060a 0x6e41be8bfd113e 0x314058837b1a36 0x2c410182388163)))))) (q (q (q (q (q (w 0x2c645087f1101e 0x104047801d03c9 0x108c13982f705f6 0x1834307890f0cfa) (w 0x211414489370d12 0x31418288a10162 0x26c42d87c70fe2 0x2c668d8335101e)) (q (w 0x1a4c1ba82d30c65 0xa342a086050e1a 0x15e42a840c5851e 0x1a2434788ef139e) (w 0x227c2af80c506f2 0x1f1c449808f0bd2 0x225c44c889d0136 0x15445128c0883cb))) (q (q (w 0x157c47789cf018a 0x339c4fb86890d1e 0xbec04781e50492 0x26c19a889705ee) (w 0x339a062c8930f8e 0x1a246f181e58492 0x19ec04d80c50cfa 0x2c4407889d0be2)) (q (w 0x1622062c8451a36 0x381c06242398e0a 0x280454683b4818b 0xa2e5b181cb1552) (w 0x172c1a389a104f1 0x9c42d0833518b6 0x2c46f181610492 0x1a62146cd1b018a)))) (q (q (q (w 0x168462d82d38ab2 0x316c35481610492 0x378c146824902c2 0x31468d85a10162) (w 0x346c34c80b0818b 0x2c66f180c503fa 0x9e2062c2250acd 0x242455642258b5e)) (q (w 0x17fc04d88451332 0x54e0de8152851b 0x7c40fa8a310701 0xde41ae814e8657) (w 0x53e407809b06ee 0xdee3bd812d1569 0x1b9a1bec137198d 0x1a5c2e843e78862))) (q (q (w 0x226415c852f0e26 0x23bc30782f70aa2 0xdd410186890cfa 0x15b42b98999112e) (w 0x203c04d885d0ae2 0x226c4508d7b112a 0x108e422855d0162 0xaec1df86950ced)) (q (w 0xbdc17d8551011e 0x183c4f2843f8406 0x1106477867d0b76 0x14bc3e482611775) (w 0x80c21f8551059e 0x15742dd85f1112e 0x183c44c88ef0cfa 0xcd404d8aad0d12))))) (q (q (q (q (w 0xc743bd88451142 0x35ec40784230cf6 0xd3c68d80b11136 0x1d5c5a18cc68847) (w 0x15c444f83130a62 0x226c15682370716 0x10fa224c80f0162 0x18ec36f86050bb6)) (q (w 0x30745dc445b920a 0x2d940db84e39122 0x71427144e98136 0x13a4663809b0486) (w 0x203c224845b0d96 0x22846bd85bb066a 0xe2c2b8889f0aba 0x225c1568d1b046e))) (q (q (w 0x90e058889b0ada 0x6e41b1877b0c1e 0x108e68d88a10846 0x108c01a8c2f0371) (w 0x187402844499a36 0xa341e885650bb2 0x192c2f489f70aea 0x1a2c297811111de)) (q (w 0xb3c2c48ae90d12 0x16bc5c283770e62 0x9e413f82a319c6 0x216c3e38893112e) (w 0x35ec2dd880f0136 0x1574058889b1142 0x9242248845069e 0x108c01a8b351132)))) (q (q (q (w 0x17c468d831d0ef6 0x8b413b40519af6 0x22641248051053a 0x346c2118035166a) (w 0x1dea028c0b11136 0x227c0dc831d051a 0x346c44b856b0ada 0x157445080b11136)) (q (w 0x1a32116c0510ba6 0x21144cc837508b6 0x16ec19a880f0136 0x227c68d88a11af6) (w 0xd8c121877a863b 0x179c1d58575063a 0xbbc1a7855d1a36 0x8b6116854b00a2))) (q (q (w 0x99c4e9840d0b35 0x15bc2ef87c9076a 0x217444c822d0ae2 0x35ec058889b112a) (w 0x2284307805105de 0x9e41248de2845b 0x8b401a8ce30487 0xbbc68d80b11136)) (q (w 0x28b45dc405180a2 0x6a44488c1d0ef6 0x227c04d81b7035e 0x7144a483e48353) (w 0x346c058889b07de 0x1fc410189e4845b 0x17c419542ef8b76 0x279c088898505de)))))))) (q (q (q (q (q (q (q (w 0x1e7c11689030666 0xe241c283050352 0x22846bd880f0136 0x157468d80b11136) (w 0x110434441a980a2 0x26c1468aad0bb6 0x22846bd8335101e 0x8b6422855d1a36)) (q (w 0x1a34220890519d1 0xbc3988d3d0d12 0x203c04d822d0ef6 0x346c4508d7b066a) (w 0x46a146c8450aba 0x5ac17c803f0126 0x181438686570d0a 0x2ab458686470c3e))) (q (q (w 0x46e1ba83171a06 0xfc00f85db03b1 0x5ac17c82fb0c0a 0x1a34327867d120a) (w 0x224c02e811b0d12 0x203c04d885b0f8e 0x22846bd85bb066a 0x211444f855d1a36)) (q (w 0x8b43bd405d9332 0x14468d83490242 0x2264122895e8237 0x46c16087c90c1e) (w 0x22846bd805d0f3e 0x266444f80511a36 0x1764cc889f051a 0x9e412485f10701)))) (q (q (q (w 0x6a402e80351292 0x346c058889b1af6 0x83c384843e8237 0xc741ad83590c3e) (w 0x226451887f10406 0xe1442289990c1e 0x8742b68237112e 0x1f1c449889f0236)) (q (w 0x35ec2dd8335101e 0x346c058889b1142 0x31ea08dc0510aba 0x17a408d41a987f2) (w 0xdf41a4411b9af6 0xac4107c7c90582 0x226c6bd805d054e 0x8cc0288d1b0162))) (q (q (w 0x34a202ec32f0236 0x338c16083470492 0x14408d805d006a 0x2c444d88a11af6) (w 0xb451440519a36 0x256c033887f0d32 0x4dc09c813b0f3e 0xb0459a889915d2)) (q (w 0x1cc46bd8d1b19c6 0x176058889b0546 0xa9c15881b9041d 0x2c444d8d7b055a) (w 0x46e02e87f11a36 0x243c1938c6f0dd5 0x7d4159814f0d12 0x346c450880f03e2))))) (q (q (q (q (w 0x211402e87f104fe 0x34f411e41b98236 0x1b7c34486db0dd2 0x874337890f10e2) (w 0x8ec6e786eb0cd2 0x1f1c4498203068e 0x1cc413f88950136 0xd32107c89b0d3a)) (q (w 0x19a411d8cc70242 0x83c1a7826706de 0x226c450809b0d3a 0x83e101884504fe) (w 0xbdc00e808f0fa1 0x10433e869f05f6 0xd3c0a786690d12 0x7d416781b90566))) (q (q (w 0x216c3e3820f03e2 0x35ec2dd83350136 0x9fc68d80b11142 0x46c4228de30aee) (w 0x1fc440783270406 0x19ec17b401d80ba 0xd3c1bb86890cfa 0x10615c88450136)) (q (w 0x26c334823b0455 0x34241ee81788373 0x83e04d8cc70242 0x1040dc835d0ef6) (w 0x7416082a90083 0x46c42283270406 0x203c13f805d0fe2 0x226c4508d7b112a)))) (q (q (q (w 0x10200ecd1b0162 0x27da020c3710406 0x53c344867d128e 0x22846bd85bb0082) (w 0xae440782031a36 0x224438384448083 0x16e4216846108c6 0x1cc3cf889510ba)) (q (w 0x1763988ca710fe 0x226c68d8041050e 0x740288d7b0162 0x9ac5a189028083) (w 0x203c17b82fd060a 0x46e68d80b11136 0x147427d850506f5 0x22420a7c42d0136))) (q (q (w 0x25742dc814f08c6 0x226c450811b0d06 0x740288d1b0162 0x11341fe891e8237) (w 0x22541be806910fe 0x46c2dc8de30e62 0x226c15c8041108a 0x740288d1b0162)) (q (w 0x83a020c80f0406 0x80c03a811b850e 0x4b4499884500ba 0x10b428e85050ef6) (w 0x35ec04d86d30b72 0x346c058889b1142 0x176407801d00a2 0xdd4669834f10d1)))))) (q (q (q (q (q (w 0xbc43f8757061a 0x2c444d809b194e 0x203c00e80511a36 0xbc08d8730805f) (w 0x1a4c40782031a36 0x1dec33d8aac805f 0x35ec04d8845005e 0xbe02e86931142)) (q (w 0x46e182826b19a5 0x2e466981b31691 0x344c43f811b05f6 0x80c02880b11136) (w 0x337a08dcd1b101e 0xdf41a6858300d2 0x225442e860f1132 0xbc08d85b50e62))) (q (q (w 0x226c450805d0d0a 0x740288d1b0162 0x1766478d16805f 0xbc44884630b71) (w 0x226c028801d0082 0x174398411b8162 0x10401788910236 0x7402880b11136)) (q (w 0x90a017cd7b1a02 0x346c01787f1003a 0xbe5318526803b 0x150c380857f14d5) (w 0x1c0c55f40418e0a 0x8bc6e740518d12 0x15a202ec389070e 0x2c61238b810be2)))) (q (q (q (w 0x46e29a870f1419 0x20820a7c4c10a3d 0x26d20dcc8050c22 0x27c4d940b18162) (w 0xe7c2368b3c841f 0x26e44c68db30946 0xeec28f86c70c2e 0x96c16c89ee843b)) (q (w 0x22c07982230032 0x103a111c0f506f2 0x8ae213842907be 0xdd2116cde90709) (w 0x23cc1ba42238446 0x20ec18788228467 0x90e6ff8846847b 0x20a135cae90069))) (q (q (w 0x13d2041c0d9049a 0x1714146c3490e1e 0x39a159c5e90b8e 0xa2413940e78bde) (w 0xbbe14e8b7485b3 0x129c254848108dd 0xc762fb889c862f 0xff46914327819a)) (q (w 0xcbe0d98c928657 0xa9e15382ad1785 0x2a32156c4cb13ed 0x2a644a341bd837a) (w 0xb7c02e4333861e 0x17043eb4359870e 0x157c370437b8b7a 0x54603e815086fb))))) (q (q (q (q (w 0x106a1cfc30d05f5 0xa5c07643dd8db2 0xaf4102827707bf 0x1e840c3824287cb) (w 0x1d9a121c6d10eb2 0x70469843ef9af2 0x2222207cb111442 0x49c451441b977a)) (q (w 0x108e1248588824f 0xe2a21fc2a50715 0x129a220c1cb053e 0x112626084458186) (w 0x111c05485570081 0xea41d785c307ee 0x12e001804a8083 0x1512054cda7111d))) (q (q (w 0x1a4c65443f788a2 0x116e36e879c889b 0x246a230c13b0d89 0x4dc071446d897e) (w 0x118609c84608903 0x146a271c66d126d 0xa8c2dc44e9897e 0x14c62f68be08a43)) (q (w 0x12922a0c2130069 0x9922b0c8991c92 0xf5434442658a8e 0x1eec412862e87ab) (w 0xce401f80190282 0xdd404580f501e6 0x1b0c34986570c8a 0x3040c38aa3094a)))) (q (q (q (w 0x5062fa88d08183 0x1ca22b2c5e911a1 0x197c3b9879702fe 0x1e3c65e8ac28acf) (w 0x97c09681370646 0xe241a4834700ba 0x37922b4c17b070e 0x15ae13889a70532)) (q (w 0x1d7c0be89e91915 0x5ec3c186c90652 0x15b61b1836106be 0x26943b389e91c89) (w 0x15ac1c5856d0c1e 0xd8c1b0835f02f6 0x4dc53f87c08adb 0x26943b38e450adf))) (q (q (w 0x322a2b8c36302f6 0xca43af817d0ade 0x15c430787830d92 0xd8c1b0835f02f6) (w 0xc84645456f9bc2 0x1ce40cc817f114e 0x37843c186c90556 0x22bc19087b08ae3)) (q (w 0xaac3a0819902fe 0x15c4307878b0fc6 0xd8c2b6856f0716 0x37840bd835f06c2) (w 0x7e42b5878e8adb 0xe241a3856904be 0x97e6f0817b0ada 0x5ec0c089e90f61))))))) (q (q (q (q (q (q (w 0x1d9c67787408ad3 0x63c0c3818b115e 0x15a43c58acb1916 0x5ec43e88c310aa) (w 0x2bd22b4c25f1bc2 0x4b45658c8b1876 0x21b445a8de102f6 0x15b612f85690c1e)) (q (w 0x26ac5d98a7f0dd9 0x65c645875f0e72 0x15b43c181810326 0x5ec2b4860f109a) (w 0x63c457425f84be 0x15a657a860f10aa 0x47a1d2c3af0749 0x19345ee411f834e))) (q (q (w 0x8d611a84228adb 0x29aa1eecc4907b9 0x11441e3456f8a8a 0x7ee0fd8c5e878f) (w 0x2da062c53d0189 0xec402040b787d2 0x125e09984968083 0x222041c00b0105)) (q (w 0x3c19540898bfe 0x15c62f9801c8657 0x97c0a088d10592 0xc3c2f488d28ae7) (w 0x193c34483750aeb 0x1e0c40c835d0ae6 0x504468884d11aa 0x3784096811104be)))) (q (q (q (w 0x31414481d48af3 0x2ec425484c30a9a 0x198c15d8489012e 0x79c32c86770df6) (w 0x3346558d55043e 0x96c1ab85f3003a 0x2384187837906ea 0x18ec4c386890aca)) (q (w 0x15cc328864f120a 0x1e2c41087e11182 0x5042bc860f10aa 0xcd412f88d10b76) (w 0x308c00b812d0222 0x79e6f0813b0272 0xfa429a82eb0131 0x14ac276850714c6))) (q (q (w 0x13143b381c90a4e 0x2446884b706fe 0x378409d81391846 0x87e47088c30942) (w 0x96e0e48a430a4d 0x15340ea80730415 0x1974237809705fa 0xe844d486670d6a)) (q (w 0x146c28184831b22 0x12645c4409787a6 0x7560e4825b070e 0xc4c3b38097115e) (w 0x180c3038227060a 0x262c23585350ba6 0x16ec470821f094a 0x5c004825f11a2))))) (q (q (q (q (w 0x1b1c31d890503ce 0x19444c38e350c9e 0x4ec09c8c230ae6 0x1e2c25080cd0222) (w 0x17a44608de1025a 0x3674303409791a2 0x72402e420b894a 0x7fc10584bf114e)) (q (w 0x275c1a3823f006a 0x5040fa825506c2 0xc1446988b5066a 0xca4191800683ff) (w 0x29c42e98534843f 0x89e2b0875f08d6 0x32ac6aa81ff043e 0x2412f88d1060a))) (q (q (w 0x234c45a80cd0942 0x128411388d083ff 0x96c453422791a6 0x181c12ac4b7097e) (w 0x229a12dc8d30ba6 0x2ec425b84bf129e 0x14d4175c46b09da 0x1284468822704b6)) (q (w 0x234a113c8d3019a 0x754453425584aa 0xbac29a82551772 0x7fc11383130ebe) (w 0x183c3c1856511a6 0x18ec4c386c7012e 0x15cc328864f120a 0x4b4088825f11a2)))) (q (q (q (w 0x4ec09c8c230012 0x25e2508de103ce 0x3784468828d0a69 0xb3c6a341d590fa) (w 0x8431781d9027e 0x193c1648093007e 0xd3c1ba8a3f0d12 0xcd442a830f0692)) (q (w 0x24e3f0887b019a 0x269404c83e914c5 0x7241a485270a56 0x21f4461809303cf) (w 0x24c30c87668127 0x2ec425484b706fe 0x296a049c0cd0942 0x79e0f38855061e))) (q (q (w 0x12dc1bf84c50ece 0x7fe43e88c30942 0x79e43e88c303cd 0x19c3a081c71601) (w 0x103420983f5111e 0x298c1fd84f71846 0x230c0f384e1157a 0x1b0c349847b10fa)) (q (w 0x12840ea846b0126 0x16ec6f0809711c2 0x97c0a08b0b11a2 0xb5400c81d883cf) (w 0xc4c3eb80f5162e 0xaba113c03f019a 0x32ac58b8607003e 0x91c4014255807e)))))) (q (q (q (q (q (w 0x378400b806f1846 0x18dc37e811c84b7 0x44c27f825b0c6a 0x2154499834d0f16) (w 0x147c2048255061e 0x1d9c0f388af0a36 0xb2401f81ff044e 0x191434286c70e06)) (q (w 0x1b0c4c686930cae 0x754235847b0126 0x97c46885bb11c2 0x25c2508de1066a) (w 0x1f8443d81411616 0xfc447240939182 0x3343248a3e823b 0x23442f4809283ab))) (q (q (w 0x1f040268b988127 0x37840398887069a 0x22d40a08b0b012e 0x9c4049860f10da) (w 0x76432782c883cf 0xc3c5568a3f0d12 0x17a41b288d30f06 0xcd446885bb059e)) (q (w 0xd3c307886b019a 0x23442ba81d483ff 0x18c43587d3066a 0x25c1a4825f069e) (w 0x183c6f081411616 0x7bc6da41d58126 0xc3c13f829111a6 0x193c344837506ee)))) (q (q (q (w 0x1c5409f81d50592 0x18445a81ff1a8e 0xd34130884d00c6 0x378404b8349069e) (w 0x183c12f81411616 0x17c446840618126 0x4fe15985d080c7 0x4fc23d8d611845)) (q (w 0x37841a6824711a2 0xb241878d9883ab 0x17a43c1811511a6 0x754364836503fe) (w 0x4fc23d8c23002e 0x18439c80630e02 0x183c12f88d1109a 0x91c1a482610126))) (q (q (w 0x5045858097069a 0x1860f380351bc2 0x11ec611856b17e9 0x91c4688701027e) (w 0x24c30788b50e2a 0xd341a4826106be 0x37840a08b0b012e 0x84403081e7006a)) (q (w 0x1841af87150ad6 0xd41a4834d04c2 0x24c30788b503ce 0x5045858de1012e) (w 0x1860a088d10ae2 0x234453386270f81 0x1846458137069a 0xf541ba40939bc2))))) (q (q (q (q (w 0x1d9c0618855061a 0x91c65b8c22812f 0x238208acde1026e 0x25e3b38097098a) (w 0x30c1ba88fd0ac1 0x183c3af884d11a6 0x378204bca09012e 0x46c46841d58642)) (q (w 0x378409b8a51155e 0x159404980611916 0x75408a80968237 0xd34585825f0f82) (w 0x322c557834f026e 0x24c00e8de100c2 0x11ec23585650282 0x5d20eac8d10236))) (q (q (w 0x754123815d0362 0xd3455782610282 0x37840308c8b026e 0x2e4360415d8126) (w 0x1f04026817903ab 0x322c09b834d04be 0x34d425f8de100c2 0x504049801d0aca)) (q (w 0x126a026c15d1a9e 0x308c04b835f0ad6 0x11ec0268247022a 0x742b2811b08d6) (w 0xd341a782610126 0x1846458137155e 0x5044688de11616 0x23405d404d84be)))) (q (q (q (w 0x3cc17c82d5091e 0x131406183131426 0x1c0c36186850c8a 0xe742e84061931a) (w 0x157c291408d8a6a 0x244a04bc2030127 0x131406040bb897e 0x45651987928183)) (q (w 0x46e3cb8b470f41 0xd5c01f801f03b1 0xdd41648cab162e 0x7e34986570d0a) (w 0x1d620aec1c30a4d 0x1eba0f3ce0518d2 0x265a0f7c7a115c2 0x27ac01a41ff8376))) (q (q (w 0x89e37b88428423 0x76212acc0b0ecd 0x37b4429425b85a2 0xa3608a87ae84bf) (w 0x236211ec23d1009 0xa4640d884f061e 0x396a157c4990bcd 0x22243aa888d1c12)) (q (w 0xc4c48a42b3910a 0x1dc41ae883c859f 0xa741ef42d5932a 0xb1c2c2834c85d7) (w 0x2fd44a043578272 0x13dc5d184f887a7 0x161c132858c87ab 0xf7e22886b684cb))))))))) (q (q (q (q (q (q (q (q (w 0x21321fac47311a1 0x104e52c83fb9b92 0x104c244c1371b95 0xac51483fa8827) (w 0x104c37987bf02f2 0x2124420848919b2 0xbf44c184a88827 0x123e46388888913)) (q (w 0x129440b80c30eb9 0x65c399449996aa 0x31e063877d108e 0x20ba24dce2d0e81) (w 0x210a261c8c10c22 0x20da276c84f0872 0x7dc41844ff8872 0x1e2a281c1f903e6))) (q (q (w 0x20c229ac7710c22 0xe442c8456183da 0x1582203c421080e 0x17a46f841eb83d6) (w 0x2214604888c8ac3 0x13f22b8c5a90872 0x13f628d851f086a 0xc4406780c913dd)) (q (w 0x15ce0968c3a8623 0x103e68c845f081d 0xef422fca630a51 0x15e60bf8dc48aeb) (w 0x213440c8a2b11a5 0x43417481068af7 0xaac01e8084821b 0xba615c804c807b)))) (q (q (q (w 0x15f63bb81811081 0x1c92028c4c500a1 0x318a2bfc8070316 0x16163d587af1856) (w 0x29b22c8c2890b51 0x116c42143a5874a 0x164e312837888b7 0xd241a582c100b9)) (q (w 0xc961928bf280bb 0x263433e85bf0949 0x2344160804c8693 0x1d640cd874e8b37) (w 0x64c3be45a38e86 0x278c16683b48b53 0xf5e1eb848c859b 0x2baa246c5370b19))) (q (q (w 0x5d4599893d01a2 0x250457445af958a 0x16f61de8a628b6b 0x2d822e1c35f1b71) (w 0x15fc3c945c586be 0x171e016862a8aff 0x23442cd83d318e5 0x28c44f5827b009a)) (q (w 0x10c449443d3938a 0xeac5fb8473027a 0x17d465888d0827b 0x177e03287988757) (w 0xeac6b78d250069 0x1f9a1d5c4810bea 0x1b544de86a908aa 0xeac2fa88d10bea))))) (q (q (q (q (w 0x1d940c387ae8757 0x88e03582228bcf 0x180e2fd83ab1c61 0xf8a302ca470069) (w 0x17ec3c443e38512 0x163416181e28c33 0x13e405081de8587 0x1864161834314a2)) (q (w 0x17d446883fd0c06 0x18965c781de8c33 0x23441fe86030586 0x26bc30c8c6b0bea) (w 0xb0e2fa88d10c32 0x2e74007813b17ed 0x4e46a0461987fa 0x32ea313c58d03c6))) (q (q (w 0x352c2fc850b0112 0x1fcc06f85ef06de 0x9140738a5109ee 0xb0c30c86270492) (w 0x17d4468860307fa 0x37c09c862481bf 0x23441fe86190c4e 0x17d46f886030bea)) (q (w 0x185c5cd86ec81bf 0x2962161c1e30f7a 0x1dfa301c0a1013a 0x60642487a50302) (w 0x29a2017c3bd005d 0x11449b461983e2 0x18967218588808b 0x149a11ac23518b5)))) (q (q (q (w 0x242a313c52919fa 0x69c5c84447888e 0x9ec555821a8c53 0x14073829f0366) (w 0x32e42e286a88c5b 0x92451882a118c2 0x2cac11b8bca8c67 0x8de624838b13aa)) (q (w 0x20443ac85231159 0x1cc4f487ac8c8f 0x1eb2324cc650ffe 0x1ffc64980730366) (w 0x107c45d86490c66 0x19266f888d10bee 0x16c46338a8b0709 0x4dc0968343084e))) (q (q (w 0xff42568b9b0b0e 0x37c46ba86491116 0x192e46885371176 0xd0c21385b10711) (w 0xff42568b9b0b0e 0x22ec6f886491116 0x12b632588d10a6e 0x85a11ac2490469)) (q (w 0x5e2324c4610492 0x83c165464b813e 0xd7c4af464d81ce 0x2964468464d8c9a) (w 0x39c3258bec8cb3 0x192e326833f068a 0x12b41ea83fd1921 0xe1415382bf11a2)))))) (q (q (q (q (q (w 0xd640d9873d0c96 0x22ec3268345067e 0x6cc1c342a78ffe 0xdc16582df045a) (w 0x83e10782a701ce 0x28c05386591ad5 0x28e10787ad0ffe 0x1cc4688bf71115)) (q (w 0x1eb43ff88751176 0x12fc5dc422d841e 0xafe2f588c8854f 0xbf4189820311ba) (w 0x23b4328863b05f2 0xe16073881d017e 0xe143b181c51b09 0x1eb415c87ff070e))) (q (q (w 0xb2c16f8037041e 0x1e1c08880e70146 0x264201bc22d025a 0x28e05f88ed0626) (w 0x31da107c4ad1139 0x32fc54583871c6e 0x1ffc032873d038a 0x19c40998102845b)) (q (w 0x40e11687ad035e 0x8b62938aa909b1 0x4dc0ba8bf7065d 0x1ffc43a88bb11a2) (w 0x28a43098af88597 0xb7e23088d10ff2 0x22ec16f8bf711a1 0x1cc39e888b10ea)))) (q (q (q (w 0x1ffc16587ad00ca 0xb7e1b18aa68597 0xab2115c22b0a55 0xab64558763184a) (w 0xd3463b858314c9 0x4dc55788c91632 0x282c3d683bb08d6 0x22744c680730892)) (q (w 0x146c46884ad0d8e 0x237a197c0e7103a 0x22ac156832f0a0a 0x40c01182cb0ec6) (w 0xf2156c7ff006e 0x14a437a8c770a12 0xab423181cb1662 0xb2c43a82df0f0e))) (q (q (w 0xcbe3ff888b1926 0x1c8a1c2c12d1265 0xab444588d10082 0xdc1c2878710ea) (w 0x26f43e040418596 0x10419783df08a2 0x1061658037069a 0x23441658cdd065d)) (q (w 0x10b4612851e865f 0xab444589bd041e 0x1b1c468832f1156 0x2fc0be816b0c9e) (w 0x10408881370f5a 0x39c40e83850f0e 0xb2c0818763006e 0x298c65240379be2))))) (q (q (q (q (w 0xcac53040418746 0x26ac53f86c48207 0x237425f831c841f 0xb2e69c88de855b) (w 0x244c584861f11bd 0x68418c84cb0596 0xb2e01b88510ec6 0x2b243d680bf0445)) (q (w 0x248c3c385ef103a 0x22e443987d911be 0x21442b081a10ffe 0x17bc40e4223806e) (w 0xdc4288223061a 0x1b4c34986570c8a 0xdc42881a10a36 0x88c61289f48447))) (q (q (w 0xb2c46e87630a2e 0xcbe695888a8447 0x27dc50580c30fd9 0x1cc3d68a0d08d6) (w 0xe8c10182be8747 0x214418684fb0ffe 0x234419788dd006e 0x88c2f7881d0ac2)) (q (w 0xafe3b182cb11ba 0x1eb43c3811111d9 0xcbe16b8c7b09ee 0x102c26384c9039d) (w 0x10e41048c430b26 0x15dc0d088b910e6 0xdc428828911a2 0xff419741cf8ffe)))) (q (q (q (w 0x273c4ae81cf1116 0x1a2434786910c9e 0xc3415f88d70442 0x158419a85ef103a) (w 0x237411184fb11a2 0x1d8c0d087ff0596 0x27b20e7c03710a2 0x8260d083190996)) (q (w 0x237427d832f0ac1 0x1a2432782090a3a 0xc344ec869112ba 0x1ffc01b88510342) (w 0x37c1fe881d1996 0x1cf43b1888b11a2 0x73e0e782c5039e 0x8260e78cdd1155))) (q (q (w 0x214418680df1039 0x161c50e86a88443 0x273c1fe85910b1e 0x235c11089d90d1e) (w 0x1cf40ce87ff0412 0x324c01b88510ec6 0x1ffc6498ccb0ffe 0x88671785288413)) (q (w 0x3902111c1371be1 0x82462887ad036a 0x222a15fc1cf1156 0x73c45582bf1792) (w 0x328a0e7c8d10412 0x134c13642098362 0x6c44f4426d957a 0xef439e80650f5a))))))) (q (q (q (q (q (q (w 0x73c43a88bb14c6 0x1cf215fcdf10ffe 0xafc68685270412 0x22ec43a81cf04da) (w 0x1a4c0af42098ffe 0x10b428e86d311be 0x82401188ab0ffe 0x9b627d803710a2)) (q (w 0xab42b1832714f5 0x40c46e86a9061e 0x22ac45d88390ac2 0xdc42882090046) (w 0x222c06f881d11a2 0xc146d242ad98a2 0x2324013889d0406 0x24a41e583c9092a))) (q (q (w 0xb341da826d08c2 0x1fe4514842717ee 0x22ac43a88bb11d6 0x214414481cf0412) (w 0x23441fe87ff006e 0x314444580df103a 0xf0c25d4027855a 0xf9c1d4844f152a)) (q (w 0x234443a88bb07fa 0x9c3c38d6b1be2 0x43a013c7ff0b42 0x26f4468426d82b2) (w 0xeec25f84a6855b 0x1ffc1568d6a857f 0xab422a8d6a855b 0x361401388d70ffe)))) (q (q (q (w 0x2ecc10740278ffe 0x9c3d681cf035a 0x1e1c0d28ac6841f 0x21441a9835d1072) (w 0x9c3d681cf006e 0x1eb468381ce855b 0x113439e4027804e 0x141428e820f0da6)) (q (w 0x22ac3ff80270f0e 0xdc42882090046 0x237c15688df085a 0x23440348e52804f) (w 0x9c3ff820f0e7a 0xde2ac86a8804f 0x2c57482ff0d79 0x21420e7c027048e))) (q (q (w 0xa8c46b420986ee 0x2e1c04e8ae8841f 0x9c5fd88750d8a 0x1a620e7c1cf013b) (w 0x2740e78a23006e 0xbea01bc8d1004e 0x1564602409d8626 0x9fc1508208839f)) (q (w 0xab626284448413 0x16c40e88d2d0399 0x104413c84ef0546 0x1aa411a842317f2) (w 0x9240a488751176 0x19240134149804e 0x9a0a4c1370292 0x32bc5e142098412))))) (q (q (q (q (w 0xa5414d8bc2858b 0x1ecc41c4295804e 0xc3c011802703ca 0xbfe0dd8c9c8597) (w 0x85610982150111 0x23446f88a31004d 0x37c1b38a58864f 0x10e4107432f91a2)) (q (w 0x83e20f80271a86 0x237c34886210c7d 0x2f0446b83770f86 0x8c01380750546) (w 0x1d61a7832704fe 0x99c0f8835f056d 0x234401385a1058a 0xc9c107807504ce))) (q (q (w 0x237c6d6851c80eb 0x1a445e1895d06ca 0x1d446b8209053a 0xd3c0118027041e) (w 0xcba03ac32704ce 0x85c2308ae905c2 0x222c1fe8bf90d52 0x9c468824900ea)) (q (w 0x1cf41d58d6880eb 0x118419382950f9e 0x1d44af87ad1682 0x7c601388d10492) (w 0x194431d8ccf05f9 0xaf440e80cd0592 0x44401184a103e2 0x257c3d683470572)))) (q (q (q (w 0x234403a8b410492 0x257c64041f1804e 0x9c46880750492 0x237426b810a8413) (w 0x942ee83330ec6 0x9c5e0869903fa 0xdc13f88d10046 0xaf45ef82e3103a)) (q (w 0x222c104873d052a 0x1eb40f8889d142e 0xd1c4af84610572 0x9c12480751682) (w 0x1d66f8832711a2 0x16920f8cdeb1071 0x194432789870d8e 0x83e5468e3a8413))) (q (q (w 0x37c401382d30469 0xbe40618762852b 0x1a243d6867d17ca 0x214418783791aaa) (w 0x9fc15081110572 0x8c5188b41068e 0x92401b80751156 0xb2406d42b7804e)) (q (w 0xdc01181110292 0xbac0e78276806f 0xdc5748b1d1786 0x214416586890c9e) (w 0x207415b8c7711be 0x17ac2fc82ef11ba 0xc7401388bb0492 0xde46881f1052a)))))) (q (q (q (q (q (w 0x37c206dc1c918f9 0x1aa401381cf846a 0x22ac22e81f1806e 0x234213bc8d100ea) (w 0x13bc5c1429583e2 0x5540a58b40856f 0x137c2fe414b856e 0x52c29284d1056f)) (q (w 0x9245fc8d751716 0x1d445582951be2 0x234417980370d52 0xada0a5c277004e) (w 0x21d445d8965187e 0xbcc01b80751156 0x73c0a582770752 0x234401b86a9004e))) (q (q (w 0x19c11187ac8297 0x13d444584630e7a 0x133423883c70a4a 0x7c438983b50bfa) (w 0x21d445d85ff14c6 0xdc35480751156 0x73e0a588d105e6 0x1d8c0e381b11889)) (q (w 0x1ac434981e5061a 0x149c1dd842d0842 0xfc426c888b0a4a 0x2fe44fb84111736) (w 0x22ec2b08a630492 0x1aa4464802310ea 0x52c01388d1006e 0x1d445581cf11ba)))) (q (q (q (w 0x18cc2b0402390a2 0x9c46880371176 0x8e01181cf11ba 0x13bc0a485b10a51) (w 0x31c41a38ae91c9e 0x92411a8599040a 0x23446f8842317f2 0x1d445580271176)) (q (w 0x207407380370d52 0x17cc1f740238046 0xde0348754804f 0x8a03ac5f311a1) (w 0x17a401141498be2 0x1d646858e008297 0x8a0e7c3710b46 0xe645fc41f18be6))) (q (q (w 0x249c58b4223873a 0x22a42af864684ef 0xa564568ba5114a 0xade1dd843b1571) (w 0xaf609b8bdb07a9 0x245c28f83490d8d 0x9e05f8026858b 0xdc38d42cb9206)) (q (w 0xac42318220806f 0xb4e1588b388443 0xe2a013c0271931 0x8dc5ea42e197c6) (w 0x250446842378712 0xb8e0058005009a 0x38fa177c1c30ae5 0x2f742b3818102f6))))) (q (q (q (q (w 0x15f4017431d97b2 0x6042b38bdd17b2 0x1e6c017432782f6 0x159c0c0817b064e) (w 0x15d2193cbd917ba 0x5ec3cd832f9802 0xc9c26d85670302 0xcba199cbdd17b2)) (q (w 0xc9c26d83330afa 0x2f742b3818102f6 0x183c462418197b2 0x2a41dd8c4b064f) (w 0xcce0e7874e865f 0x1e4a1a9c29f09c9 0x61c38d43659652 0x62c3a243a38e3e))) (q (q (w 0x233a0cec3a3033a 0x4dc41843a398ba 0xaac15281b302ea 0x1a40398e1117a2) (w 0x183c3a042a58f22 0xc9619285608757 0x8a1decc1f0f5d 0x17d401143c388ee)) (q (w 0xb061608022878f 0x8a1efc5d10045 0x250401143ef8a66 0x11162e780228823) (w 0x8a226c5c90045 0x11cc011444f8b96 0x11862dd847c88bb 0x8a239c47b0045)))) (q (q (q (w 0x16ec2fe44778b9a 0xb1e163802288f7 0x1aa223eca5f0045 0x2b7c01144958b76) (w 0x12b62f080228943 0x8a25dc5bb1699 0x16ec5c044c795ee 0x13365ff80228993)) (q (w 0x8a24ec5bb0939 0x16ec3e744d199ae 0x135e2dd8df089a7 0x143226cc5bb0e2d) (w 0x16ec6a2450d8b76 0x49609280228a67 0x8a2accd8f0045 0x2a1c01145639b8e))) (q (q (w 0x23604680228acf 0x20a145c28b0045 0x16ec35e40838b76 0x4fe09f80228ae7) (w 0x8a1eac5bb07a9 0xd5c011405d80ba 0x15f62e1802286af 0x8a2c7c5c50045)) (q (w 0x16ec1b345918b6a 0x8e09e802286cf 0x1ca209ec5bb0579 0x16f468642bd9b12) (w 0x96612c86ea8b27 0x168e21185b11461 0x9e40f182a10469 0x4be124812f0266)))))))) (q (q (q (q (q (q (w 0x125c2c084950b21 0x88c0b0854318da 0x4be124812f163a 0x2fbc0978c650469) (w 0x4ce1508236825f 0x1012097c12f00e9 0x15cc2c842378786 0x33ea2c0c2490446)) (q (w 0xf3625a83cd07c2 0x28521f0c5fb0f71 0xf865f783e1026e 0x1254211826f1705) (w 0x2d043fe85f702aa 0x4c5cb82e30b22 0x4be09b812f17de 0x8642c08d4d046d))) (q (q (w 0x2fbc1f082f3025e 0x2514058412f826e 0x2d62058c137025e 0x2b4a097c0030496) (w 0x60c3d441558872 0x2ecc5b442378f06 0x1e4c3a587250497 0x9be0c181950332)) (q (w 0x266a1f0c12316b9 0x131c40b86cf03e2 0x10b440d88211616 0x207c20a84fb0a2e) (w 0x2c0c40689d108aa 0x9c454f88210c1a 0x115454e44c78f26 0x2084306814a8b03)))) (q (q (q (w 0x20544b68811098e 0x2dea263cafd1016 0x1545bd45a5991a 0x28da0b8c1710102) (w 0x2dec0bb45b59766 0x16f616b81b88b77 0x10360bd8529081a 0x1d2c39284590ae9)) (q (w 0x10343c9817d02fe 0x1dbc0bd880b102a 0x9be1378810881b 0x10363b7817b081a) (w 0x6e2125c17b0495 0x65440883218642 0x11663b7824b0e96 0x1d2c4088abd1675))) (q (q (w 0x116439281910332 0x10343b7880b102a 0x20446868724881b 0x5f40c1817f0e96) (w 0x202c40a840d0f26 0x5ec137440d8ede 0x20542c9426f8ede 0xc8413744599016)) (q (w 0x205436c802e8643 0x5fc392817b1016 0x10342ba817d0e96 0x1d2c0bf8725102a) (w 0x5ec137880b02fa 0xbe19087930ede 0x64c3a5880b0b25 0x66c40881970e4a))))) (q (q (q (q (w 0x20543b7802f100e 0x2af4136852c805f 0x201c5b68c38832f 0x5ec0828b7b1bde) (w 0x37bc403426d805e 0x2cc0a68c3902e2 0x16402a819704da 0x202c40a8081010a)) (q (w 0x37ba042c02f02f6 0xe0c3dc880702de 0x5ec0ab814d015e 0x201a0abc02f00aa) (w 0x4145bd8def0716 0xbc02a817b02ae 0x370c600407b80f6 0x205420c807b157a))) (q (q (w 0x1ee017817b1016 0x2dea0abc3691871 0x55c4038def023e 0x43c08286d902a2) (w 0xbc0bd880b102a 0x37bc2da8afe823f 0x47c0598c39100e 0x21403d807f19de)) (q (w 0xbc0bd880b102a 0x2dc4095816480f7 0x205419183291872 0x3f4017817b1016) (w 0x2b146f740858202 0x8bc1738b22823f 0x144c4ed808702ca 0x202c40a840f1802)))) (q (q (q (w 0x47c1d7802f02f6 0x201c03d810101fa 0x4ae0bb8dee8203 0x202c40a8101157a) (w 0x201c03d80fd02f6 0x16455e811e8203 0x202c40a88070202 0x3f603d80fd005e)) (q (w 0x3f42f280570109 0x1ee2042c07b005e 0x41c057814d02de 0x154042817b16f6) (w 0x5646824055805e 0x33bc6f740fd816a 0x15c2f2880700aa 0x1ec017880b102a))) (q (q (w 0x2c8c117807e80ab 0x14444ed816505ce 0x5ec4058815081e 0x16946f74101805e) (w 0x15401783710202 0x1fa07cc07b01f2 0x5ec191807f9872 0x47e4968b7a8203)) (q (w 0x3e40408c011bde 0x202c40a8101100e 0x15403d802f02f6 0x204600812a80f7) (w 0x2d402a880b102a 0x2140bd807b020e 0x1fc40340f9805e 0x15403d810d01f2)))))) (q (q (q (w 0x56a02ac17b010a 0xec588805900f2 0x1ee51b817480f3 0x5ec5b888071bde) (w 0x15401c8031005e 0x10c4017403988b2 0x202c02a803b102a 0x3fc61c838280ff)) (q (w 0x216017817b0166 0x15c03b85e50705 0x201c042807f02ca 0x116401c824b1bde) (w 0xe6017817b00aa 0x24b41188b7b0209 0x2dc464e8c3d16ca 0xe4017817b070e))) (w 0xab 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,14362787926),(15,589388002770738417019819339684221330645021),(17,4766930821898994403359070255898738),(19,83566574952471),(23,100066027552801),(26,1425454),(27,927825095786094616),(28,819739254552182817),(30,524949448326766583789735116945),(32,8892357587951122907289),(33,9150666050926625734753),(34,279803768576604373966018437152),(37,1035945575932190859),(38,1917106),(40,1020135437826175645975857856537),(41,702645114417717281),(42,58337460017964237548077089),(46,68915893008025859866706034),(48,6957173539756478022558477596229657),(49,1917159),(58,1917143),(60,4624946521289065194346043797512329),(61,6715335506192367665206),(65,71031291804385585078034547),(68,1035928528602734689),(69,708186330525489717430808944659),(70,74962403881174953736159346),(72,465561775529117575319551556915063255744546),(73,36574175471421784959795225),(75,36574175471421784959868953),(76,66801121396443998319747208),(77,14362001441),(78,11437526291493953937430),(81,36572035410387666330664985),(82,14765605011),(84,15705161806),(88,118210050777247),(91,517519691585273118271856623762),(93,36574286124867380379582496),(96,460550267830307604527801688089),(98,277330306866150144393750085666),(99,1008911880117420065),(101,36574286156395326617550880),(105,1035941176475836487),(108,1058448728715944075),(109,68917073689727917956276377),(111,1695927),(113,100615985512583),(115,1581239),(116,963870386419859607),(118,1026919683100868776),(123,96768365748270),(125,10671448097),(126,37887561956879659780804730472117706893),(129,8670996659617236730030),(138,7084369466306188484638),(141,37222278495847171376844260680000602142),(142,12323339334091253866566),(143,5903674262249740099638),(146,58639839069350577887559794),(147,1031447472856350753),(148,58035339135439730027274273),(151,1058472368484507787),(153,8892384591956231446688),(158,7896116294039060602995),(159,8338874180054748971122),(160,1917111),(162,8265010643666361106462),(163,1116998272919207993),(164,1892466),(165,2039922),(167,12986944724889504055321),(169,8892357587951122882713),(170,34155733468823776722993184),(174,1013430876934512797),(175,96718677764131256539545629),(176,106115422871725),(183,720663361889706119),(192,105563720744993),(206,711652313672458273),(212,1058466872469971101),(220,12483739702),(222,1013430875927584921),(231,1008889883777048600),(234,61056436167810351817744416),(235,747805852612901954708832616486),(236,282270278373146871828672757766),(238,873790146729820294),(239,873792345753075846),(240,581900129672843494267743715462),(241,124804368777350),(242,96722736381154319414001696),(243,8264852999535111446559),(244,873791246241448070),(245,7158174462498772697222),(246,873797843311214726),(247,871584749322576784880501506073),(248,1761394),(253,1026919682832433320),(255,869290946961055897),(258,1085468127255675049),(260,86748064946293707244830742),(261,511841506800300719987525046715560516452374),(262,9150670557278186627245),(263,5030631860934666132269773872103568),(264,102815948218414),(266,824254950284402785),(267,127005338452103),(268,932341339932147846),(269,1035927981128999046),(270,1271282688770091462077457424766480533688680471),(271,8412584594056007590023),(272,8892344060109743456401),(273,129205704024239),(274,1085497817961980074),(275,4178651781483321457139046485983264),(276,864776896872423488),(277,8412728729037709107360),(278,616563056637863142515623067793),(281,19647258430245742634549270),(282,1080993118353318063),(283,8633787881006215995425),(284,136905037275306),(286,9150449853955188408377),(288,129204361732241),(289,1008911880251703329),(295,8670987639222433071242),(296,1053937981860438154),(297,1053944579064422538),(298,15704719384),(300,91277921235013572783104045),(301,282270278373169389826809610246),(303,9150593972440189042721),(306,1058470170803470504),(309,1058448728715903022),(314,96768768688167),(315,13909236875534600126495),(318,11409866798),(325,579424855459301734268649218162),(326,9150449851754554531870),(328,9150666030035837517881),(330,5030631862445970836595770831593519),(338,62266800964111105634140207),(339,106390084357094681826557981),(340,8892357563211104788625),(342,12618117929805699014681),(343,136355885293748),(345,41210936217151951820151936521968410656),(346,7121285482350571135129),(347,255044967790932804960025493521),(349,11289920815357093109778),(350,9150449851753615007760),(351,103367622153040725921095702),(352,102816485367922),(353,7637789809514732667014),(354,20106906153538239719257918478580187158),(355,102816350888050),(356,10551929453568162258970),(357,6715326495137976279063),(358,8670996654669434552514),(359,299615645461932311582196629529),(361,1085473625417703569),(362,102265050898493),(363,120959836577951),(364,11142342363015744405542),(366,127004197232670),(367,1085473625619013777),(368,869291496851185824),(369,128655881101459),(370,134702725243050),(372,1916979),(373,8892357563211104788655),(375,8412728714193295335581),(376,123709018079389),(383,869290946692620441),(384,71032730821583759226257542),(392,164713282704414588596787910232872816140298),(395,103375628089502813068115986),(397,15436562534),(398,873803891430621217),(399,1008918480274292890),(402,136902151151776),(403,128658296512614),(405,1058471271925932171),(407,1053968770467029063),(409,1008911879848075288),(420,1022573837773095336522956595222),(424,11806208973589243494429),(425,9187347839653445312657),(426,7084252354570109820987),(427,1099007514245226610),(428,8412584595705744941216),(434,927841589400830006),(435,950359589014364275),(441,11806425149670160793647),(445,4464630027627306311705),(446,299615645461810701747874029590),(447,1008923972597653593),(448,74962293200719305290121384),(450,106115422896285),(463,11437274089914821189654),(464,14794739153262386675778),(465,9150666053128802877545),(466,596758131887771846591286796482),(469,9664552976),(476,3579060206902842753046),(478,9150296712870456139806),(479,194621209395299),(480,118211460325577),(481,14430134386),(482,132505044328583),(483,1499250),(486,4888630232188051152108594956255366),(487,1035945575462789254),(489,8412589098755415203985),(490,963881381267652723),(491,136128400686889749762659555718424179056646),(494,1085489020795371696),(495,1099002567986659442),(496,15100797085),(497,279805884528870633537433624608),(498,596756014607177867081553363110),(499,71032804550012162618646685),(501,1540347081171591238),(503,129208120270962),(505,34156139369260888915304480),(506,15705219283),(507,132506520920271),(509,15705047104),(512,1058472370632253579),(514,1053957775351300234),(515,6774587281134563385326454354542662),(519,75264044999724857205956753),(520,7158178972145177116786),(521,113812339679296),(523,130307900170445),(525,8855365002462174257199),(529,1062978719843836079),(530,8302007726701247324358),(536,1026942224498704541),(539,12987052816778589241376),(543,869295894763405457),(544,1013416031379906705),(546,124808731189362),(547,132506923425997),(548,12618009843414642122777),(549,8412728724089973891266),(550,15235440754),(551,15235178610),(555,8892357587952331268290),(557,7600923336368410181665),(558,14295916658),(559,8412728721890346549408),(560,963886882650996851),(566,113643491678320666228826199),(567,1522279351851835410),(569,14161174642),(570,837749804301860971),(571,14161436786),(573,1117019165787865203),(574,118211057238130),(576,102816619421831),(580,26297162157928486757777430),(582,129207046324394),(583,8855473096552094556231),(585,1008911879848984609),(586,15436898419),(587,8412557569709665673355),(588,846820506821127387566534443087),(589,12483428368),(590,616564265563687257995042103411),(591,8154420235271450837128),(592,8670811988389457387634),(598,111063224967282),(601,896316391606640786),(605,1058469621853167731),(609,1523813),(611,8154402232967904018479),(612,6899902034917157068915),(614,9003029042994028437618),(615,8412692696941886718105),(616,120958829617266),(617,6936818044912748806259),(618,3481903),(619,1523827),(620,14362435699),(622,9187505488733100589209),(625,279794095989347741577211330592),(626,1121502421899804825),(627,1117018616703426774),(628,12987052816778924843040),(630,8855365002463449587776),(638,8276094665860160089353458796740640),(639,8855274878243026100282),(641,1876154),(646,1058470171608981619),(650,58035339139943329654644769),(656,1085495067505189009),(657,4464580488031405129753),(664,9187532514175665127513),(665,963850593599725683),(666,12483526684),(667,1859799),(669,125903880405126),(672,100616522227758),(674,16175112400),(684,68915708536074926610923634),(685,109413622153383),(688,2039994),(689,579414578187675272741955616882),(690,2040042),(691,842273747041992818),(692,1053965470992179231),(693,8633945520192078864556),(694,54408192786752015330115617),(695,9150670557827942711496),(696,911198830801286066893874798640),(697,6899902032168378056819),(700,54408008319310170467590161),(701,792356587177400500631468638240),(702,869297544567668850),(703,7084369466307731963937),(704,72845492303149400416706591),(706,7261716728910819167369514036420638),(709,1062978718233125037),(711,869297544567799922),(712,581890458266250536891381235826),(713,1026944423118971025),(714,307042076882487431396084695084),(717,15705006261),(718,127243907148985244444270679),(719,131957301805228),(721,8892389113699277168815),(723,888878731603387024313852297264),(724,8264843959344669401113),(726,8375664084311025746090),(727,72844938756699913473695889),(733,720663361822474294),(734,990902980911030326),(735,93696068076206599713513494),(739,8486466158039662125223),(746,8670996649171406602394),(750,2398324453952576544793),(751,86865915273233),(753,9150512907648506642489),(754,869296444452053046),(755,9150296712871999447073),(768,849285203524070375709834149968),(769,129206509035667),(770,11409891374),(780,1080969475833340048),(786,1080993118353334442),(787,68917073743772762751893657),(788,716158662482206859),(789,1035945575932575878),(790,8486371564852415193233),(791,163425615864559321056148537350),(792,11031603344631304355874),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,1058452027854921882),(800,3547439),(801,3514649),(802,3547417),(807,3383583),(810,3514655),(811,3547423),(818,869297544769020057),(826,12322888959833724805194),(830,3383607),(831,2548015),(834,3547447),(835,80273610948675),(841,3547457),(844,129205167055014),(845,2908499),(848,711649014735487006),(850,8486466157489234174016),(854,1026940026280878283),(855,3514703),(857,3187027),(861,13208413754460270772294),(864,61056435924611024069853206),(868,1053941280395296874),(875,1116972981198831736),(876,1026942225639678146),(879,3449191),(885,11142297321521979711530),(886,1053922586415644778),(895,1080969473349263407),(896,15705358563),(898,2040035),(904,127007486197895),(906,1026919682631098536),(908,74962293200719307437859016),(910,106114013339694),(932,127007553347719),(937,151046518514938761147261861910),(950,114363102470279),(956,927827291655610446),(962,96722920708922994317451296),(967,8633923006042299809964),(968,927840490828922958),(986,7121280982050149761170),(990,837749804301860922),(994,927821796849270862),(996,963869287847886934),(997,1008886590141939808),(1002,132506856317129),(1005,15101190349),(1007,1072180897788982561040507330582),(1009,98967590600828),(1010,819750794995089425),(1014,1544765462204956694),(1018,7084346957107501006992),(1019,106115490054193),(1020,129206509478033),(1022,120960708993171),(1024,8412728726839155613899),(1045,8265105217604838694970),(1048,102266662387880),(1080,123617277192009961460531234),(1112,1035926881885814886),(1125,34155991687204313848086545),(1137,8486213926217247629345),(1138,12322934001327489499206),(1140,13893189713),(1141,15772278985),(1143,3383655),(1144,2629919),(1145,1445673074652561430),(1146,1085473624679514269),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,69518842983037269615321177),(1151,871584749913088801011032358944),(1152,8892357580805304344770),(1153,963870386419859479),(1154,3449209),(1155,299615645461891771489036132384),(1158,1085481872358973600),(1159,3383599),(1160,7600716163088030679087),(1161,36574286124867380446691360),(1162,299615645461932311582263738393),(1165,13872496542763753201752),(1166,2892063),(1167,1026935627563204762),(1168,36573843430029008950460454),(1170,3481959),(1171,3088695),(1172,129207381934287),(1173,118211393175687),(1174,87971601817739),(1175,1058469621786099919),(1176,8412670175645416308881),(1178,7158178969948368552070),(1179,11806425149669892284448),(1180,10738720915),(1181,8486430115490425069607),(1182,87971601784967),(1183,1008911880251637793),(1185,123705729663121),(1186,118209782210714),(1187,11437526296992653131814),(1188,132503701938349),(1192,8412728728487013384346),(1193,851266649557827642),(1194,129206576603275),(1195,1013424278857842841),(1196,118208238706841),(1198,3514721),(1199,103366643761311),(1200,3481935),(1201,1085473625417785504),(1203,29319845686869884500394006),(1204,1013416031648391321),(1205,80273610948732),(1206,8412728729037776216258),(1207,1080994216724144288),(1208,1008893188151312417),(1209,878304192523108507),(1210,64080595611984007657504902),(1211,1035942827086372998),(1212,1802435),(1213,36574286156372784414244886),(1214,36574286084320138514333728),(1215,2629943),(1216,19647073926779507122053142),(1217,2810167),(1218,16926990787607296603275286),(1219,3449175),(1220,2810143),(1221,26599578080260235488083990),(1222,3383639),(1223,3088727),(1225,1292563332980850710),(1227,869290946961080477),(1229,9150593984536427307062),(1230,2892119),(1231,9150593972441799458873),(1233,102815075917963),(1236,14315123807345938333762),(1237,87971601784979),(1238,842261101920067731),(1240,1117027411990945952),(1241,12550660246),(1243,1062978718233223343),(1244,3383631),(1245,118208171548817),(1246,15772287183),(1247,1053928081825734717),(1248,13208413754460270542886),(1249,118208171556999),(1251,1008893188419747873),(1252,8486213928416270622745),(1253,79173159346207),(1255,3481969),(1257,129206173802669),(1258,106115020226720),(1262,767579650770084912868771586086),(1263,720663362091032723),(1264,614076597019353569527541760152),(1267,102816753819802),(1268,12550668447),(1272,13872496542762679066649),(1273,9150639008432972570679),(1276,1013428676904624273),(1277,12953313437),(1278,114363102060679),(1279,1008893738108371040),(1281,1035941173657387055),(1286,120960373448863),(1287,13893214406),(1288,869298093987979421),(1289,13872496542762075086873),(1290,118208171557011),(1292,100615985512595),(1293,13208332681418425950255),(1295,123709018054801),(1299,74961665682618988334882871),(1300,15772278982),(1303,932356185352691847),(1304,129205167063215),(1306,8265069192108837552161),(1308,118211057508499),(1309,1053955573241077907),(1310,279794095952431733781381193750),(1311,19647258430258388293386262),(1312,1008893187614048303),(1314,102816082665626),(1316,1597626),(1318,68917073748277462763585693),(1319,102816283967647),(1320,1597594),(1321,7158160953350030573706),(1322,68917073685224318328905881),(1323,8855495607955443761286),(1324,129206710821018),(1329,1026944424931295426),(1338,1950094376806318112),(1339,1013428677710078112),(1340,74960522106096258303393944),(1343,10738720907),(1344,123709555318944),(1345,9150598488137598763160),(1350,123709823721632),(1351,123705729695889),(1352,819742553758736438),(1354,129206576603334),(1355,12986944727638752886809),(1357,19647110851799450076315670),(1360,1040445877025063113),(1364,1013430876196315281),(1366,11806479192865420607517),(1367,103366643826847),(1368,8670992147220174094495),(1369,132505044304017),(1371,1544788004408262688),(1372,29319698144468883111936022),(1374,8412728726838417309849),(1376,123709823778849),(1377,711654513233231905),(1378,87421443293329),(1381,10738720925),(1382,10671595665),(1383,129207784300683),(1384,87421711638561),(1386,26599578080273431238426646),(1387,1396214294534086678),(1388,16926990841650492131721238),(1389,13577312604388730871887),(1390,26599578080272879938953242),(1394,869282149592907921),(1395,7464496241572475404430595062095889),(1396,1058448728716075162),(1398,132506252337354),(1399,869297544366383261),(1400,3514711),(1404,1080993118353481932),(1406,927841589400092719),(1407,10671570977),(1410,129207717478605),(1411,29319845722928921377816598),(1412,4464548965583463874585),(1413,15704965174),(1415,63475173277808086433841299),(1416,8412728729037172129949),(1417,115462278439051),(1418,3579060207452397232153),(1419,11437373169657520209951),(1420,115462278439071),(1421,36573843362462369485094944),(1422,102816485294234),(1423,98417029406867),(1424,10738720791),(1426,106115422830749),(1427,15772278855),(1428,927841588460568607),(1429,1085473625619144864),(1430,34155991687204313848217632),(1431,11806353092076122865689),(1432,1085473625686147217),(1433,132502896590993),(1435,106114483200145),(1436,869295894964723857),(1437,1013430876934234265),(1439,103375628089503363965288518),(1440,1058449279075868826),(1441,1085473625417654417),(1442,100957481266335730660638790),(1445,58337533795945979126743199),(1449,102264380407942),(1450,12618036865563303231567),(1451,10671562899),(1452,1035927981598785670),(1453,109413152407687),(1457,1013430876330533009),(1459,106114214731921),(1461,869298094323531929),(1462,106115020071065),(1465,16107069552),(1470,711654512695975969),(1474,864795044317896860),(1475,873796744135131270),(1477,132504104591530),(1478,873794544776331398),(1479,1695939),(1481,8892339564757392293904),(1482,131957301944492),(1484,1026934528051527834),(1485,129207784562858),(1487,8634085138376321482785),(1490,8486511180284925698087),(1491,564568668145920500156685615261),(1492,1049465171377447046),(1493,86871082917935),(1494,113260302041135),(1495,1008919576832639023),(1497,87421443252359),(1498,129207717437594),(1499,15033909344),(1500,12987070831177165439005),(1503,927847086958313519),(1506,8412584591307564245127),(1507,564559297937638673671957897362),(1508,129207717453969),(1509,8412526042313250930856),(1510,851283145722814619),(1512,810742502202261534),(1513,864790096045736000),(1516,1008911880251736097),(1518,864778000343957537),(1519,102816753819818),(1522,123705729687702),(1523,72846340947976033335263408),(1525,7158142932354115649670),(1527,118210050646151),(1528,53199082463666751790989448),(1530,96768768680071),(1531,1058471270650757274),(1532,1058470170803527855),(1533,1058448728514551943),(1536,8412728724089973784721),(1537,96768768532615),(1539,12987016787981905813536),(1542,120960373448861),(1543,113262181204015),(1544,871584748658485019619367772192),(1545,12483543070),(1547,9150422813659485626426),(1548,9150548930945954291766),(1549,1117015863091470423),(1550,1117015867252736089),(1552,74961665921321318558793817),(1553,128652659474566),(1555,129205569708205),(1556,129204428857483),(1557,8486430102296889712670),(1558,127004197142558),(1560,1008892086759727135),(1562,255044967790932805512935505942),(1563,10335526995),(1565,8412728714191080497306),(1569,12987016787981637378080),(1571,11812593703),(1572,16175112368),(1573,1035941172315086919),(1574,927827290380312637),(1575,16643981427),(1577,7084252339176946802713),(1578,7121168378859754864656),(1579,1117019159747502185),(1581,1080993118353195178),(1584,1026926829993599151),(1586,1085496715766096047),(1589,103366643605651),(1590,124806650757288),(1592,8412557571359201657000),(1594,931005871798895159290219675704),(1596,123615100178952994481725446),(1597,120959836577949),(1599,58337570707439728022659102),(1601,129206710657163),(1602,8412557571358597644445),(1605,15704768542),(1606,87421711687819),(1611,15704998003),(1613,1008905284121591904),(1614,869290946692645017),(1615,477896845173195353846318374943),(1616,9150620988537844391975),(1621,11437373169657520111647),(1623,129205167055017),(1624,1058448729051619463),(1625,1008919572671488031),(1626,11806425149670160719904),(1627,87421510426759),(1630,869298093920878737),(1631,869297544030847121),(1632,1013424278857834649),(1633,11812552750),(1634,123708011438234),(1637,15772278865),(1640,123617129618052973334986786),(1645,129207381909651),(1646,132506923573455),(1648,1022423230030520473),(1650,1085496716705767594),(1653,132506923409578),(1654,68917073725751215135105169),(1655,8412728714190879137937),(1663,68917073743771113484451993),(1665,96723215973969593341706272),(1669,10671595553),(1673,1085495067438227601),(1674,7600923336367873310753),(1677,14362820694),(1678,14757953769650516557876),(1680,8855364983771751915550),(1683,71032989121043388664766598),(1690,16644915320),(1691,11806461178467179749408),(1692,37783396393906147640672288),(1693,128655746375744),(1695,86869740478481),(1699,7084391996402779259034),(1700,113258019545119),(1702,1917043),(1703,15705309280),(1704,188022327369750),(1705,129205167022126),(1706,26296202859679909463449626),(1708,864776898683871263),(1709,11677589535),(1710,1058448728245526559),(1711,108202661326189092844003375),(1713,102815948292142),(1714,1121502421430042769),(1715,15033327712),(1718,10604142622),(1720,26296534923593984359268377),(1723,10201489432),(1726,927825089276403736),(1727,8670811988390866796691),(1728,8486322008206566809616),(1729,98967590600819),(1731,7600869300870536618015),(1733,1080977170870698031),(1734,6641602578040926887983),(1737,927843789497942074),(1738,927843788423381039),(1739,13825949774),(1741,299610809352780439751368302624),(1743,7464540800160039567491540285898769),(1744,113262180294687),(1745,11843201539279130247199),(1746,240186664156269352916145717279),(1748,927844337978490958),(1749,819723307741077527),(1751,16107651184),(1752,702640713217089569),(1753,68623707732133345900019043124610875426),(1754,16108044400),(1755,113643491624268673533354039),(1758,79173159346223),(1759,113259362353199),(1762,810742502202245148),(1765,12886425664),(1768,6862891410292029530143),(1770,1053921484755820575),(1771,1292580927314640918),(1772,128655343992862),(1774,16644522104),(1775,15704998013),(1776,1917114),(1779,128657894359136),(1785,86869740740625),(1786,86871083286607),(1787,113260302041212),(1788,279803768576640410460558196758),(1789,15503441950),(1790,9150512868060786516039),(1794,711654513232846881),(1795,14362239062),(1797,113262785183791),(1800,810742502202146832),(1801,54408008319310178454085665),(1802,123314123386405014953541657),(1803,1116978477548707933),(1804,963853891463290969),(1805,1058470170803527819),(1806,869295894964707473),(1808,9150593984536695742522),(1810,927847080649941023),(1813,12483493912),(1816,1523895),(1817,129206576603207),(1818,188030850195478),(1822,9150548933144977547322),(1826,711654511353274393),(1829,106114751733806),(1830,7158178974346951868550),(1832,837748700830187551),(1837,299615645461891771488432029721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c0c68cff1021 0x594134805b1422 0x205402a85e506d6 0x1c94017817b1016) (w 0x1ab42de40558072 0x204459d852909b6 0x154403857f0346 0xe4392817b102a)) (q (w 0xfa408f810680ab 0x204458884e11982 0x2054403857f0346 0x1c94017817b1016) (w 0x1f9202bc0550072 0xfa408785e503fe 0x15c017817b08ce 0x202c36c80390e4a))) (q (q (w 0x203402a8415102a 0x43c47a85e480b7 0x16c0a9846507d2 0x15c01c802f02f6) (w 0x105440a880b0db2 0x27ec3c9405b80aa 0xbc408818d00ef 0x205402d8a4d0e4a)) (q (w 0x15401c802f1016 0x144c06d405b80ae 0x1ee49e807a80ff 0x20440c68ad10f25) (w 0x15402b805b00fe 0x1c9440a880b005e 0x6343c985bb0072 0x15c02d807f1022)))) (q (q (q (w 0x5ec405881500aa 0x15601c8725005e 0x5ec496817b0b75 0x15e01c8365005e) (w 0x2054405844b1581 0x15c0178055016a 0x16c4ab8b1080b7 0x5ec40588150896)) (q (w 0x15c0178055016a 0x63403d879280ab 0xe439280551022 0x41a01cc02f02f6) (w 0x15602c8abd01fa 0x201c0c383e10f25 0x15e01780390e96 0x205402b82ef0371))) (q (q (w 0x201a02bc02f1016 0x20440d0818900ee 0xbe01c874b005e 0xba01cc1231875) (w 0x704676402f80ae 0x124436c8c0c80af 0x205440580571802 0x1660e082f10372)) (q (w 0x6e463d83fd1615 0x6ac01c405b8a16 0x1de5d385268073 0x1e4c02c805b1651) (w 0xd8c02e405987c2 0x1dfa03dc1bf00b7 0x1fe45187a50306 0x563e5818d0029))))) (q (q (q (q (w 0x228c3ad819f0e69 0x2ce0d085a8810b 0xccc0598c53108d 0x2d670287a08167) (w 0x36e70881991b89 0x10e46d9848516a9 0x120c5aa40f9931a 0x3fe30788b481fb)) (q (w 0x40609881350f79 0x41e16a835510a9 0x7e4086cd830295 0x360a087c1f703e6) (w 0x47e0fc81f703e6 0x312423182a50fe9 0x7cc1d681f90ade 0xd4087854703ee))) (q (q (w 0x1b418483108257 0x1bac17b82fd0506 0x270437286410d0a 0xae41dd812b116e) (w 0xd41ef88830406 0x108c27583fd0476 0x183c45a82650b12 0xf1c45888151062)) (q (w 0x15242a1811f0292 0x218c3e685470a72 0x7cc3f1810f117e 0x7c20a6c1f903ee) (w 0x53444a81518c1a 0x7e40fb81f30fc6 0x1d6c5d98d8c829b 0x80c03485231c22)))) (q (q (q (w 0x100c0ef80351106 0x9942c4842315f2 0x20c430788b509a2 0x7c4458801d0abe) (w 0x150c179811f0292 0x22fc43285470762 0x7dc0f987e3021e 0x5362d0814d03f2)) (q (w 0x53440a8d83078d 0x5360fc81f703e6 0x22d42c484230255 0x20c4306860f0292) (w 0x7cc3f185470a86 0x22dc1fb81f903ee 0x2c401a412b829a 0x1f8c4de80fe8163))) (q (q (w 0x220c0fc81f703e6 0x10b42a288b70872 0x52207fc12b1146 0x7dc0f981f91b06) (w 0xfc433a8882829b 0x22d44dc826507fa 0x308428f860f0d8e 0x22c408f81f10f92)) (q (w 0x228c2a180ff029a 0x7dc0f987e30256 0x366a07fc10f03f2 0x27ec3d2410f8c3e) (w 0xac406d8085193e 0x7cc09588a31892 0x21607f81f903ee 0xc1415c82770c11)))))) (q (q (q (q (q (w 0x2f442818665070a 0x7dc0f981f91596 0x39c40a80ff02f6 0x29e41b18830823f) (w 0x308407f817b023e 0x22dc2af80e70256 0x53445887c9010a 0x22fc0fc81f303ee)) (q (w 0x2ecc53f8974810b 0x384c03f80db1356 0x7cc1d681f9010a 0x21941d983b103ee) (w 0x3fc0bd812b1146 0x2bc068810880ff 0x2ecc044853b0662 0x1dfc3ad8e11191a))) (q (q (w 0x49c0cd81a10346 0x7e4273807f17a6 0x4ac45181f703e6 0x53445f80ff02f6) (w 0x1fc6c181f080ff 0x4340fc81f703e6 0x1fe0fb81f303f2 0x250a042c50b1819)) (q (w 0x142c4bc40af8172 0x263c30440db92e6 0xeaa084c4a501ff 0x322c086cdd500ca) (w 0x49e1bf88e0823f 0xac51484770099 0x4ae06f80a101de 0x41e08382d51045)))) (q (q (q (w 0xac5148d4d0255 0x3be06f80a101de 0x3ba02dc07f00b5 0x5435040ef8962) (w 0x1e540c4874c802b 0x11c422584248257 0x12ac0a6c07f0736 0x124453b4157895e)) (q (w 0x56603f839b0896 0x1fc1cd845d0895 0x5b45fb8d4c82b7 0x56c077839b02b2) (w 0x330422f415980fe 0x2841cd80eb0362 0x3bc0ab89fd00fe 0x2ada0abc0df02b2))) (q (q (w 0x30744fe84a5085a 0x11ac05c801d01d6 0x3ae06f81570142 0x204451382e905f1) (w 0x1294361868501d6 0x3bc23580b9183a 0x52c06f801d02ae 0x13c40ba83f508c2)) (q (w 0x12c407780a107fa 0x77c527847481d7 0xff41cd8b870dda 0x3ac05080d507fe) (w 0x1fc1cd8b9901de 0x4dc5148de081d7 0xb0a0abc0eb01de 0x4d40ab802b03be))))) (q (q (q (q (w 0x2841cd80eb026e 0x293c16140eb81de 0x2841cd81df170e 0x13c40ba40a181de) (w 0xac21580eb02f6 0x3aa050c0ef0142 0x28605080ef01f6 0x2f2a075c32912c5)) (q (w 0x3782077c07f03fe 0x1fc1da41578b36 0x56e03f84ce82b3 0x112a0b2c07f12a1) (w 0x1fc22b416d80fe 0x65e03f8abc82e3 0x32008c07f0021 0x1fc003400d80fe))) (q (q (w 0x6ae03f8430800f 0x247a0dfc07f09b9 0x1fc5cc41f380fe 0x3b603f80ec83ef) (w 0x2f120fcc07f178d 0x1fc60041ff80fe 0x8c603f896c845f 0x2f9a125c07f1201)) (q (w 0x1fc5e5426580fe 0x9b603f8c6084d3 0x2952137c07f18e1 0x1fc677427780fe) (w 0xa9603f87148507 0x2002161c07f0ba9 0x1fc2ac42d580fe 0xaa603f82a885e3)))) (q (q (q (w 0x7ea17bc07f14c5 0x1fc24b41fb80fe 0xc4603f8c848613 0xf9a0a9c07f02a5) (w 0x1fc145432180fe 0xcc603f89308517 0xf92195c07f0655 0x1fc61d435580fe)) (q (w 0x87e03f821e86cb 0xe9202ec07f00b9 0x1fc207436980fe 0xbae03f82ea86d7) (w 0x8aa1c5c07f17ed 0x1fc313422b80fe 0x10603f8040874b 0xd62081c07f0205))) (q (q (w 0x1fc011435980fe 0xb3603f82cc8047 0xf4a116c07f0459 0x1fc2c943ab80fe) (w 0xbbe03f82ee875b 0x15203cc07f00f1 0x1fc02b405580fe 0xe603f803880af)) (q (w 0x1ea03bc07f00ed 0x30c04e407b80fe 0x3cc1eb80f480ff 0x2f7c305409d8812) (w 0x33471a42e585ca 0x19439543af90b6 0xbfc5b680ee8763 0x183443d43b38542))))))) (q (q (q (q (q (q (w 0x124a1e9c149076b 0x300c22a84510542 0x5dc343893d13fa 0x217a1ebc17b1272) (w 0x10b422884c51572 0x2e449e89fd0ea2 0xe3c49c81770d0e 0xde441f43e587ae)) (q (w 0x15742dc827f0542 0x1c0c28f8609085a 0x1b0c4c686930d8e 0xe4c1c784bf0946) (w 0xab44c6805087cf 0x11440db8751107e 0xf941f3885f0362 0x4bc0a5887707ae))) (q (q (w 0xf5e1e982f3071e 0x26f431580230495 0x7f41c6869907fa 0x38d436186851956) (w 0xf4c1eb8799019a 0x148439543d790b6 0x153c033842d0aba 0x1afc4b089250842)) (q (w 0xe441c780cd1c6a 0xf4c433885b072a 0x2094308887a87cb 0xfd60fe869907cf) (w 0x38d4361868505f6 0x24941fa855487ef 0xfd61ca838f0d7e 0x217c25f814b10ed)))) (q (q (q (w 0xe4c1fa84a317ca 0x2e40618751071e 0x215c1f2879907ee 0xf4c433885b07ae) (w 0x156c34c43d783e2 0xf5e1da83d687cb 0x168a1fbc6151049 0x4dc2ef440d892a)) (q (w 0x215c22a838b0e56 0xe441c7842d0842 0x26cc3cc440f871a 0x103c4de885700e6) (w 0xbec05c86e30d5e 0x1554372868507ce 0x1fac101838f072a 0xf5e1e9886707ae))) (q (q (w 0x52c00380110a65 0x6fe0df85ed05ca 0x21ec1248ce5071a 0x924112823885cb) (w 0xc3443b875105ca 0xa8414e883f061e 0x1d4211cca31052e 0xc3c1868877037e)) (q (w 0xa8414e8597107e 0x16e42d9887b052e 0x6fe12483d7071a 0x20fc187870510ed) (w 0x9e411282a10846 0x10340f842e58492 0x1b7c2aa82f51c6a 0x6fc21684210d56))))) (q (q (q (q (w 0xe441c783f505ca 0xf4c43383d7072a 0x20fc5a18750837f 0xb96182830f0626) (w 0x26ec0d68b211c69 0xc34169883e85eb 0x1e6439582f50ea2 0x2bc4182807300d2)) (q (w 0x1fac10185550dc6 0xf4c433838f072a 0xfd61da814a85a7 0x6bc4d6893d0d0d) (w 0xc3c189883f0ea2 0x215c4aa83f510ee 0x21dc17283b0881b 0xb4c206879907ea))) (q (q (w 0x21ea172c3d70fd6 0x1dd40cc851d0a0a 0xc4c41f87510cca 0x1cac42f8877061e) (w 0x10b422a845107ea 0x1b8c4ae830505ca 0x80c2aa82d310ae 0x219c3f5838f072a)) (q (w 0x215a169c3d707a6 0xf5c16981bf0472 0x183c43d41bf87ce 0x21da0dfc1bf10d6) (w 0x52c43382398d76 0xb4e1ca838f0292 0xb961ca838f1435 0xdcc375834f13b9)))) (q (q (q (w 0x1b9434986410d0a 0xe541c782030d76 0xc3c0df886f0512 0xec40a488668763) (w 0x1fac41f83f510ee 0x24ac34343b1876a 0xff41e184ad1626 0x21ec307860d10d6)) (q (w 0x2be420b85868787 0x219c1f783d787fa 0x249430782e510d6 0xe3c25f84a30d7e) (w 0xb9643d81bf0726 0x1fc3ed82770ea1 0x219c37282030d0a 0xb9442f814905a6))) (q (q (w 0x21bc1c6814b10ee 0x18341e1885b037e 0x9de1d887eb10f6 0x1cac3cc82f50ea1) (w 0x2bc40348073055a 0x52c16988770dc6 0x9dc42b885b071e 0x18343f581bf10de)) (q (w 0x54443d427790f6 0x18540f8415184ee 0x5460a883e684ef 0x1afc492814b0471) (w 0xe3c0bc80b91aa2 0x6fc4378867072a 0xf9a11cc1f110b6 0xb4a11cc239026e)))))) (q (q (q (q (q (w 0x1e641d786bf124a 0x6fc43781f10472 0x35341fe8bf88473 0x8e424a83f702a2) (w 0x38d4057879885a7 0x8d46a640af875e 0x5440df81f1092a 0x2bc39542e587ce)) (q (w 0x2394210885f087a 0xe441c786af15e2 0xb4c42b81bf10de 0x1a646a640af85ca) (w 0x1b8c2aa81fd0472 0xe3c43383e7015e 0x2be1e98151072a 0x2be05783c71011))) (q (q (w 0x31b20a8c5990b15 0x5460a8858d040a 0x772057c3b5015d 0x2b3c11181e10272) (w 0x125426b81bf8426 0x1a6426b41dd8a96 0x1a620eec1dd03c3 0x125426b8d4d037e)) (q (w 0x175c06242398bf2 0x14b2062c6090c0e 0xf9425a42d38a16 0x2fe413c84f1053a) (w 0x9242b942e58492 0x2fac69f42f59a9a 0x356a154c2a90e82 0x135c09b87b10472)))) (q (q (q (w 0x8e630680df111e 0xe3630680df1a91 0x18341c689450f61 0x274c5ca438d8472) (w 0x2d044db84f702a2 0x25aa0a8c249163a 0x35fc0a884031962 0x353411c838d006a)) (q (w 0x12d20a8c60d09ae 0xbac1ee85b912ee 0x12542c48235044a 0x143fe84790bee) (w 0x2ba417a8b1d013e 0x544306887d09ae 0xf3211ccd4d07fa 0x1ff42fb82a907ba))) (q (q (w 0x15cc04f8367000a 0x21f426b834d163a 0xff4201860d02a2 0x27e11c80351a9a) (w 0x1252154c3fd1a91 0x353404f86250bee 0x9e415189ca813f 0x14dc31282a9006a)) (q (w 0x135c04f81370f62 0x18346a683fd111e 0x3741728034813f 0x28c3b382a902b6) (w 0x313c0fa82b90b3e 0x17b426983470b12 0x544410887d0a6e 0x27c4af87b107f2))))) (q (q (q (q (w 0x25ac096878b0222 0x353420184d70272 0x8e46ad40a38c1a 0x27c4af87b10146) (w 0x135c6a683fd111e 0x27e6a6848d0c1a 0x77a051cd5d09ad 0x93443e8a3917de)) (q (w 0x183404f8d4d09ae 0x92401a80730f62 0x18346a684d7013e 0x374495888e81bb) (w 0x183443e8a3903be 0x353426b809f049a 0x3914177885481bb 0x5460b3887d030e))) (q (q (w 0xff444780a3013d 0x28e3068d4d01ba 0x5e407280e112d5 0x93405187b1026e) (w 0x18346a684d7013e 0x1a845c68d5a813f 0x32bc10d40a38f8a 0x7ea06ec0350d32)) (q (w 0x9246578a45163a 0x56e6c5803481c3 0xa920fac3fd08f9 0xfc12d421b84c2) (w 0x1a1416482fd1956 0x1e5a11cc0af0cae 0x6743a78729030a 0x21040d1872c833b)))) (q (q (q (w 0x48c1b2424990c2 0x61c3c588af0f62 0x5ec43e81930342 0x1c0c62b8608849b) (w 0x11fc4668db311b6 0x52421684630626 0x23844478159096e 0x135c54685270a52)) (q (w 0x142c1b58b631552 0x614457874102a2 0x1f844fd87b10312 0x2154450817b10fa) (w 0x236a0a8c0af049a 0x2334625880306fa 0x52414f82b10626 0x158426b89e111c2))) (q (q (w 0x2f2406180f105e6 0x22bc3a089e91bc2 0x1e2c72281950322 0x5ec126885502a2) (w 0x27c0f840f19142 0x24f2078c0f102a3 0x7141a94191835e 0xb2408880e0849b)) (q (w 0x98609c8dae84b7 0x2ba452c8ab102b5 0x4c0028411027e 0x2c13084731b5e) (w 0x4fc0a4870082b7 0x4c002841102b6 0x2c13084731b5e 0x986493860682b7)))))))) (q (q (q (q (q (q (q (w 0x15213ccb7302b5 0x80c03f405580f2 0x6057800080f3 0x18da154c0af0c69) (w 0x2bc1d042e5815e 0xbd605789a885df 0x2421a9c0af18f1 0x2bc2ca4091815e)) (q (w 0xe36057862e86fb 0x38520ecc0af03b1 0x2bc10e438f815e 0x7e057801e843b) (w 0x3e21c8c0af09f9 0x2bc04e40f9815e 0x2d40b381e6813b 0x2d607387b4815f))) (q (q (w 0x29e2094c5150251 0x59c16541e781ce 0x3be17f80ee8597 0xb2217fc0e713c1) (w 0x1eba1c9c0cd1bae 0x7da08dc28d0236 0x35321cac3ff001e 0x367c3d343a18716)) (q (w 0x2eda1d7c7ab0e3e 0xec624d8c13031a 0x1241ff848d0801 0x7c40254049872a) (w 0x1241ca813b192e 0x12e05a804c8093 0xe561ca813b09ad 0x1261ca81490091)))) (q (q (q (w 0x78c0248cdb0601 0xada052c0a50092 0xc4c04e4301843a 0xe5643e83ac813b) (w 0x1e2c42a851102b9 0xe543a0817f0316 0x57643e81970f62 0x5fc3c580771bed)) (q (w 0x21f40cb87b10e82 0x154040407782f6 0x27e4117803b1ab2 0x1ec40bd815900ee) (w 0xee0ae887d032e 0x215407380f11041 0x1ec401d8767030e 0x228470c82b68077))) (q (q (w 0x22843b380c300ab 0x2062b0812680ef 0x145c4dc86c70a3e 0x34409a896a82bb) (w 0x1dc49e817702ea 0x25ac49a804e872b 0xb5c65b831f083a 0x13e5ab887d026e)) (q (w 0x185418085170101 0x10841f8804f107a 0x6941dd85170fc2 0x1dc1ca8069006a) (w 0x2832027c8a10876 0x147427d89b307d6 0x26e40ae89870d8e 0xeec21d804f0d56))))) (q (q (q (q (w 0x37ca027cdf31142 0x2e471880779366 0x1582040c04f1042 0xadc06b812700ee) (w 0x20846f9808100aa 0x13e28b88a1009e 0x15629382310a55 0x1de18785bf0c0d)) (q (w 0x102040c22b0a51 0x84c0f040d78362 0xd641a5415d878e 0x6960908aef06c6) (w 0x25742528c370a35 0x7863448691131a 0x3d404580190719 0xc4c3aa4019807e))) (q (q (w 0xa452b4213911a 0x265c64e8e108457 0xca470842d796da 0x34456243018646) (w 0x1ec40c7885481a3 0x93e12782528653 0xd41cd8b191c15 0x78c0ef8399049e)) (q (w 0x2e3c42c424f883e 0x308a127c1df049e 0x93e0ef824f0446 0x292206dc0db14a1) (w 0x4c127c1df049e 0xc4c05f8ad884a7 0xed603382bc872b 0x1e52120c2410069)))) (q (q (q (w 0x4b403d43c39ba2 0x1bac33f82fa80f7 0xf4e306878a879b 0x37145e881831935) (w 0x8de11b88a687bb 0x56003800d0029 0xd2194c329115d 0x179c42943e59666)) (q (w 0xa8e151803487cf 0x1bb40b980d50ebd 0x1e0c07d8137032a 0x1340bd82c7034a) (w 0x2c7c05a40fb9a9a 0x1340bd80fb032b 0x2db45b386c881f7 0x62439c875f166e))) (q (q (w 0x3ec3d48237031a 0x2b2c3c140fb8a2e 0x3ec4268b9f0336 0x1bb207dc17b0a2e) (w 0x2d20d2c9ad1346 0xcd40d7804d1356 0x20d40c881a4846f 0xd20c8c1af046e)) (q (w 0xa6415a41a5849a 0x98c02386c904a2 0x4b4160834b02c6 0x37840dd838506c6) (w 0x13ec6a685050f06 0x52c469404791aa 0x246c4674163897e 0x52c21488d30496)))))) (q (q (q (q (q (w 0xedc43683bb110e 0x8dc0a488c4846f 0x121423f86cb120a 0xfc00086b508de) (w 0x353425380210fa6 0x1b4c32b82c9012a 0x146c363898d094a 0x2064066804701f6)) (q (w 0x22640c887a901ce 0x22646a6816300ea 0x145c298400180ea 0x43af84cb11a6) (w 0x10b44ae814e8043 0x2b5c04640478d06 0x2ec36985d30d0a 0xa842dc408d8a36))) (q (q (w 0x1824216855d0746 0x19f44ae8703029e 0x226406182f90d06 0xc4c01080fb03e2) (w 0x43af856511a6 0xae46a680e71032 0x866a68149009a 0xe3204ac3351bc1)) (q (w 0x1bc32186550116 0xe5417c8683007e 0x25441a83850572 0x3ec3e987a9017e) (w 0x20641898021006a 0x159446984cb01ce 0x27ec3c180010ebe 0x1d444c40218f06)))) (q (q (q (w 0x1d7c07388190186 0xbbc68e40758002 0x2b405583db0812 0x146c5dc8a130c12) (w 0x1c0c07980f50a3e 0x1a0c33e864312ba 0x1346a682b905f2 0x1d4045c4cb0626)) (q (w 0x1d7c2b288d30042 0x22cc07388190002 0xa5c01a400181f6 0x1d60b080348043) (w 0x2ae204ac23f0069 0x187c05d40ab843a 0xc6469c8b09015b 0x1c343ef870281f7))) (q (q (w 0x146c00d809c82c3 0x1a1436380f505f6 0x1b0c4c681190c8a 0x6e2248add162a) (w 0xd204ec25b0069 0x23c412d40f598ca 0xd208cc03503ca 0x50c28d40e181c2)) (q (w 0x191436380f30032 0x6c361898d0cae 0x66189844915ba 0xab200dc25b1ab5) (w 0x1dc25240f39312 0x1de482863b130e 0x1d0c21d807b0e35 0x193c36382a70a3e))))) (q (q (q (q (w 0x1d2c3b28e2b0036 0x6e3a2876701ce 0xbd20a1c1dd0069 0xd20b1cb3f0d66) (w 0x4400a419197f2 0x3344c982c8802b 0x79606681b883bb 0x87660384e91119)) (q (w 0x8de1df82e50db5 0x1d3a11fc3b50bc5 0x140428e424d855a 0xe3c1c84251885e) (w 0x94418a863904b7 0xa5e26b814884c7 0x29214cc1110715 0x8c455040a58e22))) (q (q (w 0x29605282b585ee 0xb1e29e853f15b5 0x2eb2172c1f11a35 0x9d401a42f5875a) (w 0xc56027874084eb 0x2ae2085c1970215 0x5a625f843902d2 0x28fc18cc0cd05c9)) (q (w 0x38c447081b9061e 0x135c41e833d0672 0xcf622188ca8673 0x8ca0b0c1610c11) (w 0xeb43a0438d8ea6 0xe466658436871f 0x208418783190719 0xce4718883d11c2)))) (q (q (q (w 0x1c64576431989ae 0x7c219cc4510faa 0x43c489438d89ae 0x20b4710810f9a72) (w 0x38aa1d1cd1b1076 0x11740608159037a 0x2ed428584f508d6 0xc5c1a986b88183)) (q (w 0xe2c65580d3040e 0x7c34486c30cfa 0x41c3b88d370226 0x3341d18ddf0182) (w 0xc64088838d1a36 0x20ec3dd882709ae 0x8f440282971066 0x54c60b401f9c62))) (q (q (w 0x24144c3820b18ea 0x41c1ad861f0402 0x355411989850ca2 0x346c1d180cd0592) (w 0x201411e801f071a 0xc64413883b1066 0xc6430882971c62 0x30643c838a803f)) (q (w 0x44e0b581110d81 0x372a0dec2990591 0xe3468d401f803e 0x81e25b82d28403) (w 0x82e00f818f176d 0x60424d82831c55 0x61c0b3820b01b6 0x167200fc01f0316))))))) (q (q (q (q (q (q (w 0x12fc37786f101f2 0x7e00f8dca8317 0x20a2105c28f06f1 0xc2c105428389fe) (w 0x149c4fc82f68417 0xc2e0e18364851f 0xb5a147c1cb051d 0x44a16bc71b0376)) (q (w 0x72402a4317923a 0xc6427082f68633 0x21a9c1c9074a 0x1dba1adcde70c2e) (w 0xc5a1bcc9030766 0xc5e1fe8391097e 0x152020c1c90081 0x5440bd84bb059a))) (q (q (w 0xa7c13443a39a9a 0x265c5b68c9d002a 0x137c17b401582f6 0x287a116c28f045a) (w 0x5f4393877108c6 0x209c020874d030a 0x600088a6830b 0x2d621d2c0731275)) (q (w 0x223a1dac42b16b6 0xc5c1f88c4b02aa 0x15840938ddd0d82 0x236c08882971a36) (w 0xd6c0f88d1b019a 0x2edc0dc86110c2a 0xc5c6cb415581ce 0x158418d8ddd057e)))) (q (q (q (w 0xb24328898707b7 0xa5c0f88d1b019a 0x18540aa81b9176e 0x8da0aac35b01ce) (w 0xc5c6ee41db83b6 0x28a42e3827a846f 0xb5c4e3427b87fa 0xfae2b08ddc85af)) (q (w 0x2d143048cd10d4d 0x102c4b0870304ba 0x1afc4c685ab160e 0x129c0c5843915b6) (w 0xc6c25f80d31b2e 0x1f8462b827b0986 0xb5c14f83eb1b5e 0x15dc0b3818d0312))) (q (q (w 0xbc0a8809b019a 0x2edc14b856101ce 0x5540b383b08317 0x56401183ce84bb) (w 0x8e5c788eb1452 0x59c12e8c0f0ff2 0x62c01a8151052e 0xd6c0aa86150c22)) (q (w 0x30618b80c082ab 0x59c07380cd06f1 0xecc00c801a84bb 0x14d46cb87e106fe) (w 0x59c2618ddd01a6 0xd6c3088561052e 0x7c468d811704ba 0x3040dc81550c2a))))) (q (q (q (q (w 0x39c088811704ba 0x7c468d835b0ac2 0x79200cc61502aa 0x6e0f88d1b01ce) (w 0x7c468d829707b5 0x5ac32889870183 0xd6c30a80190036 0x7966d080348033)) (q (w 0x8da12ec11103e9 0x79412e8d1b0ac2 0x6a11bc6150036 0xf6c68d425d8c2a) (w 0x19444c3829704ee 0x6411b825d02d6 0x3bc3b3401986b6 0x8341c489d506da))) (q (q (w 0x18442b082970542 0x6240bd815506b6 0x660f28bb70032 0x111c30a81670045) (w 0x5541ad81510032 0xb440ec4019852e 0x80c03782fd05f6 0x541e1403f807e)) (q (w 0x802037c82d0256 0x640738805019a 0x135c18b82e481df 0x158441d882d01de) (w 0x27c23d41558032 0x158414b80e70313 0x346c7108c3483cb 0xa0c07781e503e2)))) (q (q (q (w 0x20cc41681551052 0x378400c8561052e 0x80624a810283cb 0x195c342803f02d5) (w 0x640b3806e846f 0x2bc459384a680df 0x40c29785510dc6 0x1bc01a820304bb)) (q (w 0xa5c41988370abe 0x3342b08e211076 0x39c40281510136 0xd2037c01903ca) (w 0x1cc236861b0316 0x26344e7870315b6 0x1bc41482bf0d7e 0xa5c41988370abe))) (q (q (w 0x26c06685611076 0x135c073880502a2 0x378400c882d03ca 0x62e623823880df) (w 0x1b0c0f88d1b00e2 0x39c40282a10182 0x135c0778829105a 0x364c00c806f02aa)) (q (w 0x30600c816702aa 0x80c689855d04b9 0x36540738805006a 0x38840668727006a) (w 0x6341e1812b002a 0x59c06081510136 0x39c40282971066 0x1bc00c8561105a)))))) (q (q (q (q (q (w 0x1f6c01140159bc2 0x5414b84d703e2 0xeb4728401982ce 0xab2011c827002a) (w 0x1d3471e831301fe 0xeec0118d1b1076 0xa5c41981f11a36 0x8e2b080e7100a)) (q (w 0x157c00c882909ae 0x20cc41b85611076 0xc4c0b04019852e 0xc6471584c50372) (w 0x36bc6ee8c57059a 0x39c0f88d1b0fb6 0x6c3088561052e 0x5406d80190c2a))) (q (q (w 0x9dc00c406f82ce 0x12dc0698adc8183 0x142c18585270222 0x5406d82970386) (w 0x45c29a40ef82ce 0x37d46cb40ef81de 0x5406d8611075a 0x4ae00c806f02ce)) (q (w 0x377406982ad1c55 0x5ac32889870256 0xa5c0608d1b01de 0x6430a801b0ac2) (w 0xa3c39240c180de 0xeec4c58067096e 0x7c43b78d1b022e 0x30440b8059101a)))) (q (q (q (w 0x59c07380db00de 0x185400d8015052e 0x337400a40198032 0xa840c5406f8032) (w 0x129c01a86c300e2 0x20a471e83bb00e6 0x346c2b082971066 0x3bc079816a80e3)) (q (w 0x38ac0dc8d1b00e2 0x7c468d8ddd01a6 0xa5c073801b0082 0x135c2b08019002a) (w 0xb3200cca4900de 0xc0200dc0550fb6 0x26464e83230af2 0x119c28583e91586))) (q (q (w 0x59c29585271502 0xa9462d405582f6 0x1be6708b6d193a 0x20a441d855f0045) (w 0x8e2b082971066 0x56c01186110075 0xb9c1348bf503d2 0xa7c6148a8301d2)) (q (w 0x39c1d68441197a 0x135c613856102ce 0x640bd81510036 0x1bc1074023802a) (w 0x25bc2c3403b8a16 0x2c141fc8529089a 0xec56181970a12 0x309c26b802300aa))))) (q (q (q (q (w 0x54400d856102ce 0x8e00a801902f6 0x640bd801b1b41 0x6e0118035002a) (w 0x61430880f11c55 0x6401780150082 0x59c06d801b01ce 0xa7c17f4015802a)) (q (w 0x20200cc3ad045a 0x546f0401b88a2 0x12cc06a8218802b 0xd40bb89390856) (w 0x4c430181728047 0x5dc2598a288077 0x40c01d81e3127a 0x39c1fe802304e2))) (q (q (w 0x654026403b8092 0x54609803b00ab 0x1c6216814e80df 0x301c1dd82c7080d) (w 0x20625e84b90872 0x360204cc9d51695 0x100c1ea40c180d2 0xe22005c00b026a)) (q (w 0xa845c589d50436 0x3a600a8c1281b7 0x752077c22b02ed 0x1e2078c177026a) (w 0x3e2079c6c30d0a 0x32c363861b0fc2 0x346c25f843707e6 0x157c1678e2b12b2)))) (q (q (q (w 0x37746d7831b0872 0x3a426b806f1b2e 0x135c0a48561176e 0x10b40618ab88197) (w 0x3e6075890d1c56 0x365c5d980690935 0x3c620180f08207 0x40e4d5810303d5)) (q (w 0x45e03c89830559 0xd407881031c56 0x34c25f80f901b6 0x524074831b1bba) (w 0x32c0f88d1b0296 0x32e5db806f09ae 0x36e15082e101b5 0x12a00ac0151bb1))) (q (q (w 0x32c03780151476 0x163200ac0e70372 0x3c1278399073a 0x54025c0130012) (w 0x5600a882706b6 0x84c061834913e1 0x2c9c224406f8eaa 0x2ae1dd80aa8197)) (q (w 0x38ac065899d0721 0x30c15b40cb9bba 0x365c18d8e2b0936 0x7c468d8c1d0196) (w 0x3a40d981af09ae 0x11741254015802a 0x52065c9bd1252 0x22a00ac2970ac2))))))))) (q (q (q (q (q (q (q (q (w 0x546f040f18186 0x24f452b4015976e 0x180207cca7f1356 0x38ac21e82ad098a) (w 0x36bc00c80f90936 0x660db803b1b2e 0x148c24d83ad1c55 0x6401a820300d2)) (q (w 0x34c6cb855f0033 0x346c18d8ddd1b5e 0x6dc01d81f10072 0x40e00a84d701d2) (w 0x25e44d880b50999 0xe741d3801314a2 0x3a40db84d70206 0x2d62b08de1002a))) (q (q (w 0x36a081c1b70035 0x34c08b40db836e 0x7c40208d1b1c56 0xd408184d71bba) (w 0xd4501804181b6 0x6dc110810301b6 0x292405a801501d2 0xa7401a40b58ac2)) (q (w 0x4ae15080348207 0xd2098c2470069 0xa4c01a41358536 0x5565ac8034829f) (w 0xd20adcb8d0069 0x7e401a41618992 0x5ae0ff803482cf 0xd20c2c6990069)))) (q (q (q (w 0x300c01a418b84da 0x6565178034831b 0xd20e1c5ad0069 0x83401a41d5840a) (w 0x496092803483cb 0xd20f4c2f10069 0x9c42b141eb997a 0x7ee0fd803483f3)) (q (w 0xd20ffc3090069 0x9c43c74205993a 0x83e2118034841b 0xd2109cbcd0069) (w 0x15ac01a421986aa 0x8ae17580348437 0xd211cc62d0069 0x164401a42478b5e))) (q (q (w 0x8d611a80348497 0xd212ec3ab0069 0x89401a426997f6 0x88e1118034844b) (w 0xd210ac2150069 0x252401a426d926a 0x4be097803484ef 0xd210bc2170069)) (q (w 0x6fc01a41338266 0x5760ae8034837f 0xd2100c2710401 0x36c01a4271876a) (w 0x240078252806b 0x26e0a8809a81b7 0x3a400a817b0075 0x1c7402580ee84a7))))) (q (q (q (q (w 0x2ecc5a940ef8472 0x8e60bd8a7f1356 0x37746d780931c55 0x29fc07782030472) (w 0x3a400a809b02f6 0x38ac0cf849a8127 0x5ec02580f9176e 0xc6c07480150126)) (q (w 0x4ac0f280988127 0x129c25f8bb68133 0x1a0c57880d31bba 0xc140bb80b905f6) (w 0x26c0bd82b11672 0x14d2077c0e9002a 0x5ec24d81991596 0x26410180ef176e))) (q (q (w 0x24c074801502f6 0x24e2b0831b04a6 0x3a400a817b00a9 0x6e200ac2970126) (w 0x29200ac01501ce 0x18c00a83fd0096 0xec074404b816a 0xee6f0804b02f6)) (q (w 0x37742af80390031 0x36bc6cb831b01a6 0x26c074803b002a 0x8845014019816a) (w 0xec00c80350082 0xa5c0748015036e 0x6e46f08a490ac2 0x3f4048401581ce)))) (q (q (q (w 0x257462185190136 0x1c0c38589b9131a 0x304a00cc55f0c12 0x388200fc015003e) (w 0x8f4411890703e2 0xd641d801505e6 0x73c49e89ab02b5 0x138a01dc17b0342)) (q (w 0x80c01a86eb0676 0x24dc344890f0512 0xdcc19b8946806b 0xeec34986851052) (w 0x80c6db89210e1a 0x10625f830f0abe 0x24f46d889df02b5 0x5ec0d081cf048e))) (q (q (w 0x15600a8dca8097 0x126a031c95d0721 0x18ac011819500fa 0x157c1fe89bd067a) (w 0x2edc6d7831b03e2 0xc3c179812f09ae 0xc6a011c01f00aa 0x8c1008daf006a)) (q (w 0x3e2011c055061e 0xcf4715849b035a 0x365c18d855f122a 0xc3c5db8daf1492) (w 0x8e00f802300aa 0x14d401ac1230715 0x7c5c78bb70336 0xea03ec02300aa)))))) (q (q (q (q (q (w 0x292418d8041025e 0x15403e8bb71b5e 0x7c17980230136 0x18c34840239bba) (w 0xee187878b06a2 0x402020cb8f0069 0x18e1fe81f51256 0x1f600e882b021d)) (q (w 0xc3c179883d00c6 0xd401d406389ae 0x18c30881f1003a 0x7c17984d71492) (w 0xbcc03e403580aa 0x15441e838d061e 0x122c4c681628077 0x34dc6cd897d0d12))) (q (q (w 0x2b340834063861e 0x126c217843500c6 0x49c0278c4b0156 0x18443f0838d003a) (w 0x130c6cb831b0076 0xbcc00a803509ae 0xd65db8055003e 0x12c06d83e50491)) (q (w 0x11cc587403b825e 0x2e4314896b0097 0xc3c4a382fb0572 0x1a6c237404f8246) (w 0x181c1df80c9090a 0x1c0c6af84a70946 0x1a0c33e892515e2 0x12c3de40638d02)))) (q (q (q (w 0xae405c86110c52 0x18c4a382fb009e 0x5bc1c58d9701a6 0x14d424d82030246) (w 0xec26b8a490636 0x66c0d181a1039e 0xbcc25f8055061e 0x8c00f80150aee)) (q (w 0x2edc01a809b02f6 0x6c407c40239bba 0xee352824c806b 0x12e15684c501fd) (w 0x26f424d842d1195 0x12a027c0551792 0x7c400e404b8776 0x38ac0278d970096))) (q (q (w 0xbcc6d780350abe 0x1541878a4909ae 0x1fc2a682ac806b 0x2c6c344867d131a) (w 0x7408384c51a6e 0x35c0f880391c56 0x135c1798015006a 0xc6c02a830f1492)) (q (w 0x14a00ac01f0046 0x365a01ac0411792 0x157c71580350096 0x1546d780f9061e) (w 0x5ec0118a490636 0xd600f80150136 0xe471581930a69 0xd4524805501ae))))) (q (q (q (q (w 0x3774011801f002a 0x7041b540158ac2 0x5614b8014803f 0xf52011c0c300ed) (w 0x11ac27c403587fa 0x1060d681748073 0x560dc80151bc1 0x52025c0450565)) (q (w 0x94412d40159c62 0x14e04487ca809f 0x5202ac3151199 0x125411a407d866a) (w 0x392c6614089802a 0x354c03a858f18da 0x89a049c015046a 0x9fc5ec82291452))) (q (q (w 0x330c06e812d005a 0x212c2af80e104fa 0x24c4278853108e 0x26600a8d530112) (w 0x214c42382150309 0x26600a809901ce 0x546a983fd04e1 0xa4408c889a814b)) (q (w 0xdc440d81f10f56 0x46400e40ab802a 0x20443d0899f03e2 0x208205ac01506e2) (w 0x15c410e809d0c42 0x23bc4e7895d0b0a 0x1a2434786910c9e 0x2f641bb80ab016a)))) (q (q (q (w 0xd3c109812d04fe 0x113c00e8347069a 0x29411a852f03e2 0x2641b88d530112) (w 0x6fc0c24099802a 0xf1c00a8099092a 0xf1c05240998132 0x541fe8191092a)) (q (w 0x2960708014813b 0x226044814b0131 0x101204ccb250029 0x2c741a6816106ce) (w 0xb0400a40b5802a 0x34e1af80148193 0x5206bc2450029 0x104400a40db9aa6))) (q (q (w 0x38609d801481bb 0x52074c1390029 0x4dc00a40ef825a 0x3f61a2801481f3) (w 0x5207fc3410029 0xd8c00a41018242 0x4861a38014820f 0x52091c34b0029)) (q (w 0x1f415d4127869a 0x25604a8014825b 0x52097c1310029 0xcfc00a413186c2) (w 0x4e61a18014826f 0x5209dc07d12a5 0x2cac00a41638942 0x5de256801482df))))))) (q (q (q (q (q (q (w 0x520c8c63d0029 0x257c00a416182c2 0x6160c280148327 0x520cacd630029) (w 0x2f7c00a419993ce 0x67e13780148337 0x520d1cc830029 0x1f40eb41ad98d6)) (q (w 0x5160a28014836f 0x520dcc1c30029 0x1f40ec41c19b52 0x73e10880148387) (w 0x520ebccbf0029 0x49400a41d998fe 0x7960f48014824b 0x520f4cd470029))) (q (q (w 0x31ec00a41f583f2 0x80670d801483f3 0x52108c5670029 0x9ac00a40d981b2) (w 0x8765068014842b 0x520ffc1ff0029 0x27a400a42278622 0x8e619080148453)) (q (w 0x5207ac0f50029 0x83c00a420d841a 0x1d603a8014841f 0x52041c0830029) (w 0x2c6400a423d8ffa 0x91e2408014848b 0x52109c2130029 0x15cc00a42198432)))) (q (q (q (w 0x93655780148493 0x52030c07d00c1 0x17400a413f827e 0x9461ab801480bb) (w 0x52129c2df0029 0x163c00a425b8afa 0x92e125801484d7 0x5211ac2350029)) (q (w 0x97400a426f870a 0x9a6134801484bb 0x52138c2e30029 0x4f400a427b963a) (w 0x88e1118014827b 0x52141ca4f0029 0x9b400a41298252 0x16e02d801484db))) (q (q (w 0x5213bc2770029 0x2c400a4085810a 0x6a60d480148163 0x52099c1330029) (w 0x393400a41bf837e 0xa4e51c80148523 0x5208cc1190029 0x1f401f401580f6)) (q (w 0x1ee03e8236807f 0x65403ec60503f5 0xb2408881fb84f6 0x9ee0448d4c846f) (w 0x96c0f2816b01ed 0x4960778107024a 0x9b406e8473027d 0xa9472580f7052f))))) (q (q (q (q (w 0xa6e097809504b6 0xa76307830f10a9 0x78427d857b011a 0x11dc06684bf09ea) (w 0xa6c13f81f1003a 0x93c15280fd01ee 0x353c645804d1a6a 0x1c0413881571616)) (q (w 0x4bc04a827b0112 0x3da046c27b0296 0x5a456e4095826a 0x322c69a832f097e) (w 0x2c2c6da8d4f0152 0x1d403e4169803a 0x1304104424f84d6 0x2dc11b80cd04aa))) (q (q (w 0x3bc0f881d1003a 0x6540e7807508d2 0xa403e8a0f0852 0x322c611827d005a) (w 0x9c40ab8b0b1a9e 0x23413d80890092 0xb613d81f08053 0x348414684bf0031)) (q (w 0x1e343ce87a70f5e 0x9d417e40198f56 0x4ea03ac685019a 0x9fc5c283771a76) (w 0x183c02a407d869e 0x2de6a78001034a 0xae4349807d00e9 0x12a41f8803880eb)))) (q (q (q (w 0x1d435886c311ca 0x13ca01cc0cd0246 0x11ac27d8961023a 0xb241c989670ca6) (w 0x95405b80390222 0xcbc21c80cd162a 0x353c0548c8b009a 0x740b48b0b1b6a)) (q (w 0x2240468029005a 0x2df409c81ea8053 0x15a40bd81250536 0xa43808d4f1916) (w 0x15a2016c08904f6 0x2240168c8b049e 0x2240a0802904f6 0xb606d804c8053))) (q (q (w 0x3da01cc0db1a99 0x37406481e50456 0xb407e81370072 0x1e5a016c029025e) (w 0x195c1bb88070592 0x46442340758d26 0x304440887a1133e 0x7c400e80750da6)) (q (w 0x84c13f812b0546 0x49c1a7811101de 0x8ac661407d8242 0x62403e80898192) (w 0x1f60168029013a 0x224026408d9a9a 0xa4016807d011a 0x3d41f2893e805b)))))) (q (q (q (q (q (w 0x97203ec02901b6 0x1f4099893f0546 0xb6014802d02f6 0x18344578055111d) (w 0x1f466182a30113 0x52c2f680db013a 0x52c6a6802d0052 0x12540df402d805a)) (q (w 0x36c10a82110432 0x9a42a0830280fb 0x4841b7819b03da 0x3a46618021033e) (w 0x754113807d01c2 0x860a080e701b6 0x1b5a014c02d0052 0x2ac427402d80a6))) (q (q (w 0x1f607e804c80a7 0x412046c0ff0099 0x2ae06d82690336 0x310a05bc1fd0309) (w 0x2c423d40818102 0x7846a740f58052 0x32dc13f8c1d1a06 0x104c09f80dd031a)) (q (w 0x5e414d80b90142 0x2c400e804903f6 0x3d407c80a50e02 0x7fc20240b18052) (w 0x3e4026815708ee 0x3d407c80a501ef 0x3e457f80b10052 0x18415640b18052)))) (q (q (q (w 0x3d609489fe80c3 0x5040a181630495 0x3e40108043114a 0x860588029048e) (w 0xa4021c0f90149 0xa42b280208053 0x8c41e082f68043 0x9b423d8021047a)) (q (w 0x8c427a402982aa 0xb541e48429029a 0x84014847b03ee 0x9b423c84048053) (w 0x29405a40b181b6 0xa423d81610162 0x1401c82488053 0x1db40ac40298052))) (q (q (w 0x117427a40b182da 0x1f6c05840b58a0e 0x2740fd8701052e 0x2c601080b50092) (w 0x7ec07ec12f052d 0x41601480a50e02 0x101423b80a50099 0x2c405281050006)) (q (w 0xeb415e40298052 0x5ac0698968820b 0x20841ae83768233 0x47640380590ede) (w 0x16c423d83690a49 0x330c2778235044a 0x1254010858d041e 0x48e01c80291a9a))))) (q (q (q (q (w 0x49604e807d0051 0x7f464581dd1615 0x23409082b904fa 0xa408881f1003a) (w 0x49604e81250246 0x51c1198985100d 0x71c05541299206 0x6140fe80250252)) (q (w 0x99c1b7861905da 0x4d407640ab869e 0xb2459441298482 0x47411f8d54825f) (w 0x4a4097864f0d12 0x2ac09082b90192 0x7c400e827f01b6 0x1ec42af85a68157))) (q (q (w 0x1ebc2c281150f2e 0x14c00e80ab0f4e 0x295c049852f03e2 0x3a4661827f046a) (w 0x44401080ef01c2 0x49406d81230052 0x9c05b898480a7 0x65c0e64027828e)) (q (w 0x13bc2d885250a52 0x33ac077858d041e 0x36c66182a30256 0x9601281848127) (w 0x51c0138233100d 0x30ac1568744804f 0x240c01387930f5e 0x9403a810b0d86)))) (q (q (q (w 0x48413482ed069e 0x6e422781e318da 0x9fc09581030126 0x3840748cc319d6) (w 0x36c09280290222 0x14c0f8801d04ee 0x1f4012c1230042 0x14e66180278052)) (q (w 0x9ac029814f0435 0x14e01380250246 0x3554033810504a9 0x34d40548b0b072a) (w 0xa744f94067803a 0x48415c806680eb 0x9c0298111011a 0x48c092802503e2))) (q (q (w 0x9464580210052 0x604135818a804b 0x11ec05280ef1986 0x9e06d802502a2) (w 0x25456140299a9a 0x96c07e82a5040a 0x5ec02e813100b6 0x2b0c117803c80a7)) (q (w 0x14c09380ed040a 0x96c05a81650a12 0x5ec02e813100b6 0x82029c7010042) (w 0x14c0c0817b06ca 0x14e0128029004e 0xe240f581191585 0x3bc0bd813904da)))))))) (q (q (q (q (q (q (w 0x59c1c4405b81d2 0x16c135804d01fe 0x9c012817b01d2 0x9e01080530052) (w 0x14c01380ef0301 0x7c44814025804a 0xa60528d4c804f 0x14e24a82351a99)) (q (w 0xa402980931a99 0x940a584950042 0x2f7400f819c8043 0x29405880f6803f) (w 0x9601080f90246 0x82014c03b10a5 0x6c411440218086 0x842b280248077))) (q (q (w 0x3a407080a28043 0x29404e802102ba 0x502012c0210282 0x9407c8021014a) (w 0x8401c81488043 0xdd201cc1fb004b 0x85c0ad40439b46 0x9401c80e901c2)) (q (w 0x18346a440218042 0xe63068dbe804b 0x178a029cbbf0041 0x18c40db405b80e6) (w 0xe2c447405d84ae 0x18346a6802100e6 0x1e42033c60d0f62 0x312a03ecd6503ae)))) (q (q (q (w 0x170425483b71452 0x194431d898705fa 0x208406682030592 0x27c70388cd0f62) (w 0x19c08880210c1a 0xb6402e8cb4811b 0x20202ec2890416 0x206357895d0dde)) (q (w 0x3ac0b784e50701 0x3532049c1c50562 0x94010408d811a 0x13141898260804b) (w 0x946fd407f80fe 0xc9403e4095811a 0x3a41e5896a80fb 0x27c26c838b1452))) (q (q (w 0x23404a860d1a9a 0x385c665851c811b 0x1cc0104095862e 0x98c4388374813b) (w 0x1b1c0278281050a 0x946b6404f8d12 0x15e25b8056804b 0x9604680df0049)) (q (w 0x9bc04c810706b1 0xf4c0c18cb2811b 0x28e1c787668133 0x5ec4e381d707b9) (w 0x5fc30680a2814b 0x3bc04c83d302fa 0x26601280670042 0x19c01280ef0639))))) (q (q (q (q (w 0x943068c3080cf 0x19c012817b011a 0x35b401280990746 0x19e0ef8248804b) (w 0xdd204cc9450049 0x19a051c30d03c2 0x37e2055c083142a 0x312c4108e190186)) (q (w 0x18346bb888f115e 0x34450a80b1803a 0x2c45b940b784f2 0x2dc0338bb31386) (w 0x35342f580250106 0x17ac04f80888163 0x17bc01280f90162 0x1d840af87428113))) (q (q (w 0x2c63c2830d0ece 0x9407c83a10111 0x5ec0ba80248113 0x22601280f90112) (w 0x9403380831a99 0x3463068854816f 0x2234406890500dd 0x340c02286890d1a)) (q (w 0x1be1448c1b028e 0x22b440880230eb1 0x306c681806f0d1a 0x9e404480d10512) (w 0x8e010802516ae 0x2dc0118a150039 0x51c1624023804a 0x39406a801d183a)))) (q (q (q (w 0x13b442981790172 0x1ba06dc847100e 0x1da037c0db196e 0x5e45d980b91836) (w 0x24dc34680690e66 0x2204456899f1022 0x8404f801d00de 0x94011808901b6)) (q (w 0x9407c83a116e6 0xa4452982828047 0x9404f800b00df 0x9407180231a9a) (w 0x17e401640238046 0x9407c8022805b 0x5ec11480248047 0xe7c3aa40238046))) (q (q (w 0x386405140779276 0x6b41a78d771042 0x5e4306801d0172 0x1834457802516ae) (w 0x9405b8a1501a2 0x9404180668113 0xa0438180c480cf 0x78417c8d030cfa)) (q (w 0x1f84061837b0772 0x35dc42a8821111e 0x20e0a3860d189e 0xc3425382030fd9) (w 0x386462588cd0186 0x743068d771042 0x17b42f5802101a2 0x27e0128089196e)))))) (q (q (q (q (q (w 0x20a051c9c30049 0xe400e8bb3183a 0x20c2a5847a8107 0x168401280210146) (w 0x359c04f80230112 0xb2041c0990047 0x2c07185ef1432 0x353401180250106)) (q (w 0x9407c8d4d0716 0x2cc5d980f48017 0x2c57f8101018e 0x6cc0ba400b804a) (w 0x2c01080250072 0xa4a011c02501f2 0x39c055402d87fa 0x353401289c30016))) (q (q (w 0x1252041c02501f2 0xea428682c30aae 0x27ec01183fd063e 0x3534012800b0106) (w 0x2a3c005c02501f2 0x8e0108039004a 0x127201cca150049 0x11ec54a81991752)) (q (w 0xad4118817303d2 0x336c30180a7027a 0x2c0128a5907fa 0x8c033803900ce) (w 0xe6012800b07c2 0x1bc19585f90929 0x353401280230072 0x8a033c0a30073)))) (q (q (q (w 0x19c01c8005006a 0x331401240059a9a 0x9407c80050016 0x11443a48338800b) (w 0x8e002814a8017 0x7c2012c005078d 0x140a44035800a 0x1d54186880c8073)) (q (w 0xc343c94067813a 0x20e033806f8e8a 0x260417d867d009d 0x1b4c3118a96809f) (w 0x2214447807b0086 0x22043aa880d1276 0x226010800500e6 0x1e9c3d88203009d))) (q (q (w 0x1d143ce87a10f26 0x84044878d0f46 0xd400e89030106 0xe40108243177e) (w 0xdd450f8c4c809f 0x19f4397868908c6 0x177417d80650836 0x1d54406893b0596)) (q (w 0x13c0298021013a 0x287c3b440838072 0x1c7c3448463155a 0xa24143867d0f56) (w 0x1ec4010898105f6 0x1e9c10180270113 0x1404187450f26 0xe402780530042))))) (q (q (q (q (w 0x1bc02980670107 0xa2033c0530106 0xa63a7884b01e6 0x1a0c5788057094d) (w 0x238c10183bb05f6 0xdac0a383e70052 0xbc0ce845b1206 0x5ec0a8809b0302)) (q (w 0x8401c804f00ce 0x28f2027c005078e 0x274054405785d2 0x5ec56580b280cf) (w 0x214c0a4802880df 0x1401a801d0046 0xa601288070042 0x207a041c1a10665))) (q (q (w 0xf6447d837d04b2 0x15c459688f9090e 0xa2447f8439008a 0x1a3c4e78689121e) (w 0x26649b869112ba 0x1d84247806111b1 0x1415980991036 0x2362030c021052a)) (q (w 0x184025876101f6 0x30740a482950106 0x8c0a38035003a 0x8401480050aee) (w 0x18606180568097 0x203204cc7591022 0x264022875500c2 0x740378c1d1b6a)))) (q (q (q (w 0x12c0118147006a 0x116014804f0042 0xae42db804705f1 0xd3c0c9824d0b06) (w 0x1b046818b2f04fe 0x11e07c80c303c2 0x11c3b3810f0ec9 0x1e41dd8062808f)) (q (w 0x1d6444088ad114a 0x11a025c0050042 0x51c014804b0106 0xe42bb8c1d003a) (w 0x13c0228023006a 0x207c07d8820808b 0xbc023c74b1022 0x307400e8029008a))) (q (w 0x36fa022c023006a 0x22c114878b034e 0x95407d80c31182 0x8460e8d4f1a6a) (w 0x1bc011801d0052 0x11c0278035008a 0x8c60e801d0052 0x116027803500de))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128657894416490),(2,1589363),(3,98967590600839),(5,9150670556728095531143),(6,98967590600843),(8,98967590600851),(10,106113409359986),(12,337599989490908801403079166941699171344414),(13,132506252337312),(14,14362787926),(15,75263934179647726854275105),(16,1589294),(17,2040002),(18,1589431),(19,819742003801505815),(20,927848188752363584),(22,129207046365331),(23,12214255649),(26,1761474),(27,927825095786094616),(28,1892546),(29,15100797081),(30,524949448326766583789735116945),(31,767557282543071790373213003798),(32,87421510426769),(33,215421214094086426219935694879),(34,8265069193210631733400),(36,1695883),(37,2765605501617927071659490390876205019612774455),(38,1917106),(39,927848188752412824),(40,1020135437826175645975857856537),(41,927848188752412736),(42,69521130482891247806177312),(43,579390092938286535329393614870),(44,123707273224246),(45,74961001739456565005901855),(46,3568530311641635819797157393001582385713922080),(49,3467930593980750763120406401560156361378422831),(51,128656686465055),(56,12987449133545797451801),(58,9150639008433979203639),(59,51512250300960637877750685256005312534),(60,93696215596118192817561625),(61,1072090532207275337998464704534),(62,9187406396344205713486),(63,4464634531226933575705),(64,8702173816715003343000882062680096),(66,15101214877),(68,306286367212524067836016878036502314164246),(70,12953321629),(72,56831271426894235268499945912483307554),(73,8892384612297599033489),(74,58491062434012390153147483825172111382),(75,36574175471421784959868953),(77,704545),(78,13019766815),(80,14161666199),(82,67706967152371988178370593),(84,15705161806),(86,309521583406471140555536924704),(87,1008893188419813409),(88,792354166447888987564481568800),(90,123709353574514),(93,36574286124867380379582496),(96,8486322008208714358823),(99,1008911880117420065),(100,12148170866),(101,8892389110400608125042),(105,12953559221),(107,15772000427),(108,129204562944139),(110,873796743262683250),(112,1269899),(115,1581239),(117,1085473624411078809),(119,1286299),(120,4746383458970722491789617708376089),(121,103669853607938883508887577),(124,1302683),(127,12685041819),(132,36573843362474465589395478),(134,128652524511263),(137,708162756804192770913386881046),(139,36573806464473370882072601),(141,41210611604507597074156980532410581022),(143,128653464829999),(144,12617924778),(150,1378164161628233746),(160,1917111),(162,1008912432087941150),(163,1116998272919207993),(164,1892466),(165,2039922),(168,215),(169,1085491218274820249),(171,1917109),(172,116561924391106),(182,1013426478418354370),(183,132504104575136),(184,1085491219483205826),(187,13557194866),(192,105563720744993),(200,129205569691802),(203,1013429226861772953),(206,864778000075456545),(209,15772303499),(212,129207381893277),(213,121509458231453),(222,708172734500965669382224347167),(224,113260100632654),(225,4206091864025759563782),(235,106114483224721),(236,7121271962754857705502),(237,4206335084793312657414),(239,873792345753075846),(241,124804368777350),(243,9150454358654194024600),(247,871584749322576784880501506073),(248,1761394),(249,114912522731674),(250,70729318477786623937232943),(252,14765605021),(256,129207784521867),(259,1013424276106354777),(262,1053945678844493871),(270,14765670559),(271,869296444452053127),(272,8892344060109743456401),(273,15772180526),(276,1310879),(278,9187491965289096282257),(279,1013426478418247825),(284,1058459725308903581),(289,1008911880251703329),(290,14094516383),(296,134156190376050),(297,132504104444049),(298,15704719384),(301,106115020046450),(303,9150593972440189042721),(306,8892375602350840627376),(309,106115020177522),(312,15705063571),(321,11946770591),(325,70730462473187559621140594),(326,9150449851754554531870),(327,1013428676434862225),(330,5030631862445970836595770831593519),(332,129206509387803),(339,106390084357094681826557981),(340,1823976541990764550),(342,12618117929805699014681),(343,136355885293748),(351,103367622153040725921095702),(356,10551929453568162258970),(361,1013428677374115997),(366,127004197232670),(372,1916979),(375,1805998431794724936),(378,8301962681355768897583),(395,581894384839842749094849404950),(403,128658296512614),(404,1008911880251473953),(407,1053968770467029063),(408,954878033860771985),(412,9150670556728431222991),(425,1013423728632537241),(453,129206509387930),(456,106394143028113660692848672),(466,8486430115488344629279),(470,123708078497937),(471,7464540824947335655428507786666014),(478,9150296712870456139806),(482,132505044328583),(483,1499250),(486,255032575083620988169172074518),(491,131957167767759),(495,1099002567986659442),(496,15100797085),(497,279805884528870633537433624608),(499,9150449838560012861473),(509,15705047104),(543,869295894763405457),(546,124808731189362),(548,12618009843414642122777),(550,15235440754),(551,15235178610),(558,14295916658),(567,1522279351851835410),(580,26297162157928486757777430),(588,846820506821127387566534443087),(591,8154420235271450837128),(611,8154402232967904018479),(618,3481903),(625,279794095989347741577211330592),(628,12987052816778924843040),(657,4464580488031405129753),(692,1053965470992179231),(694,54408192786752015330115617),(704,72845492303149400416706591),(753,9150512907648506642489),(797,3449143),(800,3547439),(807,3383583),(810,3514655),(834,3547447),(848,711649014735487006),(885,11142297321521979711530),(895,1080969473349263407),(956,927827291655610446),(997,1008886590141939808),(1019,106115490054193),(1137,8486213926217247629345),(1140,13893189713),(1141,15772278985),(1143,3383655),(1145,1445673074652561430),(1147,9150621011627119288416),(1153,963870386419859479),(1155,299615645461891771489036132384),(1160,7600716163088030679087),(1172,129207381934287),(1173,118211393175687),(1175,1058469621786099919),(1181,8486430115490425069607),(1187,11437526296992653131814),(1198,3514721),(1208,1008893188151312417),(1213,36574286156372784414244886),(1214,36574286084320138514333728),(1215,2629943),(1218,16926990787607296603275286),(1221,26599578080260235488083990),(1222,3383639),(1229,9150593984536427307062),(1231,9150593972441799458873),(1237,87971601784979),(1244,3383631),(1246,15772287183),(1247,1053928081825734717),(1251,1008893188419747873),(1252,8486213928416270622745),(1255,3481969),(1258,106115020226720),(1277,12953313437),(1300,15772278982),(1306,8265069192108837552161),(1310,279794095952431733781381193750),(1312,1008893187614048303),(1323,8855495607955443761286),(1338,1950094376806318112),(1343,10738720907),(1345,9150598488137598763160),(1351,123705729695889),(1352,819742553758736438),(1355,12986944727638752886809),(1357,19647110851799450076315670),(1369,132505044304017),(1377,711654513233231905),(1386,26599578080273431238426646),(1394,869282149592907921),(1395,7464496241572475404430595062095889),(1398,132506252337354),(1400,3514711),(1406,927841589400092719),(1407,10671570977),(1413,15704965174),(1419,11437373169657520209951),(1432,1085473625686147217),(1441,1085473625417654417),(1451,10671562899),(1459,106114214731921),(1461,869298094323531929),(1481,8892339564757392293904),(1485,129207784562858),(1490,8486511180284925698087),(1493,86871082917935),(1494,113260302041135),(1495,1008919576832639023),(1498,129207717437594),(1528,53199082463666751790989448),(1548,9150548930945954291766),(1550,1117015867252736089),(1553,128652659474566),(1557,8486430102296889712670),(1558,127004197142558),(1573,1035941172315086919),(1578,7121168378859754864656),(1579,1117019159747502185),(1590,124806650757288),(1605,15704768542),(1616,9150620988537844391975),(1625,1008919572671488031),(1627,87421510426759),(1634,123708011438234),(1646,132506923573455),(1665,96723215973969593341706272),(1669,10671595553),(1673,1085495067438227601),(1674,7600923336367873310753),(1683,71032989121043388664766598),(1690,16644915320),(1692,37783396393906147640672288),(1693,128655746375744),(1703,15705309280),(1711,108202661326189092844003375),(1720,26296534923593984359268377),(1726,927825089276403736),(1728,8486322008206566809616),(1731,7600869300870536618015),(1733,1080977170870698031),(1746,240186664156269352916145717279),(1749,819723307741077527),(1754,16108044400),(1758,79173159346223),(1790,9150512868060786516039),(1797,113262785183791),(1803,1116978477548707933),(1806,869295894964707473),(1810,927847080649941023),(1817,129206576603207),(1837,299615645461891771488432029721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8403b80c105f5 0x1860618036808f 0x11e681897f008d 0x51c01486ff00c2) (w 0x6d411440618042 0x140f8801d00c2 0x13c02280230072 0x36042ae852280c3)) (q (w 0x9fc14382650e7e 0x2d406180470042 0x2a3c01b800501f2 0x7c400e803900c2) (w 0x13c002802101f2 0x8c0a380450052 0x11e0bd8228806f 0xbba01bc04f006e))) (q (q (w 0x1c9404886b50866 0x2a3c2ec80bd08de 0x26344be84a70932 0x2084028835d1372) (w 0x241c1e8881b02e2 0x7460c81590776 0x3e45da81f1016a 0x204c3db802f0042)) (q (w 0x1643b7881f0e96 0x20340028149102e 0x13c0118147006e 0x36f201bc0450052) (w 0x9546b889bf0c1e 0x2bfc01482e90152 0x3e454783e1003a 0x114010804f006e)))) (q (q (q (w 0x140f880371616 0x25c4294029804a 0x1d3c403884f1096 0x8402b8db4806f) (w 0x444479404584aa 0x8411c81f30162 0xa447583fd137a 0xfec14c8984809f)) (q (w 0x2fc01c884b0406 0x843cb874f100e 0xa41e38023028e 0x30744c54051800a) (w 0x28a45768111076e 0x141e3801d0716 0xa4027805787fa 0x2044576881a809f))) (q (q (w 0x207c60c83171cb6 0xff4027874b102e 0x1401483c7003a 0xd448180390042) (w 0x14400283c70046 0x25740388428809f 0xce434183b71a9e 0x131415c8b1715aa)) (q (w 0x11469a8255009a 0x74481804f1616 0xe40288147006a 0x1401483c70046) (w 0x257469c81ee808b 0xbec3d086830996 0x9c3d887af0112 0x1d143c987a70406))))) (q (q (q (q (w 0x51c0288039008a 0x141e380210046 0xe400d8036804f 0xf1c04d817b0042) (w 0x90c00f80050052 0x26f412a401b804e 0x90c0ce8453030e 0xde00d8029004e)) (q (w 0x2bc41568e331915 0xb7447180790d06 0x6c01b87450f62 0x67400f83e708a6) (w 0x9c04d8243005e 0x1401483c70042 0x7e07c838a8037 0x2c2c12a8a3d1b69))) (q (q (w 0xa400f801a804f 0x215400f8d3a806f 0x74a022c0290036 0x2acc1e2800b0356) (w 0x2840158027043a 0x740bc80c302ea 0x1240f882b901ba 0x8412a804d01f2)) (q (w 0xa41e380230036 0x2c2c01b8045000a 0x2e00283c7006e 0x2c0bd82290035) (w 0x187436984e88017 0x2204447807f00f6 0x1cc49d8885111a 0x846be8021000a)))) (q (q (q (w 0x112200dc00b01ce 0x1e9c3d787a101e6 0x8400d87451856 0x74481802315fa) (w 0x2c0738021006a 0x72c03e401b8072 0x6c010809d175a 0x315411640278016)) (q (w 0x9c3ce80690e3e 0x2c00d85170042 0x22240e58220804f 0x2234291855f175a) (w 0x8404e893b110a 0xd4013801d0036 0x35f401c800b01ce 0x45c3d7401b8042))) (q (q (w 0x6c3a28c2b0f4e 0xd400e80390042 0x2bf4013800b01ce 0x6e00580e70042) (w 0x295a013c3271199 0x1241fe802d1256 0x328418b8ba48053 0x193c3638094805b)) (q (w 0xe2c089803781de 0x15c14a404587fa 0xe400d8021008a 0x2c0738903003a) (w 0x11601a8023183a 0x1942ae8d130e81 0x183c2918c5711b6 0x95401380010406)))))) (q (q (q (q (q (w 0xd400e80451a6a 0x6c00580e70042 0x26f2022c0230072 0xf5c226892f02da) (w 0x146002804f99ba 0x36d202bc01b008a 0x80c291855f0672 0x15c69a8255004e)) (q (w 0x840228035003a 0xe400d800b01ce 0xd43cf40458046 0x147c369868500f2) (w 0x1e841de89bd085a 0x1e9c3d78c8b00a2 0x6c01080450e8a 0x2042022c0230072))) (q (q (w 0x14400e8903062e 0x6c0028b0b03e2 0x114011881f0f26 0x1cda00dc00b01ce) (w 0x221403481750366 0xc4c0318078808b 0x843bc8e170776 0x37f42534051800a)) (q (w 0x1b1c342898d00f2 0x1140288a970da6 0x15dc4fd80210186 0x2c073801d0072) (w 0x3e40118035183a 0x2e457240458036 0x1a4253871b00a3 0xeec15386c7131a)))) (q (q (q (w 0x1d9c3b2875d0e86 0x27ec01080450eaa 0x2c073801d0072 0x3e40118035183a) (w 0xc4c02540458036 0x15dc0228759115a 0x2c073801d0072 0x7c0118035183a)) (q (w 0x3c43c540458036 0x9544578d351182 0x430780e7003a 0x27ec011804503e2) (w 0x600580050036 0x2c022c0f91989 0x6c02280008097 0xaac5f840018016))) (q (q (w 0xafc0288724808b 0x2032028c0e700d2 0x8c40f8051003e 0xe440b8b0b1522) (w 0x141428d86c7131a 0xd400e88210982 0x1dbc3a580211022 0x39c00d89fb0002)) (q (w 0x12c00d40018016 0x1400a40018002 0x2c00080af12e2 0x15b402f8086802b) (w 0x56401e83ed001a 0x5440118a83045e 0x23456181d7051e 0x2c00a800102f6))))) (q (q (q (q (w 0xf64e4875c8037 0x78c63680330089 0x2d40d180ff07be 0xabc00d825108ba) (w 0x75c147802303ce 0x140bd808d1586 0xce0058001002a 0x9fc11d83050799)) (q (w 0x34c4ea826b070e 0x544481817b000a 0x39c000802f0406 0xf401980210016) (w 0x524000817b011a 0x832019c00b000a 0x141c00d80c901a6 0x23456181d70516))) (q (q (w 0x40bd80050042 0x11c019800b002a 0xe946d240018002 0x1b8c47780808017) (w 0x6e6c58020802b 0x2a019c50f0351 0x2ebc029828900b6 0x1e82005c01d0042)) (q (w 0x7400d800b0032 0x8c01c8005006a 0x172005c02115fa 0x261426a8689060e) (w 0x236408886530c9e 0x6f442988bd0fba 0x15dc01083170716 0x1ac0e14019819a)))) (q (q (q (w 0x26144bd801705b6 0x23dc3e5804309c6 0x211c4cf88ad1152 0x84066802d0032) (w 0x141fe81770092 0x241a00bc029003a 0x1e9c3d587af097e 0x663cb828d0f42)) (q (w 0x205c2af88e907c5 0x204440f899b1036 0x7400c8017100e 0x8400583fd0052) (w 0x312a005c0230072 0x1c3430384a70c3e 0x10c03d84bf0d86 0x178c49d8885111a))) (q (q (w 0x140108e25013a 0x8c01a801d019a 0x5e0108cb30072 0x1ec469c80ad0235) (w 0xa343d087af097e 0x7400b80198f2e 0x29d200bc023006a 0x146c05d86d30c3e)) (q (w 0x5c57e401b9a72 0xdc0de40178042 0x109a014c0cd0716 0x8401480651726) (w 0xb601a801d07fa 0x6200dc4bf0035 0x5c01a801d005a 0x109a00cc0230016))))))) (q (q (q (q (q (q (w 0xff400c87930b02 0xf1c010800b002e 0xfc164400b800a 0x66077838a802f) (w 0x5a016c4030401 0x19bc339863b0caa 0x5e06680050042 0x13c01082f50001)) (q (w 0x14a005c00b000a 0xde00581810032 0x60201ecbaf0041 0xf400cc00b0032) (w 0xde0058037031e 0x4b438185db0c0d 0xaa46af867911de 0x1b4002802103b6))) (q (q (w 0x251c17d808f019e 0x6451a8c2b00c6 0x1e5c3c683290aee 0x1461687a70406) (w 0x12fc1468021005e 0x2c04d802304be 0x345200cc0370f42 0xff4169822f1756)) (q (w 0xcc0fc80b5032e 0x5ec010850b01de 0x60400080250032 0x2a6a005c0050016) (w 0x36d418782b90512 0x34d200ccd35009a 0xedc559402580ea 0x19456a888f0e82)))) (q (q (q (w 0x12fc15c80730036 0x1346a780250032 0x841fd80cd1a6a 0x140f8801d1616) (w 0x322a00cc0230016 0x2c0a080190016 0x6400585688033 0x2a200cc00b1916)) (q (w 0x138c6da80730672 0x9c1018023004a 0x8458583fb0072 0x2c02682b90032) (w 0x81a019c00b1916 0x157c197810902da 0x34d4235845d0912 0x52c0428203004a))) (q (q (w 0x1346da80270572 0x6040a9800b0042 0x400c817b000a 0xcc04d802f019a) (w 0x5040058c8b0072 0x32dc0fa400b8016 0x1401080f90092 0x10400040198002)) (q (w 0x2442017c00b01f2 0xce010800116ae 0x3640d184450059 0x465b8032805b) (w 0x2c01680f9005e 0x6c00e402d800a 0x7c4585802500aa 0x34d40548d4f07f6))))) (q (q (q (q (w 0xe4002802d0046 0x2c00f801b805e 0x66005801b0032 0xbc00c8d0b018d) (w 0xec00040198016 0x141e3800b0032 0x660d782288017 0x14070825b0019)) (q (w 0x19c645400d8016 0x1f404e81d88037 0x400581c5065a 0xaac70e8bf0803f) (w 0xc018821f000e 0xe000800b038a 0x2d9c008800d14ad 0x140c8825b0006))) (q (q (w 0x75a006c00b0002 0x460058001038a 0x2bf444280170dd5 0xe0c11d827f00e6) (w 0x87c00180d304d6 0x40e28021000a 0x70200bc00b01ce 0x84008801700e6)) (q (w 0x3400580e7003a 0x154a008c039006a 0x30ac101855f002a 0x1e743d387af0f56) (w 0xe401087930f42 0x15dc008800b01ce 0x39c01a801d003e 0x361c0a240118016)))) (q (q (q (w 0x2cc4075816f0646 0x71401080111686 0x2daa008c00b0002 0x2d9c052801581a6) (w 0x5e000800b038a 0x36008800d01de 0x440068253002d 0x845d6801b0016)) (q (w 0x460dd808c801b 0xa0a00dc00b0002 0x26ac00281df01ba 0x6bc07c817301aa) (w 0x2a00fc0010016 0x3600680010032 0x5600580150001 0x1174015849f1251))) (q (q (w 0x26f401883311452 0xf5c1fe817703c6 0x400581c5000a 0x10fa00cc00d0092) (w 0xc3868609060a 0x3342af807b097e 0x2c2c69a81571846 0x322c0138db504e2)) (q (w 0x71407380050042 0x1a001c0010016 0x7145b381d7002a 0xa003c0010016) (w 0x8c00e800d0092 0x6401a800b01ce 0xe00c8d4f0072 0x400581c50119)))))) (q (q (q (q (w 0x82001c003002e 0x33403d4015823e 0x843b487810ede 0x5e00580e7000a) (w 0xeba00ac0030029 0x273c28284a51b56 0x1b1c3668017131a 0x12fc1c8846b0da6)) (q (w 0x8c27d8e171252 0x7401080391482 0x2c073800d006a 0x2b9c40f40178006) (w 0xebc01487251036 0x5c28e86cd139e 0x290401189bd085a 0xd400e80210072))) (q (q (w 0xc00580e7001a 0x40058011002a 0x5ec046800a8023 0xe0018011138e) (w 0x115468980071a4d 0x7c40a480010126 0x1e002800b001a 0x434008c0050195)) (q (w 0x1c006802109f6 0x4426389bc802b 0x740a580210052 0x34073800503e2) (w 0xc00d8007138e 0x1ec36940118016 0x34d401380cd09d2 0x8400a80111616)))) (q (q (q (w 0x7c400e814b0292 0x1c4e380e7000a 0x4600580030036 0x145cd844f0241) (w 0x9cc10f87f6802b 0x1a8400a823b01ae 0xff436981770c82 0x1e9c64582a70406)) (q (w 0x1e4c3d887690f5e 0x40108011028a 0x7c400e814b0292 0x3402480e7000a) (w 0xc00d8007138e 0x1c0108a410016 0x29fc00f40038006 0x2c0008003035e))) (q (q (w 0x2c00083530007 0xc01083ad175a 0x72411440058002 0x400180050016) (w 0x2001c0090003 0xe5c00040058736 0x260078000800f 0x2005c0130001)) (q (w 0x382c000400d8732 0x41118c22801f 0x3c004800b0006 0x10ac002800d048a) (w 0xd000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h7 h59 h61 h95 h109 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4032,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,Z1894,Z3086⟩,⟨⟨(R Z401 u71 71),Z4105,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1184,(R u34 Z2119 34),Z3577⟩,⟨Z607,(R u123 Z1383 123),Z2343,Z3854⟩,⟨Z780,Z1649,Z2733,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4049 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R u61 Z3185 61)⟩,⟨⟨(R u65 Z447 65),(R Z4123 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,Z2170,Z3642⟩,⟨Z647,Z1427,Z2472,Z3899⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z2859,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4066,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1053,Z2028,Z3339⟩,⟨⟨Z519,(R Z4151 u126 126),Z519,Z519⟩,Z1268,Z2230,Z3722⟩,⟨Z677,Z1479,(R u34 (R u18 Z2561 18) 34),(R Z3917 u126 126)⟩,⟨Z818,Z1777,(R u61 Z2931 61),Z3991⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4086,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1107 82),Z2056,Z3496⟩,⟨⟨Z551,(R Z4167 u126 126),Z551,Z551⟩,(R u82 Z1319 82),Z2267,Z3789⟩,⟨Z720,Z1528,Z2653,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z3001,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z938,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,Z1191,(R u34 Z2131 34),Z3614⟩,⟨Z614,Z1398,(R u109 Z2357 109),Z3862⟩,⟨Z784,(R (R Z1656 u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3317⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3680⟩,⟨Z652,Z1437,(R (R Z2485 u111 111) u128 128),Z3903⟩,⟨Z806,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z2041,Z3445⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,Z1282,Z2241,Z3759⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z822,Z1790,(R u123 Z2952 123),Z3996⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4092,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1114 82),Z2063,Z3517⟩,⟨Z561,(R u82 Z1328 82),Z2273,Z3800⟩,⟨(R u7 Z735 7),Z1538,Z2673,Z3940⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),(R u127 (R u123 Z3045 123) 127),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R u98 Z2145 98),Z3618⟩,⟨Z618,Z1403,Z2368,Z3866⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),Z2767,Z3963⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R u82 Z1008 82),Z2014,Z3323⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,Z1228,(R u123 Z2212 123),Z3688⟩,⟨(R u109 Z657 109),Z1442,Z2513,Z3907⟩,⟨Z810,(R u98 Z1740 98),Z2901,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z261,Z4076,Z261,Z261⟩,Z1072,Z2045,Z3463⟩,⟨⟨Z539,Z4159,Z539,Z539⟩,(R u18 Z1290 18),Z2254,Z3763⟩,⟨Z705,Z1503,(R (R Z2616 u55 55) u59 59),Z3926⟩,⟨Z827,Z1799,(R Z2963 u125 125),Z4006⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4096,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1129,(R u109 Z2091 109),Z3540⟩,⟨Z565,Z1337,(R u109 Z2320 109),Z3828⟩,⟨(R (R Z772 u71 71) u111 111),Z1606,Z2691,Z3945⟩,⟨(R u82 Z907 82),Z1852,(R u127 (R u123 Z3055 123) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,(R u98 Z1944 98),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u98 Z2157 98),Z3635⟩,⟨Z632,Z1413,(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z2783,Z3967⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,Z1021,Z2019,Z3328⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1235,Z2224,Z3706⟩,⟨(R u109 Z663 109),(R u61 Z1457 61),Z2541,Z3913⟩,⟨Z814,Z1751,(R (R Z2910 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,(R u18 Z1083 18),Z2052,Z3488⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,(R u18 Z1305 18),Z2261,Z3773⟩,⟨Z715,Z1513,(R u123 Z2635 123),Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2977,Z4011⟩⟩,⟨⟨⟨Z392,Z4100,Z392,Z392⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u109 Z2103 109),Z3560⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3832⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R u61 Z2705 61),Z3949⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),(R u127 (R u123 Z3062 123) 127),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4033 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u109 Z1898 109),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z402 u71 71),Z4107,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1186,(R u34 Z2122 34),Z3578⟩,⟨Z611,(R Z1388 u95 95),Z2344,Z3858⟩,⟨Z781,(R Z1653 u95 95),Z2736,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),(R (R Z2005 u111 111) u119 119),(R u61 Z3187 61)⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,(R (R Z2191 u47 47) u59 59),Z3644⟩,⟨(R u109 Z648 109),Z1432,Z2474,Z3900⟩,⟨Z797,(R u98 Z1730 98),Z2878,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1057,Z2031,Z3437⟩,⟨⟨Z522,(R Z4152 u126 126),Z522,Z522⟩,Z1273,Z2231,Z3724⟩,⟨Z678,Z1481,(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨Z819,Z1778,(R u123 Z2940 123),Z3992⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1108 82),Z2057,Z3500⟩,⟨Z555,(R u82 Z1322 82),Z2268,Z3791⟩,⟨Z721,Z1529,Z2655,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R Z3012 u126 126),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4037,(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R u34 Z1922 34),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4111,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,(R u34 Z2134 34),Z3615⟩,⟨Z615,Z1399,(R u109 Z2359 109),Z3863⟩,⟨Z785,(R (R Z1657 u95 95) u128 128),(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3318⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,Z1225,Z2200,Z3683⟩,⟨(R u109 Z653 109),Z1438,(R (R Z2486 u111 111) u128 128),Z3904⟩,⟨Z807,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4073,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,Z2042,Z3452⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,Z1285,Z2242,Z3760⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),Z2594,Z3923⟩,⟨Z823,Z1791,(R u123 Z2953 123),Z4000⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4093,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1115 82),Z2064,Z3524⟩,⟨Z562,(R u82 Z1329 82),(R u109 Z2307 109),Z3813⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2678,Z3942⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R u127 (R u123 Z3049 123) 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,(R u98 Z1938 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z423 1),Z4116,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u98 Z2148 98),Z3619⟩,⟨Z619,Z1404,Z2370,Z3868⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2768,Z3964⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u82 Z1009 82),Z2015,Z3324⟩,⟨⟨Z497,Z4143,Z497,Z497⟩,Z1229,(R u123 Z2216 123),Z3697⟩,⟨Z658,Z1444,Z2525,Z3909⟩,⟨Z811,(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z262,Z4077,Z262,Z262⟩,Z1075,Z2046,Z3464⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,(R u18 Z1293 18),Z2256,Z3764⟩,⟨Z706,Z1504,(R (R Z2619 u55 55) u59 59),Z3927⟩,⟨Z829,(R u34 Z1802 34),Z2965,Z4007⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4097,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2096 109),Z3542⟩,⟨Z588,Z1341,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3829⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2692,Z3946⟩,⟨(R u82 Z909 82),(R Z1877 u45 45),(R u127 (R u123 Z3056 123) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u98 Z1948 98),(R u61 Z3182 61)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R u98 Z2158 98),Z3637⟩,⟨(R Z643 u45 45),Z1421,(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z2795,Z3968⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1023,Z2020,Z3333⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,Z1260,Z2226,Z3716⟩,⟨(R u109 Z664 109),(R u61 Z1465 61),(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z815,Z1763,Z2912,Z3985⟩⟩,⟨⟨⟨Z293,Z4081,Z293,Z293⟩,(R u18 Z1087 18),Z2053,Z3489⟩,⟨⟨Z546,(R Z4164 u126 126),Z546,Z546⟩,(R u18 Z1306 18),Z2262,Z3774⟩,⟨Z716,Z1515,(R u123 Z2640 123),Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),Z2978,Z4012⟩⟩,⟨⟨⟨Z395,(R Z4101 u126 126),Z395,Z395⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u109 Z2109 109),Z3561⟩,⟨Z599,(R (R Z1366 u31 31) u59 59),Z2329,Z3847⟩,⟨Z777,Z1643,(R u61 Z2709 61),Z3950⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),(R u127 (R u123 Z3063 123) 127),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1901,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z404 u71 71),Z4108,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1187,(R u34 Z2125 34),Z3579⟩,⟨Z612,Z1394,Z2345,Z3860⟩,⟨Z782,(R (R Z1654 u95 95) u128 128),Z2745,Z3957⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R (R Z2006 u71 71) u111 111),Z3195⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R (R Z2193 u47 47) u59 59),Z3661⟩,⟨Z650,Z1433,(R (R Z2482 u111 111) u128 128),Z3901⟩,⟨Z804,(R u98 Z1731 98),(R (R Z2880 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4068,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2039,Z3439⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,Z1274,Z2233,Z3756⟩,⟨Z694,Z1490,(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨Z820,Z1779,(R u123 Z2941 123),Z3994⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4090,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1109 82),Z2059,Z3505⟩,⟨Z556,(R u82 Z1323 82),Z2269,Z3792⟩,⟨Z723,Z1532,Z2656,Z3938⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),(R Z3016 u126 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4038,(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4112,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1197,(R u34 Z2135 34),Z3616⟩,⟨Z616,Z1400,(R u109 Z2362 109),Z3864⟩,⟨Z786,Z1659,(R (R Z2752 u119 119) u125 125),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z2011,Z3319⟩,⟨⟨Z472,Z4139,Z472,Z472⟩,Z1226,(R u123 Z2210 123),Z3684⟩,⟨(R u109 Z654 109),Z1439,(R Z2487 u128 128),Z3905⟩,⟨Z808,(R u98 Z1737 98),Z2897,Z3978⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4074,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z2043,Z3458⟩,⟨⟨Z531,(R Z4157 u126 126),Z531,Z531⟩,Z1287,Z2250,Z3761⟩,⟨Z702,(R (R Z1499 u95 95) u125 125),Z2604,Z3924⟩,⟨Z824,Z1795,(R u123 Z2954 123),Z4002⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1119 82),Z2068,Z3536⟩,⟨Z563,(R u82 Z1331 82),(R u109 Z2309 109),Z3823⟩,⟨Z751,(R Z1551 u126 126),Z2680,Z3943⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4043,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,(R u98 Z1942 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4117,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u98 Z2152 98),Z3620⟩,⟨Z620,Z1406,(R Z2381 u126 126),Z3874⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2778,Z3965⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,(R u82 Z1010 82),Z2016,Z3325⟩,⟨⟨Z498,Z4144,Z498,Z498⟩,Z1231,(R Z2218 u111 111),Z3703⟩,⟨(R u109 Z659 109),Z1447,Z2537,Z3911⟩,⟨Z812,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨Z275,(R Z4078 u126 126),Z275,Z275⟩,Z1076,Z2047,Z3465⟩,⟨⟨Z543,(R Z4161 u126 126),Z543,Z543⟩,(R u18 Z1297 18),Z2258,Z3765⟩,⟨Z713,Z1510,(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2966,Z4008⟩⟩,⟨⟨⟨Z353,Z4098,Z353,Z353⟩,(R (R Z1176 u71 71) u95 95),(R u109 Z2097 109),Z3543⟩,⟨Z590,Z1349,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3830⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2697,Z3947⟩,⟨(R u82 Z910 82),(R u109 Z1880 109),(R u127 (R u123 Z3057 123) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u98 Z1949 98),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u98 Z2160 98),Z3639⟩,⟨Z645,Z1425,(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),(R Z2804 u126 126),Z3969⟩⟩,⟨⟨⟨Z186,(R Z4064 u126 126),Z186,Z186⟩,Z1048,Z2021,Z3335⟩,⟨⟨Z516,Z4149,Z516,Z516⟩,Z1262,Z2228,Z3719⟩,⟨Z665,(R u61 Z1466 61),(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨Z816,Z1768,(R u61 Z2919 61),Z3986⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),Z2054,Z3493⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,(R u18 Z1308 18),Z2265,Z3784⟩,⟨Z718,Z1516,Z2647,Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2990,Z4013⟩⟩,⟨⟨⟨Z399,(R Z4102 u126 126),Z399,Z399⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2114,Z3572⟩,⟨Z601,(R (R Z1367 u31 31) u59 59),Z2341,Z3848⟩,⟨Z778,Z1644,(R u61 Z2718 61),Z3952⟩,⟨Z917,(R u109 Z1892 109),(R u123 Z3068 123),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,Z1190,(R u34 Z2128 34),Z3613⟩,⟨Z613,Z1395,(R u109 Z2356 109),Z3861⟩,⟨Z783,(R (R Z1655 u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3203 u64 64)⟩,⟨⟨(R u65 Z452 65),Z4136,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,(R (R Z2195 u47 47) u59 59),Z3670⟩,⟨(R u109 Z651 109),Z1436,(R (R Z2484 u111 111) u128 128),Z3902⟩,⟨Z805,(R u98 Z1732 98),(R (R Z2881 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,Z2040,Z3441⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,Z1280,Z2236,Z3758⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z821,Z1789,(R u123 Z2942 123),Z3995⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4091,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1113 82),Z2060,Z3506⟩,⟨Z557,(R u82 Z1325 82),Z2270,Z3794⟩,⟨Z724,Z1534,Z2670,(R Z3939 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R Z3017 u126 126),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4039,(R u65 Z30 65),(R u65 Z30 65)⟩,Z949,(R u98 Z1936 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z420 1),(R Z4113 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R u34 Z2137 34),Z3617⟩,⟨Z617,Z1401,(R u109 Z2364 109),Z3865⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2753,Z3962⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4057,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1007 82),Z2013,Z3321⟩,⟨⟨Z486,(R Z4140 u126 126),Z486,Z486⟩,Z1227,Z2211,Z3686⟩,⟨Z656,Z1440,Z2488,Z3906⟩,⟨Z809,(R u98 Z1739 98),Z2898,Z3979⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4075,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1070,Z2044,Z3460⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,Z1288,Z2253,Z3762⟩,⟨Z703,Z1500,(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z825,Z1796,Z2958,Z4004⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4095,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1120 82),(R Z2089 u45 45),Z3539⟩,⟨Z564,(R u82 Z1332 82),(R u109 Z2311 109),Z3826⟩,⟨(R (R Z771 u71 71) u95 95),(R Z1552 u126 126),Z2690,Z3944⟩,⟨(R u82 Z906 82),Z1850,(R u127 (R u123 Z3051 123) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z962,(R u98 Z1943 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,(R u98 Z2154 98),Z3632⟩,⟨Z621,Z1407,Z2435,Z3875⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),Z2782,Z3966⟩⟩,⟨⟨⟨Z175,Z4061,Z175,Z175⟩,(R u82 Z1011 82),Z2017,Z3327⟩,⟨⟨(R Z510 u66 66),Z4146,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1234,Z2223,Z3704⟩,⟨(R u109 Z660 109),(R u61 Z1454 61),Z2538,Z3912⟩,⟨Z813,Z1746,(R (R Z2909 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R u18 Z1081 18),Z2051,Z3467⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,(R u18 Z1303 18),Z2259,Z3771⟩,⟨Z714,Z1512,(R u123 Z2634 123),Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2969,Z4010⟩⟩,⟨⟨⟨Z391,Z4099,Z391,Z391⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2102 109),Z3559⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3831⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2700,Z3948⟩,⟨(R u82 Z912 82),Z1881,(R u127 (R u123 Z3061 123) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z971 18),Z1958,(R u61 Z3184 61)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R u98 Z2161 98),Z3641⟩,⟨Z646,Z1426,(R (R Z2460 u47 47) u64 64),Z3897⟩,⟨Z795,(R u34 Z1723 34),(R Z2805 u126 126),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4065,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1051,Z2025,Z3337⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,Z1267,Z2229,Z3721⟩,⟨Z671,Z1478,(R u34 (R u18 Z2560 18) 34),Z3916⟩,⟨Z817,Z1769,Z2922,Z3988⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4085,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2055,Z3495⟩,⟨⟨Z550,(R Z4166 u126 126),Z550,Z550⟩,(R u82 Z1316 82),Z2266,Z3787⟩,⟨Z719,Z1527,Z2652,Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2994,Z4014⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4103,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1182,Z2117,Z3575⟩,⟨Z605,Z1381,Z2342,Z3849⟩,⟨Z779,Z1646,Z2732,Z3954⟩,⟨Z922,(R u109 Z1893 109),Z3071,Z4031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
