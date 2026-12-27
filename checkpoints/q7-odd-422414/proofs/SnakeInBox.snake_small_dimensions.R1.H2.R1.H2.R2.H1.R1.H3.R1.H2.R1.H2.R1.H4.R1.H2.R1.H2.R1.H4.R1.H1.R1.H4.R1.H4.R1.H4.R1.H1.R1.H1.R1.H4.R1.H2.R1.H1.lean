import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825606697) (lf 183623811121166) (lf 3350935)) (node (lf 3154370575) (lf 62126769446957) (lf 123709622509781) (lf 3318163)) (node (lf 10330573028833030774792) (lf 66524816023577) (lf 8929278099347788546210) (lf 131951596797976)) (node (lf 10805829787) (lf 1663171) (lf 1990771) (lf 15369453626))) (node (node (lf 11208302727) (lf 58827831894059) (lf 1008921229187940496) (lf 3408159)) (node (lf 114910844559503) (lf 106114751766673) (lf 120960977551514) (lf 3457387)) (node (lf 50031738740763) (lf 846779546229620890) (lf 127008761233574) (lf 102265185058846)) (node (lf 53328528777241) (lf 127008023060679) (lf 134706483601589) (lf 15033983072))) (node (node (lf 110512261243017) (lf 3288702989) (lf 8043744303020015894674) (lf 3391797)) (node (lf 5570453523) (lf 837768498751226002) (lf 139103053766869) (lf 3375485)) (node (lf 120407194820747) (lf 68723570810909) (lf 1630362445917274154) (lf 12886237248)) (node (lf 123705863954577) (lf 15638143177) (lf 8121032761) (lf 126458870415456))) (node (node (lf 24740957921293) (lf 1360113478899384334) (lf 119311441748167) (lf 3293509)) (node (lf 99516339658901) (lf 16443187381) (lf 1843297) (lf 123154966773776)) (node (lf 121508719730843) (lf 35738222010417) (lf 139104396091627) (lf 548918)) (node (lf 1859747) (lf 7315529805) (lf 139104664395965) (lf 16107110512)))) (node (node (node (lf 1597575) (lf 7046766601) (lf 6510223433) (lf 3383707)) (node (lf 96216999387271) (lf 62125695639569) (lf 119311441666201) (lf 3473761)) (node (lf 14563942553) (lf 105565532881064) (lf 958565) (lf 10940022812)) (node (lf 18144022470681) (lf 1646787) (lf 133605898215603) (lf 138550948364346))) (node (node (lf 13355835527) (lf 102815948431499) (lf 1728595) (lf 3178789)) (node (lf 114910844559497) (lf 132504104607913) (lf 53332555817037) (lf 3375473)) (node (lf 87421711769747) (lf 102816283967642) (lf 66528037642281) (lf 117658348077086)) (node (lf 35736342700049) (lf 1035937878814244998) (lf 991347) (lf 15705071722))) (node (node (lf 1812062219) (lf 12684992683) (lf 7852466261) (lf 3522875)) (node (lf 1269907) (lf 3557187605) (lf 139103053766813) (lf 3506557)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 129758144512202) (lf 15436374118)) (node (lf 123705863938201) (lf 6107537483) (lf 13872496542763149099064) (lf 138553498501216))) (node (node (lf 95118293049483) (lf 96768768688294) (lf 1777753) (lf 3359055)) (node (lf 14429659283) (lf 3825655859) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 103914386137229) (lf 1441187618644951072) (lf 9298226494919463764140) (lf 15033172022)) (node (lf 1417379) (lf 14027432139) (lf 2072801) (lf 1417379)))) (node (node (node (lf 1335443) (lf 15637749927) (lf 62128917192777) (lf 3178773)) (node (lf 711647915559436422) (lf 97318524526737) (lf 1558296054712647754) (lf 3162467)) (node (lf 101715094446217) (lf 33539064422427) (lf 2007269) (lf 13087506460)) (node (lf 18144022437905) (lf 1745097) (lf 133605831098546) (lf 15369502784))) (node (node (lf 13745036271623) (lf 129204361715851) (lf 102158438002440724053245970) (lf 3326251)) (node (lf 7674638247921714299016) (lf 8855301943827363070096) (lf 68725718605853) (lf 3539313)) (node (lf 102814874558611) (lf 35738222026781) (lf 132506789404841) (lf 126454441230366)) (node (lf 88521357631641) (lf 7047159881) (lf 942183) (lf 16913031292))) (node (node (lf 13624254603) (lf 15906250925) (lf 14832804051) (lf 3440961)) (node (lf 14161240211) (lf 4094074901) (lf 139103053717661) (lf 85771570872336)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 1941613) (lf 1335416)) (node (lf 123705863905425) (lf 120410282221707) (lf 1711436585662906428) (lf 16242221170))) (node (node (lf 112711552966797) (lf 96218677297294) (lf 66526963769429) (lf 3539279)) (node (lf 14429708435) (lf 35737953558581) (lf 15101304993) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 12953526449) (lf 1657386792527921200) (lf 15704342582)) (node (lf 1876137) (lf 14832771277) (lf 1843393) (lf 1876137)))) (node (node (node (lf 1006706695) (lf 15637749897) (lf 132506252353737) (lf 3375389)) (node (lf 82209907429036952849055752) (lf 132503030849705) (lf 121510733439179) (lf 3309929)) (node (lf 32437673631771) (lf 11584825526706189451290) (lf 127558852821190) (lf 138548935098396)) (node (lf 53328528793617) (lf 1630279) (lf 68727597867061) (lf 12885884992))) (node (node (lf 92918464454791) (lf 8633913990596238000266) (lf 133605361377491) (lf 3506479)) (node (lf 1204243) (lf 92487031301390908245950482) (lf 68725718491165) (lf 3424633)) (node (lf 120409073885339) (lf 68723570860061) (lf 59930565173291) (lf 138549069316126)) (node (lf 88521357598865) (lf 15638012103) (lf 8121131113) (lf 126458467762266))) (node (node (lf 11476885643) (lf 8707709976289488486540) (lf 16443449557) (lf 3547567)) (node (lf 46731190542357) (lf 12416622771) (lf 9298167940976811344028) (lf 9664118800)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 68726792478765) (lf 131953073193006)) (node (lf 811043) (lf 981896882577490058) (lf 16980549821) (lf 15436021862))) (node (node (lf 1140973575) (lf 62125695688745) (lf 53332287234073) (lf 3391835)) (node (lf 1253401) (lf 35737953542169) (lf 106994141352965631956762658) (lf 119856968712216)) (node (lf 1302559) (lf 614467) (lf 16175177905) (lf 16912449590)) (node (lf 127005338443943) (lf 15906480269) (lf 3195139) (lf 127005338443943))))) (node (node (node (node (lf 1138823) (lf 3288670217) (lf 183623408467982) (lf 3482023)) (node (lf 87420906365067) (lf 62125695672337) (lf 119311441764505) (lf 3375457)) (node (lf 10268876937) (lf 66524279021593) (lf 827491) (lf 10201530392)) (node (lf 10671579279) (lf 1728707) (lf 64329148424243) (lf 128655343566906))) (node (node (lf 13355786375) (lf 90067113590792198824411146) (lf 1080978823225868432) (lf 3473695)) (node (lf 97316510998665) (lf 132504104607917) (lf 120410617757850) (lf 3506539)) (node (lf 50031738707987) (lf 103366643826858) (lf 1908841) (lf 105563719991326)) (node (lf 35736342732817) (lf 118210990497927) (lf 1135041812513980628) (lf 1876163))) (node (node (lf 900812294115631238) (lf 7315267629) (lf 8929206032956583854226) (lf 3359035)) (node (lf 1220755) (lf 1089970077883973778) (lf 121510733455517) (lf 3391869)) (node (lf 120409073901723) (lf 106115557187765) (lf 1630361895557480490) (lf 1597603)) (node (lf 123708011454623) (lf 15638012041) (lf 8120901689) (lf 128657893703776))) (node (node (lf 9887797121270329483274) (lf 1360112928808026126) (lf 14564384979) (lf 3342661)) (node (lf 117108525703317) (lf 12685058197) (lf 1585320401323098192) (lf 131951059927056)) (node (lf 103914654638221) (lf 1441187618913452080) (lf 139104127639725) (lf 1597494)) (node (lf 434221) (lf 5436448781) (lf 139104127525053) (lf 16241328242)))) (node (node (node (lf 1204363) (lf 11879653543) (lf 7584096337) (lf 3244301)) (node (lf 96217938927759) (lf 62126769446929) (lf 123709622493337) (lf 3490145)) (node (lf 12416393353) (lf 105565532881048) (lf 1876195) (lf 10469425180)) (node (lf 18144022470673) (lf 1679555) (lf 134156727894226) (lf 13087801408))) (node (node (lf 1368199) (lf 129205167038635) (lf 50033618231379) (lf 3195173)) (node (lf 114910844690577) (lf 132503030800529) (lf 68725987057755) (lf 3457393)) (node (lf 87421711769739) (lf 1548349) (lf 108807456308923179341512744) (lf 119857371365406)) (node (lf 53328528744465) (lf 1646665) (lf 991335) (lf 16107724912))) (node (node (lf 9597722763) (lf 15906218155) (lf 5973385237) (lf 3350935)) (node (lf 1466515) (lf 7852171315) (lf 123709890928797) (lf 3539325)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 129758144512170) (lf 15704809578)) (node (lf 106113677893777) (lf 7181393995) (lf 2072701) (lf 15436914790))) (node (node (lf 112710479093899) (lf 792729753094504590) (lf 53332287348809) (lf 3408207)) (node (lf 10671562887) (lf 3825655847) (lf 12986944727638820388896) (lf 86871619387416)) (node (lf 121506572181645) (lf 11806208974138999439392) (lf 9298240007367613317292) (lf 827446)) (node (lf 1482915) (lf 14832738507) (lf 2072769) (lf 1482915)))) (node (node (node (lf 1597587) (lf 12416589993) (lf 62128917192721) (lf 3424537)) (node (lf 783713206245908618) (lf 132503030849709) (lf 1558296054712647706) (lf 3195235)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 1892455) (lf 119857237147676)) (node (lf 35736342749209) (lf 1745101) (lf 2007157) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 129205167022219) (lf 120410953392339) (lf 3359023)) (node (lf 7674638256168252850316) (lf 1466419) (lf 68725987057749) (lf 3309941)) (node (lf 120407060603027) (lf 68723839311931) (lf 128108608430249) (lf 128653464518686)) (node (lf 88521357631633) (lf 99135754527527676485877768) (lf 942135) (lf 14362280022))) (node (node (lf 10403045515) (lf 12684992653) (lf 16443416787) (lf 3473729)) (node (lf 14161436819) (lf 7852236853) (lf 139103053652125) (lf 86871082516496)) (node (lf 1286173) (lf 139100906021021) (lf 68727060930667) (lf 16912769148)) (node (lf 8265006124671624741008) (lf 129206375243915) (lf 1711436585126035516) (lf 983141))) (node (node (lf 774704907479523466) (lf 1450033) (lf 53332287332377) (lf 3162451)) (node (lf 14429708423) (lf 35737953558553) (lf 15101272273) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 12953460897) (lf 1657386792527724592) (lf 16107044918)) (node (lf 1482925) (lf 15906513101) (lf 138554573062336) (lf 1482925)))) (node (node (node (lf 4764852231) (lf 8560118009301034123400) (lf 123709085524113) (lf 3391773)) (node (lf 79724190736521) (lf 106114751783057) (lf 120960977617098) (lf 3342697)) (node (lf 50029859676187) (lf 103916399648939) (lf 127558852821158) (lf 10603487262)) (node (lf 53330676293663) (lf 5839069255) (lf 112434528969722038816768052) (lf 138551351017536))) (node (node (lf 110510650499207) (lf 3288703019) (lf 120410953375891) (lf 3522863)) (node (lf 1812111379) (lf 102816485367955) (lf 123709890978005) (lf 3449251)) (node (lf 102815008776339) (lf 68723839311925) (lf 59930564976683) (lf 442403)) (node (lf 106113677910169) (lf 13490512009) (lf 8121131097) (lf 14630715482))) (node (node (lf 13624369291) (lf 1433647) (lf 16443482325) (lf 3178821)) (node (lf 10182981059645553156114) (lf 12685058227) (lf 9298167940976811278492) (lf 102264245534736)) (node (lf 121506840682651) (lf 9298023808194401697964) (lf 68727060930637) (lf 11677925422)) (node (lf 1368227) (lf 1053954476615417994) (lf 16980484317) (lf 138553901154406))) (node (node (lf 25840603766799) (lf 35737416622097) (lf 66526963769369) (lf 3473755)) (node (lf 10330428900450345582600) (lf 66524816023605) (lf 133606435250403) (lf 123155503644696)) (node (lf 157232310509594) (lf 680003) (lf 16175145169) (lf 105565599039546)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 3227907) (lf 127005338427527))))) (node (node (node (node (lf 1204359) (lf 7046832169) (lf 1712209) (lf 3514795)) (node (lf 96216999387275) (lf 35737416572945) (lf 123709622509769) (lf 3408225)) (node (lf 12416393365) (lf 106115288703129) (lf 860261) (lf 138548666662936)) (node (lf 87971601793166) (lf 1859779) (lf 134706483716275) (lf 131953878499386))) (node (node (lf 1171591) (lf 102816082665643) (lf 1080987069898653840) (lf 3490079)) (node (lf 114908697043081) (lf 132503030833297) (lf 1810525) (lf 3539307)) (node (lf 50031738707979) (lf 103366643826842) (lf 66528037642343) (lf 10603749406)) (node (lf 53328528777233) (lf 127008023044231) (lf 1103514964915290292) (lf 15436636262))) (node (node (lf 900812294652502150) (lf 7315234829) (lf 5973385299) (lf 3391803)) (node (lf 10403094675) (lf 1089973376418857106) (lf 139103053766861) (lf 3416479)) (node (lf 120409073868947) (lf 106115557187757) (lf 130307900334251) (lf 14631067738)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 66528306077785) (lf 131956428636256))) (node (node (lf 9887797121271134789642) (lf 97318524510351) (lf 14430134471) (lf 3211591)) (node (lf 954862087250813074) (lf 16443220149) (lf 1585320401323098144) (lf 9664659472)) (node (lf 121506840682637) (lf 1441187618913452064) (lf 9298240007368016167116) (lf 14362001462)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1139544861982818492) (lf 16912449656)))) (node (node (node (lf 1335435) (lf 12416524455) (lf 6510223377) (lf 3457297)) (node (lf 96217938911371) (lf 91882494582086001678942224) (lf 123709622395033) (lf 3514795)) (node (lf 14563877001) (lf 105565532782744) (lf 1908965) (lf 102265050841116)) (node (lf 35736342749213) (lf 1745091) (lf 134156727894194) (lf 119859653066816))) (node (node (lf 1630343) (lf 102816082649227) (lf 63228026200147) (lf 3309861)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 53332555816989) (lf 3482023)) (node (lf 102815008792731) (lf 35738222026805) (lf 108807751456828358694338600) (lf 123155906297886)) (node (lf 53330676293657) (lf 7047028807) (lf 991319) (lf 983107))) (node (node (lf 10403029131) (lf 12685025453) (lf 7852433429) (lf 3375425)) (node (lf 1728659) (lf 3825639445) (lf 123709890863261) (lf 3383707)) (node (lf 8043618172539944263826) (lf 139100906021045) (lf 129758144315562) (lf 16107462768)) (node (lf 123705863938193) (lf 6107521035) (lf 1711436585663037532) (lf 15705350250))) (node (node (lf 95118293082253) (lf 96768768688270) (lf 66526963769431) (lf 3457359)) (node (lf 14429708441) (lf 3691405351) (lf 15101305049) (lf 10939990040)) (node (lf 121508719730837) (lf 12953559217) (lf 1974385) (lf 1876022)) (node (lf 1417385) (lf 15906480331) (lf 1974497) (lf 1417385)))) (node (node (node (lf 873787397950750854) (lf 11879653513) (lf 123709085556881) (lf 3522841)) (node (lf 783713206245908614) (lf 106114751783081) (lf 1558296054712582170) (lf 3342691)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 128108608643271) (lf 123155772080156)) (node (lf 53328528793625) (lf 1876173) (lf 68727597867123) (lf 128655746220096))) (node (node (lf 40133852274697) (lf 8633913991695816810658) (lf 133605092925651) (lf 3408175)) (node (lf 7674638256168252850312) (lf 32439150206995) (lf 68725987057741) (lf 3342709)) (node (lf 102814874558603) (lf 68723570860085) (lf 1080992018976014504) (lf 133051511095326)) (node (lf 106113677910173) (lf 14027399367) (lf 843831) (lf 123159932829786))) (node (node (lf 11476787339) (lf 15906349229) (lf 14295916693) (lf 3506497)) (node (lf 15944596496403) (lf 7852171285) (lf 9298167940976811344076) (lf 10939924496)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 62129722712109) (lf 11677384750)) (node (lf 352291) (lf 129207314768011) (lf 16980549869) (lf 1876088))) (node (node (lf 918828891648401546) (lf 35737416622125) (lf 66526426865689) (lf 3211609)) (node (lf 86871620337798) (lf 66524816023607) (lf 1013430876934635680) (lf 13087473688)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 1657386792259289136) (lf 16241279030)) (node (lf 1026919682631073954) (lf 14027432077) (lf 3162371) (lf 1026919682631073954)))) (node (node (node (lf 9597689991) (lf 1400875) (lf 132505178546321) (lf 3522845)) (node (lf 97316511015049) (lf 132504104607919) (lf 990912328639266970) (lf 3359083)) (node (lf 50031738724379) (lf 103916399583387) (lf 1044962122311188646) (lf 10940039198)) (node (lf 18143888220177) (lf 56629748359175) (lf 139104664576213) (lf 14362894422))) (node (node (lf 92919001391241) (lf 4094009387) (lf 133605092909203) (lf 3211569)) (node (lf 3422773267) (lf 133603213615283) (lf 123709890977997) (lf 3187075)) (node (lf 120407194820755) (lf 68723839311917) (lf 1630362445917470794) (lf 1335350)) (node (lf 123705863954585) (lf 14564335817) (lf 8121131065) (lf 138553095848026))) (node (node (lf 13624500363) (lf 1360113478899417126) (lf 14832803989) (lf 3195205)) (node (lf 86321931657363) (lf 16443154611) (lf 9298154428528259072156) (lf 105562780467216)) (node (lf 103914386186389) (lf 9298023808193998979228) (lf 68727060930605) (lf 12482723894)) (node (lf 1400995) (lf 1053962173196812426) (lf 16980484285) (lf 131957099724906))) (node (node (lf 2080514063) (lf 62126769446959) (lf 66526426767385) (lf 3490139)) (node (lf 10330573015638421438472) (lf 35737953443865) (lf 8634112179769926238370) (lf 15369175064)) (node (lf 1288047087694594062) (lf 811075) (lf 16175145137) (lf 13087752250)) (node (lf 783718705347707014) (lf 183623811153990) (lf 3293443) (lf 783718705347707014))))) (node (node (node (node (lf 1335431) (lf 7046897705) (lf 6510223437) (lf 3547567)) (node (lf 87420906365063) (lf 62126769446953) (lf 123709622509721) (lf 3440993)) (node (lf 14563877013) (lf 106115288604825) (lf 893029) (lf 86871887822876)) (node (lf 1318945) (lf 11953940565911115726914) (lf 134706483585203) (lf 12483231802))) (node (node (lf 11208351879) (lf 96218878664843) (lf 1080987069898621072) (lf 3522847)) (node (lf 114910844559501) (lf 106114751733905) (lf 53332555817045) (lf 3309933)) (node (lf 85231410240267290920763402) (lf 103366643761306) (lf 66528037642313) (lf 13087522846)) (node (lf 53330676293661) (lf 963880284776317062) (lf 1135041811574325428) (lf 15704342595))) (node (node (lf 1138699) (lf 11879686315) (lf 6241853525) (lf 3506491)) (node (lf 14161191059) (lf 3825639475) (lf 121510733389981) (lf 3473789)) (node (lf 120409073868939) (lf 106115557187741) (lf 130307900137643) (lf 15033720928)) (node (lf 106113677893785) (lf 1663051) (lf 66527500640313) (lf 15033368672))) (node (node (lf 86321394720907) (lf 96218744414351) (lf 118761685926086) (lf 3424585)) (node (lf 10671562899) (lf 9002857885867424759956) (lf 1585320401323032608) (lf 138548129792016)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 9298240007368016167084) (lf 14630469686)) (node (lf 1384611) (lf 7315496973) (lf 2072817) (lf 1384611)))) (node (node (node (lf 1597579) (lf 11342766217) (lf 7583965201) (lf 3522833)) (node (lf 96217938911367) (lf 106114751783085) (lf 1008925627771322520) (lf 3539297)) (node (lf 14564139161) (lf 1531963) (lf 1941733) (lf 105563585773596)) (node (lf 53328528793629) (lf 1679561) (lf 134156727763122) (lf 123158187999296))) (node (node (lf 13356032135) (lf 129205167055019) (lf 50033618214931) (lf 3326245)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 68725718605909) (lf 3506545)) (node (lf 120407194837147) (lf 35738222026797) (lf 132506789404873) (lf 15369224222)) (node (lf 53330676293649) (lf 5973352521) (lf 991287) (lf 1597560))) (node (node (lf 11476770955) (lf 11879686285) (lf 14564368595) (lf 3408193)) (node (lf 12013756563) (lf 7852204085) (lf 139103322218653) (lf 83572547584016)) (node (lf 8043618172539944263818) (lf 103916399599773) (lf 129207784521898) (lf 983075)) (node (lf 106113677861009) (lf 129207314784459) (lf 1711436585663037500) (lf 16108003440))) (node (node (lf 112710479126669) (lf 96768768655502) (lf 53332287348761) (lf 3490127)) (node (lf 14429659271) (lf 1515577) (lf 15101305041) (lf 10200989720)) (node (lf 6936696433977169445004) (lf 12953559201) (lf 1657386792527921232) (lf 15435874358)) (node (lf 1482921) (lf 13758980237) (lf 1974465) (lf 1482921)))) (node (node (node (lf 1105927) (lf 15637815465) (lf 132505178579089) (lf 3244315)) (node (lf 1187857) (lf 97318524493969) (lf 1558295504352788506) (lf 3211625)) (node (lf 1269787) (lf 1414163272302936090) (lf 127008828350631) (lf 10469965852)) (node (lf 35736342749201) (lf 1026937276964864194) (lf 68727597867093) (lf 131954281152576))) (node (node (lf 84122371432583) (lf 8633859947400709554314) (lf 133605361361107) (lf 3457327)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 68725987057693) (lf 3252619)) (node (lf 120407060603019) (lf 68723570860077) (lf 1925227) (lf 10604183582)) (node (lf 123705863954589) (lf 14564270279) (lf 712759) (lf 15369715802))) (node (node (lf 13624270987) (lf 15906218125) (lf 14832836821) (lf 3522881)) (node (lf 29139004497941) (lf 93091568025198314593337364) (lf 8265136760400524181660) (lf 95667175669776)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 68726792478797) (lf 105564793733166)) (node (lf 417827) (lf 1053962173263995074) (lf 16980549853) (lf 16913309820))) (node (node (lf 1171471) (lf 35737416622121) (lf 66526963769417) (lf 3359067)) (node (lf 117658348568710) (lf 66524279136281) (lf 1859683) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 581699) (lf 16175177961) (lf 983094)) (node (lf 1368103) (lf 15906611405) (lf 3187075) (lf 1368103)))) (node (node (node (lf 1122439) (lf 58827831877675) (lf 132506252353681) (lf 3359007)) (node (lf 114908697059465) (lf 132503030849681) (lf 120960977617050) (lf 3391851)) (node (lf 50029859659795) (lf 102816351084699) (lf 127558852591782) (lf 10603642910)) (node (lf 35736342732825) (lf 98531217821732469624815622) (lf 139104664576181) (lf 14631329882))) (node (node (lf 110511187435657) (lf 4094042157) (lf 133605361344659) (lf 3162419)) (node (lf 5570256915) (lf 133603213598867) (lf 123709890977949) (lf 3219847)) (node (lf 102815008776331) (lf 68723839311901) (lf 1630362445917470762) (lf 12483584058)) (node (lf 106113677910161) (lf 15638077641) (lf 8121032793) (lf 15369764960))) (node (node (lf 7453250302387237781643) (lf 1360113478899417102) (lf 1761367) (lf 3227973)) (node (lf 117108525670547) (lf 12685090997) (lf 9298167940976408625308) (lf 13087408144)) (node (lf 121506572230797) (lf 1581121) (lf 110016382146554406048989228) (lf 12885426230)) (node (lf 1466531) (lf 6241755211) (lf 16980353213) (lf 15704457322))) (node (node (lf 3154255887) (lf 62125695688721) (lf 103972048106303450790821912) (lf 3539291)) (node (lf 10330573028833030774804) (lf 66524816023593) (lf 8929260084949279064226) (lf 128653061865496)) (node (lf 157232310509582) (lf 1630403) (lf 1085497268139327664) (lf 123157785346106)) (node (lf 1035920284480454790) (lf 183623811153934) (lf 3326211) (lf 1035920284480454790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a3f3c43908cd 0x1b723abc27f0516 0x1b5e3ab86d704fa 0xe5a3abc40b07f9) (w 0x1b5c2ba47e9877a 0x187e366861e8fd7 0x1fbe0bd87ed8c9a 0xd9a3f8c6cd0c99)) (q (w 0x11ec38047f38fda 0x5ea380c7e10f8a 0x181c32b47f58242 0x19523fbc3690caf) (w 0x1fe631283690c0a 0x146235cc6bb0d71 0x12241cb47fb89f6 0x1ffe36686328ffb))) (q (q (w 0x5fc400c61f0d05 0x190e36686429007 0x14d2319c7f10c65 0xfa43f448058422) (w 0x202636686a8900f 0x9c2313c6070c4d 0x1ffc354480b845e 0x203e13e8368901b)) (q (w 0x18de31b86ad0c45 0x13a2408c0c90309 0x5f2409c4130356 0x16dc3bb48158242) (w 0x16bc3b245ad8b5a 0x1dba3d9c5ad0f66 0x1f6240bc5ab0b5e 0x1f6640b87770b6a)))) (q (q (q (w 0x97a3f5c5250fd5 0x65c37048178442 0x171c2ba48198336 0x1a0c354836909d2) (w 0x7ec28f45c78c9a 0x77c15f80149037 0x18fe35e863e903b 0x207e0f282b90c52)) (q (w 0x169a410c33306c5 0x8402242e185c2 0x9b402b854c8043 0x20960ca817e9047) (w 0x5fa413c2d90581 0x1a123f6c3670fda 0xc92414c6c30d8a 0x3b43b2482b86a6))) (q (q (w 0x1cf40468014905b 0x1a2a417c7550ec6 0x20ce32a88318d1a 0x1ab4336483589ce) (w 0x19be346866e8cdb 0x200427348378c72 0x1b0c362864e9073 0x19da41ec3671077)) (q (w 0x2106341883f8d9a 0x1912421c6050c8d 0x210c33e48458d8a 0x1e7c3a280149087) (w 0x211e41f86c08e8b 0x21263a987b10029 0x1d063c587410029 0x1d1e3a387a10029))))) (q (q (q (q (w 0x1cfe3be873f0029 0x18bc1c386010cc5 0x1ff624187fc9097 0x532426c83306cd) (w 0x5220a6c14f0016 0x126a0a7c00f0026 0xc52427c3810706 0x32407b48518566)) (q (w 0x1c7c2db872890a7 0x1d8c39e80148b6f 0x18ee303863a8e53 0xe5a39ec22704d9) (w 0x11b43bb4855898a 0x1b0a236c7690eca 0x181431246c38d8a 0x181434584e68c4b))) (q (q (w 0x1f5c3a981f48c0b 0x1c7c2d787368ea7 0x794300862e8faf 0xe1c16686630c03) (w 0x18be0468184859b 0x50c09f813b0e89 0x1d7c2d7879890af 0x216e2d787c690b3)) (q (w 0x13ec2a5485d8ed2 0x2186366866890bf 0x1b1433c48638d06 0x219e336862290cb) (w 0x14c428f48698802 0xcc438c486b83f2 0x1fe40bf486d8666 0x21c6263817090df)))) (q (q (q (w 0x21ce28585110b15 0x986130863702fd 0x1ed243ac6030d55 0x21de38a87c90962) (w 0x21e628783f30ad5 0xc2a366c6cd0d39 0x2b2185c30d03de 0x1a72186c04f00aa)) (q (w 0x21ee29f85711012 0xc2234ec7f10d39 0xd92184c1ed03e6 0x1b34360487d9076) (w 0x2206287856890ff 0x18a4441c6bd0be9 0xd9a442c1e50002 0x2319c25f0c66))) (q (q (w 0x8e22fac5f70bea 0x1b1431a4239848e 0x1c0a31ac6450bef 0x1d6a322c2f305ea) (w 0x127a443c7870442 0x181c32448898286 0x78428584fe8c0f 0x192632186c089ff)) (q (w 0x222e02c805b0a9d 0x223602a80570a9d 0x19a2447c5610a95 0x180c32946699012) (w 0x130442a46038d56 0x202635686a08d57 0x2156124824d04d9 0x1a7a448c20b04d9)))))) (q (q (q (q (q (w 0x203412f48938d8a 0x17de2fb869e901b 0x1a7e1c083830945 0x19ce32d86bd0ce5) (w 0x9f43ac827b0dc5 0x154c2e9475984b6 0xbde17b8798912b 0x15ca44bc4390945)) (q (w 0x12f41cb48998aa6 0x227622b83969137 0xe5a44fc1f30561 0xe5a450c481090a) (w 0x12ec44d48a388a2 0x229e2788184914b 0x52454c80d0ae5 0x174a376c6f50dda))) (q (q (w 0x196a304c6090d82 0x196e1c380011106 0x36406a80350062 0x3660ce80ff0202) (w 0x17862f082e50b4d 0x220e034835702dd 0x6120f3c1e70029 0xd1419348ab8106)) (q (w 0x212e42581e4915b 0x22be04181c10309 0x139227ec50b09f9 0xe4c26d484d909a) (w 0x104c27444d989b2 0x1abe34686ae89b7 0x212a458c45b0b15 0xbfc22683e7048a)))) (q (q (q (w 0x55c2e885d305f6 0x1864360836502aa 0x200427242458c9a 0x127a30cc17b07cf) (w 0x1882459c4a307d6 0xc0c08048b58d8a 0xf3432d40338066 0xed428f43038792)) (q (w 0x16c1ed43c9877e 0xd9232dc49f0936 0x161c2d248b7867e 0xfdc2b4458785ba) (w 0x124430486768ad3 0xffc43184e28b4b 0x154c29e46098816 0x19e645a86789173))) (q (q (w 0x22d609084950fea 0x1236246848b072d 0x22ee1e5811b0929 0x124435086ad0cf5) (w 0xc8a350c3cb0a86 0x13a245ec2dd05ca 0x4640bd48019002 0x23060d98810917f)) (q (w 0x2dc059801d0089 0x231625584949187 0xd72448c89104e1 0x1392463c5f10bd2) (w 0x1a2a464c4931082 0xa1c2b8468b8d5e 0x4bc0c246af8a52 0x233620584e69197))))) (q (q (q (q (w 0x233e274886307f9 0x15ba468c80102f5 0x1a1427248d38816 0x235e2d7875491ab) (w 0x174a331c663070d 0xea4233483b9076 0x1a3c32b88b68753 0x236e0c3818491b3)) (q (w 0x139246ec02d08cd 0x235c3ad48d991b2 0xea646e83a88eb7 0x162c2c882dd0b4d) (w 0xe1a46fc4fb11af 0x1a0c271465f8cbe 0x1464402852091c3 0x238e01b80ae900b))) (q (q (w 0x23961e784bd0935 0xe1a473c1210929 0x218c27346618cc2 0x23a603e886387fe) (w 0xe1a475c40d0332 0x1a3433e46738ce6 0x1a360a384a28cfb 0xf6233bc7f10ced)) (q (w 0x1fc62a5854900ba 0x5f2476c3470649 0xbcc1b448ef80fa 0x1f4434817c91e3) (w 0x13fe1c284fe90d3 0x13f2010c20f0041 0x76c0fe44fd83c2 0x168e28885a283fb)))) (q (q (q (w 0x1402220c3830881 0xdfc1d3450183c2 0xb0e0ef82c2874f 0x8d2221c3830885) (w 0x77411b423583ba 0xf661c083d8846f 0xb120ffc1db03fd 0x77c16042c583be)) (q (w 0xb8628882e08583 0xf6a2d3c5110b4d 0xe041eb43db8702 0xf761c083dc87af) (w 0x14d2403c381100d 0x143c2b545358a1a 0x159628785648ad7 0x209a2b3c50f0acd))) (q (q (w 0x77411c482783be 0x161e28885868473 0x14aa2f0c45b0bc1 0xddc1cf452b8a0a) (w 0x14b6282852c873f 0xae22cdc5090b35 0x141c2af42b983ae 0x10c61bd84308abf)) (q (w 0x13e2111c1d50445 0x75c40f44f983b2 0xc0e1bc830283af 0x21bcc5fd0001) (w 0x17e400045fd8bfe 0x62fd80008bf3 0x7922fdc62903c9 0x18b40f245ff8c56))))))) (q (q (q (q (q (q (w 0xb5e32082d683cb 0xeca1c3c65d070d 0x1b1430d43b38cce 0xb5e36282d68c37) (w 0xeca309c6bb0c25 0x1ab430643b38d76 0x183e32c860e8c1b 0x187230ac6590c29)) (q (w 0x1af4348461d8cb2 0x18ae35f86928c53 0x17fa2fcc6bf0bf1 0x1afc1c345ff8d7e) (w 0x635b8000870f 0xde2316c6b70cbd 0x1a0433043798d02 0x18c632586308c83))) (q (q (w 0x522fec64b0bf9 0x7ac00a41db83b6 0x7860f0801483d7 0x520eec1dd0029) (w 0x7a400a41df83be 0x192e38e801483d3 0x5232cc7490029 0x1c2400a465d8e9a)) (q (w 0x19863a880148cbf 0x52333c74b0029 0x1c0fa40158daa 0x3600681f4800f) (w 0x7d2008c01103e9 0xdf427c41f58e86 0xe1427e437d8a06 0x1406285850089f3)))) (q (q (q (w 0x17822c3c4530b0d 0xe140f045118a22 0x7d63d181f483c3 0x19622f0c7270c95) (w 0x1eac32e464b8f4a 0x1976388865e8cb3 0x199a32fc7af0cc1 0x1b7c00a46618f52)) (q (w 0x77c1d28440802b 0x1c0ef466781a6 0xf2c24b4681801a 0x1a4e1e588b48d23) (w 0xca41928249046d 0x1ab600580d10493 0x22c2188c3110a81 0x114c2c846b788a2))) (q (q (w 0x219c0be44538b1a 0x1af633c84968d77 0x125235fc33d0c01 0x12c408e85d3108e) (w 0xc041b246c58672 0x1c2625888ba8dab 0x392388c4f70b21 0x5c40ba80c305c6)) (q (w 0x1c763f783648187 0x15ca3a1c4290b1d 0x1aec1ff4749881e 0x1d2e03e840f0d77) (w 0x1c4615984290e21 0xd923a6c5530d89 0xf2c2d247518cae 0x195c1b547a38aa6))))) (q (q (q (q (w 0x19a41fe47a98d96 0x20f42e847ab8ade 0x68c2ca84b1067e 0x92e125856a903f) (w 0x9c0ed483d8a9e 0x157c32086a69163 0x15742ad884a8abf 0x22d62a9856e8d4f)) (q (w 0x23ce1b486030ae9 0x5dc0ba80c501c9 0x23de0d3884c91eb 0xe7a218c6730861) (w 0x134c1cb439f8036 0x6b41b244d189a2 0xe6421484668ce7 0x23ee3ab849111f3))) (q (q (w 0x23f623380cd0885 0xe7e1ff839f07f9 0x162a47fc4fb0a91 0x1632480c59d086a) (w 0xd54006459f8b3e 0x24161f780ae9207 0xf7e1f283df0a79 0x119a1f2c6010d35)) (q (w 0x20a427249078742 0x20cc27249098ba2 0x1d44347490b86ca 0xee428d47518666) (w 0xd24193490d8a42 0x23de19888f6921f 0x1fc2488c2e50b4d 0x1fc627d88ff07d6)))) (q (q (q (w 0xca419382db0585 0x20e641c817a9227 0xc9a48ac81d0651 0x24661198917826a) (w 0x1ab248dc11710a1 0x8ac2b540d381a6 0x23f2356c54f0a92 0xe5a47ec3910742)) (q (w 0x131e263891d8986 0x15242a783f70495 0xffc33485728497 0x20a641485d2923f) (w 0x248625b833909ce 0x146c28c802f03f9 0x115c1f887e8805f 0x248e19983648fd3))) (q (q (w 0xd9a492c133093d 0x33c16149278666 0x1462494c323064e 0x1014302492b8a46) (w 0x24b6199884c8c0b 0x164243ec87d0ba1 0x20fc47d492f887e 0x24c634188fb90c2)) (q (w 0x2b245ac40b1169 0x16542e8493380da 0x24de1c884d6926b 0xa1e14082870c01) (w 0x166a49cc2c703ad 0x2272359c6410d66 0x1124359489d87d6 0xb4e2e985cd05a6)))))) (q (q (q (q (q (w 0x24ee21f81450945 0xb023fbc7f70d1d 0xafc194493d85b6 0x25061f588a2927f) (w 0x201221fc43f1249 0x15d24a1c5190782 0x2074192468b8d16 0x210e4218316928b)) (q (w 0x2422337c66f0d45 0x13a24a3c4b7034a 0x85c29a468b8d16 0x165c35349498782) (w 0xfbc03a494b8b32 0x253627d880480eb 0x253e01580cd03b5 0x8bc13781fb09f9))) (q (q (w 0x9f4137875489fb 0x147c3b7495184e6 0x15d4291852512a7 0x11b4274868910ea) (w 0x1ca24aac7690eee 0x230646081850256 0x230407380830e51 0x1b64385871f0dde)) (q (w 0x6bc0d3819b035a 0x3c43d94957830e 0x256e041872912b3 0x179c38584b70ef1) (w 0x102c36c87730366 0x10e43ba495d881a 0xcac193875c92bf 0x1de41a9870a92c3)))) (q (q (q (w 0x9b24b1c4ab095a 0x9cc13e8755105e 0x24b6255892c92cb 0xda42ba85c10eed) (w 0x25a6180877692cf 0x1c2c377833106ca 0x8b40d981b90eba 0x1643aa86d9030a)) (q (w 0x259413e828b00aa 0x1a2432b887512ce 0x1ca420584e90d1e 0x1b644ad818492cf) (w 0x13a4272840d12ba 0xd942de85d092b7 0x195c36187790eee 0x1dcc34786850bce))) (q (q (w 0x1d74198896709ca 0x5043b384ad027e 0x2576394812b0e16 0x25ae23d80ed0ddd) (w 0x2574236c77708da 0x112c166495d89c2 0x554100824107c6 0x3ac460415782ae)) (q (w 0x90404389568483 0x1b64385871f0dde 0x6bc0d3819b035a 0x4a43944241830e) (w 0x154c2a68770859b 0x249c4b043e38aa2 0xf1c1f1444b86ce 0x21d4336857307fe))))) (q (q (q (q (w 0x112c10e825e92af 0x1d7a225c6570c76 0x9fc13d87730bde 0x17bc4aa877292c3) (w 0x12ac250876692db 0x12dc46c496f894a 0x25c62c7877491b3 0x1d924b9c87d0b26)) (q (w 0x254a4bac5ad01e2 0x21d42ba87eb0a46 0x103c0d483690ca6 0xa437786d90602) (w 0x1ca40758087004e 0x1ddc4ba825b00a6 0x1d7c2f6877304fa 0xf8c3a447eb8be2))) (q (q (w 0x20b4377495380ae 0x1ac422581a9105b 0x22bc36c805512a6 0x9f43f580250e52) (w 0x17b43af87790ee6 0x16b403b85f10bd2 0x25bc27347eb92ea 0x254e120844b0d1e)) (q (w 0x1ddc3b9896b12cd 0x9044a987790bce 0x15c2d6876500ee 0x1da4206896100a6) (w 0x1ca404186d90fd6 0x11ec416496b92ea 0x204c41649778eee 0x1dcc4ab868912ee)))) (q (q (q (w 0x1d7c2f585ef0ef2 0x1b644b0840d12d6 0x1dc394808300aa 0x25d43f587690b5a) (w 0x8bc19447eb804a 0x23c078882e9027 0x16b43b287eb0eaa 0x12ac41a8926811f)) (q (w 0x1c2c09787668fd7 0x20be2d68764905b 0x9bc02c802b03b9 0x9cc4b0875504da) (w 0x3b43d948358ec6 0x6844b5c6ef12af 0x25d6364883109ca 0x25de19c83e30ba5))) (q (q (w 0x1dcc4ba85eb0ef2 0x25d647b875f0bde 0x2572236c4e108d9 0x25d24bcc75f0482) (w 0x1c2c02d84ad08da 0x1d740a087670256 0x153a4bac13f00b2 0x67c4b5497b89f6)) (q (w 0x174c3658657124e 0x21b43b984b107c6 0x17a42f6875f0ef2 0x1d9c4ba87690be2) (w 0x16c0a0875d0e16 0x21b609f812b00b2 0x1ca44b5c0f30f65 0x21b6064886d12eb)))))))) (q (q (q (q (q (q (q (w 0x1da44bec5e90ef1 0x25924bfc4ad0962 0x2544015872900b2 0x17c42f6875f0ee6) (w 0x138a4b2c0c9011e 0x134394498188da 0x32405a80b3003e 0x1dcc4a8875e9307)) (q (w 0x23042f385eb0056 0x12b4255870b0ef2 0x25dc3b94951811e 0x25e42f585ef0ef2) (w 0x4fc02c805b0eba 0x25ac46087290e16 0x3244c086850d86 0x23c1398983080a))) (q (q (w 0x6044b2876912a2 0x1d9c0a089749183 0x1b64064886d1182 0x23061e5849490db) (w 0x1d723fbc7f709b5 0x232c0a1870b11ee 0x23c4368811106a 0x36c03081e491ef)) (q (w 0x40407e82f905fa 0x17d401a86110132 0x10341e6830306f2 0x232424a842f0856) (w 0x185441f88f70ece 0x139434786830c1e 0x45c3b5873b0ec2 0x11bc00b886d106a)))) (q (q (q (w 0x3ac37780f30eca 0x23c0c0881112ba 0x1dcc18087f6802f 0x12ac3bc85e70eee) (w 0x1d94237886d106a 0x257407586ef01e6 0x5c04781811022 0x1dcc41884da80c3)) (q (w 0x1de41b385e70caa 0x1c2c3ae84b70662 0x1843b388cb0286 0x1d94377846f002e) (w 0x20d44ae80f301d6 0x21b404781811022 0x12dc255882c802f 0x149c29486a680c3))) (q (q (w 0x36c41a857481b7 0x5542e8844d05aa 0x1d7438583391242 0x1d8409e8143025e) (w 0x45c047876b0e76 0x21d4347861d0eee 0x139c34286c30d12 0x104c2f5877900c2)) (q (w 0x5c3af85ef0ee6 0x160c0eb412f90da 0x5542e880c10592 0x1dc20aac3390632) (w 0x5543ae822f0796 0xa243aa826d043a 0x1dac13989610506 0x1a3c303861d011e))))) (q (q (q (q (w 0x124c24a86850d86 0x20fc08b812f0ece 0x1dcc20984e70d06 0x1de4030886d0bde) (w 0x55600b875f0bd6 0xd043ba842d01b5 0x252c3b785d111fe 0x15d42a885270a4a)) (q (w 0x1dac39d87610ae6 0x15d429488990ee2 0x1a2443a877702aa 0x12541e386850d86) (w 0x45c09787670926 0x104c2738683107e 0x18443685ef0ee6 0x5c3af85eb0ef2))) (q (q (w 0xac016895480c3 0x4a4394883501e6 0x23c030870b0256 0x17bc3b9841309c2) (w 0x5e00b875f10da 0x50409e80f30e51 0x4ac16640618f66 0xf8c41d8926825f)) (q (w 0x4fc02c805b0eba 0x21b42f687730516 0xcfc030876712fe 0x17a43bc85f10ebe) (w 0x25ca09ec0170ed2 0x6f4377881f0602 0x1ca440880cf01a2 0x1c2c4bf833f027a)))) (q (q (q (w 0x1de43bb808f025e 0x17b43b9828b0bd2 0x1da42f8875f10da 0x25ac0308767002e) (w 0x1d7c2f88768802f 0x4f60d481ab00c3 0x1c2c0d181a500c1 0x4f437780eb025e)) (q (w 0x25c200bc86d002e 0xce44a385930b2a 0x33406583250eba 0x1ddc2f5877906de) (w 0x6d438581bf0db2 0x17c43b4846d030a 0x1dba030c08f002e 0x3544a68379073a))) (q (q (w 0xd41d980fd0732 0x36c3b881e50756 0x154c2ae894b0eea 0x174c2cb85950b32) (w 0x1cec3b0876d128e 0x1a1436186870ed6 0x13ac34786150066 0x12dc2f787730826)) (q (w 0x17ac3bc81b50e16 0x6fc36c81bb0dde 0x17c43b4846d0eee 0x23c00b8185030e) (w 0x1d544b088988067 0xc9c119822d0ee2 0x1d7419c8032806b 0x1843948047006a)))))) (q (q (q (q (q (w 0x13ac344887506de 0x1b642f787730826 0x6d438584b7037e 0x61c23685eb0ef2) (w 0x1da40478017030a 0x25844b640338be2 0xac016826f0eaa 0x1b64209803301e6)) (q (w 0x6fc1b987690ee6 0x6140c385f10bde 0x174a019c08f002e 0xca201ac4b90ab6) (w 0xad43ae80618466 0xb5c01882b30bfa 0x171406d80d701f6 0x11d433185730aea))) (q (q (w 0x1dc401a80d908fa 0x1dac39d87611132 0x1944309864f0d86 0xc041b5865310ea) (w 0xa2c0de86ef0eee 0x70436c85ed0ee6 0x17a43bc833f030e 0x6dc38580330ebe)) (q (w 0x3c43948047030a 0x25ac04780170f66 0x7043b986d9081e 0x23c00b81850bda) (w 0xd644a87708063 0x3b432b86d50ddd 0x16b44ad87650d1e 0x6140c3877708da)))) (q (q (q (w 0x5c0188769011e 0x3564b580330ebe 0x179c23689670ee5 0x23c00b8185030e) (w 0x1da44b580330ebe 0x254a06cc9590062 0x10343aa896100fe 0xc9c36c805d045a)) (q (w 0xccc385875d0366 0xcac06c8779067e 0x1da44ac872901aa 0xcc3af896b0062) (w 0x5e0478017030a 0x13943bb85c306d1 0x112c3ff868f0c9a 0x1c7c120808104be))) (q (q (w 0x8b43aa821d002e 0xcac193805d12de 0x1d7419f870b026a 0x14ac2e440318666) (w 0x139434385ab0d72 0x1bbc320847b0b2e 0x2cc0e28409080e 0x1ddc3b58761080a)) (q (w 0x225c1e587668067 0x16a43ba808107fe 0x139c34188610f66 0x180434d87770066) (w 0xd8413b86d903ca 0xc4139827b04fa 0x13c116875512de 0xc9c3b8805500ba))))) (q (q (q (q (w 0x1c2c3ae81351232 0xcfc19d833d0666 0x9043b5873b0656 0x5fa018c0170e3e) (w 0x1c7c12080338102 0x1f40bf408f802e 0x17fc31e828d01ab 0x36e12185d281b3)) (q (w 0x1cec06c82fb0eed 0x5c38f82410ed6 0xd206cc08f0402 0x1b64042826d0462) (w 0x1d5406d80d90516 0x1a143618627011e 0x195c1b3827306ca 0x90401884e70d1e))) (q (q (w 0xc5c3218244806b 0x22042bf408f8232 0x714010838f0786 0x2c43ae808f0e16) (w 0x8b411382310166 0x9bc3bb821d009e 0x1dcc042829f04da 0x103420584090db2)) (q (w 0x1c7c3b5873b0ec2 0xc412085cb002e 0x242a047c035080a 0x5fa06cc47b0602) (w 0x16642e840db8c4e 0x1394238864103ca 0x9dc06d868f0d96 0x21f207dc63304ea)))) (q (q (q (w 0x1fb207ec2fb0b32 0x1fb209ec08104ee 0x3f409e81e50476 0x1ddc07d84710c82) (w 0xd420484070102 0xc44b7808f0eaa 0x1dac00b871f0482 0x174207dc7610e76)) (q (w 0xbec0f286410b2e 0x1a1432b86c306ca 0x139413a82770d1e 0x101c3bb80fb109a) (w 0x1dac39d87610812 0x1d5401a80310482 0x212a07dc96f011e 0xd9427282fb08e2))) (q (q (w 0x5fa07ec64d0d06 0x1cec3b080fd0c3e 0x20401882410ed6 0x9dc13a80170e3e) (w 0x16a44af413d8eee 0xf441ea865b0f66 0x4f425284ab0ece 0x2043f687630eee)) (q (w 0xc400b871f0482 0x12d42038034827b 0x6ee204803482ab 0x1d94235839b119d) (w 0x196c1cb84330812 0x12ac3b383d107aa 0x4f41d581bb094a 0x9043b6876302aa))))))) (q (q (q (q (q (q (w 0xa7c36c413d878e 0x22641ff877300fa 0x55613980170e3e 0x102c36c829f0ee5) (w 0xf543b88155081a 0x17402b826d078e 0xd3c1a5800c82ab 0x1c2c3ae8327037b)) (q (w 0x1d9c462811b0242 0x218441f887502aa 0x82c1b3864d0ca6 0x1d54136827104e6) (w 0xf1c02b805d027a 0x5c38f876d01f6 0x1d9a07dc0310482 0x12dc255870b026e))) (q (q (w 0x9d413b80fc827b 0x187c326877706ce 0x101c04081bb02fa 0x4f401a808f0eaa) (w 0x1d8401880fb022e 0x1c7c120876b0e76 0xb3c2e84031802e 0x17ea01ac33b06ca)) (q (w 0xe5a047c27504ee 0xca207dc4cd0996 0x4f619380fd85b6 0x1db4008800d0e51) (w 0x13dc4954155800e 0x1164227858a8377 0x796044826e83af 0x75a100c29f04d9)))) (q (q (q (w 0x113c220422789f6 0x90e22b889a8477 0x8e6137823904e1 0x146a122c29f04dd) (w 0xf2c2a1428383f2 0xa3615e83228513 0xad609f813b0e51 0x153c2a583ed07b1)) (q (w 0x5563b681548593 0x552166c2bf0649 0x5da167c35706aa 0x20f2062c175018a) (w 0x24ba16ac8ff09f6 0xb5e3b18729103a 0x9a217dc5c50b99 0x33c19142fd83f2))) (q (q (w 0xc1c0aa4301864e 0x46c0be4303860a 0xd064a784668633 0xdae065802503bd) (w 0xde644c82211019 0x9341cdc2db06b9 0xece06581de873b 0x16442c582dd0581)) (q (w 0xf8e21c8590879b 0x10e42c582dd0b21 0xb74160859085bb 0x8b4489442b8872) (w 0x7740ed8270885b 0x148410881fc885f 0xdc4056444b8a32 0xca41a182c2889b))))) (q (q (q (q (w 0x18d418942c3864e 0x11662fb8540889f 0x11ae37b80f10dd9 0x23c2237c3a1072d) (w 0x9542b5447184fa 0x9c014852088eb 0x11f6066858e804f 0xfb62a583ed0a9d)) (q (w 0x12e603f80810da5 0x1b8226dc40f0ae9 0x66436e44eb881e 0x1392293c78f0e46) (w 0x16d43984529896e 0x102c1ff452b8e3e 0x152c23a83268ab7 0xa3c003447587da))) (q (q (w 0x76c134455d852a 0x7d4006800703ba 0x165e02980908b07 0x9b413480531161) (w 0x172609f83268b8b 0x160a2fac3010b89 0x17d419345838022 0x226433483fe8beb)) (q (w 0x1ea444a45f78796 0x17f619f81a30962 0x1c00680110e81 0x114c17045ff8f22) (w 0x4fc3a042e18b1a 0x24341d3460f8276 0x184e27d85208c23 0xc8a30ec4fb0a35)))) (q (q (q (w 0x834134463385be 0x1144220420d8426 0x128c45983da8c6b 0x158e2b1854a87b7) (w 0x18f61128855064d 0x1c6216cc2d90c65 0x13a2319c4ab095a 0xe4c21046518816)) (q (w 0x19a643083fe8843 0x1a1e300869506f9 0x1ef2344c3cb07f9 0x18ce3198713096e) (w 0x4fc0c28055064d 0x6141b583248d37 0x15c44b436b8d36 0x1ae614a81f48d4f))) (q (q (w 0x153a164c22f0591 0x164c3a146d5845e 0x18ce31988768def 0xe5a389c8dd01e9) (w 0x9ba20dc4150836 0x128238cc0250056 0x1d961ea8743826e 0x1ea62a5805d0a91)) (q (w 0x109a210c3910841 0x522212c425071e 0x16cc38f414980b6 0x107620e8396884f) (w 0x14d23dec139093d 0xedc3fd47f78782 0x14c42bf43b78782 0xe9c0028440901b)))))) (q (q (q (q (q (w 0x163422985a69023 0xe441c98422903f 0x119c1dc83a8905b 0x20ee02a8268906b) (w 0x9ba411c2311045 0x844137483b9076 0x7e42c1483d842e 0xeca425c50b09f2)) (q (w 0x21361928327045a 0x206436981af0e59 0x21b620587729033 0x21de15082a702a9) (w 0x90a44dc0e10229 0x3ac3944243890a 0xe1428048b181ce 0x1d602880748a03))) (q (q (w 0x149a2b4c50f0ad1 0xe0444e45279032 0x22761c189409033 0x199a340c0110d01) (w 0x213c32d46678706 0x232643988d6918b 0x1aca1bdc37b0861 0xc04a44318a12)) (q (w 0x1741ec40938126 0x1a0204ac5490a96 0x2c216468183ea 0x3660d680d8885b) (w 0x17f227ec00909f9 0xcfc43e45fd8516 0x232e41884e48d67 0xf62373c40d0dcd)))) (q (q (q (w 0x143c04a48d787d2 0x1a14361889491e3 0x14fe2a9853e91ef 0x14d2495c0590b89) (w 0x612497c51b121a 0x251e04689418256 0x15aa1f2c3e50a59 0x10ba4a5c54b07da)) (q (w 0x1574006894f8022 0x1576147829503ea 0x1c00680110cbd 0x184429049518faa) (w 0x14042c484a28c23 0x2556064814a92a7 0x1124acc0c901e9 0xd0c2c1495b8786))) (q (q (w 0xf2c334495d868a 0x258626688a092bf 0x1c006801103c1 0x440ed49658a16) (w 0x1c5c25887ba92cf 0xc9c02d814a92d7 0xe2c35643018602 0x162a356c3850702)) (q (w 0x10e446e496d8872 0x23de47b88cc92df 0x5624b8c3d50d19 0x4c4190406380c6) (w 0x13e41d2851e82b3 0x252c128854a8643 0x124c37b85d092e7 0x25d614a82fc8def))))) (q (q (q (q (w 0x8344b24977845e 0x17444b420d85b2 0x3cc235497980b2 0x44376497f88be) (w 0x1bf400386fd001a 0x4400381dc8dfb 0x260e2d8876e9303 0x11661108459102d)) (q (w 0x20ea1a4c3490645 0x237240bc1e903fe 0x1d1a451c0091146 0x26160068011000e) (w 0x261e3f185b30eed 0x26262d485af0ee9 0x18dc40a4987930e 0x1efc4c2463784be))) (q (q (w 0x97c41b83fe8f7f 0x18de03d8636930b 0xee61dc83c10fcd 0xef61da83bd0fcd) (w 0x1adc3f385151069 0x225c1dc83971032 0x10e424f88b30d3e 0x145604088028783)) (q (w 0x2042014835919a 0x167e15e859e9317 0x612115c22b0ac5 0x64c1b24563804a) (w 0x15e44b942f385e6 0xecc23e45798a96 0xfe61fc856a88fb 0x263607480ef03b9)))) (q (q (q (w 0x1e5a130c08104c1 0xaba3acc7590dae 0x854157498f8426 0x23224c8c0b3015e) (w 0x264e1c28383071a 0x12524cac08b0401 0x94405949979086 0x70c0c2499984ae)) (q (w 0x190625986409337 0xdaa19dc33b0d7d 0xa1c35a46bf825a 0x12d425986628d6b) (w 0x190625a86408967 0x1a1a227c44f04b9 0x13a22cac5950b32 0x1046208856f0762))) (q (q (w 0x166628d883d125d 0x5ba17dc2fb09c5 0x8c4136468780ce 0x21439e499d911a) (w 0x22ae09588aa933f 0x21f436485c31195 0x16ec48546c98ba2 0xdaa2ddc6c90b7a)) (q (w 0x1b261a3812d036a 0x1bda26dc28b09b5 0x5ea37bc6c310ca 0x46418a86470c4a) (w 0x12ac41c46478672 0x19e445d487d8242 0x187c47748cb91de 0x242e14583670c9a))))))))) (q (q (q (q (q (q (q (q (w 0x26861b282e90629 0x139c347862711dd 0x97417683129347 0x113a12ec7ff0c86) (w 0x193441082e905d6 0x1bda12ec33304ba 0x265a174c4ab0242 0x214417442ed8796)) (q (w 0xf2c47342e98242 0xe1c33a847e889f 0x105e20b841c88ff 0x157c20ec2210625) (w 0x112421881e30596 0x1b0c2e985d107c2 0x193432783af0c86 0xccc1b387eb125a))) (q (q (w 0x2f449c41e38956 0x233205ec3170626 0x17042b842cb8956 0x1f9425587ba8627) (w 0xd2c1a7815487c3 0xf9a2afc1f90893 0x8b448b43e78956 0x1bde137875a8ceb)) (q (w 0x1b8a3f5c63d0eb5 0x9b2371c40d0816 0x1c7a3ffc2250522 0x25a437748218102) (w 0xbdc37948518c8a 0x344c042f78c8a 0x340a5464583ea 0xd343df414b8022)))) (q (q (q (w 0xaac34048e786a2 0x15843ef42a5854a 0x21cc3e842ab8fc2 0x1f4603f86dc8ac3) (w 0x20ce4668833101d 0x1d9a48bc5af0dc9 0x1de2496c7bb0b5e 0x1c5a49cc7e50b5e)) (q (w 0x129427349698b5e 0xc6631383189303 0xba24cbc9170db1 0x25a438542e98666) (w 0xe141bf851892d3 0x269e43a8570934b 0x19524d4c03d0159 0x140a846058c0a))) (q (q (w 0x1bc0b849ab8006 0x26be0718170935b 0x221c3ef44c38986 0x98617582609363) (w 0xdfc22542eb90de 0x16ea4d9c3850012 0x19344d049b58956 0x2686310861f108a)) (q (w 0x26de09a81310e8d 0x1f1c3e0c5ab0f81 0x430b81269373 0x6bc3684001817e) (w 0xaf419240bf834e 0x185e0718114824f 0x94e1ad825302e1 0x1e4a4ddc6cd0a85))))) (q (q (q (q (w 0x1c3a4dec7990b56 0x12b445d49bf831e 0x270e42385cc9383 0x260a4e2c1350e81) (w 0xc6433f49838b66 0x271e4e0818f0633 0x1d2e1e5811b0e95 0xc0c4e4c5af12a1)) (q (w 0x146a4e5c305060e 0x1c224e6c2170416 0x63c45f43198632 0x1d742d78786939f) (w 0x8742a888a893a3 0xe041ea81e69153 0x66c0ca86f293a7 0x66c0d686ea93ab))) (q (q (w 0x27662d787e093af 0x1c3a249db8ee6 0x20024eec011001a 0x1e1a400c0330816) (w 0x27724efc7bb0242 0x11ec3c347b78f6e 0x1b9423d86ce93bb 0x278627284e7081a)) (q (w 0x278e382847b0fc9 0x1c5a4eec9dd0de1 0x12ac37344b7896e 0x278a373c4e909ca) (w 0x1f924f1c9e10956 0x278c37344b7896e 0x139c20587008dcf 0x1baa380c4e109ca)))) (q (q (q (w 0x1b3a4f1c1990356 0x278e4f186d3032a 0x23024f2c12d064d 0x39233cc17d0cf2) (w 0x279e0b7817508ba 0x27a60e582a106e9 0x20d24f5c1d71191 0x16ac3e549ed8956)) (q (w 0x27a61ab89e88f97 0x123a4f7c3f109a9 0xd5c48149f18726 0x145628a84e49207) (w 0xdd24f9c50d0a31 0x19a20e5c3470396 0x153a334c683081a 0x1c4b349f58466))) (q (q (w 0x197a4b3c00d03ea 0x4d445649f78266 0x71c1ba48ad8452 0x154c49049f9868e) (w 0x20c0a081849243 0x15941f9899893f7 0x16ac3dd43f38ace 0x1fc37245658f72)) (q (w 0x256e10c895a8f73 0x1d6212bc25707f1 0x3b44bf43f984b6 0xf0628683c08eb3) (w 0x22aa4bfc291133d 0x1423e48ab8366 0xf9628283e488fb 0x1d2a2cac1d90b29)))))) (q (q (q (q (q (w 0x63c323418b8316 0x1d2e0f688168c8f 0x11f240bc4fb0b15 0x14242ca447d8026) (w 0x23660d388d88b2b 0x162a4ccc68313c1 0xd0c4a8499f8706 0x62445f49fd868a)) (q (w 0x280612a894a93ff 0x1ab611786ad0be9 0x2302501c4ab09c9 0x10e424d4a05823a) (w 0x11661e58458940f 0x2322483c907072d 0x21044604a098d6e 0x282e08e84ad119a))) (q (q (w 0x25e413685c50d4d 0x252e0ee894a8d4f 0x275e4ea89d70e45 0x1bc2506c1ab0db9) (w 0x1a1a378c77b035a 0x4c44e24687838a 0x183c391818f0e1e 0x4fc09a8706938b)) (q (w 0x4ec096865c941f 0x170432b880e9423 0x9f4274868b0d1e 0x15d4301880e8d17) (w 0x16fe13e85bf0b86 0x1c8a301ca0d0de5 0x12b4466480f937e 0x28360e2816e937f)))) (q (q (q (w 0x203c0d3819b0e0d 0x284e264849e901f 0x16ac3c9819b0e61 0x28560cd85e08e63) (w 0x271640789c50262 0x197a50aca150e81 0x16ea50bc13b027e 0x286e2558a198666)) (q (w 0x287611885791339 0x7ac0ef888f103d 0x1f6a447c1e103ba 0x1e4e2d587931432) (w 0x1f6e06780d10b21 0x6be0d781ad0d9d 0x271640781351389 0x1b7250fc6b709a9))) (q (q (w 0x2fe05f870f034a 0x696397819b0f21 0xca2174c84505d1 0x1cf40064a21845a) (w 0x1194251455d8aba 0x288e1e8849a8e7b 0x28961c1837f08cd 0x250a4ddc9bb0c99)) (q (w 0x288c462494393e6 0x23141ea849a93e7 0x232444e824a9447 0x68c367424b8d6e) (w 0xe4c21b88c4913b 0x67c0d486d0886f 0x77c0f5881e8da3 0x22743744a2783c2))))) (q (q (q (q (w 0x252e0f4894a913b 0x76e0ed81e7125d 0x1d224a5c1e11295 0xcfc44a47498516) (w 0x28ae0d480149453 0x28b63f38a2508dd 0x28be36c84db0ee5 0x1e0c3c28a290f11)) (q (w 0x4fc32c4a318e1a 0x4c1e646598276 0x392519c3850706 0x4fc45740c7818e) (w 0x20fc249892c946b 0x1b4444e4a378c9a 0x25a419c8938913b 0x28ee17b875e9473))) (q (q (w 0x261251ec3eb07ad 0x1f5251fc3cb0442 0x16bc3ef4a418b5e 0x29161d087d89487) (w 0x362249c1210925 0x1f7c37f8a478666 0x27ba37fc7c30f2a 0x290c3b844218842)) (q (w 0x290e0cd885893df 0x29263e1819b0f29 0x1be2525c19b0f19 0x1ed43dd878d148e) (w 0x154c1998828948f 0x1cae525872a9053 0x2302524ca490e65 0x22544ed46778cee)))) (q (q (q (w 0x1c8a525c83f0d82 0x62638786f30312 0x2302526c1930dd1 0x1b3441f83cb0622) (w 0x293e149875a8623 0x1ca2528c1930f15 0x1adc26e4a538b5e 0x13763f884fb07ee)) (q (w 0x23c2179c7ef05e5 0x286c0f147ef8a16 0xe3c1c884d483c7 0x150c388849091e3) (w 0x190c1e58221083a 0x78a20ec6cd107e 0x142420e87c30f4e 0x193432786c30ba2))) (q (q (w 0x78e1998581124e 0x139a321c0eb0cc1 0x103403f86698cd2 0x6ac07686f280ff) (w 0x16bc37387c68e23 0x214449186551062 0x295607687a7802e 0x265445580f303b9)) (q (w 0x3c42f684d914aa 0x1b8450d86e494ab 0x248c076885094af 0x1076199841d0c9a) (w 0x22ac20e86430dfd 0x1d6c0f1827b14ae 0x13642b684a514aa 0x1eea0f1c5ed01e2))))))) (q (q (q (q (q (q (w 0x12940f187b50b76 0x1b820f1c3330bda 0x6be0d786fb0352 0x22c45580f3085d) (w 0x3c426c80ed035e 0x107607681ae8117 0x158c3ac81ad0e8d 0x26c4176456d830e)) (q (w 0xc3c2d782ed8fbe 0x291c07587448c87 0x5c2b681170c86 0x78c045841d1156) (w 0x3c426c84a50666 0x291a045c8590bda 0x78e25280ed0f4e 0x15b645580f3111d))) (q (q (w 0x3c42f684d903c6 0x15b420e41e38116 0x3c42f684d903c6 0x24e42f788590116) (w 0x1cb450d87368117 0x15b639587b483c7 0x1fc427d83f7143d 0x1bfe20689a28c87)) (q (w 0x1f7a3a2c6930f85 0x78c3a285bb0d26 0x66c42e41e38666 0x12940f186938fae) (w 0x210c24941e390b2 0x26f4199852b0242 0xfdc1f5854d043a 0xea4214845109aa)))) (q (q (q (w 0x23c425281e30c86 0x1eea0f1c5ed0116 0x1ed43c6872b1432 0x22c2f684a503c6) (w 0x78e27b8a088117 0x22e49c85ef0115 0x241a1d4ca4b1181 0x1334237449390e6)) (q (w 0x25a443984670996 0x154c3d186c50852 0x276c19989ef0796 0x1f6404584a510b2) (w 0xe6434446c5925a 0x10a4360846710c2 0x27bc20587a3112a 0x113a3d3c85d13b6))) (q (q (w 0x113e3eb89ef1496 0x17c404586c50be5 0xbec3a783e48d8b 0x15bc44c83b1040a) (w 0x1a0c35486c109c6 0x102c28985530622 0x276c4f78335066e 0x1b143d3885d0fb2)) (q (w 0x816496808b094a 0xcd621483c70b49 0x81419bc4dd0fb1 0xb542a883348763) (w 0x1f6425287f10926 0x8141d884cb099a 0xccc42c408b8116 0x190c3ec408b8116))))) (q (q (q (q (w 0x17c4102808b066b 0x22e4968205066a 0x1114203840906f5 0x22d41cc81ba840b) (w 0x1b3443a86890a7a 0x102c36086c710c2 0x6ee1e588950aa6 0xdee2a989c31181)) (q (w 0xec644a88471181 0x238a26ec1951069 0x22c49c456f804a 0x29322d2c4ed0117) (w 0x1f2c3ea46c5831a 0x16ec3a2872c8f4f 0x90442e47458666 0x16bc3af85af0e8a))) (q (q (w 0xba40cd88d48483 0xba63cc87c70e6e 0x129423480ed0482 0x23c422b848f0c86) (w 0x16ea120c08b0b4a 0x1ed419980ed0e56 0x123c12087bb0f1a 0x22c22b88f1094a)) (q (w 0x3b424742418b4a 0x1cc43c9464388ae 0x129432182e90f82 0x22c478856508d2) (w 0x9062f782410b4a 0x154c205831111c1 0x9044ed89ef089e 0x23c422b848f01da)))) (q (q (q (w 0x22c23485a510ba 0xcd2045c92d094a 0x22e2045c08b0b4a 0x22c49c42418796) (w 0x27ba174c5e90117 0x20fc4968969140a 0x21640d389688623 0x1434017444f90ba)) (q (w 0x22a0f8c50b03e2 0x282c42e450d8bce 0x15964ed896913de 0x23322d2c5bf0d15) (w 0x27bc42e83cb1262 0x1cae25285bf93b6 0x11b4398c5af0e05 0x23ec34184e301da))) (q (q (w 0x217420583cb035a 0x1cac4ed885913de 0x1434174892d094a 0x1c540c6872c8e8b) (w 0x16423c9c80f0f1e 0x1f5a3dac3cd0196 0x1f0e42e87c19486 0x14ac4de819b1371)) (q (w 0xba43e1872a8a57 0xba6496850d0e8a 0x22c3ec85db0fe1 0x240426b42e985d2) (w 0x135e3f884fb07ee 0x1e3a395c38f126d 0x24b20d7c1af0c06 0xac22545658aca)))))) (q (q (q (q (q (w 0x13ec301c3a1121a 0xb04413889a8e8b 0x1f2e4af86828583 0xba604585eb05d1) (w 0x113c27283110d05 0xba4276885c8623 0x13b423484a50622 0x135c3ec431185d2)) (q (w 0xba404584ed0622 0xc44267885c8623 0x7542a1480f8116 0x48c31585f906fa) (w 0xddc00d8665024a 0x1b343ab839f1182 0x138c3418861107e 0x144c1e5840b0c12))) (q (q (w 0xeac3ec89ef13b6 0x1604252845f091e 0x250a00dc45708d2 0x142c43987a708c2) (w 0x1434174801b0ffa 0x22c18884d3099e 0xedc3ec401b901e 0x1e9a091c457091e)) (q (w 0x48c3fe850f0fe2 0x134c26782e90036 0x6e496808b0622 0x6a091c85106d1) (w 0x264a00dc08b0bd6 0xe141c1858b0bae 0x46c465401b8036 0x4962f684d88117)))) (q (q (q (w 0x1b3446484f70481 0x28c43d186c10852 0x1c343bd8785067e 0x25a20eac7830f12) (w 0x24e44f789db1452 0x21441b2864f0d86 0x28d436742e990b2 0xc460cf81a30dda)) (q (w 0x197450788af0da1 0xc460bc83110dd2 0xdde375819f0e0d 0x216407880f30621) (w 0x62436283768623 0x284419f88488313 0xcac1b5869b0c1e 0xdde07880f305d2))) (q (q (w 0xe7e4b4833f1271 0x494252885905d2 0xba4188818885d3 0x6c09281d509b2) (w 0x13c426c41d5894a 0x24e41d489ee85d3 0xea408d89688753 0x46e42c839f0fae)) (q (w 0x4940ea80ed094a 0x25a40c687d683ab 0x21fc514439f90b2 0x1c343bd87850482) (w 0x1c4a1d4c7830f12 0x3b408d437786ee 0x3b4188411b86ee 0xea4174811b073e))))) (q (q (q (q (w 0x12042c784f70196 0x754228845b0d6e 0x136400d84a5024a 0x13642f8892d066e) (w 0x1cfc046805e8237 0x16bc00b4125864e 0x4940ee822d0f0e 0x1dfc1e5807e824b)) (q (w 0x7563c1875b0db6 0x16bc174c07f0dc9 0x1d6c4f783cb10ba 0x3c40798125002e) (w 0x23c422b848e824b 0x6cc092892c8623 0x61c51e801b094a 0x17b40b2815b02ce))) (q (q (w 0x89434041258236 0x10344744165857a 0xdde0658712866f 0x274433a898d064d) (w 0x19d44a243a983a6 0xa7c38c89d10757 0x56c0b3801b0752 0xea6092811b0bda)) (q (w 0x1c843bf89dd0a29 0x18940bf87d688c3 0x1d6c139825f0c72 0x15a4406868089a7) (w 0x7c4269898d0452 0xc9c192821d057a 0x10840e984b903aa 0x59c0c3801b094a)))) (q (q (q (w 0x1d6c08d85ed02b6 0xd404741d3824a 0x18a432b86c106d2 0x140c1be867f107e) (w 0xf2c350849103b2 0x2164214885113de 0xc9c192821d06ee 0x12940e981c508c2)) (q (w 0x61c289801b0b02 0x46c2f6815b02ce 0x24b41d481250eb6 0x17b40848310806b) (w 0x139442e4035806a 0xd601a8938811f 0x230402480790001 0x218441f83ff0922))) (q (q (w 0xf2c20684e70d06 0x66c07687208003 0x6c4e840798de2 0x158c3178a268213) (w 0x1b4a092c12d01e2 0x1ccc392871b0002 0xcdc1e589ee8003 0x642e8001132e)) (q (w 0x59619381650649 0x4940a984a50001 0x46c2f680350212 0x7ec0f241d38036) (w 0x4c40ee85c483b3 0x10f42c741e5826a 0xbf441d831b03ba 0x16ec3df431183f2)))))))) (q (q (q (q (q (q (q (w 0xc443a989510bfe 0xd2c19584a50a22 0x7640f283ab069e 0x4242f681d3053e) (w 0x6943df41d38236 0xd3c28883110b06 0x7640f283ab0696 0x4940e98527053e)) (q (w 0x46c2f680350212 0x17b40ea4125925a 0xf2c17441a5894a 0x27bc49c885d0b76) (w 0xdac195875b10b2 0x17b40a98001025a 0x46c00d84a5034a 0x922000c125006a))) (q (q (w 0x158c45581a5903a 0x1b411b41d3825a 0x7440e41d580ce 0xfc401880b3016e) (w 0x7540b7845d09aa 0xc9419382bd054a 0x45c2dd85af0656 0x1d6c04089ef0cf2)) (q (w 0x8142724031894a 0x19b4341849107fe 0x1884311861f10ca 0x47c01887d30066) (w 0x2044f783cb0cf2 0x7c42c0845f0fae 0x40e9875b10ba 0x49408485ed006a)))) (q (q (q (w 0x24e442c84a50236 0x1e43bf4001925a 0x74c20e40318ef6 0x47e2f6885c80f3) (w 0x74c03c87110db9 0xd409280010bda 0xc408f87c10236 0x1f64000801b0bda)) (q (w 0x1abc2ca40018bde 0x202436082410b9a 0xcf433d883f10ea 0x154c1e587a30922) (w 0x13344b084928063 0xbec45a40358996 0x1b3441886a90d82 0x1e620585530d46))) (q (q (w 0x1dfc03c81e30481 0x1e1c0188429006a 0x1e0c3c4877b0f0a 0x49628984a50f02) (w 0x74e33d88090481 0x27bc1e5849113b6 0x10a425284f71272 0x7e40de867483c7)) (q (w 0x3ec1d0890d0682 0xc43ea41bd89da 0xc63e687910f9e 0x10a40f18939037a) (w 0x144c25284ed0926 0xd20dec4cd0996 0x3ea01ac50b03c6 0xc401a81bd0c06))))) (q (q (q (q (w 0x10a428984a51272 0x17cc26580351192 0x6c08d8001024a 0xd620587dc8063) (w 0x1482092c3a51035 0xc8a0dec3a503f6 0x78e40e813103ba 0xd20f2c6750756)) (q (w 0xd620184010796 0xd601a883704bd 0x1c4c1bb800b0491 0x78e09a81e2840b) (w 0xc449641a5834a 0x1cfc02382228063 0x6f434a843d0c62 0xdf411e86b71192))) (q (q (w 0x1e445c854109ee 0x1dfc1e585530376 0x1e0c3c487850f0e 0x96c2898581094a) (w 0x14d4012883c80f3 0x7941d281fb0a3e 0x1e62f88079068e 0x9cc15384b90069)) (q (w 0x119c183839913f2 0xd1c193821d040a 0x41c0b740358eb6 0xd422b848f038e) (w 0xd1c192858910ba 0x6ee0c385be806b 0x279c18389cd13f1 0x694193804f059a)))) (q (q (q (w 0xd1c0f18325057a 0x71c24781ba840b 0x129401a86b7040a 0x78c0d28327009e) (w 0x55201ac3470d92 0x8a401a89510b5e 0xc9415e81a5064e 0x1e44e8834703c6)) (q (w 0x6c00085f111e2 0x278a01ac11b0062 0x3bc00f85bf015e 0x23c4451802507e2) (w 0x123a03cc4a510ba 0x6ee22b81a581de 0x23c40ad815f00f2 0x6ee0dd88dc80f3))) (q (q (w 0x1e419285891009 0x6ec00d89d1068e 0x13541ca88f1074a 0x274436481bb08a2) (w 0xc408d85f111e2 0x24b401a801b0002 0xc1c4fc40018fb2 0xc611681dc8037)) (q (w 0x4b4079862f1229 0x23742c482c8806b 0x8bc0f286750646 0xddc020811480f3) (w 0xca44b2820d0b12 0xd2c0b6834f08ea 0x13c401a807902c2 0x17b43f788a1072e)))))) (q (q (q (q (q (w 0x8bc08d84cb099a 0x66c46640358002 0x401a833480f3 0x1d1412540358212) (w 0x43ec84fb03e2 0x419a85ed006a 0x1da403c871e8003 0x17a400040358ee6)) (q (w 0x46e2f3800080f3 0x24b422786430b7d 0x46c03c872b094a 0x6ee2d787ba825b) (w 0x1f5c46688411381 0x21744f789db12d2 0x46c09687930376 0x1c7a08dc079094a))) (q (q (w 0x20fc45d812d802e 0x179c3b988cd0d06 0x1da43b8875f034e 0x129408d87670e16) (w 0x135a03cc0790002 0x1e43ec80010bd2 0x9f4130883280f3 0x46e2d787e10e6e)) (q (w 0x6ee3e3819b0e6d 0x78e3b4819b0e3d 0x7c60c386bf0d25 0x56c0af80af0561) (w 0x1c640b28271048e 0xf2429983c3004a 0x56e0f281fb024a 0xbdc2d788330fc1)))) (q (q (q (w 0x1d6c42d811b01da 0x129452084d102b6 0x42f384cf06a6 0x1d6c234868a8237) (w 0x102c341815b11f6 0x1dcc01a83cb09a2 0x1db43b48771002e 0x1fc408d87670eee)) (q (w 0x133c0848353094a 0x42ed85e700f2 0xd4c0f840358fb2 0x1e426780350212) (w 0x42f588590002 0x3c0098a528003 0x600087af0012 0xd62d785b30fc5))) (q (q (w 0x1e607d896111f9 0x42618a86491269 0x267a08dc26d0eb5 0x53c34f415b870a) (w 0x98413e886e82bf 0x5c20f8c08104fa 0x12fc03c420580ce 0x11cc23c866280f3)) (q (w 0xd601a8774841b 0x5ea103c20707c9 0x45205dc0ff0176 0x5da111c1710fd2) (w 0x4fc0304229814e 0x95c12a817680c3 0x2c49542378ad6 0x5c408980b6847b))))) (q (q (q (q (w 0x5c2124c06f0483 0x2242125c0670256 0x2143ff4257845e 0x51406683da84bf) (w 0x74e0e98708819b 0x8b431e88910019 0xac6206866884c3 0xb2607980f10e81)) (q (w 0x253a174c39d04d9 0x24a217dc00d000e 0x214451d42d985b2 0xcd6512879c8623) (w 0x5219bc00b07b1 0xbca19ec00f0026 0x13344d642f38326 0xdde41680c286d7))) (q (q (w 0x12ac1bec3cb11d5 0xeae1a383268753 0xaba1e1c08105d5 0x5921e4c1ef03e6) (w 0xd9c195817b022e 0x17d21f2c6570c4e 0xfc61128345051e 0x139a200c4b10761)) (q (w 0x12b424a44038826 0x1086517875e883b 0x7fa20ec11d0839 0x22120ffc2711122) (w 0x80c00c823f05a2 0x4041b480bb01fe 0x1064452401982fe 0x3fe188886e8177)))) (q (q (q (w 0x40624d8149093d 0x1fb200cc01906c9 0x63438b4149832e 0x27543c742038f32) (w 0x9542f18568847f 0x106614c82fc85a3 0x2412143c32d050d 0x34c1ed444f87d2)) (q (w 0x2792069c00b028a 0x14cc1e2445186a6 0x124e098816e88c3 0x8a224ac2330b91) (w 0x9f437b40ab8156 0x73c05b422984e6 0x13461498680899f 0x1bec3968193047d))) (q (q (w 0x9c43ad423f93ae 0xcc433898a89a7 0x1b8c27587c489ab 0x51c09a863289af) (w 0x138e1d4878e89b3 0x1d6a275c21d0511 0x10cc32d44ed8522 0x1f437244f18836)) (q (w 0xa9c18383748a07 0x11f6005847c8a1b 0x1432287c13f1421 0x3c11e450d839e) (w 0x92e0d9824a847b 0xd021b5c1cd06d5 0x2c0664341944a 0x14560cc86fe819b))))))) (q (q (q (q (q (q (w 0x1a9a17dc1f505f5 0x4fc1304533801e 0x9260e2824884c3 0x982299c00b0a65) (w 0x1fcc0be4261811a 0x220203dc07b04f6 0x51c510427b84aa 0x1eec38487de8ac7)) (q (w 0x1f7a2b4c7e50e2e 0x1b943dd896b0116 0x1ae2045c7e50e2e 0x5844274589851e) (w 0x5da0b0c15f0d3e 0x5360a8814d009a 0x1bba129c25302e5 0x7922cac7030b5e))) (q (q (w 0x85c17e435386a6 0x48434842838506 0x36625680d88b7f 0x16422e4c88b02a1) (w 0x5422e6c43d057e 0x2c04845d780a6 0x6ec3cc45db800a 0x27bc1e5853c8377)) (q (w 0x19bc1ff45e3925a 0xda442c453d8a7a 0x178a1b4c68f0cae 0x17d627386830d9a) (w 0x13ec1b2869d0bc5 0x178e27b87d910b2 0x13420a6c14d02e5 0xa6410d44d18532)))) (q (q (q (w 0x68c370421b83f2 0x2fe05f87150f1e 0xecc06481e10b21 0x10e446e83d5093e) (w 0x102425941a3940e 0x15fa259c4e509d2 0x127c25285d30aa2 0x55a2e9c4390782)) (q (w 0x17343084157875e 0x21d41898362875f 0xc4e36586c70cae 0x16da1b1c0dd0925) (w 0x229421387350002 0x1dc2213c72f0e4e 0x1dcc38586d90316 0x124e00089868317))) (q (q (w 0x1b622dbc1971215 0x23f22fcc75f032e 0x55c27246039142 0x1a0c1b3836509ce) (w 0x188430f861b0c9a 0x225c00046098662 0x1c5c0d986e48c1f 0x189627d87da8c23)) (q (w 0x197c2e6843d0f69 0x1f541c7894d074a 0x217c47f805d09f6 0xedc1a0890c8c53) (w 0x114a315c4fb0742 0x19ca318c38d0766 0xbde381879905ee 0x204a110c22104b9))))) (q (q (q (q (w 0xd0c0934639903a 0xa361a1828c824f 0xd0e2a488a90a9d 0xe5a2a4c5f90e3d) (w 0x5d2113c227076e 0x19c07282e385c6 0x64c39b43b78016 0xfdc0ba454f8e06)) (q (w 0x46a038c07104b2 0x227a12cc27304fa 0x4f413043f783de 0x17e611680030a1e) (w 0x25ec2ee805b064d 0x15f428d45dd90be 0x190e0fd802704de 0x1662324c9eb11b9))) (q (q (w 0x1c5a32dc02703f6 0x28042a5465d8b52 0x19962c089868a97 0x1ca40fd802504d5) (w 0x125c3b3843913e6 0x173c2e8853b094a 0x1ddc3d987d90b7a 0xd415c80b90182)) (q (w 0xa142fd863f0cca 0x87410f82c704e6 0xc5c18a892706ca 0x211443286c30c9a) (w 0x1cec0bd86210c3e 0x1ec3ad85370ed6 0x26840bd407b8666 0x197a03dc33300f6)))) (q (q (q (w 0xc9a05cc0f301e2 0x127c1e6896d0a22 0x18142bf40c18872 0xe742f9885d06ca) (w 0x177c45387990622 0x12941e080ed06de 0xf54168832b0652 0x15c0c28167030e)) (q (w 0x127c4bc83270946 0x10e42d780b90282 0x59e2d980350f66 0x87e49e85110b1d) (w 0x9cc1b981230f31 0x1b342a188870a66 0x3b434786830cae 0x13dc1ea87df078e))) (q (q (w 0x59c07889790182 0x128c02b8185030e 0xd405c84390282 0x9ae2d787b30b66) (w 0xc444d889bb1245 0x17bc4ca89390f32 0x217438089e10bce 0x127c25280ed114e)) (q (w 0x13dc1ea87df078e 0x1e1c07889790182 0x15c0c2818702ce 0x2e421c81410946) (w 0x16bc3d985b3006a 0xbb43c3416784d6 0xa1623283cc84d7 0x179c31442b98896)))))) (q (q (q (q (q (w 0x10f440b88df0baa 0x18ac318865f072e 0x1f543d7888d004e 0xd427d87b30b5e) (w 0x23ca013c7d90b66 0xc440c387c70816 0x9cc15585230f32 0x1fec2f5862f0bd2)) (q (w 0x222c50e899d0f52 0x3b405c84650572 0x14dc2d783cd01e6 0xd43ec84fb01e2) (w 0x1842155c7b30b66 0x54c1f082b980fe 0x17b43ad835d10ba 0x287412a836f030e))) (q (q (w 0x61416d83c708ea 0x8cc3d485dd092a 0x2e450b806113ea 0x1ecc0b385af01e6) (w 0x1f642d9803509f6 0x197a013c2ab004e 0xbda030c12b0252 0x6fc0dc87990662)) (q (w 0x1a0c273840d0dca 0x107433f883f0cae 0x1f7c1e58187095a 0x59c49685af004e) (w 0x148c14285188253 0xd43d9828b11e6 0x1b9a0dcc7d90b66 0x276c2f389390ea2)))) (q (q (q (w 0xc4442e840d0372 0x6d40db81b30f32 0x59c49687170c22 0x16bc3c3818701da) (w 0x22da0dcc7b301e2 0x1e64188896b0cee 0x21742f4899b1272 0x6e40a9811d0252)) (q (w 0x9c3ef8167125a 0x6040c387b301da 0x3f208ec5af0f0e 0x3f64268261045a) (w 0x17641ae81b70be5 0x6e60f681ef06de 0x101420780b10dc9 0x17ac2388798850b))) (q (q (w 0x154c33889390cae 0x13c14287ab07fa 0x14d410b81b9064e 0x3b4381852312b6) (w 0x24b401387df0796 0xe643ad818702ce 0x112c232858b0742 0x1ebc3ea818101fa)) (q (w 0x1f6405c811d01e6 0x1f842d980350f66 0x6fc3dc42ab8b5e 0x18ec238826310b2) (w 0xa141fe86710cae 0x7dc193821d009e 0x146c105820f0372 0x1c0c3f082ab005e))))) (q (q (q (q (w 0x9c3ef83cb01da 0x1d6c0c38167125a 0x112c232858b0732 0x1ebc3ea818101fa) (w 0x1f6405c811d01e6 0x16cc01a85af0f66 0xf8435982b88373 0x217449c87990622)) (q (w 0x6e42f685e70bde 0x112c232858b0b26 0x1f543d780fd0eb6 0x1f7c1e580ed01e6) (w 0x61c0b3892d004e 0x1f6405c811d0302 0x16cc01a85af0f66 0x21740d08564823b))) (q (q (w 0x1d3449c41b992d2 0xf2c3f081b90bd2 0x1e1c4b4892d0fbe 0x26544cc41f78b5e) (w 0x68420e826b107e 0x179c42e86331472 0x1643c381f70bda 0x6144b48117142e)) (q (w 0x1c0c1e5811d1282 0x1ecc07980ed0172 0x9c3ef8167125a 0x2fc4cc411d8b5e) (w 0x265441f885d053a 0x9ac46085ed047a 0x1643c3896b1472 0x3b405c8a1700c2)))) (q (q (q (w 0x24b40c2811701e6 0x16bc01387df02ce 0x2fe3d985e71272 0x1e64188875113c1) (w 0x1c5c0da81b10366 0x24e40c385af0252 0x59c2f383e1017e 0x182c03141298b5e)) (q (w 0x10c4316861b01ae 0x11e432785570ab2 0x22dc35985e308e6 0x1fc308833f11b2) (w 0xc4402380fd0eb6 0x3b405c81810e06 0x1f543d787b301e6 0xd40c387ad0fa6))) (q (w 0x1f7c1e587990b66 0x59c49685af004e 0xf8409487870bde 0x24e408e85af02ce) (w 0x18e08f80bf0bce 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1302582),(12,29233222134314316329596799643072931738253860741130),(13,7121285482350571135129),(16,109962371203209),(19,15771885623),(23,1044962122310992040),(24,7158178969948368552070),(25,157233317150751),(26,1982578),(48,716158662817661048),(49,132501822619703),(56,507612242114560930430376452250),(58,111611974123661),(60,599232802892935526924194168989),(61,309517350985362219609727647761),(69,623992510003762171208003747871),(71,1585390220311461920),(73,95668115996815),(74,1062978719844090060),(85,66498631664601462463430801),(92,118208171425912),(93,72846193360510446223368386),(94,52174511276858908223245567086349860904),(96,73450582456316566384623762),(97,66498742218954119836795020),(98,8117414157133615882380),(99,954879131560116373),(102,128657558823059),(105,1053962721878720659),(106,157232310509585),(108,36573585121556136433262617),(109,238046415151118),(125,8412728729037172129949),(126,564559297716255215792646348934),(127,58034047444460974295474190),(128,66499000698567076326113426),(132,309521584070553912365539541018),(141,96768432914478),(142,124255485411383),(143,1974368),(145,1441235448004739104),(146,1044962121572802695),(147,1094480824873951386),(150,442398),(151,716158662817660982),(158,102816485294234),(164,2398346971950243520526),(165,564566551012904980684949651611),(166,4462669911486872350414054800654482),(167,878304192523108507),(170,98967590600758),(171,25942769225122153660669548427196984680334556897306),(172,6936818042713054355603),(173,16376553667),(175,986395533261389980),(176,986395533462945950),(178,73450656103665879947215002),(179,14698143799),(196,864778000343957537),(197,72544182955744959366873119),(209,73450914502215694894686402),(210,8265118744352747225223),(215,1008911879848984609),(220,72544183262030420320411673),(221,1008911880251441185),(222,1040455773166362759),(229,7121285486749087408273),(233,37783101309056862373797917),(234,8633859946850014077069),(235,133605831155925),(236,1040428282691068039),(237,72544072590559982507868294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(241,1008893182312103969),(242,73449401725068867697614982),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(248,4169256924873861890079),(250,107214464712872),(254,95668787273862),(255,1035924132972314758),(256,1085463728873414798),(257,864776898415435807),(258,66496823744058005491163275),(259,297137347494716231541116469282),(262,123314123386405014953541657),(269,72846340961464289745772680),(271,8966113030801896980626),(272,37782879758955350617096239),(273,310372248648528833011484091986929035346056),(275,73450914551760238665105602),(276,747675611052908593),(277,1139539913509134509),(282,1053944579064430763),(283,623994324093756131316914692244),(284,8633913992245169733770),(285,981904030141407378),(286,96768768565387),(287,1008911880251703329),(288,36558171682005433899783182154179158156),(289,68917073748282960992985282),(290,1085463728604979342),(292,4462667441652123926058495919726737),(293,8117283551094550700171),(297,5111711971772808855189187672096916),(299,1058448728514699406),(300,765690009562390577),(302,37781330205429361757511722),(303,842269349196734603),(304,8412557569709665673355),(317,1135037413930401981),(321,1040455770481967273),(323,1012669107979486760398422941730),(324,1630361895557619754),(326,1094480824873951402),(338,8892357563211104788625),(344,3579082722149448949774),(346,842260551895662646),(352,534846318626551399663375892616),(353,8929093429219252453522),(354,133053390676114),(356,968379483672363072),(357,12987070839973862924320),(358,1094478076094660755),(359,869298643206905910),(361,517249969341432039186687935647780430217282),(362,76171292834334579537576138),(363,73450582456301171074187318),(364,1089974476467544234),(366,1094498968963571893),(368,1135040711928258738),(369,66497598520821549844570252),(372,623979815212848661163731550350),(373,19647073926784454924427278),(377,2398346975798534291481),(381,8412526041763293757582),(382,1040428282691272873),(384,65893947393870761792094364),(385,869296444452053046),(388,12886417581),(389,12886417560),(390,6494024117452704669832),(392,12886147129),(393,115154648939325402485588016),(396,37782879876034095910985742),(400,8634121186418619629703),(410,14497112150),(411,119860459298963),(413,123617277192009961460531234),(414,107212048482320),(416,972895730300936330),(417,581900130225930512271197724686),(420,1139516821147631786),(425,76473524082046261934661766),(433,56826413324833400894414988),(436,1589876225336541216),(437,8301958157414907936913),(443,4868323061665964209186071452450956),(444,309519165923712734181814820878),(445,37783212016547850265255962),(446,3948040131521341022225),(451,14499591248083033849922),(461,9298023808193931870364),(463,105563720744993),(467,117661167575174),(468,4612167956919937654801),(469,869297543829495962),(471,73450766955267107440451718),(472,37783101309053563839152154),(473,106664641511558),(475,4462655047742850250367179798225035),(476,1094502817254269129),(478,1094495120404390089),(480,1094502817254269082),(481,2398324453953180532767),(484,1080969475833340078),(486,1094498968359354514),(491,128657491853515),(492,119860459298954),(493,1053962723422060682),(494,128657491845258),(495,1630361895557636173),(496,1135026960918650973),(497,1094498968963571890),(498,71949394461949440630149031860745011231),(499,10588994101595125514272),(502,129207784546474),(504,873804443132747949),(505,76171182140358783877128334),(507,1080969475833340048),(508,1080969473349263407),(512,37783101309053012002709530),(513,12987016787981905428497),(520,111234162421339913628229664),(523,8892357580805304238225),(524,1085494515534741673),(525,8412728724089973784721),(528,13577884607723579703350),(530,131956429430928),(531,1013431425616298014),(533,8966135553749580988562),(534,1089973925906169995),(535,7158124910807975280774),(539,1094503367077224661),(543,1094495670428213395),(544,981902380739747986),(545,1089990970819895442),(548,851283145185796150),(549,1040455772025503878),(550,58337496812368794716569736),(551,7564079388915934544008),(552,1139513521471742109),(553,133605831123122),(556,32644945142686766466457614),(560,69823436013043914066174088),(565,5866749238458293338136),(566,87417684697142),(567,69823878766432928203858114),(570,76171182131347188388020378),(574,16376553619),(575,2434136767347830231678982132613144),(582,8412728726838417309849),(585,14832845015),(601,1010265462141132823407404531744),(603,1134992876058189917),(604,86871082655759),(609,66196547657538609962229900),(611,8412710713539151020189),(615,62871263855890825760309384),(616,8892357563211104788655),(617,93469629595694),(618,333304858486767647),(619,131956428898385),(620,9298167922280885215325),(621,1657386792259166225),(622,4169401060402902851609),(625,554655170651359818974784380945),(629,1630397080533745755),(630,97318390079534),(632,38884543823237938542435237913033195665),(636,15705358563),(638,68613440138143526198296711),(639,16242229475),(640,16242262243),(641,79172890517519),(646,869298093518168209),(647,842260551895662620),(650,436899743470403601),(659,1008911880251637793),(660,12987070831177165439005),(661,1035951072483721249),(662,13282196222757367775272),(665,8966104026350548803723),(666,131957033337000),(670,3984978658962830868494),(671,13356005721448725102634),(676,864777999537848353),(677,9298240006267967348906),(679,711652312061845537),(685,1504264404458881038),(686,68915892971990466314748043),(687,69822439794274045843972150),(688,15369650290),(689,986391134678147211),(691,1135039063399415980),(692,104581381609640743268188191),(693,1135039063399170220),(694,8265123235304366096417),(695,7674566194725924208775),(700,1135036313881682090),(705,8412526042313250930856),(707,16443400371),(708,878308042290372783),(714,1245208),(715,711653962940539014),(716,8855477611151066710158),(717,13724918087124272185396),(719,1139544311555645621),(721,138554908754132),(722,36574175444396339576037408),(723,138554908508340),(726,87),(731,4169256927621567168529),(733,37783396411922745173442592),(735,12765628834200420835359),(738,7158129430352400441490),(739,1020099166546597742856454406176),(740,71032730812567764683939986),(742,1094498968694907027),(745,63143259022070486876057845179031199804),(747,8043618172539877081231),(749,86871284777103),(750,76473524266718036718076043),(752,711649014735487006),(753,601707473676603110450113478688),(762,579421828827665091960045699104),(763,37783101309053013345042446),(764,8412557566959812698140),(766,309519165923762277076787503121),(767,864790096045736000),(768,15089887040847405711394),(769,4908915121298927823052200421695682),(771,3547451),(772,390660774542806199975480254115423709274138),(774,3481873),(775,1094496219915960474),(776,725166959234351120),(777,1094503917571063974),(778,3547417),(779,65289853400915678606860424),(780,3579082729846030458906),(781,3416349),(782,1094503917638443174),(783,3383583),(786,1094503917570711699),(787,3547423),(789,8966176092743297212554),(790,14647165200672710262850),(791,788217906391629963),(792,1094498968560287878),(794,995415378779332754),(795,225322920576877649162462814225),(796,601709890642776143012215996550),(798,842269349196808334),(800,122408351372412926619615298),(801,1085494518957334663),(802,1026919682631098536),(803,4612122900030191558685),(804,9298253512118309109895),(805,1035908187906162790),(808,1585329197751664672),(811,3547457),(812,8855279415932480438384),(813,1080990919329964167),(814,10469924892),(815,80273610948728),(816,1053922586415644778),(817,15052993570294320398402),(818,115),(819,69823509818040105039192202),(822,3481935),(828,32342160285446053338234894),(830,3514715),(832,1026919683100868776),(835,56825306493165181198278795),(836,1504261105521393734),(838,986403780672577675),(847,14698438810),(848,3948044635120968810538),(853,9335079443522806939842),(854,76171182131326297667141807),(858,112736502093620529255030818),(859,133605831188693),(861,2951812335760220307470),(862,1292583126337929242),(865,3416445),(870,3383659),(874,1058470170803527855),(875,864786795631353905),(891,96768164479022),(894,810742502202212376),(896,12987588775371487281184),(900,12765709907790410276893),(905,7969961829221736317074),(908,11812593799),(910,2398346976348357255194),(916,80273610948662),(920,10200997912),(926,986406529451745434),(928,864771402066083904),(929,990912328102027403),(931,1008886590141939808),(932,1657386792527601681),(933,69520392757271530147299462),(934,37783101309053012942479389),(940,118208171425816),(941,1425454),(946,1058466873409249419),(969,1008911880251736097),(977,37783101309053563839332412),(980,129758144512139),(985,214),(986,133605831098554),(987,981883686357368922),(990,990912328639144093),(993,123158188507169),(997,1589829498441433102),(1000,864770297587687439),(1003,1294366),(1004,230),(1005,133605830647955),(1011,1094495120471548102),(1012,1026942225639678146),(1013,842268248410013742),(1018,1288079525166710815),(1019,131957033476264),(1020,1292568830941724704),(1021,1094503917638443206),(1022,8412692696941886718105),(1024,4169401058203879604255),(1025,194065950040078),(1026,8855477612254001168582),(1027,1026940026280878283),(1029,1058448728514674830),(1032,8043744303020015943879),(1033,1058448728716075162),(1034,10551947470165694996494),(1036,1026942225639629000),(1037,1044962120431952007),(1038,8965991420966902775942),(1039,1135040711928217778),(1040,86865042857999),(1041,1062978716488294539),(1042,1288082821822488590),(1044,106692315775975039995224123),(1045,1139513522008596634),(1047,1753142),(1048,3514721),(1052,3579082725447983947802),(1053,96768768655499),(1054,128104850071694),(1058,3416379),(1060,1134987379708313724),(1061,70730536080009972552138919),(1063,14765744323),(1065,117658348642438),(1066,103915594293390),(1067,842260551895662682),(1068,1572928),(1070,1835104),(1071,1094504467595583658),(1072,3383631),(1073,3579082725450802528270),(1074,3416411),(1076,2951794321361710825489),(1077,1085494517078286505),(1078,131947905556534),(1079,2398328957551801262094),(1080,66196252509633430609363084),(1082,3481969),(1083,869293696008462390),(1084,1135039063399211180),(1085,34156139382775536758947882),(1086,37782510941179011878092831),(1089,58337054090517623562469515),(1091,837765196256469035),(1092,990912328639144095),(1094,129207784038539),(1095,73451135930684825226264710),(1096,96218677321870),(1097,3416427),(1098,14020088508102268911676),(1099,1094495120404332698),(1100,13577366650333239574576),(1101,65288783476248604570755208),(1102,702645114417717281),(1104,8412728726839155589314),(1106,8412728729038447247554),(1107,1013431422864801934),(1109,87421711687819),(1110,869297544030822539),(1112,87421443194934),(1113,120410617782426),(1114,13577366650333239771233),(1115,11806479192865420607517),(1116,13356005721448725102666),(1118,134702725243050),(1119,1288061931168718877),(1120,1558304301117038618),(1121,515043509127709532471063355532),(1122,1053963273782313164),(1123,1013413832088191132),(1124,1135040711928479954),(1126,1585329197751697440),(1127,3579064711052293357600),(1128,3579064711049474465818),(1129,1657386792527921249),(1131,119860794843274),(1133,87421510336545),(1134,118761685926023),(1135,76171292811814382176207058),(1138,1058469622188753101),(1139,9335061411529963667552),(1142,869297544366366874),(1143,1288047087694594065),(1144,1135030266232520905),(1145,34155991687204313848217632),(1146,544757697290793403921059741836),(1147,37783101309056312685330464),(1148,118761684885575),(1150,8929264583050610270409),(1151,1094504467595583690),(1152,1139544311555875029),(1153,8412584596254762442891),(1156,37783211944482009621430304),(1159,1139516821147566234),(1160,138554908508349),(1161,1089973925570625682),(1163,9664126992),(1164,1058449279075721355),(1165,1414228699687387195),(1166,68916926165314924583600285),(1167,4169450593403546238990),(1168,309519165923789306921090285597),(1169,11806479192865622130720),(1170,990912328638898323),(1171,11806479192865622065184),(1174,1785946),(1175,1080990919329906854),(1177,53199119357155448965939336),(1180,2064508),(1181,1094495119531794579),(1182,103916332540050),(1183,1094477525197996179),(1184,720663362090942603),(1185,1080990919330308294),(1187,788217906391654539),(1188,131957033476273),(1189,76171182131329593450250374),(1190,73451099037217024275710150),(1192,98967590600824),(1193,8634098664021563957402),(1194,981871590655615114),(1195,1302681),(1196,86871821713542),(1198,68915893012529460567990440),(1200,68917073748281861346967709),(1201,6973711486325084610614),(1202,124806650757288),(1203,1026919682631073959),(1204,1277980),(1205,981870489063325789),(1206,1099011914909573335),(1207,1094495120471548039),(1208,1058466323049701515),(1209,9298240006267967250602),(1210,1040437628540108969),(1211,8671010152272834715817),(1212,1094495120404078731),(1213,1094503917571096746),(1214,15100510262),(1215,96218878451851),(1216,1585388571379499040),(1217,1884275),(1218,2951812344557387202574),(1219,242),(1220,1982585),(1223,8855301948225745174700),(1224,4868293345967603203088656224075916),(1225,16913424579),(1232,86742825904327642453377050),(1234,15571148995),(1235,1914091971288039472),(1236,53198971783200660266270860),(1237,981886983952621703),(1239,66498779112442267255906444),(1240,1053944579064004651),(1241,15503745198),(1242,37783396411922195417628704),(1243,8264983604474263158880),(1247,12987016787981838319645),(1248,12765628837499559469085),(1250,58035339135439730027274273),(1251,3948040130967558660110),(1252,98967590600759),(1253,106115288629401),(1255,1288082823701585949),(1256,1523770),(1257,8670956114573656211590),(1260,16107044919),(1261,1966192),(1263,981886981401468955),(1268,869295894763380881),(1270,37783101264017014856613919),(1271,1917034),(1272,1008925627301560472),(1273,1053963273782313099),(1274,1058470170803527819),(1275,8080381054647694049400),(1276,7121285486749087408281),(1277,986376289995858059),(1278,869298644482064504),(1279,1288061931101593625),(1281,12987070831177367224352),(1283,1094495670428688586),(1286,56825306493165181198278796),(1289,1139531116342124698),(1290,58034269170230913495998497),(1291,842260551895662712),(1294,1135036313881665675),(1297,990912328639283339),(1298,14497276099),(1301,44131105699797613446176793),(1302,601708682971479263127449272524),(1305,16309051578),(1307,1445775333328044058),(1311,32342123342433154566053902),(1312,1876023),(1314,14430052551),(1316,8634085138376321482785),(1319,132503030833198),(1320,878307482668359705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f403fc5e91271 0x1e6418889690dca 0x70c07681b70382 0x1f7c0b3892d0f66) (w 0x16bc03187e1004e 0x1b342758258817f 0x1f84380868306d2 0x12b418885af0f32)) (q (w 0x9c3ef8167125a 0x61c031811d09ee 0x35e2d780bf10ba 0x14b403282090131) (w 0x197c34b860b008e 0x3c41c3862d0aaa 0x11e41ef857301e6 0x1b3443a860d088e))) (q (q (w 0x193432984e90806 0xa2c479812306d2 0xc4406b86110826 0x1f4c3d985b50e06) (w 0x13dc01387df0f5a 0x61c03187e1023a 0x16bc3cc80bf10ba 0x1964ab85eb008f)) (q (w 0x1f7c2a984130be9 0x6fc02340998b5e 0x24e41f080990dca 0x2fc42e895700ca) (w 0x13dc0138167030e 0x16bc03187e1023a 0xf2c45c807e808f 0x23044b5807e80cb)))) (q (q (q (w 0x6e403286a30cfa 0x18450b87030f0e 0x61408b80f301da 0x13dc03187e1008e) (w 0x59c49687b3023a 0x11e2d780270fbe 0x11444b481a7137d 0x17ac1448799043a)) (q (w 0x19ac43088930d06 0x59c49683cb0ab6 0x1dc2d780270fbe 0x1862f4885d008e) (w 0xa24443808d0171 0x1842ad866b1126 0xf2c03b85e910ba 0x9c3ef87b3008e))) (q (q (w 0x1860b3892d0b5e 0x18e3d985af0171 0x9fc48f85391309 0x234372875b081e) (w 0x18c032c0770106 0x1f7c02383cb00c2 0x59c49685af004e 0x1842f389da80c3)) (q (w 0x47c1f082b080c3 0x1f7c02383cb00ee 0x59c49685af004e 0x3b4381406380c2) (w 0x18c2f6885d0356 0x2e2031c5af0f66 0x18c37280998106 0x18e2d787b3008e))))) (q (q (q (q (w 0x16bc3d98099008d 0x14f403280b88133 0x154c04c86e5081e 0x18449c80630fc2) (w 0x1f7c02380770796 0x1cdc0b3892d004e 0x23a013c7b30b5e 0x22cc24f88a1094a)) (q (w 0x45c0908831125a 0x1ecc493807b0caa 0x11a42d787d50f5e 0x179c49c4047832e) (w 0x1b943cc804700c3 0x16bc39b829f053a 0x2162023c27300c6 0x24e4032c2210bde))) (q (q (w 0x1d6c3ef82730bce 0x16bc2d9803509f6 0x48403d8060811f 0x1e6421c8197125a) (w 0xa7c14e80470dca 0x18c39b87b3011e 0x16cc01a84fb0fbe 0xe8448e40478b5e)) (q (w 0x10e43f388b3093e 0x4640908717125a 0x1e640cb807b022e 0x1ecc14f829d0dca) (w 0x1f543d780630e6e 0x16cc01a84fb0fbe 0x179c49c80470b5e 0x11c032875a808f)))) (q (q (q (w 0x13ec3ef85e71272 0x9cc2d785b3006a 0x1860cc811e808f 0x19610e85791361) (w 0x18431b82dd1259 0xaa415186e512a2 0x19412e8859055a 0xd43d985e71272)) (q (w 0x16bc39b830f0b66 0x1d6c023827300c6 0x2684199893880c3 0x24b409088ef0bce) (w 0x25443cc82dd032e 0xa64149829d0dca 0x1ecc0238061053e 0x16bc39b85b3006a))) (q (q (w 0xccc4d0404780c6 0x17bc3cc87f500c3 0x16bc39b892d0242 0x6ea032c93900c6) (w 0x16bc03dc5ed0bde 0x23c2f38064811f 0x1f6c24f408f80c6 0x1ecc04784390856)) (q (w 0x23e18785b3006a 0x2e621c80c9093d 0x3bc21b85ed091d 0x25bc015851f0772) (w 0x27cc05c865f074a 0x13ec2d787b30872 0x19205cc5b3006a 0x17bc2f685e70376)))))) (q (q (q (q (q (w 0x18c2d7808f0172 0x163c48d85d280cb 0x1a142c986070d86 0xccc27289090d1e) (w 0x179c3cc885d1272 0x11c23485ef0bda 0x1940008439094a 0x16cc01a87b30b5e)) (q (w 0x46430489ce808f 0x17bc4b4885d0f32 0x1f9c1d084c7114a 0x1f4c0318737008e) (w 0x4252874f0f5a 0x16bc3d787d500ca 0x11e2d980350f66 0x21744b481191071))) (q (q (w 0x10141de80bb098e 0x12940318737008e 0x1ebc3ea80650002 0x16cc01a87b30b5e) (w 0x1f642d7806300f6 0x18e0bc8026808f 0x461aa83570021 0x1dda032c39507ad)) (q (w 0xc142c1407b804e 0x25cc356408f8036 0x2f205cc22f0a96 0x5ac08a40bb86c2) (w 0x2fe0e28240817b 0x127c1e384a510c5 0x260424d40d78946 0x1aec30f83c70d06)))) (q (q (q (w 0x47606b811702fa 0x47e01580251015 0x147a05dc2f50175 0x2622091c2170416) (w 0x16e44d341298002 0x1d6a0b3c5cf0ca6 0x187c01941818472 0x69e22187128343)) (q (w 0x59e1b3831302cd 0xd20d5c6130069 0xe0436a41b187c6 0x6643e341b3870a) (w 0xd20dac7370dca 0xee445241b78b22 0xa342ae41b98002 0x27042f4885c837f))) (q (q (w 0x1f7c38b87bb0ad2 0x80c1f2867e8383 0x25ec0df87990382 0x9c44c3827303f2) (w 0x51c02987d5047a 0x4fc39b805b026a 0x9413841bf8fb2 0x3240e0c65f03f6)) (q (w 0x7020dfc1bf0fb2 0x1f640df8987127e 0x1b940a487988383 0x1dc042827306da) (w 0x526195827104d2 0x14cc10188230115 0xd3c1a8825504be 0x22e4fe8951049a))))) (q (q (q (q (w 0xc9c04581f90291 0x261c3d98027027a 0x1f640e081bf0eee 0x1ea0a4c22f0117) (w 0x524066407b82f2 0x224042865e837f 0x8b401281dc8383 0x6fc0e1c7af0116)) (q (w 0x25c2ed81c2837f 0x24fc01a41c380f6 0xaec1a5815883ef 0xa5c14d89510406) (w 0x1ec39b82650522 0x3a43d941598382 0x1ec3cc854f0407 0x72a104c5f10382))) (q (q (w 0x65438b8703011e 0x8243e381bb138e 0x1dc0ac808b044a 0x1cdc0a487df0faa) (w 0x1b940df87bb00f6 0x36c352408f8386 0x261c1d784f70512 0x22c3ec821d04ce)) (q (w 0x1b9404481c1011e 0x1dc0df87bb0386 0x1ec39b81490fbe 0xb342ec891080f7) (w 0xafc3ed858d08a6 0x23e18888b68117 0x14420d805b135d 0x52620a838107b2)))) (q (q (q (w 0x566127824d11e9 0x6fe36981930d9d 0x6fc0d481970dd5 0x7060c78920837f) (w 0x21720e1c85f0069 0x10e401a42098be2 0x90615e80348473 0xd212ec5a10069)) (q (w 0x163c01a425f8b1a 0x99627d803484c7 0xd2133c5810b45 0x1604280426b903a) (w 0xa162c2803484ff 0xd2148c5810885 0x10d401a42938b3a 0xaa621e80348547))) (q (q (w 0xd2155c5810589 0x225c01a42b1857e 0xaee2c084fe8573 0xd215ec8c90069) (w 0x240401a42bf91be 0xb1e3fd8034858b 0xd2168c6b70069 0x160447e42ed91fe)) (q (w 0xbde3f3803485eb 0xd2187c93b0069 0x75c01a4313929a 0xc5e21f803483af) (w 0xd21aec42b0069 0xb5401a42dd85ba 0xb0e2c082c285ab 0xd21b0c5810859))))))) (q (q (q (q (q (q (w 0xb3401a42d785ae 0xb861708034859b 0xd21b9c81f0069 0x25b401a438792de) (w 0xe764c98034872b 0xd21d7c3cd0069 0xf0401a43bd92f2 0xf362cf80348783)) (q (w 0xd21ebc47d0069 0x25ec01a43b98772 0xf8e447803487bf 0xd21f2c5330069) (w 0x401a43fd8fb6 0x7960f280348003 0xd2201c7b50069 0x281c01a4413886e))) (q (q (w 0x5960b28034883b 0xd2215ca2d0069 0x160416c442d9466 0x56e0ad803485b3) (w 0x244a218c61d0069 0xd4c01a44358b02 0x68e0d1803486a7 0x180a21bc60f0069)) (q (w 0x178c01a44398b02 0x10fe2e68034887b 0xd2221c5dd0069 0x49c01a44478c56) (w 0xa361468034824f 0xd2228c6250069 0x87c01a4227844e 0x114e31c8034843f)))) (q (q (q (w 0xd2238c6310069 0x30401a44738c92 0x1e62c080788183 0xd20d3c581034d) (w 0x22c01a41b98372 0x5e40138016806b 0xa741a480b88117 0x4fc2e281df03c2)) (q (w 0xa760d9822f0276 0x9844bb82bb08a5 0x6cc1f8850b12ca 0x6ce117829d027a) (w 0x243c0d985ef0171 0x6ce079822f053a 0xdbc1668031064d 0x19942f580f3073a))) (q (q (w 0x3c4013872884c3 0x3cc0bc82610c5e 0x3cc2d982b484c3 0xe740f5429d84c2) (w 0xc7c13642cd8bd6 0xe0c2c481b70306 0x4fc14e82cd03c2 0x60e07982610276)) (q (w 0x21242c984b106f5 0xc40ef834904be 0xa742f786590306 0x143c42b81e10cc2) (w 0x98408b813b027e 0xad209dc0f30366 0x4fe0798179004e 0x1ca20c1c23907b5))))) (q (q (q (q (w 0x6ce079806301e2 0x3cc11c856101f9 0x4fc0d98361001e 0x25942218a1c84c3) (w 0x23412b81ff0c7a 0x7fe116813d06c2 0x7fc13080650bf1 0x58c02f815301e6)) (q (w 0x23409f862f064e 0x4ec17481b3045a 0x8b41938329011a 0x1bf2032c13f0366) (w 0x239c2ff87b701b2 0x25a444880fd0faa 0x1941a98351118e 0xc9c09e82610656))) (q (q (w 0x3c09d80f306c2 0x3b409f808d045a 0x5440ba40658366 0xe3c4f8408d818a) (w 0x3f60ca812c81b3 0x4b209dc5eb0ebd 0x22c209fc7690332 0x19c45841519156)) (q (w 0x16ac3b74163815e 0x17a40f1813a8333 0x6ce075812e8277 0x1c7a09dc0170275) (w 0x17c400b8769031e 0x63409641ff8e16 0x7fe38581ff0ebe 0x2f624680bd09e9)))) (q (q (q (w 0x1db408a87fd0f65 0x1d7a12bc1870ec6 0x38443b816303c6 0x2d403780bd04ae) (w 0x61c3b1876d015e 0x3ac0f140b583fe 0x3741ba87290ebe 0x7fc033818702d2)) (q (w 0x4543fe882e817b 0x61c3b1876d017a 0x106a053c0a707ea 0xfd4053848d0c2e) (w 0x7fc0c387630eda 0x106c2798616814f 0x58e1aa8876817b 0x1d7c0f1824b1161))) (q (q (w 0x4543f480ab02c6 0x7fc0c387630eda 0x78c0d988da8157 0x2ac07088770ebe) (w 0x2d405380ad017a 0x7fc0c387630eda 0x20c04387288157 0x1dc41ef87d8810f)) (q (w 0x12ac09083b10b52 0x15402b84a10ece 0x1d743bb80250e52 0x72c195816d02ba) (w 0x1c7c0f1875f06ea 0x37420b8773010e 0x28409d877901c6 0x7fc05e87690156)))))) (q (q (q (q (q (w 0x2863b68763030e 0x32405ac0250e51 0x284111816380a6 0x61c3b1876d014e) (w 0x1ca2050c0ab03fe 0x2ac01280a78406 0x5c433284368367 0x19c02b805301ee)) (q (w 0x940d9800b0106 0x6ce05581ff030e 0x72e3bb85a9086d 0x21dc3af81e309ea) (w 0x19c02b8053016e 0x9408380f70e52 0x21c07080a1030e 0x2ac0ff81b301ba))) (q (q (w 0x2bc20b898e8143 0x33c13140ab815a 0xb7c0aa40cf81a2 0x106c27a41b38426) (w 0x29c07787b28407 0x2b2053c1ff00ce 0xd6c1098135016a 0x5dc06482df02aa)) (q (w 0x61c265830902e2 0xd6a05ac1ff0276 0x5440f14213849a 0x29c0ff835f016a) (w 0x5ba05ac0a1020a 0x21dc16780ad02c6 0x7fc0c38305060e 0x6cc05b4151820a)))) (q (q (q (w 0x32420d8a0d0612 0x1db4458872903c6 0x4140ff81870ec6 0x29c0a8875f016a) (w 0x72c0b841638142 0x20c02b805301ee 0x61c01281630016 0x284053810503fe)) (q (w 0x283412680aa8107 0x22c4075812f128e 0x2b4057841b03c6 0x5443af80b50106) (w 0x61c3b1876d020a 0x20e05380a103fe 0xe5c394805500e1 0x1db40b780e301ba))) (q (q (w 0x1c60ff81870ec6 0x1d7c0f180e7010d 0x7fc03882cf010f 0x28341aa808680e3) (w 0x7fc038815501c2 0x21e064872880e3 0xdc01f807100a6 0x20c04d809d007a)) (q (w 0x2444067872880e3 0x2fc245817700a6 0x3ec27a81130cca 0x27c04e809b00e2) (w 0x4ec0c387630eda 0x20c01b803f03fe 0x20841bc877080e3 0x16c3aa82590a9a))))) (q (q (q (q (w 0x324394823d00b2 0x2cc2028415046e 0x7fc09d8779030e 0x17c43af8773002e) (w 0x1ca409b823a8137 0xb9416d826301a2 0x13d40aa8665090e 0x1d7404d80a9049a)) (q (w 0xf401b815d0892 0x3ec2f6818700e2 0x7fc3b18083007e 0x44c101409b8eda) (w 0x27601f80fb01c6 0x1bc052848d09e9 0x5c2050c03f01f6 0x27405081770136))) (q (q (w 0x61c3b1876d01f6 0x26e041803f03fe 0x1d7c0f1812f0309 0xdc0ff8187059e) (w 0x26c0388083007a 0x40c34388b080e3 0x20c01b81ff025e 0x4a4429409d80e2)) (q (w 0x40c1ba80a302de 0x78c3af80370216 0x61c04d809d0eee 0x1db40ff84c700e2) (w 0x2863b18083007e 0x384088887706e9 0xdd2052c1ff030e 0x5dc03680a30606)))) (q (q (q (w 0x78c3af80a50142 0x20c04d8071013a 0x4fa038c1ff030e 0x20e03886d90be2) (w 0x1c404180170a91 0x64c2f8875e80e3 0x1c437780170e3e 0x26e15982628107)) (q (w 0x1bbc04180fd0ed1 0xc4400c407180e2 0xc4449140198ebe 0x1eca041c0710ebe) (w 0x28625f809d8926 0x2051c61f01a9 0x1c43fa40a5897e 0x29e3ae80170e3e))) (q (q (w 0x8e424f811702f5 0x5c38f80710f66 0x29c3b38665097e 0x87404f8258814f) (w 0xa0436c80bb017a 0x17b427a87730516 0x7243d980a5090e 0x249c04182ef05fe)) (q (w 0x187c422864d1246 0x1dac3af80a70c42 0x199403887630eda 0x25f42f8875d0eee) (w 0xbe05c802e814f 0x1d7c145807101fd 0x5c38f807d0be2 0x235a055c5ed0ee6)))))))) (q (q (q (q (q (q (q (w 0x24643b782ed0346 0xcac29285510ee2 0xd9c21087491132 0x28c27a864d0d52) (w 0x1c7c0388763090e 0x1de433280a7002e 0xa2c04b87770bd2 0x1dcc20785f10ebe)) (q (w 0x1ecc05581c90bda 0x99405c40978142 0x15c42e0886e8143 0x1c413e80db0d62) (w 0x1ca41d283128147 0x9943d48035088e 0x1db42a885530ee2 0x208405140ab8ee6))) (q (q (w 0x17c43af80170e3e 0x1ecc05587770ee6 0x17b42f487790ede 0x792051c665014e) (w 0x1d8c0de85990abe 0x2d62f680a70cca 0x11240b381f90451 0x1d7c3bc80710656)) (q (w 0x17b43bb87730be2 0x21ea05cc0a70bd2 0x9cc1388523043a 0x7640fd83a51036) (w 0x2d427b80b903ca 0x25c36c87730ec6 0x1dc43bc87b30156 0x29c2f485ed0142)))) (q (q (q (w 0x3a418840b58cca 0xc5c01a832b087a 0x22439480a503ca 0x28c3aa80b5010a) (w 0x1c43b187b30156 0x17a42f687790be2 0x25c36c8665014e 0xd63bb85ab0ede)) (q (w 0x1e8204bc04713a1 0x28e004800f142a 0x29618283070019 0xc007846f0895) (w 0x1db42158198814f 0x2d611387d88157 0x1db426084c50156 0x6c2055c7770ec6))) (q (q (w 0x2ee1ae80b98196 0x1dcc36c82a50161 0x2c63b6840b081a 0x75c11c85e90579) (w 0x2fe28e87d8817b 0x2f40eb848f0772 0xb5c077802b05ee 0x8e405d849f028e)) (q (w 0x2f430c87688197 0xb5c38f838708d2 0x2ec03881470286 0xb405f40cf894a) (w 0x30205fc3c10056 0xac405f8729077a 0x33a05fc0bb0362 0x233a05fc0bf022e))))) (q (q (q (q (w 0xe5c3b483ef0162 0x11a40eb80bd100e 0x941c383a30046 0xf1c0a3839905ae) (w 0x2fc20e849f0196 0x1c40d882dd0176 0x8e11c876d0ec6 0x1d7a058c4e1091d)) (q (w 0x22e43b985ef011e 0x224c326897d00e2 0x1c40bd86210c3e 0x1dc407780b10ed2) (w 0x13dc1c78393079e 0x45c20e83c70046 0x1ef43858387093e 0x23e11c88890e3e))) (q (q (w 0x1de2058c2651189 0x1dcc34185e70a52 0x1d5401988010c3e 0x1c405884f9023e) (w 0x1ef438584690046 0x1da411c88890e3e 0x1d8c3b6808f1142 0x6ac3ec408f870e)) (q (w 0x2c2016c02d0056 0xd401684f901b2 0x23c07780f30202 0x8e40118005070e) (w 0x107424f805b010e 0x164c04d402d8472 0x1d7419c8909062a 0x1c7a043c77900e2)))) (q (q (q (w 0x45c04381431072 0x1aac40c870b086e 0x102c2528239098e 0x1da4328868f0c0e) (w 0x1d8c3b6802d0486 0xc82043c07108d2 0x23e0a381e10056 0x60c001801701e9)) (q (w 0x137c05580cd011e 0x90c22b802302a6 0xe3c24483b90ec6 0x23e3b6802d010e) (w 0xf1c45c80b50ee1 0x132409c87790572 0x8c27b808f0e16 0x1da432886830d9a))) (q (q (w 0x1c423487630486 0x21c3b6802d071e 0x1f641328770811f 0x1dcc27b87791172) (w 0x1c2c4ff812c8137 0x189c011809b0992 0x194434186cd0d1e 0x11a43b182430ed2)) (q (w 0x21c24486ef00e2 0x23c3ae876d005a 0x50439440878ee6 0x32441c871f01e6) (w 0x21c1e38437022e 0x129403887730816 0x1db401682430ed2 0x5ec38f40878ec6)))))) (q (q (q (q (q (w 0x1a3c3138117002e 0x1db4121876909ca 0x129423480710ec6 0x20c3bc408f805a) (w 0x22fc38584c90bde 0x22cc3fe812d00e2 0x195c11c875d011e 0x1da4272868f0c4e)) (q (w 0x1c43b1876d0486 0x21c01684a508d2 0x1242f780188107 0x1ff4377817b02fe) (w 0x1d8439d876b07d6 0x1a3c30a86270cae 0x1db4121876909ca 0x129423480710ec6))) (q (q (w 0x21c00b871f005a 0x208412287548033 0x5f4012802b0db2 0x1a3408b81e10a2a) (w 0x1c7c00c8437061e 0x8e40438083002e 0x139434786270046 0x1d8c3b682430ed2)) (q (w 0xb4252846900e2 0x8c13287d88033 0x22fc236871e8093 0x174448486cb0c4e) (w 0x22943b484a500e2 0x1de4263870b0672 0x8c27c83a10d56 0xb43b6801905ee)))) (q (q (q (w 0x191c09640838ec6 0x20c2c982630566 0x131c38582390eba 0x1aac3bc88a50ed2) (w 0xbdc01184f90742 0x1d8c016876d0032 0x9c43aa402d8092 0xef41e3805709aa)) (q (w 0x33438f87290d1a 0x13e428b802d002e 0x8c11c80710092 0x6417b8399070e) (w 0x8e1f087c68033 0x1db2016c2d906e9 0x12fc3de40499482 0x53c25f884e8107))) (q (q (w 0x23e50a8746810f 0x26e3fa81210d79 0x724028805b02e1 0x2c60e282048157) (w 0x5ba05ac1c702e1 0x2f60e380b5043e 0x3842d382c104c5 0x5d40b7845d0206)) (q (w 0x169c07180bc817f 0x24f4131835906aa 0x1d7443e8778817b 0x1c7c03887690ece) (w 0x24f448882628183 0x1994000814d06b2 0x120c0e38135026e 0x21c404e80b48197))))) (q (q (q (q (w 0x3c3fe806b038e 0x118c08380cb0092 0x27600180f501ee 0xf426b85b30181) (w 0x3ec052800d022a 0xd1c1ac83570002 0x21c40b780b506aa 0x71c007838f00d6)) (q (w 0xd406040b58092 0x24b40da887c8197 0x16bc49c89d110ba 0x16cc00084f50fae) (w 0x2d421181c70196 0xc07a809d01ee 0x10cc2638a228197 0xd642f884d70196))) (q (q (w 0x8541cb89f906ea 0x71c0078041007a 0x42c07b809d016a 0x106024800301ea) (w 0xb9a05ac0491205 0xbdc15584c904ce 0x33614880008197 0x23c2065c2c30195)) (q (w 0x10dc06585eb0be2 0x10c1c883bb00ea 0x19c0e3817302de 0x5bc034804f001a) (w 0x3dc0858041016a 0x27400180f5038e 0x220c05240418092 0x3d40e38041022a)))) (q (q (q (w 0x106024809d0006 0x10e00082f51305 0x12413f80a71305 0xd7421584f8809f) (w 0x10c1ea83ab009e 0x5d402f83eb072e 0x1a412389e90126 0x71c1ba800f051e)) (q (w 0x14405f40438092 0xae41de83ab1426 0x13a034c1c70472 0x1d600183d113a6) (w 0xf12053c16b0941 0x12fc26384250e7a 0x1a403a80a702ea 0x14340718103001e))) (q (q (w 0x3840068295042e 0x1240e3810506ea 0xe5c52283c480d3 0x5d42f8806b084a) (w 0x85c03486650002 0xdd4021800d0a1a 0x2740e380f7001e 0x38c0708103020a)) (q (w 0x12400180f50082 0x1f641d084608087 0x1a62f88425016a 0x1d941e8823500bd) (w 0x1b941f0837c80eb 0x16bc4f7885d125a 0x16cc1b940a78fae 0x17c1fd8545017f))))))) (q (q (q (q (q (q (w 0x109404980a707a6 0xe5c03a84d70182 0x3c04985f100d2 0x1241a3835706b2) (w 0x20ec0fc87d880d3 0x38c0b48069052a 0x3dc04e810301c2 0x5b400180f5016a)) (q (w 0x10c1a3893d0082 0x24e41f087a280d3 0x27bc42e892d13b6 0xcac05e84290b5e) (w 0x19941a383590182 0x133c43c84050a9a 0x12841ab8359054e 0xc3405685f100ae))) (q (q (w 0x5b40b48069054e 0x1040818043016a 0x10600180f5038e 0x10e26b80a70181) (w 0x10c2d984310fb1 0x83c2f884d70182 0x29408a803d0432 0xd641ab80b502ba)) (q (w 0x12409a8137038e 0xf7c51f89ee807b 0x19943ec892d13a2 0x1d6c25c85f109ae) (w 0x14341ba8273052a 0x99a034c1c7060e 0x415582e708b6 0xdc4081800d029a)))) (q (q (q (w 0x71c05980af0542 0xf4034804d00a6 0x16c09b813500b2 0x3dc07a809d0082) (w 0x1d602485eb0006 0x27a4054889b0019 0x3602481c706ea 0x1d4006810b0899)) (q (w 0x1a40268053038e 0x4dc09a8059007a 0x3d404e804100b6 0xf7c021400d8006) (w 0x17ac00687d90cca 0x4dc09a80590be2 0x362f7804100b6 0x1ff201ec049072d))) (q (q (w 0x12435540418092 0x13602488a08087 0xafa034c0491009 0x12400340758092) (w 0x24e02484c6800f 0x1a0204ec0490625 0x12420d40a58092 0x2d6024895c814f)) (q (w 0x191205ec0490295 0x1240b240cb8092 0x356024842a819f 0x3ea06cc04912c1) (w 0x12417d40db8092 0x3ae02484f081cf 0x10e207dc04912cd 0x12426840fd8092))))) (q (q (q (q (w 0x46024801081ff 0x1e2081c0490371 0x1240a440798092 0x1260248242820b) (w 0x24ba083c33b06c9 0xf34115828301f6 0x28613280a1045e 0x1eb2085c2650176)) (q (w 0xa6413741118b5e 0x44608887608227 0xd041c8844100e9 0x9942f68943013a) (w 0x17a400280030356 0xe3c1ec82d4813b 0x17b42f48a1d0a6a 0x112c0d582c70422))) (q (q (w 0x1d204ec09d04ca 0xf6400584410bd2 0xfb41ef803d0742 0x45604e837f04ca) (w 0xa8c1ec8003074d 0xe4404e83ed07be 0xeba08fc265022a 0x15ac0f68535005e)) (q (w 0xe441f681c30bda 0xcdc08f8265022a 0x17a413283ed07be 0xe9415481ea805f) (w 0x1d4333881106e6 0xdfc1328095071e 0xbb402e85e9013a 0xe4c04a4115805e)))) (q (q (q (w 0xb5204ac265022a 0x17a41c981158bda 0x47e01780950a8e 0x27403a84651021) (w 0x45203ac11f0bd2 0x2542a385e9071e 0x44a017c075005e 0x934157407583f2)) (q (w 0x940f340959186 0xd6c4c88131026a 0x96c04a81ef03da 0x17a40e6806f071e) (w 0x230a04ac38b0bda 0x25447a81ef0792 0xe3c12d81cd0bda 0x5f204ac06f0726))) (q (q (w 0x644391409d8ff2 0x44e0df86f30dba 0x4563938a510de9 0x132051c0130145) (w 0x47e11c81a311ca 0x4be01583a50355 0xf7c132805b08e9 0x444331405b8466)) (q (w 0x4fe08882d28277 0x8320a1c1110c81 0x44423f41498222 0x53e08881568297) (w 0x32088c1110965 0x33431a400d8016 0x5460f98158819b 0x113a0a9c239093d)))))) (q (q (q (q (q (w 0x2241224155806e 0x1dec0cd872082af 0x1ce40cd879a82b3 0x58e21681dc82bb) (w 0x58c0ee85b30ec5 0x89410880fa82c7 0xdfc22589a50a42 0x59e205811c82cb)) (q (w 0xe0c0b28241036d 0x289424380f482cb 0x58c2d9816482d3 0x58e39481e103ba) (w 0x59632585ab0f5d 0x3da0b1c1dd02c6 0x1a7a0b5c89b090e 0x13240af4087810e))) (q (q (w 0x86c3ad415f909e 0x5be2d9807082db 0x9a0bbc5a90375 0x1c20c2c071032a) (w 0x61642e81850e62 0x30a0c8c5b30175 0x1c2061c48101b2 0x17c40c241958b5e)) (q (w 0x5a60098168830b 0x1e942f585b10739 0xa6c4a481fd0a3a 0x7d41aa8375055a) (w 0x27a4004837f070a 0x43e22f8335021e 0x1e7c25581210211 0x58421687b1056e)))) (q (q (q (w 0x6c19583590efa 0x1ebc08782a70a1a 0x79a00dc7270f42 0x6c07480ef001a) (w 0x61c03881850be2 0x24cc01281e88213 0x272a01bc1e9006e 0x3a4077800d03d2)) (q (w 0x6142f8801b06ea 0x2fa087c18700e2 0xd5c008893d12ca 0x1c4087835906aa) (w 0xb417040118212 0xb64b280cb014a 0x1b41b188ad006d 0x17ac1a38305005a))) (q (q (w 0x17c400d801113f2 0x4240c38071030a 0x3a400681ea8023 0x644038400d81de) (w 0x6c00689c8805b 0x61c03881850be2 0x3600882a10212 0x402008c02700e1)) (q (w 0xbdc1d080e90086 0x63c4b4401b8472 0x36008800d0412 0x3403885af0369) (w 0x77c1b9400d8be2 0x18c038401183c2 0x28fa006c00d006f 0x1e5c3c68795081e))))) (q (q (q (q (w 0xfe403b877b0dba 0x1b740ce870e8087 0x2540c0406d913a 0x121c026811f0226) (w 0x941c380090006 0xe7c3de81530056 0xae11c80f3001a 0x8fc29381550081)) (q (w 0x340c3841d0056 0x941c380f30012 0x24c244823e8057 0xe7c1c3802b01b2) (w 0xae0798009001a 0x34049c0ef047d 0x3bc0c440bf81e6 0x3405f84bf0203))) (q (q (w 0x25443840bf81e6 0x2241e4875b01ca 0x17b400280af016e 0x24026806f0902) (w 0x13d424381890226 0x3cc0068187017e 0x1bc171836a817f 0x7e00f80be8213)) (q (w 0x3cc00f81770055 0x61c2b7401f801a 0xf140d381028057 0x132c06d83a30076) (w 0x61c11f811309ea 0x3cc0048005001a 0x3408080ef003e 0x5643bf403b81e6)))) (q (q (q (w 0x104037802a817f 0x3429387930012 0xae079803b090e 0xf2404a80e506d5) (w 0x2bc05b80890eb6 0x1bc06c8481000a 0x2402685ed0226 0x6240c3823f0076)) (q (w 0x226079800d0056 0x202c1ee83f307f5 0xabc00381091356 0x8400e88c302a2) (w 0x1bc2f680890072 0x1204242804d01b2 0x8fc0c481130bd2 0x61c00f803b0056))) (q (q (w 0x3cc0048003001a 0x237433282a28007 0x3408980a70902 0x3bc00180f30012) (w 0xe00680f30126 0x1e21d81330939 0xc0038743011d 0x10da003c00d0f26)) (q (w 0xc047813702ee 0x3a4003800d0f26 0x8fa003c00d047e 0x1f2200ec00d01d2) (w 0x5bc0a9401f82ba 0x7c04784c9026e 0x343c98003003a 0x5d40708212803b))))))))) (q (q (q (q (q (q (q (q (w 0x119a00fc0670162 0x2b41da801f0932 0x10401e803f015e 0x19c02b83d10986) (w 0x149c3c9823f030e 0x7e2e58381001a 0xc00f80e9011d 0x23a00fc00d047e)) (q (w 0x7400f81370266 0xc0068793000e 0x21c4a580ea800f 0x17a427a8415083e) (w 0x64c00a8595090e 0x61c3a085e1032e 0x7625f8003001a 0xd6c28c874b009d))) (q (q (w 0x5d41df83b50426 0x14405380e10846 0x128421980ab07d2 0x121c27a85e913e6) (w 0x54c13f8003001a 0x61c00785ed026e 0x1c00e84bf0eca 0xedc22a89f2803f)) (q (w 0x7c089806702e2 0x12fc00e81370eca 0x76003800d030e 0x7400fc00d073d) (w 0x340748188803b 0x8425f89248043 0x1e003801d0876 0x229a00ec4bf093d)))) (q (q (q (w 0x127c0cf82c900ae 0x165400e89690946 0xb200ec00d01da 0xc00e814103c2) (w 0x5bc11c401d81e2 0x6b43ac401d803a 0xc00687470e82 0x86003801d01e2)) (q (w 0x3b40c389fb035d 0x1c00e800d0042 0x2cc10a8044800f 0x264038401d815e) (w 0x3407681ae8043 0x6a4235402b8042 0x3c3c586df01da 0xb6001800d08be))) (q (q (w 0x34076806d0b29 0x6a409486e48073 0xaec20783428077 0x1f4402b804301fa) (w 0x25043ad86d70002 0x1b743cb8741128e 0x61c0788003001a 0x3b42ca404181b6)) (q (w 0x13d401c80410076 0xee0c3804d0bda 0x121c095806b0185 0x10451587408083) (w 0x3c427a84870b2a 0xc0068187099a 0xb601680390076 0x1d0400a81a90eb1))))) (q (q (q (q (w 0x560788003001a 0x13bc07685ed06ed 0x5409589410096 0x1c01c802d030e) (w 0xa8a00ac0210056 0x2c03887130b66 0x3c02680a7002a 0x9644ec4021882a)) (q (w 0x1c44f789d10442 0x2a416f816a8057 0x2c4bf823d06b6 0x132c07180b10bd2) (w 0x2162016c00f014e 0xb43ad89390056 0x8dc02980590a9a 0x38c082814d0162))) (q (q (w 0xc00681870996 0x2c20f8015000e 0x842f48415014e 0x54006839f001e) (w 0x7e00a801e8043 0x37c064825d04a5 0x11c41d981e104c6 0x5a405385e90546)) (q (w 0xc00681870002 0x54010801f000e 0x245a00fc0710b66 0x543eb801f032e) (w 0x7e038800d10b2 0x7c010c00d0f85 0x34295401f802a 0x21640c6865c8057)))) (q (q (q (w 0xe62a78798805b 0x175c0b88109018d 0xaf403782a9003a 0x13d42408485009a) (w 0xc27c89830002 0x61c00f85e9000e 0x8fc08a81130312 0x5c201dc00d002a)) (q (w 0x252c2eb8041876e 0x31448883d68087 0x134037801d0086 0x427a8481090a) (w 0x7c2f480070006 0x44c0c485ed030e 0x3400a823f022a 0xaa01dc9830076))) (q (q (w 0x121c27a402b802a 0xec4c180010056 0xae00f8007030e 0xbd403c802d084d) (w 0x340c384f50002 0xcd400f8015000e 0x1d6a016c02b08be 0xb4010403b853e)) (q (w 0x9cc22c4043802a 0xfec1248a490aa2 0x1d6c2d4800107be 0x15c02a80850bae) (w 0x2fc015801f00ee 0x122401e80070ada 0x19c0dd80a30906 0x1e4c00180e9011e)))))) (q (q (q (q (q (w 0x5402184870a4e 0x4340574045801a 0x149c0478067008a 0x3a402184870f26) (w 0x54001800d030e 0x14c0204043803e 0xfec12a8566808b 0x2342d4802f07ba)) (q (w 0x1bc2f6801d008a 0xe4240848501b2 0x44c2f4802d009a 0x10c11f81150312) (w 0x1c00a801f0056 0x1e001800d030e 0xc0748a2503d5 0xdca00ac021090e))) (q (q (w 0x7840ef89510b52 0xcd42f480e903d2 0x84243800308be 0x3a40f34015802a) (w 0xc22f8015066a 0xe2001c021090e 0xe001800d032a 0x3c24080d90081)) (q (w 0x1154053401580ce 0x33200ec4f502e2 0x7600e84bf0996 0x5603380150e26) (w 0x2c427a80e3014d 0x15421a401f801e 0x36c01f80af0002 0x74041801f09de)))) (q (q (q (w 0x1c0c3813500ce 0x121c001800b001e 0x3442c401d8042 0x1f5c0cb86e4803f) (w 0x7e00f80710b5e 0x4d400f801d0029 0x2c0078007030e 0x341cf80210006)) (q (w 0x7840ed4003806e 0x2e0f58010800f 0x1d6a006c3f10eb5 0x196c3ad4015844a) (w 0x7e050875a803b 0x24e419989b510b9 0x179c4e888590eee 0xc3d94021812e))) (q (q (w 0x17b449680210057 0x136c1d682068043 0x274197832d10ea 0x103c43485b70c46) (w 0x140c37288150516 0x276a016c74f0242 0x223402f40218042 0x17241e380670462)) (q (w 0x10a4154809b0cbe 0x5e4132812f0806 0x16fc47c8688806f 0x19b44b480370fbe) (w 0x188c256846910ca 0x1fd441c88d10c42 0x274409087b310ba 0x1ddc01681f10eb6))))) (q (q (q (q (w 0x274442e840b0a26 0x1c74143813a805b 0x12a42e184770b8e 0x20e4468861f094e) (w 0x1dac39d81210fea 0x2744205802d0b5e 0x84332892d10ba 0x1ddc030807e805b)) (q (w 0xe609087f5006f 0x1c2c2f4874d0ef1 0xf2c01c85af006a 0xbc4f7892d13a2) (w 0x21643328021005a 0x12d427340218056 0x524088402d880e 0xb417c86010073))) (q (q (w 0x99405d87b2807f 0x234a020c0210cca 0x472021c5050a0e 0x1163728503081a) (w 0x2342025c0970eed 0x24e4381801b08d2 0x464198892105e6 0x1e1c3d781790e2e)) (q (w 0x6e3d9840b0eee 0x197c1c781a511b9 0x104c18b88c513e6 0x20a43f2404d8472) (w 0x13425284c9119a 0x1f1c3c387b30036 0x8402587e10fbe 0x1040bc81bb0cca)))) (q (q (q (w 0x1ecc2d780188037 0x6c33280210083 0x12e0af839c8037 0x2162026c0190f65) (w 0x12406a401b8036 0x5ea024c4bb097a 0x1240a98117006e 0x6c3d989d10082)) (q (w 0x5e401086650096 0x1f1a00dc02b10b2 0x173a010c7e102ce 0x1f6201bc5090a0e) (w 0x17ac011401b8036 0x277c42e840b1072 0x17c404b85af13b6 0x3042f7886c8047))) (q (q (w 0x17c40bc85eb0ed2 0x27dc0c140238046 0x7041f281d912d2 0x102c02289ef0536) (w 0x276c49c82390216 0x17bc2f580410f66 0x27442f8802310ba 0x1ecc11c8020808b)) (q (w 0x20402089d1008e 0x16cc2f880450eb6 0x199402640218046 0x1a2010c0230042) (w 0x8e1c2838906fe 0x863ec802b0041 0x86010812d004e 0x1d6a022c22f0eb5))))))) (q (q (q (q (q (q (w 0x206c3ad404783f6 0x13e134875a8097 0x1d6a029c2990eb5 0x7e43ad4055845a) (w 0x17e14b875a80b3 0x1d6a030c8550eb5 0x13f43ad406990d6 0x1b6217875a80d7)) (q (w 0x1d6a037c25b0895 0x17143ad407185fa 0x1fe100875a80f3 0x1d6a041c7190eb5) (w 0x2d43ad4085907a 0x226425875a810f 0x1d6a046c3e50eb5 0x33c3ad408f83ca))) (q (q (w 0x25612d81d48127 0x1d6a04bc1250eb5 0x204c3ad409981ce 0x27612d80d28137) (w 0x1d6a050c4190eb5 0x3fc3ad40a38ac6 0x2a6141875a814f 0x1d6a055c6430eb5)) (q (w 0xd4c3ad407b80f6 0xc6018875a815b 0x1d6a032c0650eb5 0x25d43ad407580ea) (w 0x2c60ab875a815f 0x9a059c25b1365 0x1392013c0210036 0x77c12f40b5827e)))) (q (q (q (w 0x1f5a05bc15b03c2 0x59a00dc0210036 0x5c00d40218472 0x16943bb401b804e) (w 0x4c0b2402790da 0xe205dc009001e 0x63c3eb4039805a 0x306120801a817f)) (q (w 0x6a061c34d0035 0x8cc00d40c58696 0x116022801a818f 0x6a066c26b0035) (w 0x51400d40cf828e 0x35609c801a81a7 0x6a06cc1350035 0x4c400d40db868e))) (q (q (w 0x386191801a81bf 0x6a071c3270035 0xca400d40e5864a 0x5600a801a81cf) (w 0x6a02ac0550035 0xc6c00d40eb868a 0x3c61a8801a81db 0x6a079c34f0035)) (q (w 0x22f400d40fd863a 0x1ae035801a81ff 0x6a080c9630035 0x1a3400d410383ee) (w 0x4263f5801a820b 0x6a085c9710035 0x21c00d410d8602 0x43e4db801a810f))))) (q (q (q (q (w 0x6a088c9c50035 0x24c00d408f811e 0x44e4fa801a8127 0x6a04dc09b0035) (w 0x27400d411591da 0x36006801a813b 0x6a051c0a30035 0x10fc00d411989b2)) (q (w 0x486093801a823f 0x6a092c28d0035 0x1ec00d4127827a 0x2b6056801a80f7) (w 0x6a018c0310035 0x7c00d406580ca 0x16e02d801a803f 0x4200dc82b0035))) (q (q (w 0x8e405c82dd08e6 0x169c16889f28023 0xb741ca82390022 0x134c10580988023) (w 0x2e609381090236 0x1dc438587090ef1 0x38a084c767006a 0x40447b40eb81d6)) (q (w 0x1044ed8939125a 0x2fc37b807b0b5e 0x25a442e89ef0112 0x4542f8836d06e6) (w 0xcac04d85eb0242 0x12b4350408981ca 0x21744f78183125a 0x97c21484f70f66)))) (q (q (q (w 0x6c2ec896904c6 0x39402a809b0be6 0x87400a86650112 0x166c3a786b48037) (w 0x173c2d782f1095e 0xd9c0848037112a 0x195c33e86c106ca 0x150435286a30d9a)) (q (w 0x60c2a9892d0796 0x21644ed893913de 0x1f5c00d85e90f66 0x394195809b00aa) (w 0x87400a86650112 0x20a00dc0e70056 0x24c3d983a50246 0x1540768665019a))) (q (q (w 0x1d9a01bc01b0fb2 0x16bc044c0410632 0x25a43eb893913de 0x38c00f80f101e6) (w 0x199405c807b00ee 0x24b204dc7d9006e 0x2b43eb85af0316 0x15c4a9805f00f6)) (q (w 0x48c0148285016e 0x7c05c810300e2 0x30404d80a50152 0xdc3ec86650036) (w 0xe6c2d780348153 0x29405780a90be6 0x38c00d80c10136 0xdc33280b900f6)))))) (q (q (q (q (q (w 0xdb4043409b8fb2 0xa407b4087815e 0x3cc05280710246 0x26c0018087073e) (w 0x40c06080e30172 0x1f6400d80370cca 0x1b74271878c8037 0x1a201bc7950f36)) (q (w 0x1eca034c0750052 0x199402280550306 0x1cc1fd803c80e3 0x2c429785770af6) (w 0xa8c0188047012e 0x31417282630552 0x1ce02a80150fb2 0xc2c2bf809f02d9))) (q (q (w 0x24441c980e904f6 0x24401882a904c6 0x1d4298805300d2 0x17bc00080730196) (w 0x5400d87d90bce 0x1541ee866501ca 0x5603887b3008a 0x3b406680690125)) (q (w 0x199400a80550fb2 0x2343d940158036 0x1d9c4e3876880a7 0x14c3eb85af0ee2) (w 0x70c4b48047019a 0x1ec12a80f3009e 0x2e405280a700ee 0x284071812701ce)))) (q (q (q (w 0x6c33285ed002a 0x2143fb40158fb2 0x6e1c38025012e 0x5406980310f66) (w 0x15d2027c6650fb2 0x1aec35480770452 0x102c14483cb0d9a 0x216442e89ef125a)) (q (w 0x25c27b85230fae 0xc2029c047003a 0x45c4ed80530192 0x17ac0228015043a) (w 0x1ecc02787d90bd2 0x34c00d8030809f 0x1dc035401b8fb2 0x21ec313827302fa))) (q (q (w 0x27bc29f85530d4a 0x13dc29187d71272 0x11410e801d012e 0x27bc0e9892c803b) (w 0x13dc3eb80539272 0xc404783fd12d2 0x45c4ed801b003a 0x1f64022801501fa)) (q (w 0x6e3d9804f0cca 0x9404b857d00d5 0x34c01887b30156 0x763ec801b002a) (w 0x23c04b857d0105 0x199400d801501fa 0x5402a89550fb2 0x217200dc7b3003a))))) (q (q (q (q (w 0xe7c4b485f1017e 0x6e015801a803b 0x1f6406f80d9000d 0x116048806c8063) (w 0x43a025c57d0095 0x294070404f8222 0x2bc092800d010e 0x33c003400d8fb2)) (q (w 0x1e202ac7d901a6 0x1a600a801b0192 0x30c27b805313b5 0x30407f80e104be) (w 0x25a402f84ed017a 0x6c03487d70062 0x199400f801500aa 0x122423340538fb2))) (q (q (w 0xa4c01e89590742 0x41fd85e50b0e 0x93c2f487b3084a 0x18408680e104a2) (w 0xfdc269805901f6 0x14c2cb800d00d2 0x543ec80550062 0x1002029c01b0cca)) (q (w 0x27bc4968859067e 0x25a402989db1272 0x5408b803100aa 0x1f6400f801b001a) (w 0x94269401f8cca 0x1f6400d801f008e 0x9942bc8078803f 0xd9a012c7d908a2)))) (q (q (q (w 0x28c08c8037146e 0xcac21480d1008a 0x3fc3eb80e104c6 0x293c2cb80990182) (w 0x45c03482730076 0x942f680a1001a 0x19943ec801f0bce 0x12a012c0150036)) (q (w 0x11c03c84d30052 0x72002c7d9000a 0x17b40028025009e 0x6c332800d003e) (w 0xc643854005802a 0x1943d9400d8ece 0x200c1654005800a 0x9dc01f8106802b))) (q (q (w 0x1934341803904ea 0x52a00ec1a10037 0x174073401f8812 0x1f92012c3db0946) (w 0xa63e387bb1406 0x1413283a100dd 0x47c07a40318cca 0xde33287d904ca)) (q (w 0x199401b812f0fb1 0x21b42d240378f66 0x7c4013885c8073 0x8fc2f389db000a) (w 0x187c412402790b2 0x1f4c381874f0036 0x6e04085af0786 0x1d9c23d83691405)))))))) (q (q (q (q (q (q (w 0x1bbc00c8777003a 0x24e400d873b0ed6 0x14332831110ba 0x1ecc0138859047e) (w 0x762f4801b8fae 0x140f885ed13b5 0x6401a800c804f 0x20401387710ef2)) (q (w 0x7442c8665000a 0xac3d9801b006e 0x5c031800d8fae 0x1240a9400d801a) (w 0xf9c0bf401b8cca 0x9e2f5800c803b 0x15cc34c82790a59 0x102c45a84110286))) (q (q (w 0x188c43a84dd0086 0x154c019861f0d06 0xb2c01086f88077 0x1404086651006) (w 0x6400a87668043 0xea00ac6650f66 0x6642e89390b5e 0x6438280210df5)) (q (w 0x27bc2f7851313b6 0x9c3d98005001a 0x17c40064019806e 0x22438540198032) (w 0x1dcc00a8769006a 0x20843bb87790ee2 0x1401b80270032 0x1f5c332800d0bde)))) (q (q (q (w 0x5c031800d8fb2 0x332006c02b001a 0x8e40d8812f0216 0x563d9866504ca) (w 0x47c4a540178fb2 0x663328265025e 0x1c01e80c707d9 0x4bc08f82c50062)) (q (w 0x1352003c66504ca 0x860898399078e 0x24b400389ed1271 0x1f5c3d9885d13b6) (w 0x1e3ec8017000a 0x47c037802107c5 0x1c00287b3025e 0x1f5c3ec866504ca))) (q (q (w 0x5c01787d8800f 0x32003c0070cca 0xac003401781d2 0x21640f889da800f) (w 0xe43b94021800a 0x843af87690eee 0x9e2f38021800a 0x15fc25285510169)) (q (w 0x188436183c102a6 0x22da017c61f0d06 0x12dc19f8529029e 0xbc08b80d512d2) (w 0x187c30d864d0d06 0x1d3c3e989390c42 0xcc20282730082 0x20408e84070812))))) (q (q (q (q (w 0x1442c885d0786 0x199411c8021004e 0x86332804d0f66 0xa40168445003d) (w 0x19b4341849107fe 0x1884311861f10ca 0xf2c01987d30956 0x3407c80050102)) (q (w 0x24b449c85af08be 0x9c010885d13de 0x1ca200fc7b3000e 0x5cc03380dd01de) (w 0x1b6408b81c502ea 0x1441083a90cf2 0x199400084ab001a 0xcfc38587b30ece))) (q (q (w 0x1d9c25585bb0656 0x1da43b887770ef2 0x9c010801f0ebe 0x7e01587d7000e) (w 0xfe417540218bd2 0x6c06781e0804f 0x199400880ef002e 0x7c00387b3001a)) (q (w 0x2042fb40178042 0x9f44f7892d1272 0x17b427a89db080a 0x84003800503a2) (w 0x34243800110b2 0x6e3328017003e 0x25a401a85ed004d 0x27bc49689390632)))) (q (q (q (w 0x1c002801b0972 0x216400b8021003e 0xac3eb87d90f66 0x5e2f580078116) (w 0x144052836d1351 0x9407180eb00ae 0x33c1de81050242 0x8e400880ef03c2)) (q (w 0x1404e8665002e 0x1ecc0068007039e 0x35c42e401b802a 0x4407781e1019e) (w 0x5c00680030472 0x1425c8015013a 0x1c2f7801b09ae 0xe3ec87b30cca))) (q (q (w 0x199402d80190f65 0x1a008c7d9002e 0x24b2008c0110bde 0x1404089390632) (w 0xc00b801113de 0x5d200ac7d712d2 0x73c00280e3012a 0x6600380db001a)) (q (w 0x36406f80ef0015 0x199400680010032 0x5c00180110f66 0xb2a000c02b002a) (w 0x217449c892d0f96 0x27bc001801713b6 0x135c00284b90022 0xac00385ef0002)))))) (q (q (q (w 0x600385f10116 0xe0c00040038012 0x1e1c68000800b 0x2004c00f0001) (w 0xe04000400b8026 0x3e1c58000801b 0x24001800b02c5 0x2e01180008013)) (q (w 0x46000800302d1 0x2e000800b0175 0xcf2009c0b30001 0x4c05d401580fe) (w 0x179c26f40138002 0x2c251884f01aa 0x3400780070002 0x11a400e4005800a))) (q (q (w 0x2c2f383350f62 0x1e7c01587a10e4e 0x52002c001000a 0x4005807700fa) (w 0x12001c0090006 0x1c9c00980030b5a 0x443ce40038002 0x22c2d680010006)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h75 h91 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z981 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3328⟩,⟨(R u39 Z320 39),Z1197,Z2250,Z3756⟩,⟨(R Z590 u11 11),Z1413,Z2539,Z3936⟩,⟨(R u75 Z751 75),(R u98 (R u65 Z1692 65) 98),Z2912,Z4058⟩⟩,⟨⟨(R u65 Z117 65),Z1038,(R Z2059 u103 103),Z3462⟩,⟨Z389,Z1222,(R (R Z2326 u111 111) u125 125),Z3806⟩,⟨Z634,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨Z790,Z1780,Z3001,Z4086⟩⟩,⟨⟨Z187,(R u18 Z1088 18),Z2112,Z3564⟩,⟨(R u1 Z426 1),(R Z1282 u91 91),Z2361,Z3873⟩,⟨Z659,Z1519,(R (R Z2724 u55 55) u61 61),Z3988⟩,⟨Z812,(R u98 Z1839 98),(R u59 Z3080 59),Z4135⟩⟩,⟨⟨Z261,(R (R Z1154 u31 31) u55 55),Z2198,Z3639⟩,⟨Z497,(R u82 Z1329 82),Z2435,Z3909⟩,⟨Z707,Z1617,Z2781,(R Z4036 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z3222,(R Z4163 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z986 18),(R u39 Z2016 39),Z3341⟩,⟨Z332,Z1201,Z2258,Z3761⟩,⟨(R u75 Z598 75),(R (R Z1442 u91 91) u124 124),(R u34 (R u18 Z2561 18) 34),Z3942⟩,⟨Z778,(R u98 Z1730 98),Z2958,Z4064⟩⟩,⟨⟨(R u65 Z127 65),Z1057,Z2064,Z3488⟩,⟨Z398,Z1226,Z2331,Z3826⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),Z2665,Z3970⟩,⟨Z794,(R Z1795 u103 103),(R u63 (R u59 Z3019 59) 63),Z4094⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1107 82),(R u34 Z2131 34),Z3596⟩,⟨(R u75 (R u65 Z443 65) 75),(R u18 Z1296 18),Z2365,Z3878⟩,⟨Z665,Z1530,(R (R Z2747 u119 119) u125 125),Z4006⟩,⟨Z816,(R u39 Z1854 39),(R Z3097 u64 64),Z4140⟩⟩,⟨⟨Z281,(R (R Z1177 u95 95) u119 119),Z2223,Z3680⟩,⟨(R u75 Z542 75),(R u59 Z1345 59),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z714,(R (R Z1631 u31 31) u64 64),Z2804,(R Z4041 u91 91)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u128 (R u127 Z3293 127) 128),(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1000 82),Z2028,Z3412⟩,⟨(R Z348 u103 103),Z1211,(R (R Z2297 u47 47) u61 61),Z3765⟩,⟨Z605,Z1455,(R u98 (R u82 Z2587 82) 98),Z3948⟩,⟨Z782,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4072⟩⟩,⟨⟨Z146,Z1065,Z2088,Z3525⟩,⟨Z402,Z1234,Z2339,Z3832⟩,⟨Z650,Z1503,Z2680,Z3975⟩,⟨Z804,(R u34 Z1813 34),(R u63 (R u59 Z3029 59) 63),Z4102⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1115 82),(R u98 Z2148 98),Z3616⟩,⟨(R u65 Z450 65),(R u18 Z1305 18),Z2374,Z3896⟩,⟨Z670,Z1535,Z2753,(R Z4014 u124 124)⟩,⟨Z821,Z1887,(R (R Z3200 u61 61) u64 64),Z4148⟩⟩,⟨⟨Z293,(R (R Z1181 u95 95) u119 119),Z2235,Z3688⟩,⟨(R u75 Z551 75),Z1395,(R u128 Z2477 128),Z3924⟩,⟨Z719,(R u128 Z1650 128),(R (R Z2881 u55 55) u64 64),(R Z4045 u91 91)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u128 (R u127 Z3300 127) 128),(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1012 82),Z2054,Z3451⟩,⟨Z379,Z1215,Z2307,Z3799⟩,⟨Z621,(R Z1472 u61 61),(R (R Z2641 u119 119) u123 123),Z3960⟩,⟨Z786,Z1746,Z2978,(R Z4077 u124 124)⟩⟩,⟨⟨Z173,Z1074,Z2102,Z3542⟩,⟨Z406,Z1259,Z2349,Z3860⟩,⟨Z654,Z1510,Z2707,Z3980⟩,⟨Z808,(R u98 Z1828 98),(R u59 Z3073 59),Z4127⟩⟩,⟨⟨(R u65 Z237 65),Z1126,(R u98 Z2157 98),Z3620⟩,⟨Z472,(R u82 Z1316 82),Z2378,(R Z3901 u91 91)⟩,⟨Z697,Z1542,Z2762,Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u103 103),(R u128 Z3216 128),(R Z4156 u124 124)⟩⟩,⟨⟨(R u39 Z307 39),Z1189,Z2241,Z3735⟩,⟨Z565,Z1406,Z2512,Z3930⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),(R u128 Z2900 128),(R Z4049 u91 91)⟩,⟨Z950,(R u98 Z1950 98),Z3319,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z982 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335⟩,⟨Z328,Z1198,Z2253,Z3758⟩,⟨(R u75 Z593 75),Z1414,(R u34 (R u18 Z2551 18) 34),(R Z3938 u124 124)⟩,⟨(R u75 Z761 75),(R u98 (R u65 Z1694 65) 98),Z2922,Z4060⟩⟩,⟨⟨(R u65 Z118 65),Z1044,(R Z2060 u103 103),Z3464⟩,⟨Z391,Z1223,(R (R Z2328 u111 111) u125 125),Z3808⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),Z2647,Z3966⟩,⟨Z791,Z1781,(R Z3012 u124 124),Z4090⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1089 18),Z2115,Z3589⟩,⟨(R u75 (R u65 Z434 65) 75),(R Z1285 u91 91),Z2362,Z3874⟩,⟨Z660,Z1527,(R (R Z2726 u55 55) u61 61),Z3992⟩,⟨Z813,(R u98 Z1841 98),(R u59 Z3081 59),Z4136⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1155 u31 31) u55 55),(R u75 Z2200 75),Z3641⟩,⟨Z498,(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3914⟩,⟨Z711,(R (R Z1628 u31 31) u64 64),Z2788,(R Z4037 u91 91)⟩,⟨(R u18 Z894 18),(R u34 Z1918 34),Z3223,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z997 82),(R u39 Z2019 39),Z3375⟩,⟨Z334,Z1202,Z2262,Z3762⟩,⟨(R u75 Z599 75),(R (R Z1443 u91 91) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3944 u91 91)⟩,⟨Z779,(R u98 Z1731 98),(R (R Z2959 u123 123) u125 125),Z4066⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1058,Z2065,Z3489⟩,⟨Z399,Z1227,Z2332,Z3829⟩,⟨Z646,Z1500,Z2670,Z3971⟩,⟨Z795,Z1799,(R u63 (R u59 Z3023 59) 63),Z4096⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1109 82),(R u34 Z2132 34),Z3613⟩,⟨(R u75 (R u65 Z446 65) 75),(R u18 Z1297 18),Z2368,Z3879⟩,⟨Z666,Z1532,(R (R Z2748 u119 119) u125 125),Z4008⟩,⟨Z817,(R u39 Z1866 39),Z3177,Z4142⟩⟩,⟨⟨Z282,(R Z1178 u119 119),Z2228,Z3682⟩,⟨(R u75 Z543 75),(R u59 Z1350 59),(R Z2461 u64 64),Z3919⟩,⟨Z715,(R Z1632 u64 64),Z2805,(R Z4042 u91 91)⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R u128 (R u127 Z3294 127) 128),(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1007 82),Z2031,Z3434⟩,⟨(R Z350 u103 103),Z1212,(R (R Z2299 u47 47) u61 61),Z3767⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),Z2594,Z3951⟩,⟨Z783,(R u98 Z1739 98),Z2965,Z4073⟩⟩,⟨⟨Z158,Z1069,Z2091,Z3536⟩,⟨Z403,Z1235,Z2341,Z3848⟩,⟨Z651,Z1504,Z2683,Z3976⟩,⟨Z805,Z1824,(R u63 (R u59 Z3031 59) 63),(R Z4122 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1119 82),(R u98 Z2151 98),Z3617⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),Z2375,Z3897⟩,⟨Z671,Z1536,Z2755,Z4016⟩,⟨Z828,Z1888,(R (R Z3201 u61 61) u64 64),(R Z4149 u124 124)⟩⟩,⟨⟨(R Z294 u66 66),Z1182,Z2236,Z3697⟩,⟨(R u75 Z556 75),Z1400,(R u128 Z2478 128),Z3925⟩,⟨Z720,(R u128 Z1652 128),(R (R Z2883 u55 55) u64 64),(R Z4046 u91 91)⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R u128 (R Z3316 u124 124) 128),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1021,Z2055,Z3452⟩,⟨Z380,Z1216,(R (R Z2323 u111 111) u125 125),Z3800⟩,⟨Z622,Z1478,(R (R Z2642 u119 119) u123 123),Z3961⟩,⟨Z787,(R u39 Z1751 39),Z2989,Z4078⟩⟩,⟨⟨Z174,(R u18 Z1077 18),Z2103,Z3543⟩,⟨(R u1 Z411 1),Z1267,Z2356,Z3861⟩,⟨Z656,Z1513,Z2710,(R Z3983 u91 91)⟩,⟨Z809,(R u98 Z1829 98),(R u59 Z3074 59),(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1129,(R u98 Z2160 98),Z3632⟩,⟨(R Z484 u2 2),(R u82 Z1319 82),Z2379,Z3902⟩,⟨Z701,Z1548,Z2767,(R Z4032 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u103 103),(R u128 Z3217 128),Z4157⟩⟩,⟨⟨Z308,Z1190,Z2242,Z3738⟩,⟨(R Z586 u11 11),Z1407,Z2525,Z3931⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u128 Z2902 128),Z4050⟩,⟨Z962,Z1955,Z3321,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z983 18),Z2011,Z3337⟩,⟨Z329,Z1199,Z2254,Z3759⟩,⟨(R u75 Z594 75),Z1432,(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2947,Z4061⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1051,(R Z2061 u103 103),Z3465⟩,⟨Z392,Z1224,Z2329,Z3809⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),Z2652,Z3967⟩,⟨Z792,Z1792,(R Z3015 u124 124),Z4092⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1095 18),(R u34 Z2119 34),Z3591⟩,⟨(R u65 Z437 65),(R Z1287 u91 91),Z2363,Z3875⟩,⟨Z663,Z1528,Z2733,Z3998⟩,⟨Z814,Z1850,Z3085,Z4137⟩⟩,⟨⟨(R Z272 u2 2),Z1158,(R u75 Z2211 75),Z3644⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R (R Z2458 u47 47) u64 64),(R Z3916 u124 124)⟩,⟨Z712,(R (R Z1629 u31 31) u64 64),Z2800,(R Z4039 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R Z3228 u125 125),(R Z4167 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z998 82),(R u39 Z2020 39),Z3395⟩,⟨Z340,Z1205,Z2267,Z3763⟩,⟨(R u75 Z600 75),(R (R Z1445 u91 91) u124 124),(R u98 (R u82 Z2583 82) 98),Z3945⟩,⟨Z780,(R u98 Z1732 98),(R (R Z2960 u123 123) u125 125),Z4069⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1063,Z2070,Z3495⟩,⟨Z400,Z1228,Z2333,Z3830⟩,⟨Z647,Z1501,Z2671,Z3972⟩,⟨Z796,(R u34 Z1802 34),(R u63 (R u59 Z3024 59) 63),(R Z4099 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1113 82),(R u34 Z2137 34),Z3614⟩,⟨(R u75 (R u65 Z447 65) 75),(R u18 Z1302 18),Z2370,Z3881⟩,⟨Z667,Z1533,(R (R Z2750 u119 119) u125 125),Z4010⟩,⟨Z818,(R u39 Z1867 39),(R (R Z3198 u61 61) u64 64),Z4144⟩⟩,⟨⟨Z287,(R (R Z1179 u95 95) u119 119),Z2229,Z3684⟩,⟨(R u75 Z545 75),(R u59 Z1356 59),(R u128 Z2473 128),Z3921⟩,⟨Z716,(R u128 Z1647 128),Z2859,(R Z4043 u91 91)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u128 (R u127 Z3298 127) 128),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1008 82),Z2052,Z3439⟩,⟨(R Z351 u103 103),Z1213,(R (R Z2300 u47 47) u61 61),Z3774⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),Z2623,Z3952⟩,⟨Z784,(R u98 Z1740 98),Z2966,Z4074⟩⟩,⟨⟨Z159,Z1071,Z2093,Z3538⟩,⟨Z404,Z1241,Z2343,Z3849⟩,⟨Z652,Z1507,(R Z2699 u124 124),Z3978⟩,⟨Z806,(R u98 Z1826 98),(R u63 (R u59 Z3036 59) 63),Z4124⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1120 82),(R u98 Z2152 98),Z3618⟩,⟨Z460,(R u18 Z1308 18),Z2376,Z3899⟩,⟨Z694,Z1538,Z2757,(R Z4017 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,(R u128 Z3214 128),(R Z4150 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),Z1184,Z2239,Z3726⟩,⟨(R (R u75 Z559 75) u91 91),Z1401,(R Z2483 u111 111),Z3927⟩,⟨Z721,(R Z1653 u95 95),(R (R Z2884 u55 55) u64 64),(R Z4047 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),Z3317,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1023,Z2056,Z3458⟩,⟨Z385,Z1217,(R Z2324 u111 111),Z3801⟩,⟨Z628,Z1481,(R Z2644 u123 123),Z3962⟩,⟨Z788,Z1756,Z2997,Z4082⟩⟩,⟨⟨Z184,(R u18 Z1081 18),Z2106,Z3546⟩,⟨(R u1 Z423 1),Z1268,Z2357,Z3866⟩,⟨Z657,Z1515,(R (R Z2721 u55 55) u61 61),(R Z3984 u91 91)⟩,⟨Z810,(R u98 Z1836 98),(R u59 Z3075 59),Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3633⟩,⟨Z486,(R u82 Z1323 82),Z2380,Z3903⟩,⟨Z703,Z1552,Z2768,(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1904 u103 103),(R u128 Z3218 128),Z4158⟩⟩,⟨⟨(R u39 Z309 39),Z1191,Z2243,Z3739⟩,⟨(R Z587 u11 11),Z1411,Z2537,Z3933⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u128 Z2903 128),Z4052⟩,⟨(R Z964 u91 91),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3325,(R Z964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z985 18),(R u39 Z2013 39),Z3339⟩,⟨Z331,Z1200,Z2256,Z3760⟩,⟨(R u75 Z595 75),Z1437,(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2948,(R Z4063 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1052,(R Z2062 u103 103),Z3467⟩,⟨Z395,Z1225,Z2330,Z3816⟩,⟨Z639,(R (R Z1497 u95 95) u125 125),Z2664,Z3968⟩,⟨Z793,(R Z1794 u103 103),(R Z3017 u124 124),Z4093⟩⟩,⟨⟨Z194,(R u82 Z1103 82),(R u34 Z2128 34),Z3595⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),Z2364,Z3877⟩,⟨Z664,Z1529,Z2736,Z4000⟩,⟨Z815,Z1852,Z3091,(R Z4139 u124 124)⟩⟩,⟨⟨Z275,Z1167,(R (R Z2217 u111 111) u123 123),Z3654⟩,⟨(R u75 Z539 75),Z1337,(R (R Z2459 u47 47) u64 64),Z3917⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),Z2801,(R Z4040 u91 91)⟩,⟨(R u82 Z901 82),(R u34 Z1924 34),(R u128 (R u127 Z3292 127) 128),(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z999 82),(R u39 Z2021 39),Z3399⟩,⟨Z343,Z1210,(R Z2275 u124 124),Z3764⟩,⟨(R u75 Z601 75),Z1447,(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨Z781,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4070⟩⟩,⟨⟨(R u65 Z130 65),Z1064,Z2077,Z3496⟩,⟨Z401,Z1230,Z2335,Z3831⟩,⟨Z648,Z1502,Z2679,Z3974⟩,⟨Z797,(R u34 Z1810 34),(R u63 (R u59 Z3025 59) 63),(R Z4100 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1114 82),(R u98 Z2145 98),Z3615⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),Z2371,Z3895⟩,⟨Z668,Z1534,(R (R Z2752 u119 119) u125 125),(R Z4013 u124 124)⟩,⟨Z820,Z1886,(R (R Z3199 u61 61) u64 64),Z4146⟩⟩,⟨⟨Z288,(R (R Z1180 u95 95) u119 119),Z2230,Z3686⟩,⟨(R u75 Z547 75),Z1394,(R u128 Z2475 128),(R Z3923 u91 91)⟩,⟨Z718,(R u128 Z1648 128),(R (R Z2880 u55 55) u64 64),(R Z4044 u91 91)⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R u128 (R u127 Z3299 127) 128),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1009 82),Z2053,Z3445⟩,⟨Z353,Z1214,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2636,(R Z3959 u124 124)⟩,⟨Z785,(R u98 (R Z1745 u66 66) 98),Z2977,Z4075⟩⟩,⟨⟨Z172,Z1072,Z2096,Z3540⟩,⟨Z405,Z1248,Z2345,Z3854⟩,⟨Z653,Z1509,Z2700,(R Z3979 u124 124)⟩,⟨Z807,(R u98 Z1827 98),(R u63 (R u59 Z3037 59) 63),Z4126⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1121 82),(R u98 Z2154 98),Z3619⟩,⟨Z471,Z1311,Z2377,Z3900⟩,⟨Z695,Z1540,Z2761,Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1899 u103 103),(R u128 Z3215 128),Z4152⟩⟩,⟨⟨Z300,Z1187,Z2240,Z3733⟩,⟨(R (R u75 Z564 75) u91 91),Z1404,Z2488,Z3929⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),(R u128 Z2896 128),(R (R Z4048 u91 91) u124 124)⟩,⟨Z917,(R u98 Z1948 98),Z3318,Z917⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1032,Z2057,Z3460⟩,⟨Z386,Z1218,(R (R Z2325 u111 111) u125 125),Z3803⟩,⟨Z631,Z1490,(R (R Z2645 u119 119) u123 123),(R Z3964 u91 91)⟩,⟨Z789,Z1770,Z2998,Z4084⟩⟩,⟨⟨Z185,(R u18 Z1087 18),Z2109,Z3553⟩,⟨(R u1 Z424 1),Z1280,Z2359,Z3868⟩,⟨Z658,Z1516,(R (R Z2722 u55 55) u61 61),Z3986⟩,⟨Z811,(R u98 Z1837 98),(R u59 Z3079 59),Z4134⟩⟩,⟨⟨Z244,(R (R Z1153 u31 31) u55 55),Z2170,Z3635⟩,⟨Z492,(R u82 Z1325 82),Z2381,Z3905⟩,⟨Z706,Z1606,Z2776,(R Z4035 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R u128 Z3219 128),(R Z4160 u124 124)⟩⟩,⟨⟨(R u39 Z310 39),Z1192,Z2247,Z3741⟩,⟨(R Z588 u11 11),Z1412,Z2538,Z3935⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R Z2908 u119 119),Z4056⟩,⟨(R Z967 u91 91),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3327,(R Z967 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
