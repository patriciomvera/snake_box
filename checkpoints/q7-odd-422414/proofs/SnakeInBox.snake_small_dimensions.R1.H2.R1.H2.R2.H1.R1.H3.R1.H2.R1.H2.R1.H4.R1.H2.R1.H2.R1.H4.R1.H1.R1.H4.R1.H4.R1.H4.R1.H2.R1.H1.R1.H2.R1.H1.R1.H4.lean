import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2074078 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 14832738445) (lf 139104664527069)) (node (node (lf 25840603750411) (lf 138552827412566) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688294) (lf 66526426882073) (lf 3342667)) (node (lf 87421443301523) (lf 1499191) (lf 1843419) (lf 9664512016)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 9298240007368016167116) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 12885737536) (lf 13355786375) (lf 13355786375)) (lf 819747502366670982) (lf 6510157841) (lf 3547567)) (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783081) (lf 136903762026649) (lf 3375457)) (node (lf 10330573015638421454856) (lf 16711606425) (lf 123709823844512) (lf 119856968712216)) (node (lf 18144022470681) (lf 680003) (lf 134706483716307) (lf 1876131))) (node (node (node (lf 900812294652559497) (lf 835651) (lf 900812294652559497) (lf 900812294652559497)) (lf 129204361732267) (lf 1744981) (lf 3178789)) (node (node (lf 3422740499) (lf 16643981414) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497287824) (lf 121510733439131) (lf 3482023)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 136904835670185) (lf 10469531676)) (node (lf 53328528744465) (lf 1026937276964864194) (lf 139104664576213) (lf 113261375242286))) (node (node (node (lf 13624500363) (lf 15369617486) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 16443416725) (lf 3506491)) (node (lf 99516339658901) (lf 8929061900174174208146) (lf 139103322218715) (lf 85771570872336)) (node (lf 8043492070650799079562) (lf 68723839311917) (lf 129207784521898) (lf 100066161770526)) (node (lf 8265006124671624773784) (lf 99739700883462732043010058) (lf 712759) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 5302214671) (lf 139104597409980)) (node (node (lf 43432789794823) (lf 14630568026) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 53332287234073) (lf 3211601)) (node (lf 100615582834823) (lf 12282388631) (lf 1794263) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 1974385) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 50033618231379) (lf 3424537)) (node (node (lf 7600842271574581174406) (lf 15705350250) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607919) (lf 136903761928345) (lf 3514795)) (node (lf 10805780629) (lf 12953395353) (lf 1876069) (lf 128653061865496)) (node (lf 18144022437905) (lf 1859779) (lf 134156727894226) (lf 16107044899))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 7852466261) (lf 3326245)) (node (node (lf 14161191059) (lf 136355146301546) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 1810525) (lf 3252619)) (node (lf 50029859659787) (lf 103366643826858) (lf 1925227) (lf 119857237147676)) (node (lf 88521357631633) (lf 1646665) (lf 9298276040563618513076) (lf 15369355310))) (node (node (node (lf 95117487743115) (lf 133054732320846) (lf 95117487743115) (lf 95117487743115)) (lf 15906250925) (lf 5973401623) (lf 3375425)) (node (lf 954862087519248530) (lf 7852236853) (lf 139103322218709) (lf 95667175669776)) (node (lf 51131384569883) (lf 106115557187757) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 352291) (lf 8043708269824413548682) (lf 1693419988130267224) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 6510207049) (lf 3187075)) (node (node (lf 96216999387275) (lf 136354072559706) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 119311441764505) (lf 3178841)) (node (lf 118209782210711) (lf 12953510069) (lf 1761439) (lf 10939990040)) (node (lf 1288047087694594070) (lf 175926223011888) (lf 132506990739632) (lf 13825761358))) (node (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 1384585) (lf 63228026183699) (lf 3490077)) (node (node (lf 6493974569610265067656) (lf 16242221170) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1558296054712647754) (lf 3457387)) (node (lf 14563877001) (lf 864791196094234776) (lf 1908965) (lf 138548666662936)) (node (lf 53328528793617) (lf 1679555) (lf 133605831098546) (lf 16643981347))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 14564368595) (lf 3408175)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 53332555816989) (lf 3187075)) (node (lf 87421711769739) (lf 102816283967642) (lf 1630362445917274154) (lf 10469818396)) (node (lf 106113677893785) (lf 13490512009) (lf 991335) (lf 133052584837166))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 14564384919) (lf 3522881)) (node (lf 30238650343447) (lf 12148170901) (lf 139103322218653) (lf 9664225296)) (node (lf 121506840682651) (lf 139100906021045) (lf 132507057873069) (lf 123155906297886)) (node (lf 1466531) (lf 761933) (lf 16712016089) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 7583948817) (lf 3326211)) (node (node (lf 96217938927759) (lf 15033221216) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 119311441666201) (lf 3473755)) (node (lf 7896026205551422750854) (lf 12953510041) (lf 6510321753) (lf 105563317338136)) (node (lf 10805829787) (lf 12953559217) (lf 1990771) (lf 14631067738))) (node (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (lf 58827831894059) (lf 133605361377491) (lf 3440927)) (node (node (lf 792721505079378056) (lf 16913309820) (lf 792721505079378056) (lf 792721505079378056)) (lf 132504104607889) (lf 14832853203) (lf 3309933)) (node (lf 17044376608779) (lf 1531963) (lf 1908841) (lf 95667980976156)) (node (lf 35736342732817) (lf 1876169) (lf 112434528969722038816768052) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 14832836821) (lf 3309875)) (node (lf 29139004497941) (lf 133602945163411) (lf 53332555767837) (lf 3416479)) (node (lf 120409073885339) (lf 68723839311931) (lf 129758144512202) (lf 136349911810076)) (node (lf 123708011454621) (lf 1663051) (lf 942167) (lf 105565330604086))) (node (node (node (lf 17043571204107) (lf 128657222615126) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417102) (lf 972895731106496662) (lf 3260741)) (node (lf 47830836371475) (lf 2007221) (lf 8265136760400524181660) (lf 119856431841296)) (node (lf 121508719763613) (lf 106115557138589) (lf 139104396091597) (lf 131951999451166)) (node (lf 1417379) (lf 14832738507) (lf 1711436585663037500) (lf 13087752250))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 15906480269) (lf 139104664395965)) (node (node (lf 43432789794827) (lf 123159932829786) (lf 43432789794827) (lf 43432789794827)) (lf 96768768688270) (lf 66526963769429) (lf 3359055)) (node (lf 100615582834835) (lf 3691405335) (lf 1843415) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 8855504637150434525356) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 7584096273) (lf 3383707)) (node (node (lf 113811198828687) (lf 138553498501216) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 136904298930377) (lf 3408225)) (node (lf 10268893333) (lf 12953493657) (lf 1859683) (lf 123155503644696)) (node (lf 18144022470673) (lf 1630403) (lf 134706483716275) (lf 835619))) (node (node (node (lf 1138699) (lf 1597542) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 5973385299) (lf 3227941)) (node (node (lf 5570453523) (lf 16912449638) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 14698569931) (lf 3539313)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 1117024664621449384) (lf 13087506460)) (node (lf 53330676293657) (lf 56630687948871) (lf 139104664576181) (lf 117659421818926))) (node (node (node (lf 1155085) (lf 13825261646) (lf 1155085) (lf 1155085)) (lf 15906218155) (lf 9003002018649834406036) (lf 3522875)) (node (lf 117108525703317) (lf 1482805) (lf 139103053766869) (lf 86871082516496)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 1941613) (lf 102265185058846)) (node (lf 8265006124671624773776) (lf 99740291233316286277107722) (lf 13798705061769037660214) (lf 119858981978166)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 1504245711217672206) (lf 139104597278908)) (node (node (lf 43433863536647) (lf 128657491050586) (lf 43433863536647) (lf 43433863536647)) (lf 35737416622125) (lf 66526963769369) (lf 3162451)) (node (lf 118209782161559) (lf 12282290327) (lf 1794255) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 62129722695729) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 138551351017536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450153) (lf 63228026200147) (lf 3244315)) (node (node (lf 7600842271574514024582) (lf 16107044965) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030849681) (lf 8265118743802991411352) (lf 3539297)) (node (lf 10268876937) (lf 16711688361) (lf 893029) (lf 131951596797976)) (node (lf 35736342749209) (lf 696397) (lf 134156727894194) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 16107724912) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 5973385237) (lf 3162407)) (node (node (lf 10403111059) (lf 138554169589866) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 53332555817045) (lf 3342711)) (node (lf 50031738740763) (lf 103366643826842) (lf 59930564976683) (lf 123155772080156)) (node (lf 88521357598865) (lf 729161) (lf 9150688575524852891828) (lf 11677777966))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 5839151127) (lf 3408193)) (node (lf 1237015) (lf 7852171285) (lf 123709890928797) (lf 100065222246416)) (node (lf 85837127537679366701088780) (lf 106115557187741) (lf 110016824881924623227781164) (lf 113260301500446)) (node (lf 417827) (lf 8634058124478159274122) (lf 136905641238745) (lf 12214648886)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 88859811120682653817520134) (lf 7583948873) (lf 3227907)) (node (node (lf 113809185431691) (lf 138553095848026) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 136904298930391) (lf 3277145)) (node (lf 118209782145159) (lf 12282405017) (lf 1695903) (lf 95667712540696)) (node (lf 1288047087694594062) (lf 175926223011872) (lf 16175169712) (lf 14362001443))) (node (node (node (lf 110512261111943) (lf 14362894422) (lf 110512261111943) (lf 110512261111943)) (lf 1908905) (lf 102158438002440724053245970) (lf 3522845)) (node (node (lf 720655664502898824) (lf 16643981413) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751733905) (lf 1558296054712647706) (lf 3506539)) (node (lf 7969714099905612644488) (lf 1116998272919437480) (lf 1941733) (lf 86871887822876)) (node (lf 53330676293663) (lf 1745091) (lf 2007157) (lf 16644333688))) (node (node (node (lf 11476770955) (lf 16644595832) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 14832804051) (lf 3457327)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 133602810945683) (lf 68725718605909) (lf 3219847)) (node (lf 102815008792731) (lf 1548349) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 123705863938201) (lf 15638143177) (lf 991319) (lf 136351119769646))) (node (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433647) (lf 14430134471) (lf 3547567)) (node (lf 47830836387863) (lf 16443154611) (lf 139103053717661) (lf 13087408144)) (node (lf 121506572230805) (lf 103916399599773) (lf 139104127639757) (lf 15369224222)) (node (lf 1859747) (lf 893005) (lf 136905574121688) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 7584096333) (lf 3350935)) (node (node (lf 113811198713999) (lf 128657893703776) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 136903762043033) (lf 3490139)) (node (lf 1253401) (lf 16711688375) (lf 1585320401323098144) (lf 13087473688)) (node (lf 10805829775) (lf 106115489988768) (lf 7852679251) (lf 15033172003))) (node (node (node (lf 110512261243017) (lf 15033983072) (lf 110512261243017) (lf 110512261243017)) (lf 90068884478223274941366282) (lf 133605092909203) (lf 3473695)) (node (node (lf 792721505079361672) (lf 15704342630) (lf 792721505079361672) (lf 792721505079361672)) (lf 7084346957107568115856) (lf 14832853195) (lf 3342701)) (node (lf 32437673631771) (lf 33539064422427) (lf 136905372803273) (lf 100066027552796)) (node (lf 53328528777233) (lf 1745101) (lf 139104933028083) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 7315234829) (lf 16443449557) (lf 3326259)) (node (lf 46731190542357) (lf 133603213598867) (lf 68725987057741) (lf 3539325)) (node (lf 102815008776339) (lf 68723570860061) (lf 129758144512170) (lf 138548935098396)) (node (lf 106113677861009) (lf 50033081294923) (lf 942135) (lf 12214362166))) (node (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 1777753) (lf 3293509)) (node (lf 30238650327047) (lf 12685058197) (lf 9298167940976811344028) (lf 123154966773776)) (node (lf 121506572181645) (lf 139101174472885) (lf 139104396091565) (lf 133051511095326)) (node (lf 1482915) (lf 15906480331) (lf 1711436585662906428) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 12483084346) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 1062970472097464460) (lf 139104127525053)) (node (node (lf 43433863536651) (lf 14630559834) (lf 43433863536651) (lf 43433863536651)) (lf 96768768655502) (lf 53332287332377) (lf 3457359)) (node (lf 87421443301511) (lf 3691307031) (lf 1843407) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 9298226494919463764140) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 1384615) (lf 12396716463577138528272) (lf 3244301)) (node (node (lf 7600770206283894702214) (lf 835685) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 123709622395033) (lf 3440993)) (node (lf 88520954929289) (lf 16711688373) (lf 1053967672365564066) (lf 15369175064)) (node (lf 35736342749213) (lf 1663171) (lf 134706483585203) (lf 1335398))) (node (node (node (lf 1006739467) (lf 15704342595) (lf 1006739467) (lf 1006739467)) (lf 129205167038635) (lf 7852433491) (lf 3260709)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 14698569883) (lf 3309941)) (node (lf 50029859659795) (lf 103916399648939) (lf 1080992018976014504) (lf 113260167282716)) (node (lf 53330676293649) (lf 118210990497927) (lf 139104933028053) (lf 119858445107246))) (node (node (node (lf 9887797121270329483274) (lf 128656685744206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12685025453) (lf 1761367) (lf 3277117)) (node (lf 810733705035423890) (lf 7852171315) (lf 139103053766861) (lf 9663963152)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 68727060930667) (lf 105563719991326)) (node (lf 8265006124671624741008) (lf 129207314800843) (lf 2039929) (lf 123157516910646)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 56628003282983) (lf 13893197967) (lf 139104060407996)) (node (node (lf 43433863667727) (lf 131956025983066) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 103972048106303450790821912) (lf 3277139)) (node (lf 118209782145171) (lf 100617327796375) (lf 1794207) (lf 85772107743256)) (node (lf 1302559) (lf 9298023808193998979228) (lf 1657386792527921200) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 63228026216531) (lf 3375389)) (node (node (lf 79724190736521) (lf 16108003440) (lf 79724190736521) (lf 79724190736521)) (lf 106114751766673) (lf 9150593986187708924056) (lf 3359083)) (node (lf 14563877013) (lf 16711688345) (lf 958565) (lf 133051108442136)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 134156727763122) (lf 16241279011))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 6241820693) (lf 3309867)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 53332555817037) (lf 3424633)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 1630362445917470794) (lf 10469810204)) (node (lf 106113677910161) (lf 598025) (lf 9298276040562678857908) (lf 128654538260526))) (node (node (node (lf 95118293082253) (lf 138552290541646) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 14564384979) (lf 3473729)) (node (lf 17044108140563) (lf 1482931) (lf 139103322218701) (lf 102264245534736)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 139104396091627) (lf 117658348077086)) (node (lf 1368227) (lf 1679437) (lf 16712114409) (lf 128655075131446)))) (node (node (node (node (lf 873787397950750854) (lf 113262583201856) (lf 873787397950750854) (lf 873787397950750854)) (lf 100617059377319) (lf 7584096335) (lf 3260675)) (node (node (lf 96216999387271) (lf 15033213024) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 123709622509721) (lf 3359067)) (node (lf 6715326495144419672198) (lf 16711606453) (lf 1008926177661403294) (lf 100065759117336)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 16175136944) (lf 14362632278))) (node (node (node (lf 92919001391241) (lf 14630469699) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 133605092925651) (lf 3359007)) (node (node (lf 792713258540826760) (lf 16644874360) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607913) (lf 1558296054712582170) (lf 3539307)) (node (lf 1269787) (lf 1116992775226982552) (lf 2007269) (lf 10469269532)) (node (lf 35736342732825) (lf 1679561) (lf 68727597867093) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 16443416787) (lf 3506479)) (node (node (lf 14161436819) (lf 138554706460786) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 68725718605853) (lf 3375485)) (node (lf 102814874558611) (lf 35738222026805) (lf 130307900334251) (lf 131951865233436)) (node (lf 106113677893777) (lf 15638012041) (lf 991287) (lf 138550143057966))) (node (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189349391) (lf 14430134423) (lf 3178821)) (node (lf 47832447000599) (lf 1548469) (lf 139103053652125) (lf 113259361976336)) (node (lf 121506572230797) (lf 139100906021037) (lf 139104127639725) (lf 10604036126)) (node (lf 434221) (lf 630797) (lf 2072701) (lf 138550679928886)))) (node (node (node (node (lf 9597689991) (lf 12885729344) (lf 9597689991) (lf 9597689991)) (lf 819750800968704162) (lf 6510190609) (lf 3482023)) (node (node (lf 96217938911371) (lf 131956428636256) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 136904298930389) (lf 3539291)) (node (lf 48929945346069) (lf 12282306713) (lf 15101305049) (lf 113259898847256)) (node (lf 720663361889681550) (lf 581699) (lf 64329148424243) (lf 15033720928))) (node (node (node (lf 900812294115631238) (lf 1876035) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 133605361344659) (lf 3490079)) (node (node (lf 1543675923) (lf 16107044966) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320616) (lf 14832853147) (lf 3285391)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 136905372803241) (lf 102265050841116)) (node (lf 53330676293661) (lf 1876173) (lf 136905641320661) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 16443482325) (lf 3359035)) (node (lf 10182981059645284720658) (lf 6863008549520194945170) (lf 53332555702301) (lf 3383707)) (node (lf 102815008776331) (lf 35738221977629) (lf 129758144315562) (lf 10603487262)) (node (lf 123705863905425) (lf 58829979639883) (lf 843863) (lf 13087719478))) (node (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 1360112928808026126) (lf 66526963769431) (lf 3342661)) (node (lf 47830836371463) (lf 16443220149) (lf 9298167940976811278492) (lf 9664503824)) (node (lf 121508719730837) (lf 106115557073053) (lf 132507057627309) (lf 136350046027806)) (node (lf 1417385) (lf 13758980237) (lf 1711436585126035516) (lf 117660227125306))))) (node (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 1695823) (lf 139104597410012)) (node (node (lf 25840603750407) (lf 15369715802) (lf 25840603750407) (lf 25840603750407)) (lf 96218677297294) (lf 66526963769417) (lf 3490127)) (node (lf 100615985504407) (lf 12282388647) (lf 1843359) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 1728595) (lf 3178773)) (node (node (lf 7600842271574581174410) (lf 1876070) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751783057) (lf 136904298930329) (lf 3490145)) (node (lf 10268893321) (lf 16711590041) (lf 1089996469384528034) (lf 10201382936)) (node (lf 53328528793629) (lf 1728707) (lf 133605898215603) (lf 15704809578))) (node (node (node (lf 2885787659) (lf 15705071722) (lf 2885787659) (lf 2885787659)) (lf 129204227498123) (lf 5704933397) (lf 3309861)) (node (node (lf 12013707411) (lf 133056611369066) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 990912328639266970) (lf 3342709)) (node (lf 32437673615371) (lf 846779546229620890) (lf 1117020815994978472) (lf 117658213859356)) (node (lf 88521357631641) (lf 927851487757353094) (lf 139104933028021) (lf 123156980039726))) (node (node (node (lf 86321394720907) (lf 131955220676686) (lf 86321394720907) (lf 86321394720907)) (lf 11879686285) (lf 5973401683) (lf 3350935)) (node (lf 954862087250813074) (lf 4094074901) (lf 139103053766813) (lf 10939924496)) (node (lf 8043618172539877081226) (lf 106115557187765) (lf 68726792478797) (lf 10603749406)) (node (lf 319523) (lf 129207314768011) (lf 8121131097) (lf 12214640694)))) (node (node (node (node (lf 1597579) (lf 138550948364346) (lf 1597579) (lf 1597579)) (lf 56628540203047) (lf 6510207053) (lf 3162371)) (node (node (lf 87420906365067) (lf 133055537627226) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622097) (lf 136903762043093) (lf 3342675)) (node (lf 100615985488007) (lf 100617260679318) (lf 1761487) (lf 86871619387416)) (node (lf 17044242358287) (lf 1581121) (lf 16175169768) (lf 13825064995))) (node (node (node (lf 92918464454791) (lf 13826023502) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 50033618214931) (lf 3391773)) (node (node (lf 97316511015053) (lf 16241279077) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 1794139) (lf 3391851)) (node (lf 10805780617) (lf 16711491737) (lf 1876195) (lf 136349643374616)) (node (lf 35736342749201) (lf 1646787) (lf 1099011914909499570) (lf 16241680498))) (node (node (node (lf 9597722763) (lf 16241942642) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 7852433429) (lf 3359023)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 68725987057755) (lf 3449251)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1630362445917470762) (lf 15369207836)) (node (lf 88521223381137) (lf 15638012103) (lf 991347) (lf 131953073193006))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 14564384967) (lf 3506497)) (node (lf 17044108140551) (lf 12685058227) (lf 123709890863261) (lf 105562780467216)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 132507057873101) (lf 119857371365406)) (node (lf 1400995) (lf 7315497035) (lf 16712114393) (lf 131953610063926)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 6510206993) (lf 3293443)) (node (node (lf 113809185431687) (lf 15369764960) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 136903762043081) (lf 3391835)) (node (lf 7895918115861830975622) (lf 12953510057) (lf 1843297) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 175926222913568) (lf 132506990739632) (lf 14630469667))) (node (node (node (lf 110511187435657) (lf 14631329882) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 133605361361107) (lf 3408159)) (node (node (lf 792721505079378060) (lf 16912449637) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030800529) (lf 1558295504352788506) (lf 3244397)) (node (lf 17044376608787) (lf 1116998272785121432) (lf 6912794663) (lf 10940022812)) (node (lf 53328528777241) (lf 1745097) (lf 68727597867061) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 16913031292) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 14295916693) (lf 3522863)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213631667) (lf 68725987057749) (lf 3391869)) (node (lf 102814874558603) (lf 35738222026781) (lf 130307900137643) (lf 133051376877596)) (node (lf 123705863938193) (lf 1044953874296258696) (lf 942183) (lf 102266795671606))) (node (node (node (lf 1171471) (lf 14362132566) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 14430036119) (lf 3195205)) (node (lf 30238650327059) (lf 1482901) (lf 9298167940976811344076) (lf 117657408552976)) (node (lf 121508719730843) (lf 139100906021021) (lf 130307900154029) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 1711436585663037532) (lf 105565599039546)))) (node (node (node (node (lf 11208302727) (lf 15369502784) (lf 11208302727) (lf 11208302727)) (lf 783718705347707014) (lf 7584096329) (lf 3514795)) (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 123709622493337) (lf 3318163)) (node (lf 10330573015638421454868) (lf 16711606441) (lf 15101304993) (lf 117657945423896)) (node (lf 1318945) (lf 614467) (lf 7718199347) (lf 1876003))) (node (node (node (lf 900812294652502150) (lf 1876163) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218878664843) (lf 8043744303020015894674) (lf 3522847)) (node (node (lf 1812127763) (lf 16241279078) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 121510733439179) (lf 3457393)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 132506789159081) (lf 105563585773596)) (node (lf 35736342700049) (lf 1876181) (lf 136905641320629) (lf 13087653934))) (node (node (node (lf 13624369291) (lf 13825253454) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 14832803989) (lf 3391803)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 68725987057693) (lf 83572547584016)) (node (lf 120409073868939) (lf 68723839311925) (lf 1062978719843958954) (lf 10940039198)) (node (lf 8264866511433774596240) (lf 50033081278475) (lf 843831) (lf 113261912113206))) (node (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510351) (lf 53332287348761) (lf 3162443)) (node (lf 47832447049751) (lf 16443154581) (lf 9298154428528259072156) (lf 15369109520)) (node (lf 121508719730829) (lf 139101174472877) (lf 139104127393965) (lf 138549069316126)) (node (lf 1482921) (lf 15906611405) (lf 14020088509751603462204) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x236614982990f79 0x236437482910ddd 0x236e20a886a91b3 0x18d246ec8cf1142) (w 0x238633488df8dba 0x122c39348e38322 0x239e36e866891cb 0x1caa474c8e10729)) (q (w 0x23ae467889d0916 0x19c2476c14b0321 0x23be1cb86718c42 0x239646088e51131) (w 0x18f41cb861f0cdd 0x23ce09a834a91e3 0xf02366c6cf0d99 0x1b7432744998932))) (q (q (w 0x23de46f86a091eb 0x1c0232ec6dd0cb9 0x191a47cc8bd0846 0xeb40fb867b0d3e) (w 0x23f6112830e91f7 0x156247fc8e70c9d 0xf02480c3a50752 0x188431f4405880a)) (q (w 0x240e12582868c7f 0x9e409a82370699 0x188c31a864f0326 0x241e2118708920b) (w 0x1d52484c291072d 0x18ea485c88d09a2 0xc3a486c6530d82 0x174c43b490f8416)))) (q (q (q (w 0x177443f49118ba2 0x64a489c9111182 0x245e0d989158296 0x24662e985e10fe5) (w 0x246443f85d50fc1 0x17442ea87ea9233 0x1fcc2ef88c09237 0x8e413c491d9236)) (q (w 0x6cc0d786fa923f 0x7c416d80149243 0x24962e888889247 0xfa493c2f90b99) (w 0x16c2ae4929803e 0x24340c9492b8506 0x64c1a988f2925b 0x1874334863b0726))) (q (q (w 0x193e32786530c46 0x24be0d680f10329 0x1822498c2ed05b9 0x19a2499c25f04c6) (w 0xe4c19e89358cba 0x24e60d98359126f 0x24ee0e881d31035 0x16b249ec56d0b1d)) (q (w 0x15b42ac493f8b76 0xe5447081949283 0x1b5c36c86a29287 0x20cc3ca8014928b) (w 0x188e31186d4928f 0x19bc353c6a90d4d 0x1a1636086849293 0x18d2343c6a90d0d))))) (q (q (q (q (w 0x1b6433546238c46 0x1b7434a46358dae 0x19824a6c6a11297 0x1b6432f494f8c3e) (w 0x1a6a4a9c63712a3 0x1e6400a494f929e 0x252c36a4799906e 0x1edc42b801492ab)) (q (w 0x204c3c5801492af 0x1e7441d80148f17 0x1fe43c380148f3b 0x13b427483c08f0f) (w 0x1834134839a92b3 0x124424c495b86fe 0x194e30e86528933 0x18224aec66d04f6))) (q (q (w 0x2c0b1495f870e 0x1e8400a416382ca 0x1e86162833e82cb 0x258629985350c0d) (w 0x258e44085d311ad 0x259643585d50fbd 0x1db24b3c0cb0231 0x25ae3b089698bc2)) (q (w 0x1e163ee87850029 0xe6a32bc6210cad 0x25be1bf896d8536 0x1b5a272c4e50781) (w 0x187c31e46d78db2 0x21c42e988a08c3f 0x21d43ca82088c7b 0x25c633a83ac8f2b)))) (q (q (q (w 0x25ce29985350c11 0x1ede45c87b70411 0x25d63fe85d31019 0x25de3b685d30ef9) (w 0x25e63b085d50ef9 0x186e0fb861b0c91 0x54324c057050d 0xd341a480d1060e)) (q (w 0x14d42d5497b847a 0xd224bfc52f12fb 0xe524c0c34b00ba 0x92c14049839292) (w 0x261e125855c930b 0x262641485cf104d 0x262e3ec85d51051 0x26363f285d51141))) (q (q (w 0x16aa4c7c5d9104d 0x25741ca49918b76 0x1a0e36e868292bb 0x1b6434b49938d42) (w 0x265e2dd85f2932b 0xe6a342c6850c75 0x5f40744999855e 0x21d20bec2fb08be)) (q (w 0x1d6a4cdc8b50ba6 0x1d424cec35906ae 0x6524cfc80506ae 0x19241a649a191e2) (w 0x1efc00a46498492 0x5cc07449a38f02 0x524d2c0c508be 0x3a23c8c82f0f22)))))) (q (q (q (q (q (w 0x4f444142f185e2 0x14d42d449a78e96 0x7b410f49a98a5e 0x17742eb887c843f) (w 0xd9c16583489357 0x26be1e98594935b 0x220a4d8c61d0d7d 0x26ce3a588a309aa)) (q (w 0x26d612f826d0ab9 0xd02356c6dd0d59 0x26de1ad86dd8472 0x26e60fe82030669) (w 0x2c24ddc28f072d 0x164a4dec05300b2 0x8cc2ca49bf8ac6 0x7f410183329383))) (q (q (w 0x271611582ba9387 0xe2a4e3c6350725 0x14cc2c2438b85ea 0xbb417a834a9393) (w 0x273633483929397 0x273e1c98935067d 0x19044e8c6d10c1d 0x164a4e9c1f70002)) (q (w 0x23fc1ca49d58512 0x183c00049d784f2 0x97412a460f8c22 0x197c36c86508c23) (w 0x24d649a83408cbf 0x198a10ec1ed0439 0x14bc29346218c42 0x197436a452783e6)))) (q (q (q (w 0x17402f85608cc7 0x16402d856093b3 0x277621186f493b7 0x156a4efc42310cd) (w 0x187433649e18ada 0x278e22e84f88c3b 0x181a30ec61d0d7d 0x138c27246bf8ada)) (q (w 0x21744ee886689c7 0x279636086b089cb 0x279e12f82650505 0x182a4f4c2230505) (w 0x8e42a849eb86f6 0x1abe36c86ae93db 0x1a2a4f7c45d0c19 0x19fa345c6750da2))) (q (q (w 0xeb41f086750da2 0x19fe1b6860a87c3 0x1c124f8c5951049 0xa444f9c7cf051e) (w 0x23644f949f584e6 0x27de2b285fc93e7 0x87a4fcc4191049 0x11641e049fb844a)) (q (w 0x209420c86ee93fb 0x164c117854693ff 0x9941c34a018b1e 0x128e25183c09407) (w 0xf02502c1fd066d 0x7f415f4a0788a6 0xbb419842bf8582 0x17cc11985448583))))) (q (q (q (q (w 0x28264fd830e8a8b 0x1c4638d87110029 0x19d2505c2f50735 0x19d61d6800113a2) (w 0x274630182fd0b99 0x13fe1b6836b09fd 0x28361cd822b0669 0xd32507c2d706a1)) (q (w 0x116c3034a1186d2 0x2856310833e9427 0xf02292c52f0a49 0x146a01cc2010072) (w 0xeec27e49839306 0xb5c18744fb89f6 0x285e22e85a889fb 0x28662a084970be5))) (q (q (w 0x2d250dc2330be5 0xa9c1414a1d8802 0x288647b851a943f 0x3cc0c84a238322) (w 0x289e16b85b0944b 0x64a514c6d90c6d 0xf7c33a4a2b92a6 0xd8c4e64a2d87b6)) (q (w 0x9b43034a2f834a 0x28ce1b183929463 0x28d617985a50b95 0x15322c2c3ff0b09) (w 0xf4401f454d8aca 0xd643fa43d18042 0x1a5e5148696946f 0x28a60a584b511da)))) (q (q (q (w 0x10a621784290ce9 0x10be252849f0781 0x12d224fc49d0945 0x1612251c3dd027a) (w 0x12962ca858f04d2 0x1ac635886c10d31 0x1b0617982fd0691 0xfa51cc13b0321)) (q (w 0x28ee05d80b7003a 0xa1a51ec4cf0969 0x253428d49e993d2 0x16aa51fc4b3129b) (w 0x10543e34a4185ae 0x23c0e5819c9487 0x291620b86e8811f 0x151417685710411))) (q (q (w 0x16f424785ad1436 0x292620a87ce948f 0x292e3e985d10f95 0x1f0a526c48b0a35) (w 0x17443e94a4f8bba 0x294e351851a94a3 0x1f243c08a47149d 0x19f41d64a478f96)) (q (w 0x1f2c5238a508cfb 0xe4c31a85fc948f 0x642528c3590386 0x19c45194a5591ee) (w 0x10543e04a578d56 0x1f0c2ee87ca94b3 0x290e52187c094b7 0x1eea52ec35b067d))))))) (q (q (q (q (q (q (w 0x143c5274a5f8692 0x1f2c3e78a5914c3 0x1efc52383c10ade 0x140c5274a478f92) (w 0x1f2c52387c714b3 0xd4c1ac8a5e948f 0xf0421a8a4e94bf 0xc7c1044a4f8ade)) (q (w 0xf042a285770b7e 0x1f4c3dc843508da 0x17742e885df0f86 0x291c3df87c90f02) (w 0x1f243df8a4f0f96 0x16aa3e9c7cb148e 0x181a523c5bf059a 0x52c1a14a4f8b76))) (q (q (w 0x140c2878a4294c7 0x16b2521ca5b0f9e 0x12d2532c5bf059a 0x19ec1d64a678296) (w 0x16c417985cc8cf7 0x29843e54a698b52 0x8241588a4494c3 0x1e042c785930a7a)) (q (w 0x177c3dc8a650f92 0x1f043e98a430f96 0xbb42d6478194c2 0x29643c087c6948b) (w 0x1f243e98a010f96 0x9742c947819486 0x1a2e34583ac9487 0x157234dc6a90d35)))) (q (q (q (w 0x239c34a4a439486 0x295c28d46958726 0x156403083e891cf 0x13a43034a578ab6) (w 0x133c30387d494d7 0xb1419e4a6d8992 0x29c64ac860694df 0x29ce1a2825f04a1)) (q (w 0x64a53ac6630bf5 0x3ac4874a7780fa 0x149e1d48526921f 0xbc2494c2271251) (w 0x7cc29242f1818e 0xb860f882e08a4b 0x172a21fc3a7087d 0x7c416f45cb8a6a))) (q (q (w 0x9460f7825085bf 0x94a12ac1ef04a9 0xe941f4425383de 0x8860f6822087d3) (w 0x17221e3c3a3078d 0x7c416e45c98a6a 0x249e29a892685bb 0x160a2e6c5350b99)) (q (w 0xe941f545838a66 0x150e298854287d7 0x16022c3c5330b0d 0x14c42a345818a66) (w 0x24c60f889308a8f 0x18424f9c38f13e5 0x14d451a461183de 0x274622e89d0946b))))) (q (q (q (q (w 0x8ea539c1f114e5 0xe7c1f1423b83d2 0x16e629685b887c7 0x15aa0f5c1eb0591) (w 0x14ac2b442c98a56 0x10ce1d084328a57 0x28b2109c1e70425 0xe842144569873e)) (q (w 0x15ae0fc897a8853 0x230bc6170001 0x184c00046198c32 0x630a80008c27) (w 0x7da30ac64103ed 0x19140fb46418c86 0x7de32381f68c87 0xeb2322c6770759))) (q (q (w 0x1b2c2f143ad8cf2 0x18be36c862e8bc7 0x18c2314c6cf0c51 0x19cc31946318d52) (w 0x191e368864a8c67 0x184a322c6d30c89 0x1b2432046138d92 0x635e80008c83)) (q (w 0xeb2321c6bd0c85 0x1a7c30b43ad8d7a 0x192e34f867a8c2f 0x186232dc6670cb5) (w 0x7b400a46198cce 0x7ee0fd801483db 0x520f9c1f30029 0x7c400a41ef83de)))) (q (q (q (w 0x7e60fc801483e3 0x52333c75f0029 0x1ebc00a46738f4a 0x19e63d580148cef) (w 0x5233dc7370029 0x1e9c00a469f8f66 0x5637380148d53 0x822003c0070411)) (q (w 0x44104400d801a 0x8263c682088023 0x14920b2c83f02c9 0x115451a46bd8752) (w 0x1b2e29a89d08d93 0x8220f9c3a903e5 0x1da43334209907e 0x19ce42186728ccf))) (q (q (w 0x19e233bc84f0ced 0x1d0c33d46799096 0x1a7e429869e8cf7 0x52354c8470d51) (w 0x151c2ca40158de6 0x28044e4826903fa 0x1b3e0a08a5c8a8f 0x87a368c3091261)) (q (w 0x1c0f846d3803e 0x52c51246d9801a 0x1bce1ab83928dcf 0x164a39bc1410e71) (w 0x17b42cb475f87fe 0x1e9602e82528f1b 0x1e9e00280cf1411 0x1eae1a5805d02c1)))))) (q (q (q (q (q (w 0xd441a5825f04a5 0x1ece00580d30f5f 0x17fa41fc33b0aa1 0x1b5c1a084b50a96) (w 0x64a2ffc951132a 0x114c50b497b8d2e 0x16ac22a85b093a3 0x102c342819288ab)) (q (w 0x285e52c87ca8d0b 0x163c2ca82691391 0x182c1368582945b 0x3f407c8618946b) (w 0xd8430d40f9832a 0x10a607e842886c3 0x5042fe89550969 0xe6a52cc35b09aa))) (q (q (w 0x35421f4a5d86fa 0x29ee2e685ac94f3 0xd0253ec5230b61 0x1c4d14a2b9456) (w 0x16b24d1c00d0022 0x2a061628a7f884e 0x29f2360c2370d81 0x15a253ec2c5084e)) (q (w 0x19c41c944318862 0x188e31185f69507 0x17f2542c6970965 0x175c3e54a87937e) (w 0x23841c94a898fa2 0x164a546c1911517 0x940f64a8f8ae2 0x14ac32586b89523)))) (q (q (q (w 0x289212cc2590d73 0xda41cd4a938352 0x18fc5494a95855e 0x166c53a86ce952f) (w 0x64253ac4d50b3e 0x28d43034a99826a 0x13542594a358b8a 0x3543d34a9b827a)) (q (w 0x2a7617e860c8f4f 0x260a4d1c7c91345 0x1a2c2194a9f837a 0x2a861ee84b08d17) (w 0x2a8e27984f50781 0xe4a509c4591425 0x1adc2954aa58386 0x4d421384b28a57))) (q (q (w 0x2a9e15c839a8d6f 0x1ef437487390702 0x67c0e181c1036e 0x2aae1e7858e9553) (w 0x16a2556c2b90b29 0x16aa557c5c1086a 0x7541cd4ab18b86 0x17ec4a2851a9567)) (q (w 0xe4c4a4851a928b 0x2ade31f8190956b 0x2a7a55cc36d0699 0xf4c49e4a9f86ae) (w 0x2aee2d0860887a7 0x295a55ec1570699 0x3543d94abb9576 0x2afe122834c8f67))))) (q (q (q (q (w 0x149c52b4ac186d2 0x2a140c84a578ada 0x2b0e29d893c950b 0xb82562c2b90b25) (w 0xf02563c30f05da 0x123c1e04ac98a76 0x12841e0448f892e 0x26d430644a18952)) (q (w 0xd641c944a98aea 0x2b361ac83949597 0x2b3e2ba83750c19 0x2b462e383710c15) (w 0x2b4e1a680d105bd 0x8ac2ca4ad58692 0x2b6616a830e95af 0x2b6e1b782cb0695))) (q (q (w 0x15d456ec3850c19 0x2b8612e82ba95bf 0x2b8e1c183851345 0x260a215c42b0861) (w 0x11b43c0443186b2 0x1f2c2ee87c3092e 0x1ba2572ca891496 0x268c20b85930562)) (q (w 0xc5420a87cf0a7a 0x1f4c29d8a488dd3 0x1f2c2ef87b90dd2 0x17ea3e9ca4b1512) (w 0x9141a449c7938e 0xd643dd8a4985ae 0x1c4c0e189c706a6 0xc7c19087bd1346)))) (q (q (q (w 0x177c3e54ae78636 0x16cc2df8ae70f72 0x292c26787d30be6 0x1f4e3ea8ae51512) (w 0x1f163e2850914b5 0x28fa3e9c7c70fa6 0x70c27a87bb0e6e 0x1824536842706ea)) (q (w 0x1c4c4d187bd149e 0xc7c18d85730f02 0x123c24b849b062a 0x17742ef87c30f72) (w 0x1f243df847b0f96 0x15d437447378b76 0x286c2f983151346 0x1ee42dd87c70e6e))) (q (q (w 0x1f4c3e287cb0bbe 0x1a52374ca4b1512 0x12c43dd81c306b2 0x109c16b87378f7a) (w 0x2a242d485ab0636 0x1ee42f784cf1496 0x126c38987cb0bbe 0x1efc29283dd1496)) (q (w 0x1ba43ea8a5b0f9a 0x2b8c39c47818f8e 0x1ce626484d10c16 0x1efc292846d0b51) (w 0x296c5448a4b0b76 0x1c4a3c0c6e90f02 0xc6c21382d70e6e 0x2a242d485ab0642)))))))) (q (q (q (q (q (q (q (w 0x1ee42f684cf1496 0x1efc3e585250bbe 0x1cde3e683dd1496 0x98c3e9c25d0b2d) (w 0xd643dd82d714be 0x1c4c3de81c3138e 0xc7c190831b1346 0x1f3c3e585df0f72)) (q (w 0x17cc2d985bf082a 0x1cdc2678a4b1512 0xb5c47947378faa 0x2aa41a98a828f77) (w 0x1c4c3de86090d3a 0xc8418d85790962 0x16a43dc83c1084e 0x1f2c29285df155e))) (q (q (w 0x1efc20a87cf0a76 0x17cc3e683dd0f92 0x292c54487370b76 0x16ec50d873914b6) (w 0x292c54487810e6e 0x642374c6e90f8e 0x1ba43e2471381e2 0x1cde16b834a8dd3)) (q (w 0x1ce62df82d10b59 0x13e23c0c06d0161 0x16ec527860906ee 0x1ef62bd86088f73) (w 0x1efe2d48a790b55 0x1ba20c7c18f0965 0x98c12846e9942e 0xedc2e285448f8b)))) (q (q (q (w 0x1f262ba86088f8f 0x15c43e5c2b10b25 0x1f5651a83c08f9f 0x3e60c9813901f1) (w 0x186a50bc3b709f1 0x16e214ac295052e 0x27f214bc64b0d8a 0x112414b46c587f2)) (q (w 0x17dc20d82e985d2 0x16a220dc41f0bfa 0x28d621a89fd8b7a 0xba62fe82e90bed) (w 0xf02525c9fb09f9 0xf4e2b683d31426 0xb72509c8ef0d55 0xabc2c94a5b85de))) (q (q (w 0x12d434b819694bf 0xb4c2d64a6d8296 0x281e1fc8a0685a7 0x1ba63748a610f81) (w 0x160a3e0c2c50b55 0x248c1a54a618776 0x253e4a7834094f3 0x1822541c0f11451)) (q (w 0x32c08b4a8984d2 0x2b8e0a084b29553 0x1f7a292c24b0a49 0x133c2184ae5882e) (w 0x2b9e0a787848863 0x1baa574c23704f1 0x137c4734aeb8832 0x2bb620b86ea91cf))))) (q (q (q (q (w 0x372577c2370505 0x2b9a06ec60f0c4e 0x93c1a8462782a2 0x2bc62458ab495cf) (w 0x23ea47fc8ff04f1 0x51c30c48fb8906 0xd7c1c94af38286 0xa2c146861495eb)) (q (w 0xd6449a8acc8c2b 0x5140a48616926b 0x13bc27583c095ef 0xb261f982c889d7) (w 0xe4a54fc4d1153d 0xa340fb4af986aa 0xbbc1a841f78516 0x44006878495f7))) (q (q (w 0x5641a64afd8fd2 0x2c061b7834c95ff 0x2bf2581c4d1147d 0x11442d44afd800e) (w 0x254142445b88b6 0x2c1e14f8282960b 0x182a228c451087d 0x18441434b0985de)) (q (w 0xf642054611850a 0x2c3616883489617 0x15842ad83fb07d1 0x2bf63f48afc961f) (w 0xd2a52ec2ad14b9 0xde457e4b1185b6 0x3140c54b1386fa 0xf5451d40c5830e)))) (q (q (q (w 0x88258ac0bb046a 0x16fc2d54b178452 0x3441a44b1985a2 0x9ac0394b1b869a) (w 0x1fba58ec183030a 0xca457e4aeb95d6 0x2c8609e8192963f 0x1cca591c2a90b25)) (q (w 0x198c4fb4b258376 0x164a331c35b136e 0xbbc1c649b7853e 0x3340f84b2784ca) (w 0x16a417982dc9653 0x106437d4b2b8b62 0x7bc0f68286965b 0xd5c0dc8394965f))) (q (q (w 0x15843e285589663 0x2cce4fd8ac68f8b 0x836108820d13a5 0x18244e9c3ff09f1) (w 0x14cc4af4b358c16 0x1924afc535040a 0x161a59bc6130c4a 0x945634b3984da)) (q (w 0x15fc3064b3b9666 0x16ec53587be8aff 0x2cf62dd8a4094d7 0xb7259fc53b0b1d) (w 0xfe4177855f068a 0x2d062b986070c12 0x182425f83450abd 0x12e430544bf8c0e)))))) (q (q (q (q (q (w 0x24c42618561068a 0x2d041d3848f0f7e 0x16ec2d585a901aa 0x125419844c388b6) (w 0x12fc1b687bf0f72 0x80429982dd0c12 0x2d0422d84c3040e 0x16ec2d585a901aa)) (q (w 0x15d41ba8608897f 0x24c417685310db2 0x35425f8a1b0be6 0x16ec2d585a9074e) (w 0x156c1fd8560897f 0x206c20a881487f7 0x21ec2ee88bc8987 0x227420b87048abf))) (q (q (w 0x2343714b4190ce 0x1ec37a4b4380fe 0x206a5a1cb430ed6 0x177c4314b45882a) (w 0x177c44c4b478fbe 0x105437a4b498fca 0x177c45e4b4b8846 0x10545a44b4d8fde)) (q (w 0x2d465a38b4f969a 0x1f625a9c4151049 0x2d5e4108b558bbe 0x2d345a5cb4b1659) (w 0x17743f54b59968e 0x2d761b1874a96b7 0x1bba261c4c31049 0x2d7e40d87650362)))) (q (q (q (w 0x1dac5b0c4150ee1 0x2d962ef88a696c7 0x177c3ef4b678fd2 0x2dae20a88bc96d3) (w 0x4ec3a24b6d9132 0x146a5b7c7fb0ed6 0x3c44d04b7189be 0x2dd62b8855a96e7)) (q (w 0x2dde3f185e110dd 0x2d7a5b1cb630ef1 0x2de60cf80bb1242 0x2dee3b085df0ee9) (w 0x2df63bc84150ed5 0x2dfe42c85dd10c5 0x163420a82911029 0x2e0e2ee88709703))) (q (q (w 0xd325c2c4150abd 0x2ce61fd855b1672 0x2e1e40a808d0ec9 0x22c400680070ced) (w 0xa8414d80069713 0xa8414d86d89717 0x340038786971b 0x7b41404b8f9006)) (q (w 0x824006800703de 0x1e4420a86789723 0x2e5620a88ac9727 0x2a425b0cb610ef1) (w 0x2a46141828100ae 0x1fec5cbc4170dd9 0x2e3e0088b8e9733 0x2e425cdcb1b1521))))) (q (q (q (q (w 0x2e6c1a64b918022 0x199a5cec23d1737 0x443b98007001a 0x11742e54b9f8ee6) (w 0x443c54ba18c12 0x2e8e40f8007001a 0x249a5d2c29f1521 0x20525d3c5ab08aa)) (q (w 0x2ea6377881b082e 0xd2a5d5c4170ddd 0x205a5d6c35104be 0xd221e1c8210786) (w 0x8941404baf85ea 0x2e845674bb18456 0x2b525d0c3750aea 0x114c21f4bb386ea))) (q (q (w 0x27be4f785ca976b 0x1bb440084170ff5 0xa1c1208610976f 0x2eee2bd89b69773) (w 0x2ef611e89e70699 0x17225d7c2ed175d 0x105c4ef45c993de 0x133c268875a93bf)) (q (w 0x2efe20a874493df 0x216c5e0c4151119 0x1d64245870c9787 0x22442458720978b) (w 0x2004268873c978f 0x2f2e20a87049793 0x1a5e6c21b061d 0x1be25e7c3250656)))) (q (q (q (w 0x105c3844bd1882e 0x224a5eac86b17a7 0x2f5e4f7874909be 0x1c1a5ecc41710b5) (w 0x18225edc8cd0846 0xffc2c14bdd8b76 0x2f861258b0e97bf 0x29fa5f1c24b0ac1)) (q (w 0x2cb444e4a7f8b66 0x105c37b4b2d90ba 0x1be45ec888297cb 0x2f2e5e586f497cf) (w 0x277c5e54be98df6 0x2e25e5cb2d13bf 0x26ca5f5c285044e 0x2f7c30549b397ae))) (q (q (w 0x85c5824bdf8c12 0x98c1348280842f 0x17841908760960b 0x9525f6c76d12ee) (w 0x2ec45f7c28500b2 0x2fc6115822503fa 0x2fce15882b7173d 0x2bfa5fac0370265)) (q (w 0x2a7435f4aff86ee 0xc7c5bd46bf8ada 0x2fde20b86e2953b 0x14f42ca4bf98ed6) (w 0x2ff62eb877497f7 0xc7c3b085db0ef5 0x2e7a5ffca1b0b76 0x177c3b04a9d953a))))))) (q (q (q (q (q (q (w 0x2ffc5cf8775062a 0x15e4247896897ff 0xc543b087690ee6 0x2a742e382f50c12) (w 0x26ac3ba496997fe 0x2ffe17a860a953b 0xf7425a4c018b8e 0x1db42ee87749807)) (q (w 0x301e1c1860a980b 0x197413c80490681 0x1dba024c23911ea 0xa2405a4c09899e) (w 0x303602f81669817 0x1c8a607c26d0b25 0x2282240c47d0902 0x1206240872f08fe))) (q (q (w 0x3046438848b0e3d 0xbcc2d280d505c1 0x1204608887e85c3 0x2d0620a8b408903) (w 0x16c2608c4150e55 0x1641404c138d7a 0x305e20a8778982b 0x3066213869b15c5)) (q (w 0x2e7a60dc4170ed5 0x24aa60ec37d06f2 0x3054142492b849a 0x1442018072982b) (w 0x307e0c2818b0c1a 0x30861958325173d 0x1c4a611c5d10ee9 0x12ac2f947138342)))) (q (q (q (w 0xee429a83bf0a62 0xd341248b288957 0x7143b84b298696 0x2bf2490c9210dc6) (w 0x1612612c2ad0566 0x24845af45858a66 0x1b161d286c49243 0x1b62503c3a7140d)) (q (w 0x90458346d98022 0x2f360898bcc96bf 0x29a25d0c2031741 0xe843454a699352) (w 0x1a2e1df87c68743 0x2de214bc52d052d 0xebc52b47c7831a 0x8360f3820c94af))) (q (q (w 0x29e05380030151 0x15642ad806107d1 0x1b6610486d88153 0x295a53ac35b14e9) (w 0x70c5784a57876a 0x1496004852495e3 0x160a55dc3a71575 0x200c5c74b7984c6)) (q (w 0x11542e685aa971f 0x30a62ee8804984f 0xd8c4e34c2b8ffa 0x30be353851a985b) (w 0x30c643684170e15 0x30ce37084170e89 0xa0460a826304a9 0x30de1888b90986b))))) (q (q (q (q (w 0xf7452c4c39862e 0x30f620b87009877 0xef461fc5330151 0x268a621c52f1883) (w 0x16424d1c3170622 0x164a622c5310a66 0x105c4354c47986a 0x156403082509893)) (q (w 0x86c0f64c4b8ab6 0x156c1fd8586989b 0x31460088b2e989f 0xa841048b8b001a) (w 0x4434f42a18536 0x22d434fc007001a 0x24288894698a7 0x315e1ee855298ab))) (q (q (w 0x58262cc57b0b25 0x16142c94c5b8196 0x31761ea803e8b0b 0x2e4262fc40300e9) (w 0xd2a630c36906ce 0x1e941a540cb8196 0xd9c10189ad18c7 0x1b8c60d8770935b)) (q (w 0x1ecc12181609837 0x2e9a3d9c34b0692 0x1ac42a94c6585ae 0xb5c3d985ac8d63) (w 0x319e2bd860c8f67 0x1ef2634c53f0b29 0xd22635c57b0b92 0x14bc61c4c6d84c6)))) (q (q (q (w 0x3400881f29873 0x1b62637c52f000e 0x440f64c718596 0x190e321866498e7) (w 0x2c6c1a6805f02c1 0x10e621c85a88ccb 0x31d609c81370c31 0xa0a63bc0ef0c31)) (q (w 0xdcc6384c798556 0xd2263dc351069a 0x5541a34c7d85ae 0x104c14a867c868f) (w 0x104e2e48608852b 0xda41228c7d1741 0xbd41ba8b9e98ff 0x320e260843e9903))) (q (q (w 0x2f7c2098a610b95 0xd4402b89e68b97 0x99460a4a618692 0x172c1348412990b) (w 0x313c134855a8b97 0xa4e14986e2990f 0x29fe2598a7f0bf5 0x32265d78bb118dd)) (q (w 0x322e18a831f18dd 0x1c9400680110e21 0x182a392c725000e 0x1c3544a319462) (w 0x32364548011001a 0x7ba647c23d1635 0x824648c011000e 0x324e18782f5044a)))))) (q (q (q (q (q (w 0xc5c64acc6f184d 0x143c42d4c978636 0x1c3c84c998a12 0x326e4308011001a) (w 0x1fc464ec5d70fd5 0x32862eb8888993f 0x2454651c13b0e91 0x14cc2c74ca58326)) (q (w 0xf744414ca78a62 0x52c6514ca990ba 0xc6c2ed8afc9947 0x3400880070cee) (w 0x31bc29986d91322 0x32ae19583250af6 0xd22656c3dd1451 0x177c3394caf86da))) (q (q (w 0xc94195831b15fa 0x32ce2ef8afc9963 0xc941958cb58636 0x32e61b68608996f) (w 0x32c40038cb7114d 0x32658c32b064a 0xc6c57e8cb116ca 0x229a5b2c3250656)) (q (w 0xcac5b28011196a 0x31145c84b65864a 0x7e41108c149963 0x32de2ef88be996b) (w 0x32ee07f80f10e3d 0xdfc157878d0c11 0x2e223c6ccab16ca 0x13443cc4b658b9e)))) (q (q (q (w 0x44003867b0f3a 0x1c3ce4cab801a 0x1b7a65ec00d0022 0x1ca65fc1bb036e) (w 0x1ce0c5818500a2 0x33060a0814b0e65 0x1f82661c13d0e79 0x32ee65d871501e6)) (q (w 0x33160d481ad0df5 0x331e13c890d1229 0x32f2664c00d0029 0x1c3394cbd912e) (w 0x229c665c00d0022 0x333e2e7889e999b 0x331a668c0111711 0x173c3ab4cc780f6))) (q (q (w 0x223c2e7889099a7 0x8e40d88cc699ab 0x3366046840a99af 0x2ac20e6c1cd0735) (w 0xa441ca4cdb85a2 0x337e0d5839299bb 0xcf419f804b0475 0x338620185868477)) (q (w 0x2a6a671c08d10b9 0x1ec4d04ce58d2e 0x196c3634ce7851e 0x16e617281eb0b72) (w 0x196e2ed85e110f9 0x1b1e29a85310be5 0x23664fa88d91049 0x10ba674c22b0579))))) (q (q (q (q (w 0x21d43a384ef1066 0x8b415e4495892a 0x1dd2116c0b70166 0xe6a15ec7270356) (w 0xc1c1404ceb854e 0x29a2677c34919db 0x33c61d483a70766 0x33ce193832f1935)) (q (w 0xe6a67ac2d70b59 0x80c5024cf7855a 0x33e62b68ac4940b 0x21ba4a7c94f0969) (w 0x9a405b4cfb8ba6 0x1ec0c94cfd84de 0x8e46634cff8296 0x34063388aa4998f))) (q (q (w 0x15421b0c35f06c1 0xa8c3ca4d03846e 0x135c33e4d05853a 0x112414b4d0789b6) (w 0x1f062d987c09a13 0x1db2685c2cf0695 0x120c3254d0d811a 0x135c20a83e09a1f)) (q (w 0x29821f0c4cf09b6 0x107c1f04a618492 0xe5433586d713ee 0x107e0aa894687c3) (w 0xa0a688c5df10ed 0x162c2a74d13849a 0x345626f87468b17 0x345e437814b0ed9)))) (q (q (q (w 0x64a68cc2ab17c9 0x179c55a4d1b811a 0x34443f04ab5938e 0x347e0a3860e9a3b) (w 0x14aa690c56f0b25 0x4ec3a3452b8c82 0xa9414f87948c83 0x26de2b889b69a47)) (q (w 0x1f82253c4a70a41 0x105443d465b8cb6 0x4040a7819c9a4b 0x16c422a843e8203) (w 0x349e20b8870829f 0x152e2fe854b0969 0xba2694c3cb0741 0x8dc50f4d2b8d72))) (q (q (w 0x110c1e58296943f 0x1b5c4ca8a7e9a5b 0x34be1be879494ff 0x64c1a0807715dd) (w 0xf2c227829695df 0x17f40b685fb07e6 0x2bba698c4df0a36 0x2462699c63f0c42)) (q (w 0x279c1c54d35864a 0x34be1bc8d2e8717 0x19d269bc0fb0c1d 0x2f400b8d398796) (w 0x17ec1fa8045089e 0x5b40c981910a36 0x187c35386d502de 0xcfc330865d0c62))))))))) (q (q (q (q (q (q (q (q (w 0x5e1ad813b09be 0x1bda227c2a71565 0x1e52559c8591a4e 0x2bba693c383070a) (w 0x246269dc8df0cba 0x148269ec60b0b76 0x120c33e4d3f885e 0x350e34b84a29a83)) (q (w 0x16b258bc025162d 0x941104d458972 0x237c0c94d478502 0x31a663483c09a93) (w 0xcfa6a5c4d115c5 0x28543554d4d8276 0x353e29d8594942b 0x182a6a8c25f070d))) (q (q (w 0xdfc3ca4d538b76 0x355e04689d69aab 0x164c4d783ff0781 0x347e0a18d1e9ab3) (w 0x2a3a69bc0f71a6d 0x133c2fd4d5b855e 0x357e2b685929abb 0xe426b0c5df0fc1)) (q (w 0x30bc3594d638cd2 0x35561bd8d54985f 0xedc1dd89d10fa9 0x359606a82dc8fab) (w 0x35626b3ccbb0ed9 0x1af43df4d5988b2 0x133c0a58a7e9ad3 0x6540448af29ad7)))) (q (q (q (w 0x173c43e4d6d8322 0x21f42e7887e9adf 0x52c3d08d6a9ae3 0x1b5c2a583409ae7) (w 0x19a4335865d1296 0x19ac32e8d728a97 0xfbc6964d758cd2 0x146c2fd85fd15ea)) (q (w 0x1aac36d8a670966 0x2b341448d330d3a 0x21bc267814b1aea 0x22041ac88310a16) (w 0x166448985e50ffa 0x299a1f7c8710366 0xaac2c94d2d87ba 0x105c2b186f71a67))) (q (q (w 0x1b5c20a85fd10f6 0xc7c3ca4d778cd6 0xb8c14b4d79862a 0x158c29e85f90f2a) (w 0x20c420885930b2a 0x73c38f4d7b8bca 0x35b4579818701de 0x341c37b806d04da)) (q (w 0x104420b8d7b0b26 0x13243c988731062 0x137c3a384d709b6 0x166468c8aef026a) (w 0x1b5c334865d11be 0x34943fe8d770cd6 0x1ff444083590726 0x216443881b31226))))) (q (q (q (q (w 0x10dc53243ef87de 0x14f429d83c10f2a 0x164c2ca85710ade 0x1db226bc83310ea) (w 0x252c53343ef87de 0x974134855c89b7 0x1241f0855095df 0x19a435682390aca)) (q (w 0x1261ac8291072a 0x142c4378d750725 0x6cc3fe888106b2 0x16e21f0c8710eda) (w 0x12cc2fd84450186 0x25444ca86d7067e 0x133c0a589150c6e 0x16542be8ac89a33))) (q (q (w 0x243c13e457d8b26 0xb1446f88f5032a 0xd641c989390cd2 0x243e43c82390366) (w 0x178c57785371615 0x9ec00c8af31af2 0x23d434188790326 0x250c334823911be)) (q (w 0x20c4144839513ae 0xf8442c808d0f26 0x1db40d983ef0f86 0xd6448985e50b32) (w 0x347418088711102 0x135c43745e38ffa 0xf8442c808d1a32 0x1db40d983ef0f86)))) (q (q (q (w 0xd6448985e50b32 0x347418088711102 0x23448785e30ffa 0xfbc3e183e110b2) (w 0x347443888810eda 0xf8442c8d250ffa 0x26fc52843e190e2 0xc846bc871f053e)) (q (w 0x1ff444088711a3a 0x143443784cf1226 0xfbe440887107c2 0x1ae419ec2390679) (w 0x112414b81f505ca 0x1b5c2fe85fb07e6 0x19a433583cb0cba 0x133c1ac83950862))) (q (q (w 0x19ac36b8a8683eb 0xa24218c39305cb 0x133c1f787c303ea 0x21cc418850d10de) (w 0x1ff4440835910e2 0xf842cc89130bca 0xac43ca43ef8b12 0x103c68444d7856e)) (q (w 0x146c57a85fb0822 0x70c190871e8bc7 0x3474489887107de 0x1054289885887df) (w 0xfbc43d83e110e2 0x21f42eb887687c3 0x23b21f0c3e107df 0xf8440b46b981d6)))))) (q (q (q (q (q (w 0xbe417a860887c3 0x24e618e8794921f 0x40c4a34a878626 0x24ac20683e89593) (w 0x9944f384bb07f2 0x9042ae8bdd149e 0x9042ad85270aea 0x103668e8d790aea)) (q (w 0x99457acbdd1355 0x24cc6764b0b84d2 0x2c2c4d585bb1322 0x21dc35e8d1d1af2) (w 0xf843e18913081a 0x2ac61668ab09617 0x2f746bc82651abd 0x3162676c56d1a3a))) (q (q (w 0x1564030825104ba 0x15b4676852713c2 0x34261448d5e99db 0x2642676c27319d9) (w 0x19a44d5865d14de 0x1ef46bc4a6f872a 0x34661a989ab0b76 0x1ff44c882c5126d)) (q (w 0x34643fe82391356 0x21dc67688790d7a 0x1a2c27c49379a3a 0x146c42c847b07ca) (w 0x293c1fc84c9082a 0x35e46938575136a 0x21dc2eb887d063e 0x19bc353887b1a3a)))) (q (q (q (w 0xa444388353072a 0x205c489893710f6 0x34721f2c3e11616 0x15d457a468b9af2) (w 0x244c1f288770d16 0x1af453743e587c2 0xa441a9868b90ee 0x29be3fe88790472)) (q (w 0x1f546a984e70f7d 0xd5c3a389ab0b76 0x21d443b86bd0d16 0x8e443d82911066) (w 0x21ec1f28a6f10f2 0x1ff45858913126e 0x244a1f2c3e1102e 0x70c345c71f0642))) (q (q (w 0x205c4388d1d07ca 0x24de119859087cb 0x29be28385011a2d 0x244c68e89b71af1) (w 0x1bdc6828d3a95eb 0x2b3420c8669062a 0x2c2e68e87fd06b2 0xd641448d3b1399)) (q (w 0x2bd443d8b0b0ffa 0x141c53788590eda 0x1ff444083e50a0a 0x245257ac913102e) (w 0x2a2c48a4b0b811a 0x21bc42c8ced811a 0x141c28085050eda 0x1ff4440835907ca))))) (q (q (q (q (w 0x2bd657a87c3102e 0x21ea68bc4d514fd 0xc542fc8d230aca 0x23b419f80c10b72) (w 0x197469d86d709a6 0x19a4335854b11be 0x34742f283590602 0x16641c987fd0296)) (q (w 0xfbc43c87fd06b2 0x8e40468a2a89a7 0x21bc42c84d30f86 0x14042828a6f0eda) (w 0x22041ac83e50a0e 0x21e448988170ffa 0x15ec6bc44d395ea 0x28ae35e8a6a8a97))) (q (q (w 0x28aa4f6c3dd13d9 0x21d42dd8a711586 0x28aa535c3ef1066 0x134c20683ef0a02) (w 0x35e21f7c91307ca 0x244c2698d1d0aea 0x1f543df440d87de 0x26ac2dd883310ea)) (q (w 0x152c20688770d7a 0x14042698d1d07de 0x29aa1f7c91307ca 0x242443d440d8a02) (w 0x19a440b840d0fab 0x2164046819311be 0x29bc283876d0a0a 0x134c48987fd07ca)))) (q (q (q (w 0x1f52206c3ef0f86 0x237c334840d0a96 0xfbc3e1808d0326 0x29bc3b688591226) (w 0x34743fe85070a0a 0xfbe26983e5102e 0x8e448f865f0681 0x1db40d5868a881b)) (q (w 0xfbc40b83e50a0e 0x96c59b43e59a3a 0x3b407783f7008e 0x28e40b783410bfa) (w 0x18fc31986210dae 0x4ec1ad86ab0d46 0x34bc67b8794808f 0x34741f28311062e))) (q (q (w 0xfbe1c9882a84b7 0x234a1fbc47d1891 0xb5c269c5d30bb2 0x235c26788908a97) (w 0x1f8c2858ae48cbf 0x1f0e509851a8d17 0x92455e47d5899e 0x28ae2e988909427)) (q (w 0x20a2535c5d310d5 0x174c3844a6f8ba6 0x2af620b8c9a94e3 0x1c00681ed061d) (w 0x2b0e63882090022 0xe321fbc3f70a35 0xe361a5835104be 0x536309862b0299))))))) (q (q (q (q (q (q (w 0x18ae0ca890d04f9 0xd32486c61703ed 0x2bd61368ae584c6 0x18da59bc4651225) (w 0x175c4604c4994fe 0x346647081929183 0x16dc2da804501b9 0xd8c4e3816f02da)) (q (w 0x116519866b0c5e 0x37657e853d0fdd 0x1be22dac68b0dd5 0x16de03d8b430a16) (w 0x1a2e28d84211a0d 0x28fc28d846b14a9 0x119c2348a8494ab 0x12bc2da446994aa))) (q (q (w 0x17845ad45b58bc2 0xd96321836494ab 0x190e2ee85d9117d 0x1ec4a14a8585ae) (w 0x2cdc1908a5496b7 0x15de2bb855c966f 0x348e2f085d90fe1 0x2312693c3630e89)) (q (w 0xadc5fd4d3b882a 0x2345de86e89adb 0x17643ab4d7780ee 0x15de12285769af7) (w 0x1c225adc28f16b5 0x35f61fb851b08fa 0x35f461984df1861 0x21a420b87069867)))) (q (q (q (w 0x288e09e8a229afb 0x19d26bfc5e10dd5 0x142c448441d883a 0xfde28d83f708fa) (w 0x36060bc81710695 0x2f62542ca8514a9 0x17843f74bd9899e 0x2f665ec851a9b07)) (q (w 0x361611e829d0505 0x361e468841510d9 0x1c3a608cc110e39 0x3d62328cbb01ea) (w 0x3cc6c4c08d0329 0xa8c10a82849b17 0x2e262ec8b889b1b 0x363e10a822b0509))) (q (q (w 0x3246104800d1921 0x1b626c8c5bb0f7d 0x2f726c9c327065e 0x364a4e9cd5313a6) (w 0x286c6374d938d8e 0x365e2dd89911b2b 0x3666008800d02c1 0x9142ba86650ab9)) (q (w 0x31626cdc5130a16 0x4f42344d9d8562 0x326d0c4d11b3f 0x32f26d1c98106ea) (w 0x34726d2c37506e2 0x143c6884da78a1e 0x344419087e09a23 0x1b62688c50f166e))))) (q (q (q (q (w 0x26ea6d4c2b1056e 0x15b44644dab8ce2 0x15b43814dad919e 0xc7400347058e0a) (w 0xc741898ac29b5f 0x31b61ba8c6c9b63 0x18226cdc3751b35 0x288a6d9c37105f2)) (q (w 0x26a44584a2389a2 0x120c243841c9b6b 0x1a9c0c9851b0292 0x19bc07d80f711be) (w 0x1ec4dd8ce70cd2 0x35be16b8d6e883b 0xd4c3278ae90691 0xa3c03d8d6f156a))) (q (q (w 0x2ad2574c881099e 0x73c3a38db786c6 0x133c48c8ae90dee 0x21fc40b819f1102) (w 0x143c68889189b73 0x31b417c8dae9b77 0x18343058155128e 0xb5c6c0834b1302)) (q (w 0x78c1bb85cf10fa 0x1db46dc887f10ea 0x2cdc438850b10de 0x143c28986e91a22) (w 0x18c6054daf9b76 0x19a41a9816f072a 0x237c4c080930c5e 0x40c0c889470c6e)))) (q (q (q (w 0x67c07581250212 0x73c3a3813d09a2 0x144c3b6850b10de 0x193c13e40638a1e) (w 0x13e450e8077024b 0x31f42e0823704ba 0x1ecc097820b0c1a 0x13f41ba8c6d1b36)) (q (w 0x21f416b80631b62 0x36ec6d781cf0b9e 0x21bc3b6887f1b72 0x2cdc43a8871102e) (w 0x142c28986e91a22 0xd32031c19f0a1e 0xdd41318a31097a 0x80c1318ad28b83))) (q (q (w 0x302e631834895a7 0x318e30684bd0695 0x34462dd8d45149d 0x351629e82b70b21) (w 0x156a668c8b119a1 0x2afa6d7cc6f1922 0x25a460b4abf86ea 0x2b961ba8ae49b73)) (q (w 0x9746ddc59313bd 0x1fc4eb4dbd869a 0x17142be4dbf851e 0xdd41a687bd04ba) (w 0x37061ba8c668b8b 0x94a6e1c5c5097a 0x2b9426380610aae 0x182c1a5860d0d92)))))) (q (q (q (q (q (w 0x2bfc273837702b2 0x131e20a88ce80c3 0x104a1f3c3e70ab9 0xd2c36c82d715ca) (w 0x13e44b0455792e6 0x155a364c3bd077e 0x152c1a54ae586ea 0x37162eb889895ff)) (q (w 0x18341318c7d09a5 0x25cc2ab8ac3097a 0x2b960fe8ae49b8f 0x37263ef85db10d1) (w 0x199416f85a30ac1 0x22326e5c3491636 0x1be26e6c8d1099e 0x34726e7c70b099e))) (q (q (w 0x14445594dd18a12 0x135c2c94dd383c6 0xa442be887a9bab 0x19f4220857c9baf) (w 0x104420783610012 0x1b9437e870b002a 0xe4c144828d0de2 0x81433483971376)) (q (w 0x1bc60c98bf68dcb 0x277c5d586e511be 0x2d0c09a815702aa 0x2bd46de46e58dd2) (w 0x1b961b986e50dfb 0x373a5d5cc090efd 0x1b945a34c09882e 0x23d4182827a8dcb)))) (q (q (q (w 0x26ec6738dbd8cd2 0x206c3f286fb051e 0x71c5a186e50ee2 0x374c3748063033e) (w 0x3752372cb3700c6 0x105409a887b15ea 0x28cc33488df0326 0x22043b68747011a)) (q (w 0x374e101881710b2 0x16640b682eb1a61 0x372431786d70d4e 0x28cc4e3866b0cde) (w 0x20b43a2813d06c6 0x3264436876b102a 0x102451e42eb8bca 0x1ccc51986691296))) (q (q (w 0x2e1c046877f0ede 0x1d541b188d08813 0x375602b81609a63 0x9bc58d8dd9816a) (w 0xa24698859304c6 0xe4c484839706a6 0x64c5bd4ddb8cd2 0x376e09a8ddb11be)) (q (w 0x110c1ed84111a55 0x2a6c51e84150a36 0x1b5c35085db0946 0x64c31b88df132a) (w 0x1d9440c873f0fb2 0x376c40e88111056 0x95c2f281350812 0x1124208848c947b))))) (q (q (q (q (w 0x239c30789c70d22 0x1dbc399813f06c6 0x10243bf875d0ece 0x2166bb808b010a) (w 0x24241cb89d51a61 0x2232045c6690726 0x1f2a09fc755027a 0x4fc0c9440995ea)) (q (w 0x237c20a84090ef2 0x2bd42f280850116 0x374c28482eb147a 0x2d4a042c19f0dd2) (w 0xbac51e80850812 0x67c6e985091366 0x346451940858dd2 0x1d2c28489a7011a))) (q (q (w 0x228c3b8881b10ba 0x73c0e5808510e2 0x67c08d812f0dca 0x2163748b3700c6) (w 0x22e37585df0e01 0x32441a842eb882e 0xbac5a344098db2 0x1b965a480630d23)) (q (w 0xe323aec3c708f1 0xc9c1978d990db2 0x374428a849b0d8e 0x1b940e781cb0ecf) (w 0x21659b8063010a 0x217c37a84cf0839 0x2054435882d0f1e 0x3264436876b0fbe)))) (q (q (q (w 0x1754384441d8a22 0x263420e8aed082e 0x19d220ec19f1566 0x4dc09c80fb081e) (w 0x121c46f8193032a 0x28cc47386690906 0x21fc3a3808d026f 0x21643f088810eda)) (q (w 0x20c44398793102e 0x21c07b80448907 0x19a446f81930322 0x1e3c3a2813d1466) (w 0x1f7c40a886b105a 0x11664c886d0ed6 0x1e5c41a81370e91 0x178a09bc891110a))) (q (q (w 0x237c36b86690d42 0xd8c59085db0c6e 0x175404688510eb2 0x1fca09bc08d026e) (w 0x4de09b873b1b6e 0x121e1ae840f11f5 0x104428d828b051a 0x19a4350839707de)) (q (w 0x224c3ad8b2111be 0x215445b87b511ae 0x1cca09bc08d026e 0xfbe3bf877d1b6e) (w 0x26cc022898b026e 0x72c4c684830a12 0x46c042841d039e 0x1ba459b8063033e)))))))) (q (q (q (q (q (q (q (w 0x2164828668808b 0xc9c1978dc30f29 0x145469288751066 0x1ef42a2413790b2) (w 0x142436489d3076e 0x372467983750b76 0x182220ec49b039e 0x120e2ba82451b96)) (q (w 0x364c1a4832f1921 0x350a33ac49b064e 0x2314046819309a2 0x1d543bc813f111a) (w 0x1f2e6a18b208f6b 0x10543da47e189a2 0x120c42acd9d0f6b 0xc9c28486c90cea))) (q (q (w 0x32446cc83508907 0xdd46c9832f116f 0x1b24193841d0906 0x67c09b85090936) (w 0x227220ec1cb039e 0x225c33a8d9d1212 0x269c0c988df0cd2 0x3692241c7710a12)) (q (w 0x1dc40468483065e 0x1074438881b10ba 0x10760e581cf033e 0x3502042c085072d) (w 0x104428d8c75081e 0x19bc46f86a70326 0x136433e44838cd2 0x121c28d44d989ba)))) (q (q (q (w 0xa2c14683930822 0x237c04286690d42 0x22ac467819309a2 0x212409f888d0f52) (w 0x1d62243c08d0eaa 0x1b0462944dd8baa 0x182414482b704f2 0x128c4648dad1abe)) (q (w 0x18dc31d89950ca6 0x23444884d11642 0x104426c46759b3a 0x13742ea86748d83) (w 0x2bf233ac5090dd2 0x357c30482b70b86 0x265425187ed0ada 0x2c842e786370fe2))) (q (q (w 0x1f8c39d87f309a2 0x10542438d9d0cea 0x25e43748509011a 0x2a2c59044879316) (w 0x2343ac88910ceb 0x1f8c33a873a91f7 0x25e404688fb0baa 0x142424383531316)) (q (w 0x24644b2898d0dd2 0x1b940e781cb083a 0x18c0cf86e9008a 0x10761908045966e) (w 0x121e59b80631565 0x22041b184df1569 0xd4c042467590fe 0x9ea47dc08d0dcb))))) (q (q (q (q (w 0x19a424188f50032 0x23447d83951286 0x15b46b78c0a8907 0x21ec1448593120b) (w 0x24e24c5c6e90522 0x36744c5893986e2 0x67c241829110f6 0x1d1c3c988731062)) (q (w 0x1ba40e5876d039e 0x6430c84d89317 0x9ec20880bf0272 0x19a446f88f50326) (w 0x23447d83951286 0x21fc482860c91f7 0xa4443d8d9d1272 0x19d44c584c911f6))) (q (q (w 0x73c0e587470eda 0x205c42c887f090e 0x20c4439879310e2 0x1ba40228063033e) (w 0x2ad2243c41d166e 0x21b414784cf0dca 0x21ac37a8c990ed6 0x30c2482c5111686)) (q (w 0x2d0c0428353156a 0x82c13e49398a22 0x13f432782371317 0x1c1a327c2d718fa) (w 0xd4c32789d38b9e 0x24e4147870b156a 0x1ba42888b430216 0x2f4c5fb85091812)))) (q (q (q (w 0x24163748511120a 0x228449cc5d11131 0x212482c905147b 0x2d0c37a876b051e) (w 0x2282559c6e90a22 0x42c3274b3797a6 0x21414789d28c9f 0x1ba42888b430c9e)) (q (w 0x2acc2888bf706ee 0x193c66749d386ee 0x2acc59b89d30ee2 0x1140cf890506ee) (w 0x14445a181e3083a 0x24163748063090e 0x173c0c987bb104d 0x36c23ddc6ab0c7e))) (q (q (w 0x24145d449d398da 0x18fc590490580c6 0x1d146db886c9567 0x14244d9885d10d6) (w 0x17ec2cd85e2966f 0x1b5c33486a11536 0x2c8431b88df132a 0x235c448875906c6)) (q (w 0x178e4d988511142 0xe3433481351a91 0x193c1a983130726 0x36dc4494c0985ae) (w 0xd8c6694c758e92 0x173c46a4d25956a 0x178c6048ccf1a4a 0x302628489b3011a)))))) (q (q (q (q (q (w 0x2cdc60483ef0ee1 0xfbe28485111366 0x1dc12e8a1d13c5 0x193c63e860d0c12) (w 0x274c6d8812f06ea 0x1dac2e7886905ae 0x1444374819f10d6 0x14240e786c90216)) (q (w 0xac415b8c52825f 0x233c6d685931b66 0x18dc4ca84a3082a 0x22443ac84d11642) (w 0x274e374808d1142 0x42c32783751b61 0x1b246ce8db093c7 0x1d242418291111a))) (q (q (w 0x28764428797106a 0x23344638d090905 0x10543d6884d115e 0x18dc4ca85cf0946) (w 0x28740468cd31642 0x22346e08db0943b 0x20d43a488fb0522 0x287426488850f2e)) (q (w 0x42c364808d13c6 0x13446694b378a12 0x278c0858a1d166e 0x333c28486c9011a) (w 0x1b2404689d313c6 0x21524e9c6e90a12 0x14446d883751492 0x215628486c90216)))) (q (q (q (w 0x36c4101837518d5 0x1dc442a84150ef2 0xfbc364812f13a6 0x10743748063033e) (w 0x121c08585090a22 0x4be48281cf008a 0x208c4128289151d 0x82c251841504f6)) (q (w 0x13f44ca86531b62 0x134441386370c76 0x2e1c40c85cf1642 0x2054414873f0eca) (w 0x73c097881f1036 0x1444284810b120a 0x114374841d090e 0x11a2022c19f00c6))) (q (q (w 0x29541f240638296 0xf9220ec045025f 0x1cf2243c0451852 0x1b0428d48559b3e) (w 0x1b0630f86a701f2 0x18a482c66f072d 0x1ec2db89d39b9e 0x274c37c45b7831a)) (q (w 0x28762ee88c293a7 0x107259bc5dd0e01 0x1774444441d8642 0x30a61c28c669813) (w 0x333e42d81410e89 0x1f52684c5dd1131 0xaea3eac47d051e 0x19a44dd42bb845e))))) (q (q (q (q (w 0x1c2c48a8d2591be 0x1a2a695c3591126 0x20d44498af308fa 0x224437c88850f2e) (w 0x237c35389170326 0xe5407e86690cde 0x16dc1478d2b1286 0x31d444840fd93a6)) (q (w 0x73c5eb80630b6f 0x2a7a07ec19f01fa 0x174c483468b88fa 0x1c2446f8cfe93a7) (w 0x31d61ca85d30cd2 0x174c3848cc71b59 0x31d41a989d30c1a 0x274e51580630992))) (q (q (w 0x274e4e9828f14e1 0x134463ac5d30eb1 0x274c0e78a2b00c6 0x1ba40cf848701fa) (w 0x142c20e804507ca 0x2f5207ec41d0c7a 0x107407e83e50ba6 0xd5c63a4487808a)) (q (w 0x2f560468a6a93a7 0x1d6409d8a8b0325 0x73c4e98bd50ba6 0x1ba40cf8975090e) (w 0x3f420e804507ca 0x25da07ec41d0c7a 0x3f420e84878a26 0x1bd41478a9e93a7)))) (q (q (q (w 0x14340e5874510b6 0x1dac3fd847d038e 0x72c5cb4a9f90d6 0x2fda5eaca9f0ec6) (w 0x331e3748a9f038e 0x1c24370868b0df1 0x331c0f1850d082e 0x3f44e98bd5153e)) (q (w 0x11437483e5083a 0x72e0e5897683c7 0x78e20e80fd03c6 0x78c14781cb14e1) (w 0x107402283e50dd2 0x3f620e863d01fa 0xf940e5c5dd1041 0x3f602280fd03c7))) (q (q (w 0x245a20ec50f1731 0x2d0c64c86f51a4a 0x365a345c5110a1e 0xbac34549d38db2) (w 0x35ca54fc6e90642 0x1c125eac95106b2 0x1c2c2c9856313da 0xa2414889f317aa)) (q (w 0x19a42e78707072e 0x2c2c31b88df0d5e 0x1a2c20b86f90e12 0x14240cf841d153e) (w 0x107607e80450dd2 0x2c2a345c669072d 0x217444186fb1a4a 0x1ba40cf841d1002))))))) (q (q (q (q (q (q (w 0x3f4284850f008a 0x1c162ef8804883b 0x203c6af8289072d 0x10544038809145e) (w 0x237c4ca86690946 0x2345e48b210c6e 0x27ce3fd87ff0e7a 0x19841ca82750681)) (q (w 0xfd469c42758cde 0x23b428d844b017a 0x187c353816d02de 0xd5c26882750c62) (w 0x217c64c8ccf0e8a 0x234040882d0f1e 0x2f6284850f010e 0x30c1fa859f1a51))) (q (q (w 0x5bc19f851b0886 0x1d141ab84d11a96 0x119442f8c99199e 0x1d220b7c5090a1e) (w 0x329446f86690de6 0x1d4213ac509017a 0x1bcc1fac73b0bbe 0x329419088df0cd2)) (q (w 0x112e28486e9017a 0x26544a8862f02dd 0x329446f86a10c6e 0x1cea0b7c509017a) (w 0xf6c68744dd89ba 0x167e2088a670a36 0x167c26684cb0c95 0x2be40fb459f8822)))) (q (q (q (w 0x1d3439a87590b3e 0x5bc1cb86f30e82 0x19a4350844b04ea 0x329431b88df132a) (w 0x1ba40cf89f3017a 0x3f4284850f008a 0x2a2a05ec41d039e 0x220c3a58b0b06ae)) (q (w 0x73c05e880110ba 0x114374819f083a 0x2f607e85090a1e 0x2dea0b7cbf70ee1) (w 0x1df213ac5110642 0x2f413a841d9846 0x2ea205ec0fd0a22 0x174441042758a1e))) (q (q (w 0xeb4349848d0897 0x207428d84110886 0x299c1ed84d11022 0x73c39f84d11a96) (w 0x237c4ca86a104ea 0x2e1c40c89150c6e 0x206c3fb8765102a 0x14442878509017a)) (q (w 0x11437480fd08ca 0x3492022c11b033e 0x3fc3f140bd8366 0x17746b040fd90de) (w 0x65407f87ea84eb 0x9d403d81b3017a 0x1bda05ec27510ee 0x2f637480bd1afe))))) (q (q (q (q (w 0x9d64d5864310ed 0x2f21d6cb370ded 0x1f543db40bd8642 0xc4c042837318a6) (w 0xa3c0d98a2b063a 0xddc042448d80f6 0x24640d9848d0c5f 0x1236374807b051e)) (q (w 0x21bc43f862f15d1 0x6cc147807b091a 0x1bda246c6e91232 0x142c05e848d14e2) (w 0x12361908a6a817b 0x2f428a88590b6a 0x3f467340bd831a 0x187c59040fd8366))) (q (q (w 0x6cc39d8631920a 0x1ec07e85e10d27 0x142c05e86e9051e 0x339a07ecda71afe) (w 0x216437a87df01fe 0x3f637480fd0366 0x108426c88f101f1 0x20d43a480f987ee)) (q (w 0xa3c0d988850f2e 0x31d21fbc6e900f6 0xa3c28583f70c62 0x1ba403d8dab0d56) (w 0x349459043f78366 0xc841fb886f0e8e 0x142c0d986e900f6 0x1be46d086e087ef)))) (q (q (q (w 0x6cc28583f70dee 0x1aac19080f887ef 0x1d14257828f1b56 0x1e3c42f8b430dea) (w 0xfdc28a8859105a 0x1ba40c680bd01fa 0xfcc12c40bd8366 0x324207cc5f70bf6)) (q (w 0x1b6207ec34918da 0x354c4b980fd15a6 0x2bd42c942598c1a 0xfde52a8d1c87e7) (w 0xd32210c06d0165 0xc841fb47418486 0x107e0ab841e8fab 0x1c35e83731491))) (q (q (w 0x14bc0f9831d0626 0x55c28582d7029e 0x10846d8490582aa 0x107c0168109012e) (w 0x25e48284d310ea 0x31ba210c4d31ae1 0x309c1a58373063a 0x61a482cadb05ae)) (q (w 0x241426949ab80da 0x134e04b89051ae2 0x134c1bb831d0aad 0x58204bc09715b6) (w 0x2da269c003000a 0x31f4637890584ca 0x2f5c2db49f398ca 0x16dc2348d708b6f)))))) (q (q (q (q (q (w 0x27ca234cbd70366 0x27ce049805d00a2 0x28ae1c989091a61 0x40c4fdc9fb15b1) (w 0xc4c4f98a2f82c2 0x134c09a8469063a 0x28ba4f9c18d0a16 0xc4c26982d71b46)) (q (w 0x63418e850b0d92 0x58404980b6945f 0x172c636826f05aa 0xdd46ce8a2f0826) (w 0xc741898d991b36 0x142c0c689f30d92 0x2f41fb87d5012e 0x174c6294413808a))) (q (q (w 0x1d1a517c79513e7 0x16dc09e8a7198ea 0xc4c1c682d708d2 0x1f5404b850b0366) (w 0x104c02280bd07ee 0x16de36c88b688d3 0x1b2418e831315ca 0x1f5404b841308d2)) (q (w 0x2f40c680450a16 0x123442c409787ee 0x60204bc3f7012e 0x2f61b9834d04c2) (w 0x1d02209c5b517c9 0x104c28a446986e6 0x104e0c68097080e 0x11a406f85e10f09)))) (q (q (q (w 0x15f46c1448d817a 0x214071825d0522 0x8141b980bd069a 0x178457e45b58366) (w 0x23400485b50e83 0x16d424687408b6b 0x38c12e8dd6891b 0xdcc05e834d010a)) (q (w 0x123443a88330f2a 0x2340d989cb065e 0x11448c81590dd2 0x63404b84070a2a) (w 0x56456d89f281c7 0x16d60ac8afe891b 0xc742da83730919 0x1454071832117ca))) (q (q (w 0x12360c68097080e 0x2f42dac12b0175 0x2d94629474180da 0xb5c16a82890e82) (w 0x2340d9834b010a 0x216374815915b6 0x2b6c042837313e5 0x16d2042c31d02b2)) (q (w 0x31ec03680bd04ba 0x21443a831d0f2a 0x38c56d8321091a 0x101c28a804502b2) (w 0x962042c18d012e 0x4466440e395a2 0xdd42044259800e 0x374c3b3440986e2))))) (q (q (q (q (w 0x6342098a55026e 0x1ba404b84070366 0xbcc36c4137810a 0x4de09b89188827) (w 0x28cc46b448d8642 0x237c33485d30eb2 0x16d60d981350326 0x18346e3830901f9)) (q (w 0xc74189839306a6 0x237c33485b512c2 0x6cc09a84bd0326 0xe3225ec6e9011a) (w 0x123425e83130a96 0x101c28a8085026e 0x19ba2a5c097031a 0x20f43a7847d0d82))) (q (q (w 0x314c1c985290f3e 0x155c57283530812 0x12f42a5831d0626 0x1ba404681b3091a) (w 0x63404b84070a2a 0x120a23ec137010a 0x2a1a241c1b311f6 0xa3c43d86f71b3a)) (q (w 0x21fc33a84830522 0x21cc3c987470642 0x21409b847d1062 0x2160d986e9012e) (w 0x25e001800502cd 0x13d455184a117e9 0xe1410280df018a 0x1bc0c1413780da)))) (q (q (q (w 0x120e1c289aa88fb 0x18a042c085025d 0xaec2c7412f899e 0xdc05d42bb8b26) (w 0x2161908084891b 0x3c00985dd0ce5 0x104c30544a18012 0x224409788d68827)) (q (w 0x244a25ec9750ba6 0x143c5a34085810a 0x152e19080850a53 0x6cc1cb8dbd1341) (w 0x6cc37245b5811a 0x15a42054675811a 0x8440a284490822 0x64c13d85fb0a6e))) (q (q (w 0x23d434186d70fd6 0x260c334866b11be 0x1f8c2678675072a 0x6cc2da87e70f06) (w 0x1a4a0a2c6e9011a 0x16d43f187f50c5e 0x51404685090366 0x22220a2c6e90a12)) (q (w 0x1424108c7e30bbe 0x2432317c0850ad3 0x14aa33ac8a51082 0x19f417484431542) (w 0x1a8428d840f0822 0x18dc46f89950dae 0x52469b452b899e 0x185429581950326)))))))))) (q (q (q (w 0x22ac3d4884906c2 0xa2c148808d0366 0xba2349c35f051a 0x164c2b188a51082) (w 0x1a8428d840f0822 0x1b0631b88df0dae 0x3ec0a487a30ce9 0x1b040ca819301ee)) (q (w 0x6cc2ef85db0d26 0xd7c04684cf0512 0x1f9c64e852a81ef 0x37207dc7db0f06) (w 0xf743f68595048a 0x9f432a86870816 0xc9c00c801b046e 0x64c09a8af7069a))) (q (q (w 0xd840fb80fb032a 0x1f9c3c187db0fde 0x6cc1a9835f01ee 0xa3414582910512) (w 0xdcc36c401b811a 0xc9c1a68351027e 0x9f411b82e51436 0x271c33485b311ea)) (w 0x64c18281350726 0x1b1c0d98a8b032a 0x3761488289011a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,20771215915279992755492794126762762269),(13,186341004070004542810271761218828122449633187411124255),(28,7822338328240803946633),(34,1008911881325519001),(35,480499473145944359174848778923432426545168),(36,20771479611373918284407259527203119136),(48,9335169514413695025309),(49,29319845736439718850330655),(57,544755279439118145865691332752),(66,554661822215533180574434336799),(69,12214992912),(71,5866758253904959512715),(75,981886983952621703),(83,927837191354318991),(84,8707921672962785788108),(94,6899861494274374975636),(98,8117414157133615882380),(101,846779546229465235),(110,1526528705401535060901863581211490589081306661167265341471),(113,76473745560069287322239144),(122,6715326495140123959319),(124,63140865388219903370051416335550316610),(126,626469297145776663035477639336),(128,5903674262249740066958),(146,3793251322183626716508730083762190),(151,37782510941182860168790047),(155,42041886167062300934609593370863100049),(159,8855419025868774957083),(162,4361181109372346569667348598751263),(166,1825580289944514897476308764278790),(167,8966135553199758000274),(177,981886983952629915),(178,125903880405126),(183,1008893187613909022),(190,121508719665298),(199,104575478007447634317598735),(229,12885614656),(230,869298093987979409),(241,117660630597696),(245,11289920813158069854226),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(250,11419319741546961422224856298497859665496098856992),(251,122105197422654854925770786),(252,873793445264703622),(253,873797843311214726),(260,107214464712872),(262,2089335797133173826439968242941962),(264,14631223386),(265,10847144912192706764806),(267,792729753027223687),(270,100067236446375),(271,95668787273862),(272,100066833784966),(278,594269253716565678909459382412),(285,777516413555760094553181634604),(296,837765199746654346),(297,1053937981860438154),(298,1053944578930204810),(300,8412526040113757683728),(301,7896044221049846505558),(314,1982678),(329,5829819707764255350814),(330,18777373889420107560892317077718048802),(331,297140974714950986839901093940),(336,8412584591307564245134),(349,8892393598604857933968),(350,711652310853885985),(351,1080969475564880016),(352,864791196027125912),(356,1639378441600868396),(361,1099011913835520147),(366,837769598330101906),(367,1089971177462849682),(368,134704335896755),(372,517249969341432039186687935647780430217282),(373,100065222598735),(376,116560246309013),(414,11585037196439035723823),(419,6936818042713054355603),(432,123617277192009961460531234),(434,2515266397298923014271456770277404),(453,9298010295745513750670),(454,76169411027718040785748122),(464,282280555275775397087943393298),(470,14362476560),(481,963875878675734592),(483,113263121064070),(488,109412682498185),(489,76473450479740094625972418),(496,9298167937126775603286),(497,12175328519691929477130),(498,117660630597718),(499,1062978719373934731),(500,981897982156300426),(501,1053962173398212746),(503,23021416385295066701176973272979175349262544658464),(505,1085470326346064026),(506,12215091228),(507,1753270),(509,129207784546474),(514,584376615431939790232647909516),(516,9335079425928473149594),(518,32340979549718945017839630),(521,76472970796818190984118440),(525,517249969341432040698140394104442390782018),(526,16644292638),(527,7896048723000072126550),(528,16644980950),(532,16617195862012035563948715911994859530),(533,2332724719933924086383570313297926),(535,8412728726838417309849),(536,72844274448695888856973344),(537,12470512451469814947858),(540,1099011914909573335),(543,981902380739747986),(549,12885893184),(551,869298093920854161),(552,981904030141407378),(554,133605831123122),(557,133605831155925),(564,842268248611438731),(574,66498483964537087903039633),(576,1117015867252736089),(577,76472675437228434505547921),(579,136353804836894),(582,7416383839136856023180),(583,9187505488733838868674),(586,8302030247994227081244),(588,8412692696941886718105),(591,9187505493132019597506),(592,1597527),(593,104576031414278396255133725),(594,9298244509318241878237),(595,1121520017038639257),(596,1139539913106604205),(597,1121522216330772632),(606,5111781304274059708634757842862111),(607,9335174031210683580598),(609,1080987069697228864),(611,1117024657037074511),(617,981871590655615111),(619,8892294512816187121750),(620,123314123386407213708361757),(621,15237424986082553323551),(622,136351656935452),(625,9335079443522806939842),(626,1080987069696835662),(629,8412728729037172129949),(637,1135030266232520860),(638,1094477526070509718),(639,66801195268999683409158331),(658,1022419931495751815),(659,1982691),(660,14429896782),(673,136355549880488),(674,9187577558973133029576),(675,76171477306278366303322312),(677,5050874646481725283469946224386079),(678,13356005721448725102666),(683,626472620216036571570293244058),(687,16107880560),(692,14429896794),(693,58639839069354977142349958),(699,1058458625931436205),(702,75264524628591470422917293),(703,1139531665762648237),(704,1135039063399416012),(705,1080994218401956012),(706,9298244509317503254700),(707,1135039063399170220),(709,109411956121227489735745578),(719,4516380077766641104394520402734461919988809759),(730,29319366003982619166236703),(731,564566551271195428713596698780),(732,36272091640008663909163026),(736,9335151509912937783469),(738,626472924403031000673305338010),(740,9150688575525389566132),(741,626472622208523650349258932401),(742,1135043461982617780),(753,343045836467974843790778762442466297896974),(767,8458074324795364698291946002014234),(775,14351864145614343323654),(776,8633913992245169733770),(777,14647012050793696149510),(778,117269494144196338226946082),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3023169),(783,3514655),(784,3547451),(785,1292601820317581404),(787,6715331001493094449206),(788,3449113),(789,14206428078128464511811598),(791,4543735175205604709497099266826271),(792,27505460689152772346716174),(793,3547421),(794,3121473),(798,136354475982944),(799,3547423),(800,7895909072372517560347),(801,1982551),(802,14499591248083033849922),(803,3186983),(804,846779546028261515),(805,14942313105852063088706),(807,330790187463094956475692423978975565701134),(809,3481903),(811,3547439),(813,133055269748822),(814,3383611),(815,9298276025712023183453),(817,309519165923766777377276010522),(818,65893947393870761792094364),(819,711649014735487006),(824,3547457),(825,80273610948710),(827,1089951383434608754),(828,1080944184179867760),(829,702641815480746012),(830,15052993570294320398402),(831,1139544860908855483),(833,3383631),(834,23879015370781403396653070),(837,226503757791264),(840,113261912653921),(842,190769629986848),(843,2842911),(845,3514715),(847,9150611980242568675448),(851,3514721),(852,1053922586415644778),(854,3383659),(855,3416427),(856,1562807901146923050),(859,1558361479949549659),(860,10552217703737335218207),(862,1917155),(863,1139543212648267957),(866,1026942225639629000),(867,16711983320),(868,1139536614840287388),(869,136355885326525),(870,3449209),(871,11585118278274758623261),(872,102266595106962),(873,95668787273865),(875,3416445),(876,1026919683100868776),(878,11585037196439035699226),(883,86441553801713006451875865),(884,1425454),(888,708149460354211480919762747406),(889,1441187618846146589),(894,62266616528193365698805857),(898,12482723895),(904,684627416971264024),(905,10551785325185745502233),(914,810742502202212376),(923,1094478076094898330),(924,1121529911972421813),(942,65289927305010855409795206),(943,132505983885488),(960,53199119357155448965939336),(962,819735405792378934),(963,837749804301860922),(965,864771402066083904),(966,139104932995265),(968,927821796849270862),(970,963869287847886934),(972,981864992377716826),(974,1008886590141939808),(976,1414228693312036890),(978,1053937981860438171),(979,116010759078035),(981,539798683541831705747122258066),(983,8633918497494601515146),(985,332155970161831553097925803421914123976860),(986,4868357726707073502455448824307744),(987,1135006073687965820),(988,5132066197314388150353245138157755),(989,58656080002175292818025153402232889358),(990,1139544862318100653),(991,9003105606939157643476),(992,133605830336563),(993,3579082729848245190688),(994,8670987639222433071242),(995,67706930240854047609593887),(996,1139544861915447469),(997,264946977058585738679398146062),(999,132506923147409),(1001,1085497268139040939),(1002,16711860377),(1008,264948488215860256965866528782),(1055,109411771653769707727052827),(1066,3772914452891313473939676049178655),(1120,16643981427),(1132,8855301942176215605295),(1133,1117005965339533409),(1134,1117024664017289336),(1135,3383583),(1136,2629919),(1137,1445673074652561430),(1138,1117015863091576921),(1139,4612122915974116802589),(1140,1292568831210160160),(1141,9150666047626010296409),(1142,10551947470165694996502),(1143,238048629882912),(1144,157784281055264),(1145,103366643826715),(1146,3383599),(1147,2892063),(1148,131951059845217),(1150,100617260703894),(1151,1445681871819456526),(1152,15839617219),(1153,1058448728514674830),(1154,6973648470568407777420),(1155,1116971880479072353),(1156,1441214007527989280),(1157,8855419025868775497821),(1159,16980476085),(1160,1753209),(1161,2031830),(1162,10551947470165694996494),(1163,86441775180659589822799886),(1164,16644751542),(1165,1491065),(1166,2031798),(1167,11142315338119512449038),(1168,1008911880251637793),(1169,8965991420966902775942),(1170,14630723674),(1171,138555110105300),(1172,109962371203209),(1173,1062978716488294539),(1174,1364608281359892494),(1175,10551974489564368805902),(1176,102266796662930),(1177,139104596893867),(1178,37781330205425513064038426),(1179,132506990280873),(1180,15033376864),(1181,725165861937872960),(1182,139104396075240),(1183,1139547611231568050),(1184,1139543212648317130),(1185,19647258394216945615552526),(1186,37783211944482009621430304),(1187,963850593868234838),(1188,2892097),(1189,3383643),(1190,1562802403186245664),(1191,27808651491857247890653210),(1192,3416379),(1193,2580767),(1194,3121499),(1195,1134987379708313724),(1196,9335079445721964413122),(1197,1139531664957218976),(1198,19647258394225192422604814),(1199,9335083931177300951196),(1200,16980418780),(1201,138555109851260),(1202,136353267761230),(1203,7896026205551691227270),(1204,9335174030106943537182),(1205,117659959279646),(1206,869298093920985248),(1207,1139516820342284448),(1208,14315123807345938333762),(1209,16980418748),(1210,136353804664890),(1211,136353804435486),(1212,136351656951838),(1213,1562766664964194318),(1214,133606032556210),(1215,16309330098),(1216,103366643826827),(1218,1058448728581857446),(1219,1062978718233223343),(1220,136355683762240),(1221,1360178899841269774),(1222,136354475720800),(1223,133053792575552),(1224,1139547611231699122),(1225,2892111),(1226,3416411),(1227,1139547611231748312),(1228,1085473625686253728),(1229,16644874454),(1230,1134992872366907451),(1231,837755299443515453),(1232,2398292919958622093326),(1233,869295345074798638),(1234,121508115734677),(1235,8265123215508995563547),(1236,16309330130),(1238,70729281732942006387622062),(1239,132505715417264),(1240,3481969),(1241,1135030266030686301),(1242,129206173802669),(1243,132506923163821),(1244,136351657074840),(1245,1441187618040840209),(1246,6494024117452704669832),(1247,16174678125),(1248,16174678185),(1249,136352328237229),(1250,864788446912544912),(1252,1135037413930401964),(1253,12550840474),(1254,226503757889568),(1255,2398346977998832664602),(1256,133605831188693),(1257,626472924476817989062301679784),(1258,16175169585),(1259,19647258394225192691040270),(1260,129207784136843),(1261,129207784038539),(1262,927820695659618382),(1263,131955220938849),(1264,1139543212648317098),(1265,2821375059962130040570530942484129754812506126),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1269,1139544860908855477),(1270,109411771653779054783848495),(1271,1134992874514653275),(1272,1044940678478299200),(1274,1080943079768596527),(1275,14020088508102268911676),(1276,1080969468987310097),(1277,6899906537966760255622),(1278,1121529913046376658),(1279,1080969473349509184),(1280,1117025214578589896),(1281,7084401006900703273116),(1282,136352328163480),(1283,1026942225236975816),(1284,824256600021844102),(1285,106115020226720),(1286,74960522106096258303393944),(1287,1094477526070542490),(1288,869297544030929050),(1289,846779546028187787),(1290,1589803657770450970),(1291,8265136760399987286172),(1292,1121530462063894697),(1293,136905573990569),(1294,16912449623),(1295,869290945081884715),(1296,1292586425544015904),(1297,29319808829410534100279318),(1298,10551929440923711389721),(1299,1094498968359362743),(1300,27808651491856696322809878),(1301,96723363809133160428855328),(1302,1135039612953886924),(1303,1117010367413059752),(1304,139104597278893),(1305,1441220604597633053),(1306,1121529913046393045),(1307,9297978704020017471542),(1308,10551803340134145040406),(1309,60452784991338113027678348),(1310,16644833376),(1311,29319845736440270149648410),(1312,1099011914909311159),(1313,1085497268340605101),(1314,134156727763125),(1315,1121529913046130869),(1316,8966176069101918019757),(1317,8965959893570152480902),(1318,12987052816778924392473),(1319,1139547611231781084),(1320,37782916796576828725092377),(1321,1873550777474809888),(1322,1491031),(1323,76473487400253688167121097),(1324,4612172457219889520669),(1325,851282596369686674),(1326,869289846577012881),(1327,132506990420141),(1328,842270998598623371),(1329,11584965138294637936671),(1330,1121529911972389045),(1331,12765561280205473407007),(1332,9298276039463033012434),(1333,136353266982990),(1334,27808651491856696255627278),(1335,136352327458880),(1336,136353804419100),(1337,851278747542053002),(1338,4612203982417885093917),(1339,10551893412126692425745),(1340,73449401725068866288173190),(1341,76171477315273469722001586),(1342,133597307232307),(1343,1032515441575152628765896966170),(1344,134156726722611),(1345,227808473021290068920909422617),(1346,12550824023),(1348,1139544858761240749),(1349,157784281153568),(1350,2398346963154150572054),(1351,132506923172013),(1352,7158129430352400441490),(1353,10551929440373620023313),(1354,1085473625619144864),(1355,15975272198044228198417),(1356,1288114707726852118),(1357,12765709898993713274909),(1358,133055269552158),(1361,9335079443521531822237),(1362,1441205211435073561),(1363,1085473625686147217),(1364,7895918117511165567110),(1365,132506990485703),(1366,132506721984657),(1367,1139544311555875029),(1368,1139544311555612853),(1369,15975290212992829071374),(1370,37783396411922745173442592),(1371,1950076232918056982),(1372,1139516821147566234),(1373,5132051339918259620950751416254652),(1374,7600869300870537027601),(1375,1139539910891774106),(1376,1058452027854921882),(1377,68915671624575129729958038),(1378,132506990420113),(1379,8929061901822569136274),(1380,64684283546847403920375894),(1381,1441220604597854240),(1382,11806479192865622065184),(1383,1139539913106481325),(1384,1139547609687875765),(1386,8929070911221921120426),(1387,16175136937),(1389,842273747780214938),(1390,1139540462862180509),(1391,1139539913106366621),(1392,7084346957107501006992),(1393,12765561280206010277917),(1395,1058448728715903115),(1397,1080963975791370294),(1398,819734303528837174),(1399,129206173704365),(1400,4464548965583463874585),(1401,123615100291544634567647238),(1402,130304678666394),(1404,1441187618846318624),(1405,851283146058317978),(1406,819754099772031030),(1408,842272647530389658),(1409,29319808829438021958082586),(1410,130303873360038),(1411,1085463729074946190),(1412,1139544860908757171),(1413,86441553765684210439553055),(1414,1094478076094881962),(1415,8670987648019868237962),(1416,1094478076094660755),(1417,7121294492848293650486),(1418,8596975459854200217740),(1419,128105319817359),(1420,1121529913046163637),(1421,103366643761299),(1422,544755278406032920444406988938),(1423,7121262966551658831926),(1424,10551947455322220896270),(1425,132506990420143),(1426,5829873742162616893457),(1427,9298023808193931911324),(1428,58639839069350577686372486),(1429,8966135548799832473746),(1430,1080987069696835680),(1431,7158124910807975280774),(1432,11806208973588706598929),(1433,73146875099734884410867846),(1434,76473561110659443088392348),(1436,76171182131347188388020378),(1437,73146875099734884410867855),(1438,9335174031210079281335),(1439,136905372827849),(1440,8855446074956477898831),(1441,927828394320977935),(1442,1008911877231206464),(1443,13825917006),(1444,15033876576),(1445,1008919575893254223),(1446,16107618416),(1447,131956429209679),(1448,131956429406390),(1449,1080969470195392576),(1450,105565330923584),(1451,12886392896),(1452,1080987069697147024),(1453,19647258389713345988182033),(1454,8264843975289668640829),(1455,1085496714558021774),(1456,1080987066475077662),(1457,1080987069696950302),(1459,1876150),(1460,113261912318030),(1461,131948241231951),(1462,131956428554319),(1463,7600896314770914394139),(1464,12987070831177165439005),(1465,19647073926776208520060942),(1466,1085496717980573866),(1467,119861130215514),(1468,1080994218401956011),(1469,12215107614),(1470,1080977170870575134),(1471,14362984526),(1472,911186135677808726171221499951),(1473,123159664451680),(1474,131955757424719),(1475,7600923336362504347663),(1476,8929034874177625145431),(1477,8412584591307564245127),(1478,564559297937638673671957897362),(1479,837768498281513018),(1480,8412526042313250930856),(1481,8855364977177434046561),(1482,131956764057679),(1483,837748702038319162),(1484,927843787484176442),(1485,7158183480145401471146),(1486,7158183480145401471149),(1487,810742502202261534),(1488,9335169527061300076717),(1489,864790096045736000),(1490,72844938756707061037490322),(1491,1135043461848514738),(1492,1008919579114733632),(1493,9298140884736309698590),(1494,102816283992218),(1495,12550840490),(1496,11745444009),(1497,76473487157030168680571050),(1498,995415378779332754),(1499,1008919578712080442),(1500,6862977020473640075402),(1501,139104395583661),(1502,842269349196808334),(1503,927827292729384988),(1504,1080983763846643791),(1505,1080983771161567322),(1506,9150287705671201398812),(1507,9150566928848098377817),(1508,8264979100320718872634),(1509,131956429406352),(1510,968374537145409671),(1511,1121521664494239879),(1512,981863890114265167),(1513,1116971880478941263),(1514,1032515439619671655611617468447),(1515,1135026963334570077),(1516,871575681714698272472981307409),(1517,1090003060883603553),(1518,1139547611231781052),(1519,9335151511563211866284),(1520,71032730812578761746538634),(1521,1058470170803527855),(1522,963849491604750415),(1523,1008926177124024410),(1524,1080987069696835600),(1525,6494042136800023158926),(1526,117658348625950),(1527,70729023428980979902275750),(1528,128655344132265),(1529,8892141388778314014750),(1531,711647912471945246),(1532,927828394321387550),(1533,136905372336297),(1534,10604142622),(1535,139104597278901),(1536,139104932823221),(1537,12765628834750780792858),(1538,14362591262),(1539,1139544860908757149),(1540,14630469719),(1541,8633923006042299809964),(1542,8043694749126906568850),(1543,132503836164269),(1544,1080977170467921944),(1545,133606367969458),(1546,96768768655499),(1547,1080950778497720350),(1548,15828256725347812728861),(1549,1008919576833032222),(1550,7121294485151041167390),(1551,626464157735231702525732356240),(1552,1121502421631352862),(1554,7121262966551994310710),(1555,9298276039463032750258),(1556,1139543211641249949),(1557,14362820666),(1558,4612208486566060097565),(1559,1634859997224173600),(1560,1135020365459718241),(1561,7140032177226189398194071995605024),(1562,8744810635517526139046),(1563,68915892985501815422681256),(1564,8375691104809345474732),(1565,37782916841612276182507549),(1566,79171683098703),(1567,8671001163217602461900),(1568,1058471821681836238),(1569,129207985979598),(1570,16175112368),(1571,8892384588107202551974),(1572,710651031360953757292124667930),(1573,8707921672960638042284),(1574,7158160955549590634634),(1575,9298240006267967209642),(1576,4624869764775942602002249773301894),(1577,1116991675178483832),(1578,878289348310679638),(1579,13355924648408021327914),(1580,139104395591853),(1581,8043492070650799120522),(1582,1049431082355728518),(1583,1067447680156934282),(1584,68915893012529460567990440),(1585,9335115471218233794738),(1586,9298276039463032807607),(1587,1139543211641372845),(1588,72846193301954303540723881),(1589,76473708765689468830515373),(1590,1139541010403442861),(1591,124806650757288),(1592,8412557571359201657000),(1593,564559297457987292910505246854),(1595,1012654900665982928595003260938),(1596,1085463728873414798),(1597,68915671624569631903293594),(1598,1094478076094898346),(1599,76473708734137883092770989),(1600,9334903784442218922014),(1601,8154424767462272884882),(1602,851276548451647627),(1603,9298240006267967250602),(1604,1022419931495760042),(1605,136904432869548),(1606,1053941280395296874),(1607,846779546028318867),(1608,1026919682631098536),(1609,564557786411420262863350186122),(1610,76171477315255875388407976),(1611,76171292622636806326075564),(1612,14429143118),(1613,927840490828922958),(1614,12214755382),(1615,16241836086),(1616,14630674522),(1617,981870484633411611),(1618,86446239585456102966550542),(1619,1974501),(1620,8265123242997524987979),(1621,564568365803622983227350941789),(1622,264946977058585753522872246294),(1623,1139516821147631786),(1624,8892141388229699272872),(1625,819754099772031079),(1626,480375747861562151287892623494),(1627,16241279031),(1628,1139544861982597307),(1629,963870386016215063),(1630,1008905284121591904),(1631,684626314707345437),(1632,711654509138894875),(1633,6862891406993494630427),(1634,1008885483583037465),(1637,1026919682631073894),(1638,98967590600806),(1639,8043708243427744768027),(1640,1089970077414260850),(1641,133051376934940),(1642,136355683975258),(1643,264948488215770193770485899281),(1644,12322780866295170981919),(1645,1139544311555645621),(1646,11806425149670160719904),(1647,1441187618913247257),(1648,1135039063398908045),(1649,8265069139324829949967),(1650,10588994098295986184221),(1651,2398288416358994722833),(1652,1080969475564880044),(1653,869298093920878737),(1654,225328965833223576956472393759),(1655,6936818045462236225706),(1656,138555110088899),(1657,1121509568456892494),(1658,1099011913835569335),(1659,869298093786661009),(1660,1139543212648046737),(1661,119861129715802),(1662,1067448230181216398),(1663,86441553675605619815735313),(1664,1950111969327939609),(1665,1630397080600928330),(1666,7896017208799139078230),(1667,123315045737123898500644930),(1668,15033172055),(1669,846779546430816403),(1670,7895918079573114609679),(1672,9335174031210750632114),(1673,1058442681200525451),(1674,7895909093815544946774),(1675,1032515441575152628214060523546),(1676,1445673074652561422),(1677,10551893420373096783898),(1678,14362787926),(1679,117570471193471488694116358),(1680,132506923409584),(1681,16241836119),(1683,7600761188634916823101),(1686,104576031414278396255363103),(1687,7896075762190894997590),(1689,132506990272657),(1690,117660697673909),(1693,1080992560543703119),(1694,9335146996967126040758),(1695,68917073743771113484451993),(1698,1121528814205477009),(1699,6715407572583371309199),(1701,12765583798204147130397),(1702,11584825526706189361181),(1703,136905372541104),(1704,7084401006900703223964),(1705,1139547611231649980),(1706,9335016377732847435862),(1707,195614173465484308626752667679),(1708,8892357585753643434160),(1709,132506923311277),(1710,14020088509750865256508),(1711,139104396075184),(1713,226503757889584),(1714,950361788171845811),(1715,7896026205551489368087),(1716,9003105611337204154580),(1717,8458366497383650357368226083987487),(1718,136905372278929),(1721,8458542304514273450104985848602655),(1722,794830952076878642830650073119),(1724,1121513967241756758),(1725,133051376656412),(1726,1089984369185931361),(1728,995398333932773533),(1730,842269349196734606),(1731,1135039061318140001),(1732,10551893420373096783894),(1733,86441406191725022686732313),(1734,824254950418817166),(1735,100617059377294),(1736,76473745663672971553325268),(1738,9187577551825501847724),(1741,9335110961021469434012),(1742,139104395567249),(1748,8892357563211104788625),(1750,9335169524304802873450),(1751,8707921674059747000488),(1752,8412557571358731739286),(1753,139104060137653),(1754,15369650290),(1755,37783396411922745173213213),(1756,76473745343880006493397022),(1757,1062962773569437793),(1759,23878683284360327426474001),(1760,1139543211641364653),(1762,15033327712),(1766,9298239996914467348573),(1767,9298140877039728304144),(1770,8043492070650799079567),(1772,4422001096248218563344331376263304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074078,get4 s2074078 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074078 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c06e84310fdd 0x126c28481b3099e 0x332a00dc2910512 0x165457a853d064e) (w 0x1eda06ec6c70b26 0x3de204875b06e6 0xf7445d8d5f1185 0x3ee31b8995096a)) (q (w 0x1654461853d01c5 0x3ec09a80dc81c7 0x177c45e80e30992 0x1ef457e40e38936) (w 0x16ec64f42e59436 0xc163f7832705ca 0x38e24d80e30fea 0x126c2ef80dd1179))) (q (q (w 0x4dc1978cca81bb 0x1fc416f85d70026 0x1cec19382e50b76 0x3743fa87ef0dd6) (w 0x2c8407581350696 0x1b1c07181950326 0x376374808d0936 0x64c590813501ed)) (q (w 0xcbc1c9866911be 0x6c06e8353064e 0x126c36381b30c5e 0xa3c1488289011a) (w 0x114042854b028a 0xc1e3401b8dd2 0x6a022c3e908f2 0x37648e801b8642)))) (q (q (q (w 0x193c071c8c111a5 0x3de287886b011a 0x4de2c98af518e1 0x36c41b983750bc5) (w 0x142408588b501ee 0x6cc287886b011a 0x6c374808501ba 0x3762e788688037)) (q (w 0x218a07bc3751491 0xb7e28781458ba2 0x2ad2172c91b0035 0x173c4474431899e) (w 0x173c2e888be8a57 0x6cc2f1c64f0a97 0x18be374808d06a6 0x14240d9864f0a55))) (q (q (w 0x36c41b983ee8a57 0x14ac2e7888f13c6 0x2342f2850f0366 0x1ba416f82e50216) (w 0x21428488870036 0x193e1b98db08a57 0x79e0f481e704f9 0x6cc374808d0bc5)) (q (w 0xfbc45c864e83d3 0x36c21f7c10b0a1e 0xfbc1bb83750d92 0x14240d9843103d2) (w 0xb94317810b0bca 0x21400d86e905be 0xc842b4401b8a56 0x1b820f4c5091122))))) (q (q (q (q (w 0xd6446142e586ae 0x1f5a1f7c5df100a 0x22f21f7c3ef146e 0x17d46a984c901f6) (w 0x20140a58b0b117e 0x177c2ed82890522 0xd4c0d986e90b6a 0x105418240fb87de)) (q (w 0x14a424d83ef01f6 0xd4c042801b03d2 0x33b440240fb923a 0xc160d986e90bbe) (w 0x3ec1828ced0fad 0x6c0f485290366 0x2f7207dc6e9010a 0x1a7a182c575070a))) (q (q (w 0x316445a831d0626 0x233c1c9835911ae 0x23c433482890522 0x20344358b0b11be) (w 0x1ba40f480fb0642 0x6c042850f0366 0x7a6284892481f7 0x20121f7c4111a0d)) (q (w 0x167c0fb44318ba2 0x237c3508637132a 0x1a12295c1b31616 0x14aa1cec39d073e) (w 0x1744452839d03ce 0x2c2c31d88f10ca6 0x52c1aa82df011a 0x3ec0f481b30862)))) (q (q (q (w 0x79e37480850036 0x79c2188ced05bd 0x3ec0d986e903d2 0x21c200dc0850036) (w 0x6c5a440859a12 0x3ec1908a3c81f7 0x32a444d401b8036 0x142c289876e81f7)) (q (w 0x1dac286885a83cf 0x105440441e783ce 0xb7e35e8ba683d3 0x29246d8439d85ae) (w 0x10c62888b7a873f 0x10ae25a842b0965 0x10c428883210839 0x14ae26788c28863))) (q (q (w 0x167e432856510cd 0x19ea2dac4150ea9 0x178e00680070022 0x2ec05c804f18bd) (w 0x7a43fd462f8b26 0xe141c18b8e8c9f 0x1a1e6bd87468ceb 0x19e2349c2d704e9)) (q (w 0x19e600680070022 0x1b4a34fc1bd0e89 0x133c4454227844e 0x9ac0c146c19196) (w 0x99462c46d38712 0x16ac06a89308dcb 0x35942d547418b52 0x2f7413a47678b52)))))) (q (q (q (q (q (w 0x1e7e3ea89128f07 0x21a23d4c6bd0b51 0x10c43cf47d5882a 0x1444042401b8036) (w 0x2e841ba839e8863 0x1f6e136855a8f3f 0x105c2c982b10ddd 0x2d5a41ec57b0fcf)) (q (w 0x142440c48498036 0x17444144873902e 0x21261908848916f 0x22da45fc4bb0c19) (w 0x6e00d88211092 0x1cfa225c44b1051 0x8e45314849834e 0x2306268873e916f))) (q (q (w 0x2092478c1a71445 0x20f441248fb968a 0x1344251483d882a 0x246e41e8ba2921b) (w 0x1ac611c86b114cd 0x32424c1c9550bed 0x271e11789ab84ba 0x1fc24f1c5db1939)) (q (w 0x32424f9c9e3196e 0x28de1a5835106d2 0x2fe22e5cc6b0b95 0x2f42531c1350326) (w 0x1a72543cbe50a12 0x2a7e48681a71566 0x2a8636c8011029d 0x2ace00d832d1239)))) (q (q (q (w 0x2b4e3b58cff0de9 0x1d2404681a71949 0x2b663ff885b0ede 0x2b960d381b10dc1) (w 0x2ba61bf837b18a5 0xad415786d91815 0x25cc07e8c6295ef 0x64c149877895ff)) (q (w 0xa4e32b863f04f6 0x2a8259bc6d9029d 0x16aa5a2c50d0a22 0x2b625b2c2ef05fa) (w 0x247c4324ba19642 0x24543bf4ba78ff6 0x31bc5a24be5901e 0x2fd636c8c94968b))) (q (q (w 0x2fe62db85090f29 0x308e3fa85d511ad 0x2b965728b250dc5 0x2c963fd808d0ec5) (w 0x2222631c5d71175 0xc645594c758a12 0x69c51c401b8036 0x2e865d0873c9567)) (q (w 0x10643854c95994a 0x324264ec86d11a2 0x31066378b0f1882 0x1ff264fc1a30e95) (w 0xcb448c46418c82 0x331e1b48cf6996f 0x58232dcd230cb5 0x2152664c34b1302))))) (q (q (q (q (w 0x143c243406380c6 0x144c2878c04890f 0x33b6287891290ab 0x2092687c9511ae5) (w 0x1c62691c72b0386 0x104a692c1b3035a 0x1c3a209c9731b82 0x1c3a694c1b30386)) (q (w 0x1c7439087171616 0x1fbc2ea88ce9a57 0x34de0e588169a63 0xc446294d398a1e) (w 0xe6c15682b31a83 0x31bc59b4d4383aa 0x1c3cc4b378022 0x1c926a4c011001a))) (q (q (w 0x6c40d686df055a 0x2ba42e98d549ac3 0x174c079872e95d3 0x111c032816a9aab) (w 0x189434684330756 0x604086130002 0x196287831b1225 0x5ae0d681a70e19)) (q (w 0x5ac38781b70e65 0xeae456867882d7 0x34e2223c2af18b1 0x1054535406580ca) (w 0x184c2e988ce8c27 0x18963208d1a8c27 0x184c2e9844718a5 0x2bfc16b84208c27)))) (q (q (q (w 0xc6c18b86128cf3 0x15ec43d46138622 0x146c26484150c1a 0x19040c988df0d42) (w 0x21643ca808d0cf2 0xc5c2408ae90c26 0x6c28a83110636 0x9da309c51704e6)) (q (w 0x1b3429185e90b16 0x16cc10586570d5a 0x1a9421385b1046e 0x1ecc27e86ab0d42) (w 0x146c51f82d718fa 0x288c268886901d6 0x21ac4328c990b9e 0x142413988670e8a))) (q (q (w 0x77a13bc5090f6a 0x21aa0efca951b3a 0x10542c5c71d0916 0x77c13b85e991d6) (w 0x155c2db8c7f026a 0x142436482730036 0xc5c18885170c26 0x2c8467f800083bf)) (q (w 0x28fc355863f0c66 0x173c07680ef0a36 0x326412b8a2309a2 0x1d144358b6f1936) (w 0x11943fd878f105a 0x146c20a890a8003 0x23464a88df0d42 0x9cc00d8c110002))))))) (q (q (q (q (q (q (w 0x1c7213bc5090a2e 0x145c139801b0002 0x13246338caa8003 0x325446f86a10a36) (w 0x1b2413b8001011a 0x297a13bc5170a12 0x1b7a320cc531b5a 0x1904245872919f2)) (q (w 0x243420a841711d6 0x325431b8995178e 0x9dc5e2858b011a 0x145c139801b03be) (w 0xc5c18886130a12 0x1aa43f0879883bf 0x34003808d1882 0xdfc64d85e30022))) (q (q (w 0x1b24188831703be 0x77e28b86130a12 0x21a20a2c14510d5 0x77a13bc8630bae) (w 0xc6c20e41df8636 0x9cc00d816b03be 0x174c42c41df8a2e 0x174c12d461390d6)) (q (w 0xeaa320c9df03aa 0x19042634679882a 0x174c3ca46138c26 0x184c2bd8a2e8c83) (w 0x145427380610c1a 0x1861c0851704e6 0x256c309c1d513bd 0x3f463884130d1b)))) (q (q (q (w 0x1a8428d84c90c1a 0x514046819311be 0xe042ab813512e6 0x37040b88a9481fb) (w 0x1b6464883488827 0x162c20a88eb0826 0x6c4b9855701fa 0xc441c0851704e6)) (q (w 0x1a3207ec3170636 0x33da209c51b0992 0x111c209455783aa 0x2d0c0c988df0d42) (w 0x1fec64c814b0aae 0x1be2209c3811936 0x277a346c6ed1616 0x3522352c3810aae))) (q (q (w 0x1a9433c46cd910e 0x332a33cc0610826 0x1a8428d84c912c2 0x1b3448a88df0ba2) (w 0x19e42238c53171e 0x1842848413011a 0x104e245880c80c3 0x2f1c2c58d2b1616)) (q (w 0x111e22389de8cf3 0x1ca61c086a58aae 0x1ca4392848b18a5 0xc6c18b80fd00c2) (w 0x145c139801b0622 0x122c36f406183be 0x146c2c584170e12 0xc4418b8d6081fb))))) (q (q (q (q (w 0x6c030819f0736 0x77c1c0851704e6 0xc5c3528b9e80c3 0x1840ef83810622) (w 0x77e20a89f080c3 0x1fda352c22b0466 0x1eec31f87b3922a 0x122c28d88190d56)) (q (w 0x182c41484c909ce 0x246c17a82f9062a 0x2e1c38c88150d4a 0x19403087651a4a) (w 0x139e28b82730036 0x142456d87b31031 0x362c0c98817026a 0x171c2e189888f67))) (q (q (w 0x1ed628d84c90c16 0x21ca352c6a51029 0x1b723ddcd8b1642 0x1afc3fb88230276) (w 0x13241a98371104a 0x254428d87b5082a 0x1eec46f86a10c6e 0x2e1c69284e70e7e)) (q (w 0x145c139801b0e32 0x1940308765102a 0x122c18a88288d7f 0x18438c86bf0dbb) (w 0x145c139801b00ca 0x77c11a862e8d7f 0x105c41286ef056e 0x20f435f8ba3082a)))) (q (q (q (w 0x18440a84e703c2 0x145c139801b00ca 0xc6c3948a2e80c3 0x7320efc5130a22) (w 0x144c22344e7855a 0x2e22223c37f09ce 0x14443ca8b450022 0x145c0ef86c9088e)) (q (w 0x32ba0efc3110a1a 0x25cc63884479922 0x77e18b81de89cf 0x18be38f81c10ded) (w 0x1b8235fc6ff04b1 0x1ca665f870d0382 0x1ed639281b70bc5 0x1eee289891b1029))) (q (q (w 0x205c3dd831514dd 0x1eee03081df0a22 0x1840ef85130d49 0x155c37140618f76) (w 0x155c5c741df973e 0x105c0ef8b0b0d1a 0x1a3625786ab0c7e 0x373c26785570f6d)) (q (w 0x1eee257851b082e 0x33fc37b47e18d1a 0x20f6569850f090e 0x25d4485c50f0ff5) (w 0x326c28787949237 0x21b4287888092b7 0x237c350851b099e 0x246c4ad8557107a)))))) (q (q (q (q (q (w 0x242c3fe47e18fc2 0x12f623284bc907b 0x1f842328515090e 0x235a3f0c4af0a2e) (w 0x1c92485c7310916 0xc442ab8d430916 0x1a3407e491b8636 0x162c48584cf1236)) (q (w 0x6c3f084810a1e 0xc6c188851704e6 0x18fc585841c8d1b 0x2c945d047e18d56) (w 0x43b549898ec6 0x145c28a89890fc2 0x146c355863f095e 0x1d1c67f80468003))) (q (q (w 0x1c7c44087931062 0x101c2878487107a 0x145c4d982730036 0x4355863f095e) (w 0x12bc28b89b30a36 0x1f8431f89888003 0x1072023c4af0d56 0x17f436d863f0cf2)) (q (w 0x19e65e284af06b6 0x23aa209c4130e2d 0x3f420a8563158a 0x143c2c580470cf2) (w 0x9cc00d84130902 0x9cc00d890b0a2e 0x11e25785171366 0x119428a8063090d)))) (q (q (q (w 0x1a344d980470002 0xc6c1888517095e 0x1a3664c88588cf3 0x1e4e36685570df1) (w 0x14243ca85570ded 0x1e4e34684170f26 0x174c4bb8d8b0e5d 0x1f86355863f08ca)) (q (w 0x105c2e98d430e11 0xc4418d86790f26 0xc6c188879314d6 0x12f443747938cf2) (w 0x1e4c285850f090e 0x2f1a3c9c6790636 0x262628b84810a12 0x2b6428486250ed9))) (q (q (w 0x345444046258d1a 0x27c628b89b30a12 0x1894285850f10dd 0x27c428d86ab0c7e) (w 0x1c745b78a248c4b 0x1d240798ab294bf 0x297c28587210ffe 0x1aac31f87e103ce)) (q (w 0x9cc00d89890c4a 0x137c3ac41e78a2e 0x1f8623285d312c6 0x297e46587cf11a1) (w 0x79c535c7e10a35 0x19e44c487930c4a 0xc6c28b82730036 0x7040ef87328cf3))))) (q (q (q (q (w 0xe6c6b0870f036e 0x6c1888679033e 0x30c20efc51704e6 0x1a3233cc51b099e) (w 0x30244374793950e 0x373c2118dcc950f 0x2a5628d89df0a16 0x242a0efc31703bd)) (q (w 0x2202559c0fd099e 0x4da562c73108fe 0x1bfc5614137988a 0xc2409b82af157a) (w 0x30cc28a81590696 0x145c54a879308ca 0xeaa09bc31b0622 0x326c20a87938572))) (q (q (w 0x155e0ea85570736 0x27c23c9c2ad0f25 0x146c09b85570fc2 0x145c139801b1312) (w 0x4de18d831103be 0x21b233ccab30cf1 0x146c4f784cf0f76 0x2c6c62e8dd88f77)) (q (w 0x2bd4131826f09a6 0x2ab462285930b6e 0x162c20a88eb0f26 0x12bc33c87bb1236) (w 0x145c139801b026e 0x4de18d831103be 0x258a3ddccfb1121 0x120428d87bb099e)))) (q (q (q (w 0xc6c09b850b0a1e 0x4de28b82730036 0xb5c210850919a9 0x22c456147e18696) (w 0x65463280eb0b9e 0x246e5cf8c6f18a6 0x1bf206ec0dd10d5 0xc4431f891b14c6)) (q (w 0x77c09b86ab0636 0xc442ab46fd9686 0x3cc34645578dfa 0x64c0c8808d0e3a) (w 0x1dbc28489768dfb 0x6c3f081350dfa 0xc6c31f851704e6 0x1bf60ef81370d56))) (q (q (w 0x1d641a582d719a5 0x1f860c98b21026a 0x33d42198441124d 0x109c43580dd0b9e) (w 0x2a6c07686190d1e 0x1e3c416858b1446 0x21c3a2886d0e3a 0x6c3f0808d0102)) (q (w 0x1074232851704e6 0x155c37e84af0a2a 0x1a844a5863f0a2e 0x77c09b86ab0636) (w 0x314c2e9895a8103 0xc6c524839c810f 0x101c28780870842 0x77c188831b0102)))))))) (q (q (q (q (q (q (q (w 0xab43714081862e 0x35843878b9f0382 0x67c1cd8311062e 0x145c139801b0102) (w 0x21e2c98b7c8103 0x79c4c48a6b0c49 0x37628b82730036 0x11c28a84650001)) (q (w 0x146a023c0dd095e 0x1b341be89b303ce 0x12f469740dd8a2e 0x26cc0318000826f) (w 0x121c24080dd026e 0x1b3428486408003 0x133c5108b0a80c7 0x314c64d848b00c6))) (q (q (w 0x30743db8725171e 0x145c139801b06fa 0x2023c517008e 0x6c023850b0a1e) (w 0x3342000c51704e6 0x314c63280478b9e 0xc6c000836918de 0x1c92000c0810622)) (q (w 0xde460e837d035a 0x9cc00d800102d6 0x23aa000c0810a2e 0x17a428d4063882a) (w 0x70438740818a2e 0x6b436f40dd8362 0x206ec0dd0dc6 0x28744404001862e)))) (q (q (q (w 0x77e23f8726826f 0xc6c00085111225 0x1c940db874e8003 0x72c1f0439d8f6a) (w 0x21ca219c509080f 0x1a8428d85d3099e 0x20545c387b311be 0x122c3b28d251056)) (q (w 0x6c03080010e32 0xf82220c51704e6 0x142c2878819025e 0x20ac18a88290882) (w 0x43b28d250fee 0x145c139801b00c2 0x1a8c6b581e6825f 0x122c2e7851b104e))) (q (q (w 0x5c16283151052 0x4bc39f835b09be 0x20443c487191056 0x1d9469287f7103a) (w 0x9cc00d80610002 0x145c219412f8a2e 0x2054287881683cf 0x1aac31f8b0b144a)) (q (w 0x20640a584cf0a36 0x1fdc38c882b03ce 0x9cc00d87651a4a 0x1f3c37741e78a2e) (w 0x10544118417104a 0x2c2c31b89951806 0x206440a814b099e 0x11fc40b85090a1e))))) (q (q (q (q (w 0x20ac3fb871903ce 0x9cc00d87651a4a 0x4bc5d141e78a2e 0x4be030800103ce) (w 0x40978511080d 0x2b6a097c51700c2 0x137c40c873f02b2 0x28846c541e7899e)) (q (w 0x142c40b881508fe 0x1d9469287190a12 0xf8628b82730036 0x1cfc31f8a9915b5) (w 0x3cc28d8a230d56 0x2c8439f440788fe 0x1b7428d44338f66 0x2e1c21988df0d42))) (q (q (w 0x101c40b850f102a 0x20ac0f383e11032 0x43b28d250e32 0x145c139801b00c2) (w 0x205c542834a83cf 0x1cfc284837302b2 0x20ac26784df1032 0xd2c09a8a24880f)) (q (w 0x1cfc16b863f06e6 0x146c511898f0d56 0x10ce40c847f01e6 0x64c220c6971805) (w 0x208c25ec135090f 0x1bbc3f387cf15ea 0x2e1c20a8417104a 0x10cc40b850f102a)))) (q (q (q (w 0x2e8c20383e11032 0x1c643b28d2503ce 0x428b82730036 0x39a097c12f00c2) (w 0x79e0c0818708be 0x409785111a6d 0x40e5412f80c2 0x143c35243e180c2)) (q (w 0x18400083e1102e 0x7545534001825e 0x4be36c899080c3 0x13f21f0c3691491) (w 0x75412d44078046 0x10ce1c7800084b7 0x2f6226fc5d1114d 0x19e46e78893178e))) (q (q (w 0x2f94449455781fa 0x203c0a588928b17 0x19060ea8a5c8c4b 0x19e640285d11019) (w 0x1a3e1f08311192d 0x1a96086811303e5 0x1b763fd8ad310b5 0x22cc46b80170eb1)) (q (w 0x1bf640688510f62 0x1e2640782391195 0xc6c071c54b01c5 0x1ec616589ac8f1f) (w 0x231a3d9c5d71179 0x1c50447b598c6 0x1c63947e18db2 0x2f7a3f3c00d0412)))))) (q (q (q (q (q (w 0xdfc3e447f79512 0x21465e487fe8f93 0x9623f0c3170fc1 0x6c60d886ff0646) (w 0x1cf412cc13d0ffd 0x1c9a439c193194a 0x1c9a475c72f0ba2 0x10543c9491b8bae)) (q (w 0x23b43a447938566 0x24b413c49779472 0x178e3a785e2925b 0x21e645d85dd10f1) (w 0x1d1a4c7c9f71119 0x1d1a4d6c7510bba 0x230a4f7c70d08fe 0x2242511c8d70ba2))) (q (q (w 0x1d1252ec8890ba2 0x27b63a4875313da 0x31724ccc37d1331 0x9bc62f4a63846a) (w 0x2a161378ce094d7 0x3d246cc27311b1 0x55c23440f58602 0x19d61bb867488d3)) (q (w 0x315212dc25b07c9 0x71c0804a89801e 0x32e06680ca8203 0x324a0e3c20318d5) (w 0x8142e24a9584be 0x2a660d78b5a8b8b 0x5a556c1af19cd 0x8142be4017834e)))) (q (q (q (w 0x1e7e102879e8afb 0x2a22559c1fd1969 0x31146ac4a898026 0x2b4e158857c957b) (w 0x22f2473c1bd11cd 0x324256cc8cf0ba2 0x1b642234ae984c6 0x2c0e0a08b02888f)) (q (w 0x1f825a2c25d04a5 0x226a3f0c36d12e6 0x13843df4b5b8aca 0x2e260798a3896df) (w 0x24b25d0c3a70b51 0x5043314bc58472 0xe6c12e84e68cc7 0x139e188836d18fa))) (q (q (w 0x14d41df8b6f12c1 0x261610a898496df 0x33325e3c2d503e1 0x327c3b84bc98ba2) (w 0x32c2572cae50df6 0xc5c37482a91416 0x2f96267851a97b3 0x1d2a4b6c37d12d9)) (q (w 0x1ec46134c098342 0x22823d8c2d70d7a 0x90414146fd8dfa 0xcfc5408ae29823) (w 0x333260ec65d1296 0xd6c6a64c3392da 0x1dbc26a866298ab 0x1de43b187770e66))))) (q (q (q (q (w 0x198e31f86b889ab 0x1cf4376807b1641 0x2ba42c9407b8ffe 0x317616288b68d73) (w 0x16aa62fc4331479 0x182463785330db2 0x2fbc1404c638f92 0x1ee03d876297df)) (q (w 0x3242273c31709cd 0x85460a4c67847a 0x31ce0488d1298d7 0x1d9263fc09b11b5) (w 0x782649cd251a52 0x325605c80b500ce 0x277a64bc1c10ddd 0xd4c4eb4c9f8132))) (q (q (w 0x32ae1a8834b046e 0x2b22658c2d7029d 0x325c38c4ac98216 0x21264248764992f) (w 0x206265ac4350b59 0x6cc39948c19182 0x1daa424c849037a 0x1dd265fc8150366)) (q (w 0x1744665c8210366 0x1e2c0d9866699a7 0x33861ac8ab499ab 0xa946354ce7899e) (w 0xa9410a828098d7 0x1e9e3d38b3299ef 0x230a179c2f31611 0x19e42e8882119c2)))) (q (q (q (w 0x14fc01c83d69613 0x1ce0f280729667 0x1744584852b1111 0x34406985b099c3) (w 0x7140e186de99f3 0x1ddc601876a99f7 0x2fcc0d98ba299ff 0x13da689c5171242)) (q (w 0x6cc40f4d1593a2 0xf643424d1b8ee6 0x9ec11b85370aba 0xe4a695c08d04f2) (w 0xbc40994d2f8cde 0xa1c1158c669a73 0x10ec2d84c67850a 0x1bb26a4c2d91a87))) (q (q (w 0x124c36342e585ca 0xb9617283929a9b 0x151e51685310a8d 0x359a2c6c2910b19) (w 0x99c03a40f581ea 0x286c16085aa945b 0x114c22e85ae9ab3 0x22b442583c09ac3)) (q (w 0xe9c0098b2a9097 0xbdc0744d678752 0x15b40544d6b8266 0x13741ad8c229adf) (w 0x21b4601889289bb 0x1c143eb4d719196 0x12cc4c7888a9ae7 0x263e36b89951ae2))))))) (q (q (q (q (q (q (w 0x237c4458b0b10c9 0xe5449a86690472 0x20ac2b28c3a926b 0x1cfc40c8823102a) (w 0x263c3354c3b904a 0x1e446568798931f 0x3ac08986670d52 0x6bc0d286e08d53)) (q (w 0x35ee0a584b29aef 0x16126bfc8ed0d2e 0x220a2c2c9990572 0x2a0c3b84bd197a2) (w 0x1f9444d87231952 0x216c66b86f49507 0x335e42e876b10ca 0x3743918cc50ee1))) (q (q (w 0x1fb42ef88ba81bb 0x32fe65f885c8fdb 0x331644d81b31045 0x1c8a6c1c1b31031) (w 0x16126c9c81b0356 0x25544fb458583aa 0x32a43b8835914ce 0x206c44e88831136)) (q (w 0x2d4c0d98c169b2f 0x360e6c1876e982f 0x228a6ccc41511a1 0x287c3744d9d9b0e) (w 0x2454585855100ee 0x106431f89e50df6 0x1594533869d0d32 0x220c44d8ca90ee2)))) (q (q (q (w 0x177c3f24a1f913a 0xf74660894e9953 0x1c640d087649b3f 0x6ac3864da18e7e) (w 0x368e23d87c28e1b 0x20944fb8565107d 0x19c460183dd1596 0x1a84356894b0d56)) (q (w 0x20fe28d86a30dae 0x208a691c4151a45 0x1aac338883f1596 0x305e5e08c170a36) (w 0x34b64468d2d0ef1 0x2002497c07d125d 0x17543c24da5882a 0x23242e888ba9b4f))) (q (q (w 0x8e41ac8dbe9b57 0x36b644588190df2 0x1b8a6cfc2391b3d 0xd644a78dbf0296) (w 0x299a6d8c23907ba 0x36c43b289150d2e 0xa3c49a469787ba 0x208c381814b06b2)) (q (w 0x36b45a186970eee 0x337c07888e28d2f 0x24d62978c3e91c7 0x7d261fc7a114fd) (w 0xedc27b4cdf99ce 0x29f42584dad876a 0xf7411c833d0aa6 0xcf6356894b0cba))))) (q (q (q (q (w 0xcf444d884519bd 0x19ac36b85fb0a5a 0xd642cc8acd0cd2 0x1c8c0df86fa867b) (w 0x177c461452d99f6 0xa3c66b45538fea 0x248434b88150dea 0x2f5407d8a668d2f)) (q (w 0x19a43358b7b1296 0x24845d480fb959a 0xffc2c982890422 0x132435e89d109ee) (w 0x32f45ea866a8deb 0xa7c18a8acd173e 0x164c5008289045e 0x1af44e884f707fe))) (q (q (w 0x248465384a51b5a 0x1bd426486970dd2 0x52c2208a76845f 0x20543b288230dde) (w 0x8be49084c9045e 0x14441178bd11931 0xa2407d422f8a06 0x274427b83ff0b26)) (q (w 0x1df207dc4c90d7a 0x326a220c77119ce 0xac418a86e9067a 0x280414482b70556) (w 0x13dc1de83ff0b26 0x132407d86bd13a2 0x140c2888dad0b12 0x8e46ab40fb845e)))) (q (q (q (w 0xcf614482ab0dd2 0x164a34bc6711595 0x274427b83ff067a 0x1dbc445885b0d7a) (w 0x140c288835901f6 0x179c17440fb845e 0xaac2c985630bee 0x146c374840f0822)) (q (w 0x18fc35086d51616 0x52c601869d1296 0x204440d87651046 0x3ec40e8819102a) (w 0x140c28885990992 0xb640f740fb845e 0xaac4df433d812a 0x8e436a86e90bfa))) (q (q (w 0xf74601894f1296 0x1bd62648cc50296 0xffc2c982ab0035 0x324c35e89d109ee) (w 0x32fc11786f50ee2 0xd64281851101f6 0xc5468985928deb 0x1f641ff8ad3063a)) (q (w 0x17442ef84f71052 0x324c35e882113a2 0x1bd428185111036 0x220a117c0fb045e) (w 0x140c07d822f1b06 0x1e842d640fb8a22 0x1b6c229845d0c42 0x158c1ff85fd09ee)))))) (q (q (q (q (q (w 0x197461f422f8992 0x2b3437ac6690cd6 0x52c11785930512 0x1e861ac84c91836) (w 0x7c436c809516bd 0x11742d68a1b05b2 0x348463984f708a6 0x2e7a408c3150556)) (q (w 0x16542c9853d0ae2 0x11045bd831517e6 0x237c58544418f42 0xaac56686e90cd2) (w 0x5142c9881d8512 0x217c41681f4908b 0xaac40e86e910ba 0x17942c985890512))) (q (q (w 0x11040a5822f108a 0x3ec28885990f42 0x2dea0fac3590a06 0x107400d87731022) (w 0x248407d87711926 0x8be281851103ea 0x177c45083210fc9 0x6ac44c87230ba2)) (q (w 0x140c0fa822f0366 0x204400086e883eb 0x17442ef88290fb2 0x205440f84170dde) (w 0x140c07d88211036 0x140c5f341f583ea 0xac4366422f83ea 0x1f3c6454441856e)))) (q (q (q (w 0x1d7c27b89d10ee7 0x177c3f183150882 0xd6455a8891045e 0x220c40c88891b06) (w 0x3ec28884c903ea 0xabc61040fb8a06 0x1af44e884f70ebe 0x3ec2888503083a)) (q (w 0x2c4c03086ea83eb 0x8be2198bd880c3 0xef4220c3ff1401 0x36b435e89d109ee) (w 0x29dc2c286fa8f43 0x226c601869d0c7e 0x16160a584c910ba 0xae41548cd70dd1))) (q (q (w 0x2f12408c75f0512 0xaa438186e9011a 0x105c3af82890572 0x52c27d85851022) (w 0x177c18d87e48b0b 0x6c406e47039132 0x1d7c15a82af0572 0x1c0c35e89d109ee)) (q (w 0x1af44e884f70b0a 0x144428181f50f42 0x30e44e841b181f6 0xaa44db875f09ee) (w 0x28f448e84330dd2 0x6c628181b101f6 0x7d61fc8aef0ebd 0x6c4281870301f5))))) (q (q (q (q (w 0x218c18d8b688b0b 0x177c18d86ea8e07 0x282a3d0c1d50e02 0x177c3808ccd0572) (w 0xcac4cc822f00c2 0x161438184170f42 0x140c07d84fb0362 0x14066875c80c3)) (q (w 0x8be2ef87e28363 0x7542cb832d1629 0x161620083ff0572 0x8ba381c06114b9) (w 0x18444487030636 0x1af468a406181f6 0x1ba415580fb8ebe 0x35c434e863f1616))) (q (q (w 0x20ac0d984170e16 0x21b43bf88930296 0x1eda117c4c91146 0x1fd418a8a5f063e) (w 0x230c2e885df11ae 0x105c385822f0a92 0x21b428188a30b12 0x24c2117c0610a22)) (q (w 0x18451147038362 0x13dc2c28c308f43 0x16b418d87029023 0x2044381c45308ba) (w 0x184451822f0f42 0xce428184fb1b5a 0xcfc3e085fa80c3 0x1e8620a8d30845f)))) (q (q (q (w 0x2f0c44147c1931a 0x5142e88b6c9023 0x207426388a0903b 0x1054441481d828a) (w 0x33842888cca908b 0x237419c85d11132 0xb72445c0610a06 0x75461e48dd8876)) (q (w 0xc4418b8c32931b 0x226421986e9131a 0x2ad60ea8bd294fb 0xc4418b896d17e9) (w 0x22d421986e9156a 0x51453e85d11142 0x222c28184fb123a 0x23ee1ac88fa9117))) (q (q (w 0x12c45afc4110741 0x112456586691296 0x17ec2b383dd107e 0x103c5af44498bfa) (w 0x1b544a584b10886 0x11261ee883f0892 0x112431080c1067d 0x6cc34e863711da)) (q (w 0x1de4696814b17aa 0x105441285991156 0x1b42060cd3b08ca 0x260c60140cd819a) (w 0x1bd456544498aca 0x32fc1ac85658296 0x159e26488150ed6 0x2d82060c0c11b2d))))))))) (q (q (q (q (q (q (q (q (w 0x157411b83410296 0x1b6c1ff83f90c42 0x16cc22e85fb09ee 0x140c28885670182) (w 0x1512060c4c900c2 0x222c06085458d8e 0x23ec03085031b5a 0x18428185110ace)) (q (w 0x159e68786368183 0x148c3108c5d0b55 0xf7460186b10d3a 0xc0c45b46b18296) (w 0x29b43f7869d0c42 0x52c1ee84491806 0x19044ee4303811a 0x1b4642e88671936))) (q (q (w 0x67c0ea89df143d 0x20fe18d8b7a8deb 0x22ae64684490755 0x16a42d5832511b9) (w 0xcac36848b78636 0x1ba418187ec8da3 0xc6c0a588ab12da 0x1b4437a832b107e)) (q (w 0x2172181c5450b66 0x2bbc1cd46d18c26 0xcac64d86f586fa 0x177c37546d18da2) (w 0x7545a4898d082e 0x1bd46d7483f8636 0xc0c368883f0656 0xf042df83ff07f2)))) (q (q (q (w 0x13ec6d685450e06 0xce426485110a06 0x222c06086c700c2 0x216c28188448183) (w 0x1840608303911a 0x140c20a88a28183 0x184060886d11a2 0x3060d2870c80c3)) (q (w 0x365a26fc4df1169 0x6cc52946d1982e 0x20a4450877d17aa 0x1c0e5ad889c8deb) (w 0x294a386cbc11105 0x20fe3b58cbf17aa 0x24e466983391611 0x20fc40a46f58dea))) (q (q (w 0x1aaa41fc85d10b6 0x1aaa422c51b1a02 0x11ec28d888b8d2e 0xcac65e48ab8992) (w 0x23ee6598ccc91bb 0x644078831b0fbd 0x52c28d86ab0c7e 0x132438e876b035a)) (q (w 0x10545a6493988f6 0x31ba4c6c31b1307 0x744191896d0652 0x277437a8a5c93bb) (w 0x13242568a690036 0x11b427d851108f6 0x18422c851d1b5a 0x1af42f585a88deb))))) (q (q (q (q (w 0x1b4441f49dd8b1e 0x217449c885a8da3 0x16b41768c6e9273 0x16cc320832b0b52) (w 0x287c0a5844901ba 0x287e44d8771113a 0x287a2a6c3dd0a99 0x24e427d870d131a)) (q (w 0x13dc1ff89dd0da2 0x132423d846d08b2 0x147428886f50936 0x6ac2b246d180c2) (w 0x206c391877106b2 0x90464545659106 0x177c58587d90dd2 0x20643b288210c7e))) (q (q (w 0x324c28d88ab0d56 0x11ec264883f0aca 0x156437a849b0a22 0x26a436286d10aba) (w 0x13dc1ff8dad08da 0x159603084590a3a 0x20fe4418b0b0ee1 0x187c35386dd0a36)) (q (w 0x1ba45a182790caa 0x2af406e82890552 0x11ec19c84c90b0a 0x1b764c18b468cab) (w 0x159432a831b16a1 0x126c368855d046e 0x13dc36283ff0dea 0x14444d484fb1b5a)))) (q (q (q (w 0x18422c846d0a3a 0x1842498a228acb 0x253453346558aca 0x159451146d18366) (w 0x16a42f585968deb 0x109c6d186bd0512 0x21b446583dd0962 0x146c350894b1126)) (q (w 0x11ec24d87310386 0x22ae4368d990992 0x1ba46c782411b5d 0x1dfc2c58b0b00ee) (w 0x11b4288855d14ca 0x22ac46185df0fea 0x70c28d86ab0c7e 0x20ac37a849b0e62))) (q (q (w 0x21b423d83390992 0x36b436288a31126 0x13dc1ff85651172 0x18603084590caa) (w 0x230c2ef831b0fe9 0x1862b280610dea 0x267c1ab85d10eb1 0x1a6c19c8d2f0acb)) (q (w 0xd5c4a746559806 0x1fd61ab89cc8deb 0x206c3a581a50ee1 0x19540a248499092) (w 0x1324660844b1b56 0x198c23c46558a22 0x28fc28d84270d56 0x1c59746638296)))))) (q (q (q (q (q (w 0x2b646538bbb001a 0x245437480771b1e 0x1a7420a863f1616 0x2ac46a4814b1806) (w 0x1af448e841d1b56 0x1842648145147a 0x28f2455c5030a22 0x6cc22548b98a06)) (q (w 0x144445588b9083a 0xce42b248ab94ba 0x232e1da8a168acb 0x232c49cc56d1401) (w 0x17445b5494d8a2e 0x5144a6894f898e 0x253628b80610d92 0x1574695824d0dd1))) (q (q (w 0x239431d83d90ca6 0x42c35288ed1452 0x26360a5891d01d6 0x2aec6bd83530d29) (w 0x198c4c68479084e 0x357c55580a90512 0x198a34ac5170ada 0x145c23b810b00c6)) (q (w 0x11de2e18c6e80c7 0x2a42ae86090482 0x16b41668c6e8cc7 0x198c2ba86010b52) (w 0x107434a894e8cc7 0x144426481450896 0x13d449a84f30782 0x18445588b9129a)))) (q (q (q (w 0x6cc5be469594ba 0x15b4699494f96a6 0x22e4649801b129e 0x140c2888cbf1242) (w 0x1a5603088ab0d2a 0x14b62968c971035 0x6ac39183211951 0x253e40d88990ee2)) (q (w 0x263623a80cd127d 0xbb436c82650ebd 0x2abc2d584f9166a 0x1b1c46586bd0a8a) (w 0x267e28185bb1436 0x220c42e86b10ee1 0x1ac43bc49cd9136 0x2e02358c867118a))) (q (q (w 0x223230ec9090c3a 0x324c30e46b18d62 0x1ba44e680010d62 0x18243fb82810ac6) (w 0x1b6419083851266 0x16ac3a0830705da 0x267c551853b0d7a 0x286c36383390992)) (q (w 0x1a542dd85f30a72 0x1876288850300c2 0x26d41fc8a070089 0x15b45ee890f1b5e) (w 0x286c36388cb0a8a 0x32f2022c5030b76 0xa2437480771822 0xe5c4848915062a))))) (q (q (q (q (w 0x177c338863f0fca 0x22743b88d7b0d3a 0x1b74441881b1132 0x1ac621385bb1436) (w 0xc543588c93129d 0x11e418289d3064e 0x114551853b079e 0x140c288898d0c3a)) (q (w 0x16ec36385f31436 0x18419c84c90d2a 0x1876078862a808b 0x140c315c7c112c9) (w 0x1ac630085ac8d2b 0x2040cf8ceb01b9 0xad415784768dbb 0x15b46af80a90c12))) (q (q (w 0x1d063d0896488ef 0x13d41c084770d29 0x1af44e8447780c2 0x140c154875f09f2) (w 0x232c3008a008d2b 0x1e8421989cc8f43 0x144426486950dd2 0x1a5628180610d92)) (q (w 0x1a523d0ccc1067d 0x232c03086c91272 0xb345c646958a06 0x140148bcd050a) (w 0x1dc2138479078e 0x18fc4a58ca50966 0x107403186ab0d42 0x28f40b58081028a)))) (q (q (q (w 0x232c36484c90632 0x140c022891d0d2a 0x18e2888cc100c2 0x18c37480011479) (w 0x140c022891d071e 0x140c02286951022 0x31645c84063923a 0xc5c1548311188a)) (q (w 0x1ba42818c5e8d2b 0x184022891d0d2a 0x21742e88a7c8d2b 0x113c4ef87c19142) (w 0x1f0249cc0610702 0xe3c49c86e90002 0x1a54022891d00c6 0x1f2435e40638a06))) (q (q (w 0x22dc1928c6f0d2b 0x11403185bb1436 0x2052022c0610672 0x24d41e940638d3e) (w 0x1a7e3538d2e87a7 0x1f0656c84150289 0x212432a894d1479 0x297428880450a3a)) (q (w 0x363c1a986628cab 0xf6403b8d2f0dd2 0x247436889171616 0x22ac2258145083a) (w 0x146c35586a70c7e 0x11ec2648a3d1926 0x13d424c851d0a22 0x11b44d480610caa))))))) (q (q (q (q (q (q (w 0x2af45e04655808a 0x1aac33883970512 0x20644418d830a36 0x1474288865510b6) (w 0x1956022847b0992 0x12b43af82a90035 0x116428e88cb09f2 0x18aa331c655008a)) (q (w 0x232c25686630632 0x145c32a804508b2 0x448e44ad9172 0xe3c4d782a90dd2) (w 0xe044b98aa31172 0x11425680610caa 0x1a841ee84da8cc7 0x1b746d58145083a))) (q (q (w 0x1d0400085110dd2 0xe044b984990cc6 0x11426484ad09ea 0x145c0308655071e) (w 0x253445c44ad9172 0x24e437444db895a 0x13d41e984770002 0x22e428b84ad09b6)) (q (w 0x19541c7804500c2 0x348c03143d394ba 0x2a0425940638a36 0x1aac3108cc10f42) (w 0x1ea223bc6a11296 0x50460e44ad88da 0x1842dd84ac89b7 0x211228bc04507a6)))) (q (q (q (w 0x132423d8749036e 0x116459a83531106 0x1c8424980610b76 0x206402283d30936) (w 0x19563c68bc08c43 0xd042d68c190cc1 0x26d465e823705de 0x16ec49e853d0aba)) (q (w 0xe52331c14106a6 0x36c331889d052a 0x19a4316816d01b2 0x206c0a081b5183a) (w 0x1e6c42e87230e96 0x16ec24988951072 0x16b206cc3530936 0x26d463782ef08da))) (q (q (w 0x16ec49e853d0ab2 0x333c60e874481b7 0x18c2888476852b 0x16ec23d80d901b6) (w 0x2372031c3530936 0x16d206cc5bb0f92 0xe7206dc29509b6 0x36c350851b0656)) (q (w 0x1e343e4837b01b2 0x16ec249847b00c6 0x1884031c3530936 0x13e41f683ff07f2) (w 0x145c2dd8459166a 0xf4c24984c900c2 0x216c4418655008a 0xfb41ff83f900c6))))) (q (q (q (q (w 0x116426484f9166a 0xf4c03085bb0926 0x2a8a031c517008a 0x145c03184f5126a) (w 0x18402283d3092e 0xecc28184f8808b 0x140c27b40618762 0x1b42031c3b10766)) (q (w 0x3354354847908f6 0xe8c1d380091026 0x2a243b48013001e 0x211c1ee883b08ca) (w 0x1b7206cc82f106e 0x10cc18c86e91646 0x300c4a580d90d42 0x13c441d8559108e))) (q (q (w 0x18c30086030b76 0x2a243b4814b00c2 0x20dc4178d670b52 0x1141d483a7074a) (w 0x11626484650672 0x18648e89271481 0x30438781b50e65 0x349c43640d99b42)) (q (w 0x6d6022867881b7 0x1c4a14ac7b11239 0x339403d42ef827a 0x1ffc407873d0ec6) (w 0x1d1454d876a80f7 0xec62cf85f6873b 0x1b621e9c50309f5 0xd341f6c2d1047a)))) (q (q (q (w 0x5e60b881791b02 0xd2a23bca1314f1 0x2e3a1f6c34d07da 0x1eba24bc2b1056e) (w 0x5540f744db9246 0x13ee63e873700ba 0x274402280610cf1 0xaac5cb40618d7a)) (q (w 0x140c27b88010ebe 0x1af44e880450ff6 0x340528b2e8a2f 0xa7c15580070022) (w 0x13dc1de875f054a 0x145c58c85030a22 0x145e03086bd13a2 0x1f5c52384970ebd))) (q (q (w 0x140c27b8bb70e0a 0x18435e89d1008a 0x39c0f280bc892f 0x32ac16d8da90db2) (w 0x2dec0468487026a 0x2d5c1448b470fda 0x6c2c984a50a7a 0xffc1de8b190992)) (q (w 0x18424b850309ee 0x1ba435e89d107a6 0x2d5228bc5170a22 0x2d246658b7b0366) (w 0x145e28885030a2e 0x145c52085ed0949 0x125c28184f7077a 0x125e35e89d100c2)))))) (q (q (q (q (q (w 0xdcc2f687d30691 0xb5c520831f0d9a 0x13dc1ff85df0fc6 0x222452e8b190a06) (w 0x1af44e884970ffe 0x3ea24bc3d3008a 0x6d207dc2a90a06 0xa5624b80fb052a)) (q (w 0x200427b85851731 0x2bdc3af44a58a06 0x2c6428184f7077a 0x1af44e884a506d6) (w 0xf4c02280fb052a 0x5540f940fb892e 0x125e23a84fc852b 0x12963fd8da51011))) (q (q (w 0x21b4432859f0a9d 0x5540f783488a2f 0x284c23b85859246 0xa560ab829488ef) (w 0x2d0c31f819302dd 0x12cc059869d1242 0x5be264813502e2 0x34ea2dac7031145)) (q (w 0x55c2c245df9806 0x180e234800c8b0b 0x362226dc58509b5 0x1fbc3bc872b01e2) (w 0x175457e4621882a 0x79c0ea8bca8c5b 0x2c441a5805305a2 0xdac2c284db069a)))) (q (q (q (w 0x331c5e744db865a 0x161643084e503aa 0x12f232ac1d51659 0x974320834d01ba) (w 0x23432a839b179e 0x132444b889b0ee2 0x1bc225ec32d06d6 0x18fc3c98b4301ba)) (q (w 0x177e19285df0d3a 0x177c09a8b450699 0x161425e86130736 0xdac26484db0006) (w 0x12f628886e9065a 0x7ba26dc5030949 0x140c5a845858492 0x16141a845df81f6))) (q (q (w 0xb5c5e684fb02ee 0x2cc0b784e482ef 0xc00f80250f5e 0x360423a8a4b09fa) (w 0x289c21381770dd2 0x177c16b85111a92 0x1141e980fb09b6 0x274428184f70802)) (q (w 0x5c41cd416f8d7a 0xcac5c583ed02ef 0x5bc25e836b08ee 0x2c6428184f7077a) (w 0x3ec1e9804509b6 0x18603086bd13a2 0x18603080fb0605 0x3ee1ff83f9130d))))) (q (q (q (q (w 0x114c22e8cf51239 0x18428180fb09ee 0x2d0c13c416f836a 0xef41df84f68607) (w 0x114c22e8cf486a3 0x1aac0408770877f 0x23645a18293125a 0x1cdc11681351242)) (q (w 0x13f454a820b004a 0x11d411b824f1496 0x1ba422085770aba 0x1324288801b1b02) (w 0xffc1a88dad07a6 0x33d427b83f90802 0xb5c03083bf124e 0x140c48e82d70d1e))) (q (q (w 0x5be03081b502de 0x2f2149c0451ae5 0xb6c0bc8c6f174a 0x274439c85ad1436) (w 0x123c229845f08ba 0xd4412580fb09ee 0x1ce450d833082f3 0x23ca1f6c45308ba)) (q (w 0x31bc496836f05a2 0x163c5bd853d011a 0x15742bb8289046e 0xffc1fc875f0ab2) (w 0x2d2464983ed09ee 0x35146484401968e 0xffc39c82bb0aba 0x1b14247846d0aee)))) (q (q (q (w 0x5e400d86e90802 0x35cc1a88dad07a6 0x1840b785030a22 0x5e62818b51008a) (w 0x15dc15a832518dd 0xffc1fc875f0ab2 0x2b040b889988577 0x274439c8d948803)) (q (w 0xaec27b845308ba 0x1ce415a8dae8577 0x123c2368abd07fe 0x2d441a884010576) (w 0x5bc1e981790526 0x290a0bcc0610a06 0x11e41e3800307d2 0x114c22e85ad0612))) (q (q (w 0x2e3c2b881f509ee 0x1146d68315063e 0x156429e8c6e856b 0xffc0fa858f14ca) (w 0xad4362848f08da 0xd440308dad02de 0x2004327850302f2 0x322a0fac503008a)) (q (w 0xffc1fc85590aee 0x5bc0fa83bf09ee 0x1860bc80610a06 0x1fec3b18b25153d) (w 0x17cc29d81e882df 0x5e627a8aa3091e 0x7d639f87cb1045 0x6e639981b90dc5)))))))) (q (q (q (q (q (q (w 0xad645081b30ef9 0xaee3f281b30ec1 0x32ba1a8c63f0d69 0x15621e9c36d0f56) (w 0x2abc27c83f907fe 0x336c2aa890e8803 0x117611880ba8883 0x4ba1f6c45907d9)) (q (w 0x12b450d412f98de 0x2cd41b8837517f2 0x14442dd846507da 0x2e6a1f6c5030d92) (w 0xdd411e8bdd04d2 0xc9c00d8a1b0b6e 0x144436483ed0936 0x24742dd82930a06))) (q (q (w 0x11b449f43ed80c2 0x15745fc83451436 0x18141b8837507f2 0x16ec2328b3509f2) (w 0x1ef222fc5110a06 0x286c2a285b706ea 0x117c22984590e72 0x14bc28185111196)) (q (w 0x16ec14983ed097e 0x15121f6c061123a 0xffc24785031196 0x1e341b68cb912e6) (w 0x24742dd829307da 0x2e6c00d43ed80c2 0x1fdc5bc86bd1ab2 0x25cc24785f30a76)))) (q (q (q (w 0x2f2a22fc5bb06ee 0xd3c0b88175162a 0x3224168832719d2 0x12fc2ba855518de) (w 0x14ec2788a1908be 0x16ec27a848f0be6 0x5c61bb89731546 0x2ba43fb81771571)) (q (w 0x14ec0b8832518c6 0x2a8c2478a190be6 0x13c41bb87b912e6 0x16ec1f684f509e6) (w 0x5c60308293123a 0x17639b805d18f9 0x2904365873702c2 0x6d428886bd1a92))) (q (q (w 0x6c502417782e2 0x1745e682530527 0x13c41bb84fb18fa 0x1840da82d702ee) (w 0x864525417782e2 0x93c5fc86a509fa 0xfe407d855d1b66 0x1b2420084f907fe)) (q (w 0x5c407b83bf08ca 0x3ee288850300c2 0xe7c10c8441066d 0x13ec63e811309fa) (w 0x3ec27a8377126a 0x5c40308177036a 0x1cf41c0844e82ef 0x146c350894b121a))))) (q (q (q (q (w 0xc6438b8413035a 0x420b86e90dda 0x140c28888010ec6 0x6d63fd838f0992) (w 0x1fec0f4856d1645 0x20041c780010dd2 0x1ffc0da88070a06 0x1140b8817700c2)) (q (w 0xf4c35e8d48836b 0x360427341e985ae 0x1840bb851103d2 0x7a60b881b505ae) (w 0x13ec18881130fc1 0x7a41f0824b01f6 0x6d416b836d195e 0x3ee0b8806102ee))) (q (q (w 0xaac63c83150d71 0x1dc6c684151012 0x200c0b78a9f0dd2 0x1fec3b184170dda) (w 0x5bc0bc873c82df 0x201c28185111002 0x18407d85bb02e2 0x1143fd87ff1006)) (q (w 0x286418a8b8e82df 0x200c2dd83051546 0x140c3b9840082ef 0x1840b880fb02ee) (w 0x29941c34179808a 0x1b142368b35136a 0x1bb40bc854508b2 0x140c40088cb082e)))) (q (q (q (w 0x200c3fd816f02ee 0x3ec2dd8171008a 0x3dc645416f80c2 0x5ba07bcb3d0d7a) (w 0x5c407d80f70636 0x289c6d3406180c2 0xe9c004800f0026 0x16a42dd88530752)) (q (w 0xea41d387f900c6 0x6e2022c04500c2 0x1bf43be40619aee 0x3de5d78ac280c7) (w 0x321432440fb9762 0x5c663386e882df 0x2e820bbc2830dd1 0x15e41e081798752))) (q (q (w 0x6d64b08a4f0b76 0x3d665d80f50ec1 0x2a820dcc2af0af9 0x2cda0f4c7bf0b7e) (w 0x9a42f985bf0456 0x1b1c6a78b3f0a76 0x16bc06380e4855f 0xb042d640e588c6)) (q (w 0xaba160c5bd08a6 0x1efc2978959093e 0x5e427484ed09c2 0x14ec4ac42af8b76) (w 0xabc24986c70be6 0x1d8a157c5bb02f2 0x1dac3b787771b3e 0x201c3e5873c869f)))))) (q (q (q (q (q (w 0xa0a1cfc7ff0ff6 0x330a1dfc281162e 0x6521f0c19111da 0xc044f943ed80fa) (w 0x1214244867c87ff 0x11064708aca8803 0x140c13a4459922a 0x118e275852088bf)) (q (w 0x4ee09d8d191661 0x209a249c31519a1 0xffc3f884330522 0x78224dc45f113e) (w 0xe82256c0b500da 0x31ea1d0c44308ce 0x1d5c4058135046e 0x2c8448b819304f2))) (q (q (w 0x6cc45888df11ea 0xffc3f88433104e 0x234345845f113e 0x143c2848869111e) (w 0x209c0d980e3063e 0x227c1ff87f10866 0x190c43e877b08be 0x1fc43c788268887)) (q (w 0x27c6be446787fe 0x6c628781b0897b 0x12f2086c10d0ced 0x44c08644bd8122) (w 0x227c28787d4821b 0x2eec46684db88be 0xc7c18a8cd104ea 0x9d2270c3ff0fe2)))) (q (q (q (w 0xa745ed44e58a1e 0x227c273c283053e 0xc54668823f08be 0x12f41ff87f1063e) (w 0x35f225ec45f113e 0x117c44f80a1012a 0x13d6287887c89e7 0x1dec052819501e6)) (q (w 0x1fc4190872d0386 0x119c22f889f07fe 0x13de33488df00ee 0x103c46689bf05d1) (w 0x22bc2448519082a 0xc8439685e5109a 0x117c44f83ff0fe2 0x223a174c4e111aa))) (q (q (w 0x146c26784f98a12 0x9d443482e90b0b 0xc54668809b053a 0x117c44f81c3063e) (w 0x1a9c33586d708ce 0x1cb427088d50cde 0xba61ff87f10642 0xba427b80a31af9)) (q (w 0x12f422f889f09e6 0xba616a83468147 0xba433b80250501 0x1d5c4058353047a) (w 0x28cc56583930512 0xc5466880a3072e 0xc8439681c3063e 0x117c44f83ff0fe2))))) (q (q (q (q (w 0x12f427088d508ce 0xc542738cd08147 0x1fc422f889f063e 0x13e2051c0a307fe) (w 0x9d4288877b0296 0x2b2c334865d0682 0x8dc11e880b06b2 0x334427088d50146)) (q (w 0x1cb40e1831f062a 0x227c1ff87f10642 0x2682051c46708be 0x444085877b1926) (w 0x227c1ff87f101d6 0xba6233838f08be 0x2712051c0a301c5 0x9740518467071e))) (q (q (w 0x4460888274868f 0x1fc4668831501c5 0x9d225ec25d07fe 0x12f415b88cd09b6) (w 0xc5457442b7868e 0x164c1ff87f11162 0x126c46680e317f6 0x65431d865304f2)) (q (w 0x8dc07580a30fa2 0x139443442b7856e 0x1dec05187d1011a 0x1fc4088877b056e) (w 0x41c39642b787fe 0x1fc40d981c30ef6 0x119c22f889f07fe 0x1dea15bc2b7068f)))) (w 0x4461ff87f10222 0x110e05184430fa1 0x25ec34d1015 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100611824025647),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,2535548817783202240660741470543901),(13,15033811097),(28,7822338328240803946633),(34,1094496220117393614),(35,1089970077414260857),(36,20771479611373918284407259527203119136),(46,1094478076094898315),(48,711654512695713825),(49,5111781306086415294320222111416352),(50,13893034048),(57,304929558669131933395574768967812839014544),(61,41875103893079899000691297442077204512),(64,871584749913088801011032358944),(66,15034138720),(67,8707791041081773924382),(69,12214992912),(71,5866758253904959512715),(75,981886983952621703),(81,16241778802),(83,927837191354318991),(84,8707921672962785788108),(94,6899861494274374975636),(96,702645109115854879),(98,8117414157133615882380),(101,103366643605651),(102,12483715223),(108,864778000343957537),(109,9298086840439994327101),(110,1008893188151312417),(113,2031858),(114,40546383056589018126502645403584004248),(122,963870386419859479),(123,68915671624570731549229206),(124,63140865388219903370051416335550316610),(125,68915671624572380950904982),(126,871584748658467005220858331168),(128,716158662683549838),(134,8929192506210756149362),(136,133051041333278),(146,3793251322183626716508730083762190),(151,76473745663674068514472104),(155,16913186940),(157,160950038533970314825782403086),(159,8855419025868774957083),(162,16644685902),(166,1825580289944514897476308764278790),(167,8966135553199758000274),(177,981886983952629915),(178,125903880405126),(181,711654513232846881),(183,842269349196906635),(184,8412557569709061554222),(187,96768432914478),(188,16376553667),(190,121508719665298),(199,104575478007447634317598735),(216,7969961829224555110547),(218,76473745663681218024734920),(220,9187564032778806239405),(227,9335169527061702738093),(229,12885614656),(230,869298093987979409),(239,684603224963620951),(241,117660630597696),(243,465519862336850895076083253388),(244,5050921699085469258634026959601832),(245,11289920813158069854226),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(250,38883813485617791311710777597212483598),(251,122105197422654854925770786),(252,873793445264703622),(253,873797843311214726),(260,107214464712872),(262,2089335797133173826439968242941962),(264,14631223386),(265,10847144912192706764806),(267,792729753027223687),(270,100067236446375),(271,95668787273862),(272,100066833784966),(275,11678310537),(278,594269253716565678909459382412),(279,7708093149182888012823166202634266),(285,777516413555760094553181634604),(296,837765199746654346),(297,1053937981860438154),(298,1053944578930204810),(300,8043618117555973234715),(301,963872585375948886),(314,1982678),(315,16242032718),(329,1117015865776521389),(330,1022419930287661190),(331,297140974714950986839901093940),(336,8412584591307564245134),(343,9335174031211086225629),(346,9150593953745940783137),(347,133052383813746),(349,8264961087019841667105),(350,711652310853885985),(351,1080969475564880016),(352,616567589962081218487710449816),(356,1639378441600868396),(361,1099011913835520147),(366,837769598330101906),(367,1135043461848580274),(368,134704335896755),(370,96720928460606464999030800),(372,8929192488616086339598),(373,100065222598735),(375,10551947467966604615705),(376,116560246309013),(377,139102986346675),(385,91281500151110780208930858),(386,9335174031210683146397),(414,4929105909737559610537468450955402),(419,133051041333281),(423,38884340952089902412651269944693350430),(424,2973983),(432,123617277192009961460531234),(434,2515266397298923014271456770277404),(453,9298010295745513750670),(454,76169411027718040785748122),(462,856716772695067061192363753550),(463,38884340952089902338576044580126580750),(464,34458075608697675058839570),(469,1080962878159519856),(470,14362476560),(472,940906974040069923420387377230),(479,1049438780548047018),(481,963875878675734592),(483,113263121064070),(488,109412682498185),(489,626463553456856899838322901138),(496,86445058993852977741291542),(497,12175328519691929477130),(498,117660630597718),(499,1062978719373934731),(500,981897982156300426),(501,1053962173398212746),(502,10551893412126692392977),(503,123315045737123898500702274),(505,1085470326346064026),(506,12215091228),(507,1753270),(509,129207784546474),(511,1982519),(512,123314123386405014953541657),(514,584376615431939790232647909516),(515,8965959893569615552647),(516,9335079425928473149594),(518,32340979549718945017839630),(521,9150422813660022513722),(525,517249969341432040698140394104442390782018),(526,16644292638),(527,7896048723000072126550),(528,16644980950),(532,16617195862012035563948715911994859530),(533,57491443542417847953778846112267059206),(535,8412728726838417309849),(536,15033688160),(537,106115153797167),(540,1099011914909573335),(543,981902380739747986),(544,1292601816894627872),(545,133051511095344),(547,76472970675220451356410024),(548,309520072839559989372977274906),(549,16644571200),(551,869298093920854161),(552,981904030141407378),(554,133605831123122),(556,37782289463144990367801358),(557,133605831155925),(558,792726453888360588),(559,1982689),(561,68917073725754515951714461),(563,16241279040),(564,102815948316811),(571,73449401725068867697614982),(574,66498483964537087903039633),(576,1117015867252736089),(577,76472675437228434505547921),(579,264946977058585738679398121486),(582,7416383839136856023180),(583,9187505488733838868674),(585,9187568520434038407282),(586,8302030247994227081244),(587,8966086009753754329254),(588,8412692696941886718105),(589,1089933789570146351),(591,9187505493132019597506),(592,1597527),(593,104576031414278396255133725),(594,1080987069697179706),(595,1121520017038639257),(596,1139539913106604205),(597,1121522216330772632),(598,37222278540428731372743429084610150536),(606,8929070901874192695354),(607,9335174031210683580598),(609,1080987069697228864),(611,1117024657037074511),(617,981871590655615111),(618,4868357726708106529163214493966366),(619,8892294512816187121750),(620,123314123386407213708361757),(622,9298276005923229507643),(623,2031845),(625,9335079443522806939842),(626,1982671),(629,8412728729037172129949),(634,133054799429718),(637,73449401725068868234485894),(638,1094477526070509718),(639,66801195268999683409158331),(651,896344759624742151614636867626),(658,1022419931495751815),(659,1982691),(660,14429896782),(661,1134963187700703323),(662,1008911879848984609),(673,136355549880488),(674,1121530463741739208),(675,9298276038364058190024),(677,1982585),(678,109412398870107956041179215),(681,16912924796),(683,7140032177226632345236223594078240),(687,16107880560),(690,1116978473857425467),(691,710651029405472784137509625887),(692,14429896794),(693,58639839069354977142349958),(699,1058458625931436205),(702,9187564032778806100141),(703,1139531665762648237),(704,1135039063399416012),(705,1080994218401956012),(706,871582935601657362921254748192),(707,1135039063399170220),(709,708177872841491411418101317646),(710,13577312604388730609711),(719,8855491110951476633678),(730,9298240005718076661856),(731,564566551271195428713596698780),(732,36272091640008663909163026),(736,9335151509912937783469),(738,76473745654648178031829146),(740,9150688575525389566132),(741,626472622208496603462190375085),(742,1135043461982617780),(753,810742502202245148),(756,74962256262181965846552665),(767,8458074324795364698291946002014234),(769,8412557569709195894923),(775,14351864145614343323654),(776,8633913992245169733770),(778,117269494144196338226946082),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,136187610749469958703415500814),(783,3514655),(784,5801363412875189371974260091117600),(785,1292601820317581404),(786,9298140900131283918875),(787,6715331001493094449206),(788,3449113),(789,1117024664017289398),(790,819754099772031097),(791,7895891089862395871265),(792,27505460689152772346716174),(793,3547421),(794,3121473),(798,136354475982944),(799,3547423),(800,106114483200145),(801,1982551),(802,14499591248083033849922),(803,3186983),(805,14942313105852063088706),(807,1080977172749623354),(809,3481903),(811,3547439),(813,16242098358),(814,3383611),(815,9298276025712023183453),(818,65893947393870761792094364),(819,711649014735487006),(824,3547457),(825,80273610948710),(826,1139514620849135674),(827,1089951383434608754),(828,16644522042),(829,702641815480746012),(830,15052993570294320398402),(831,1139544860908855483),(833,3383631),(834,23879015370781403396653070),(835,133055269535772),(837,226503757791264),(838,113255738163278),(840,113261912653921),(841,117660295028915),(842,1139544861378617517),(843,1950127362490720288),(845,3514715),(847,194068164870176),(850,1022435325195247754),(851,3514721),(854,3383659),(855,3416427),(856,9335147006313444819122),(859,1558361479949549659),(862,1917155),(863,810742502202146832),(864,9298212975316300472413),(867,16711983320),(868,1139536614840287388),(870,981883686357368922),(871,11585118278274758623261),(872,240188176272918688670088126495),(873,41875144472763757057525538908229812372),(875,3416445),(876,1026919683100868776),(882,139104395698349),(883,86441553801713006451875865),(884,1425454),(889,1441187618846146589),(890,227808473021317092718367973402),(897,8855491120847081283680),(902,1080987070501699663),(904,684627416971264024),(914,810742502202212376),(916,702645114417979425),(923,1094478076094898330),(924,1121529911972421813),(942,65289927305010855409795206),(947,9003105606937009897652),(960,53199119357155448965939336),(961,1139547610761838780),(962,819735405792378934),(963,837749804301860922),(964,9298212957725321977899),(965,864771402066083904),(966,139104932995265),(967,16241926327),(968,927821796849270862),(970,963869287847886934),(972,981864992377716826),(974,1008886590141939808),(975,626472621950030514498521211030),(976,94906506713487256108621874),(978,1053937981860438171),(979,73147797450454318183530630),(985,16107069552),(986,16242262122),(987,1135006073687965820),(989,136354073329754),(990,1139544862318100653),(991,9003105606939157643476),(992,136355549659233),(993,3579082729848245190688),(994,8670987639222433071242),(995,67706930240854047609593887),(999,132506923147409),(1002,1089984367172657249),(1005,1058470169930997930),(1011,1026919682631073959),(1018,1855518784564232221),(1032,1080987070502649946),(1038,136355549806798),(1054,102260353384506),(1055,5801323809674264364125649811922976),(1060,1008911880251736097),(1061,1080980472493310064),(1064,8265123232005697019962),(1066,1695774),(1081,86446239720617418101612558),(1084,15705227370),(1093,1589839392301080608),(1116,16644759648),(1119,1139540462795317436),(1120,8043645193034236928064),(1132,1080969473349263407),(1133,1117005965339533409),(1135,3383583),(1137,19647258425742143007178777),(1138,1117015863091576921),(1139,563003285641371677),(1140,1292568831210160160),(1141,16644243480),(1143,238048629882912),(1144,3579078226246335963158),(1146,3383599),(1147,2892063),(1148,131951059845217),(1149,100067639132328),(1150,100617260703894),(1151,1445681871819456526),(1152,15839617219),(1153,1058448728514674830),(1154,6973648470568407777420),(1155,1116971880479072353),(1156,1441214007527989280),(1157,9298275989428407902297),(1158,104576031436796394391986205),(1159,16980476085),(1160,1753209),(1161,2031830),(1162,10551947470165694996494),(1163,86441775180659589822799886),(1164,16644751542),(1165,10201489432),(1166,2031798),(1167,11142315338119512449038),(1168,1008911880251637793),(1170,14630723674),(1171,138555110105300),(1172,109962371203209),(1173,1062978716488294539),(1174,14508844018487257410519054),(1175,86441775126610894857117713),(1176,102266796662930),(1177,139104596893867),(1179,132506990280873),(1181,725165861937872960),(1182,139104396075240),(1183,1139547611231568050),(1184,1139543212648317130),(1185,19647258394216945615552526),(1186,37783211944482009621430304),(1187,963850593868234838),(1188,2892097),(1189,3383643),(1192,3416379),(1193,2580767),(1194,3121499),(1195,1134987379708313724),(1196,9335079445721964413122),(1197,810742502201671758),(1198,19647258394225192422604814),(1199,9335083931177300951196),(1200,16980418780),(1201,138555109851260),(1202,136353267761230),(1203,7896026205551691227270),(1204,9335174030106943537182),(1205,117659959279646),(1206,869290946961080477),(1207,1139516820342284448),(1208,14315123807345938333762),(1209,16980418748),(1210,136353804664890),(1211,86446239585456102966550550),(1212,136351656951838),(1213,1562766664964194318),(1214,133606032556210),(1215,16309330098),(1216,103366643826827),(1217,131953609941071),(1218,8670811988390934077609),(1220,1116976276981891161),(1221,1360178899841269774),(1223,53340385092371818682350289003013963802),(1224,1139547611231699122),(1225,2892111),(1226,3416411),(1227,1139547611231748312),(1229,16644874454),(1230,1134992872366907451),(1232,2398292919958622093326),(1233,869295345074798638),(1234,121508115734677),(1235,8265123215508995563547),(1236,16309330130),(1237,1026919682966642856),(1238,14362574876),(1240,3481969),(1241,1135030266030686301),(1242,129206173802669),(1243,132506923163821),(1244,136351657074840),(1245,1441187618040840209),(1246,6494024117452704669832),(1248,16174678185),(1249,136352328237229),(1251,1049464069583937707),(1252,1135037413930401964),(1253,12550840474),(1255,2398346977998832664602),(1256,133605831188693),(1258,16175169585),(1259,19647258394225192691040270),(1260,129207784136843),(1261,129207784038539),(1263,131955220938849),(1264,1139543212648317098),(1265,1491059),(1266,3481963),(1267,103915594293390),(1268,96218677321870),(1269,1139544860908855477),(1270,7342811698354348181614135569932316),(1271,7895909108658951888924),(1272,1134992874514653270),(1273,1982646),(1274,1080943079768596527),(1275,14020088508102268911676),(1276,1080969468987310097),(1277,6899906537966760255622),(1278,1121529913046376658),(1279,1080969473349509184),(1281,7084401006900703273116),(1284,824256600021844102),(1285,106115020226720),(1286,74960522106096258303393944),(1287,1094477526070542490),(1288,869297544030929050),(1289,846779546028187787),(1290,1589803657770450970),(1292,1121530462063894697),(1293,136905573990569),(1294,16912449623),(1296,1292586425544015904),(1297,16913465468),(1298,10551929440923711389721),(1299,1094498968359362743),(1301,96723363809133160428855328),(1302,918831641232777354),(1303,1117010367413059752),(1304,139104597278893),(1305,1441220604597633053),(1306,1121529913046393045),(1307,68915893003518413156712602),(1308,10551803340134145040406),(1309,60452784991338113027678348),(1310,16644833376),(1312,1099011914909311159),(1314,134156727763125),(1316,8966176069101918019757),(1317,8965959893570152480902),(1318,12987052816778924392473),(1319,1139547611231781084),(1320,37782916796576828725092377),(1322,1491031),(1323,76473487400253688167121097),(1324,4612172457219889520669),(1325,851282596369686674),(1326,16644784218),(1327,9297938215608064540778),(1328,842270998598623371),(1329,128103306305670),(1331,12765561280205473407007),(1332,9298276039463033012434),(1333,130302598029450),(1334,27808651491856696255627278),(1335,136352327458880),(1336,136353804419100),(1337,851278747542053002),(1338,4612203982417885093917),(1339,10551893412126692425745),(1341,76171477315273469722001586),(1343,1032515441575152628765896966170),(1345,2609492117454485580598184480279985158177120288),(1346,138554573168781),(1347,14631485530),(1349,157784281153568),(1350,2398346963154150572054),(1351,132506923172013),(1352,7158129430352400441490),(1353,10551929440373620023313),(1355,15975272198044228198417),(1356,2398346971400487747601),(1357,12765709898993713274909),(1358,133055269552158),(1359,32342344752912628957028366),(1361,9335079443521531822237),(1362,1441205211435073561),(1363,1085473625686147217),(1364,7895918117511165567110),(1366,292759816382890001),(1367,1139544311555875029),(1369,58639617658882098545705094),(1370,74960521984485320441995343),(1371,1950076232918056982),(1375,1139539910891774106),(1378,9298122867041077305433),(1379,8929061901822569136274),(1380,6752197464743073595478),(1381,1441220604597854240),(1382,11806479192865622065184),(1383,1139539913106481325),(1384,1139547609687875765),(1385,9187564032778806075537),(1386,8929070911221921120426),(1387,16175136937),(1388,16644964464),(1389,842273747780214938),(1390,1139540462862180509),(1391,1139539913106366621),(1392,7084346957107501006992),(1393,12765561280206010277917),(1394,1008893188419747873),(1395,1058448728715903115),(1396,1067478468093370536),(1397,1080963975791370294),(1398,819734303528837174),(1399,129206173704365),(1400,4464548965583463874585),(1401,123615100291544634567647238),(1402,130304678666394),(1404,1441187618846318624),(1405,851283146058317978),(1406,819754099772031030),(1407,76472638611309126447677608),(1408,842272647530389658),(1409,29319808829438023770046493),(1410,130303873360038),(1411,1085463729074946190),(1413,86441553765684210439553055),(1414,1094478076094881962),(1415,8670987648019868237962),(1417,7121294492848293650486),(1420,1121529913046163637),(1421,103366643761299),(1422,544755278406032920444406988938),(1423,7121262966551658831926),(1424,10551947455322220896270),(1426,7600896314764337471503),(1427,9298023808193931911324),(1428,58639839069350577686372486),(1429,8966135548799832473746),(1430,1080987069696835680),(1432,11806208973588706598929),(1433,4888595568657619472939853511205009),(1434,76473561110659443088392348),(1435,73450656238788712510881960),(1436,76171182131347188388020378),(1437,73146875099734884410867855),(1440,8855446074956477898831),(1441,927828394320977935),(1443,13825917006),(1444,15033876576),(1445,1008919575893254223),(1446,16107618416),(1447,131956429209679),(1451,12886392896),(1452,1080987069697147024),(1454,8264843975289668640829),(1457,1080987069696950302),(1458,133605830926517),(1459,1876150),(1463,9335147001915733975254),(1464,12987070831177165439005),(1465,19647073926776208520060942),(1466,1085496717980573866),(1467,119861130215514),(1468,1080994218401956011),(1469,12215107614),(1470,1080977170870575134),(1471,14362984526),(1473,123159664451680),(1474,131955757424719),(1475,7600923336362504347663),(1476,86441406101644783734988825),(1479,837768498281513018),(1480,8412526042313250930856),(1481,8855364977177434046561),(1482,131956764057679),(1483,837748702038319162),(1485,7158183480145401471146),(1486,7158183480145401471149),(1487,810742502202261534),(1489,864790096045736000),(1490,72844938756707061037490322),(1491,747786513489713412628992614414),(1493,9298140884736309698590),(1494,102816283992218),(1495,12550840490),(1497,76473487157030168680571050),(1498,995415378779332754),(1500,6862977020473640075402),(1502,842269349196808334),(1503,927827292729384988),(1505,1080983771161567322),(1507,7158178974346951868550),(1508,98967590600825),(1509,131956429406352),(1510,968374537145409671),(1514,1032515439619671655611617468447),(1515,1135026963334570077),(1516,8892199938872944361518),(1518,1139547611231781052),(1519,9335151511563211866284),(1520,71032730812578761746538634),(1521,1058470170803527855),(1522,12987070831177367224352),(1524,1080987069696835600),(1525,6494042136800023158926),(1526,117658348625950),(1527,8633913992795529773222),(1528,128655344132265),(1529,8892141388778314014750),(1531,711647912471945246),(1532,564557181837802967308845678678),(1533,136905372336297),(1534,10604142622),(1535,139104597278901),(1536,139104932823221),(1537,12765628834750780792858),(1538,14362591262),(1539,1139544860908757149),(1540,8264843959342521901081),(1541,8633923006042299809964),(1542,8043694749126906568850),(1543,132503836164269),(1544,1058442681200779406),(1545,133606367969458),(1546,96768768655499),(1549,1008919576833032222),(1551,626464157735231702525732356240),(1553,138555109589116),(1554,7121262966551994310710),(1555,9298276039463032750258),(1556,1139543211641249949),(1557,14362820666),(1558,4612208486566060097565),(1559,1634859997224173600),(1560,1135020365459718241),(1562,8744810635517526139046),(1563,68915892985501815422681256),(1565,5111761502069282085085689812615227),(1568,71032435610616092207415434),(1569,129207985979598),(1570,16175112368),(1571,8892384588107202551974),(1572,710651031360953757292124667930),(1573,8707921672960638042284),(1574,7158160955549590634634),(1575,9298240006267967209642),(1576,4624869764775942602002249773301894),(1577,1116991675178483832),(1578,11585118260681968443421),(1579,13355924648408021327914),(1580,139104395591853),(1581,8043492070650799120522),(1583,1117015865843703855),(1584,68915893012529460567990440),(1586,9298276039463032807607),(1588,72846193301954303540723881),(1589,1085468127255666827),(1590,1139541010403442861),(1591,124806650757288),(1592,8412557571359201657000),(1593,1058442681200550027),(1594,14429241434),(1595,1012654900665982928595003260938),(1597,68915671624569631903293594),(1598,1094478076094898346),(1599,74959857829633376278945889),(1600,9334903784442218922014),(1601,8154424767462272884882),(1603,9298240006267967250602),(1604,1022419931495760042),(1605,136904432869548),(1607,846779546028318867),(1608,1026919682631098536),(1609,864778000075071521),(1610,4543735173391625679787588941078664),(1613,927840490828922958),(1614,1135039061318303868),(1615,8855364993121762009185),(1616,14630674522),(1617,981870484633411611),(1618,86446239585456102966550542),(1619,1974501),(1622,264946977058585753522872246294),(1624,73450582451812418142527634),(1626,1099011914171326642),(1627,117660697673881),(1630,1008905284121591904),(1631,8265069192108837552161),(1632,711654509138894875),(1635,869297544030847121),(1636,65893393987040002270527634),(1638,98967590600806),(1640,1089970077414260850),(1644,12322780866295170981919),(1646,11806425149670160719904),(1649,8265069139324829949967),(1650,10588994098295986184221),(1652,1080969475564880044),(1653,869298093920878737),(1654,2031823),(1655,6936818045462236225706),(1656,138555110088899),(1657,1121509568456892494),(1658,1099011913835569335),(1659,1085468127255675049),(1660,133605830647955),(1662,1067448230181216398),(1663,856725236946700783730016108570),(1665,1630397080600928330),(1666,7896017208799139078230),(1667,123315045737123898500644930),(1668,15033172055),(1669,846779546430816403),(1670,7895918079573114609679),(1671,1032515439619671655611281924127),(1672,9335174031210750632114),(1675,1032515441575152628214060523546),(1677,1031429878388105249),(1678,14362787926),(1679,117570471193471488694116358),(1680,132506923409584),(1682,864774697848676383),(1684,711652310518341665),(1687,235299850911776),(1689,132506990272657),(1690,117660697673909),(1691,14362869824),(1692,534854176644378894203255701640),(1694,9335146996967126040758),(1695,68917073743771113484451993),(1696,9150454355904878149752),(1697,1094498968694833299),(1699,6715407572583371309199),(1700,1094498968694874259),(1701,12765583798204147130397),(1702,136904567431383),(1704,7084401006900703223964),(1705,1139547611231649980),(1706,1116976276310319127),(1709,132506923311277),(1710,14020088509750865256508),(1711,139104396075184),(1712,1094498969097773234),(1713,226503757889584),(1714,950361788171845811),(1715,133603750527158),(1716,9003105611337204154580),(1717,534854175943384603354314457224),(1718,136905372278929),(1719,76473450479738995181469900),(1720,856730678146176996341057290266),(1721,12483739706),(1722,794830952076878642830650073119),(1724,1121513967241756758),(1725,12765561280206010277919),(1726,1089984369185931361),(1727,27808651527885493341773846),(1728,995398333932773533),(1730,842269349196734606),(1731,1135039061318140001),(1732,10551893420373096783894),(1733,86441406191725022686732313),(1734,824254950418817166),(1735,100617059377294),(1736,76473745663672971553325268),(1737,8265006119719660691487),(1741,9335110961021469434012),(1742,1135039062526771324),(1748,8892357563211104788625),(1749,16644915306),(1754,15369650290),(1755,37783396411922745173213213),(1756,76473745343880006493397022),(1757,1062962773569437793),(1760,1139543211641364653),(1762,15033327712),(1770,8043492070650799079567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074078 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f44046850f10d1 0x136e13a81110146 0xb9e08f82e703ed 0x42c396844d023d) (w 0x18a41ff87f104ea 0x237c350851b0c72 0x44407584db032a 0x47e1a3845f113e)) (q (w 0x22bc17482e70725 0x28c3e884670f5a 0x1fc413a810b0e5a 0x19a431c862907fe) (w 0x3ac26d819511be 0x482173c111068e 0x47c173864b079a 0x2134457851b07e2))) (q (q (w 0x42c396845f113e 0x18a41ff87f104ea 0x65446f86a10c72 0x4441a380eb09b6) (w 0x16545318c94823f 0x227c20788690126 0x434233838f08be 0x126c46682890226)) (q (w 0x1fc413a810b0886 0x1f44088818d07fe 0x1a413840938146 0xb8c46a8cd10af6) (w 0x24c200861b06c2 0x233418f839306a6 0xa2424d828d0516 0x19a4071811f0886)))) (q (q (q (w 0x1cb426d819511be 0x22bc13a810d0216 0xffc3f887ad109a 0x1f44233845f113e) (w 0xadc1a380eb0146 0x119a049c111031a 0x1f440498707155a 0x24e08880eb0146)) (q (w 0x436463852713c1 0xb242658c2f0aa1 0x53435d867d07ba 0x44620784110c32) (w 0x10c12985c5038d 0x8dc13e80190222 0x23546af834d118e 0xd541af835d1016))) (q (q (w 0x1eb442688af109e 0x2342c4845f113e 0x4d4233828b0512 0x18fc6c480bf0cae) (w 0x10e1a980a30fa2 0x14dc28d89930815 0x9f41b282131a0e 0x185c0258139009a)) (q (w 0x2fc32b808d1a3e 0x191c30d863f1b12 0x8dc19d84bc809b 0x1854026801904fa) (w 0xe4c1a9804303ee 0xffc3d6884d115e 0x117c44f8411011a 0x4d4233828b051a))))) (q (q (q (q (w 0x1f4431f8d890cae 0x2b4a021c8690146 0x2d2026c47908ae 0x1341e38021004e) (w 0x17c4668806d0312 0xd4c0b48757062a 0x213c29d853d0726 0x24c23383ff0fe2)) (q (w 0xa2413a84c9026a 0x146c07182890b2a 0x227c6be80430d56 0x161444f402188be) (w 0x124a021c27508be 0x14f42c9804d8af6 0x38c02188d50b2a 0x1fc4010866f0d4e))) (q (q (w 0x1fc2010c28907fe 0x10e29e83ff009a 0x13668383610725 0x2134457804311aa) (w 0x119c22f889f0f5a 0x28c3e8828d0b26 0x117c44f851b08ce 0xc7c66841118512)) (q (w 0xc5402688d50af6 0x146c07181110b2e 0x64c46f86690d42 0x22bc144828d0042) (w 0xffc3f887ad109a 0x28c3e8808d08ce 0x117c44f88690822 0x1361cb84668043)))) (q (q (q (w 0x2fc00c804b0c31 0x36240c9827b04f2 0x44604688df11ea 0x23540a6891f0219) (w 0x6411b804b0996 0x19f426c8d07017e 0x36240c9827b04f2 0x19a446f88f50222)) (q (w 0x1eb442688af009a 0x104405187d1011a 0x117c44f8869081e 0x227c01087c30042) (w 0x1dec272846708be 0x8632184f48033 0x2bd2025c4ad0171 0x1e9c33b804b00ae))) (q (q (w 0xc5423c80d519a2 0x1fc41e38a631412 0x24c233838f07fe 0x28c22f801b01c6) (w 0x4d424388c6809b 0xc3c6388af50f9e 0x24c45880251676 0x133c3bd8869011a)) (q (w 0x1424447804311aa 0x134002845f113e 0x1c1c2c985950a76 0x119c05187d1051e) (w 0xffc3f8831f0512 0x190c43e802101c6 0x31ea05fc01908f6 0x7842438ac7026a)))))) (q (q (q (q (q (w 0x12c67e88c71252 0x1fc445887cf04c6 0x24c233838f07fe 0x1f440108869011a) (w 0x28c22f801b0ef6 0x190c43e8509111e 0x13400280bf0926 0x10c29d88d5099e)) (q (w 0x14242c98595111e 0x227c144828f0e0e 0x28c3e8846708be 0xc7c010864310fa) (w 0x11ec1ff87f101c6 0x9d200cc4430032 0x6600c80218a22 0x1f52021c5f10b1d))) (q (q (w 0x227c00c88cd09ca 0x6c396401988be 0x119c05180190386 0x2b9a00cc45f113e) (w 0x5440c1404d82ba 0x77469f409380ce 0x2bbc13288be817f 0x9ac05d410d8aea)) (q (w 0x44e0488d848223 0x47e0b7830714c1 0x9245de89e90019 0x6000881a8243) (w 0x4e603b808d02e1 0xfa2088c2650221 0x1c628414d87f2 0x2ebc56a4151801a)))) (q (q (q (w 0x5be29e8ad682d3 0x64a0b8c1ab1b15 0x175c66641c7826a 0x15ec0b785c719a2) (w 0x7764cb858f0be6 0x33344c885d719a1 0x15ec0fbcc6f0db2 0x84e0ee853d194e)) (q (w 0x77429e8ca703ed 0x1b942f6860883ef 0x7de0ee821303ee 0x27ca109c4e30c15) (w 0x2cd2129c1f7062a 0x354c1608aa312b2 0xbd418a821304a6 0x14f40fb85c7064e))) (q (q (w 0x77665381dd0a76 0x77428784a11065 0x25dc1f087fe83bb 0x84e14f8b9c83ef) (w 0x118a129c1ab11c5 0x1b405d80370262 0x2afc02f814c8263 0x53a13ccaef159e)) (q (w 0xddc1a4427b82aa 0xa86150828484fb 0xade282850316fd 0x15fa160c1ab1449) (w 0x11ac0c842c986ea 0x211c251867a85c7 0x1f6a173c009001e 0x176466842e98482))))) (q (q (q (q (w 0x25401680b88677 0x251c20f8d0a868f 0xd1e1558a13068e 0xd1c10982331921) (w 0x165443a88331736 0x1db21a3c19f0556 0xd7643883558a0e 0x1d1c1afc1bd034a)) (q (w 0x33ac40b834706c3 0xca46304347833e 0x100c12589c886cb 0xd411480bb0502) (w 0x1d1c1b783770f2a 0x9b41b2881706be 0x164c0cf8875068e 0x3472114c2ab0b2a))) (q (q (w 0x8a41f283478632 0x70c0d5835c8453 0x2a9c4e08c6086cb 0x67c43a8365102e) (w 0x8a6114871f0556 0x34745538c0f17b1 0x9cc155822907ca 0x6841ae4229833e)) (q (w 0xc641aec71f036e 0x96e68e825b0e8e 0xca41ae43cd87ca 0xdac3ca835d8e8e) (w 0xae46638aa71416 0x205a1f8c3cd033e 0x6a1b2c3f106ca 0x5d405f43f98a0e)))) (q (q (q (w 0x302c0168d210176 0x272c17a82ed083e 0x4c42ca82330f2a 0x67c43a88330036) (w 0xd9438f83cd0452 0x4c61f8881706c2 0xfc41afc35f102d 0x164580879486c3)) (q (w 0x19c05d80b7006a 0x62c28e813286cb 0x102e01680af0046 0x1bc05f81751395) (w 0xb420580b30887 0x602205c0e106de 0x384205841f0886 0x141c3b681ab0e3e))) (q (q (w 0x205c0cf88751066 0x4c426b836f07e2 0xfe43b64131879a 0x21c40e181b30e3e) (w 0xfc440b82290262 0x4c41b087468263 0xc5c18887948263 0x34d40cf825b198e)) (q (w 0xe6c1b5835c8453 0x331c11487950566 0xd7c114c19f04b6 0x604056813284b7) (w 0xc7448c40ad9652 0x2b41b78795065e 0x8a41f2819f1066 0x10ba056c25b0e8e))))))) (q (q (q (q (q (q (w 0x2aa159c51d08fa 0x251c06f80bd015a 0x1d1c0cf81ab0e3e 0xf9440b876d04b6) (w 0x13bc23e40ad8452 0x13ac682848c86bb 0x20cc0c0818306de 0x2ca4099418390ea)) (q (w 0x2fc275817f006e 0x21d415983e50306 0x251c06f835d1066 0x141c3b681ab0e3e) (w 0x96c3a38229102e 0x20cc05f435f833e 0xd8606f835d10ea 0x5fc01b80cb0265))) (q (q (w 0xacc1f2836109d6 0x6ac38f894701be 0x21d40cf825b0e8e 0x205c283876d1066) (w 0x2b41af822d0452 0x251c06f80bd0566 0xf940cf88751066 0x1414098825b0e8e)) (q (w 0x141c3b681ab0e3e 0xd92056c229102e 0x4c40cf818319d2 0x11a403381ab0e3e) (w 0x1db41f2825b0e8e 0x37e11488170a0e 0x1e541b282a319d1 0x2b423480df01c2)))) (q (q (q (w 0x1d1c1f28131033e 0x1db40d5871f04b6 0x2b611488170a0e 0x1c7c06fc12d0a41) (w 0x205c283876d0356 0x33a2096c19f0452 0x4b40be834d04ba 0x67c05980bb012a)) (q (w 0xb400283e50262 0x1db40d5871f015a 0x4b611488170a0e 0x4b4037817b017d) (w 0x96c3a388751066 0x141c3b681ab0e3e 0x2e2096c229102e 0x272c01187950456))) (q (q (w 0x4b405e82b30266 0x6ac38f80ad005a 0x21d441985070eda 0x8a440b83e5033e) (w 0x33a2056c25b0e8e 0x2ec0c5809506e6 0x20cc05f806f0166 0xb4098819f10ea)) (q (w 0x54c3b681ab0e3e 0x1d1c056841f102e 0x2f611483e504b6 0x5d409980230165) (w 0xb40cf80bd092a 0x54c3b681ab0e3e 0x1d1c056841f102e 0x2f611483e504b6))))) (q (q (q (q (w 0x1c7c05e817301bd 0x2b40a9876d0356 0x8a440b83e5033e 0x482056c25b0e8e) (w 0x4144a38b2906de 0x54c04c819d0202 0x6cc38f876d07f2 0x1d1c05688710386)) (q (w 0x8a41f2881704b6 0x2b60cf88751066 0x7143178347102d 0x2f605686f710e2) (w 0x1c7a05fc9ab0699 0x141c3b681a9068e 0x37e05e80ad0dee 0x37c40b81af06a9))) (q (q (w 0x2b605686f7017a 0x2f62f782f90665 0x153206fc851073d 0x23447f412d86a2) (w 0x10fa098c2911212 0x16c422a80d3098a 0x5ce1688b650696 0x34320bacd470505)) (q (w 0x5a20bdc2b70a0e 0x5a612e826917ba 0x1e920bec4d10969 0x243c5d789cb0ada) (w 0x16c467c8c8282ff 0x34c21f41838696 0x26aa0cec4530982 0x5f2114c39b0456)))) (q (q (q (w 0x694379417d8282 0xa1c04882c284b7 0x1dfa159c249182a 0x299c39e434789aa) (w 0x270a1a8c7330e92 0x40e0998ce90206 0xd56446814b1011 0xbba1afcd251035)) (q (w 0x254c62a436199ca 0x8f41b48cee86cb 0x175c00c43cd8536 0xfe6027807487e3) (w 0x2022205c0f1156d 0x88c481442f927a 0x2b22111c24b0506 0x3446ea41098212))) (q (q (w 0xa644748a768887 0xc0e46c83028533 0x1dc41afc1ab06bd 0x3572226cc930e46) (w 0xb221cac3950c6a 0xd8c54c42c989da 0x208446187510e02 0x22742da858c88a7)) (q (w 0x118e20a84579036 0x22243ba8a9f0ea1 0x2232233c3f10f6a 0x11f63bc88c5090e) (w 0x4fe09f8415134d 0xe52246cbab0ee1 0x217440a885b0522 0x206a1cac86710da)))))) (q (q (q (q (q (w 0x346c44b449396ba 0x67c0588920892b 0x57c0ab89b28163 0x93c4ec8b388937) (w 0x128616b84e4849f 0xfca034c069016d 0xb2c18f86d91b52 0x329c02b84a1014e)) (q (w 0x1dd424388888947 0x126c1f882770f6a 0x117c24dc15f026a 0x117c5a1849a895b) (w 0x298c57a826f016a 0x36400185950b26 0x149c5ba83210636 0x12b41a6449b8486))) (q (q (w 0x126c15882651686 0x90c06c852716ea 0x128c65386d90c06 0x1284190831b0dd2) (w 0x126e16b82cb063e 0x119e1f884671131 0x3ec5d2829f07e5 0xb5424d8249194e)) (q (w 0xaca16ac00f0612 0x3ec100831b060e 0x3ee1848249023e 0xc7c36c83f1114d) (w 0x208fc2cb05ae 0x87a159c8170a06 0x3ec08f81fd0006 0x4e423343f385aa)))) (q (q (q (w 0x9dc3ba85030a12 0x11a410283f104ea 0x28ac32182b287e3 0x2bd41f3446781b2) (w 0xe720afc24302be 0x36c34683950b36 0x64a06dc2b710da 0x4e65b18139027e)) (q (w 0x2a74437817b1641 0x36c09c85030d0e 0x57c00c86430566 0x119c33488df1296) (w 0xc6c06c86e907e2 0x81423483f30642 0x128416a80fb023e 0xb5c01082cb05ae))) (q (q (w 0x36e19084aa8043 0x1afa07dc2d70f1d 0x2904023411f8846 0x4e61548c44808f) (w 0x14d410280471169 0xc5c188831b0a5e 0x32441cc8348808f 0xc5c18883cd186e)) (q (w 0x32f421989a2827f 0x21720afc3170622 0x64c31e808d0a1e 0x148c2a786b50c7e) (w 0x16d42e7889f184e 0x1dc40cf8237026a 0x8a40cc84331136 0x91418b8311146e))))) (q (q (q (q (w 0x4fc0af83690692 0x5ee18d80fb008e 0xf4c62d84d313f5 0x260457f860d1b02) (w 0x28dc114819904c6 0xda41a483170622 0x3ec023813f02be 0x6642c9817a8333)) (q (w 0xda41a4825d04c6 0x3ec023813f02be 0x57c21988a082bf 0x11c09f86e90636) (w 0x170c2a5404781f6 0x143c02240fb8c12 0x1724488813f8a12 0x3ee304860d01f6))) (q (q (w 0x27442d484b90f7d 0x5ee1cc8b9082bf 0x5ec09cc1391729 0x142c430837f06f6) (w 0xdec18b817b0d92 0x3ee07d837f0702 0xaa4153811f0755 0x27c4ef411f9722)) (q (w 0xc5c188811e813f 0x27a08fc0fb0a66 0xa6c13182830af6 0x27c67680a4813f) (w 0xa6c13182830336 0x35242a5409f92de 0x2445c986bd1222 0x86c141809f0136)))) (q (q (q (w 0x2c142bd857504c6 0x26e07d811f0536 0x233c1418c7f120d 0x26c14d857b04c6) (w 0x1df43738890813f 0x236c07dc5130a16 0x233c28d86ab0c7e 0x25bc0cf8047101a)) (q (w 0x26c43f84c90e5e 0x18242e4813f0902 0xdfc04f860d0406 0xa6c04f85930632) (w 0x26c18b8d40813f 0x23dc5b8409b813e 0x21fc39789891712 0x14343be81a70a12))) (q (q (w 0x314a04fc3191122 0x47e188831712da 0x21ac04f8759156a 0x3ea04fc8910a16) (w 0x143c43f84811442 0x1c24397841710d6 0x47c0cf81d503a2 0x11c406809f099e)) (q (w 0x16e207dc09b11ae 0x251406184450b3a 0x47e1ad84cf1606 0x30c53a840f0741) (w 0x47439740c39166 0x1a74319816d0632 0x4760a08d4b1afe 0x122428780c310d5)))))))) (q (q (q (q (q (q (q (w 0x47418c872f0902 0xd6c267877d00c6 0x11c406875911ae 0x144418c84808187) (w 0x47c50a40c38186 0xd6c18080c316e2 0x20343ac814111ae 0xc6439740c3808e)) (q (w 0x3ec3ac80c3036e 0x11c40688d7013e 0xe2c675409f8136 0xc64394816b0132) (w 0x25b45e440c3833e 0x67c18b80c30622 0x2a5c4ad40c38dd2 0x52c28d84170d56))) (q (q (w 0x1c9435f8b9f0916 0x2e4409c895a81f7 0x3ec0a582a7144a 0x146c355863f173e) (w 0x28ba07dc7250916 0x133c18c80fb0a22 0xc4418b8b8f0f6e 0x1ba404d809f0186)) (q (w 0xc6420940fb808e 0x15c4327411d808e 0x201c1ec82410aba 0x47e09e890d096a) (w 0x47c39e8641172d 0x20f4288850f0ec6 0x90416f411f8ffa 0x80c1508283060e)))) (q (q (q (w 0x47a09cc29b040a 0x146c350894b0ba6 0x30c40784cf023a 0x1ba407d809b013e) (w 0x164c64f411d808e 0xa6c1cd826d13ce 0x4e4210411f8a26 0x26c288811f0336)) (q (w 0x27c09c854a823f 0x143c5be41398136 0x17dc461416d8eda 0x146c2f385930ac6) (w 0x18dc46f86d70d42 0x174414d841d122a 0x23e40ed872682f7 0x237c350851b0916))) (q (q (w 0x1dc0bd85d1122a 0x26c04f811f0272 0x27c2e9817b02da 0x4e403b811f0136) (w 0x155c287896282db 0x19040e888df0d42 0x5b426789b30b16 0x12bc08f809b008e)) (q (w 0x24520b6c13900ee 0x28c3ba88c31892 0xa042e785d1060e 0x2f5c660835304be) (w 0x1dc0b6896d0736 0xa6c08e811f0272 0x26c25780c301f6 0x11e02386e9013e))))) (q (q (q (q (w 0x26e2e88c751221 0x9b46dd409f813e 0x9cc023809e8147 0x27e2fd8d86808f) (w 0x28f2023c31b008d 0x317a023c0470636 0x11e02386e90636 0x237c09e82e31535)) (q (w 0x177433487751296 0x30c51988208187 0x1af413d40c38bba 0x26b41b98a490e6e) (w 0x12bc32182d708ca 0xa7437440fb8186 0x119407d83f6823b 0x249c18f81e881f7))) (q (q (w 0xb5c52084550a6a 0x11946458912823f 0x119432185f5023e 0x8944e58c90823f) (w 0x3ec08f8a548273 0x3ee2ee8805095e 0x47e489831b07ed 0x1104512416d88ca)) (q (w 0xc84393417b8296 0x11941fb891302f6 0x1dd42ee816d1042 0x8545f7417b8bba) (w 0x5ec46141999722 0x28e20bdc5dd150e 0xd6c449419b86ca 0x265419f84b506a2)))) (q (q (q (w 0x328c652863712a2 0x76e012840683a3 0x97c09c8c6f12f9 0xbd411282d7141e) (w 0x1ccc68b877e83d3 0x19ac46f81930ede 0x345c31b42298cd2 0x1cfc40c882b0326)) (q (w 0x8a611483930eca 0x7bc0f983a7144d 0xaa663e80cb04f7 0xb5c18781e90e6d) (w 0xb2e1018bb283d3 0xf5a16acb790b06 0x14cc57442df878a 0xc46046812485c7))) (q (q (w 0x1bba18bc9090dd1 0x18439f87650346 0x68e2dd85a880c3 0x57a08dc11b06bd) (w 0x724049415f827e 0x7260eb835c8127 0x2dba02ec05d0551 0x43413c42a98a5e)) (q (w 0x9e60d58b72821b 0x6c20a8c20902a1 0x69409d40d581aa 0x5fe101817e8277) (w 0x5a20d8c01305cd 0xb542c0416984ca 0xb561db8b328413 0x60a090c15d0241)))))) (q (q (q (q (q (w 0x2a0c441415d9ac2 0xb9e12582828307 0x16b204ec09d0241 0xdb41a5867f033a) (w 0xdd41b88c6e8243 0x4ca19fc60b0633 0x182a1aec06f0932 0x140c489435f85f2)) (q (w 0x1ba2023c04706cb 0xdee03b808d1822 0x14cc45880450c0d 0x1f45cf40458a6a) (w 0x279c1cd438b8d7e 0x25cc22343998536 0x310c006439d86da 0x328c12c43a19882))) (q (q (w 0x230c0cd877484b3 0x1774393419b8ea2 0x11e18d80468757 0xf8a18dc05700d1) (w 0x5ec40243cd881e 0x79458e43d38bba 0x8bc360889a87c7 0x1b5c1a087890472)) (q (w 0xf9e0c9863712a2 0x32921f8c39f0ec5 0xfc44ce834f1516 0x1444281850f1366) (w 0x142402384650566 0x328c35e83e687e7 0x26cc1f8899d069e 0xacc28485031092)))) (q (q (q (w 0x144402386e908ca 0x34bc15943e78a1e 0x27b2203c04708ca 0xd4c1ab860d0ac6) (w 0x18dc30f86af080e 0x142428780df194a 0x140c2888849027e 0x101e02384650566)) (q (w 0x8e41ee84d10de9 0x1ddc39987631982 0x104e3b5876f0ee2 0xacc209840707cd) (w 0x140c02386e908ca 0xf9e28785090a22 0xd5c3aa8bbf0e95 0x1444424850f1a5e))) (q (q (w 0x7d2203c503008e 0x206440d88151182 0x329430f84070827 0x21242878b6301be) (w 0x142428180470a22 0x35c435e822e880f 0x18dc4a889950dae 0xfc44ce8ca3194a)) (q (w 0xa5c2fd40c18182 0x121400b835b058e 0x1d243f1840f0916 0x20d4442885b0e42) (w 0x1d1200bc3cb0f2e 0x343c1ad8753090e 0x1a846b8851b002e 0x237c0c189950dae))))) (q (q (q (q (w 0x104c65280470c6e 0x5e65189b30b32 0x60e0b58c090e45 0x5e0c1801707e1) (w 0x1b8a060c9b30182 0x105c2b186e91a66 0xf741ad8a59069e 0x1ddc3bf87330ec6)) (q (w 0x3043b5876f0ee2 0x29343be40c19366 0x15ec4b4422f8ee2 0x1a841178297949e) (w 0xf740be8b631296 0x1ccc268876b0eee 0x1de20bec76f0ee2 0x1dc420a822f052e))) (q (q (w 0x354c1368db8845f 0x8dc5074297949e 0xb1e2a8813512f2 0x17543b280470ec1) (w 0xd3e3068353154a 0x33fc1ee82c70ec5 0x2d8c2b6877702fa 0xa5c3be834f0ac6)) (q (w 0x1a84338894b0d5a 0x13443b5822f0d56 0x5f63b787710e66 0x25e40238db70ec9) (w 0x1dc2117c4d10efa 0x11c3b2850311ce 0x39214bc5110e66 0x2b4c35e84350b7a)))) (q (q (q (w 0xc7c3718b9f0f9e 0xc5420a8779082e 0x1dac3b4829708f6 0x4fc0be877f045e) (w 0x1dc4399850f02d6 0x1c3c284876f0a06 0x3962888b7b0a22 0x1b620bec9db0445)) (q (w 0x5f45f0422385e6 0x8be4bd84b282fb 0xa5e1ac8d751599 0xb1e1ac8567122d) (w 0x2a2179c24f17c1 0x321c141434f8b0e 0x163a1f8c9db0797 0xfec2b78593138e))) (q (q (w 0x18c2e8845287f7 0x39401f87c70096 0x6c374804701d6 0xa0c0c482dd08f2) (w 0x276c4ec824f078e 0x9b41318b0f0006 0x161c54281fd04d2 0x28d4162813f0a22)) (q (w 0x16a42308503155e 0x143c28480a9086a 0xedc22a80d50776 0x66c33c403f88b6) (w 0x18c23c80eb0ba2 0xc031c189078e 0x15845878055181a 0x142428185110a1e))))))) (q (q (q (q (q (q (w 0x276402980628337 0x143c0cd82510006 0x14e13985030a22 0x1dfc2468a510ec5) (w 0x364a031c70f0ee2 0x6c03180530366 0x144428482730002 0x11e2029c0470a06)) (q (w 0xa140f78309004e 0xa9467b821518d6 0xb5c1c480530dd2 0x2abc1d9813f008e) (w 0x16a423082c5146a 0x115406a8563086a 0x15c41d0845b076e 0x143c1dd80a9007e))) (q (q (w 0x61406c403f8a12 0x3c43f14053833e 0xfc48e40638e42 0x151c040403f946a) (w 0x66e51a891c81ab 0x230c26783dd0da1 0x26e2e8809b11ca 0xd6406a85ff0d45)) (q (w 0x224446b84cf0296 0x5146d586790136 0x26e649841d0896 0x9c01480030c21) (w 0x6c0858479078e 0x11c16b8a3d0136 0x140c288850f0336 0x28d422d83bb076e)))) (q (q (q (w 0x10d42d485b308aa 0xa65578509007e 0xfe3bf86251ae1 0x59c0b180510315) (w 0x1ba404683e68137 0x30b43a240d581ca 0x143c37480d50002 0x66e06a886d0a06)) (q (w 0x3920d9c6d30309 0x1424281850f002e 0x283200bc511071e 0x67c649816b06d6) (w 0x16a42f5847882d7 0xdae20a839484e7 0x1d2c06e86410235 0x1c8c07882ef1b12))) (q (q (w 0x25541d8411b8ee2 0x216c43684cf0966 0xdd4636860c85df 0x27946818348871f) (w 0x12dc4d9869906e6 0x1c0c44d83dd0892 0x220c42e88a3113a 0x216c0a587fa8763)) (q (w 0x2d0c0e843b38ed6 0x2d40f2407b80f6 0x10ce0c4818b00ae 0x216c42e82970ff5) (w 0x11162678af0886b 0x67c06e831b0365 0x1c742688af08637 0x216c42e886b0e8a))))) (q (q (q (q (w 0x6c37480d50002 0x11c28185090a1e 0x1cf409e844881ab 0x1ffc40788071012) (w 0x26744e744478ff6 0x2d8c2238ca31876 0x2a2224c9b31092 0x14a2229c06f150a)) (q (w 0x2d3c2944455882a 0x9040ba445b8a06 0x52c14c44678742 0x24ec40086fb06b2) (w 0x220c42e88a3113a 0xa660e7819f0ee2 0x223440482c71049 0x277c14c446991a2))) (q (q (w 0x100c1fe85588533 0x12660468b4688f7 0x2d2224dc4551699 0xc7c648445588aa) (w 0x29045878927048a 0x1892250cc43049e 0x194449686d70bee 0x8b45a1830311b2)) (q (w 0x6244d980e503c2 0x158c4ec89db00a6 0x312c128838908f6 0x11c374813f069e) (w 0x140c00d80e70a22 0xa422d8d490942 0x128e11b85090a1e 0x24b44ca825906a1)))) (q (q (q (w 0x2d0c18188d90ca2 0x3940f083b51476 0x2a41ec80531366 0x98c3e281670312) (w 0x97412f824704c2 0x4fc11b84a303fa 0x39c28880470dd2 0x352425085030036)) (q (w 0x143c284802908b6 0xd5420a83b28947 0x188c64e44ab934e 0x2dc5a184ab0326) (w 0x6244d980e503c2 0x1542b1826d00a6 0x156c64389d913b6 0x128c6278b0f0ac2))) (q (q (w 0x6c37480e70942 0xa409f85090a1e 0x116c0238d490a06 0x17dc6ce40558a22) (w 0x2972250c6370dae 0xd4412c84b5063e 0x156412083d90742 0x12844ca85630ab6)) (q (w 0xbcc28885030c6e 0xf2a12cc5090a1e 0x1dc6c783a10482 0x116c072825910e6) (w 0x143c284805505e6 0xf2e4ec816684b3 0x140c28489b304b1 0xba6174838884b3)))))) (q (q (q (q (q (w 0x6cc0f284530311 0x114c029825888a7 0xa409f850301ce 0xba42888d490796) (w 0x154287850905e6 0x2c3a12cc45b008e 0xe8412083f187e2 0x15412c84a3863a)) (q (w 0x156284850f08b6 0x6c17984a30ecd 0x21cc47b80fc84b3 0x286c03b8095147a) (w 0x9341d081ef1b1e 0x26cc07283f10482 0x11c174845300a6 0x5e417987670796))) (q (q (w 0x39c2368511027e 0x143c284850304b2 0x16cc2d4843b0052 0xb5c48e40fd80aa) (w 0xc0a1e5c25105e7 0x20411686ab0cae 0x114c02989b303c2 0x1d9c0238389147a)) (q (w 0xf2c12789d913b6 0xd3c11b8a1b08f6 0x11b42d58c4f0742 0x1424281825901ce) (w 0x16a421d80290a1e 0x1542d980fd0dd2 0x21ca116c511027e 0x19a403488df1686)))) (q (q (q (w 0x14c51580e503c2 0x11c000826d08a6 0x91c3b3855b190e 0x39c12789d913b6) (w 0x143c284850304b2 0x1ba42d4843b0052 0x4fc02a85b301fa 0x1ea123c22d0a22)) (q (w 0x26cc07281e11476 0x6241ec8053076a 0x25c3e280470152 0x116c131825d04c2) (w 0x2c3c53981f9048a 0x1ba411681fd048e 0x10ec12c80e701fa 0x16ac2d482c5084e))) (q (q (w 0x143c02a85b302f2 0x4fc28185110a12 0xc7c2e640558052 0xcc16f407b9482) (w 0xa400483c1091e 0x2a42b883a10a7a 0x143c02a8c4307f6 0x6b430e40fd8a12)) (q (w 0x199c388820f011a 0x1e143ce86730f22 0x10ec16d85b083c3 0xac32b898a841f) (w 0x155c0538b430d56 0x11d45a482d502d6 0x29a401983c508da 0x78400480fd0782))))) (q (q (q (q (w 0x94411b807b041e 0x15c41d08029161e 0x143c62183fb0152 0x1ba4281801b0a12) (w 0x2b5a019c51100aa 0xcc00783c10a7e 0x2a42b883a10052 0x143c02a8c4307f6)) (q (w 0x23dc43940338a12 0x1d9c5fd85cc80f7 0xcc0be82a50052 0xfec05485710742) (w 0x143c28480551886 0x155c03d80e481fb 0x39c06e8a3d00e6 0x2fec0f7831d012a))) (q (q (w 0x140c2888029027e 0xba46358cf71a92 0xa1403b817d008e 0xcc15280fd042a) (w 0xfec05485710742 0x154284850f1886 0x215c163881280e7 0x1fe441b87691076)) (q (w 0x854142807700e6 0xa940be80fd008e 0x2a42b883a10066 0x143c621805507f6) (w 0xce28185110a12 0x11a202ac22b1381 0x23d448f4073882a 0x24243348dab0cf2)))) (q (q (q (w 0x51203dc4690522 0x2d8c03d80fd811a 0x1ba451e80011926 0xc7418f8c650332) (w 0x1ee10081fd008e 0x21b465f804910cd 0x20b442f885d10ca 0x2272024c08d164a)) (q (w 0x26c029416b88d2 0x125c5134053833e 0x11d418485b082fb 0x154115807a83c3) (w 0x140c28885090a1e 0x1054381407b8066 0x19ac3c486d70bf2 0x5ac1ca8cdd0262))) (q (q (w 0x2d8c219804906a6 0xe8c0fc831b00d6 0x6cc02581e48263 0x40988097004e) (w 0xcc09f85110a1e 0x39c28180470a12 0x1ec1e88d490052 0xa1401381f88097)) (q (w 0xe8c02586e9182a 0x17bc190844908f2 0x16a453486d90b66 0x140c284850f1352) (w 0x11c6a480330052 0xb140be807b0a22 0xf8c203404b861e 0x7e40b38077012a))))))))) (q (q (q (q (q (q (q (q (w 0x14442848c15050a 0x4c6023813f0a06 0x23d44d88463174d 0x5ac334866d0522) (w 0x67c1a98b630726 0xf9c03680bb0312 0x25c0158077014e 0x409f85090a1e)) (q (w 0x11c28185110dd2 0x115c20a843483df 0x23bc4eb86c30f12 0x1240b583530522) (w 0xc6c0358b630866 0x1241a3422d808e 0x7bc0fc822d080e 0x1b6409886e90002))) (q (q (w 0x14e41ea83b501ce 0x17cc2a283210d8e 0xa409f85090a1e 0x11c6a485030066) (w 0x11b41d3807b0a22 0x5f402582e108e6 0xf5c2024131861e 0x954130801d040a)) (q (w 0xa0461a83eb03e2 0x150c00d8c15050a 0x11b42398131066e 0x1424287804b074e) (w 0xcc014813f0a06 0x5f403d8d49008e 0x30d400d401d861e 0xfca025c3370b26)))) (q (q (q (w 0x24840f28b430366 0x4fc28185110a1e 0x17bc23c4131808e 0xe9c1d1817903df) (w 0x311436c804b0afa 0x140c0198029003a 0xc3c0be807b008e 0x2d0c0c583e6803b)) (q (w 0x99415886e903ca 0x140c287829f04ce 0x12e2888047027e 0x2e7c5d18d1b052d) (w 0x1edc5c786cd197a 0x39c02541f18db2 0x12e281829f0036 0xf9c46f81c70311))) (q (q (w 0x2d8c1cb80490cd2 0x4fc28786e90002 0x71e28880470a06 0x1dc0f2818b080d) (w 0x14c0e38287053a 0x140c288850901ce 0x99c1448047027e 0x71e025825d04ca)) (q (w 0x28f2116c05702cd 0x6c190829d13be 0xa240f8804b038e 0x1444287830f003a) (w 0x142401980290a06 0x5f403d8d49008e 0x7940b38b1c803b 0x1ae036806b00e2))))) (q (q (q (q (w 0x101a00ec1e10039 0x1444284850f0182 0x8fc143417d8a06 0x11d42d841c78c22) (w 0x26744c741e1861a 0xa2461d8ca3072e 0x8fc5838283088e 0x66c023821b03da)) (q (w 0x1f9c1d384270b66 0x143c4bf85b10b56 0x26cc00e807b1a92 0x11c28888490a12) (w 0x5f403b80e50a06 0x5f600e83070066 0xa40cdc3210b99 0x91e18385aa83e3))) (q (q (w 0x5f600e817d03e2 0xa40cd82470039 0x6cc11689e68337 0x8fc0b341f18316) (w 0x59e4f382830312 0x199c3c582c70f0d 0x2443ce89570f32 0xa740b3409180ee)) (q (w 0x11b44d4416780d6 0x2440b3423f8d8e 0x1ac10d81f103ca 0xa444ae4167808e) (w 0x7c65b1804902d6 0x6240d98353033e 0x2404b813115a6 0x59c374821f0002)))) (q (q (q (w 0x143c11f87e700d6 0x140c019813f0a12 0x82c03d8511008e 0x66c073817d003a) (w 0x7c2098cd490052 0xd4c132826d0b26 0x87c00080970312 0x11c03581670dd2)) (q (w 0xd64222406b8416 0x2e3c3668ba318a6 0x324c03587b70e4a 0x66c0738131147a) (w 0x4fc281850f02fa 0x352428480330052 0x7403d8511008e 0xec418882ee80d7))) (q (q (w 0x2c42c8800116c6 0x98c12e82610dd2 0x86c0ed801f046e 0x180c1b981ed18fa) (w 0x1f9c16b820b008e 0x134c530821e812f 0x1f9c2f6809702c2 0x17341d38427026a)) (q (w 0x289c0f485b30a6a 0x7840358a4105ae 0x143c6a4807b003a 0xa428185110a12) (w 0x140c5e5401d8066 0x3614109806b8a1e 0x140c5ac407b93ce 0x143c0ba8261016a)))))) (q (q (q (q (q (w 0x88400f8025043a 0x2d6200fc1fd003a 0x143c281801f053a 0x7e0fe801d043a) (w 0x173400f829f0af9 0x24012807b0ece 0x74014821d0442 0x71c374401f83fa)) (q (w 0x25e03b8b4300f7 0x16d2058ccf90459 0x18dc25086d7013e 0x1dc024807a813f) (w 0x30ec4ce809f10e6 0x21244d98b63088e 0x6c14f8c468093 0x12456980970182))) (q (q (w 0xcc28185090a1e 0x16cc6b3801f0a22 0xa400e87670b9a 0xa8424c86e88093) (w 0xcb4072801700ee 0x142428789b30092 0x7c10280330a06 0xa400e87670b9a)) (q (w 0x359c0dc845a802f 0xa400e87670b9a 0x1400580a48093 0x7940d980e700f7) (w 0x62406385b0812f 0xa04048825f0876 0x140c14e806d012a 0x142428880b1027e)))) (q (q (q (w 0xa7c14c81868123 0x24404b826704ca 0x7c0e385090162 0xa400b80490066) (w 0x143c2888503027e 0x61c6238298813f 0x27c140825f04c2 0x71c0588091012e)) (q (w 0x140c28885090a1e 0xa400f8033027e 0x350a00fc049002e 0x28a048c0e7018e) (w 0x6cc67c809b04ca 0x142428781e51692 0x5c00e813f0a22 0x7c00d80910092))) (q (q (w 0xbba04bc0290a06 0x109c5a48b4d082a 0x143c09a8cf91656 0x140c2d985090066) (w 0xa43b385cd15a6 0xce04b801d1ace 0xd4c5a4836b1699 0xcc0d98189033e)) (q (w 0x24404b8ad300da 0x12400f801b0dd2 0x1d9c2d985cd002e 0x140c284850f1ace) (w 0x5e00e8029027e 0xe8c2ca811504e5 0x2b4c1588009074e 0x10545a6891d0116))))) (q (q (q (q (w 0x2d241078511082e 0xa42878b470a06 0x1aa00fc017003a 0x8f40ba829d053e) (w 0x7f400b801f0036 0x2d3200bc01d0a06 0x24745a384151ada 0x143c00e801711f6)) (q (w 0x2d2400e850f0d22 0x37200bc01d0a06 0x16ec48e401d8036 0xce00b801f8ece) (w 0xa42bd804b0b25 0xcda024cd49002e 0x1744429404b808e 0x15e40258c691086))) (q (q (w 0xa40cc801b0b26 0x143c2cc8017008a 0xcc02485030a12 0x12c084830e80d7) (w 0x1b63f386d9001a 0x114232806b0456 0x143c2848599002e 0x1b62035c0330092)) (q (w 0x26442dd81b51432 0x4fc019804900d6 0x166400b80450052 0x220a019c50f0a12) (w 0x275c2068c930296 0x10741488239011a 0x2b6433c81451b56 0x1ba2024c0470002)))) (q (q (q (w 0x24b2035c04917e2 0x8e40468189026a 0x36ac20e82910aca 0xd4c56c8679028a) (w 0x19e204bc0470002 0x79460f844b0aca 0x25c37481990546 0x183402985830806)) (q (w 0x11409f806b06a6 0x14242878599002e 0x11c6a485030066 0xc7404881fd0a22) (w 0x1b62029c31f0052 0x26446a98a4f04da 0x104c545887280d7 0x3545b1828300ee))) (q (q (w 0xe14132825f1092 0x140c284850f06a6 0x204204bc511008e 0x27e697861f122a) (w 0x28e0cf81871091 0x1294051809f0985 0x11c03b80b116c6 0x6c02486e8813f)) (q (w 0x101a024c09f0506 0x9bc01480910312 0x1b401980970c1a 0x114029813f00d6) (w 0x11942878599002e 0x142428880b100ee 0x62409481868053 0x15942094091827e))))))) (q (q (q (q (q (q (w 0x129405180290122 0x11c03b80b116c6 0xb8c13782690092 0x119403680970c1a) (w 0x1664022805300d6 0x140c09f80170066 0xa628785090a22 0x140c01482830525)) (q (w 0x183413482e3008e 0x1ac0368033012e 0x5c0228053027e 0x119428785090b32) (w 0xce15a88288053 0x7e00b8029003d 0x142440e83fb1add 0x11400f85030a1e))) (q (q (w 0x143c28480170b32 0x12fc18f806a8053 0x11409f801f0052 0x143c2848599002e) (w 0x1ac2368a1a803f 0x11409f85bb0346 0x143c2848599002e 0x13f2024c91d0053)) (q (w 0x7c23a8049044a 0x7c513891c8093 0x18b2024c0490052 0xbcc1c78c530096) (w 0x9f45fc404b8036 0x5d2029c6d91922 0x8f416b860d04d2 0x12c029838f06ea)))) (q (q (q (w 0x11400f80290092 0x143c2cc8465002e 0x4fc28185110a12 0x31bc14e8bca802f) (w 0x140c2878b9d0426 0x7e00b8c6f0752 0x1442ae83fd07d1 0x11bc015402984de)) (q (w 0x1514053804108e2 0x19940f983b50c82 0x1424287805f07d2 0x140c00d834d0a22) (w 0x22c2118b488057 0x45401180b5169a 0x15141ea83cf08f2 0x15dc577848f0be6))) (q (q (w 0xcc46ad80290056 0xea4284850f043a 0xb6c2d38c6f0a5e 0x6c179834d05ae) (w 0x5c2d1801f0a06 0x4b408d401f8a22 0x228c3f2889b113a 0x1af2015c88310ba)) (q (w 0x188200fc017003e 0x315c46240418c3e 0x1acc2848415111a 0x2f92020c5110082) (w 0x1ab435386d50836 0x167c28b84cf0d66 0x216c42f886d10ce 0x143c2cc8041105a))))) (q (q (q (q (w 0x372020c5e50a12 0x1040cf8c93198e 0x18ac01585030a22 0x26ac00d86e90b26) (w 0x8dc122823d04c6 0x140c284850f003e 0xb5c637852f0a46 0x5c2d1833f0a22)) (q (w 0x44c5e5401f827e 0x279c140802503e6 0xb6c28783310036 0xcfc593834505ae) (w 0xda41b9813f0b46 0x5c2818c6f003e 0xcfc1368b270b26 0xda41b9813f0b46))) (q (q (w 0x7e00b8c6f003e 0x1732012c01b0661 0xeec2d683c703de 0xfa462d843b076a) (w 0x26d4269805f03e6 0x143c122834906e6 0x4fc1c785110a12 0x5c637801f175a)) (q (w 0x29ea00fc0170d7a 0x1af2015c46d0922 0x143c14d804188ce 0x1424023801718de) (w 0xd6c32083f4808b 0x133c20b8a7f0116 0x18dc2a9814b008e 0x11c5a48d73122a)))) (q (q (q (w 0x126023808d0422 0x1dc4072864117ed 0x142428185110092 0x11400d86e9168e) (w 0x5c63785030a1e 0x72024c047003e 0x760cf864112da 0x11c025c1750035)) (q (w 0x2b94156839b04be 0x67c2888503003a 0x14600b8c6f0092 0x144029c18301c9) (w 0x140c2888049003a 0x14a024c01718de 0x97c02585030a22 0x7457282ad0736))) (q (q (w 0x31bc2818511033e 0x126a00ec047002e 0xd0c11b855d0ae2 0x74431b83d912a2) (w 0x140c4d9851110e6 0x143c24c85091946 0x1af42818b491ae6 0x5c63780450dd2)) (q (w 0x11c00f8049058a 0x1a6c67f401d803a 0x1b3c14d84670cc2 0x3943998cc10036) (w 0x743b7877f0ec6 0x1444284850f1366 0x7c00b8c6f0a06 0x7602482c5008e)))))) (q (q (q (q (q (w 0x1c41f4855d0d79 0xdf40c4826104de 0x2c06880c7003a 0x1424287804905ba) (w 0x7c00b8c6f027e 0x15d435e401d808e 0x4fc00e837f0c1a 0x293a00ec01718de)) (q (w 0x2052022cd5304da 0x1263b5886d086a 0x12e3fd8bd51029 0x1466dd85931659) (w 0x265436b85fd007d 0x21cc06f899d0c6e 0x5a01fc9b30826 0x5ac3bc40538d7a))) (q (q (w 0x1f45b1405f9696 0x1834024805f17d2 0xa7413482651242 0x14c23389b70512) (w 0x1444284850f0036 0x5c637813f0a06 0x79a029c01d003e 0x1dc03d803f1522)) (q (w 0x9b4171826f0506 0x119c0288c1b0ac6 0x1241758b48807f 0x37400f85090a1e) (w 0x1444281801d00a6 0x118416e8cb480bf 0x9bc0c580c501ce 0x1424060805104da)))) (q (q (q (w 0x7c00b8c6f027e 0xa24281805303ca 0x236428785111686 0x2364547801d00be) (w 0xa2400e801718de 0xfc374405180be 0x79402f828900a2 0x140c284850f01ba)) (q (w 0x7c00b8c6f0752 0xfe029801d0a22 0x1d8c3b28a510e1d 0x1463b8877f091a) (w 0x94a02fc2790e45 0x1fec40a871d06b2 0x102035c7df0766 0x142401f8c6f053a))) (q (q (w 0x2d5a020c0170a1e 0x2341088d73058e 0x1b65a4855300d6 0x158c3bc8bf3010d) (w 0x1b43b58051082a 0xfc02086e91692 0x14c00f85090a1e 0xfe2888503003a)) (q (w 0x31bc09f80451239 0x28f201fc03f002e 0x13443684041808a 0x2b7c22583d90ea2) (w 0x174435e80450952 0x140c09f80410916 0x1b4462c85e880a3 0x1d6430684d104ca))))) (q (q (q (q (w 0x12a456f857507b2 0x11402888290d7a 0x143c281813f0082 0x297409f80450cf2) (w 0x14609f80450a12 0x1440728c2916f9 0x1444281813f0082 0x4fc02288eb0a1e)) (q (w 0xa5c144837a8083 0x1c8438b8731058e 0x146391871d0e32 0xa5c618841514bd) (w 0xa7437d40538512 0x237c41f8a770dd2 0x14c4518acd0cd2 0x2d02029c2890296))) (q (q (w 0x206c37489b7053a 0x14e2a480530566 0x206c37489b700e5 0x2a3c0b5406d8566) (w 0x228a038c37b082a 0xdec036807108b2 0x10435e846500a6 0x14242818511089a)) (q (w 0x19ac1c9406d8a1e 0x2054025835900e3 0x104036885d10da 0x143c2818511089a) (w 0x20243e786ec8097 0x20043fd8415082e 0x143c28186bd0096 0xdec08e86f88097)))) (q (q (q (w 0x64c53b808d00db 0x143c42d86bd1516 0x8ea039c3590a12 0x1854326865903d6) (w 0x654077860f0c2e 0x152412b828906f6 0x8ec106895c810f 0x185c326865903d6)) (q (w 0x1b2048c19501de 0x242036c08d00fa 0x2b2c334865d010e 0x21e1ac854904ae) (w 0x257429b83cd19b1 0x26dc2b886e913aa 0x2be433486831786 0x3bc5798681010e))) (q (q (w 0x51c220806d032a 0x22241ac80730286 0x216c44987ff1032 0x220c3cb8835110a) (w 0x152418085990096 0x113402086bd00a2 0x143c28485030a22 0x105c3e786e28083)) (q (w 0x1043b5877116fa 0x1444281850f0d7a 0xac1db875c8083 0xb642d683210b9a) (w 0x104085850f0876 0x31bc00f801d007e 0x245452e402b802e 0x14241908d2f0c3e)))))))) (q (q (q (q (w 0x1af4120828300ee 0x7401f80410036 0x7c281801718de 0x124029870c8097) (w 0x1444232804b0512 0x10400d86bd136e 0x140c00f801d007e 0x143c284801718de)) (q (w 0xc84225867906b2 0x31bc00f801d0082 0x31ca024c017007e 0x26dc4ef404b853a) (w 0xfc020801b0d7a 0x31bc281801f003a 0xa02028c50f002e 0x14414e804b189a))) (q (q (w 0x9041d482d9147a 0x140c00d86bd0642 0xfc637801d0082 0x228a029c01f002e) (w 0x248402887710092 0x2f3401581f30096 0x140c00d851100a6 0x7401f80410d7a)) (q (w 0xae00b8c6f003e 0x35c09581290221 0x279c49581ed014a 0x18345e6830f04ca) (w 0x15d42d185a102c6 0x1af40158a3115be 0xfc020801b0216 0x143c637801f003a)))) (q (q (q (w 0x4fc28185110a12 0xa0200ec0170752 0x3634352830f067a 0xa8c00b83a9042a) (w 0xa8c10b401f803a 0x7c28184548057 0x2d3400e82a318e6 0x741518c73003e)) (q (w 0x16542aa83be807f 0x7c01f80418b26 0x741518c73002e 0xfe1158984803f) (w 0x140c00f850f1795 0x33dc2aa8936803f 0x7c1528041054a 0x242a00fc017003a))) (q (q (w 0x72024c989058e 0x17c3f2404b80aa 0x1dc440d889d0522 0x144428185291306) (w 0x14e671877080a3 0x14c5be808d0a51 0x1444281850f00a2 0x140c00f801b0dd2)) (q (w 0x143c3e0401f8096 0x322c00b4051947a 0x14200ec01d03fa 0x12c00f801d0a06) (w 0xbc0170d7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008911881928704047),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,133605092753588),(12,1982578),(13,15033811097),(16,9298280512273448853643),(18,8265006136217973407912),(20,71032435610612243782393997),(21,96218610016391),(25,9150593972440189042721),(28,7822338328240803946633),(31,1058448729051619497),(32,8892389114247220953263),(33,136905372827865),(34,1139547611231649965),(35,1581239),(36,41875712506491357463644437231339560974),(37,133606837772468),(38,1058448728715944075),(46,8965964399369407094918),(48,864778000343892001),(49,8043600154838469697559),(50,13893034048),(52,6494033124651959435403),(53,36225641536942506632260676486966132767),(56,228702781145120),(61,927828394523099279),(64,871584749913088801011032358944),(66,15034138720),(69,12214992912),(71,5866758253904959512715),(73,8117283551094550700171),(77,4462669911486872350414054666436754),(78,8412557569709665673355),(83,927837191354318991),(84,8707921672962785788108),(86,14362001441),(94,1103501218603778216),(95,68915708536077675994087578),(97,58034269075629479643316253),(101,103366643605651),(102,12483715223),(108,864778000343957537),(109,1121522216330772663),(113,2031858),(114,1094492917421244446),(122,963870386419859479),(123,68915671624570731549229206),(124,63140865388219903370051416335550316610),(125,58034269075629479643529248),(126,1117005960439914511),(128,716158662683549838),(129,337599989206920400097088827927344874414216),(134,9335110960471713652909),(136,851275448067432584),(143,1753281),(144,76473561196225635710099634),(146,3793251322183626716508730083762190),(151,76473745663674068514472104),(155,16913186940),(156,8412557565311350792346),(157,19647221500728248306376718),(159,16309264599),(162,16644685902),(166,995415378242396298),(167,8966135553199758000274),(168,8412526041763293757582),(174,73450582465323217091780786),(175,134156727894237),(178,125903880405126),(180,9335174000420800831661),(182,1581143),(183,16712081577),(184,86441406191734919298015257),(185,1094498968627798197),(187,96768432914478),(188,16376553667),(189,76170370379994962885828640),(191,1139543209426722990),(199,104575478007447634317598735),(206,121510397894811),(209,1139547611231699154),(216,856725236540863406909151633439),(228,8301958157414907936913),(229,12885614656),(230,869298093987979409),(237,1094477526070321287),(238,9335174030109896728768),(239,684603224963620951),(241,117660630597696),(244,1094477526070411414),(250,38883813485617791311710777597212483598),(251,86446239720617418101612566),(252,873793445264703622),(253,873797843311214726),(260,73148867591322213893497014),(264,14631223386),(273,9335079442970366541992),(275,11678310537),(276,343045005578718654364899642449560275730446),(279,27808651527870649867649038),(301,1441187618846138397),(314,1982678),(315,16242032718),(317,73449143448125039587704966),(330,1022419930287661190),(340,1139544311757283542),(343,9335174031211086225629),(347,1843278),(349,8264961087019841667105),(350,711652310853885985),(351,1080969475564880016),(352,10551929459065653248025),(356,1139534414541709485),(357,9335142475223409205418),(361,1099011913835520147),(369,130304208887976),(370,96720928460606464999030800),(371,1058448728581857422),(376,116560246309013),(385,747788326878469900157426458666),(386,9335174031210683146397),(395,1441247545854009376),(396,1139535512979595432),(413,1089970077414260823),(424,856720400505552597449374777372),(426,8855419042361449373723),(430,310373245569466249669661114908320040329352),(431,139102986404021),(432,37782289539703984942719001),(434,2031841),(445,8670762443290964123663),(453,54408008319311277428695055),(454,76169411027718040785748122),(455,1139531664554606765),(460,869290946961080462),(462,9334921798841533825192),(463,38884340952089902338576044580126580750),(469,10201260056),(470,14362476560),(473,8043708259925788049435),(481,963875878675734592),(489,76170370380010360813576224),(496,86445058993852977741291542),(498,117660630597718),(502,10551893412126692392977),(503,123315045737123898500702274),(507,1753270),(508,918828892453724301),(511,1982519),(512,123314123386405014953541657),(516,9335079425928473149594),(517,15975128083406243708953),(526,16644292638),(527,7896048723000072126550),(528,16644980950),(532,16617195862012035563948715911994859530),(533,57491443542417847953778846112267059206),(535,9335110974765297172538),(536,15033688160),(540,1099011914909573335),(543,981902380739747986),(545,8043586647342552670351),(549,16644571200),(550,1008911880251703329),(551,869298093920854161),(552,981904030141407378),(558,792726453888360588),(559,1982689),(571,73449401725068867697614982),(574,39881586497184344508779040283144962062),(576,1117015867252736089),(577,76472675437228434505547921),(579,264946977058585738679398121486),(585,8265006121920630620221),(586,1031447472856350753),(589,131955825229921),(591,9187505493132019597506),(595,1121520017038639257),(607,9335174031210683580598),(611,1117024657037074511),(617,981871590655615111),(622,9298276005923229507643),(623,2031845),(626,1982671),(629,8412728729037172129949),(637,73449401725068868234485894),(638,1094477526070509718),(639,66801195268999683409158331),(658,1022419931495751815),(659,1982691),(661,1134963187700703323),(662,1008911879848984609),(681,16912924796),(683,7140032177226632345236223594078240),(687,16107880560),(691,710651029405472784137509625887),(692,14429896794),(693,58639839069354977142349958),(702,9187564032778806100141),(709,708177872841491411418101317646),(731,564566551271195428713596698780),(736,9335151509912937783469),(740,9150688575525389566132),(741,626472622208496603462190375085),(753,810742502202245148),(775,14351864145614343323654),(781,15089887040847405711394),(787,6715331001493094449206),(792,27505460689152772346716174),(799,3547423),(800,106114483200145),(801,1982551),(802,14499591248083033849922),(809,3481903),(813,16242098358),(814,3383611),(815,9298276025712023183453),(824,3547457),(826,1139514620849135674),(828,16644522042),(831,1139544860908855483),(834,23879015370781403396653070),(837,226503757791264),(841,117660295028915),(842,1139544861378617517),(843,1950127362490720288),(847,194068164870176),(850,1022435325195247754),(851,3514721),(856,9335147006313444819122),(859,1558361479949549659),(862,1917155),(867,16711983320),(870,981883686357368922),(875,3416445),(876,1026919683100868776),(882,139104395698349),(884,1425454),(889,1441187618846146589),(914,810742502202212376),(924,1121529911972421813),(960,53199119357155448965939336),(961,1139547610761838780),(962,819735405792378934),(966,139104932995265),(970,963869287847886934),(975,626472621950030514498521211030),(976,94906506713487256108621874),(985,16107069552),(987,1135006073687965820),(989,136354073329754),(990,1139544862318100653),(1011,1026919682631073959),(1018,1855518784564232221),(1060,1008911880251736097),(1061,1080980472493310064),(1066,1695774),(1081,86446239720617418101612558),(1084,15705227370),(1093,1589839392301080608),(1116,16644759648),(1132,1080969473349263407),(1135,3383583),(1139,563003285641371677),(1144,3579078226246335963158),(1150,100617260703894),(1152,15839617219),(1154,6973648470568407777420),(1156,1441214007527989280),(1159,16980476085),(1161,2031830),(1164,16644751542),(1165,10201489432),(1166,2031798),(1168,1008911880251637793),(1170,14630723674),(1173,1062978716488294539),(1175,86441775126610894857117713),(1176,102266796662930),(1177,139104596893867),(1183,1139547611231568050),(1184,1139543212648317130),(1185,19647258394216945615552526),(1188,2892097),(1189,3383643),(1195,1134987379708313724),(1196,9335079445721964413122),(1198,19647258394225192422604814),(1199,9335083931177300951196),(1200,16980418780),(1202,136353267761230),(1203,7896026205551691227270),(1205,117659959279646),(1206,869290946961080477),(1208,14315123807345938333762),(1209,16980418748),(1210,136353804664890),(1212,136351656951838),(1215,16309330098),(1226,3416411),(1227,1139547611231748312),(1229,16644874454),(1230,1134992872366907451),(1232,2398292919958622093326),(1234,121508115734677),(1237,1026919682966642856),(1238,14362574876),(1241,1135030266030686301),(1242,129206173802669),(1243,132506923163821),(1244,136351657074840),(1245,1441187618040840209),(1246,6494024117452704669832),(1249,136352328237229),(1253,12550840474),(1265,1491059),(1267,103915594293390),(1268,96218677321870),(1269,1139544860908855477),(1271,7895909108658951888924),(1272,1134992874514653270),(1274,1080943079768596527),(1275,14020088508102268911676),(1276,1080969468987310097),(1278,1121529913046376658),(1279,1080969473349509184),(1281,7084401006900703273116),(1285,106115020226720),(1286,74960522106096258303393944),(1287,1094477526070542490),(1288,869297544030929050),(1293,136905573990569),(1294,16912449623),(1297,16913465468),(1298,10551929440923711389721),(1299,1094498968359362743),(1302,918831641232777354),(1304,139104597278893),(1305,1441220604597633053),(1312,1099011914909311159),(1314,134156727763125),(1316,8966176069101918019757),(1317,8965959893570152480902),(1319,1139547611231781084),(1322,1491031),(1323,76473487400253688167121097),(1325,851282596369686674),(1333,130302598029450),(1334,27808651491856696255627278),(1335,136352327458880),(1336,136353804419100),(1343,1032515441575152628765896966170),(1347,14631485530),(1350,2398346963154150572054),(1353,10551929440373620023313),(1364,7895918117511165567110),(1366,292759816382890001),(1369,58639617658882098545705094),(1375,1139539910891774106),(1378,9298122867041077305433),(1381,1441220604597854240),(1383,1139539913106481325),(1384,1139547609687875765),(1389,842273747780214938),(1390,1139540462862180509),(1392,7084346957107501006992),(1393,12765561280206010277917),(1397,1080963975791370294),(1398,819734303528837174),(1399,129206173704365),(1402,130304678666394),(1404,1441187618846318624),(1405,851283146058317978),(1406,819754099772031030),(1413,86441553765684210439553055),(1414,1094478076094881962),(1417,7121294492848293650486),(1420,1121529913046163637),(1421,103366643761299),(1423,7121262966551658831926),(1424,10551947455322220896270),(1428,58639839069350577686372486),(1432,11806208973588706598929),(1435,73450656238788712510881960),(1441,927828394320977935),(1444,15033876576),(1446,16107618416),(1459,1876150),(1464,12987070831177165439005),(1467,119861130215514),(1469,12215107614),(1473,123159664451680),(1474,131955757424719),(1475,7600923336362504347663),(1479,837768498281513018),(1486,7158183480145401471149),(1487,810742502202261534),(1489,864790096045736000),(1494,102816283992218),(1498,995415378779332754),(1500,6862977020473640075402),(1507,7158178974346951868550),(1510,968374537145409671),(1518,1139547611231781052),(1519,9335151511563211866284),(1521,1058470170803527855),(1522,12987070831177367224352),(1525,6494042136800023158926),(1526,117658348625950),(1534,10604142622),(1535,139104597278901),(1536,139104932823221),(1537,12765628834750780792858),(1538,14362591262),(1539,1139544860908757149),(1545,133606367969458),(1553,138555109589116),(1554,7121262966551994310710),(1555,9298276039463032750258),(1556,1139543211641249949),(1557,14362820666),(1558,4612208486566060097565),(1573,8707921672960638042284),(1575,9298240006267967209642),(1581,8043492070650799120522),(1586,9298276039463032807607),(1591,124806650757288),(1593,1058442681200550027),(1595,1012654900665982928595003260938),(1597,68915671624569631903293594),(1598,1094478076094898346),(1600,9334903784442218922014),(1604,1022419931495760042),(1605,136904432869548),(1607,846779546028318867),(1608,1026919682631098536),(1613,927840490828922958),(1616,14630674522),(1617,981870484633411611),(1619,1974501),(1622,264946977058585753522872246294),(1624,73450582451812418142527634),(1627,117660697673881),(1632,711654509138894875),(1636,65893393987040002270527634),(1638,98967590600806),(1640,1089970077414260850),(1656,138555110088899),(1657,1121509568456892494),(1658,1099011913835569335),(1663,856725236946700783730016108570),(1668,15033172055),(1671,1032515439619671655611281924127),(1672,9335174031210750632114),(1675,1032515441575152628214060523546),(1678,14362787926),(1684,711652310518341665),(1690,117660697673909),(1691,14362869824),(1692,534854176644378894203255701640),(1694,9335146996967126040758),(1702,136904567431383),(1704,7084401006900703223964),(1705,1139547611231649980),(1706,1116976276310319127),(1713,226503757889584),(1714,950361788171845811),(1715,133603750527158),(1716,9003105611337204154580),(1717,534854175943384603354314457224),(1718,136905372278929),(1719,76473450479738995181469900),(1721,12483739706),(1724,1121513967241756758),(1725,12765561280206010277919),(1727,27808651527885493341773846),(1733,86441406191725022686732313),(1734,824254950418817166),(1736,76473745663672971553325268),(1741,9335110961021469434012),(1754,15369650290),(1760,1139543211641364653),(1762,15033327712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2074078 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c023804b0935 0x140c00b80471692 0x62c016835c802f 0x81c09f836f08ee) (w 0x5c07085030036 0x4fc600401d839e 0xc545a4401f802e 0x12e28188b9002e)) (q (w 0x308a028c325002d 0x5c09f805113d6 0x16fc2e18c2280a3 0x2bb2028c01700a2) (w 0x18fc49740538baa 0x1562ab87090d56 0x21aa02fc2f9002d 0x15639781ad00aa))) (q (q (w 0xd82036c2b9098d 0xbb43ac85ad084e 0x2032039c39b03aa 0xd9c1bc81f70ace) (w 0x154036807306a6 0x21ac39781ad01e2 0x17d43be88910fe6 0x1f5a036c5d500ab)) (q (w 0x1ce1a983671a1e 0x2c2c26e844f0dd1 0x16b2043c5f51a1e 0x1f5c168834b0d6e) (w 0x18fc4a58073010e 0x2f9435586a10d46 0x1c5426781ad0916 0x14c02a806d0fc6)))) (q (q (q (w 0xc944bc896500aa 0x1444025805100be 0xc8c00b850f0a12 0xc9c48e4051802e) (w 0x10ec1694053802e 0x63c0314055802e 0x237c4a581f710e6 0xbd41c98cc90cd2)) (q (w 0x144442485ad084e 0x15402980e500a2 0x7c4d980170b7e 0xbb42818509123a) (w 0xd8c407405f802e 0x3322031c99d0e7a 0x17c1a9806305a2 0x15400f85110a12))) (q (q (w 0x15600b891d0b7e 0x20ac1b084271489 0x1f6440c87190e7e 0x247400f80550b7e) (w 0x5c284805301ca 0x170c603401f80a2 0x156176801680a7 0x1ba202fc09b0309)) (q (w 0x18e117808d0a4a 0x1a743ef840b0e39 0x2c6410884b300c6 0x842031c739084e) (w 0xd240318553099e 0xa54193834b026a 0xdbc1a5891d1632 0x4fc029805516f6))))) (q (q (q (q (w 0x144400b804b003e 0x102031c50f0a12 0x35ec6b940418556 0x22c0208b4c80db) (w 0x35cc58586e90d7a 0x1a7431f8415082e 0x33cc035404180da 0x109c020886d12ca)) (q (w 0x2dec10185ab0b5a 0x7c09f805300aa 0x144400b804b00a2 0x106031850f0a12) (w 0x5c02085bf1239 0x154a020c5090422 0x12c0208569099e 0x4fc00b801f00a6))) (q (q (w 0x18e19380168083 0x154035c2f90b59 0xbd402f4055802e 0x15423a843b003a) (w 0x1134070806319e2 0x14c020819f1242 0x14442848051003e 0x7600b813f0a06)) (q (w 0x420e80fd0249 0x13ec11b821b0dd2 0x80c0ff850f01ee 0x11c189844d040e) (w 0xc541d385110a06 0x11d417a830f0416 0x600b801d059a 0x19c431f8acb0b15)))) (q (q (q (w 0x7e024851b0d56 0xaac1cb89490101 0x2f340fd8c730512 0x19e400f808d0dd2) (w 0x10ec1d38313089a 0x182c0a285ab0d7a 0x4fc16682f905ea 0x740238017062a)) (q (w 0x1424288804b0a06 0x14ac492401f8a1e 0x182c00f865f0ba2 0xc5409f82f905ea) (w 0x1424025801d002e 0x7418a80470896 0x794000801f802e 0x1424000805f083a))) (q (q (w 0xc4c02385030a22 0xbd417b83150876 0x609f8017003a 0x155c225899d0d3d) (w 0x394664801f0cf2 0xbe417a860b0002 0x1424287843b062a 0x1134166804b027e)) (q (w 0x7402380170626 0xb3403585110a06 0x1582000c017003a 0x347200bc55905c6) (w 0x2f7200ec3e5008e 0x24fa00fc575136a 0x146a020c0d301a2 0xd5c3d0404987de)))))) (q (q (q (q (q (w 0xb43c0404b8e66 0x140c6024051812a 0x364464583f680ab 0x2baa02fc4e90aea) (w 0x140c3c1406387fe 0x2a1a035c26504d2 0xfe2036c5010a06 0x164c05c80bb0af6)) (q (w 0x20617b813280e7 0x1dec11b86b10ab9 0x33fc1a082c507b2 0x12c25a8427085a) (w 0x1d94571814106ae 0x197426487330ec6 0x10a40cb404b9296 0x33041ef83db0792))) (q (q (w 0x1cf41a889591af6 0x1cd43a787430e8a 0x140428285070e9a 0x252c46f84f10992) (w 0x34da043c503003a 0x140c4d6408b8a06 0x8ac008409189e2 0x2e40408d6b04ce)) (q (w 0x64403b80eb0166 0x4609e81a51642 0x140c32182a90122 0x147428f84e909e2) (w 0x25604588df00da 0x25443a80110e8d 0x13a427885030116 0x237c036851d0a3e)))) (q (q (q (w 0x22e28380548023 0x31f44e140118022 0x256035826504ba 0x332204bc22b0b6d) (w 0x140c5f6409b8196 0x2e743e6409f8a0e 0x121c23e839f1212 0x29ba051c1a504b6)) (q (w 0x205c2ec882717ba 0x1d5c5ee8a708163 0x2c405187470bb2 0x33041a6873c8147) (w 0x15740518135027a 0x1cc0888261056e 0x2bc0a6807514d6 0x140c2828507009e))) (q (q (w 0x13b427884c90a02 0x2fa039c0770a3e 0x330439e89cb0812 0x1d61158135027a) (w 0x28e1a684430691 0x1d5a057c0cd1a71 0x1804213842d0b5a 0x1d4c4ca855d0966)) (q (w 0x65c1ec83dd0c6e 0x2aa05fc4c914da 0x178c002800b053a 0xd42060c0811ad6) (w 0x178c0518aef07b2 0x9fc05f40a39356 0x15b41a581030e7a 0x243c176811912ce))))) (q (q (q (q (w 0x1d4c05183270626 0x65c31b89951806 0x30407581230046 0x1d1439f839106a6) (w 0xa2403b84c90e8e 0x246203ac0750456 0x28e28183270626 0x2c205fc1a5072d)) (q (w 0x2fc5d1826904ca 0xa2411580750146 0x140c28280730176 0x147c27484f10a02) (w 0x19a403685070a3a 0xee41d7809f0022 0x35ac18981188147 0x28b4001800b001a))) (q (q (w 0x2cc05c822b04ce 0x13c428185070146 0x147428f84ed09d2 0x16b432140a38772) (w 0x1d405f88128183 0x1404281850512b2 0x147428f84e909e2 0x44334806d0a0e)) (q (w 0x1d614480a3013e 0x1d43a780bf103d 0x4433484f10512 0x121c4234075813e) (w 0x204c480813d034a 0x1cc15b8a6b0e86 0x1dc03a80bb009e 0x1b428f84f10992)))) (q (q (q (w 0x4604f80110cd2 0xaa445885d910e9 0x2e4516800f12b2 0x140c05180110166) (w 0x4628f84ed09e2 0x8041028ca70585 0x2f8c6b782be809f 0x4ec24387f9108e)) (q (w 0x204c417801500fa 0x240078013074a 0x1ce09e82890752 0x1d646f8669017d) (w 0x140c318807d0759 0x1b427880610512 0x27fc15b80110a0e 0x112a051c011056e))) (q (q (w 0x1f40fa8a57055e 0x140428286ef102a 0x13c428380610992 0x1d40c840b392b2) (w 0xa7c0a8808101d6 0x18c45a186e9054a 0x4f403980a30166 0x13b426485010a0a)) (q (w 0x184036851d0a3e 0x13c14484f10a0e 0x3ac04040758022 0x21c1f68095012e) (w 0x147c28088df0c86 0x141c030806d0a3a 0x1f402785030e8e 0x14143a280110dc2))))))) (q (q (q (q (q (q (w 0x1d439f868b09e2 0xa24278850700c2 0x19a459840758022 0x1d9439987630096) (w 0x2e7c0b48332810f 0x26c11582ed0612 0x2c6a04ac22b1902 0x2540408d6b1356)) (q (w 0x1b8c043822b1902 0xa2402780750eda 0x140428185050a0e 0x147428f84e909e2) (w 0xd2a027c01100da 0x4cc04082f1134a 0x1d8c02587f480eb 0x18c49f83328097))) (q (q (w 0xc8460985c880c7 0x9042c982b700c6 0x8943f382631266 0x3a406482850506) (w 0x25cc27482f709e2 0x8dc2ae81f480c7 0xadc46c8303072e 0x13c403084c90b26)) (q (w 0x21e28385051686 0x19a404386010181 0x21cc31d88df0ca6 0x18428085051686) (w 0x140c00e84f10a0e 0xa0c6a88062810f 0x2c0a680870dd2 0x141417b80e90192)))) (q (q (q (w 0x1b427484f10a02 0x1f6437987d680c7 0x21e18585e10e76 0x27e204acaad05c9) (w 0x207c37788150166 0x1ba404a80979026 0x237c3348087050a 0x18c09980eb07c2)) (q (w 0x140c282801d015e 0x1b428e851f09d2 0x13c4283801100c2 0x25a031c09f009e) (w 0x8cc2db40878a0a 0x164c2ca857b02fe 0xe5c4dd89f50dfe 0x1cea04ac6e900c2))) (q (q (w 0x3fc09a864303d2 0x6540c9874701d6 0x25433488df1642 0x14143748b43010e) (w 0x141c03085010a06 0xe2c64d408789e2 0x2c840c880eb0102 0x141446f8091027a)) (q (w 0x8f4142822500c2 0x147c28e80870506 0x27c031850709e2 0x2060368011009e) (w 0x25cc03a8c5b0271 0xbd41c98ba280eb 0x204334807506a6 0xa0c112823d0492))))) (q (q (q (q (w 0x27c0318087050a 0x147c2748501009e 0x44030806d0a3a 0x32027c4f10a0e) (w 0xc4c190831d1336 0x2c44d08bec801b 0xa0413482650512 0x29402c830b001a)) (q (w 0x35ac07580230232 0x13c03b80a700f6 0x140c282801100c2 0x147428f84e909e2) (w 0x12c3b2400d8a0e 0x11ac25940118e66 0x140446f894b03ee 0x3304281801d0992))) (q (q (w 0x29c2011c4f10a0e 0x140c01186690de6 0x1064217402389e2 0x1fec376807d073e) (w 0x140428280230097 0x25641ea84f10992 0x1840088a6f001e 0x13c42828959006e)) (q (w 0x74006806d0a0e 0x257c190800f0a06 0xcca027c4f10626 0x1cf202cc2070d8e) (w 0x72031c13d1982 0xcca03ac5030c86 0x1d449f85ad0b86 0x2c21f804f1262)))) (q (q (q (w 0x8c427485010a06 0x265c48c404f801a 0x1646b3895907aa 0x190c281851d0462) (w 0x1660068503003a 0x1ee409881f12b1 0x13c43a7874312b1 0x20bc00b81b080fb)) (q (w 0x19a44ac894b0752 0x141432186f30552 0x15427884c90a06 0x256200bc07d0a0e) (w 0x5a040c8030ff2 0x1ec03e8081034a 0x140c00e850700aa 0x440118a6e802f))) (q (q (w 0x13c4281801d00c2 0x4402585070a0a 0x5c1ea803700c2 0x53402c83130642) (w 0x14042828231009e 0x1b428384f10992 0x46281801d001a 0x329c2ca807312b1)) (q (w 0x13b426485010a0a 0x5e03e850700aa 0x15403d81a500f9 0x8e2788061006e) (w 0x814154833b10e9 0xcca025c503040e 0x190c13d8d9102e6 0x20cc0b08409069a)))))) (q (q (q (q (q (w 0x25641d4800f0026 0x140c01a802d0096 0x4427484f10a02 0x212a027c507001a) (w 0x5411a80170832 0x3c009882f007a 0x13b427485050012 0x2564100804a8013)) (q (w 0x8c036804f0012 0x16da004c507001a 0x21a007c1fb03f2 0xdd46478b1b15c2) (w 0x3c01b806d0b6e 0xebc1dc803b0062 0x13c400680110012 0x302009c5070a02))) (q (q (w 0x34741a582f9033a 0x4c1b88313059e 0x13c42808503001e 0xee41d785070022) (w 0x3400480310076 0xdc41768cc8801f 0x1e7c2e580868027 0x1b4190856b18fa)) (q (w 0xdd40188037075e 0x13c401d85010b6e 0x141c00880090772 0xcca00ac00d024e) (w 0x90c00a82cb132e 0x3c00580130b6e 0x4428e84f10a02 0xf5401d83b90a0e)))) (q (q (q (w 0x140c5f6800d0012 0x140c65b40098a0e 0x2462004c009008e 0x18c3ff400d8a06) (w 0x1ac506400f9946 0x11c101837f0736 0x4e023896a8023 0x140c02385d31a39)) (q (w 0x5e0d08d7e802b 0x8e3ac872f101a 0x11c018c5031a69 0xee0238b76806f) (w 0xaa459b832b1231 0x240088037008e 0xf628185010a3e 0x54469842d0045))) (q (q (w 0x13241958a0d09fe 0xec02380f51a3a 0x147c0048013006e 0x140427884e909da) (w 0x5601e85070a06 0x33445c7842d002d 0x541ce87250bc6 0x4c01b803b007a)) (q (w 0x11c68e80f50022 0x132428085030a0e 0x46004851f09e2 0x914086802904e1) (w 0x14042828575157e 0xb5c48c401386ea 0x117c1ba815d1b22 0x1af4281850109d2))))) (q (q (q (q (w 0xaa42808b370026 0x2322009c50308be 0x1eec6aa8975195a 0x364200ac01d0ba6) (w 0x132415b80150d7a 0x2400880d909d2 0x22c009850308be 0x56283850109e2)) (q (w 0x236446f8d630785 0xdec37488730d0a 0x16c15b892b00d2 0x280c37283d9029a) (w 0x4406c8353136a 0x22c009800f0012 0x2cdc2ba850709e2 0x147c28085030552))) (q (q (w 0x2600a845f0a0a 0x15d40048bdd1225 0x117c1548b37002a 0x286a004c5010a06) (w 0x117c1b280118b76 0x1082004c0090a3a 0x24281865b062a 0x242e18d688027)) (q (w 0x5627485010a06 0x54489805f121d 0x4c00485010a06 0xe1c02289128013) (w 0x1d4281800905ea 0x1dc04681768027 0x4c6a98364802b 0x52009c0750012)))) (q (q (q (w 0x5659b82e304d2 0x244b0849f0021 0x140c0b6801c802f 0xbfc0c240138026) (w 0x120c36683830c16 0x1be403b81d71b1a 0x5c41f681950dd2 0x1f8c02388190356)) (q (w 0x141409a83b30296 0x140c00e80090a02 0xd7a011c0130a0e 0x11c57e40298706) (w 0x1ba2014c0291746 0x1f645c386ef1b1a 0x2cdc1c0803780ee 0x14c4b08a310c16))) (q (q (w 0x11c1c08a0c8077 0xa400a8adc807b 0x16ec01e8815006e 0x65c549819f0076) (w 0x3cc01182c1144a 0x744b085010a0a 0x1d402985070a06 0x5604580090026)) (q (w 0xe040ec8d530079 0x244a011c00900a6 0xd4c1c940299aa6 0x6ac46f86690052) (w 0x8c0e5808b002a 0x2400e80750026 0x742ee87270a06 0x15cc00b40158a06)))))))) (q (q (q (q (q (q (q (w 0x52011c009149e 0x56281801d0bc2 0x5600a85031855 0xd92014c3bb1ad1) (w 0x540e98009094e 0x4409740138026 0x324433a8348802b 0xce44b085b70446)) (q (w 0x258400a845e806f 0x56004801315a2 0x5e400b80230051 0x17bc18f8d1d0c86) (w 0xdc00a85010a06 0x24280850715a2 0x5628189130026 0xb242818d3d0411))) (q (q (w 0xdd43068acf1b82 0x1a4c00980150012 0x240098015071e 0x98463e40098a06) (w 0xbe45ff401384d6 0x1b1c17a812e802b 0x460228d530022 0x1b6200bc3671619)) (q (w 0x16ec09080170656 0x8e2c988bc802f 0x19c07382fb030d 0x144c226400b8016) (w 0x32c413a4029808e 0xde28580050d7a 0x29245d6837302c1 0x9d416b8315000e)))) (q (q (q (w 0x14001831f01b6 0x144c28280371226 0x36c00340058a16 0x86c00180051772) (w 0x86c142822b0142 0x72001c3150142 0xb04395403787a6 0xda01dc77906aa)) (q (w 0x14141908029000a 0x7742bd8042807b 0xc5418f8007007a 0x144c2858ca7008e) (w 0xc840ef403d8a1e 0x2a1a021c50f003a 0x1144618be50a16 0x10c353851b0992))) (q (q (w 0x24242ee866f199a 0xf4002855f003a 0x143c272831f062a 0x14142878002800b) (w 0x22642878b828007 0xc3748505000a 0xc84014400580ca 0x7a2002c505000a)) (q (w 0x289c0a780d3019e 0x92457d402985ae 0x6201ecb29013a 0x77c44c40438002) (w 0x13e1bb8c7c8097 0x1444029c3ab0e3d 0x25c202cc7231a52 0x19fa02dc4cb099a))))) (q (q (q (q (w 0x196a02fc19d0b4a 0x16ec4dc4061808e 0x32da031c0471266 0x16ec34a4065808e) (w 0x80c19a805f0346 0x18c1a48a1103fa 0x11c1b6806100ca 0x12fc2aa801680bf)) (q (w 0x11c2dd8bdd17be 0x1e3402f836d12e6 0x17e49f8018802f 0x177441081a51359) (w 0x212428180ad00aa 0x347435e802880c3 0x409b80c3003a 0x140454380090a02))) (q (q (w 0x44d680610002 0x1dbc061877e80c7 0x403087330eda 0xe32032c0090a02) (w 0xfda034c2d71396 0x1a4007406b8002 0x1940048501026a 0x1dc114400f80d6)) (q (w 0x31f4644835313ce 0x18c00480610496 0x140401482d7001e 0x292a007c00100d6) (w 0x134c00783211552 0x1ac489803700d2 0x24280800100c2 0x9a45ce8024801f)))) (q (q (q (w 0xea463783190c12 0x60048001002e 0x54200bc0590e31 0x1b7a012c2a3053a) (w 0x1c3a02cc6e30356 0x16602c81bf035e 0x18e00e80291a39 0x62032c5a90031)) (q (w 0x16ec00c40698b5a 0x1b621b801880d7 0x62039c43d0031 0x16f400c407585ae) (w 0x1f616c801880f7 0x62040c5990a4d 0x319400c408789fa 0x24661380188117))) (q (q (w 0x6204ac4390031 0x31f400c40979482 0x27667a80188137 0x6204fc7390031) (w 0x53c00c40a19492 0x29653f80188147 0x9d2053cd110031 0x166407140af8b32)) (q (w 0x2ce2cc82768163 0x6205fc4fb0031 0x283c00c40c3860a 0x31e59b8018818b) (w 0x62064c9970031 0x345c00c40cb82be 0x33e0f48018819b 0x6202ec05d0031)))))) (q (q (q (q (q (w 0x25fc00c40d183b6 0x3564fe801881a7 0x62022c0450031 0x7c00c40418082) (w 0x35e0978018803f 0x62009c0130031 0x4400c404f809e 0xa601480188023)) (q (w 0x62007c00f0031 0x18c00c40018002 0x2c402189128033 0xcac58981cc80c7) (w 0x6b40e187610fb2 0x1fcc2e887ea81b3 0x141c3b040dd864a 0x282c1cc815081bf))) (q (q (w 0x6c19482a70132 0x6dc38a87e9033e 0x69c3b081bb0dd6 0xfda071c73b0fca) (w 0x38e07180e58a06 0x6f43f281a501bd 0x37e39d80e30fb2 0x1a417e890515f9)) (q (w 0x25b458f406994b6 0x38e06f819f0646 0x2ed40c085d900d1 0x23c0498067007a) (w 0x1f743f486270f0a 0x144468e850d033e 0x71437580990202 0x38c3ec82bb0fca)))) (q (q (q (w 0xf606f80e10036 0x2f417684510181 0xf401681050266 0x3474286819f01c2) (w 0x1bac04c81010a22 0x1f6415d87e5038a 0xb606f801b01c6 0x54401280511565)) (q (w 0x67c3ee87e9005a 0x71437580990202 0x38c3ec82bb0fca 0x1e12012c0df0036) (w 0xac4f482a3137a 0x2640808025006a 0x1f640e282bb0dd6 0x67c3f2801b01c6))) (q (q (w 0x2bf2012c0e501be 0x1f6437586410656 0x141c3b081ab0352 0x9438a80df001a) (w 0x3642888918801b 0x1d840e086eb184a 0x1f940e187d9035a 0x37c0128715001a)) (q (w 0xae2138064801b 0x70c3ec80dd0019 0xb63f280250e2a 0xc43ec40358a0e) (w 0xb401a87610356 0x360128715001a 0x21d2012c009006d 0x333426f85dd1a9a))))) (q (q (q (q (w 0xb61028201040e 0x36d2018c5d7114d 0xd610380d31aca 0x14c4064846d01b5) (w 0xb401a84df1b6a 0xb42888494807b 0xf6018803c80a3 0x814299852f1895)) (q (w 0x21d404a80a880cb 0x137c0b285dd0006 0x313c03e824d199a 0x194018803501a6) (w 0x14d4100852f040e 0x329c29983bd040a 0x1a5c36d4003807a 0x221c267805113ee))) (q (q (w 0x33342ee8875012a 0xb444b85350a5e 0x1edc1ac8ca7115a 0x81c1008ba3007a) (w 0xc4548803040a 0xc404b40038062 0x2d9c00185350a5e 0xc0238b668007)) (q (w 0x1a016c49f0007 0xc63d40078006 0xd600184ea8063 0x26aa01ec003018d) (w 0xc06b40518006 0x20c42ee88408007 0x175c42040658086 0x175c410406580ca)))) (q (q (q (w 0x64a034cd370086 0x31da03ec0830292 0x1a047c06501da 0x10c28a4093863e) (w 0x21c3528912812b 0x24c003808b0432 0xa5402180a2800f 0x1c03a815902aa)) (q (w 0x26c027836f06e6 0x10c543400782ae 0x22e2f0800c809f 0x25e02180ad008e) (w 0x1c6437781a90ec9 0x1bc22e405980b2 0x2aa051c71b005a 0x2e405d802700ce))) (q (q (w 0xd401c854107ae 0x286c290807b09de 0x141438d80a3004f 0x9a01ac507001e) (w 0x72a013c5050a0e 0xe602180ad0356 0x2ac02b800b0391 0x1bc05d80b7005e)) (q (w 0x9c28e849d005a 0x8ac01a80390ed2 0x141c282800f00b2 0x1a2005c097033e) (w 0x5c22684310386 0x2faa005c0970016 0x113429682a30132 0x177415e4017833e))))))) (q (q (q (q (q (q (w 0x5c2838d37004f 0x2c04b8043015a 0xa41fb400b865e 0x2400586bd006e) (w 0x287200bc0430a0e 0x141c004817b01f6 0xb6021804f0016 0x3ac1a982911285)) (q (w 0x23f402e887b011a 0x1d4049816f0dd2 0x34743b68817007e 0x7fc016801d10b2) (w 0x141c00b800b03fa 0x10c08f85050086 0x10c18f83f68017 0xb618a8092802f))) (q (q (w 0x2fc1b783730079 0x4d4052402f8086 0x1d40508bad06a6 0xe60258876806b) (w 0x14457a84150045 0x2b6c44c8ccd0062 0x4f44028751063e 0x140c3ba88890296)) (q (w 0x2c44f185110a12 0x10a011c135015e 0x845e340318f66 0x64403e808e8043) (w 0x12e0328644807f 0x3e2027c0650c1d 0x194200405180ca 0x126032804880af)))) (q (q (q (w 0x31202cc06500b5 0x107c00e4007800e 0x3e283800e80b7 0x4da006c5db0019) (w 0x10c440405d8a12 0x1edc12286bc80cb 0xc84189831d0122 0x6ac0308731000e)) (q (w 0x11c4158075031a 0xa3c03f895c80c3 0x89c10580b50e16 0x21b417380870dd2) (w 0x255c00280d1021e 0x20ac03a804d02b6 0x192026c0c5008e 0x237c026877f144a))) (q (q (w 0x99409a83930cd2 0x91405080c506a6 0x1af400980471056 0x288c1908c8b0e62) (w 0x4e021805d0052 0x1cc428381c31145 0x11c41580cf020e 0x10e00980610efe)) (q (w 0x1d6c0de85071145 0x1843bf804302a6 0x4e023882b0026 0xda021c32100c5) (w 0x2400e85dd057a 0x10c28185070a02 0x2428181e28013 0x2bc0144009808e))))) (q (q (q (q (w 0xb448940438d7a 0x2bc0078007048a 0x140c28080470086 0x16cc01540078012) (w 0x1e404184248013 0x164025804f0d12 0x252015c4cb099a 0x1444281850f17fa)) (q (w 0x173c04a40438a12 0x142405980948097 0x136281850f0a22 0x30a46b680151999) (w 0x2542eb80b10ea2 0x140c28885090a1e 0x143c04a85d71186 0x1c0428185110a12))) (q (q (w 0x2f9426484d10062 0x143c04a85d70a36 0x5628185110a12 0x224076802b0855) (w 0x1e8c01181930322 0x18fc4a584110bae 0x25400a86ab0d42 0x140c28885090a1e)) (q (w 0x13420a804d0086 0x22ea00ac04d082e 0x20445e88c31282 0x12d42cd83d900a2) (w 0x265436b84b31806 0x175c011803f0c6e 0x143c04a8043082a 0x146428185110a12)))) (q (q (q (w 0x103c02b8489090a 0x175c3d18015009a 0x1444284850f012a 0x278c04a40158a06) (w 0x140c28885090a1e 0x25400a8ca08047 0x142428185110a1e 0x542eb88a4802b)) (q (w 0x1444284850f012a 0xc8448d40158a06 0x1444284850f012a 0x8c03180150a06) (w 0x143c6e28094802b 0x5428185110a12 0x8e023800c802b 0x6c02385db01c5))) (q (q (w 0x1424281804a8037 0x32015c50f0a22 0x6c01580330642 0x1444284850f012a) (w 0x252006c0150a06 0x140c22685090046 0x3400a850f0a22 0x562ee8038801b)) (q (w 0x26a00dc00d0e3e 0x27a011c31505c6 0x8c00089cb033a 0x32c00683190c12) (w 0x7e00f86bc8003 0x7455f805b1b35 0x340574023801a 0xc603580008057)))))) (q (q (q (q (q (w 0xc7c18a8795008a 0xce0068d1d003a 0x27bc1b180cd00e1 0x2b428a8005005e) (w 0x4d402388171066 0xc7c18a8795175a 0x2b1400e8d1d00ea 0x3443784810066)) (q (w 0x28ca01cc01b08fe 0x27bc35e80350cd6 0xa4267803902a6 0x11c40b80ad10de) (w 0xc7c18a8795175a 0x2b1400e8d1d00ea 0x120400d847f0066 0x16cc6164039801a))) (q (q (w 0x56404e89ef13e2 0xcc5628039098a 0xc7c40b8795175a 0x74023831500ea) (w 0x120423f80ad1a3a 0x6e015801b001a 0x3400d801510e1 0x460188010802b)) (q (w 0x4d40ac84931519 0x11c03a881b175a 0x6e02e850d0ee2 0xc6003802f001d) (w 0x347400e8833008e 0x92019c501001a 0x54280800d0a0e 0xf414a8bac8073)))) (q (q (q (w 0xc5403a8029001e 0x2c0068047000e 0x295401940078a02 0xe400385010016) (w 0x1e015801500c6 0x3405680470395 0x22c00381ab0017 0x1540068007015a)) (q (w 0x2b2007c0150a0e 0x3c003800d0756 0x3e4458be4800f 0x1a8457c861b0091) (w 0x237c145828d0cd2 0x3cc0468d8b1286 0x9c0e5401586b2 0x9e283800d015a))) (q (q (w 0x16c01cc8e70e8d 0x144388021175a 0x347403180070a0a 0x344408833003a) (w 0x1401787468043 0xcc438851511e2 0x18c003886f063e 0x20cc00e8d1d031a)) (q (w 0xb408b403f801a 0x131403985c1019e 0x18c035805f014e 0x3468e801d00ea) (w 0x34746bc8062805b 0x56401c4043801a 0xb40098043175a 0x1c01f850110e2))))) (q (q (q (q (w 0x347400e8075031a 0x8c35e403f801a 0xa428a80050042 0x35e418f8033031a) (w 0x3468e8063003a 0x56401c80128043 0xcc4388021005a 0xfc07580cf063e)) (q (w 0x3468e801d102e 0xac0c68063000e 0x8e18a80628043 0x1ef414183170075) (w 0x6541a9828900ee 0x19c431f8393072e 0x2262016c933031a 0x132401686ab0a36))) (q (q (w 0x18c003806b008a 0x1a4011803d006e 0x1774079818d001a 0x18c015831f0042) (w 0x960c6800d004a 0x4402f804108a1 0x146c4414011801a 0x4400989b301f6)) (q (w 0x4d451288df0d42 0x1401e802f175a 0x63400385150046 0xce4031831f0042) (w 0x9401483a900ea 0xea4018802b001a 0x3418f80250052 0xa002c02b00c6)))) (q (q (q (w 0x18a001c063062a 0x7c0654011863e 0x4400180450976 0x3332001c06300d6) (w 0x352009c063062a 0xa7c35e857d00da 0x18c421802b136e 0x1e8c40280150dd2)) (q (w 0x84452850b10c6 0x2e1400385011132 0x44009889910c6 0x1404034850b001a) (w 0x842ee800300ba 0x4a008c0050056 0x4e2ee8063063e 0x237c3508b711359))) (q (q (w 0x2eb409a8159144a 0x4403a80130036 0x14280800300ba 0x3cc0158007001a) (w 0x341fb40038042 0x17ea001c003000b 0x3012004c4b10012 0x2012008c00d0006)) (q (w 0x19c44d680690de6 0x7435580c30bba 0x32c000851b0d7a 0x3403580450992) (w 0x22000c063000e 0xf741ac894b0dae 0x218c40286a10d46 0x4dc2ee84cf17ca))))))))) (q (q (q (w 0xa435e800d10f2 0x2012004c6bd0032 0xd400e85dd001e 0x4dc5f286a3099e) (w 0x1c0048007001a 0x5c0068315007a 0x1a40068a8700c6 0x3418a803d0002)) (q (w 0x2140158063002e 0x600680110a0e 0x34000850d1809 0xc42a80050006) (w 0x2c0e18d088003 0xfdc000800d015a 0x47c0008027001a 0x340294001801a))) (w 0x341fb83210002 0xc6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  intro h40 h59 h92 h95 h111 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2074078 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1949 98),Z3220⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,(R (R Z1177 u95 95) u119 119),Z2233,Z3670⟩,⟨Z539,Z1341,(R u127 (R u111 Z2411 111) 127),(R Z3912 u115 115)⟩,⟨Z718,Z1542,Z2800,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4073 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z967 u115 115),(R u40 Z2029 40),Z3339⟩,⟨⟨Z345,Z4139,Z345,Z345⟩,Z1213,Z2265,Z3758⟩,⟨(R Z590 u28 28),(R u92 Z1430 92),(R (R Z2487 u104 104) u128 128),Z3930⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),Z2946,Z4004⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4091 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1053,Z2117,Z3488⟩,⟨⟨(R u1 Z420 1),(R Z4156 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1233,Z2309,Z3830⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2693,Z3947⟩,⟨Z795,(R u98 (R Z1745 u66 66) 98),Z2997,Z4022⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),(R u98 Z2163 98),Z3595⟩,⟨Z497,Z1286,Z2358,Z3896⟩,⟨Z666,Z1515,(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨Z826,Z1874,(R u63 (R u59 Z3037 59) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),(R u40 Z1962 40),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z318,(R Z4127 u115 115),Z318,Z318⟩,Z1182,Z2241,Z3690⟩,⟨Z546,(R u92 Z1370 92),(R u127 (R u111 Z2420 111) 127),Z3916⟩,⟨Z722,Z1548,Z2859,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z2065,Z3434⟩,⟨⟨Z351,Z4144,Z351,Z351⟩,Z1217,Z2269,Z3763⟩,⟨(R u92 Z603 92),(R u92 Z1437 92),Z2541,Z3935⟩,⟨Z782,(R u98 (R u65 Z1695 65) 98),(R (R Z2959 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,(R u34 Z2131 34),Z3496⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,Z2329,Z3854⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),Z2700,Z3951⟩,⟨Z805,Z1799,Z3013,Z4027⟩⟩,⟨⟨⟨Z276,Z4111,Z276,Z276⟩,(R u82 Z1115 82),(R u59 Z2180 59),Z3614⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2367,Z3900⟩,⟨Z681,Z1528,Z2776,Z3968⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,(R (R Z3097 u28 28) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R u40 Z2016 40),Z3318⟩,⟨⟨Z329,Z4131,Z329,Z329⟩,Z1191,Z2253,Z3725⟩,⟨Z557,(R u92 Z1421 92),(R u127 (R u111 Z2427 111) 127),Z3921⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3994⟩⟩,⟨⟨⟨Z176,Z4081,Z176,Z176⟩,(R u92 (R u82 Z1010 82) 92),Z2083,Z3456⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,Z1224,(R (R Z2297 u47 47) u61 61),Z3806⟩,⟨(R u92 Z611 92),(R u92 Z1441 92),(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨Z786,(R u98 Z1731 98),(R (R Z2964 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u98 Z2145 98),Z3538⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2333,Z3866⟩,⟨Z646,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨Z815,(R u98 Z1829 98),(R u63 (R u59 Z3023 59) 63),Z4031⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1126,(R u111 Z2203 111),Z3619⟩,⟨Z518,(R u82 Z1322 82),Z2371,Z3904⟩,⟨Z701,Z1533,Z2783,Z3972⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1916 34) 40),(R u92 Z3117 92),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u40 Z2021 40),Z3327⟩,⟨⟨Z334,(R Z4135 u115 115),Z334,Z334⟩,Z1202,Z2258,Z3738⟩,⟨Z564,(R u92 Z1426 92),(R u40 Z2446 40),Z3925⟩,⟨(R u111 Z754 111),(R u92 Z1643 92),Z2912,Z3998⟩⟩,⟨⟨⟨Z186,Z4085,Z186,Z186⟩,Z1038,Z2102,Z3463⟩,⟨⟨(R Z404 u104 104),Z4152,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1228,(R u111 Z2303 111),Z3816⟩,⟨Z620,Z1447,Z2647,Z3943⟩,⟨Z791,(R u98 Z1737 98),Z2989,Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3560⟩,⟨Z471,Z1277,Z2342,Z3875⟩,⟨Z654,Z1504,(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨Z819,Z1852,(R u63 (R u59 Z3030 59) 63),Z4035⟩⟩,⟨⟨⟨Z302,Z4119,Z302,Z302⟩,(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),Z3637⟩,⟨Z525,(R u92 (R u82 Z1329 82) 92),Z2377,Z3908⟩,⟨Z713,Z1538,Z2793,Z3977⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1950 98),Z3222⟩,⟨⟨Z315,Z4124,Z315,Z315⟩,(R (R Z1179 u95 95) u119 119),Z2235,Z3680⟩,⟨Z541,(R u59 Z1357 59),(R u127 (R u111 Z2414 111) 127),Z3913⟩,⟨Z719,Z1545,Z2802,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u40 Z2031 40),Z3341⟩,⟨⟨Z346,Z4140,Z346,Z346⟩,Z1214,Z2266,Z3759⟩,⟨(R u92 Z594 92),(R u92 Z1432 92),Z2488,Z3931⟩,⟨Z779,(R u98 (R u65 Z1689 65) 98),Z2947,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4092 u115 115),Z194,Z194⟩,Z1057,(R u34 Z2119 34),Z3491⟩,⟨⟨(R u1 Z426 1),(R Z4157 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,(R u111 Z2313 111),Z3832⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R Z2695 u115 115),Z3948⟩,⟨Z796,Z1763,Z2998,Z4023⟩⟩,⟨⟨⟨Z247,(R Z4108 u115 115),Z247,Z247⟩,(R u82 Z1109 82),Z2166,Z3596⟩,⟨Z498,Z1288,Z2361,Z3897⟩,⟨Z667,Z1516,Z2753,Z3965⟩,⟨Z827,Z1877,(R u59 Z3042 59),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R (R Z1984 u47 47) u55 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z319,Z4128,Z319,Z319⟩,Z1184,Z2242,Z3697⟩,⟨Z548,(R u92 Z1375 92),(R u127 (R u111 Z2422 111) 127),Z3917⟩,⟨Z723,Z1551,Z2872,Z3988⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,(R u92 (R u82 Z1007 82) 92),Z2070,Z3445⟩,⟨⟨Z352,Z4145,Z352,Z352⟩,Z1218,Z2271,Z3764⟩,⟨(R u92 Z605 92),(R u92 Z1438 92),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨Z783,(R u34 Z1723 34),(R (R Z2960 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4096,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,(R u34 Z2132 34),Z3498⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2330,Z3857⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),Z2710,Z3952⟩,⟨Z808,(R u40 (R u34 Z1810 34) 40),Z3015,(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,(R u82 Z1119 82),(R u59 Z2186 59),Z3615⟩,⟨Z512,(R u18 Z1308 18),Z2368,Z3901⟩,⟨Z693,Z1529,Z2779,Z3969⟩,⟨(R u18 (R u1 Z838 1) 18),Z1904,Z3111,(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R u40 Z2017 40),Z3321⟩,⟨⟨Z330,Z4132,Z330,Z330⟩,Z1192,Z2255,Z3729⟩,⟨Z558,(R u92 Z1423 92),(R u127 (R u111 Z2428 111) 127),Z3922⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z177,Z4082,Z177,Z177⟩,(R u92 (R u82 Z1011 82) 92),Z2088,Z3458⟩,⟨⟨(R Z401 u104 104),Z4149,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1225,(R (R Z2299 u47 47) u61 61),Z3808⟩,⟨Z613,(R u92 Z1442 92),(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z787,(R u98 Z1732 98),Z2965,Z4014⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,(R u98 Z2148 98),Z3540⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1271,Z2335,Z3868⟩,⟨Z647,Z1500,(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨Z816,(R u98 Z1839 98),(R u63 (R u59 Z3024 59) 63),Z4032⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1129,(R u111 Z2207 111),Z3620⟩,⟨Z519,(R u82 Z1323 82),Z2374,Z3905⟩,⟨Z704,Z1534,Z2787,Z3974⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3118 u123 123) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,(R u40 Z2025 40),Z3328⟩,⟨⟨Z336,Z4136,Z336,Z336⟩,Z1210,Z2259,Z3739⟩,⟨Z565,(R u92 Z1427 92),(R (R Z2458 u47 47) u64 64),Z3927⟩,⟨(R u111 Z759 111),(R (R Z1656 u95 95) u128 128),(R u59 Z2915 59),Z3999⟩⟩,⟨⟨⟨Z187,Z4086,Z187,Z187⟩,Z1046,Z2106,Z3464⟩,⟨⟨(R Z405 u104 104),(R Z4153 u115 115),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1229,(R u111 Z2304 111),Z3817⟩,⟨Z621,Z1455,Z2690,Z3944⟩,⟨Z792,(R u98 Z1739 98),Z2992,Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1095 18),(R u98 Z2157 98),Z3561⟩,⟨Z472,Z1280,Z2343,Z3879⟩,⟨Z656,Z1510,(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨Z820,Z1854,(R u63 (R u59 Z3031 59) 63),Z4036⟩⟩,⟨⟨⟨Z308,Z4120,Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),Z2223,Z3639⟩,⟨Z529,(R u82 Z1331 82),Z2378,Z3909⟩,⟨Z715,Z1539,Z2794,Z3978⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4059 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R Z1955 u104 104),Z3223⟩,⟨⟨Z316,Z4125,Z316,Z316⟩,(R (R Z1180 u95 95) u119 119),Z2236,Z3684⟩,⟨Z543,(R u59 Z1361 59),(R u127 (R u111 Z2416 111) 127),Z3914⟩,⟨Z720,Z1546,Z2804,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 (R u82 Z998 82) 92),(R u40 Z2034 40),Z3375⟩,⟨⟨Z348,(R Z4141 u115 115),Z348,Z348⟩,Z1215,Z2267,Z3760⟩,⟨Z596,(R u92 Z1433 92),(R Z2537 u115 115),Z3933⟩,⟨Z780,(R u98 (R u65 Z1692 65) 98),Z2948,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4093,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1058,(R u34 Z2125 34),Z3493⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R u111 Z2315 111),Z3848⟩,⟨Z631,Z1478,(R Z2696 u115 115),Z3949⟩,⟨Z797,Z1781,Z3003,Z4024⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4109,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1113 82),Z2170,Z3602⟩,⟨(R Z506 u66 66),(R u18 Z1297 18),Z2363,Z3898⟩,⟨Z668,Z1525,Z2755,Z3966⟩,⟨Z828,Z1892,Z3071,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,Z924,(R u111 Z1999 111),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z320,Z4129,Z320,Z320⟩,Z1187,Z2247,Z3703⟩,⟨Z554,Z1381,(R u127 (R u111 Z2424 111) 127),Z3918⟩,⟨Z724,Z1552,(R (R Z2881 u55 55) u64 64),Z3992⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,(R u82 Z1008 82),Z2076,Z3451⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,Z1222,Z2275,Z3801⟩,⟨(R u92 Z607 92),(R u92 Z1439 92),(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,(R u34 Z2135 34),Z3524⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2331,Z3860⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨Z811,(R u40 (R u34 Z1812 34) 40),Z3017,Z4029⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R u82 Z1120 82),(R u111 Z2197 111),Z3617⟩,⟨Z513,(R u92 (R u82 Z1316 82) 92),Z2369,Z3902⟩,⟨Z694,Z1530,Z2781,Z3970⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R u92 Z3112 92),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4067,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z948,(R u40 Z2019 40),Z3323⟩,⟨⟨Z332,Z4133,Z332,Z332⟩,Z1197,Z2256,Z3733⟩,⟨Z559,(R u92 Z1424 92),(R u111 Z2430 111),Z3923⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u82 Z1012 82),Z2093,Z3460⟩,⟨⟨(R Z402 u104 104),Z4150,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1226,(R (R Z2300 u47 47) u61 61),Z3809⟩,⟨Z618,(R u92 Z1444 92),(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z789,(R u98 Z1735 98),Z2977,Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u98 Z2151 98),Z3542⟩,⟨⟨(R u65 Z452 65),Z4166,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,Z2339,Z3873⟩,⟨Z650,Z1501,Z2733,Z3957⟩,⟨Z817,(R u98 Z1841 98),(R u63 (R u59 Z3025 59) 63),Z4033⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1132,(R u111 Z2209 111),Z3632⟩,⟨Z522,(R u92 (R u82 Z1325 82) 92),Z2375,Z3906⟩,⟨Z706,Z1535,Z2788,(R Z3975 u115 115)⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1918 34) 40),Z3177,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z965 u115 115),(R u40 Z2026 40),Z3335⟩,⟨⟨Z340,Z4137,Z340,Z340⟩,Z1211,Z2261,Z3741⟩,⟨Z569,(R u92 Z1428 92),(R u111 Z2462 111),Z3928⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1663 1) 34),Z2922,Z4000⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4088,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,Z2109,Z3465⟩,⟨⟨(R u1 Z408 1),(R Z4154 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1230,(R u111 Z2306 111),Z3823⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),Z2691,Z3945⟩,⟨Z793,(R u98 Z1740 98),Z2994,Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R u98 Z2160 98),Z3589⟩,⟨(R Z483 u2 2),Z1282,Z2344,Z3881⟩,⟨Z658,Z1512,(R (R Z2750 u119 119) u125 125),Z3961⟩,⟨Z821,Z1866,(R u63 (R u59 Z3035 59) 63),Z4037⟩⟩,⟨⟨⟨Z309,Z4121,Z309,Z309⟩,(R (R Z1155 u31 31) u55 55),Z2229,Z3641⟩,⟨Z530,(R u82 Z1332 82),Z2379,Z3910⟩,⟨Z716,Z1540,Z2795,Z3979⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R (R Z3201 u61 61) u64 64),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),Z1958,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z317,Z4126,Z317,Z317⟩,(R (R Z1181 u95 95) u119 119),Z2240,Z3686⟩,⟨Z544,(R u92 Z1369 92),(R u127 (R u111 Z2418 111) 127),Z3915⟩,⟨Z721,Z1547,Z2805,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),Z2064,Z3412⟩,⟨⟨Z350,(R Z4142 u115 115),Z350,Z350⟩,Z1216,Z2268,Z3762⟩,⟨(R u92 Z599 92),(R u92 Z1436 92),(R Z2538 u115 115),(R Z3934 u115 115)⟩,⟨Z781,(R u98 (R u65 Z1694 65) 98),Z2958,Z4008⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4094,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1059,(R u34 Z2126 34),Z3495⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,(R Z2327 u125 125),Z3849⟩,⟨Z632,(R Z1494 u95 95),(R Z2697 u115 115),Z3950⟩,⟨Z804,(R Z1795 u115 115),Z3004,Z4025⟩⟩,⟨⟨⟨Z275,Z4110,Z275,Z275⟩,(R u82 Z1114 82),(R u59 Z2173 59),Z3613⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),Z2365,Z3899⟩,⟨Z670,Z1527,Z2761,Z3967⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R u59 Z3074 59),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,Z935,(R u40 Z2013 40),Z3317⟩,⟨⟨Z328,Z4130,Z328,Z328⟩,Z1190,Z2252,Z3706⟩,⟨Z555,(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2425 111) 127),Z3919⟩,⟨Z735,Z1606,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨Z173,Z4080,Z173,Z173⟩,(R u82 Z1009 82),Z2077,Z3452⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,Z1223,Z2276,Z3803⟩,⟨(R u92 Z608 92),(R u92 Z1440 92),(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨Z785,(R u98 Z1730 98),(R Z2962 u123 123),Z4012⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u34 Z2137 34),Z3536⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2332,Z3861⟩,⟨Z645,(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z814,(R u98 Z1828 98),(R u63 (R u59 Z3019 59) 63),Z4030⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u82 Z1121 82),(R u111 Z2201 111),Z3618⟩,⟨Z517,(R u82 Z1319 82),Z2370,Z3903⟩,⟨Z695,Z1532,Z2782,Z3971⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R u92 Z3113 92),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,(R u40 Z2020 40),Z3325⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,Z1200,Z2257,Z3735⟩,⟨Z560,(R u92 Z1425 92),Z2435,Z3924⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2911 u104 104) u128 128),Z3997⟩⟩,⟨⟨⟨Z185,Z4084,Z185,Z185⟩,Z1023,Z2096,Z3462⟩,⟨⟨(R Z403 u104 104),Z4151,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1227,(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z619,(R u92 Z1446 92),(R u59 Z2614 59),Z3942⟩,⟨Z790,(R u98 Z1736 98),Z2978,Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4102,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u98 Z2152 98),Z3543⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,Z1274,Z2341,Z3874⟩,⟨Z652,Z1503,Z2736,Z3958⟩,⟨Z818,(R Z1850 u104 104),(R u63 (R u59 Z3029 59) 63),Z4034⟩⟩,⟨⟨⟨Z300,(R Z4118 u115 115),Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),(R u111 Z2214 111),Z3633⟩,⟨Z524,(R u92 (R u82 Z1328 82) 92),Z2376,Z3907⟩,⟨Z707,Z1536,Z2789,Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),(R (R Z3198 u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z966 u115 115),(R u40 Z2028 40),Z3337⟩,⟨⟨Z342,Z4138,Z342,Z342⟩,Z1212,Z2262,Z3756⟩,⟨(R Z588 u28 28),(R u92 Z1429 92),(R u111 Z2465 111),Z3929⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u59 Z2928 59),Z4002⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4090,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1052,Z2112,Z3467⟩,⟨⟨(R u1 Z417 1),(R Z4155 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1232,Z2307,Z3829⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),Z2692,Z3946⟩,⟨Z794,(R u98 Z1742 98),Z2995,Z4021⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R u98 Z2161 98),Z3591⟩,⟨Z486,Z1285,Z2345,Z3895⟩,⟨Z664,Z1513,(R Z2751 u125 125),Z3962⟩,⟨Z825,Z1867,(R u63 (R u59 Z3036 59) 63),Z4038⟩⟩,⟨⟨⟨Z310,Z4122,Z310,Z310⟩,Z1158,Z2230,Z3661⟩,⟨Z531,(R u82 Z1334 82),Z2380,Z3911⟩,⟨Z717,Z1541,Z2799,Z3980⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R Z3202 u61 61),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
